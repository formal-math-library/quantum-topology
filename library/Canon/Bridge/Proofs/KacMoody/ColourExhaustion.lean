/-
The shifted 1-morphisms of Rouquier's algebra are exhausted by finite sets of colours.
-/
import Canon.Bridge.Proofs.KacMoody.Colours
import Canon.Bridge.Proofs.KTheory.Exhaustion
import Canon.Bridge.Proofs.QuantumGroup.Cover
import Canon.Lemmas.Bicategory.ShiftedEqToHom

/-!
# Shifted 1-morphisms of Rouquier's algebra along maps of colours

An injective map of colours that respects a Cartan datum gives functors between the categories
of shifted 1-morphisms of Rouquier's algebras. For the inclusions of the finite sets of colours
these functors exhaust the categories of `KacMoody.A` of the whole set of colours.

## Main definitions

* `KacMoody.ShiftedHom`: the category of shifted 1-morphisms between two weights.
* `KacMoody.colourFunctor`: the functor of a map of colours.

## Main statements

* `KacMoody.homExhausted_colourFunctor`, `KacMoody.eventually_exists_colourFunctor_obj`: the
  exhaustion of morphisms and of objects.
-/

universe u u' v w

noncomputable section

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory QuantumGroup Filter

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X]

section Category

variable (C : CartanDatum I) (α : I → X) (h : I → X →+ ℤ) (k : Type w) [CommRing k]
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- The hypotheses under which the relations of Rouquier's algebra are homogeneous. -/
structure IsGradedDatum : Prop where
  coroot_root : ∀ i j, h i (α j) = C.cartan i j
  diag : ∀ i, Q i i = 0
  weighted : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous
    ![C.pairing i i, C.pairing j j] (Q i j) (-(2 * C.pairing i j))

variable {C α h k Q}

/-- Homogeneity of the relations. -/
theorem IsGradedDatum.homogeneous (H : IsGradedDatum C α h k Q) (lam : X) (x y : List (Letter I))
    (ρ : PreCell k (Letter I) (Gen I X (InvGen h))) (hρ : ρ ∈ rel h α k Q lam x y)
    (_ : ρ ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      lam x y) :
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h (invDeg C h)) n :=
  hρ.elim (coreRel_homogeneous (invDeg C h) H.coroot_root
    (isHomogeneous_of_isWeightedHomogeneous C H.weighted) H.diag lam x y)
    (invRel_homogeneous H.coroot_root lam x y)

/-- The datum of a finite set of colours is graded. -/
theorem IsGradedDatum.restrict (H : IsGradedDatum C α h k Q) (s : Finset I) :
    IsGradedDatum (C.restrict s) (fun i => α i) (fun i => h i) k (fun i j => Q i j) where
  coroot_root i j := H.coroot_root i j
  diag i := H.diag i
  weighted i j hij := H.weighted i j fun e => hij (Subtype.ext e)

/-- The grading of Rouquier's algebra by the degrees of its generators. -/
@[instance_reducible]
def IsGradedDatum.grading (H : IsGradedDatum C α h k Q) :
    Bicategory.Grading (PresentedBicategory k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) (rel h α k Q)) :=
  PresentedBicategory.grading (Gen.deg C h (invDeg C h)) H.homogeneous

/-- The category of shifted 1-morphisms between two weights. -/
abbrev ShiftedHom (H : IsGradedDatum C α h k Q) (lam mu : X) : Type u :=
  letI := H.grading
  (Shifted.mk (PresentedBicategory.mk lam) :
      Shifted (PresentedBicategory k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
        (Gen.cod (invCod h)) (rel h α k Q))) ⟶ Shifted.mk (PresentedBicategory.mk mu)

instance (H : IsGradedDatum C α h k Q) (lam mu : X) : Category (ShiftedHom H lam mu) :=
  letI := H.grading
  inferInstance

instance (H : IsGradedDatum C α h k Q) (lam mu : X) : Preadditive (ShiftedHom H lam mu) :=
  letI := H.grading
  inferInstance

end Category

section Map

variable {J : Type u'} (σ : J → I) {C : CartanDatum I} {C' : CartanDatum J} {α : I → X}
  {h : I → X →+ ℤ} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}

/-- A map of colours respects the degrees of the generators. -/
theorem deg_colourGen (hd : ∀ j, C'.d j = C.d (σ j))
    (hcar : ∀ i j, C'.cartan i j = C.cartan (σ i) (σ j))
    (G : Gen J X (InvGen fun j => h (σ j))) :
    Gen.deg C h (invDeg C h) (colourGen σ h G) =
      Gen.deg C' (fun j => h (σ j)) (invDeg C' fun j => h (σ j)) G := by
  rcases G with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
      ⟨⟨i, lam⟩, n⟩ <;>
    simp [colourGen, Gen.dot, Gen.cross, Gen.unit, Gen.counit, Gen.extra, Gen.deg, invDeg, hd,
      hcar]

variable (hd : ∀ j, C'.d j = C.d (σ j)) (hcar : ∀ i j, C'.cartan i j = C.cartan (σ i) (σ j))
  (hσ : Function.Injective σ) (H : IsGradedDatum C α h k Q)
  (H' : IsGradedDatum C' (fun j => α (σ j)) (fun j => h (σ j)) k (fun i j => Q (σ i) (σ j)))
  (lam mu : X)

/-- The functor of shifted 1-morphisms of an injective map of colours. -/
def colourFunctor : ShiftedHom H' lam mu ⥤ ShiftedHom H lam mu :=
  (relabelling_colour σ h α).shiftedFunctor (relabel_mem_rel σ h α k Q hσ)
    (deg_colourGen σ hd hcar) H'.homogeneous H.homogeneous lam mu

/-- The functor of a map of colours is additive. -/
instance colourFunctor_additive : (colourFunctor σ hd hcar hσ H H' lam mu).Additive where
  map_add {_ _ f g} := Subtype.ext
    (map_add ((relabelling_colour σ h α).homMap (relabel_mem_rel σ h α k Q hσ) _ _ _) f.1 g.1)

/-- Relabellings along two composable maps of colours make that along the composite. -/
theorem relabel_colour_comp {K : Type*} (τ : K → J)
    (m : PreCell k (Letter K) (Gen K X (InvGen fun j => h (σ (τ j))))) :
    relabel k (colourLetter σ) (colourGen σ h)
        (relabel k (colourLetter τ) (colourGen τ fun j => h (σ j)) m) =
      relabel k (colourLetter fun j => σ (τ j)) (colourGen (fun j => σ (τ j)) h) m := by
  rw [relabel_relabel, show colourGen σ h ∘ colourGen τ (fun j => h (σ j)) =
    colourGen (fun j => σ (τ j)) h from funext fun G => colourGen_colourGen σ h τ G]
  rfl

variable {lam mu}

/-- The image of a morphism is given by the relabelled diagrams. -/
theorem colourFunctor_map_val {M N : ShiftedHom H' lam mu} (φ : M ⟶ N)
    {m : PreCell k (Letter J) (Gen J X (InvGen fun j => h (σ j)))}
    {hm : m ∈ cells k (act fun j => α (σ j)) (Gen.reg (invReg fun j => h (σ j)))
      (Gen.dom (invDom fun j => h (σ j))) (Gen.cod (invCod fun j => h (σ j))) lam M.1.1 N.1.1}
    (e : φ.1 = Hom₂.mk _ m hm) :
    ((colourFunctor σ hd hcar hσ H H' lam mu).map φ).1 =
      Hom₂.mk _ (relabel k (colourLetter σ) (colourGen σ h) m)
        ((relabelling_colour σ h α).relabel_mem_cells hm) :=
  congrArg ((relabelling_colour σ h α).homMap (relabel_mem_rel σ h α k Q hσ) lam M.1.1 N.1.1) e

/-- A morphism conjugated by equalities of objects is given by the same diagrams. -/
theorem exists_conj_eq_mk {M M' N N' : ShiftedHom H lam mu} (a : M' = M) (b : N = N') (φ : M ⟶ N)
    {m : PreCell k (Letter I) (Gen I X (InvGen h))}
    {hm : m ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) lam
      M.1.1 N.1.1} (e : φ.1 = Hom₂.mk (rel h α k Q) m hm) :
    ∃ hm', (eqToHom a ≫ φ ≫ eqToHom b).1 = Hom₂.mk (rel h α k Q) m hm' := by
  subst a b
  exact ⟨hm, by simpa using e⟩

/-- The functors of two composable maps of colours compose to that of the composite. -/
theorem colourFunctor_comp {K : Type*} (τ : K → J) {C'' : CartanDatum K}
    (hd' : ∀ j, C''.d j = C'.d (τ j)) (hcar' : ∀ i j, C''.cartan i j = C'.cartan (τ i) (τ j))
    (hτ : Function.Injective τ)
    (H'' : IsGradedDatum C'' (fun j => α (σ (τ j))) (fun j => h (σ (τ j))) k
      (fun i j => Q (σ (τ i)) (σ (τ j))))
    (hd'' : ∀ j, C''.d j = C.d (σ (τ j)))
    (hcar'' : ∀ i j, C''.cartan i j = C.cartan (σ (τ i)) (σ (τ j)))
    (hστ : Function.Injective fun j => σ (τ j)) :
    colourFunctor τ hd' hcar' hτ H' H'' lam mu ⋙ colourFunctor σ hd hcar hσ H H' lam mu =
      colourFunctor (fun j => σ (τ j)) hd'' hcar'' hστ H H'' lam mu := by
  refine CategoryTheory.Functor.ext (fun M => Shifted.Hom.ext (Subtype.ext List.map_map) rfl)
    fun M N φ => Subtype.ext ?_
  obtain ⟨m, hm, e⟩ := Hom₂.exists_mk φ.1
  obtain ⟨hm', e'⟩ := exists_conj_eq_mk H _ _ _
    (colourFunctor_map_val (fun j => σ (τ j)) hd'' hcar'' hστ H H'' φ e)
  refine (colourFunctor_map_val σ hd hcar hσ H H' _
    (colourFunctor_map_val τ hd' hcar' hτ H' H'' φ e)).trans (Eq.trans ?_ e'.symm)
  exact Hom₂.mk_congr (relabel_colour_comp σ τ m)

end Map

section Exhaustion

variable {C : CartanDatum I} {α : I → X} {h : I → X →+ ℤ} {k : Type w} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} (H : IsGradedDatum C α h k Q) (lam mu : X)

/-- The functor from the colours of a finite set to all colours. -/
abbrev finiteColourFunctor (s : Finset I) :
    ShiftedHom (H.restrict s) lam mu ⥤ ShiftedHom H lam mu :=
  colourFunctor Subtype.val (fun _ => rfl) (fun _ _ => rfl) Subtype.val_injective H (H.restrict s)
    lam mu

/-- The inclusion of finite sets of colours. -/
abbrev colourIncl {s t : Finset I} (hst : s ≤ t) (i : s) : t := ⟨i, hst i.2⟩

/-- The functor along an inclusion of finite sets of colours. -/
abbrev colourTransition {s t : Finset I} (hst : s ≤ t) :
    ShiftedHom (H.restrict s) lam mu ⥤ ShiftedHom (H.restrict t) lam mu :=
  colourFunctor (colourIncl hst) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ e => Subtype.ext (congrArg (fun i : t => (i : I)) e)) (H.restrict t) (H.restrict s)
    lam mu

omit [AddCommGroup X] in
/-- Two steps of colours are one. -/
theorem map_colourLetter_map {A B : Type*} (σ : B → I) (τ : A → B) (w : List (Letter A)) :
    (w.map (colourLetter τ)).map (colourLetter σ) = w.map (colourLetter (σ ∘ τ)) := by
  rw [List.map_map]
  rfl

/-- The functors of the finite sets of colours are compatible with the transitions. -/
theorem colourTransition_comp_finiteColourFunctor {s t : Finset I} (hst : s ≤ t) :
    colourTransition H lam mu hst ⋙ finiteColourFunctor H lam mu t =
      finiteColourFunctor H lam mu s :=
  colourFunctor_comp _ _ _ _ H (H.restrict t) _ _ _ _ (H.restrict s) (fun _ => rfl)
    (fun _ _ => rfl) _

/-- The compatibility as an isomorphism. -/
def colourTransitionIso {s t : Finset I} (hst : s ≤ t) :
    colourTransition H lam mu hst ⋙ finiteColourFunctor H lam mu t ≅
      finiteColourFunctor H lam mu s :=
  eqToIso (colourTransition_comp_finiteColourFunctor H lam mu hst)

/-- The morphisms of `KacMoody.A` between shifted words, and their vanishing, come from the large
finite sets of colours. -/
theorem homExhausted_colourFunctor :
    KTheory.HomExhausted (F := finiteColourFunctor H lam mu)
      (T := fun hst => colourTransition H lam mu hst)
      (fun hst => colourTransitionIso H lam mu hst) := by
  have hinj : ∀ s : Finset I, Function.Injective (colourLetter (Subtype.val : s → I)) :=
    fun s => colourLetter_injective _ Subtype.val_injective
  have hginj : ∀ s : Finset I, Function.Injective (colourGen (Subtype.val : s → I) h) :=
    fun s => colourGen_injective _ h Subtype.val_injective
  refine ⟨fun s M N u => ?_, fun s M N u hu => ?_⟩
  · obtain ⟨m, hm, hmn, e⟩ := (mem_grading_deg_iff _ H.homogeneous).1 u.2
    filter_upwards [eventually_exists_mem_cells hinj eventually_exists_letter
      (eventually_exists_gen h) (fun t => relabelling_colour _ h α) hm] with t ht hst
    obtain ⟨m₀, hm₀, em⟩ := ht (M.1.1.map (colourLetter (colourIncl hst)))
      (N.1.1.map (colourLetter (colourIncl hst))) (map_colourLetter_map _ _ _)
      (map_colourLetter_map _ _ _)
    have hdeg : m₀ ∈ PreCell.homogeneousPart k
        (Gen.deg (C.restrict t) (fun i : t => h i) (invDeg (C.restrict t) fun i : t => h i))
        (M.2 - N.2) := by
      rw [← retract_relabel (k := k) (hinj t) (hginj t) m₀, em]
      exact retract_mem_homogeneousPart
        (deg_colourGen (C := C) (C' := C.restrict t) (Subtype.val : t → I) (fun _ => rfl)
          fun _ _ => rfl) hmn
    let u' : (colourTransition H lam mu hst).obj M ⟶ (colourTransition H lam mu hst).obj N :=
      ⟨Hom₂.mk _ m₀ hm₀,
        (mem_grading_deg_iff _ (H.restrict t).homogeneous).2 ⟨m₀, hm₀, hdeg, rfl⟩⟩
    refine ⟨u', Subtype.ext ((colourFunctor_map_val Subtype.val (fun _ => rfl) (fun _ _ => rfl)
      Subtype.val_injective H (H.restrict t) u' (m := m₀) (hm := hm₀) rfl).trans ?_)⟩
    have hobj := Functor.congr_obj (colourTransition_comp_finiteColourFunctor H lam mu hst)
    obtain ⟨hm', e'⟩ := exists_conj_eq_mk H (hobj M) (hobj N).symm u (m := m) (hm := hm) e.symm
    refine (Hom₂.mk_congr em).trans (e'.symm.trans ?_)
    exact congrArg Subtype.val (congrArg₂ (fun a b => a ≫ u ≫ b)
      (eqToHom_app (colourTransition_comp_finiteColourFunctor H lam mu hst) M).symm
      (eqToHom_app (colourTransition_comp_finiteColourFunctor H lam mu hst).symm N).symm)
  · obtain ⟨m, hm, e⟩ := Hom₂.exists_mk u.1
    have h0 := Hom₂.mk_eq_zero_iff.1
      ((colourFunctor_map_val Subtype.val (fun _ => rfl) (fun _ _ => rfl)
        Subtype.val_injective H (H.restrict s) u e).symm.trans (congrArg Subtype.val hu))
    filter_upwards [eventually_exists_mem_ideal hinj eventually_exists_letter
      (eventually_exists_gen h) (fun t => relabelling_colour _ h α) hginj
      (eventually_exists_mem_rel h α k Q) h0] with t ht hst
    obtain ⟨m₁, hm₁, em⟩ := ht (M.1.1.map (colourLetter (colourIncl hst)))
      (N.1.1.map (colourLetter (colourIncl hst))) (map_colourLetter_map _ _ _)
      (map_colourLetter_map _ _ _)
    obtain rfl : m₁ = relabel k (colourLetter (colourIncl hst))
        (colourGen (colourIncl hst) fun i : t => h i) m :=
      relabel_injective (hinj t) (hginj t)
        (em.trans (relabel_colour_comp Subtype.val (colourIncl hst) m).symm)
    exact Subtype.ext ((colourFunctor_map_val (colourIncl hst) (fun _ => rfl) (fun _ _ => rfl) _
      (H.restrict t) (H.restrict s) u e).trans (Hom₂.mk_eq_zero_iff.2 hm₁))

/-- Every shifted word comes from the large finite sets of colours. -/
theorem eventually_exists_colourFunctor_obj (M : ShiftedHom H lam mu) :
    ∀ᶠ s in atTop, ∃ N, Nonempty ((finiteColourFunctor H lam mu s).obj N ≅ M) := by
  filter_upwards [eventually_exists_map_eq (A₀ := fun s : Finset I => Letter s)
    eventually_exists_letter M.1.1] with s ⟨w, e⟩
  refine ⟨Shifted.Hom.mk ⟨w, ?_⟩ M.2, ⟨eqToIso (Shifted.Hom.ext (Subtype.ext e) rfl)⟩⟩
  rw [← (relabelling_colour _ h α).wordAct_map, e]
  exact M.1.2

/-- Transitions compose. -/
theorem nonempty_colourTransition_comp {s t t' : Finset I} (hst : s ≤ t) (htt : t ≤ t') :
    Nonempty (colourTransition H lam mu hst ⋙ colourTransition H lam mu htt ≅
      colourTransition H lam mu (hst.trans htt)) :=
  ⟨eqToIso (colourFunctor_comp (C := C.restrict t') (C' := C.restrict t) (α := fun i : t' => α i)
    (h := fun i : t' => h i) (Q := fun i j : t' => Q i j) (colourIncl htt) (fun _ => rfl)
    (fun _ _ => rfl) _ (H.restrict t') (H.restrict t) (colourIncl hst) (C'' := C.restrict s)
    (fun _ => rfl) (fun _ _ => rfl) _ (H.restrict s) (fun _ => rfl) (fun _ _ => rfl) _)⟩

end Exhaustion

end KacMoody
