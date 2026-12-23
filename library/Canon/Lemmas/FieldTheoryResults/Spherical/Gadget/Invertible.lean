/-
The slides along the arrows of the gadget quiver are invertible.
-/
import Canon.Lemmas.FieldTheoryResults.Spherical.Gadget.Squares

/-!
# Invertibility of the slides

An arrow that is the only one into its target, and invertible in a generated representation, stays
an epimorphism after composition, because there are no morphisms from that representation to one
supported at the target; comparing endomorphisms at a generator, it is invertible.

* `FieldTheoryResults.Spherical.Gadget.isIso_edgeSlide`, `isIso_arrowSlide`: the criteria.
* `FieldTheoryResults.Spherical.Gadget.isIso_slides`: all slides of the gadget are invertible.
-/

namespace FieldTheoryResults.Spherical.Gadget

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
open ZeroObject
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxRightLinear Functor.OplaxRightLinear BimoduleCategory

universe w

noncomputable section

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [IsFusion k C.carrier]
  {n : ℕ} {G : C.carrier} {f : Fin n → (G ⊗ G ⟶ G)} {hG : Detects G}
  {Z : FinBimodCat k C C}

attribute [local instance] abelianCarrier Rep.rightAction preservesFiniteColimits_tensorLeft
  imageRightLinear

/-- In a fusion category an epimorphism between objects whose endomorphism spaces have one
dimension is invertible. -/
theorem isIso_of_epi_of_finrank_eq {x y : C.carrier} (t : x ⟶ y) [Epi t]
    (h : Module.finrank k (y ⟶ y) = Module.finrank k (x ⟶ x)) : IsIso t := by
  have := projective_of_isSemisimple_of_isLocallyFinite k y
  let s := Projective.factorThru (𝟙 y) t
  have hs : s ≫ t = 𝟙 y := Projective.factorThru_comp _ _
  let L : (y ⟶ y) →ₗ[k] (x ⟶ x) :=
    { toFun := fun a => t ≫ a ≫ s
      map_add' := fun a b => by simp
      map_smul' := fun r a => by simp }
  have := C.isFiniteAbelian.finite_hom x x
  have := C.isFiniteAbelian.finite_hom y y
  have hL : Function.Injective L := fun a b hab => by
    have hab' := congrArg (fun u => s ≫ u ≫ t) hab
    simpa [L, reassoc_of% hs, hs] using hab'
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 hL (𝟙 x)
  have : Mono t := (SplitMono.mk (a ≫ s) ha).mono
  exact isIso_of_mono_of_epi t

variable (c : Composite (bimodule f hG) Z (bimodule f hG)) (m : Z.carrier)
  [(MonoidalRightAction.actionLeft C.carrier m).IsEquivalence]
  [(MonoidalLeftAction.actionRight C.carrier m).IsEquivalence]

include m in
/-- The endomorphisms of a value of a unit are those of its argument. -/
theorem finrank_end_unitValue (u : Node n) (z : Z.carrier) :
    Module.finrank k ((unitValue c u).obj z ⟶ (unitValue c u).obj z) =
      Module.finrank k (z ⟶ z) := by
  have := isEquivalence_value c m (.node u)
  have := (c.functor.isRightExactBilinear.1 (unitAt (.node u))).1
  have := (c.functor.isRightExactBilinear.1 (unitAt (.node u))).2.1
  exact (LinearEquiv.ofBijective ((unitValue c u).mapLinearMap k : (z ⟶ z) →ₗ[k] _)
    ⟨(unitValue c u).map_injective,
      fun ψ => ⟨(unitValue c u).preimage ψ, (unitValue c u).map_preimage ψ⟩⟩).finrank_eq.symm

omit [IsFusion k C.carrier] [(MonoidalRightAction.actionLeft C.carrier m).IsEquivalence] in
/-- The endomorphisms of an object acting on a generator are its own. -/
theorem finrank_end_actionRight (x : C.carrier) :
    Module.finrank k (x ⊙ₗ m ⟶ x ⊙ₗ m) = Module.finrank k (x ⟶ x) := by
  let F := MonoidalLeftAction.actionRight C.carrier m
  have := (Z.leftAction_bilinear.2 m).1
  have : F.Additive := ⟨fun {_ _ a b} => ((MonoidalLeftAction.curriedAction C.carrier
    Z.carrier).flip.obj m).map_add (f := a) (g := b)⟩
  have : F.Linear k := ⟨fun a r =>
    (Z.leftAction_bilinear.2 m).2.1.map_smul a r⟩
  exact (LinearEquiv.ofBijective (F.mapLinearMap k : (x ⟶ x) →ₗ[k] _)
    ⟨F.map_injective, fun ψ => ⟨F.preimage ψ, F.map_preimage ψ⟩⟩).finrank_eq.symm

include m in
/-- After composition, a morphism out of a node is zero when it kills the arrows into the node,
provided the representation maps to nothing supported at the node. -/
theorem eq_zero_of_kills {P : Rep G f} (u : Node n)
    (hP : ∀ (X : Rep G f), X.IsSupported (.node u) → ∀ ψ : P ⟶ X, ψ.app (.node u) = 0)
    {x : C.carrier} (g : (image c P m).obj (.node u) ⟶ x)
    (hact : ∀ e : GArrow n, ∀ he : e.tgt = u,
      (image c P m).act e ≫ eqToHom (by rw [he]) ≫ g = 0)
    (harr : ∀ e : Arrow n, ∀ he : e.tgt = u,
      (image c P m).arr e ≫ eqToHom (by rw [he]) ≫ g = 0) : g = 0 := by
  have := isEquivalence_image c m
  let θ : Rep G f ⥤ Rep G f := c.functor.functor.flip.obj m
  have := isEquivalence_value c m (.node u)
  let T := (MonoidalLeftAction.actionRight C.carrier m).objPreimage
    ((unitValue c u).objPreimage x)
  let S : Rep G f := unitAt (.node u) ⊙ᵣ T
  have hS : S.IsSupported (.node u) := fun q hq =>
    (tensorRight T).map_isZero
      (Rep.isZero_single_obj (G := G) (f := f) hq (𝟙_ C.carrier))
  have hθS : (θ.obj S).IsSupported (.node u) := isSupported_image c m hS m
  let i : (θ.obj S).obj (.node u) ≅ x :=
    (Rep.ev (.node u)).mapIso (c.functor.balancing (unitAt (.node u)) T m) ≪≫
      (unitValue c u).mapIso ((MonoidalLeftAction.actionRight C.carrier m).objObjPreimageIso _) ≪≫
      (unitValue c u).objObjPreimageIso x
  let φ : θ.obj P ⟶ θ.obj S := Rep.toSupported hθS (g ≫ i.inv)
    (fun e => by
      by_cases he : e.tgt = u
      · subst he
        have h := hact e rfl
        simp only [eqToHom_refl, Category.id_comp] at h
        rw [Rep.spot_self, ← Category.assoc]
        exact (congrArg (· ≫ i.inv) h).trans zero_comp
      · rw [Rep.spot_of_ne _ (by simpa using he), comp_zero])
    (fun e => by
      by_cases he : e.tgt = u
      · subst he
        have h := harr e rfl
        simp only [eqToHom_refl, Category.id_comp] at h
        rw [Rep.spot_self, ← Category.assoc]
        exact (congrArg (· ≫ i.inv) h).trans zero_comp
      · rw [Rep.spot_of_ne _ (by simpa using he), comp_zero])
    (fun v j => by rw [Rep.spot_of_ne _ (by simp), comp_zero])
  have : θ.Additive := (c.functor.isRightExactBilinear.2 m).1
  have h0 : θ.preimage φ = 0 := hS.hom_ext_tgt (hP S hS _)
  have h1 : g ≫ i.inv = 0 := by
    have hφ : φ.app (.node u) = g ≫ i.inv := Rep.toSupported_app ..
    rw [← hφ, ← θ.map_preimage φ, h0, θ.map_zero, Rep.zero_app]
  rw [← cancel_mono i.inv, h1, zero_comp]

variable {P Q : Rep G f}

include m in
/-- A slide along a labelled arrow that is invertible in the representation and the only one
into its target is invertible. -/
theorem isIso_edgeSlide (e : GArrow n) (r : P ⟶ unitAt (.node e.src)) (h : Q ⊙ᵣ G ⟶ P)
    (q : Q ⟶ unitAt (.node e.tgt)) [IsIso (r.app (.node e.src))] [IsIso (h.app (.node e.tgt))]
    [IsIso (q.app (.node e.tgt))] [IsIso (P.act e)]
    (hact : ∀ e', GArrow.tgt e' = e.tgt → e' ≠ e → IsZero (P.obj (.node e'.src)))
    (harr : ∀ e', Arrow.tgt e' = e.tgt → IsZero (P.obj (.node e'.src))) (z : Z.carrier) :
    haveI := isIso_image c m r (p := .node e.src) z
    haveI := isIso_image c m h (p := .node e.tgt) z
    IsIso (edgeSlide c e r h q z) := by
  have hr : ∀ v, IsIso (((c.functor.functor.map r).app v).app (.node e.src)) :=
    fun v => isIso_image c m r v
  have hh : ∀ v, IsIso (((c.functor.functor.map h).app v).app (.node e.tgt)) :=
    fun v => isIso_image c m h v
  have hq : ∀ v, IsIso (((c.functor.functor.map q).app v).app (.node e.tgt)) :=
    fun v => isIso_image c m q v
  have : Epi ((image c P m).act e) := Preadditive.epi_of_cancel_zero _ fun g hg => by
    refine eq_zero_of_kills c m e.tgt (fun X hX ψ => ?_) g (fun e' he => ?_) fun e' he => ?_
    · rw [← cancel_epi (P.act e), ← ψ.comm_act, comp_zero,
        (hX _ fun h => (h ▸ e.depth_lt).false).eq_of_tgt (ψ.app (.node e.src)) 0]
      simp
    · by_cases hee : e' = e
      · subst hee
        simpa using hg
      · exact (Rep.isZero_tensor (isZero_image c m (hact e' he hee) m)).eq_of_src _ _
    · exact (isZero_image c m (harr e' he) m).eq_of_src _ _
  have hm : IsIso (edgeSlide c e r h q m) := by
    have : Epi (edgeSlide c e r h q m) := by
      unfold edgeSlide
      infer_instance
    refine isIso_of_epi_of_finrank_eq _ ?_
    rw [show Module.finrank k ((image c (unitAt (.node e.tgt)) (G ⊙ₗ m)).obj (.node e.tgt) ⟶
        (image c (unitAt (.node e.tgt)) (G ⊙ₗ m)).obj (.node e.tgt)) =
      Module.finrank k (G ⊙ₗ m ⟶ G ⊙ₗ m) from finrank_end_unitValue c m e.tgt _,
      finrank_end_actionRight m G]
    obtain ⟨σ, hσ⟩ := exists_perm c m
    obtain ⟨d, ⟨i⟩, ⟨j⟩⟩ := exists_inverse_image_unitAt m hσ (.node e.src)
    rw [perm_eq m hσ] at i j
    let g := (image c (unitAt (.node e.src)) m).obj (.node e.src)
    have : (tensorRight g).IsEquivalence := Functor.RepresentableBy.isEquivalence_tensorRight_of_iso i j
    exact (LinearEquiv.ofBijective ((tensorRight g).mapLinearMap k : (G ⟶ G) →ₗ[k] _)
      ⟨(tensorRight g).map_injective,
        fun ψ => ⟨(tensorRight g).preimage ψ, (tensorRight g).map_preimage ψ⟩⟩).finrank_eq
  let d := (MonoidalRightAction.actionLeft C.carrier m).objPreimage z
  have hδ : ∀ (X : Rep G f) (p : Vert n) (v : Z.carrier),
      IsIso (lineatorApp c X p v d) := fun X p v =>
    ((Rep.ev p).mapIso (Functor.RightLinear.μᵣIso (C := C.carrier)
      (c.functor.functor.obj X) v d).symm).isIso_hom
  have hmid : IsIso (((c.functor.functor.obj (unitAt (.node e.tgt))).map
      (middleAssocIso G m d).inv).app (.node e.tgt)) :=
    ((Rep.ev _).mapIso ((c.functor.functor.obj (unitAt (.node e.tgt))).mapIso
      (middleAssocIso G m d))).symm.isIso_hom
  have hmd : IsIso (edgeSlide c e r h q (m ⊙ᵣ d)) := by
    have hl := edgeSlide_linear c e r h q m d
    have := hδ (unitAt (.node e.tgt)) (.node e.tgt) (G ⊙ₗ m)
    have := hδ (unitAt (.node e.src)) (.node e.src) m
    have : IsIso (edgeSlide c e r h q m ▷ d) := (whiskerRightIso (@asIso _ _ _ _ _ hm) d).isIso_hom
    have : IsIso (edgeSlide c e r h q (m ⊙ᵣ d) ≫
        ((c.functor.functor.obj (unitAt (.node e.tgt))).map
          (middleAssocIso G m d).inv).app _ ≫
            lineatorApp c (unitAt (.node e.tgt)) (.node e.tgt) (G ⊙ₗ m) d) := by
      rw [hl]
      infer_instance
    exact IsIso.of_isIso_comp_right _
      (((c.functor.functor.obj (unitAt (.node e.tgt))).map (middleAssocIso G m d).inv).app _ ≫
        lineatorApp c (unitAt (.node e.tgt)) (.node e.tgt) (G ⊙ₗ m) d)
  have hn := edgeSlide_naturality c e r h q (generatorIso m z).hom
  have : IsIso (((c.functor.functor.obj (unitAt (.node e.tgt))).map
      (G ⊴ₗ (generatorIso m z).hom)).app (.node e.tgt)) :=
    ((Rep.ev _).mapIso ((c.functor.functor.obj (unitAt (.node e.tgt))).mapIso
      ((MonoidalLeftAction.actionLeft Z.carrier G).mapIso (generatorIso m z)))).isIso_hom
  have : IsIso (G ◁ ((c.functor.functor.obj (unitAt (.node e.src))).map
      (generatorIso m z).hom).app (.node e.src)) :=
    (whiskerLeftIso G ((Rep.ev _).mapIso
      ((c.functor.functor.obj (unitAt (.node e.src))).mapIso (generatorIso m z)))).isIso_hom
  have : IsIso (G ◁ ((c.functor.functor.obj (unitAt (.node e.src))).map
      (generatorIso m z).hom).app (.node e.src) ≫ edgeSlide c e r h q z) := by
    rw [hn]
    infer_instance
  exact IsIso.of_isIso_comp_left (G ◁ ((c.functor.functor.obj (unitAt (.node e.src))).map
      (generatorIso m z).hom).app (.node e.src)) _

include m in
/-- A slide along an unlabelled arrow that is invertible in the representation and the only one
into its target is invertible. -/
theorem isIso_arrowSlide (e : Arrow n) (r : P ⟶ unitAt (.node e.src))
    (h : Q ⊙ᵣ 𝟙_ C.carrier ⟶ P) (q : Q ⟶ unitAt (.node e.tgt)) [IsIso (r.app (.node e.src))]
    [IsIso (h.app (.node e.tgt))] [IsIso (q.app (.node e.tgt))] [IsIso (P.arr e)]
    (hact : ∀ e', GArrow.tgt e' = e.tgt → IsZero (P.obj (.node e'.src)))
    (harr : ∀ e', Arrow.tgt e' = e.tgt → e' ≠ e → IsZero (P.obj (.node e'.src))) (z : Z.carrier) :
    haveI := isIso_image c m r (p := .node e.src) z
    haveI := isIso_image c m h (p := .node e.tgt) z
    IsIso (arrowSlide c e r h q z) := by
  have hr : ∀ v, IsIso (((c.functor.functor.map r).app v).app (.node e.src)) :=
    fun v => isIso_image c m r v
  have hh : ∀ v, IsIso (((c.functor.functor.map h).app v).app (.node e.tgt)) :=
    fun v => isIso_image c m h v
  have hq : ∀ v, IsIso (((c.functor.functor.map q).app v).app (.node e.tgt)) :=
    fun v => isIso_image c m q v
  have hl : ∀ v : Z.carrier, IsIso (((c.functor.functor.obj (unitAt (.node e.tgt))).map
      (λₗ v).hom).app (.node e.tgt)) := fun v =>
    ((Rep.ev _).mapIso ((c.functor.functor.obj (unitAt (.node e.tgt))).mapIso
      (λₗ v : 𝟙_ C.carrier ⊙ₗ v ≅ v))).isIso_hom
  have : Epi ((image c P m).arr e) := Preadditive.epi_of_cancel_zero _ fun g hg => by
    refine eq_zero_of_kills c m e.tgt (fun X hX ψ => ?_) g (fun e' he => ?_) fun e' he => ?_
    · rw [← cancel_epi (P.arr e), ← ψ.comm_arr, comp_zero,
        (hX _ fun h => (h ▸ e.depth_lt).false).eq_of_tgt (ψ.app (.node e.src)) 0]
      simp
    · exact (Rep.isZero_tensor (isZero_image c m (hact e' he) m)).eq_of_src _ _
    · by_cases hee : e' = e
      · subst hee
        simpa using hg
      · exact (isZero_image c m (harr e' he hee) m).eq_of_src _ _
  have hm : IsIso (arrowSlide c e r h q m) := by
    have : Epi (arrowSlide c e r h q m) := by
      unfold arrowSlide
      infer_instance
    exact isIso_of_epi_of_finrank_eq _
      ((finrank_end_unitValue c m e.tgt m).trans (finrank_end_unitValue c m e.src m).symm)
  let d := (MonoidalRightAction.actionLeft C.carrier m).objPreimage z
  have hδ : ∀ (X : Rep G f) (p : Vert n) (v : Z.carrier),
      IsIso (lineatorApp c X p v d) := fun X p v =>
    ((Rep.ev p).mapIso (Functor.RightLinear.μᵣIso (C := C.carrier)
      (c.functor.functor.obj X) v d).symm).isIso_hom
  have hmd : IsIso (arrowSlide c e r h q (m ⊙ᵣ d)) := by
    have := hδ (unitAt (.node e.tgt)) (.node e.tgt) m
    have := hδ (unitAt (.node e.src)) (.node e.src) m
    have : IsIso (arrowSlide c e r h q m ▷ d) := (whiskerRightIso (@asIso _ _ _ _ _ hm) d).isIso_hom
    have : IsIso (arrowSlide c e r h q (m ⊙ᵣ d) ≫
        lineatorApp c (unitAt (.node e.tgt)) (.node e.tgt) m d) := by
      rw [arrowSlide_linear c e r h q m d]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (lineatorApp c (unitAt (.node e.tgt)) (.node e.tgt) m d)
  have hn := arrowSlide_naturality c e r h q (generatorIso m z).hom
  have : IsIso (((c.functor.functor.obj (unitAt (.node e.src))).map
      (generatorIso m z).hom).app (.node e.src)) :=
    ((Rep.ev _).mapIso
      ((c.functor.functor.obj (unitAt (.node e.src))).mapIso (generatorIso m z))).isIso_hom
  have : IsIso (((c.functor.functor.obj (unitAt (.node e.tgt))).map
      (generatorIso m z).hom).app (.node e.tgt)) :=
    ((Rep.ev _).mapIso
      ((c.functor.functor.obj (unitAt (.node e.tgt))).mapIso (generatorIso m z))).isIso_hom
  have : IsIso (((c.functor.functor.obj (unitAt (.node e.src))).map
      (generatorIso m z).hom).app (.node e.src) ≫ arrowSlide c e r h q z) := by
    rw [hn]
    infer_instance
  exact IsIso.of_isIso_comp_left (((c.functor.functor.obj (unitAt (.node e.src))).map
      (generatorIso m z).hom).app (.node e.src)) _

/-- The slides and moves of the gadget are invertible. -/
theorem isIso_slides (z : Z.carrier) :
    IsIso (slideC c m z) ∧ IsIso (slideD c m z) ∧ IsIso (slideD' c m z) ∧ IsIso (moveC c m z) ∧
      ∀ i, IsIso (slideY c m i z) ∧ IsIso (moveY c m i z) ∧ IsIso (moveY' c m i z) := by
  obtain ⟨hS, hS', hC, hD, hD'⟩ := Rep.isIso_to_app G f
  have h0 : IsZero (0 : C.carrier) := isZero_zero _
  have hid : ∀ i : Fin n, IsIso (Rep.Hom.app (𝟙 (unitAt (G := G) (f := f) (.node (.y i))))
      (.node (.y i))) := fun i => inferInstanceAs (IsIso (𝟙 _))
  refine ⟨?_, ?_, ?_, ?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · have : IsIso ((Rep.ofC G f).app (.node .c)) := (λ_ G).isIso_hom
    have : IsIso ((Rep.atS G f).act .uc) := (ρ_ G).isIso_hom
    exact isIso_edgeSlide c m .uc (Rep.toS G f) (Rep.ofC G f) (Rep.toC G f)
      (fun e' he hne => by cases e' <;> first | exact h0 | simp_all)
      (fun e' he => by cases e' <;> first | exact h0 | simp_all) z
  · have : IsIso ((Rep.ofD G f).app (.node .d)) := (λ_ G).isIso_hom
    have : IsIso ((Rep.atS G f).act .ud) := (ρ_ G).isIso_hom
    exact isIso_edgeSlide c m .ud (Rep.toS G f) (Rep.ofD G f) (Rep.toD G f)
      (fun e' he hne => by cases e' <;> first | exact h0 | simp_all)
      (fun e' he => by cases e' <;> first | exact h0 | simp_all) z
  · have : IsIso ((Rep.ofD' G f).app (.node .d')) := (λ_ G).isIso_hom
    have : IsIso ((Rep.atS' G f).act .ud') := (ρ_ G).isIso_hom
    exact isIso_edgeSlide c m .ud' (Rep.toS' G f) (Rep.ofD' G f) (Rep.toD' G f)
      (fun e' he hne => by cases e' <;> first | exact h0 | simp_all)
      (fun e' he => by cases e' <;> first | exact h0 | simp_all) z
  · have : IsIso ((Rep.ofC' G f).app (.node .c)) := (ρ_ (𝟙_ C.carrier)).isIso_hom
    have : IsIso ((Rep.atS' G f).arr .w) := inferInstanceAs (IsIso (𝟙 _))
    exact isIso_arrowSlide c m .w (Rep.toS' G f) (Rep.ofC' G f) (Rep.toC G f)
      (fun e' he => by cases e' <;> first | exact h0 | simp_all)
      (fun e' he hne => by cases e' <;> first | exact h0 | simp_all) z
  · have : IsIso ((Rep.atC G f).act (.a i)) := (ρ_ G).isIso_hom
    have := hid i
    exact isIso_edgeSlide c m (.a i) (Rep.toC G f) (Rep.fromSink (Rep.atC G f) h0 i) (𝟙 _)
      (fun e' he hne => by cases e' <;> first | exact h0 | simp_all)
      (fun e' he => by cases e' <;> exact h0) z
  · have : IsIso ((Rep.atD G f).arr (.b i)) := inferInstanceAs (IsIso (𝟙 _))
    have := hid i
    exact isIso_arrowSlide c m (.b i) (Rep.toD G f) (Rep.fromSink (Rep.atD G f) h0 i) (𝟙 _)
      (fun e' he => by cases e' <;> exact h0)
      (fun e' he hne => by cases e' <;> first | exact h0 | simp_all) z
  · have : IsIso ((Rep.atD' G f).arr (.b' i)) := inferInstanceAs (IsIso (𝟙 _))
    have := hid i
    exact isIso_arrowSlide c m (.b' i) (Rep.toD' G f) (Rep.fromSink (Rep.atD' G f) h0 i) (𝟙 _)
      (fun e' he => by cases e' <;> exact h0)
      (fun e' he hne => by cases e' <;> first | exact h0 | simp_all) z

end

end FieldTheoryResults.Spherical.Gadget
