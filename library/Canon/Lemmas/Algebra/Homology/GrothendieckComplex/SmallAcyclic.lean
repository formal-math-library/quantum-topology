import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.HomologyColimit
import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.Algebra.Homology.Refinements
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Small acyclic subcomplexes

In a Grothendieck abelian category, every map from a given complex `P` to an acyclic complex
`Q` factors through an acyclic subcomplex of `Q` which is a quotient of a complex depending only
on `P`. No cardinals are needed: a set of lifts along an epimorphism is chosen, one for each
subobject of the object to be covered.
-/

open CategoryTheory Category Limits

universe w v u

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- If the image of `q : W ⟶ Y` lies in that of `p : X ⟶ Y`, it lies in the image under `p` of a
family of maps from the separator indexed by the subobjects of an object containing `W`. -/
lemma exists_lifts_indexed_by_subobjects {G : C} (hG : IsSeparator G) {X Y W V : C} (p : X ⟶ Y)
    (q : W ⟶ Y) (m : W ⟶ V) [Mono m]
    (hq : ∃ (W' : C) (π : W' ⟶ W) (_ : Epi π) (f : W' ⟶ X), f ≫ p = π ≫ q)
    [Small.{w} (Subobject V)] [HasCoproduct fun _ : Shrink.{w} (Subobject V) ↦ G] :
    ∃ r : (∐ fun _ : Shrink.{w} (Subobject V) ↦ G) ⟶ X,
      ∀ ⦃T : C⦄ (h : Y ⟶ T), r ≫ p ≫ h = 0 → q ≫ h = 0 := by
  classical
  let S : Subobject V → Prop := fun Z ↦
    ∃ (f : G ⟶ X) (g : G ⟶ W), f ≫ p = g ≫ q ∧ imageSubobject (g ≫ m) = Z
  refine ⟨Sigma.desc fun z ↦ if hz : S ((equivShrink _).symm z) then hz.choose else 0,
    fun T h hr ↦ ?_⟩
  obtain ⟨W', π, _, f₀, hf₀⟩ := hq
  rw [← cancel_epi π, comp_zero]
  refine IsSeparator.def hG _ _ fun a ↦ ?_
  rw [comp_zero]
  let g := a ≫ π
  let Z := imageSubobject (g ≫ m)
  have hz : S Z := ⟨a ≫ f₀, g, by simp [g, hf₀], rfl⟩
  have hf : hz.choose ≫ p ≫ h = 0 := by
    have := Sigma.ι _ (equivShrink _ Z) ≫= hr
    rw [comp_zero, colimit.ι_desc_assoc] at this
    dsimp at this
    simp only [Equiv.symm_apply_apply] at this
    rwa [dif_pos hz] at this
  obtain ⟨g', hg', hZ⟩ := hz.choose_spec
  rw [reassoc_of% hg'] at hf
  -- `g'` factors through the kernel of `q ≫ h`, so `g` does
  have hle : imageSubobject (g' ≫ m) ≤ Subobject.mk (kernel.ι (q ≫ h) ≫ m) :=
    imageSubobject_le_mk _ _ (kernel.lift _ g' hf) (by simp)
  rw [hZ] at hle
  let t := factorThruImageSubobject (g ≫ m) ≫ Subobject.ofLEMk _ _ hle
  have ht : t ≫ kernel.ι (q ≫ h) = g := by
    rw [← cancel_mono m, assoc]
    simp only [t, assoc, Subobject.ofLEMk_comp]
    exact imageSubobject_arrow_comp _
  calc a ≫ π ≫ q ≫ h = g ≫ q ≫ h := (assoc _ _ _).symm
    _ = t ≫ kernel.ι (q ≫ h) ≫ q ≫ h := by rw [← ht, assoc]
    _ = 0 := by simp [kernel.condition]

end CategoryTheory.Abelian

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  (G : C) (X : CochainComplex C ℤ)

/-- The complexes adjoined to `X` to kill the homology of its images in acyclic complexes: for
each `n`, copies of the disc on `G` in degrees `n - 1` and `n`, indexed by the subobjects of
`X.X n`. -/
noncomputable def killCycles (n : ℤ) : CochainComplex C ℤ :=
  HomologicalComplex.evalCompCoyonedaCorepresentative (ComplexShape.up ℤ)
    (∐ fun _ : Shrink.{w} (Subobject (X.X n)) ↦ G) (n - 1)

instance : HasCoproductsOfShape ℤ (CochainComplex C ℤ) :=
  hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{w} ℤ)).symm

instance : HasCoproductsOfShape ℕ (CochainComplex C ℤ) :=
  hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{w} ℕ)).symm

/-- One step of enlarging a complex so that its image in an acyclic complex gains the boundaries
killing the homology of the image of `X`. -/
noncomputable abbrev killCyclesStep : CochainComplex C ℤ :=
  X ⊞ ∐ killCycles.{w} G X

/-- A map from `X` to an acyclic complex extends to `killCyclesStep G X` so that the cycles in
the image of `X` become boundaries of the image of the extension. -/
lemma exists_killCyclesStep (hG : IsSeparator G) {Q : CochainComplex C ℤ} (hQ : Q.Acyclic)
    (φ : X ⟶ Q) :
    ∃ ψ : killCyclesStep.{w} G X ⟶ Q, biprod.inl ≫ ψ = φ ∧
      ∀ (n : ℤ) ⦃T : C⦄ (h : Q.X n ⟶ T), ψ.f (n - 1) ≫ Q.d (n - 1) n ≫ h = 0 →
        kernel.ι (φ.f n ≫ Q.d n (n + 1)) ≫ φ.f n ≫ h = 0 := by
  have key (n : ℤ) : ∃ r : killCycles.{w} G X n ⟶ Q, ∀ ⦃T : C⦄ (h : Q.X n ⟶ T),
      r.f (n - 1) ≫ Q.d (n - 1) n ≫ h = 0 →
        kernel.ι (φ.f n ≫ Q.d n (n + 1)) ≫ φ.f n ≫ h = 0 := by
    obtain ⟨r, hr⟩ := Abelian.exists_lifts_indexed_by_subobjects.{w} hG (Q.d (n - 1) n)
      (kernel.ι (φ.f n ≫ Q.d n (n + 1)) ≫ φ.f n) (kernel.ι _) (by
        obtain ⟨A', π, hπ, x, hx⟩ :=
          (Q.exactAt_iff_exact_up_to_refinements (n - 1) n (n + 1) (by simp) (by simp)).1 (hQ n)
            (kernel.ι (φ.f n ≫ Q.d n (n + 1)) ≫ φ.f n) (by rw [assoc, kernel.condition])
        exact ⟨A', π, hπ, x, hx.symm⟩)
    let e := (HomologicalComplex.evalCompCoyonedaCorepresentable (ComplexShape.up ℤ)
      (∐ fun _ : Shrink.{w} (Subobject (X.X n)) ↦ G) (n - 1)).homEquiv (Y := Q)
    refine ⟨e.symm r, fun T h hh ↦ ?_⟩
    have hn := (e.apply_symm_apply r).symm.trans
      ((HomologicalComplex.evalCompCoyonedaCorepresentable (ComplexShape.up ℤ)
        (∐ fun _ : Shrink.{w} (Subobject (X.X n)) ↦ G) (n - 1)).homEquiv_eq (e.symm r))
    simpa only [assoc] using hr h ((congrArg (· ≫ Q.d (n - 1) n ≫ h) hn).trans
      ((assoc _ _ _).trans ((congrArg (_ ≫ ·) hh).trans comp_zero)))
  choose r hr using key
  refine ⟨biprod.desc φ (Sigma.desc r), biprod.inl_desc _ _, fun n T h hh ↦ hr n h ?_⟩
  have hn : Sigma.ι (killCycles.{w} G X) n ≫ biprod.inr ≫ biprod.desc φ (Sigma.desc r) = r n := by
    simp
  rw [← hn, HomologicalComplex.comp_f, HomologicalComplex.comp_f, assoc, assoc]
  erw [hh]
  simp

/-- The complexes obtained from `X` by iterating `killCyclesStep`. -/
noncomputable def killCyclesSeq : ℕ → CochainComplex C ℤ
  | 0 => X
  | k + 1 => killCyclesStep.{w} G (killCyclesSeq k)

/-- The complex of which the small acyclic subcomplexes are quotients. -/
noncomputable abbrev acyclicBound : CochainComplex C ℤ :=
  ∐ killCyclesSeq.{w} G X

variable {G X}

omit [IsGrothendieckAbelian.{w} C] in
/-- If the boundaries of the larger image contain the cycles of the smaller one, the inclusion
of images is zero on homology. -/
lemma homologyMap_eq_zero_of_kills {X' Q T T' : CochainComplex C ℤ} {φ : X ⟶ Q} {ψ : X' ⟶ Q}
    (e : X ⟶ T) [Epi e] (t : T ⟶ Q) [Mono t] (he : e ≫ t = φ)
    (e' : X' ⟶ T') (t' : T' ⟶ Q) [Mono t'] (he' : e' ≫ t' = ψ)
    (a : T ⟶ T') (ha : a ≫ t' = t) (n : ℤ)
    (h : ∀ ⦃S : C⦄ (h : Q.X n ⟶ S), ψ.f (n - 1) ≫ Q.d (n - 1) n ≫ h = 0 →
        kernel.ι (φ.f n ≫ Q.d n (n + 1)) ≫ φ.f n ≫ h = 0) :
    HomologicalComplex.homologyMap a n = 0 := by
  rw [← cancel_epi (T.homologyπ n), HomologicalComplex.homologyπ_naturality, comp_zero,
    T'.comp_homologyπ_eq_zero_iff_up_to_refinements (n - 1) n (by simp)]
  -- lift the tautological cycle of `T` to `X`
  obtain ⟨A₁, π₁, _, x, hx⟩ := surjective_up_to_refinements_of_epi (e.f n) (T.iCycles n)
  have hx' : x ≫ φ.f n ≫ Q.d n (n + 1) = 0 := by
    rw [← he, HomologicalComplex.comp_f, assoc, ← reassoc_of% hx, t.comm]
    simp
  let ρ := ψ.f (n - 1) ≫ Q.d (n - 1) n
  have hz : x ≫ φ.f n ≫ cokernel.π ρ = 0 := by
    have := h (cokernel.π ρ) (by simpa [ρ] using cokernel.condition ρ)
    rw [← kernel.lift_ι (φ.f n ≫ Q.d n (n + 1)) x hx', assoc, this, comp_zero]
  obtain ⟨A₂, π₂, _, y, hy⟩ := (ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk ρ (cokernel.π ρ) (cokernel.condition ρ))
    (cokernelIsCokernel ρ)).exact_up_to_refinements (x ≫ φ.f n) (by simpa using hz)
  refine ⟨A₂, π₂ ≫ π₁, inferInstance, y ≫ e'.f (n - 1), ?_⟩
  rw [← cancel_mono (T'.iCycles n), ← cancel_mono (t'.f n)]
  simp only [assoc, HomologicalComplex.cyclesMap_i_assoc, HomologicalComplex.toCycles_i_assoc]
  rw [← HomologicalComplex.comp_f, ha, reassoc_of% hx, ← HomologicalComplex.comp_f, he,
    ← t'.comm, ← HomologicalComplex.comp_f_assoc, he']
  exact hy

variable (G X) in
/-- Every map to an acyclic complex factors through an acyclic subcomplex which is a quotient of
the bound of its source. -/
theorem exists_small_acyclic_subcomplex (hG : IsSeparator G) {Q : CochainComplex C ℤ}
    (hQ : Q.Acyclic) (φ : X ⟶ Q) :
    ∃ (T : CochainComplex C ℤ) (t : T ⟶ Q) (e : acyclicBound.{w} G X ⟶ T),
      Mono t ∧ Epi e ∧ T.Acyclic ∧ ∃ a : X ⟶ T, a ≫ t = φ := by
  choose ext hext hkill using
    fun (Y : CochainComplex C ℤ) (ψ : Y ⟶ Q) ↦ exists_killCyclesStep.{w} G Y hG hQ ψ
  let φs : ∀ k, killCyclesSeq.{w} G X k ⟶ Q := fun k ↦
    Nat.rec (motive := fun k ↦ killCyclesSeq.{w} G X k ⟶ Q) φ (fun j ψ ↦ ext _ ψ) k
  have hφs (k : ℕ) :
      biprod.inl ≫ (show killCyclesStep.{w} G (killCyclesSeq.{w} G X k) ⟶ Q from φs (k + 1)) =
        φs k := hext _ _
  let a (k : ℕ) : image (φs k) ⟶ image (φs (k + 1)) :=
    image.lift
      { I := image (φs (k + 1))
        m := image.ι (φs (k + 1))
        e := biprod.inl ≫ factorThruImage (φs (k + 1))
        fac := (assoc _ _ _).trans
          ((congrArg (biprod.inl ≫ ·) (image.fac (φs (k + 1)))).trans (hφs k)) }
  have ha (k : ℕ) : a k ≫ image.ι (φs (k + 1)) = image.ι (φs k) := image.lift_fac _
  let F : ℕ ⥤ CochainComplex C ℤ := Functor.ofSequence (X := fun k ↦ image (φs k)) a
  let α : F ⟶ (Functor.const ℕ).obj Q := NatTrans.ofSequence (fun k ↦ image.ι (φs k)) (fun k ↦ by
    dsimp [F]
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact (ha k).trans (comp_id _).symm)
  have : IsFiltered (AsSmall.{w} ℕ) := IsFiltered.of_equivalence AsSmall.equiv
  have : HasColimitsOfShape ℕ C :=
    hasColimitsOfShape_of_equivalence (AsSmall.equiv (C := ℕ)).symm
  have : HasExactColimitsOfShape ℕ C :=
    HasExactColimitsOfShape.of_domain_equivalence C (AsSmall.equiv.{0, 0, w} (C := ℕ)).symm
  have : IsConnected ℕ := IsFiltered.isConnected ℕ
  refine ⟨colimit F, colimit.desc F ⟨Q, α⟩,
    Sigma.desc fun k ↦ factorThruImage (φs k) ≫ colimit.ι F k, ?_, ?_, fun n ↦ ?_,
    factorThruImage (φs 0) ≫ colimit.ι F 0, ?_⟩
  · have : ∀ k, Mono (α.app k) := fun k ↦ inferInstanceAs (Mono (image.ι (φs k)))
    have := NatTrans.mono_of_mono_app α
    have := HasExactColimitsOfShape.preservesFiniteLimits (J := ℕ)
      (C := CochainComplex C ℤ)
    exact colim.map_mono' α (colimit.isColimit F) (isColimitConstCocone ℕ Q) _
      (fun k ↦ (colimit.ι_desc _ k).trans (comp_id _).symm)
  · constructor
    intro Z g₁ g₂ h
    refine colimit.hom_ext fun k ↦ (cancel_epi (factorThruImage (φs k))).1 ?_
    have hk := Sigma.ι _ k ≫= h
    rw [Sigma.ι_desc_assoc, Sigma.ι_desc_assoc] at hk
    exact ((assoc _ _ _).symm.trans hk).trans (assoc _ _ _)
  · refine HomologicalComplex.exactAt_of_isColimit (colimit.isColimit F) n fun k ↦
      ⟨k + 1, homOfLE (Nat.le_succ k), ?_⟩
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact homologyMap_eq_zero_of_kills (factorThruImage (φs k)) (image.ι _) (image.fac _)
      (factorThruImage (φs (k + 1))) (image.ι _) (image.fac _) (a k) (ha k) n
      (hkill _ (φs k) n)
  · exact (assoc _ _ _).trans
      ((congrArg (fun g ↦ factorThruImage (φs 0) ≫ g) (colimit.ι_desc _ 0)).trans
        (image.fac (φs 0)))

end CochainComplex
