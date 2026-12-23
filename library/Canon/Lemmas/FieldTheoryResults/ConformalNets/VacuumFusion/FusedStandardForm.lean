/-
The standard form of a fused defect on the fusion of two vacuum sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Unique
import Canon.Lemmas.VonNeumann.StandardForm.GeneratedCone

/-!
# The `1 ⊠ 1` isomorphism as the canonical unitary of two standard forms

The vacuum sectors `H₀(D)` and `H₀(E)` of two defects are the standard spaces `L²(D)` and `L²(E)`.
Their fusion over the middle net is a standard space of the fused defect `D ⊛ E`, with the
conjugation `ξ ⊠ η ↦ J ξ ⊠ J η` and the cone that the products of positive vectors generate. So
there is a canonical unitary from it to `L²(D ⊛ E)`, and this is the `1 ⊠ 1` isomorphism.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsFusedStandardForm`: the standard form on the fusion.
* `FieldTheoryResults.ConformalNets.IsStandardIsomorphism`: its canonical unitary to `L²(D ⊛ E)`.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isFusedStandardForm`: the fusion is a standard form.
* `FieldTheoryResults.ConformalNets.isPositiveUnitary_iff`: its canonical unitary is the positive unitary.
* `FieldTheoryResults.ConformalNets.VacuumFusion.isStandardIsomorphism_iff`: it is the `1 ⊠ 1` isomorphism.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet
open scoped ComplexOrder

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The products `ξ ⊠ η` of positive vectors in the fusion of two vacuum sectors. The quarter turn
gives the middle space its cone. -/
def positiveProducts (O : Operations) {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) :
    Set (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space :=
  {v | ∃ (R : (O.middle B).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity B)).space)
    (ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule)
    (η : (O.vacuum E).sector.space),
      IsQuarterRotation (O.middle B) (O.standard (Defect.identity B)) R ∧
        IsPositiveVector R (O.vacuumIso D) ξ ∧ (O.vacuumIso E).symm η ∈ (O.standard E).cone ∧
          (O.horizontalFusion (O.vacuum D) (O.vacuum E)).iso
            ((O.horizontalFusion (O.vacuum D) (O.vacuum E)).product.tmul ξ η) = v}

/-- The fusion of the standard forms `L²(D)` and `L²(E)` is the standard form `T` of the algebra of
the fused defect on the upper half circle. The unitary `W` reads its space as the fusion of the two
vacuum sectors. -/
structure IsFusedStandardForm (O : Operations) {A B C : FiniteNet} (D : Defect A B)
    (E : Defect B C) (T : StandardForm ((O.comp D E).net.alg BiInterval.standard).alg)
    (W : T.space ≃ₗᵢ[ℂ] (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space) : Prop where
  /-- The two actions are those of the two halves of the circle on the fusion. -/
  isBimoduleUnitary : IsBimoduleUnitary T.toBimodule
    (O.horizontal (O.vacuum D) (O.vacuum E)).sector.toBimodule W
  /-- The conjugation sends `ξ ⊠ η` to `J ξ ⊠ J η`. -/
  map_J : ∀ (R : (O.middle B).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity B)).space)
    (ξ ξ' : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule)
    (η : (O.standard E).space),
    IsQuarterRotation (O.middle B) (O.standard (Defect.identity B)) R →
      (∀ v, ξ'.1 (R.symm ((O.standard (Defect.identity B)).J (R v))) =
        O.vacuumIso D ((O.standard D).J ((O.vacuumIso D).symm (ξ.1 v)))) →
      W (T.J (W.symm ((O.horizontalFusion (O.vacuum D) (O.vacuum E)).iso
        ((O.horizontalFusion (O.vacuum D) (O.vacuum E)).product.tmul ξ (O.vacuumIso E η))))) =
        (O.horizontalFusion (O.vacuum D) (O.vacuum E)).iso
          ((O.horizontalFusion (O.vacuum D) (O.vacuum E)).product.tmul ξ'
            (O.vacuumIso E ((O.standard E).J η)))
  /-- The cone is the closed convex hull of the vectors `x J x J (ξ ⊠ η)` for positive `ξ` and
  `η`. -/
  cone_eq : T.cone = closure (convexHull ℝ (T.coneGenerators (W ⁻¹' positiveProducts O D E)))

/-- `f` is the isomorphism of Conformal nets III, Theorem 6.2, from `H₀(D) ⊠ H₀(E)` to
`H₀(D ⊛ E)`: the canonical unitary between two standard forms of the algebra of `D ⊛ E` on the upper
half circle, the fusion of `L²(D)` and `L²(E)` and the chosen one. -/
def IsStandardIsomorphism (O : Operations) {A B C : FiniteNet} (D : Defect A B) (E : Defect B C)
    (f : (⟨A, C, O.comp D E, O.comp D E, O.horizontal (O.vacuum D) (O.vacuum E)⟩ : SectorObj) ⟶
      ⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩) : Prop :=
  (SectorObj.upperFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map f = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj)) ∧
    ∃ T W U, IsFusedStandardForm O D E T W ∧
      IsCanonicalUnitary T (O.standard (O.comp D E)) (NormalStarAlgHom.id _) U ∧
        ∀ v, f.toCLM (W v) = O.vacuumIso (O.comp D E) (U v)

variable {O : Operations} {A B C : FiniteNet} {D : Defect A B} {E : Defect B C}
  {f : (⟨A, C, O.comp D E, O.comp D E, O.horizontal (O.vacuum D) (O.vacuum E)⟩ : SectorObj) ⟶
    ⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩}

/-- A unitary reads a total set as a total set. -/
theorem dense_span_preimage {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (W : H ≃ₗᵢ[ℂ] K) {P : Set K}
    (hP : Dense (Submodule.span ℂ P : Set K)) : Dense (Submodule.span ℂ (W ⁻¹' P) : Set H) := by
  refine (W.symm.surjective.denseRange.dense_image W.symm.continuous hP).mono ?_
  rintro _ ⟨w, hw, rfl⟩
  refine (Submodule.map_span_le W.symm.toLinearEquiv.toLinearMap _ _).2 (fun v hv => ?_)
    (Submodule.mem_map_of_mem hw)
  exact Submodule.subset_span ((congrArg (· ∈ P) (W.apply_symm_apply v)).mpr hv)

/-- Products of positive vectors are total. -/
theorem dense_positiveProducts :
    Dense (Submodule.span ℂ (positiveProducts O D E) :
      Set (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space) := by
  obtain ⟨R, hR⟩ := exists_isQuarterRotation B.isConformal (O.middle B)
    (O.standard (Defect.identity B))
  obtain ⟨-, -, -, hd, -⟩ := Operations.exists_turnedPresentation D E hR
    (O.horizontalFusion (O.vacuum D) (O.vacuum E)).product
  let u := (O.horizontalFusion (O.vacuum D) (O.vacuum E)).iso
  refine (dense_span_preimage u.symm hd).mono (Submodule.span_mono ?_)
  rintro v ⟨ξ, η, hξ, hη, e⟩
  exact ⟨R, ξ, η, hR, hξ, hη, (congrArg u e).trans (u.apply_symm_apply v)⟩

/-- A unitary morphism of sectors over the identities of the two defects is a unitary of
bimodules. -/
theorem isBimoduleUnitary_of_hom {F : Defect A C} {X Y : DefectSector F F}
    {T : (⟨A, C, F, F, X⟩ : SectorObj) ⟶ ⟨A, C, F, F, Y⟩}
    (hu : SectorObj.upperFunctor.map T = 𝟙 (⟨A, C, F⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map T = 𝟙 (⟨A, C, F⟩ : DefectObj))
    {W : X.sector.space ≃ₗᵢ[ℂ] Y.sector.space} (hW : ∀ v, T.toCLM v = W v) :
    IsBimoduleUnitary X.sector.toBimodule Y.sector.toBimodule W := by
  refine ⟨fun x v => ?_, fun y v => ?_⟩
  · have h := DFunLike.congr_fun ((T.comm_upper _ BiInterval.isUpper_standard x).trans
      (congrArg (fun y => Y.sector.upper _ BiInterval.isUpper_standard y ∘L T.toCLM)
        (congrArg (fun q : DefectHom _ _ => q.iso.hom _ x) hu :))) v
    exact (hW _).symm.trans (h.trans (congrArg _ (hW v)))
  · have h := DFunLike.congr_fun ((T.comm_lower _ BiInterval.isLower_standard_reverse
      (F.net.map BiInterval.standard.flip y)).trans
      (congrArg (fun y => Y.sector.lower _ BiInterval.isLower_standard_reverse y ∘L T.toCLM)
        (congrArg (fun q : DefectHom _ _ => q.iso.hom _ (F.net.map BiInterval.standard.flip y))
          hl :))) v
    exact (hW _).symm.trans (h.trans (congrArg _ (hW v)))

/-- A positive unitary sends products of positive vectors into the cone. -/
theorem IsPositiveUnitary.mem_cone (h : IsPositiveUnitary O D E f) {v}
    (hv : v ∈ positiveProducts O D E) :
    (O.vacuumIso (O.comp D E)).symm (f.toCLM v) ∈ (O.standard (O.comp D E)).cone := by
  obtain ⟨R, ξ, η, hR, hξ, hη, rfl⟩ := hv
  exact h.2.2 R ξ η hR hξ hη

/-- There is a product of positive vectors. -/
theorem nonempty_positiveProducts : (positiveProducts O D E).Nonempty := by
  obtain ⟨R, hR⟩ := exists_isQuarterRotation B.isConformal (O.middle B)
    (O.standard (Defect.identity B))
  refine ⟨_, R, 0, 0, hR, fun {P} _ y z v _ w _ => ?_, ?_, rfl⟩
  · refine (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_)
    have h : ((O.vacuumIso D).symm.toContinuousLinearEquiv :
        (O.vacuum D).sector.space →L[ℂ] (O.standard D).space) ∘L
          (0 : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule).1 ∘L
            (R.symm.toContinuousLinearEquiv : (O.standard (Defect.identity B)).space →L[ℂ]
              (O.middle B).space) = 0 := ContinuousLinearMap.ext fun v =>
        map_zero (O.vacuumIso D).symm
    rw [h, zero_apply, inner_zero_right]
  · rw [map_zero]
    exact StandardForm.zero_mem_cone _

/-- **The fusion of the two standard spaces is a standard space of the fused defect**, which a
positive unitary identifies with the chosen one. -/
theorem IsPositiveUnitary.exists_isFusedStandardForm (h : IsPositiveUnitary O D E f) :
    ∃ W, IsFusedStandardForm O D E (O.standard (O.comp D E)) W ∧
      ∀ v, f.toCLM (W v) = O.vacuumIso (O.comp D E) v := by
  obtain ⟨W₀, hW₀⟩ := h.2.1
  have hb := isBimoduleUnitary_of_hom h.1.1 h.1.2 hW₀
  have hs := O.isBimoduleUnitary_vacuumIso (O.comp D E)
  let W := (O.vacuumIso (O.comp D E)).trans W₀.symm
  have hW : ∀ v, f.toCLM (W v) = O.vacuumIso (O.comp D E) v := fun v =>
    (hW₀ _).trans (W₀.apply_symm_apply _)
  refine ⟨W, ⟨⟨fun x v => W₀.injective ?_, fun y v => W₀.injective ?_⟩, fun R ξ ξ' η hR hξ => ?_,
    (StandardForm.closure_convexHull_coneGenerators ?_ (fun v hv => ?_) ?_).symm⟩, hW⟩
  · refine (W₀.apply_symm_apply _).trans ((hs.1 x v).trans ?_)
    exact (congrArg _ (W₀.apply_symm_apply _).symm).trans (hb.1 x _).symm
  · refine (W₀.apply_symm_apply _).trans ((hs.2 y v).trans ?_)
    exact (congrArg _ (W₀.apply_symm_apply _).symm).trans (hb.2 y _).symm
  · obtain ⟨c, hc, hp, e⟩ := h.exists_presentation hR
    obtain ⟨c', hc', hp', hd, hJ⟩ := Operations.exists_turnedPresentation D E hR
      (O.horizontalFusion (O.vacuum D) (O.vacuum E)).product
    have key : ∀ ξ η, W₀ ((O.horizontalFusion (O.vacuum D) (O.vacuum E)).iso
        ((O.horizontalFusion (O.vacuum D) (O.vacuum E)).product.tmul ξ η)) =
          c' ((O.horizontalFusion (O.vacuum D) (O.vacuum E)).product.tmul ξ η) := fun ξ η =>
      (hW₀ _).symm.trans ((e _).trans (hp.unique hs hp' hd ξ η))
    obtain ⟨ξ'', h₁, h₂⟩ := hJ ξ (O.vacuumIso E η)
    obtain rfl : ξ'' = ξ' := Subtype.ext <| ContinuousLinearMap.ext fun v => by
      have hv : R.symm ((O.standard (Defect.identity B)).J
          (R (R.symm ((O.standard (Defect.identity B)).J (R v))))) = v := by
        rw [R.apply_symm_apply, StandardForm.J_J, R.symm_apply_apply]
      rw [← hv, h₁, hξ]
    rw [LinearIsometryEquiv.symm_apply_apply] at h₂
    refine W₀.injective ((W₀.apply_symm_apply _).trans (Eq.trans ?_ (key _ _).symm))
    refine Eq.trans ?_ h₂.symm
    exact congrArg (fun w => O.vacuumIso (O.comp D E) ((O.standard (O.comp D E)).J
      ((O.vacuumIso (O.comp D E)).symm w))) (key _ _)
  · obtain ⟨v, hv⟩ := nonempty_positiveProducts (O := O) (D := D) (E := E)
    exact ⟨W.symm v, (congrArg (· ∈ positiveProducts O D E) (W.apply_symm_apply v)).mpr hv⟩
  · have hm := h.mem_cone hv
    rwa [hW, LinearIsometryEquiv.symm_apply_apply] at hm
  · exact dense_span_preimage W dense_positiveProducts

variable {T : StandardForm ((O.comp D E).net.alg BiInterval.standard).alg}
  {W : T.space ≃ₗᵢ[ℂ] (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space}
  {U : T.space ≃ₗᵢ[ℂ] (O.standard (O.comp D E)).space}

/-- Products of positive vectors lie in the cone of the fused standard form. -/
theorem IsFusedStandardForm.mem_cone (h : IsFusedStandardForm O D E T W) {v : T.space}
    (hv : W v ∈ positiveProducts O D E) : v ∈ T.cone := by
  rw [h.cone_eq]
  refine subset_closure (subset_convexHull ℝ _ ⟨v, hv, 1, ?_⟩)
  simp only [map_one, one_apply_eq_self, StandardForm.J_J]

/-- **A positive unitary is the canonical unitary from the fused standard form to that of the
composite defect.** -/
theorem IsPositiveUnitary.apply_eq (hf : IsPositiveUnitary O D E f)
    (h : IsFusedStandardForm O D E T W)
    (hU : IsCanonicalUnitary T (O.standard (O.comp D E)) (NormalStarAlgHom.id _) U) (v : T.space) :
    f.toCLM (W v) = O.vacuumIso (O.comp D E) (U v) := by
  obtain ⟨W₀, hW₀⟩ := hf.2.1
  have hb := isBimoduleUnitary_of_hom hf.1.1 hf.1.2 hW₀
  have hs := O.isBimoduleUnitary_vacuumIso (O.comp D E)
  let z := U.symm.trans (W.trans (W₀.trans (O.vacuumIso (O.comp D E)).symm))
  have hz : ∀ v, O.vacuumIso (O.comp D E) (z v) = W₀ (W (U.symm v)) :=
    fun v => (O.vacuumIso (O.comp D E)).apply_symm_apply _
  have key := eq_self_of_commute_of_mem_cone (O.standard (O.comp D E)) z.toLinearIsometry
    (fun x v => (O.vacuumIso (O.comp D E)).injective ?_)
    (P := U.symm ⁻¹' (W ⁻¹' positiveProducts O D E)) (fun v hv => ⟨?_, ?_⟩)
    (dense_span_preimage _ (dense_span_preimage _ dense_positiveProducts)) (U v)
  · have e := (hz (U v)).symm.trans (congrArg (O.vacuumIso (O.comp D E)) key)
    rw [U.symm_apply_apply] at e
    exact (hW₀ _).trans e
  · have e : U.symm ((O.standard (O.comp D E)).rep x v) = T.rep x (U.symm v) := U.injective <| by
      rw [U.apply_symm_apply, hU.1, U.apply_symm_apply]
      rfl
    refine (hz _).trans ((congrArg (fun w => W₀ (W w)) e).trans
      ((congrArg W₀ (h.isBimoduleUnitary.1 x _)).trans ((hb.1 x _).trans ?_)))
    exact (congrArg _ (hz v).symm).trans (hs.1 x (z v)).symm
  · exact (congrArg (· ∈ (O.standard (O.comp D E)).cone) (U.apply_symm_apply v)).mp
      ((hU.2 _).1 (h.mem_cone hv))
  · exact (congrArg (fun w => (O.vacuumIso (O.comp D E)).symm w ∈ (O.standard (O.comp D E)).cone)
      (hW₀ _)).mp (hf.mem_cone hv)

/-- **The positive unitary is the isomorphism of Conformal nets III, Theorem 6.2**: the canonical
unitary from the fusion of `L²(D)` and `L²(E)`, a standard space of the fused defect, to
`L²(D ⊛ E)`. -/
theorem isPositiveUnitary_iff : IsPositiveUnitary O D E f ↔ IsStandardIsomorphism O D E f := by
  refine ⟨fun h => ?_, fun ⟨hb, T, W, U, hT, hU, h⟩ => ⟨hb,
    ⟨W.symm.trans (U.trans (O.vacuumIso (O.comp D E))), fun v => ?_⟩, fun R ξ η hR hξ hη => ?_⟩⟩
  · obtain ⟨W, hW, e⟩ := h.exists_isFusedStandardForm
    exact ⟨h.1, _, W, LinearIsometryEquiv.refl ℂ _, hW, isCanonicalUnitary_id _, e⟩
  · exact (congrArg f.toCLM (W.apply_symm_apply v)).symm.trans (h _)
  · let v := (O.horizontalFusion (O.vacuum D) (O.vacuum E)).iso
      ((O.horizontalFusion (O.vacuum D) (O.vacuum E)).product.tmul ξ η)
    have hv : W (W.symm v) ∈ positiveProducts O D E :=
      (W.apply_symm_apply v).symm ▸ ⟨R, ξ, η, hR, hξ, hη, rfl⟩
    have e : (O.vacuumIso (O.comp D E)).symm (f.toCLM v) = U (W.symm v) := by
      rw [← (O.vacuumIso (O.comp D E)).symm_apply_apply (U (W.symm v)), ← h, W.apply_symm_apply]
    exact (congrArg (· ∈ (O.standard (O.comp D E)).cone) e).mpr ((hU.2 _).1 (hT.mem_cone hv))

variable (O D E) in
/-- There is a positive unitary. -/
theorem exists_isPositiveUnitary : ∃ f, IsPositiveUnitary O D E f := by
  obtain ⟨R, hR⟩ := exists_isQuarterRotation B.isConformal (O.middle B)
    (O.standard (Defect.identity B))
  let r := O.horizontalFusion (O.vacuum D) (O.vacuum E)
  obtain ⟨p, hp, hpos, -, -⟩ := Operations.exists_turnedPresentation D E hR r.product
  obtain ⟨e, hu, hl, he⟩ := exists_fusionComparison r
    (⟨_, p, hp⟩ : HorizontalFusion _ _ _ _ _ (O.vacuum (O.comp D E)).sector)
  have key : ∀ ξ η, e.hom.toCLM (r.iso (r.product.tmul ξ η)) = p (r.product.tmul ξ η) :=
    fun ξ η => he.id_tmul ξ ξ (fun _ => rfl) η
  let W := r.iso.symm.trans p
  have h : e.hom.toCLM = (W.toContinuousLinearEquiv : _ →L[ℂ] _) :=
    HorizontalFusion.ext_tmul r fun ξ η => (key ξ η).trans
      (congrArg p (r.iso.symm_apply_apply _).symm)
  refine ⟨e.hom, ⟨hu, hl⟩, ⟨W, DFunLike.congr_fun h⟩, fun R' ξ η hR' hξ hη => ?_⟩
  obtain rfl := hR.unique B.isConformal hR'
  exact (congrArg (fun v => (O.vacuumIso (O.comp D E)).symm v ∈ (O.standard (O.comp D E)).cone)
    (key ξ η)).mpr (hpos ξ η hξ hη)

variable (O D E) in
/-- **The fusion of two standard forms is a standard form of the fused defect.** -/
theorem exists_isFusedStandardForm : ∃ T W, IsFusedStandardForm O D E T W := by
  obtain ⟨f, hf⟩ := exists_isPositiveUnitary O D E
  obtain ⟨W, hW, -⟩ := hf.exists_isFusedStandardForm
  exact ⟨_, W, hW⟩

/-- **The fused standard form is unique**, up to the canonical unitary. -/
theorem IsFusedStandardForm.isCanonicalUnitary
    {T' : StandardForm ((O.comp D E).net.alg BiInterval.standard).alg}
    {W' : T'.space ≃ₗᵢ[ℂ] (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space}
    (h : IsFusedStandardForm O D E T W) (h' : IsFusedStandardForm O D E T' W') :
    IsCanonicalUnitary T T' (NormalStarAlgHom.id _) (W.trans W'.symm) := by
  obtain ⟨f, hf⟩ := exists_isPositiveUnitary O D E
  obtain ⟨W₀, hW₀⟩ := hf.2.1
  obtain ⟨U, hU⟩ := exists_isCanonicalUnitary T T' (NormalStarAlgHom.id _) Function.bijective_id
  obtain ⟨U', hU'⟩ := exists_isCanonicalUnitary T' (O.standard (O.comp D E))
    (NormalStarAlgHom.id _) Function.bijective_id
  have e : W.trans W'.symm = U := LinearIsometryEquiv.ext fun v =>
    W'.symm_apply_eq.2 <| W₀.injective <| (hW₀ _).symm.trans <|
      (hf.apply_eq h (hU.trans hU') v).trans ((hf.apply_eq h' hU' (U v)).symm.trans (hW₀ _))
  exact e ▸ hU

/-- **There is exactly one canonical unitary of the two standard forms.** -/
theorem existsUnique_isStandardIsomorphism : ∃! f, IsStandardIsomorphism O D E f := by
  obtain ⟨f, hf⟩ := exists_isPositiveUnitary O D E
  exact ⟨f, isPositiveUnitary_iff.1 hf, fun g hg => (isPositiveUnitary_iff.2 hg).unique hf⟩

/-- **The `1 ⊠ 1` isomorphism is that of Conformal nets III, Theorem 6.2**: the canonical unitary
from the fusion of `L²(D)` and `L²(E)`, a standard space of the fused defect, to `L²(D ⊛ E)`. -/
theorem VacuumFusion.isStandardIsomorphism_iff (Ω : VacuumFusion O) :
    IsStandardIsomorphism O D E f ↔ f = Ω.hom D E :=
  ConformalNets.isPositiveUnitary_iff.symm.trans (Ω.isPositiveUnitary_iff D E f)

end FieldTheoryResults.ConformalNets

end
