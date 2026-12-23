import Canon.DerivedGeometry.TangentCohomology
import Canon.Lemmas.DerivedGeometry.CotangentSpace.AffineSpace
import Canon.Lemmas.DerivedGeometry.CotangentSpace.DualComplex
import Canon.Models.FurtherNotions.LinearStack
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Tests for tangent complexes

* `isTangentComplex_iff`: every perfect cotangent space computes the tangent complex;
  `exists_quasiIso_of_isTangentComplex` and `isTangentComplex_congr`: the tangent complex at a
  point is unique up to quasi-isomorphism, and closed under it.
* `exists_perfect_of_isTangentComplex`: it is perfect, and its dual is the cotangent space.
* `isTangentComplex_point_iff`, `isTangentComplex_affineLine_iff`: that of the point is zero, that
  of the affine line is the ground ring in degree `0`.
* `isTangentComplex_selfIntersection`: that of the self-intersection of a point of a prestack is
  moved up by one degree.
* `exists_isTangentComplex`: over the ground ring every perfect complex is a tangent complex.
* `not_isTangentComplex_of_infinite`, `not_isTangentComplex_affineSpace`: where the cotangent space
  is not perfect there is none.
* `isTangentCohomology_iff_isTangentComplex`: over a field the tangent cohomology is the tangent
  complex.
* `nonempty_homology_iso_dual`: it is dual to the homology of the cotangent space.
-/

namespace DerivedGeometry.TangentCohomologySanity

universe u

open CategoryTheory Simplicial Opposite Limits SSet EnrichedDGCategory
open DerivedGeometry.Prestack CotangentSpacePoint MainEquivalence

noncomputable section

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {Y : Prestack k} {σ : Y.points _⦋0⦌}
  {L L' : ChainComplex (ModuleCat.{u} K) ℤ} {T T' : CochainComplex (ModuleCat.{u} K) ℤ}
  {W W' : ℤ → ModuleCat.{u} K}

/-! ### Properties of the tangent complex -/

/-- Property: every perfect cotangent space computes the tangent complex. -/
theorem isTangentComplex_iff (hL : IsCotangentSpace K Y σ L)
    (hf : ∀ i, Module.Finite K (L.X i)) (hb : {i | Nontrivial (L.X i)}.Finite) :
    IsTangentComplex Y σ K T ↔ ∃ f : dualComplex L ⟶ T, QuasiIso f := by
  refine ⟨fun h => ?_, fun hT => ⟨L, hL, fun i => ⟨hf i,
    (IsProjective.iff_projective (L.X i)).2 (hL.2.1 i)⟩, hb, hT⟩⟩
  obtain ⟨L', hL', -, -, f, _⟩ := h
  obtain ⟨e⟩ := nonempty_homotopyEquiv_of_isCotangentSpace hL' hL
  have := ChainComplex.quasiIso_dualMap e
  exact ⟨ChainComplex.dualMap e.hom ≫ f, inferInstance⟩

/-- Property: the tangent complex at a point is unique up to quasi-isomorphism. -/
theorem exists_quasiIso_of_isTangentComplex (h : IsTangentComplex Y σ K T)
    (h' : IsTangentComplex Y σ K T') : ∃ (D : CochainComplex (ModuleCat.{u} K) ℤ) (f : D ⟶ T)
      (g : D ⟶ T'), QuasiIso f ∧ QuasiIso g := by
  obtain ⟨L, hL, hp, hb, f, hf⟩ := h
  obtain ⟨g, hg⟩ := (isTangentComplex_iff hL (fun i => (hp i).1) hb).1 h'
  exact ⟨_, f, g, hf, hg⟩

/-- Property: quasi-isomorphic complexes are tangent complexes at the same points. -/
theorem isTangentComplex_congr (g : T' ⟶ T) [QuasiIso g] :
    IsTangentComplex Y σ K T' ↔ IsTangentComplex Y σ K T := by
  constructor
  · rintro ⟨L, hL, hf, hb, f, _⟩
    exact ⟨L, hL, hf, hb, f ≫ g, inferInstance⟩
  · rintro ⟨L, hL, hf, hb, f, _⟩
    exact ⟨L, hL, hf, hb, ChainComplex.exists_quasiIso_dual_lift hf hb g f⟩

/-- Property: the tangent complex is perfect, and its dual is the cotangent space. -/
theorem exists_perfect_of_isTangentComplex (h : IsTangentComplex Y σ K T) :
    ∃ (D : CochainComplex (ModuleCat.{u} K) ℤ) (f : D ⟶ T), QuasiIso f ∧
      (∀ i, Module.Finite K (D.X i) ∧ Module.Projective K (D.X i)) ∧
        {i | Nontrivial (D.X i)}.Finite ∧ IsCotangentSpace K Y σ (ChainComplex.dualChain D) := by
  obtain ⟨L, hL, hp, hb, f, hf⟩ := h
  let e := ChainComplex.doubleDual hp
  obtain ⟨n, hn⟩ := hL.2.2.1
  refine ⟨_, f, hf, ChainComplex.finite_projective_dual hp, hb.subset fun i hi => ?_,
    (isCotangentSpace_iff_nonempty_homotopyEquiv hL).2 ⟨fun i => ?_, ⟨n, fun i hi => ?_⟩,
      ⟨HomotopyEquiv.ofIso e⟩⟩⟩
  · by_contra h
    have : Subsingleton (L.X i) := not_nontrivial_iff_subsingleton.1 h
    exact not_subsingleton_iff_nontrivial.2 hi (ModuleCat.subsingleton_of_isZero
      (ChainComplex.isZero_dual_X (ModuleCat.isZero_of_subsingleton (L.X i))))
  · exact Projective.of_iso ((HomologicalComplex.eval _ _ i).mapIso e) (hL.2.1 i)
  · exact (hn i hi).of_iso ((HomologicalComplex.eval _ _ i).mapIso e).symm

/-! ### Self-intersections -/

variable (L) in
/-- The suspension of a complex, with the modules moved up by one degree. -/
def suspension : ChainComplex (ModuleCat.{u} K) ℤ where
  X i := L.X (i - 1)
  d i j := -L.d (i - 1) (j - 1)
  shape i j h := by
    rw [L.shape _ _ fun h' => h ?_, neg_zero]
    have h' : j - 1 + 1 = i - 1 := h'
    exact (by omega : j + 1 = i)
  d_comp_d' i j l _ _ := by simp

variable (L) in
/-- It is the shift of complexes. -/
theorem nonempty_suspension :
    Nonempty (reindexUp _ (suspension L) ≅ (reindexUp _ L)⟦(1 : ℤ)⟧) := by
  have key : ∀ {a a' b b' : ℤ} (ha : a = a') (hb : b = b'), eqToHom (congrArg L.X ha) ≫ L.d a' b' =
      L.d a b ≫ eqToHom (congrArg L.X hb) := by
    rintro _ _ _ _ rfl rfl
    simp
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun i => eqToIso
    (congrArg L.X (show -i - 1 = -(i + 1) by omega))) fun i j hij => ?_⟩
  have h := key (show -i - 1 = -(i + 1) by omega) (show -j - 1 = -(j + 1) by omega)
  have e : ((reindexUp _ L)⟦(1 : ℤ)⟧).d i j = -L.d (-(i + 1)) (-(j + 1)) := by
    rw [CochainComplex.shiftFunctor_obj_d', Int.negOnePow_one, Units.neg_smul, one_smul]
    rfl
  rw [e]
  exact (Preadditive.comp_neg _ _).trans
    ((congrArg Neg.neg h).trans (Preadditive.neg_comp _ _).symm)

variable (L) in
/-- The dual of the suspension, moved up by one degree. -/
def dualSuspension : dualComplex (suspension L) ≅
    (dualComplex L)⟦(-1 : ℤ)⟧ :=
  HomologicalComplex.Hom.isoOfComponents (fun i => Iso.refl _) fun i j _ => by
    have e : ((dualComplex L)⟦(-1 : ℤ)⟧).d i j =
        -(dualComplex L).d (i - 1) (j - 1) := by
      rw [CochainComplex.shiftFunctor_obj_d', Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul,
        one_smul]
      rfl
    rw [e]
    refine ModuleCat.hom_ext (LinearMap.ext fun (f : L.X (i - 1) ⟶ ModuleCat.of K K) => ?_)
    change -(L.d (j - 1) (i - 1) ≫ f) = (-L.d (j - 1) (i - 1)) ≫ f
    rw [Preadditive.neg_comp]

/-- Property: the self-intersection of a point has the tangent complex of the prestack, moved up by
one degree. -/
theorem isTangentComplex_selfIntersection (z : Prestack.point k ⟶ Y)
    (h : IsTangentComplex Y (z.hom.left.app _ (CotangentSpacePoint.pointVertex K)) K T) :
    IsTangentComplex (Prestack.fibreProduct z z) (constantPath z K) K (T⟦(-1 : ℤ)⟧) := by
  obtain ⟨L, hL, hf, hb, f, _⟩ := h
  obtain ⟨n, hn⟩ := hL.2.2.1
  obtain ⟨e⟩ := nonempty_suspension L
  let f' := (shiftFunctor (CochainComplex (ModuleCat.{u} K) ℤ) (-1 : ℤ)).map f
  have : QuasiIso f' := inferInstance
  exact ⟨suspension L, isCotangentSpace_selfIntersection z hL (fun i => hL.2.1 (i - 1))
    ⟨n + 1, fun i hi => hn (i - 1) (by omega)⟩ ⟨HomotopyEquiv.ofIso e.symm⟩,
    fun i => hf (i - 1), hb.preimage (f := fun i => i - 1) fun i _ j _ h => by simpa using h,
    (dualSuspension L).hom ≫ f', inferInstance⟩

/-! ### Examples -/

/-- The module `K` in homological degree `n`. -/
abbrev groundIn (K : CommAlgCat.{u} k) (n : ℤ) : ChainComplex (ModuleCat.{u} K) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.down ℤ) n).obj (ModuleCat.of K K)

/-- If the cotangent space is `K` in homological degree `n`, then the tangent complex is `K` in
cohomological degree `n`. -/
theorem isTangentComplex_iff_of_single {n : ℤ} (hL : IsCotangentSpace K Y σ (groundIn K n)) :
    IsTangentComplex Y σ K T ↔
      Nonempty (T.homology n ≅ ModuleCat.of K K) ∧ ∀ i ≠ n, IsZero (T.homology i) := by
  have hp := ChainComplex.isPerfect_single (R := K) n
  exact (isTangentComplex_iff hL (fun i => (hp.1 i).1) hp.2).trans
    (ChainComplex.exists_quasiIso_dual_single_iff n (HomologicalComplex.singleObjXSelf _ n _)
      fun i hi => HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)

/-- Example: the tangent complex of the point is zero. -/
theorem isTangentComplex_point_iff :
    IsTangentComplex (Prestack.point k) (CotangentSpacePoint.pointVertex K) K T ↔ T.Acyclic := by
  let L : ChainComplex (ModuleCat.{u} K) ℤ :=
    (HomologicalComplex.single _ _ (0 : ℤ)).obj (ModuleCat.of K PUnit.{u + 1})
  have h0 : IsZero (ModuleCat.of K PUnit.{u + 1}) := ModuleCat.isZero_of_subsingleton _
  have hL (i : ℤ) : IsZero (L.X i) := by
    by_cases hi : i = 0
    · subst hi
      exact h0.of_iso (HomologicalComplex.singleObjXSelf _ _ _)
    · exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hi
  have hs (i : ℤ) : Subsingleton (L.X i) := ModuleCat.subsingleton_of_isZero (hL i)
  have hD (i : ℤ) : (dualComplex L).ExactAt i :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      (ChainComplex.isZero_dual_homology (hL i))
  rw [isTangentComplex_iff (isCotangentSpace_of_isZero hL) (fun i => inferInstance)
    (Set.finite_empty.subset fun i hi => not_nontrivial (L.X i) hi)]
  exact ⟨fun ⟨f, _⟩ i => (quasiIsoAt_iff_exactAt f i (hD i)).1 inferInstance,
    fun hT => ⟨0, ⟨fun i => (quasiIsoAt_iff_exactAt _ i (hD i)).2 (hT i)⟩⟩⟩

/-- Example: the tangent complex of the affine line is the ground ring in degree `0`, at every
point. -/
theorem isTangentComplex_affineLine_iff {τ : (FurtherNotions.affineLine k).points _⦋0⦌}
    (hτ : (FurtherNotions.affineLine k).proj.app _ τ = CotangentSpacePoint.pointVertex K) :
    IsTangentComplex (FurtherNotions.affineLine k) τ K T ↔
      Nonempty (T.homology 0 ≅ ModuleCat.of K K) ∧ ∀ i ≠ 0, IsZero (T.homology i) :=
  isTangentComplex_iff_of_single (isCotangentSpace_affineLine hτ)

/-- Non-example: a complex without cohomology in degree `0` is not the tangent complex of the affine
line. -/
theorem not_isTangentComplex_affineLine [Nontrivial K] {τ : (FurtherNotions.affineLine k).points _⦋0⦌}
    (h : IsZero (T.homology 0)) : ¬ IsTangentComplex (FurtherNotions.affineLine k) τ K T := by
  intro hT
  have hτ : (FurtherNotions.affineLine k).proj.app _ τ = CotangentSpacePoint.pointVertex K := by
    obtain ⟨L, hL, -⟩ := hT
    exact hL.1
  obtain ⟨⟨e⟩, -⟩ := (isTangentComplex_affineLine_iff hτ).1 hT
  exact not_subsingleton K (ModuleCat.subsingleton_of_isZero (h.of_iso e.symm))

/-- Example: the tangent complex of the self-intersection of a point of the affine line is the
ground ring in degree `1`. -/
theorem isTangentComplex_affineLine_selfIntersection_iff
    (z : Prestack.point k ⟶ FurtherNotions.affineLine k) :
    IsTangentComplex (Prestack.fibreProduct z z) (constantPath z K) K T ↔
      Nonempty (T.homology 1 ≅ ModuleCat.of K K) ∧ ∀ i ≠ 1, IsZero (T.homology i) :=
  isTangentComplex_iff_of_single (isCotangentSpace_affineLine_selfIntersection z)

/-- Non-example: a complex without cohomology in degree `1` is not its tangent complex. -/
theorem not_isTangentComplex_affineLine_selfIntersection [Nontrivial K]
    (z : Prestack.point k ⟶ FurtherNotions.affineLine k) (h : IsZero (T.homology 1)) :
    ¬ IsTangentComplex (Prestack.fibreProduct z z) (constantPath z K) K T := by
  intro hT
  obtain ⟨⟨e⟩, -⟩ := (isTangentComplex_affineLine_selfIntersection_iff z).1 hT
  exact not_subsingleton K (ModuleCat.subsingleton_of_isZero (h.of_iso e.symm))

/-- Non-example: over a field the affine space with infinitely many coordinates, which has points by
`nonempty_point_affineSpace`, has no tangent complex: its cotangent space is not perfect. -/
theorem not_isTangentComplex_affineSpace (hK : IsField K) {I : Type u} [Infinite I]
    {τ : (affineSpace k I).points _⦋0⦌} : ¬ IsTangentComplex (affineSpace k I) τ K T := by
  rintro ⟨L, hL, hf, -⟩
  exact not_finite_of_isCotangentSpace_affineSpace hK hL (hf 0).1

/-- **Every bounded complex of finitely generated projective modules is a tangent complex**: that of
its linear stack at the origin. -/
theorem exists_isTangentComplex {T : CochainComplex (ModuleCat.{u} (CommAlgCat.of k k)) ℤ}
    (hf : ∀ i, Module.Finite (CommAlgCat.of k k) (T.X i) ∧
      Module.Projective (CommAlgCat.of k k) (T.X i)) (hb : {i | Nontrivial (T.X i)}.Finite) :
    ∃ (Y : Prestack k) (σ : Y.points _⦋0⦌), IsTangentComplex Y σ (CommAlgCat.of k k) T := by
  let L := ChainComplex.dualChain T
  have hL (i : ℤ) : Module.Finite (CommAlgCat.of k k) (L.X i) ∧
      Module.Projective (CommAlgCat.of k k) (L.X i) := by
    have := (hf i).1
    have := (hf i).2
    let e : Module.Dual (CommAlgCat.of k k) (T.X i) ≃ₗ[CommAlgCat.of k k] L.X i :=
      (ModuleCat.homLinearEquiv (M := T.X i) (N := ModuleCat.of _ (CommAlgCat.of k k))
        (S := CommAlgCat.of k k)).symm
    exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩
  have h0 (i : ℤ) (hi : ¬ Nontrivial (T.X i)) : Subsingleton (L.X i) := by
    have := not_nontrivial_iff_subsingleton.1 hi
    exact ⟨fun (f g : T.X i ⟶ ModuleCat.of _ (CommAlgCat.of k k)) =>
      (ModuleCat.isZero_of_subsingleton (T.X i)).eq_of_src f g⟩
  obtain ⟨n, hn⟩ := hb.bddBelow
  obtain ⟨Y, σ, h⟩ := exists_isCotangentSpace (L := L)
    (fun i => (IsProjective.iff_projective _).1 (hL i).2) (n := n) fun i hi =>
      @ModuleCat.isZero_of_subsingleton _ _ _ (h0 i fun h => absurd (hn h) (not_le.2 hi))
  exact ⟨Y, σ, L, h, hL, hb.subset fun i hi => not_not.1 fun h => by
    have := h0 i h
    exact not_nontrivial (L.X i) hi, (ChainComplex.doubleDualCochain hf).inv, inferInstance⟩

/-- Non-example: a cotangent space with homology in infinitely many degrees is not perfect, and
there is no tangent complex. -/
theorem not_isTangentComplex_of_infinite (hL : IsCotangentSpace K Y σ L)
    (h : {i | ¬ IsZero (L.homology i)}.Infinite) : ¬ IsTangentComplex Y σ K T := by
  rintro ⟨L', hL', -, hb, -⟩
  obtain ⟨e⟩ := nonempty_homotopyEquiv_of_isCotangentSpace hL hL'
  refine h (hb.subset fun i hi => by_contra fun hn => hi ?_)
  have := not_nontrivial_iff_subsingleton.1 hn
  exact (ShortComplex.isZero_homology_of_isZero_X₂ _
    (ModuleCat.isZero_of_subsingleton (L'.X i))).of_iso (e.toHomologyIso i)

/-- There is such a point, with a cotangent space of finitely generated modules: the origin of the
linear stack of the ground ring in all nonnegative degrees. -/
theorem exists_not_isTangentComplex [Nontrivial k] :
    ∃ (Y : Prestack k) (σ : Y.points _⦋0⦌) (L : ChainComplex (ModuleCat.{u} (CommAlgCat.of k k)) ℤ),
      IsCotangentSpace (CommAlgCat.of k k) Y σ L ∧
        (∀ i, Module.Finite (CommAlgCat.of k k) (L.X i)) ∧
          ∀ T, ¬ IsTangentComplex Y σ (CommAlgCat.of k k) T := by
  let L : ChainComplex (ModuleCat.{u} (CommAlgCat.of k k)) ℤ :=
    { X := fun i => ModuleCat.of _ (PLift (0 ≤ i) → k)
      d := 0 }
  obtain ⟨Y, σ, h⟩ := exists_isCotangentSpace (L := L)
    (fun i => (IsProjective.iff_projective (R := CommAlgCat.of k k) (PLift (0 ≤ i) → k)).1
      inferInstance) (n := 0) fun i hi => by
    have : IsEmpty (PLift (0 ≤ i)) := ⟨fun h => hi.not_ge h.down⟩
    exact ModuleCat.isZero_of_subsingleton _
  refine ⟨Y, σ, L, h, fun i => inferInstanceAs (Module.Finite k (PLift (0 ≤ i) → k)), fun T =>
    not_isTangentComplex_of_infinite h ((Set.Ici_infinite (0 : ℤ)).mono fun i hi h₀ => ?_)⟩
  have : Subsingleton (PLift (0 ≤ i) → k) := ModuleCat.subsingleton_of_isZero (M := L.X i)
    (h₀.of_iso (ShortComplex.HomologyData.ofZeros (L.sc i) rfl rfl).left.homologyIso.symm)
  exact one_ne_zero (α := k) (congrFun (Subsingleton.elim (α := PLift (0 ≤ i) → k) 1 0) ⟨hi⟩)

/-! ### The tangent cohomology -/

/-- Property: every tangent complex computes the tangent cohomology. -/
theorem isTangentCohomology_iff (hT : IsTangentComplex Y σ K T) :
    IsTangentCohomology Y σ K W ↔ ∀ i, Nonempty (W i ≅ T.homology i) := by
  refine ⟨fun ⟨T', hT', hW⟩ i => ?_, fun hW => ⟨T, hT, hW⟩⟩
  obtain ⟨D, f, g, _, _⟩ := exists_quasiIso_of_isTangentComplex hT' hT
  exact ⟨(hW i).some ≪≫ (isoOfQuasiIsoAt f i).symm ≪≫ isoOfQuasiIsoAt g i⟩

/-- Property: over a field the tangent cohomology, without differential, is the tangent complex. -/
theorem isTangentCohomology_iff_isTangentComplex (hK : IsField K) :
    IsTangentCohomology Y σ K W ↔ IsTangentComplex Y σ K (CochainComplex.formal W) := by
  refine ⟨fun ⟨T, hT, hW⟩ => ?_, fun h => ⟨_, h, fun i =>
    ⟨(CochainComplex.formalHomologyIso W i).symm⟩⟩⟩
  let := hK.toField
  obtain ⟨f, _⟩ := CochainComplex.exists_quasiIso_formal (fun i => (IsProjective.iff_projective
    (W i)).1 (Module.projective_of_isSemisimpleRing K (W i))) fun i => (hW i).some
  exact (isTangentComplex_congr f).2 hT

/-- Property: over a field the homology of the cotangent space is dual to the tangent
cohomology. -/
theorem nonempty_homology_iso_dual (hK : IsField K) (hW : IsTangentCohomology Y σ K W)
    (hL : IsCotangentSpace K Y σ L) (i : ℤ) :
    Nonempty (L.homology i ≅ ModuleCat.of K (Module.Dual K (W i))) := by
  obtain ⟨T, ⟨L', hL', hf, -, f, _⟩, hW⟩ := hW
  let := hK.toField
  obtain ⟨e⟩ := nonempty_homotopyEquiv_of_isCotangentSpace hL hL'
  have := (hf i).1
  have : Module.Finite K (L'.cycles i) := Module.Finite.of_injective (L'.iCycles i).hom
    ((ModuleCat.mono_iff_injective _).1 inferInstance)
  have : Module.Finite K (L'.homology i) := Module.Finite.of_surjective (L'.homologyπ i).hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)
  exact ⟨e.toHomologyIso i ≪≫ ((Module.evalEquiv K (L'.homology i)).trans ((hW i).some ≪≫
    (isoOfQuasiIsoAt f i).symm ≪≫ L'.dualHomologyIso hK i).toLinearEquiv.dualMap).toModuleIso⟩

/-- Property: the tangent cohomology is determined up to isomorphism, and closed under it. -/
theorem isTangentCohomology_congr (h : IsTangentCohomology Y σ K W') :
    IsTangentCohomology Y σ K W ↔ ∀ i, Nonempty (W i ≅ W' i) := by
  obtain ⟨T, hT, h⟩ := h
  exact (isTangentCohomology_iff hT).trans (forall_congr' fun i =>
    ⟨fun ⟨e⟩ => ⟨e ≪≫ (h i).some.symm⟩, fun ⟨e⟩ => ⟨e ≪≫ (h i).some⟩⟩)

/-- Every graded finitely generated projective module with finitely many nonzero pieces is a tangent
cohomology. -/
theorem exists_isTangentCohomology {W : ℤ → ModuleCat.{u} (CommAlgCat.of k k)}
    (hf : ∀ i, Module.Finite (CommAlgCat.of k k) (W i) ∧
      Module.Projective (CommAlgCat.of k k) (W i))
    (hb : {i | Nontrivial (W i)}.Finite) :
    ∃ (Y : Prestack k) (σ : Y.points _⦋0⦌), IsTangentCohomology Y σ (CommAlgCat.of k k) W := by
  obtain ⟨Y, σ, h⟩ := exists_isTangentComplex (T := CochainComplex.formal W) hf hb
  exact ⟨Y, σ, _, h, fun i => ⟨(CochainComplex.formalHomologyIso W i).symm⟩⟩

/-- Example: the tangent cohomology of the point is zero. -/
theorem isTangentCohomology_point_iff :
    IsTangentCohomology (Prestack.point k) (CotangentSpacePoint.pointVertex K) K W ↔
      ∀ i, IsZero (W i) := by
  let T := CochainComplex.formal W
  have hT (i : ℤ) : T.ExactAt i ↔ IsZero (W i) := (HomologicalComplex.exactAt_iff_isZero_homology
    _ _).trans (CochainComplex.formalHomologyIso W i).isZero_iff
  refine ⟨fun ⟨T', hT', hW⟩ i => ?_, fun hW => ⟨T, isTangentComplex_point_iff.2 fun i =>
    (hT i).2 (hW i), fun i => ⟨(CochainComplex.formalHomologyIso W i).symm⟩⟩⟩
  exact ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (isTangentComplex_point_iff.1 hT' i)).of_iso (hW i).some

/-- Non-example: a graded module with a nonzero piece in degree `0` is not the tangent cohomology
of the point. -/
theorem not_isTangentCohomology_point (h : Nontrivial (W 0)) :
    ¬ IsTangentCohomology (Prestack.point k) (CotangentSpacePoint.pointVertex K) K W := fun hW =>
  not_subsingleton (W 0) (ModuleCat.subsingleton_of_isZero (isTangentCohomology_point_iff.1 hW 0))

/-- If the cotangent space is `K` in homological degree `n`, then the tangent cohomology is `K` in
cohomological degree `n`. -/
theorem isTangentCohomology_iff_of_single {n : ℤ} (hL : IsCotangentSpace K Y σ (groundIn K n)) :
    IsTangentCohomology Y σ K W ↔
      Nonempty (W n ≅ ModuleCat.of K K) ∧ ∀ i ≠ n, IsZero (W i) := by
  constructor
  · rintro ⟨T, hT, hW⟩
    obtain ⟨⟨e⟩, h⟩ := (isTangentComplex_iff_of_single hL).1 hT
    exact ⟨⟨(hW n).some ≪≫ e⟩, fun i hi => (h i hi).of_iso (hW i).some⟩
  · rintro ⟨⟨e⟩, h⟩
    exact ⟨CochainComplex.formal W, (isTangentComplex_iff_of_single hL).2
      ⟨⟨CochainComplex.formalHomologyIso W n ≪≫ e⟩, fun i hi =>
        (h i hi).of_iso (CochainComplex.formalHomologyIso W i)⟩,
      fun i => ⟨(CochainComplex.formalHomologyIso W i).symm⟩⟩

/-- Example: the tangent cohomology of the affine line is the ground ring in degree `0`. -/
theorem isTangentCohomology_affineLine_iff {τ : (FurtherNotions.affineLine k).points _⦋0⦌}
    (hτ : (FurtherNotions.affineLine k).proj.app _ τ = CotangentSpacePoint.pointVertex K) :
    IsTangentCohomology (FurtherNotions.affineLine k) τ K W ↔
      Nonempty (W 0 ≅ ModuleCat.of K K) ∧ ∀ i ≠ 0, IsZero (W i) :=
  isTangentCohomology_iff_of_single (isCotangentSpace_affineLine hτ)

/-- Example: the tangent cohomology of the self-intersection of a point of the affine line is the
ground ring in degree `1`. -/
theorem isTangentCohomology_affineLine_selfIntersection_iff
    (z : Prestack.point k ⟶ FurtherNotions.affineLine k) :
    IsTangentCohomology (Prestack.fibreProduct z z) (constantPath z K) K W ↔
      Nonempty (W 1 ≅ ModuleCat.of K K) ∧ ∀ i ≠ 1, IsZero (W i) :=
  isTangentCohomology_iff_of_single (isCotangentSpace_affineLine_selfIntersection z)

/-- Non-example: a graded module without piece in degree `1` is not its tangent cohomology. -/
theorem not_isTangentCohomology_affineLine_selfIntersection [Nontrivial K]
    (z : Prestack.point k ⟶ FurtherNotions.affineLine k) (h : IsZero (W 1)) :
    ¬ IsTangentCohomology (Prestack.fibreProduct z z) (constantPath z K) K W := by
  intro hW
  obtain ⟨⟨e⟩, -⟩ := (isTangentCohomology_affineLine_selfIntersection_iff z).1 hW
  exact not_subsingleton K (ModuleCat.subsingleton_of_isZero (h.of_iso e.symm))

end

end DerivedGeometry.TangentCohomologySanity
