import Canon.Lemmas.ClassicalLanglands.Convolution.Birational.Criterion
import Canon.Lemmas.ClassicalLanglands.Convolution.Reduced.Dense
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Points
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.RationalImage
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Stability
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Surjective

/-!
# Convolution of two reduced closures as a map of varieties

Let `s`, `t`, `u` be sets of `k`-points of `Gr` with `t` stable under arcs, let the reduced
closures of `s` and `u` be projective schemes, and let convolution map `s ×̃ t` onto `u` and its
closure into that of `u`.  Then the reduced closure of `s ×̃ t` is a variety, projective over that
of `u` and mapping onto it; birationally so if there is one point over each point of an open piece.

## Main result

* `AlgebraicGeometry.exists_birational_convolution`
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

/-- A scheme projective over the ground field lies in a projective space as a closed subscheme. -/
theorem IsProjectiveOver.exists_isClosedImmersion_projectiveSpace
    {Y : Over (Spec (CommRingCat.of k))}
    (h : IsProjectiveOver (Over.homMk Y.hom : Y ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))))) :
    ∃ (n : ℕ) (j : Y.left ⟶ projectiveSpaceRing n (CommRingCat.of k)), IsClosedImmersion j ∧
      j ≫ projectiveSpaceToBase n (CommRingCat.of k) = Y.hom := by
  obtain ⟨n, i, hi, hif⟩ := h
  refine ⟨n, i ≫ pullback.snd _ _, ?_, ?_⟩
  · have : IsIso (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom :=
      inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of k))))
    infer_instance
  · rw [Category.assoc, ← pullback.condition]
    exact (congrArg (i ≫ ·) (Category.comp_id _)).trans hif

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]

attribute [local instance] zariskiTopologyPoints

variable {s t : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
  (ht : ∀ a : ArcGroup k H k, ∀ y ∈ t,
    loopSMul (R := CommAlgCat.of k k) (ArcGroup.toLoopGroup k H k a) y ∈ t)

include ht in
/-- The `k`-points of the twisted product of two reduced closures lie over the closures. -/
theorem twistedSubfunctor_pointsClosure_obj_subset :
    (twistedSubfunctor (pointsClosure (loopQuotient k H) s)
        (pointsClosure (loopQuotient k H) t)).obj (CommAlgCat.of k k) ⊆
      twistedLocus k H (closure s) (closure t) := fun p hp => by
  obtain ⟨g, x, rfl⟩ := twistedSquarePoint_ground_surjective p
  have h₁ := twistedFst_mem (isClosedSubfunctor_pointsClosure s) hp
  have h₂ := loopSMul_inv_convolutionMul_mem (isClosedSubfunctor_pointsClosure t)
    (loopSMul_toLoopGroup_mem_pointsClosure ht) hp
    (twistedFst_point k H (CommAlgCat.of k k) g x)
  rw [twistedFst_point, pointsClosure_obj_eq_closure] at h₁
  rw [convolutionMul_point, loopSMul_point, inv_mul_cancel_left,
    pointsClosure_obj_eq_closure] at h₂
  exact ⟨g, x, h₁, h₂, rfl⟩

variable {u : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
  {XA XB : Over (Spec (CommRingCat.of k))}
  (eA : schemePointsUlift.{u, u + 1} XA ≅ (pointsClosure (loopQuotient k H) s).toFunctor)
  (eB : schemePointsUlift.{u, u + 1} XB ≅ (pointsClosure (loopQuotient k H) u).toFunctor)
  (hXA : IsProjectiveOver (Over.homMk XA.hom : XA ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))))
  (hXB : IsProjectiveOver (Over.homMk XB.hom : XB ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))))
  (himage : (convolutionMul k H).app (CommAlgCat.of k k) ''
    twistedLocus k H (closure s) (closure t) ⊆ closure u)
  (hu : u ⊆ (convolutionMul k H).app (CommAlgCat.of k k) '' twistedLocus k H s t)

include ht eA hXA hXB himage hu in
/-- The twisted product of two reduced closures is a variety that convolution maps projectively
onto the third; the map is birational if it has one point over each point of a non-empty open
piece and the characteristic is zero. -/
theorem exists_birational_convolution [CharZero k]
    (hirr : IsIrreducible (twistedLocus k H s t)) (hirr' : IsIrreducible u)
    {V : XB.left.Opens} (hVne : (V : Set XB.left).Nonempty)
    (hV : ∀ y, rationalImage y ∈ V → (eB.hom.app (CommAlgCat.of k k) y).1 ∈ u)
    (hinj : ∀ y ∈ u, ∀ p ∈ twistedLocus k H (closure s) (closure t),
      ∀ q ∈ twistedLocus k H (closure s) (closure t),
        (convolutionMul k H).app (CommAlgCat.of k k) p = y →
        (convolutionMul k H).app (CommAlgCat.of k k) q = y → p = q) :
    ∃ (A : Over (Spec (CommRingCat.of k))) (f : A ⟶ XB)
      (e : schemePointsUlift.{u, u + 1} A ≅ (twistedSubfunctor (pointsClosure (loopQuotient k H) s)
        (pointsClosure (loopQuotient k H) t)).toFunctor),
      Functor.whiskerRight ((Scheme.schemePoints (CommRingCat.of k)).map f) uliftFunctor.{u + 1} ≫
          eB.hom ≫ Subfunctor.ι _ = e.hom ≫ Subfunctor.ι _ ≫ convolutionMul k H ∧
        Surjective f.left ∧ IsProjectiveOver f ∧ f.left.IsBirational := by
  have hB := loopSMul_toLoopGroup_mem_pointsClosure ht
  have hC := isClosedSubfunctor_twistedSubfunctor (isClosedSubfunctor_pointsClosure s)
    (isClosedSubfunctor_pointsClosure t) hB
  have heq := twistedSubfunctor_pointsClosure_eq (s := s) loopQuotientPoint_ground_surjective hB
  -- convolution maps the twisted product into the closure of `u`
  obtain ⟨W, hW, hW'⟩ := (isClosedSubfunctor_pointsClosure u).exists_comap
    (F := twistedSquare k H) (fun R => (convolutionMul k H).app R)
    fun φ p => NatTrans.naturality_apply (convolutionMul k H) φ p
  have hmul : ∀ (R : CommAlgCat.{u} k), ∀ p ∈ (twistedSubfunctor
      (pointsClosure (loopQuotient k H) s) (pointsClosure (loopQuotient k H) t)).obj R,
      (convolutionMul k H).app R p ∈ (pointsClosure (loopQuotient k H) u).obj R := fun R p hp => by
    have := twistedSubfunctor_pointsClosure_le loopQuotientPoint_ground_surjective hB hW
      (fun q hq => ?_) R hp
    · rwa [hW'] at this
    · rw [hW', Set.mem_preimage, pointsClosure_obj_eq_closure]
      obtain ⟨g, x, hg, hx, rfl⟩ := hq
      exact himage ⟨_, ⟨g, x, subset_closure hg, subset_closure hx, rfl⟩, rfl⟩
  obtain ⟨n, j, hj, hj'⟩ := hXA.exists_isClosedImmersion_projectiveSpace
  obtain ⟨A, f, e, hcomp, hf⟩ := exists_projective_of_twisted hC
    (fun R p hp => twistedFst_mem (isClosedSubfunctor_pointsClosure s) hp) hmul eA eB j hj'
  have hpt : ∀ x, (eB.hom.app (CommAlgCat.of k k) ((schemePointsMap.{u, u + 1} f).app _ x)).1 =
      (convolutionMul k H).app (CommAlgCat.of k k) (e.hom.app (CommAlgCat.of k k) x).1 := fun x =>
    congrArg (fun t => t.app (CommAlgCat.of k k) x) hcomp
  have : IsProper XB.hom := hXB.isProper
  have : IsProper f.left := hf.isProper
  have : LocallyOfFiniteType (f.left ≫ XB.hom) := inferInstance
  have : LocallyOfFiniteType A.hom := Over.w f ▸ this
  have hA : IsReduced A.left ∧ IrreducibleSpace A.left := by
    refine ⟨isReduced_of_iso_pointsClosure (e ≪≫ eqToIso (congrArg Subfunctor.toFunctor heq)),
      irreducibleSpace_of_iso_pointsClosure (e ≪≫ eqToIso (congrArg Subfunctor.toFunctor heq))
        hirr⟩
  -- all points over `u` are hit
  have hsurj : Surjective f.left := by
    refine ⟨Set.range_eq_univ.1 (eq_univ_and_isReduced_of_iso_pointsClosure eB
      f.left.isClosedMap.isClosed_range fun y hy => ?_).1⟩
    obtain ⟨p, hp, hpy⟩ := hu hy
    obtain ⟨x, hx⟩ := ((isIso_iff_bijective _).1 (inferInstance :
      IsIso (e.hom.app (CommAlgCat.of k k)))).2 ⟨p, heq ▸ subset_pointsClosure _ hp⟩
    refine ⟨rationalImage x, (rationalImage_map f x).symm.trans (congrArg rationalImage ?_)⟩
    refine ((isIso_iff_bijective _).1 (inferInstance :
      IsIso (eB.hom.app (CommAlgCat.of k k)))).1 (Subtype.ext ((hpt x).trans ?_))
    rw [hx]
    exact hpy
  have : IrreducibleSpace XB.left := irreducibleSpace_of_iso_pointsClosure eB hirr'
  have : IsReduced XB.left := isReduced_of_iso_pointsClosure eB
  have := hA.1
  have := hA.2
  have : IsIntegral A.left := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsIntegral XB.left := isIntegral_of_irreducibleSpace_of_isReduced _
  refine ⟨A, f, e, hcomp, hsurj, hf, isBirational_of_injOn_closedPoints f.left XB.hom hVne ?_⟩
  rintro a ⟨ha, haV⟩ b ⟨hb, -⟩ hab
  obtain ⟨x, rfl⟩ := range_rationalImage.{u, u + 1}.ge ha
  obtain ⟨x', rfl⟩ := range_rationalImage.{u, u + 1}.ge hb
  rw [← rationalImage_map, ← rationalImage_map] at hab
  replace hab := rationalImage_injective hab
  refine congrArg rationalImage (((isIso_iff_bijective _).1 (inferInstance :
    IsIso (e.hom.app (CommAlgCat.of k k)))).1 (Subtype.ext ?_))
  exact hinj _ (hV _ (by rw [rationalImage_map]; exact haV))
    _ (twistedSubfunctor_pointsClosure_obj_subset ht (e.hom.app _ x).2)
    _ (twistedSubfunctor_pointsClosure_obj_subset ht (e.hom.app _ x').2) (hpt x).symm
    ((hpt x').symm.trans (congrArg (fun y => (eB.hom.app _ y).1) hab).symm)

end AlgebraicGeometry
