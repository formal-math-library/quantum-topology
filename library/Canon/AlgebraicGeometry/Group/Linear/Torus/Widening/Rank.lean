import Canon.AlgebraicGeometry.Group.Linear.Torus
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.Degree

open CategoryTheory AlgebraicGeometry.FunctorOfPoints

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.RankWidening

/-- The identity of an affine group `G` over a commutative ring `k` is a closed embedding: its
comorphism is the identity of `O(G)`.
See more: getz-hahn, Definition 2.31.
Catalogue: nt-def-rank-of-a-reductive-group. -/
theorem isClosedEmbedding_id {k : Type} [CommRing k] (G : CommAlgCat.{0} k ⥤ GrpCat.{0})
    [(G ⋙ forget GrpCat).IsCorepresentable] : IsClosedEmbedding (𝟙 G) := by
  have h : comorphism (Functor.whiskerRight (𝟙 G) (forget GrpCat)) = 𝟙 _ :=
    (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm_apply_apply (𝟙 _)
  intro b
  exact ⟨b, by rw [h]; rfl⟩

/-- `G ≤ G` over a field `K`, the whole group, as a closed subgroup (`ι` the identity).
See more: getz-hahn, Definition 2.31.
Catalogue: nt-def-rank-of-a-reductive-group. -/
def selfSubgroup {K : Type} [Field K] (G : CommAlgCat.{0} K ⥤ GrpCat.{0})
    [(G ⋙ forget GrpCat).IsCorepresentable] : ClosedSubgroup G :=
  { group := G, ι := 𝟙 G, isClosedEmbedding := isClosedEmbedding_id G }

/-- Over any field `K`, `𝔾_m^1` is a maximal torus of itself, of rank `1`.
See more: getz-hahn, Definition 2.31.
Catalogue: nt-def-rank-of-a-reductive-group. -/
theorem isMaximalTorus_selfSubgroup (K : Type) [Field K] :
    (selfSubgroup (splitTorus K 1)).IsMaximalTorus ∧
      IsTorusOfRank (selfSubgroup (splitTorus K 1)).group 1 :=
  ⟨⟨⟨1, ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)⟩⟩,
    fun _ _ _ _ x _ => ⟨x, rfl⟩⟩, ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)⟩⟩

/-- Over the field `𝔽_2(X)`, which is not perfect, the rank of `𝔾_m^1` is `1`. A maximal torus
`T` of rank `0` is trivial on the `K`-algebra `K̄` (through `K^sep ⊆ K̄`), but maximality puts
every unit of `K̄` in its image, and `K̄` has a unit other than `1`.
See more: getz-hahn, p. 12, prose (after Theorem 2.32).
Catalogue: nt-def-rank-of-a-reductive-group. -/
theorem rank_splitTorus_one_ratFunc : rank (splitTorus (RatFunc (ZMod 2)) 1) = 1 := by
  classical
  let K := RatFunc (ZMod 2)
  have hmem : 1 ∈ {n | ∃ T : ClosedSubgroup (splitTorus K 1), T.IsMaximalTorus ∧
      IsTorusOfRank T.group n} :=
    ⟨selfSubgroup _, (isMaximalTorus_selfSubgroup K).1, (isMaximalTorus_selfSubgroup K).2⟩
  refine le_antisymm (Nat.sInf_le hmem)
    (le_csInf ⟨1, hmem⟩ fun n ⟨T, hT, hn⟩ => Nat.one_le_iff_ne_zero.2 ?_)
  rintro rfl
  obtain ⟨e0⟩ := hn
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosure K))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  let i : (CommAlgCat.restrictScalarsAlgebraMap K (SeparableClosure K)).obj
      (.of (SeparableClosure K) (AlgebraicClosure K)) ≅
      (CommAlgCat.restrictScalarsAlgebraMap K (AlgebraicClosure K)).obj
        (.of (AlgebraicClosure K) (AlgebraicClosure K)) :=
    CommAlgCat.isoMk (@AlgEquiv.ofRingEquiv K (AlgebraicClosure K) (AlgebraicClosure K) _ _ _
      (Algebra.compHom (AlgebraicClosure K) (algebraMap K (SeparableClosure K)))
      (Algebra.compHom (AlgebraicClosure K) (algebraMap K (AlgebraicClosure K)))
      (RingEquiv.refl (AlgebraicClosure K))
      fun c => (IsScalarTower.algebraMap_apply K (SeparableClosure K) (AlgebraicClosure K) c).symm)
  let m := (T.group.mapIso i).symm.groupIsoToMulEquiv.trans
    (e0.app (.of (SeparableClosure K) (AlgebraicClosure K))).groupIsoToMulEquiv
  have hT1 : ∀ s : T.group.obj ((CommAlgCat.restrictScalarsAlgebraMap K (AlgebraicClosure K)).obj
      (.of (AlgebraicClosure K) (AlgebraicClosure K))), s = 1 :=
    fun s => m.injective (funext fun j => j.elim0)
  have hres : IsTorus (CommAlgCat.restrictScalarsAlgebraMap K (AlgebraicClosure K) ⋙
      splitTorus K 1) :=
    ⟨1, ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)⟩⟩
  obtain ⟨s, hs⟩ := hT.2 (selfSubgroup _) hres (fun _ y _ => ⟨y, rfl⟩)
    (.of (AlgebraicClosure K) (AlgebraicClosure K)) ⟨fun _ => Units.mk0 x hx.1, rfl⟩
  rw [hT1 s, map_one] at hs
  exact hx.2 (congrArg Units.val (congrFun hs 0)).symm

/-- The dropped assumption ⸤perfect⸥ fails at this instance: `𝔽_2(X)` is not a perfect field. A
perfect field of characteristic `2` has a surjective Frobenius, so `X = y²` for some `y`, and the
degree `1` of `X` would be even.
See more: getz-hahn, p. 12, prose (after Theorem 2.32).
Catalogue: nt-def-rank-of-a-reductive-group. -/
theorem not_perfectField_ratFunc : ¬ PerfectField (RatFunc (ZMod 2)) := by
  intro hK
  have : ExpChar (RatFunc (ZMod 2)) 2 := ExpChar.prime Nat.prime_two
  have : PerfectRing (RatFunc (ZMod 2)) 2 := PerfectField.toPerfectRing 2
  obtain ⟨y, hy⟩ := surjective_frobenius (RatFunc (ZMod 2)) 2 RatFunc.X
  rw [frobenius_def, pow_two] at hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by rw [← hy, mul_zero])
  have hdeg := congrArg RatFunc.intDegree hy
  rw [RatFunc.intDegree_mul hy0 hy0, RatFunc.intDegree_X] at hdeg
  omega

/-- The printed case given back, as a bound: over the perfect field `ℚ`, `𝔾_m^1` has a maximal
torus of rank `1`, so its rank is at most `1`.
See more: getz-hahn, p. 12, prose (after Theorem 2.32).
Catalogue: nt-def-rank-of-a-reductive-group. -/
theorem rank_splitTorus_one_rat_le : PerfectField ℚ ∧ rank (splitTorus ℚ 1) ≤ 1 :=
  ⟨inferInstance, Nat.sInf_le ⟨selfSubgroup _, (isMaximalTorus_selfSubgroup ℚ).1,
    (isMaximalTorus_selfSubgroup ℚ).2⟩⟩

end AlgebraicGeometry.AffineGroupScheme.RankWidening
