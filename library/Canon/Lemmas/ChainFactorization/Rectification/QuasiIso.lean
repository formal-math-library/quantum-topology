/-
Every A∞ category is quasi-isomorphic to a differential graded category.
-/
import Canon.Lemmas.ChainFactorization.HochschildInvariance.Invariance
import Canon.Lemmas.ChainFactorization.Rectification.Functor

/-!
# Every A∞ category is quasi-isomorphic to a differential graded category

The A∞ functor from an A∞ category to its differential graded category of operators is the identity
on objects and an isomorphism on the cohomology of the morphism complexes.  So over a field the
Hochschild homology of an A∞ category is that of a differential graded category to which it is
quasi-isomorphic.

* `ChainFactorization.exists_isDG_isCohomologicallyFullyFaithful`: the differential graded category.
* `ChainFactorization.exists_isDG_nonempty_iso_hochschildHomology`: the same with its Hochschild
  homology.
-/

universe w u

open CategoryTheory GradedLinearQuiver Quiver

namespace ChainFactorization

noncomputable section

variable {K : Type w} [CommRing K] {Q : GradedLinearQuiver.{w, u} K} {X Y Z W : Q.Obj} {l m n : ℤ}
  (A : AInfinityCategory Q)

/-- The second operator of a morphism has this morphism as its value on the empty path, up to
sign. -/
theorem yonedaMap_nil_apply (z : Q.homDeg X Y n) :
    (yonedaMap A (Path.nil.cons (⟨n, z⟩ : X ⟶ Y))).1.2 X .nil =
      (n.negOnePow : ℤ) • (z : Q.Hom X Y) := by
  have h : shiftedSign (Path.nil.cons (⟨n, z⟩ : X ⟶ Y)) + 1 = n := by
    simp only [shiftedSign, pathDeg, Path.length_cons, Path.length_nil]
    push_cast
    ring
  change (yonedaSnd A (Path.nil.cons (⟨n, z⟩ : X ⟶ Y))).1 X .nil = _
  rw [yonedaSnd_apply, Path.nil_comp, h]
  rfl

/-- A morphism whose value is a boundary is one. -/
theorem mem_range_of_delta_eq {z : Q.homDeg X Y n} {x : pairs Q X Y (n - 1)}
    (h : (rectification A).delta X Y ((rectification A).of _ x) =
      yonedaMap A (Path.nil.cons ⟨n, z⟩)) :
    (z : Q.Hom X Y) ∈ LinearMap.range (A.mu1 X Y (n - 1)) := by
  have h' := yonedaMap_nil_apply A z
  rw [← h, Pieces.delta_of] at h'
  change -((opDiff A (pairs.snd x)).1 X .nil + ((n - 1).negOnePow : ℤ) • x.1.1 X .nil) = _ at h'
  rw [show x.1.1 X .nil = 0 from pairs.fst_nil x, smul_zero, add_zero, opDiff_apply_nil] at h'
  have h₁ : ∀ e : X ⟶ Y, e.1 = n - 1 →
      A.μ (Path.nil.cons e) ∈ LinearMap.range (A.mu1 X Y (n - 1)) := by
    rintro ⟨_, f⟩ rfl
    exact ⟨f, rfl⟩
  have h₂ : (z : Q.Hom X Y) = (n.negOnePow : ℤ) • (n.negOnePow : ℤ) • (z : Q.Hom X Y) := by
    rw [negOnePow_smul_smul, Int.negOnePow_even _ ⟨n, rfl⟩, Units.val_one, one_smul]
  rw [h₂, ← h']
  refine zsmul_mem (neg_mem (h₁ _ ?_)) _
  simp only [shiftedSign, pathDeg, Path.length_nil]
  push_cast
  ring

/-- A cycle whose second operator vanishes on the empty path is a boundary. -/
theorem exists_pairDiff_eq {x : pairs Q X Y n} (h : (pairDiff A x).1 = 0)
    (h₀ : x.1.2 X .nil = 0) : ∃ y : pairs Q X Y (n - 1), (pairDiff A y).1 = x.1 := by
  let ω : operators Q X Y (n - 1) := ((n - 1).negOnePow : ℤ) • pairs.snd x
  have h₁ : (opDiff A (pairs.snd x)).1 + (n.negOnePow : ℤ) • x.1.1 = 0 := congrArg Prod.snd h
  refine ⟨⟨(ω.1, 0), ⟨ω.2, ?_⟩, zero_mem _⟩, Prod.ext ?_ ?_⟩
  · exact (congrArg (((n - 1).negOnePow : ℤ) • ·) h₀).trans (smul_zero _)
  · change (opDiff A ω).1 = x.1.1
    rw [map_zsmul]
    change ((n - 1).negOnePow : ℤ) • (opDiff A (pairs.snd x)).1 = x.1.1
    rw [eq_neg_of_add_eq_zero_left h₁, smul_neg, negOnePow_smul_smul, ← neg_smul, ← negOnePow_succ,
      Int.negOnePow_even _ ⟨n, by ring⟩, Units.val_one, one_smul]
  · change (opDiff A (0 : operators Q X Y (n - 1 - 1))).1 +
      ((n - 1).negOnePow : ℤ) • ((n - 1).negOnePow : ℤ) • x.1.2 = x.1.2
    rw [map_zero, negOnePow_smul_smul, Int.negOnePow_even _ ⟨n - 1, rfl⟩, Units.val_one, one_smul]
    exact zero_add _

/-- The functor sends cycles to cycles. -/
theorem delta_yonedaMap {z : Q.homDeg X Y n} (hz : A.mu1 X Y n z = 0) :
    (rectification A).delta X Y (yonedaMap A (Path.nil.cons ⟨n, z⟩)) = 0 := by
  have h := yonedaMap_relation A (Path.nil.cons (⟨n, z⟩ : X ⟶ Y))
  have h₁ : yonedaMap A ((Path.nil.cons (muArrow A (.nil : Path X X))).comp
      (Path.nil.cons (⟨n, z⟩ : X ⟶ Y))) = 0 :=
    (isArrowLinear_yonedaMap A).eq_zero .nil _ (A.μ_nil X) _
  have h₂ : yonedaMap A (Path.nil.cons (muArrow A (Path.nil.cons (⟨n, z⟩ : X ⟶ Y)))) = 0 :=
    (isArrowLinear_yonedaMap A).eq_zero .nil _ hz .nil
  rw [splitSum_cons_last, splitSum_nil, muSum_cons A (isArrowLinear_yonedaMap A), splitSum_nil,
    splitSum_nil, splitSum_nil, h₁, h₂, yonedaMap_nil, yonedaMap_nil, map_zero, map_zero,
    smul_zero, LinearMap.zero_apply, add_zero, add_zero] at h
  exact h

theorem pairDiff_eq_zero {x : pairs Q X Y n}
    (h : (rectification A).delta X Y ((rectification A).of n x) = 0) : (pairDiff A x).1 = 0 := by
  rw [Pieces.delta_of, neg_eq_zero] at h
  exact congrArg Subtype.val h

/-- Every cycle is the value of a cycle up to a boundary. -/
theorem exists_delta_eq_sub {x : pairs Q X Y n}
    (h : (rectification A).delta X Y ((rectification A).of n x) = 0) : ∃ z : Q.homDeg X Y n,
      A.mu1 X Y n z = 0 ∧ ∃ y : pairs Q X Y (n - 1), (rectification A).delta X Y
        ((rectification A).of _ y) = yonedaMap A (Path.nil.cons ⟨n, z⟩) -
          (rectification A).of n x := by
  have hn : shiftedSign (.nil : Path X X) + (n - 1) + 1 = n := by
    simp only [shiftedSign, pathDeg, Path.length_nil]
    push_cast
    ring
  have ha : x.1.2 X .nil ∈ Q.homDeg X Y n := by
    have h := ((pairs.snd x).2 X).2 .nil
    rwa [hn] at h
  have ha' : A.mu1 X Y n ⟨_, ha⟩ = 0 := by
    have h : (opDiff A (pairs.snd x)).1 X .nil + (n.negOnePow : ℤ) • x.1.1 X .nil = 0 :=
      congrFun (congrFun (congrArg Prod.snd (pairDiff_eq_zero A h)) X) .nil
    rw [show x.1.1 X .nil = 0 from pairs.fst_nil x, smul_zero, add_zero, opDiff_apply_nil] at h
    have h' : (⟨n, _, ha⟩ : X ⟶ Y) = opArrow (pairs.snd x) .nil := arrow_ext hn.symm rfl
    exact (congrArg (fun e : X ⟶ Y => A.μ (Path.nil.cons e)) h').trans h
  let z : Q.homDeg X Y n := (n.negOnePow : ℤ) • ⟨_, ha⟩
  have hz : A.mu1 X Y n z = 0 := by
    rw [map_zsmul, ha', smul_zero]
  let v := yonedaMap A (Path.nil.cons ⟨n, z⟩) - (rectification A).of n x
  have hv : v ∈ (rectification A).quiver.homDeg X Y n := by
    have h := yonedaMap_mem A (Path.nil.cons (⟨n, z⟩ : X ⟶ Y))
    have hd : ∀ e : X ⟶ Y, pathDeg (Path.nil.cons e) + 1 -
        ((Path.nil.cons e : Path X Y).length : ℤ) = e.1 := fun e => by simp [pathDeg]
    rw [hd] at h
    exact sub_mem h ((rectification A).of_mem x)
  have hv₀ : v.1.2 X .nil = 0 := by
    refine sub_eq_zero.2 ((yonedaMap_nil_apply A z).trans ?_)
    refine (negOnePow_smul_smul n n (x.1.2 X .nil)).trans ?_
    rw [Int.negOnePow_even _ ⟨n, rfl⟩, Units.val_one, one_smul]
    rfl
  have hv' : (rectification A).delta X Y ((rectification A).of n ⟨v.1, hv⟩) = 0 :=
    (map_sub _ _ _).trans (by rw [delta_yonedaMap A hz, h, sub_zero])
  obtain ⟨y, hy⟩ := exists_pairDiff_eq A (pairDiff_eq_zero A hv') hv₀
  refine ⟨z, hz, -y, ?_⟩
  rw [map_neg, map_neg, Pieces.delta_of, neg_neg]
  exact Subtype.ext hy

/-- **The functor is an isomorphism on the cohomology of the morphism complexes.** -/
theorem isCohomologicallyFullyFaithful_yonedaFunctor :
    (yonedaFunctor A).IsCohomologicallyFullyFaithful := by
  intro X Y n
  refine ⟨fun z hz ⟨⟨w, hw⟩, hw'⟩ => ?_, fun ⟨w, hw⟩ hw' => ?_⟩
  · exact mem_range_of_delta_eq A (x := ⟨w.1, hw⟩) hw'
  · obtain ⟨z, hz, y, hy⟩ := exists_delta_eq_sub A (x := ⟨w.1, hw⟩) hw'
    exact ⟨z, hz, ⟨(rectification A).of _ y, (rectification A).of_mem y⟩, hy⟩

/-- **Every A∞ category is quasi-isomorphic to a differential graded category** with the same
objects. -/
theorem exists_isDG_isCohomologicallyFullyFaithful : ∃ (R : GradedLinearQuiver.{w, u} K)
    (B : AInfinityCategory R) (F : AInfinityFunctor A B), B.IsDG ∧ Function.Bijective F.obj ∧
      F.IsCohomologicallyFullyFaithful :=
  ⟨_, _, yonedaFunctor A, (rectification A).category_isDG, Function.bijective_id,
    isCohomologicallyFullyFaithful_yonedaFunctor A⟩

end

/-- **The Hochschild homology of an A∞ category is that of a differential graded category** to which
it is quasi-isomorphic. -/
theorem exists_isDG_nonempty_iso_hochschildHomology {K : Type w} [Field K]
    {Q : GradedLinearQuiver.{w, u} K} (A : AInfinityCategory Q) :
    ∃ (R : GradedLinearQuiver.{w, u} K) (B : AInfinityCategory R) (F : AInfinityFunctor A B),
      B.IsDG ∧ Function.Bijective F.obj ∧ F.IsCohomologicallyFullyFaithful ∧
        ∀ n, Nonempty ((hochschildChainComplex A).homology n ≅
          (hochschildChainComplex B).homology n) := by
  obtain ⟨R, B, F, hB, hF, hF'⟩ := exists_isDG_isCohomologicallyFullyFaithful A
  exact ⟨R, B, F, hB, hF, hF', fun n =>
    nonempty_iso_hochschildHomology (.rel _ _ ⟨F, hF, hF'⟩) n⟩

end ChainFactorization
