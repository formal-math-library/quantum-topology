/-
The counts of the discs of a family on the sheets follow regular homotopies.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.FrontEndInvariance
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.FrontEndSheets.Counts

/-!
# The sheet counts of discs stay

When the discs of a generic tube family move by regular homotopies which rescale the thickenings
near the rims, and lifts of old and new discs agree on the rims, the sheet numbers of any two
discs are unchanged, also that of a disc with itself on the sheet `1`.  The latter is the sum of
the signs of the double points whose lifts agree.

## Main results

* `DiscEmbedding.IsTubeFamily.sheetNumber_discs_eq_of_homotopic`: the invariance.
* `DiscEmbedding.finsum_double_eq_sheetNumber_one`: the sum over double points.
-/

open Set Function Filter Metric Manifold Topology OpenPartialHomeomorph
open Manifold.Orientation (euclidean)
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {E : Type*} [TopologicalSpace E] {p : E → M} {G : Type*} [Group G]
  [MulAction G E] {ι κ : Type*} {f f' : ι → Plane → M} {F F' : ι → Plane × Plane → M}
  {g g' : κ → TwoSphere → M} {H H' : κ → TwoSphere × Plane → M} {fl fl' : ι → Plane → E}

omit [TopologicalSpace E] in
open scoped Classical in
/-- On the sheet `1` a point paired with itself counts nothing: the sheet number is the sum over
the double points whose lifts agree. -/
theorem finsum_double_eq_sheetNumber_one (o : Manifold.Orientation (𝓡∂ 4) M) (φ : Plane → M)
    (φl : Plane → E) :
    (∑ᶠ q : Plane × Plane,
      if q.1 ≠ q.2 ∧ φl q.1 = φl q.2 then
        intersectionSign (euclidean 2) (euclidean 2) o φ φ q.1 q.2 else 0) =
      sheetNumber (euclidean 2) (euclidean 2) o φ φ φl φl (1 : G) := by
  refine finsum_congr fun q => ?_
  simp only [one_smul]
  by_cases hq : q.1 = q.2
  · rw [if_neg fun e => e.1 hq, hq]
    simp only [intersectionSign_diag, ite_self]
  · simp only [ne_eq, hq, not_false_eq_true, true_and]

variable [T2Space M]

/-- **Two discs keep their count on every sheet.** -/
theorem IsTubeFamily.sheetNumber_discs_eq_of_homotopic (hp : IsQuotientCoveringMap p G)
    (o : Manifold.Orientation (𝓡∂ 4) M) (h : IsTubeFamily f F g H)
    (h' : IsTubeFamily f' F' g' H') (hgen : IsGenericFamilyOn (𝓡 2) f (closedBall 0 1))
    (hgen' : IsGenericFamilyOn (𝓡 2) f' (closedBall 0 1))
    (hres : ∀ a, IsRescaledNearRim (F a) (F' a))
    (hff : ∀ a, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) (closedBall 0 1) (ball 0 1) (f a) (f' a))
    (hflc : ∀ a, ContinuousOn (fl a) (closedBall 0 1))
    (hf : ∀ a, ∀ x ∈ closedBall (0 : Plane) 1, p (fl a x) = f a x)
    (hflc' : ∀ a, ContinuousOn (fl' a) (closedBall 0 1))
    (hf' : ∀ a, ∀ x ∈ closedBall (0 : Plane) 1, p (fl' a x) = f' a x)
    (hrim : ∀ a, ∀ x ∈ Metric.sphere (0 : Plane) 1, fl' a x = fl a x) (a c : ι) (k : G) :
    sheetNumber (euclidean 2) (euclidean 2) o (f a ∘ univUnitBall) (f c ∘ univUnitBall)
        (fl a ∘ univUnitBall) (fl c ∘ univUnitBall) k =
      sheetNumber (euclidean 2) (euclidean 2) o (f' a ∘ univUnitBall) (f' c ∘ univUnitBall)
        (fl' a ∘ univUnitBall) (fl' c ∘ univUnitBall) k := by
  have := hp.isCancelSMul
  obtain ⟨Ha, Ka, hHa⟩ := (hff a).exists_discMotion (h.disc a)
  by_cases hne : a = c → k ≠ 1
  · obtain ⟨Hc, Kc, hHc⟩ := (hff c).exists_discMotion (h.disc c)
    have htr : ∀ {φ : ι → Plane → M} {Φ : ι → Plane × Plane → M} {φl : ι → Plane → E},
        (∀ i, Manifold.IsNormalThickening (φ i) (Φ i)) →
        IsGenericFamilyOn (𝓡 2) φ (closedBall 0 1) →
        (∀ i, ∀ x ∈ closedBall (0 : Plane) 1, p (φl i x) = φ i x) →
        ∀ x y, φl a (univUnitBall x) = k • φl c (univUnitBall y) →
          Surjective (sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) (φ a ∘ univUnitBall) (φ c ∘ univUnitBall) x y)
        := by
      intro φ Φ φl hΦ hg hl x y he
      have hx := ball_subset_closedBall (univUnitBall_mem_ball x)
      have hy := ball_subset_closedBall (univUnitBall_mem_ball y)
      refine surjective_sumDeriv_discMap (hΦ a) (hΦ c)
        (hg.transverse a _ hx c _ hy (fun e => ?_) ?_)
      · obtain ⟨rfl, hxy⟩ := Prod.ext_iff.1 e
        refine hne rfl (IsCancelSMul.right_cancel _ _ (φl a (univUnitBall x)) ?_)
        have hxy' : univUnitBall x = univUnitBall y := hxy
        rw [← hxy'] at he
        rw [one_smul]
        exact he.symm
      · exact (hl a _ hx).symm.trans ((congrArg p he).trans ((hp.map_smul k).trans (hl c _ hy)))
    refine hHa.sheetNumber_disc_eq hp (h.disc a) (h'.disc a) (hflc a) (hf a) (hflc' a) (hf' a)
      (hrim a) hHc (h.disc c) (h'.disc c) (hflc c) (hf c) (hflc' c) (hf' c) (hrim c) k
      (fun x hx y hy he => ?_) o (htr h.disc hgen hf) (htr h'.disc hgen' hf')
    obtain ⟨hac, -⟩ := h.eq_of_smul_eq hp hf (i := a) (i' := c) (a := 1) (a' := k) hx hy
      ((one_smul G (fl a x)).trans he)
    exact hne (Prod.ext_iff.1 hac).1 (Prod.ext_iff.1 hac).2.symm
  · push Not at hne
    obtain ⟨rfl, rfl⟩ := hne
    refine hHa.sheetNumber_self_eq hp (h.disc a) (h'.disc a) (hres a)
      (fun x hx y hy he => (h.rim a x hx a y hy he).2) (hflc a) (hf a) (hflc' a) (hf' a) (hrim a) o
      (fun x hx y hy hxy he => hgen.transverse a x (ball_subset_closedBall hx) a y
        (ball_subset_closedBall hy) (fun e => hxy (Prod.ext_iff.1 e).2) ?_)
      fun x hx y hy hxy he => hgen'.transverse a x (ball_subset_closedBall hx) a y
        (ball_subset_closedBall hy) (fun e => hxy (Prod.ext_iff.1 e).2) ?_
    · rw [← hf a x (ball_subset_closedBall hx), he, hf a y (ball_subset_closedBall hy)]
    · rw [← hf' a x (ball_subset_closedBall hx), he, hf' a y (ball_subset_closedBall hy)]

end DiscEmbedding
