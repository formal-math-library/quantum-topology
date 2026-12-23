/-
Crossings of lifted discs and spheres sorted by the sheets of a covering.
-/
import Canon.Lemmas.DiscEmbedding.Dual.CrossingCount
import Canon.Lemmas.DiscEmbedding.Dual.NullCorners
import Canon.Lemmas.DiscEmbedding.GeneralData
import Canon.Lemmas.DiscEmbedding.SheetCount

/-!
# Opposite crossings on one sheet

Discs and spheres with lifts to a quotient covering cross simply.  Their sheet numbers are the
sums of the signs of the crossings on each sheet.  When these are those of dual families with
respect to the lifts, either there is one crossing for each disc, on the sheet `1` with its own
sphere, and no other, or two crossings of one cell on one sheet have opposite signs.  If the
covering space is simply connected the corners of such a pair are null-homotopic, so that it
bounds a Whitney disc.

## Main results

* `DiscEmbedding.HasSimpleCrossings.sheetNumber_eq_sum`: the sheet number as a sum.
* `DiscEmbedding.exists_opposite_or_dual_sheets`: the alternative.
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {E G : Type*} [Group G] [MulAction G E] {ι : Type*}
  {f : ι → Plane → M} {g : ι → TwoSphere → M}

open scoped Classical in
/-- **The sheet number is the sum over the crossings on the sheet.** -/
theorem HasSimpleCrossings.sheetNumber_eq_sum (hc : HasSimpleCrossings f g)
    (o : Manifold.Orientation (𝓡∂ 4) M)
    (hfd : ∀ a, ∀ x ∈ ball (0 : Plane) 1, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (f a) x)
    (hgd : ∀ b y, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (g b) y) (fl : Plane → E)
    (gl : TwoSphere → E) (a b : ι) (k : G) :
    sheetNumber (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
        (f a ∘ OpenPartialHomeomorph.univUnitBall) (g b)
        (fl ∘ OpenPartialHomeomorph.univUnitBall) gl k =
      ∑ p ∈ (hc.finite_cell a b).toFinset,
        if fl (OpenPartialHomeomorph.univUnitBall p.1) = k • gl p.2
        then intersectionSign (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o (f a) (g b)
          (OpenPartialHomeomorph.univUnitBall p.1) p.2 else 0 := by
  rw [DiscEmbedding.sheetNumber_eq_sum (s := (hc.finite_cell a b).toFinset) fun p hp => by
    by_contra hpn
    exact hp (intersectionSign_of_ne fun he => hpn ((hc.finite_cell a b).mem_toFinset.2
      ⟨ball_subset_closedBall (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ p.1)),
        he⟩))]
  refine Finset.sum_congr rfl fun p _ => if_congr Iff.rfl ?_ rfl
  exact intersectionSign_univUnitBall o
    (hfd a _ (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ p.1))) (hgd b p.2)

variable [TopologicalSpace E] {p : E → M} {fl : ι → Plane → E} {gl : ι → TwoSphere → E}

/-- **Dual sheet numbers leave opposite crossings on one sheet or dual families.** -/
theorem exists_opposite_or_dual_sheets [DecidableEq ι] [DecidableEq G]
    (o : Manifold.Orientation (𝓡∂ 4) M) (hc : HasSimpleCrossings f g)
    (hfd : ∀ a, ∀ x ∈ ball (0 : Plane) 1, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (f a) x)
    (hgd : ∀ b y, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (g b) y) (hp : IsQuotientCoveringMap p G)
    (hf : ∀ a, ∀ x ∈ closedBall (0 : Plane) 1, p (fl a x) = f a x)
    (hg : ∀ b y, p (gl b y) = g b y)
    (hlam : ∀ a b (k : G), sheetNumber (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
      (f a ∘ OpenPartialHomeomorph.univUnitBall) (g b)
      (fl a ∘ OpenPartialHomeomorph.univUnitBall) (gl b) k = if a = b ∧ k = 1 then 1 else 0) :
    (∃ a b x₀ x₁ y₀ y₁, ((a, x₀), (b, y₀)) ∈ crossings f g ∧
      ((a, x₁), (b, y₁)) ∈ crossings f g ∧
      intersectionSign (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o (f a) (g b)
        x₁ y₁ = 1 ∧
      intersectionSign (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o (f a) (g b)
        x₀ y₀ = -1 ∧
      ∃ k : G, fl a x₀ = k • gl b y₀ ∧ fl a x₁ = k • gl b y₁) ∨
    ((∀ c ∈ crossings f g, c.1.1 = c.2.1) ∧ (∀ a, ∃! c, c ∈ crossings f g ∧ c.1.1 = a) ∧
      ∀ c ∈ crossings f g, fl c.1.1 c.1.2 = gl c.2.1 c.2.2) := by
  classical
  refine or_iff_not_imp_left.2 fun hno => ?_
  set u := (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph Plane Plane)
  set T : ι → ι → G → Finset (Plane × TwoSphere) := fun a b k =>
    (hc.finite_cell a b).toFinset.filter fun q => fl a (u q.1) = k • gl b q.2
  have hmem : ∀ {a b k q}, q ∈ T a b k → ((a, u q.1), (b, q.2)) ∈ crossings f g ∧
      fl a (u q.1) = k • gl b q.2 := fun hq =>
    ⟨(hc.finite_cell _ _).mem_toFinset.1 (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2⟩
  have hcard : ∀ a b k, (T a b k).card = if a = b ∧ k = 1 then 1 else 0 := by
    intro a b k
    have hsum := (hc.sheetNumber_eq_sum o hfd hgd (fl a) (gl b) a b k).symm.trans (hlam a b k)
    rw [← Finset.sum_filter] at hsum
    set S : Plane × TwoSphere → ℤ := fun q => intersectionSign (Manifold.Orientation.euclidean 2)
      (sphereOrientation 2) o (f a) (g b) (u q.1) q.2
    have hS : ∀ q ∈ T a b k, S q = 1 ∨ S q = -1 := fun q hq =>
      hc.intersectionSign_eq o (hmem hq).1
    replace hsum : ∑ q ∈ T a b k, S q = if a = b ∧ k = 1 then 1 else 0 := hsum
    by_cases hneg : ∃ q ∈ T a b k, S q = -1
    · obtain ⟨q, hq, hqS⟩ := hneg
      have hall : ∀ r ∈ T a b k, S r = -1 := fun r hr => (hS r hr).resolve_left fun hrS =>
        hno ⟨a, b, _, _, q.2, r.2, (hmem hq).1, (hmem hr).1, hrS, hqS, k,
          (hmem hq).2, (hmem hr).2⟩
      have hpos : 0 < (T a b k).card := Finset.card_pos.2 ⟨q, hq⟩
      rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_neg, nsmul_one] at hsum
      split_ifs at hsum ⊢ <;> omega
    · push Not at hneg
      rw [Finset.sum_congr rfl fun r hr => (hS r hr).resolve_right (hneg r hr), Finset.sum_const,
        nsmul_one] at hsum
      split_ifs at hsum ⊢ <;> omega
  have hcell : ∀ c ∈ crossings f g, ∃ k, (u.symm c.1.2, c.2.2) ∈ T c.1.1 c.2.1 k := by
    intro c hcm
    obtain ⟨k, hk, -⟩ := existsUnique_sheet hp (f := fun _ : Unit => f c.1.1 c.1.2)
      (g := fun _ : Unit => g c.2.1 c.2.2) (fl := fun _ => fl c.1.1 c.1.2)
      (gl := fun _ => gl c.2.1 c.2.2) (fun _ => hf _ _ hcm.1) (fun _ => hg _ _) (a := ()) (b := ())
      hcm.2
    have hu : u (u.symm c.1.2) = c.1.2 := u.right_inv (hc.mem_ball c hcm)
    exact ⟨k, Finset.mem_filter.2 ⟨(hc.finite_cell _ _).mem_toFinset.2
      (show ((c.1.1, u (u.symm c.1.2)), (c.2.1, c.2.2)) ∈ crossings f g by rw [hu]; exact hcm),
      show fl c.1.1 (u (u.symm c.1.2)) = k • gl c.2.1 c.2.2 by rw [hu]; exact hk⟩⟩
  have hone : ∀ c ∈ crossings f g, c.1.1 = c.2.1 ∧
      (u.symm c.1.2, c.2.2) ∈ T c.1.1 c.2.1 1 := fun c hcm => by
    obtain ⟨k, hk⟩ := hcell c hcm
    have h := Finset.card_pos.2 ⟨_, hk⟩
    rw [hcard] at h
    split_ifs at h with hif
    · exact ⟨hif.1, hif.2 ▸ hk⟩
    · omega
  refine ⟨fun c hcm => (hone c hcm).1, fun a => ?_, fun c hcm => ?_⟩
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.1 ((hcard a a 1).trans (if_pos ⟨rfl, rfl⟩))
    refine ⟨((a, u q.1), (a, q.2)), ⟨(hmem (hq ▸ Finset.mem_singleton_self q)).1, rfl⟩, ?_⟩
    rintro ⟨⟨i, x⟩, ⟨j, y⟩⟩ ⟨hcm, hia⟩
    obtain rfl : i = a := hia
    obtain ⟨hij, h⟩ := hone _ hcm
    obtain rfl : i = j := hij
    rw [hq, Finset.mem_singleton] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    dsimp only at h1 h2
    rw [← h1, ← h2, u.right_inv (hc.mem_ball _ hcm)]
  · have h := (hmem (hone c hcm).2).2
    rwa [one_smul, u.right_inv (hc.mem_ball c hcm)] at h

end DiscEmbedding
