/-
The twist terms of two freely homotopic closed curves at a family of disjoint simple loops.
-/
import Canon.Lemmas.Covering.PeriodicLift
import Canon.Lemmas.Covering.TwistPeriodic
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.Surface.WallCrossing

/-!
# The twist terms of freely homotopic closed curves

Let `c i` be disjoint simple loops of a space `X` with collars `W i`, and let `X` be cut by the
loops into pieces: open sets `Y a`, each the union of a set `Y₀ a` whose closure adds to it
only points of the loops, and of a part of the collars which no path inside the collars
leaves.  The collars are assumed to carry no loop which dies in `X`.

A closed curve of `X` with an itinerary for the loops (`Surface.IsWallItinerary`), consecutive
crossings being on different loops, runs from each crossing to the next inside one piece.  At a
crossing, let `Θ₁` be a cocycle on the paths inside the piece before the crossing and `Θ₂` a
cocycle on the paths inside the piece after it, such that `Θ₁` is trivial on the paths inside
the loop of the previous crossing, `Θ₂` is trivial on the paths inside the loop of the next
crossing, and the two agree on the paths inside the loop of the crossing itself.  The *twist
term* of the curve at the crossing is the product of the value of `Θ₁` on the arc before the
crossing and of the value of `Θ₂` on the arc after it.

* `Surface.IsWallItinerary.exists_int_forall_segOn_mul_segOn_eq_of_loopHomotopic`: two such
  curves which are freely homotopic have the same number of crossings in a period, on the same
  loops and in the same directions, and the same twist terms.

The proof lifts a free homotopy to the universal cover: the two lifted lines cross the same
lines over the loops, in the same order; the loops of the universal cover over a piece are
null-homotopic over the piece, so the values of the cocycles do not change when the arcs of
the first line are replaced by those of the second, the ends moving on the lines.

For the curves of a pants decomposition of a surface, the pieces are the open pairs of pants
with the collars of their three curves and the cocycles are the crossing cocycles of seams of
the pairs of pants; the twist terms then count the turns of the curve around the pants curve
on both sides of the crossing.
-/

open Set Filter Topology VanKampen Separation

namespace Surface

namespace IsWallItinerary

variable {X : Type*} [TopologicalSpace X] {J : Type*} {c : J → ℝ → X} {s : J → X → ℝ}
  {A : Type*} [CommGroup A]

/-- **Freely homotopic curves have the same twist terms.**  Let `c i` be disjoint simple loops
of a Hausdorff, path-connected, locally path-connected and semilocally simply connected space
`X` which are the walls of a wall system with collars `W i` and side functions `s i`, such
that every loop of the union of the collars which is null-homotopic in `X` is null-homotopic
in the union.  Let `Y a` be open
sets, each the union of a set `Y₀ a`, whose closure adds to it only points of the loops, and of
a part of the collars which no path inside the collars leaves.  Let `C` and `C'` be freely
homotopic closed curves with itineraries for the loops: `C` crosses the loops at the times
`t k`, on the loops `c (j k)`, in the directions `ε k`, and `C'` at the times `t' k`, on the
loops `c (j' k)`, in the directions `ε' k`, consecutive crossings being on different loops.

Then the two curves have the same number of crossings in a period, and there is an integer
`k₀` such that for every `k` the `k`-th crossing of `C` and the `(k + k₀)`-th crossing of `C'`
are on the same loop, in the same direction, and have the same twist term: if the arcs of `C`
and of `C'` before these crossings lie in the piece `Y a₁` and the arcs after them in the piece
`Y a₂`, then for all cocycles `Θ₁` on the paths inside `Y a₁` and `Θ₂` on the paths inside
`Y a₂`, with values in a commutative group, such that `Θ₁` is trivial on the paths inside the
loop of the crossing before, `Θ₂` is trivial on the paths inside the loop of the crossing
after, and the two agree on the paths inside the loop `c (j k)`, the product of the value of
`Θ₁` on the arc before the crossing and of the value of `Θ₂` on the arc after it is the same
for `C` and for `C'`. -/
theorem exists_int_forall_segOn_mul_segOn_eq_of_loopHomotopic [T2Space X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X)
    (hc : ∀ i, Continuous (c i)) (hper : ∀ i t, c i (t + 1) = c i t)
    (hinj : ∀ i i' t t', c i t = c i' t' → i = i' ∧ ∃ k : ℤ, t' = t + k)
    {W : J → Set X} (hW : IsWallSystem (fun i => range (c i)) W s)
    (hWinj : ∀ (w : ↥(⋃ i, W i)) (q : Path w w),
      (q.map continuous_subtype_val).Homotopic (Path.refl (w : X)) → q.Homotopic (Path.refl w))
    {ι : Type*} {Y Y₀ : ι → Set X} (hY : ∀ a, IsOpen (Y a)) (hY₀ : ∀ a, Y₀ a ⊆ Y a)
    (hYW : ∀ a, Y a ⊆ Y₀ a ∪ ⋃ i, W i) (hcl : ∀ a, closure (Y₀ a) ⊆ Y₀ a ∪ ⋃ i, range (c i))
    (hWY : ∀ a {x y : X} (q : Path x y), (∀ u, q u ∈ ⋃ i, W i) → x ∈ Y a → y ∈ Y a)
    {C C' : ℝ → X} (hCC' : LoopHomotopic C C')
    {m m' : ℕ} {t t' : ℤ → ℝ} {j j' : ℤ → J} {ε ε' : ℤ → Bool}
    (hI : IsWallItinerary (fun i => range (c i)) s C m t j ε)
    (hI' : IsWallItinerary (fun i => range (c i)) s C' m' t' j' ε')
    (hne : ∀ k, j (k + 1) ≠ j k) (hne' : ∀ k, j' (k + 1) ≠ j' k) :
    m' = m ∧ ∃ k₀ : ℤ, ∀ k, j' (k + k₀) = j k ∧ ε' (k + k₀) = ε k ∧
      ∀ (a₁ a₂ : ι) (Θ₁ Θ₂ : ∀ x y : X, Path x y → A),
        IsCocycleOn (Y a₁) Θ₁ → IsCocycleOn (Y a₂) Θ₂ →
        (∀ {x y : X} (q : Path x y), (∀ u, q u ∈ range (c (j (k - 1)))) → Θ₁ _ _ q = 1) →
        (∀ {x y : X} (q : Path x y), (∀ u, q u ∈ range (c (j (k + 1)))) → Θ₂ _ _ q = 1) →
        (∀ {x y : X} (q : Path x y), (∀ u, q u ∈ range (c (j k))) → Θ₁ _ _ q = Θ₂ _ _ q) →
        (∀ x ∈ Icc (t (k - 1)) (t k), C x ∈ Y a₁) →
        (∀ x ∈ Icc (t k) (t (k + 1)), C x ∈ Y a₂) →
        (∀ x ∈ Icc (t' (k + k₀ - 1)) (t' (k + k₀)), C' x ∈ Y a₁) →
        (∀ x ∈ Icc (t' (k + k₀)) (t' (k + k₀ + 1)), C' x ∈ Y a₂) →
        segOn Θ₁ C (t (k - 1)) (t k) * segOn Θ₂ C (t k) (t (k + 1)) =
          segOn Θ₁ C' (t' (k + k₀ - 1)) (t' (k + k₀)) *
            segOn Θ₂ C' (t' (k + k₀)) (t' (k + k₀ + 1)) := by
  obtain ⟨H, hH, hH0, hH1, hHper⟩ := hCC'
  have hC : Continuous C := (hH.comp (Continuous.prodMk_right 0)).congr hH0
  -- the universal cover, and the lift of the homotopy
  let _ := UniversalCover.mulAction (C 0)
  have hp := UniversalCover.isQuotientCoveringMap_proj (x₀ := C 0) hX
  have cov := hp.isCoveringMap
  have := UniversalCover.simplyConnectedSpace (x₀ := C 0) hX
  have : LocallyPathConnectedSpace (UniversalCover X (C 0)) := cov.locallyPathConnectedSpace
  obtain ⟨K, hK, hpK, -⟩ := cov.exists_lift_of_eq hC 0 (UniversalCover.basepoint (C 0)) rfl
  obtain ⟨H', g, hH', hpH', -, hg⟩ := hp.exists_lift_periodic_homotopy hH hHper hK
    fun x => by rw [hpK, hH0]
  have e0 : ∀ x, UniversalCover.proj (H' (0, x)) = C x := fun x => by rw [hpH', hH0]
  have e1 : ∀ x, UniversalCover.proj (H' (1, x)) = C' x := fun x => by rw [hpH', hH1]
  obtain ⟨hm, k₀, hk₀⟩ := hp.exists_int_forall_segOn_mul_segOn_eq_of_periodic_homotopy (A := A)
    hc hper hinj hW.isOpen hW.subset hW.continuousOn hW.eq_zero_iff hH' g hg hI.strictMono
    hI.t_add
    (by simpa only [e0] using hI.mem_iUnion_iff) (by simpa only [e0] using hI.mem)
    (by simpa only [e0] using hI.eventually_left) (by simpa only [e0] using hI.eventually_right)
    hne hI'.strictMono hI'.t_add (by simpa only [e1] using hI'.mem_iUnion_iff)
    (by simpa only [e1] using hI'.mem) (by simpa only [e1] using hI'.eventually_left)
    (by simpa only [e1] using hI'.eventually_right) hne'
  refine ⟨hm, k₀, fun k => ⟨(hk₀ k).1, (hk₀ k).2.1,
    fun a₁ a₂ Θ₁ Θ₂ h₁ h₂ h1 h2 h0 hCY₁ hCY₂ hCY₁' hCY₂' => ?_⟩⟩
  -- a piece which meets a loop contains it
  have hsub : ∀ (a : ι) (i : J) (u : ℝ), c i u ∈ Y a → range (c i) ⊆ Y a := by
    rintro a i u hu _ ⟨u', rfl⟩
    exact hWY a (FundamentalGroup.segPath (c i) u u' (hc i).continuousOn)
      (fun _ => mem_iUnion.2 ⟨i, hW.subset i (mem_range_self _)⟩) hu
  have hle₁ : t (k - 1) ≤ t k := (hI.strictMono (sub_one_lt k)).le
  have hle₂ : t k ≤ t (k + 1) := (hI.strictMono (lt_add_one k)).le
  obtain ⟨u₁, hu₁⟩ := hI.mem (k - 1)
  obtain ⟨u₀, hu₀⟩ := hI.mem k
  obtain ⟨u₂, hu₂⟩ := hI.mem (k + 1)
  -- the loops of the universal cover over a piece are null-homotopic over it
  have hnull : ∀ (a : ι) (x : ↥(UniversalCover.proj (x₀ := C 0) ⁻¹' Y a)) (γ : Path x x),
      γ.Homotopic (Path.refl x) := fun a =>
    homotopic_refl_of_subset_union cov (isOpen_iUnion hW.isOpen) (iUnion_mono hW.subset) hWinj
      (hY a)
      (hY₀ a) (hYW a) (hcl a) (hWY a)
  have key := (hk₀ k).2.2 (Y a₁) (Y a₂) Θ₁ Θ₂ h₁ h₂ (hnull a₁) (hnull a₂)
    (hsub a₁ _ u₁ (hu₁ ▸ hCY₁ _ (left_mem_Icc.2 hle₁)))
    (subset_inter (hsub a₁ _ u₀ (hu₀ ▸ hCY₁ _ (right_mem_Icc.2 hle₁)))
      (hsub a₂ _ u₀ (hu₀ ▸ hCY₂ _ (left_mem_Icc.2 hle₂))))
    (hsub a₂ _ u₂ (hu₂ ▸ hCY₂ _ (right_mem_Icc.2 hle₂))) h1 h2 h0
    (fun x hx => by rw [e0]; exact hCY₁ x hx) (fun x hx => by rw [e0]; exact hCY₂ x hx)
    (fun x hx => by rw [e1]; exact hCY₁' x hx) (fun x hx => by rw [e1]; exact hCY₂' x hx)
  rwa [funext e0, funext e1] at key

end IsWallItinerary

end Surface
