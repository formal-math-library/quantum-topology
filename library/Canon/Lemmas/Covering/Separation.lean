/-
Two-sided closed sets of a simply connected space separate it.
-/
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.FundamentalGroup.CocycleSeg
import Canon.Lemmas.FundamentalGroup.CocycleTransport

/-!
# Separation in a simply connected space

Let `X` be a simply connected space.  This file proves statements of van Kampen type on the
pieces into which `X` is cut, by gluing cocycles on the paths of open sets
(`VanKampen.exists_isCocycleOn_union_of_eq`): on a simply connected space every cocycle is a
coboundary.

* A closed set `L` which is two-sided, that is, the zero set of a continuous function `c` on a
  path-connected open neighbourhood `N` of `L`, has a *side function*: a function on `X` with
  values `±1` which is locally constant off `L` and is the sign of `c` on `N`.  For a line of
  the universal cover of a surface, `N` is a bicollar of the line and `c` its transverse
  coordinate.  In any space, simply connected or not, a function on `N` which does not change
  along the paths of `N` off `L` gives a cocycle which records the crossings of `L`.
* If `X` is the union of two open sets `A` and `B`, with `A` path-connected, and every loop of
  `A` inside `B` is null-homotopic in `A`, then `A` is simply connected.  No hypothesis is made
  on `B` or on the number of pieces of `A ∩ B`.
* For a covering map `p` from `X` and a subset `W` of the base whose loops which die in the
  base die in `W`, every loop of the preimage of `W` dies in the preimage.

## Main results

* `Separation.exists_side_function`: the side function of a two-sided closed set.
* `Separation.exists_isCocycleOn_of_isClosed`: the cocycle which records the crossings of a
  two-sided closed set of any space.
* `Separation.simplyConnectedSpace_of_union`: a piece of a simply connected space which is cut
  off along simply connected sets is simply connected.
* `Separation.homotopic_refl_of_isCoveringMap`: if the loops of a subset of the base of a
  covering by a simply connected space which die in the base die in the subset, then all loops
  of its preimage die in the preimage.
* `Separation.simplyConnectedSpace_of_pathTransport`: a path-connected space whose tautological
  path transport is trivial on loops is simply connected.
-/

open Set Topology unitInterval VanKampen

universe u

namespace Separation

variable {X : Type u} [TopologicalSpace X]

/-- A path-connected space on which the tautological path transport, with values in the
fundamental group at a base point, takes the value `1` on every loop is simply connected. -/
theorem simplyConnectedSpace_of_pathTransport [PathConnectedSpace X] (x₀ : X)
    (h : ∀ (x : X) (γ : Path x x), (UniversalCover.pathTransport x₀).toFun γ = 1) :
    SimplyConnectedSpace X := by
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun x γ => ?_⟩
  have h1 := h x γ
  rw [UniversalCover.pathTransport_apply] at h1
  have h2 : (UniversalCover.anchor x₀ x).trans ((Path.Homotopic.Quotient.mk γ).trans
      (UniversalCover.anchor x₀ x).symm) = Path.Homotopic.Quotient.refl x₀ :=
    MulOpposite.op_injective h1
  have h3 : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.refl x := by
    have := congrArg (fun q => (UniversalCover.anchor x₀ x).symm.trans
      (q.trans (UniversalCover.anchor x₀ x))) h2
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] at this
    rwa [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at this
  exact Path.Homotopic.Quotient.eq.1 h3

/-- **A piece of a simply connected space cut off along simply connected sets.**  Let a simply
connected space be the union of two open sets `A` and `B`, with `A` path-connected.  If every
loop of `A` which lies inside `B` is null-homotopic in `A`, then `A` is simply connected. -/
theorem simplyConnectedSpace_of_union [SimplyConnectedSpace X] {A B : Set X} (hA : IsOpen A)
    (hB : IsOpen B) (hAB : A ∪ B = univ) (hAc : IsPathConnected A)
    (hloop : ∀ (x : A) (p : Path x x), (∀ t, (p t : X) ∈ B) → p.Homotopic (Path.refl x)) :
    SimplyConnectedSpace A := by
  have : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.1 hAc
  obtain ⟨x₀⟩ : Nonempty A := inferInstance
  refine simplyConnectedSpace_of_pathTransport x₀ fun x γ => ?_
  set τ := UniversalCover.pathTransport x₀ with hτ
  -- the cocycle on `A`, trivial on the loops inside `A ∩ B`
  have hΦ : IsCocycleOn A τ.toCocycle := τ.isCocycleOn_toCocycle
  have hΦl : ∀ {a : X} (q : Path a a), (∀ t, q t ∈ A ∩ B) → τ.toCocycle _ _ q = 1 := by
    intro a q hq
    rw [PathTransport.toCocycle_of_forall_mem τ q fun t => (hq t).1,
      τ.map_homotopic (hloop _ (q.subtypeMk fun t => (hq t).1) fun t => (hq t).2), τ.map_refl]
  obtain ⟨u, hu⟩ := (hΦ.mono inter_subset_left).exists_potential_of_loops hΦl
  -- the coboundary of the potential, on `B`
  have hΨB : IsCocycleOn B fun a b (_ : Path a b) => (u a)⁻¹ * u b :=
    ⟨fun _ _ _ _ => by group, fun _ _ _ _ _ => rfl⟩
  obtain ⟨Ψ, hΨ, hΨA, -⟩ := exists_isCocycleOn_union_of_eq hA hB hΦ hΨB
    fun p hpA hpB => hu p fun t => ⟨hpA t, hpB t⟩
  -- the glued cocycle is trivial on loops
  rw [← τ.toCocycle_map γ, ← hΨA _ fun t => (γ t).2]
  have h1 := hΨ.map_eq (ContinuousMap.id X) (fun z => hAB ▸ mem_univ z)
    (γ.map continuous_subtype_val) (Path.refl _)
  rw [congr_of_forall_eq Ψ ((γ.map continuous_subtype_val).map (ContinuousMap.id X).continuous)
    (γ.map continuous_subtype_val) fun _ => rfl] at h1
  rw [h1]
  exact hΨ.of_forall_eq_const (hAB ▸ mem_univ _) _ fun _ => rfl

/-- A continuous function on a set `N` keeps its sign along a path of `N` on which it does not
vanish: it is negative at the source exactly when it is negative at the target. -/
theorem neg_iff_neg_of_path {L N : Set X} {c : X → ℝ} (hc : ContinuousOn c N)
    (hcL : ∀ x ∈ N, c x = 0 ↔ x ∈ L) {a b : X} (p : Path a b) (hpN : ∀ t, p t ∈ N)
    (hpL : ∀ t, p t ∉ L) : c a < 0 ↔ c b < 0 := by
  have hcp : Continuous fun t => c (p t) := hc.comp_continuous p.continuous hpN
  have hne : ∀ t, c (p t) ≠ 0 := fun t h0 => hpL t ((hcL _ (hpN t)).1 h0)
  have key : ∀ s t : I, c (p s) < 0 → ¬ 0 ≤ c (p t) := by
    intro s t hs ht
    obtain ⟨r, hr⟩ := intermediate_value_univ s t hcp ⟨hs.le, ht⟩
    exact hne r hr
  have h0 : c (p 0) < 0 ↔ c (p 1) < 0 :=
    ⟨fun h => not_le.1 (key 0 1 h), fun h => not_le.1 (key 1 0 h)⟩
  simpa only [Path.source, Path.target] using h0

/-- **The cocycle of a two-sided closed set.**  Let `L` be a closed subset of a space, `N` an
open neighbourhood of `L` and `s` a function to a group which takes the same value at the two
ends of every path of `N` off `L`.  Then there is a cocycle on the paths of the space which is
trivial on the paths off `L` and takes the value `(s a)⁻¹ * s b` on every path of `N` from `a`
to `b`: it records the changes of `s` where a path crosses `L`. -/
theorem exists_isCocycleOn_of_isClosed {G : Type*} [Group G] {L N : Set X} (hL : IsClosed L)
    (hN : IsOpen N) (hLN : L ⊆ N) (s : X → G)
    (hs : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ N) → (∀ t, p t ∉ L) → s a = s b) :
    ∃ Θ : ∀ a b : X, Path a b → G, IsCocycleOn univ Θ ∧
      (∀ {a b : X} (p : Path a b), (∀ t, p t ∉ L) → Θ _ _ p = 1) ∧
      ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ N) → Θ _ _ p = (s a)⁻¹ * s b := by
  have hΨN : IsCocycleOn N fun a b (_ : Path a b) => (s a)⁻¹ * s b :=
    ⟨fun _ _ _ _ => by group, fun _ _ _ _ _ => rfl⟩
  have hΨV : IsCocycleOn Lᶜ fun a b (_ : Path a b) => (1 : G) :=
    ⟨fun _ _ _ _ => (mul_one 1).symm, fun _ _ _ _ _ => rfl⟩
  obtain ⟨Θ, hΘ, hΘN, hΘV⟩ := exists_isCocycleOn_union_of_eq hN hL.isOpen_compl hΨN hΨV
    fun {a b} p hpN hpL => by rw [hs p hpN hpL, inv_mul_cancel]
  have huniv : N ∪ Lᶜ = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ L
    · exact Or.inl (hLN hx)
    · exact Or.inr hx
  rw [huniv] at hΘ
  exact ⟨Θ, hΘ, fun p hp => hΘV p hp, fun p hp => hΘN p hp⟩

/-- **The side function of a two-sided closed set.**  Let `L` be a closed subset of a simply
connected, locally path-connected space, and let `c` be a continuous function on a
path-connected open neighbourhood `N` of `L` whose zero set in `N` is `L`.  Then there is a
function `f` with values `±1` which is locally constant off `L`, takes the value `1` at the
points of `N` where `c` is positive and the value `-1` at the points of `N` where `c` is
negative. -/
theorem exists_side_function [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {L N : Set X} (hL : IsClosed L) (hN : IsOpen N) (hLN : L ⊆ N) (hNc : IsPathConnected N)
    {c : X → ℝ} (hc : ContinuousOn c N) (hcL : ∀ x ∈ N, c x = 0 ↔ x ∈ L) :
    ∃ f : X → ℤˣ, (∀ x ∉ L, ∀ᶠ y in 𝓝 x, f y = f x) ∧ (∀ x ∈ N, 0 < c x → f x = 1) ∧
      ∀ x ∈ N, c x < 0 → f x = -1 := by
  classical
  -- the cocycle of the sign of `c`
  let sg : X → ℤˣ := fun x => if c x < 0 then -1 else 1
  obtain ⟨Ψ, hΨ, hΨV, hΨN⟩ := exists_isCocycleOn_of_isClosed hL hN hLN sg fun p hpN hpL => by
    simp only [sg, neg_iff_neg_of_path hc hcL p hpN hpL]
  -- on a simply connected space it is a coboundary
  obtain ⟨w, hw⟩ := hΨ.exists_potential_of_loops fun {a} q _ => by
    have h1 := hΨ.map_eq (ContinuousMap.id X) (fun z => mem_univ z) q (Path.refl _)
    rw [congr_of_forall_eq Ψ (q.map (ContinuousMap.id X).continuous) q fun _ => rfl] at h1
    rw [h1]
    exact hΨ.of_forall_eq_const (mem_univ _) _ fun _ => rfl
  have hwL : ∀ {a b : X} (p : Path a b), (∀ t, p t ∉ L) → w a = w b := by
    intro a b p hp
    exact inv_mul_eq_one.1 ((hw p fun _ => mem_univ _).symm.trans (hΨV p hp))
  have hwN : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ N) → w a * sg a = w b * sg b := by
    intro a b p hp
    have h := (hw p fun _ => mem_univ _).symm.trans (hΨN p hp)
    rw [Int.units_inv_eq_self, Int.units_inv_eq_self] at h
    calc w a * sg a = w a * (w a * w b) * sg b := by
          rw [h, mul_assoc, mul_assoc, Int.units_mul_self, mul_one]
      _ = w b * sg b := by rw [← mul_assoc, Int.units_mul_self, one_mul]
  obtain ⟨x₁, hx₁⟩ := hNc.nonempty
  have hwsg : ∀ x ∈ N, w x₁ * sg x₁ * w x = sg x := by
    intro x hx
    obtain ⟨p, hp⟩ := hNc.joinedIn x₁ hx₁ x hx
    rw [hwN p hp, mul_right_comm, Int.units_mul_self, one_mul]
  refine ⟨fun x => w x₁ * sg x₁ * w x, fun x hx => ?_, fun x hx hcx => ?_, fun x hx hcx => ?_⟩
  · obtain ⟨s, ⟨hs, hsc⟩, hsL⟩ := (LocallyPathConnectedSpace.path_connected_basis x).mem_iff.1
      (hL.isOpen_compl.mem_nhds hx)
    filter_upwards [hs] with y hy
    obtain ⟨p, hp⟩ := hsc.joinedIn x (mem_of_mem_nhds hs) y hy
    rw [hwL p fun t => hsL (hp t)]
  · exact (hwsg x hx).trans (if_neg (not_lt.2 hcx.le))
  · exact (hwsg x hx).trans (if_pos hcx)

section Covering

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

/-- **Loops over a set which carries no loop of the base that dies in the base.**  Let `p` be a
covering map from a simply connected space and `W` a subset of the base such that every loop
of `W` which is null-homotopic in the base is null-homotopic in `W`.  Then every loop of the
preimage of `W` is null-homotopic in the preimage of `W`. -/
theorem homotopic_refl_of_isCoveringMap [SimplyConnectedSpace E] (cov : IsCoveringMap p)
    {W : Set B}
    (hW : ∀ (w : W) (q : Path w w),
      (q.map continuous_subtype_val).Homotopic (Path.refl (w : B)) → q.Homotopic (Path.refl w))
    (x : p ⁻¹' W) (γ : Path x x) : γ.Homotopic (Path.refl x) := by
  have cov' : IsCoveringMap (W.restrictPreimage p) := cov.restrictPreimage W
  have h1 : ((γ.map cov'.continuous).map continuous_subtype_val).Homotopic
      (Path.refl ((W.restrictPreimage p x : W) : B)) :=
    Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
      ((SimplyConnectedSpace.paths_homotopic (γ.map continuous_subtype_val)
        (Path.refl (x : E))).map ⟨p, cov.continuous⟩)
  have h2 := hW _ _ h1
  refine Path.Homotopic.Quotient.eq.1 (cov'.injective_path_homotopic_map x x ?_)
  change (Path.Homotopic.Quotient.mk γ).map ⟨_, cov'.continuous⟩ =
    (Path.Homotopic.Quotient.mk (Path.refl x)).map ⟨_, cov'.continuous⟩
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
  exact Path.Homotopic.Quotient.eq.2 (Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl) h2)

end Covering

end Separation
