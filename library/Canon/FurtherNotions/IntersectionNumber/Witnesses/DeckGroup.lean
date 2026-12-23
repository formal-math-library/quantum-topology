/-
The covering transformations of a regular covering form a quotient of the fundamental group.
-/
import Canon.FurtherNotions.IntersectionNumber
import Canon.Topology.InfiniteCyclicCovering.Sanity
import Mathlib.Topology.Homotopy.Lifting

/-!
# The group of a regular covering

Let `p : E → X` be a regular covering with connected space `E` and a base point `e₀` of `E`, and let
`N` be the image of `π₁(E)` in `π₁(X)`.  A covering transformation `τ` gives the class in `π₁(X)/N`
of the loop `p ∘ γ`, for any path `γ` from `e₀` to `τ(e₀)`.  This is an isomorphism of groups.

## Main results

* `FurtherNotions.Wall.exists_deckMulEquiv`: the isomorphism.
* `FurtherNotions.Wall.exists_mulEquiv_deck`: the group of an infinite cyclic covering.
-/

open Topology

noncomputable section

namespace FurtherNotions.Wall

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : C(E, X)} {e₀ : E}

/-- The class of the loop below a path from the base point to a point of its fibre. -/
def loop {e : E} (he : p e = p e₀) (γ : Path e₀ e) : FundamentalGroup.Concat X (p e₀) :=
  FundamentalGroup.Concat.mk ((γ.map p.continuous).cast rfl he.symm)

/-- The loops below closed paths. -/
theorem map_mk (γ : Path e₀ e₀) :
    FundamentalGroup.Concat.map p rfl (FundamentalGroup.Concat.mk γ) = loop rfl γ :=
  MulOpposite.unop_injective (FundamentalGroup.mapOfEq_apply p rfl _)

/-- Every loop lies below a path. -/
theorem exists_loop_eq (hp : IsCoveringMap p) (g : FundamentalGroup.Concat X (p e₀)) :
    ∃ (e : E) (he : p e = p e₀) (γ : Path e₀ e), loop he γ = g := by
  obtain ⟨⟨l⟩⟩ := g
  exact ⟨_, (congrFun (hp.liftPath_lifts l e₀ l.source) 1).trans l.target,
    ⟨hp.liftPath l e₀ l.source, hp.liftPath_zero _ _ _, rfl⟩,
    congrArg FundamentalGroup.Concat.mk (Path.ext (hp.liftPath_lifts l e₀ l.source))⟩

/-- Paths above one loop have one end. -/
theorem eq_of_loop_eq (hp : IsCoveringMap p) {e e' : E} {he : p e = p e₀} {he' : p e' = p e₀}
    {γ : Path e₀ e} {γ' : Path e₀ e'} (h : loop he γ = loop he' γ') : e = e' := by
  have key : ∀ {e : E} (he : p e = p e₀) (γ : Path e₀ e),
      hp.monodromy (FundamentalGroup.toPath (loop he γ).unop) ⟨e₀, rfl⟩ = ⟨e, he⟩ :=
    fun he γ => hp.monodromy_eq_of_map_eq (ex := ⟨e₀, rfl⟩) (ey := ⟨_, he⟩) (.mk γ) rfl
  exact congrArg Subtype.val ((key he γ).symm.trans (h ▸ key he' γ'))

/-- Loops below consecutive paths. -/
theorem loop_mul_mk {e e' : E} (he : p e = p e₀) (he' : p e' = p e₀) (γ : Path e₀ e) (δ : Path e e')
    (l : Path (p e₀) (p e₀)) (hl : ∀ t, l t = p (δ t)) :
    loop he γ * FundamentalGroup.Concat.mk l = loop he' (γ.trans δ) := by
  refine congrArg FundamentalGroup.Concat.mk (Path.ext (funext fun t => ?_))
  simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
  split_ifs
  · rfl
  · exact hl _

/-- Two loops differ by the image of `π₁(E)` when the paths above them have one end. -/
theorem mul_inv_mem_range_iff (hp : IsCoveringMap p) {e e' : E} {he : p e = p e₀}
    {he' : p e' = p e₀} {γ : Path e₀ e} {γ' : Path e₀ e'} :
    loop he' γ' * (loop he γ)⁻¹ ∈ (FundamentalGroup.Concat.map p rfl).range ↔ e = e' := by
  constructor
  · rintro ⟨⟨⟨δ⟩⟩, hδ⟩
    exact eq_of_loop_eq hp ((loop_mul_mk rfl he δ γ ((γ.map p.continuous).cast rfl he.symm)
      fun _ => rfl).symm.trans (eq_mul_inv_iff_mul_eq.1 ((map_mk δ).symm.trans hδ)))
  · rintro rfl
    exact ⟨_, (map_mk (γ'.trans γ.symm)).trans (loop_mul_mk he' rfl γ' γ.symm _ fun _ => rfl).symm⟩

/-- The image of `π₁(E)` is a normal subgroup. -/
theorem normal_range (hp : IsNormalCovering p) :
    (FundamentalGroup.Concat.map p (rfl : p e₀ = p e₀)).range.Normal := by
  refine ⟨?_⟩
  rintro _ ⟨⟨⟨δ⟩⟩, rfl⟩ g
  obtain ⟨e, he, γ, rfl⟩ := exists_loop_eq hp.isCoveringMap g
  obtain ⟨τ, hτ, rfl⟩ := hp.exists_deck e₀ e he.symm
  have h1 : loop he γ * FundamentalGroup.Concat.map p rfl (.mk δ) =
      loop he (γ.trans (δ.map τ.continuous)) :=
    (congrArg _ (map_mk δ)).trans (loop_mul_mk _ _ _ _ _ fun t => (congrFun hτ (δ t)).symm)
  exact h1 ▸ (mul_inv_mem_range_iff hp.isCoveringMap).2 rfl

/-- The group of a universal covering is trivial. -/
theorem range_eq_bot [SimplyConnectedSpace E] :
    (FundamentalGroup.Concat.map p (rfl : p e₀ = p e₀)).range = ⊥ :=
  MonoidHom.range_eq_bot_iff.2 (MonoidHom.ext fun a => by
    rw [show a = 1 from MulOpposite.unop_injective (Subsingleton.elim _ _), map_one, map_one])

variable {N : Subgroup (FundamentalGroup.Concat X (p e₀))} [N.Normal]

/-- Two loops have one class modulo `N` when the paths above them have one end. -/
theorem loop_eq_loop_iff (hp : IsCoveringMap p) (hN : (FundamentalGroup.Concat.map p rfl).range = N)
    {e e' : E} {he : p e = p e₀} {he' : p e' = p e₀} {γ : Path e₀ e} {γ' : Path e₀ e'} :
    (loop he γ : FundamentalGroup.Concat X (p e₀) ⧸ N) = loop he' γ' ↔ e = e' := by
  rw [QuotientGroup.eq, Subgroup.Normal.mem_comm_iff ‹_›, ← hN, mul_inv_mem_range_iff hp]

/-- **The covering transformations form the group `π₁(X)/N`**: the transformation `τ` is the class
of the loop below any path from the base point to its translate. -/
theorem exists_deckMulEquiv [PathConnectedSpace E] (hp : IsNormalCovering p)
    (hN : (FundamentalGroup.Concat.map p rfl).range = N) :
    ∃ φ : deckTransformations p ≃* FundamentalGroup.Concat X (p e₀) ⧸ N,
      ∀ τ (γ : Path e₀ (τ.1 e₀)), φ τ = loop (congrFun τ.2 e₀) γ := by
  have hc := hp.isCoveringMap
  let φ : deckTransformations p → FundamentalGroup.Concat X (p e₀) ⧸ N :=
    fun τ => loop (congrFun τ.2 e₀) (PathConnectedSpace.somePath e₀ (τ.1 e₀))
  have hφ : ∀ τ (γ : Path e₀ (τ.1 e₀)), φ τ = loop (congrFun τ.2 e₀) γ :=
    fun τ γ => (loop_eq_loop_iff hc hN).2 rfl
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' φ fun τ σ => ?_) ⟨fun τ σ h => ?_, fun g => ?_⟩, hφ⟩
  · let γ := PathConnectedSpace.somePath e₀ (τ.1 e₀)
    let δ := PathConnectedSpace.somePath e₀ (σ.1 e₀)
    rw [hφ (τ * σ) (γ.trans (δ.map τ.1.continuous))]
    exact congrArg _ (loop_mul_mk _ _ γ (δ.map τ.1.continuous) _ fun t =>
      (congrFun τ.2 (δ t)).symm).symm
  · have h1 := (loop_eq_loop_iff hc hN).1 h
    exact Subtype.ext (Homeomorph.ext (congrFun (hc.eq_of_comp_eq τ.1.continuous σ.1.continuous
      (τ.2.trans σ.2.symm) e₀ h1)))
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨e, he, γ, rfl⟩ := exists_loop_eq hc g
    obtain ⟨τ, hτ, rfl⟩ := hp.exists_deck e₀ e he.symm
    exact ⟨⟨τ, hτ⟩, hφ ⟨τ, hτ⟩ γ⟩

variable {t : E ≃ₜ E}

/-- An infinite cyclic covering is regular. -/
theorem isNormalCovering (hp : IsInfiniteCyclicCovering p t) : IsNormalCovering p :=
  ⟨hp.1, fun e e' h => have ⟨n, hn⟩ := (hp.2.2.2.1 e e').1 h
    ⟨t ^ n, (hp.comp_eq_iff_mem_zpowers _).2 ⟨n, rfl⟩, hn⟩⟩

/-- The group of covering transformations is that of the integers. -/
theorem exists_mulEquiv_deck (hp : IsInfiniteCyclicCovering p t) :
    ∃ φ : Multiplicative ℤ ≃* deckTransformations p, ∀ n : ℤ,
      φ (.ofAdd n) = ⟨t ^ n, (hp.comp_eq_iff_mem_zpowers _).2 ⟨n, rfl⟩⟩ := by
  refine ⟨MulEquiv.ofBijective (zpowersHom _ (⟨t, hp.comp_eq⟩ : deckTransformations p))
    ⟨fun m n h => hp.zpow_injective (congrArg Subtype.val h), fun τ => ?_⟩, fun n => rfl⟩
  obtain ⟨n, hn⟩ := (hp.comp_eq_iff_mem_zpowers _).1 τ.2
  exact ⟨.ofAdd n, Subtype.ext hn⟩

end FurtherNotions.Wall
