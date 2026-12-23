import Canon.Lemmas.ConfigurationSpace.Covering
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Homotopy.Lifting

/-!
# The permutation of a loop of unordered configurations

In a Hausdorff space the lift of a loop of unordered configurations of finitely many points, from
an ordering `w`, ends at `w` with its labels permuted. This gives a homomorphism from the
fundamental group, in Mathlib's order of composition, to the permutations of the labels; its
kernel consists of the loops of ordered configurations, and it is surjective when these form a
path connected space.

## Main results

* `UnorderedConfigurationSpace.exists_monodromy_hom`: the homomorphism and its kernel.
* `UnorderedConfigurationSpace.existsUnique_deck`: the deck transformations.
* `UnorderedConfigurationSpace.card_fibre`: the fibres have `n!` points.
-/

open Function Set Topology
open scoped unitInterval

namespace UnorderedConfigurationSpace

variable {ι : Type*} {M : Type*} [TopologicalSpace M]

/-- Forgetting the order, as a bundled map. -/
abbrev mkC : C(TopCat.configurationSpace ι M, UnorderedConfigurationSpace ι M) :=
  ⟨mk, continuous_mk⟩

/-- A permutation is determined by the tuple that it makes of a tuple. -/
theorem permute_left_injective (w : TopCat.configurationSpace ι M) :
    Injective fun g : Equiv.Perm ι => permute g w := fun _ _ h =>
  Equiv.ext fun i => w.2 (congrFun (congrArg Subtype.val h) i)

/-- The orderings of one configuration correspond to the permutations. -/
theorem card_fibre [Fintype ι] (x : UnorderedConfigurationSpace ι M) :
    Nat.card ↥(mk ⁻¹' {x} : Set (TopCat.configurationSpace ι M)) =
      (Fintype.card ι).factorial := by
  classical
  obtain ⟨w, rfl⟩ := mk_surjective x
  have hb : Bijective fun g : Equiv.Perm ι =>
      (⟨permute g w, mk_permute g w⟩ : ↥(mk ⁻¹' {mk w} : Set (TopCat.configurationSpace ι M))) :=
    ⟨fun g g' h => permute_left_injective w (congrArg Subtype.val h), fun z => by
      obtain ⟨g, hs⟩ := mk_eq_mk_iff.1 (show mk w = mk z.1 from z.2.symm)
      exact ⟨g, Subtype.ext (Subtype.ext hs.symm)⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_eq_fintype_card, Fintype.card_perm]

/-- When the ordered configurations form a connected space, every self map over the unordered
configurations is the action of exactly one permutation. -/
theorem existsUnique_deck [T2Space M] [Finite ι] [PreconnectedSpace (TopCat.configurationSpace ι M)]
    [Nonempty (TopCat.configurationSpace ι M)]
    {h : TopCat.configurationSpace ι M → TopCat.configurationSpace ι M} (hc : Continuous h)
    (hh : ∀ w, mk (h w) = mk w) : ∃! g : Equiv.Perm ι, ∀ w, h w = permute g w := by
  obtain ⟨w₀⟩ := ‹Nonempty (TopCat.configurationSpace ι M)›
  obtain ⟨g, hs⟩ := mk_eq_mk_iff.1 (hh w₀).symm
  refine ⟨g, congrFun ((isCoveringMap_mk (ι := ι) (M := M)).eq_of_comp_eq hc (continuous_permute g)
    (funext fun w => (hh w).trans (mk_permute g w).symm) w₀ (Subtype.ext hs)), fun g' hg' =>
    permute_left_injective w₀ ((hg' w₀).symm.trans (Subtype.ext hs))⟩

/-- **The permutation of a loop.** There is a homomorphism to the permutations of the labels that
says where the lifts from `w₀` end; its kernel is the image of the ordered loops, and it is
surjective when the ordered configurations form a path connected space. -/
theorem exists_monodromy_hom [T2Space M] [Finite ι] (w₀ : TopCat.configurationSpace ι M) :
    ∃ φ : FundamentalGroup (UnorderedConfigurationSpace ι M) (mk w₀) →* Equiv.Perm ι,
      (∀ (γ : Path (mk w₀) (mk w₀)) (δ : C(I, TopCat.configurationSpace ι M)), δ 0 = w₀ →
        (∀ t, mk (δ t) = γ t) →
          δ 1 = permute (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) w₀) ∧
      φ.ker = (FundamentalGroup.map mkC w₀).range ∧
      (PathConnectedSpace (TopCat.configurationSpace ι M) → Surjective φ) := by
  let := permAction (ι := ι) (M := M)
  have hq := isQuotientCoveringMap_mk (ι := ι) (M := M)
  have cov := hq.isCoveringMap
  let e₀ : ↥(mk ⁻¹' {mk w₀} : Set (TopCat.configurationSpace ι M)) := ⟨w₀, rfl⟩
  have hs : ∀ b : FundamentalGroup (UnorderedConfigurationSpace ι M) (mk w₀),
      ∃ g : Equiv.Perm ι, (cov.monodromy b e₀).1 = permute g w₀ := fun b => by
    obtain ⟨g, hs⟩ := mk_eq_mk_iff.1 (show mk w₀ = mk (cov.monodromy b e₀).1 from
      (cov.monodromy b e₀).2.symm)
    exact ⟨g, Subtype.ext hs⟩
  choose f hf using hs
  have hone : f 1 = 1 := permute_left_injective w₀ (by
    show permute (f 1) w₀ = permute 1 w₀
    rw [← hf, FundamentalGroup.one_def, cov.monodromy_refl]
    exact Subtype.ext rfl)
  have hmul : ∀ a b, f (a * b) = f a * f b := fun a b => permute_left_injective w₀ (by
    show permute (f (a * b)) w₀ = permute (f a * f b) w₀
    rw [← hf, FundamentalGroup.mul_def, cov.monodromy_trans_apply]
    have hb : cov.monodromy b e₀ = hq.toPermFiber (mk w₀) (f b)⁻¹ e₀ := Subtype.ext (by
      rw [hf]
      show _ = permute (f b)⁻¹⁻¹ w₀
      rw [inv_inv])
    rw [hb, hq.monodromy_toPermFiber]
    show permute (f b)⁻¹⁻¹ (cov.monodromy a e₀).1 = _
    rw [hf, inv_inv]
    exact Subtype.ext rfl)
  refine ⟨⟨⟨f, hone⟩, hmul⟩, fun γ δ h0 hδ => ?_, ?_, fun hpc g => ?_⟩
  · refine Eq.trans ?_ (hf _)
    show δ 1 = cov.liftPath γ w₀ _ 1
    exact congrArg (fun F : C(I, TopCat.configurationSpace ι M) => F 1)
      ((cov.eq_liftPath_iff' _).2 ⟨funext hδ, h0⟩)
  · ext b
    constructor
    · intro hb
      have he : cov.monodromy b e₀ = e₀ := Subtype.ext (by
        rw [hf, show f b = 1 from hb]
        exact Subtype.ext rfl)
      refine ⟨(cov.liftPathQuotient b e₀).cast rfl (congrArg Subtype.val he).symm, ?_⟩
      show Path.Homotopic.Quotient.map _ mkC = b
      rw [Path.Homotopic.Quotient.map_cast, cov.map_liftPathQuotient]
      induction b using Path.Homotopic.Quotient.ind with
      | mk γ => exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
    · rintro ⟨p, rfl⟩
      refine permute_left_injective w₀ ?_
      show permute (f (Path.Homotopic.Quotient.map p mkC)) w₀ = permute 1 w₀
      rw [← hf]
      exact (congrArg Subtype.val (cov.monodromy_map p)).trans (Subtype.ext rfl)
  · let δ : Path w₀ (permute g w₀) := hpc.somePath _ _
    let γ : Path (mk w₀) (mk w₀) := (δ.map continuous_mk).cast rfl (mk_permute g w₀).symm
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ),
      permute_left_injective w₀ ?_⟩
    show permute (f _) w₀ = permute g w₀
    rw [← hf]
    show cov.liftPath γ w₀ _ 1 = _
    rw [← (cov.eq_liftPath_iff' _).2 ⟨funext fun t => rfl, δ.source⟩]
    exact δ.target

end UnorderedConfigurationSpace
