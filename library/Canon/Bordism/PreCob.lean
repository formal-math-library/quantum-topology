/-
The simplicial spaces of non-compact bordisms embedded in a vector space times the line.
-/
import Canon.Bordism.Higher.SubmanifoldSpace
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Non-compact embedded bordisms

For a finite-dimensional real vector space `V`, a simplex of degree `k` of the space of
pre-cobordisms in `V` is a submanifold `M` of `V × ℝ`, proper over the line and perhaps not
compact, with `k + 1` regular levels `t_0 ≤ ⋯ ≤ t_k` of its height. The levels are real numbers
and the submanifold is a point of the space of closed submanifolds of `V × ℝ` with the slab
topology, in which a neighbourhood controls a submanifold on a whole slab `V × [-R, R]`: a
submanifold may be pushed off to infinity along the line but not in the directions of `V`.
Simplicial operators act on the levels and leave the submanifold alone.

## Main definitions

* `HigherBord.slabSubmanifoldSpace V n`: the closed submanifolds of `V × ℝ` with the slab topology.
* `HigherBord.PreCobPoint V n k`: the simplices of degree `k`, with their topology.
* `HigherBord.preCob V n`: the simplicial space they form.
* `HigherBord.preCobStrictInclusion V n`: the inclusion of the semisimplicial space of the
  simplices with distinct levels.
-/

universe u

open Set Function CategoryTheory Opposite
open scoped Topology Simplicial

noncomputable section

namespace HigherBord

variable (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ)

/-- The slab topology on the closed submanifolds of `V × ℝ`: a set is open when it contains,
with each of its submanifolds `M`, all those that agree on some slab `V × [-R, R]` with an
embedded copy of `M` close to the inclusion in the Whitney sense. -/
@[instance_reducible]
def slabTopology : TopologicalSpace (ClosedSubmanifold (univ : Set (V × ℝ)) n) where
  IsOpen s := ∀ M ∈ s, ∃ (R : ℝ) (k : ℕ) (ε : M.1 → ℝ), Continuous ε ∧ (∀ x, 0 < ε x) ∧
    M.basicNhd (Prod.snd ⁻¹' Icc (-R) R) k ε ⊆ s
  isOpen_univ _ _ := ⟨0, 0, fun _ => 1, continuous_const, fun _ => one_pos, subset_univ _⟩
  isOpen_inter s t hs ht M hM := by
    obtain ⟨R, k, ε, hε, hεpos, hsub⟩ := hs M hM.1
    obtain ⟨R', k', ε', hε', hεpos', hsub'⟩ := ht M hM.2
    have hl : R ≤ max R R' := le_max_left _ _
    have hr : R' ≤ max R R' := le_max_right _ _
    exact ⟨max R R', max k k', fun x => min (ε x) (ε' x), hε.min hε',
      fun x => lt_min (hεpos x) (hεpos' x), subset_inter
        ((ClosedSubmanifold.basicNhd_mono (preimage_mono (Icc_subset_Icc (neg_le_neg hl) hl))
          (le_max_left k k') fun x => min_le_left _ _).trans hsub)
        ((ClosedSubmanifold.basicNhd_mono (preimage_mono (Icc_subset_Icc (neg_le_neg hr) hr))
          (le_max_right k k') fun x => min_le_right _ _).trans hsub')⟩
  isOpen_sUnion S hS := by
    rintro M ⟨s, hs, hMs⟩
    obtain ⟨R, k, ε, hε, hεpos, hsub⟩ := hS s hs M hMs
    exact ⟨R, k, ε, hε, hεpos, hsub.trans (subset_sUnion_of_mem hs)⟩

/-- The space of the closed submanifolds of `V × ℝ` of dimension `n` with the slab topology. -/
def slabSubmanifoldSpace : TopCat.{u} :=
  @TopCat.of (ClosedSubmanifold (univ : Set (V × ℝ)) n) (slabTopology V n)

/-- The pairs of `k + 1` levels and a closed `n`-dimensional submanifold of `V × ℝ`. -/
abbrev PreCobPair (k : ℕ) : Type u :=
  (Fin (k + 1) → ℝ) × ↥(slabSubmanifoldSpace V n)

variable {V n} in
/-- The submanifold of a pair. -/
def PreCobPair.manifold {k : ℕ} (p : PreCobPair V n k) : Set (V × ℝ) :=
  Subtype.val p.2

/-- The levels increase weakly, the height is proper on the submanifold, and none of the levels
is a critical value of it: at each point at one of these heights some tangent vector is not
horizontal. -/
def IsPreCobPair {k : ℕ} (p : PreCobPair V n k) : Prop :=
  Monotone p.1 ∧ IsProperMap (fun x : p.manifold => (x : V × ℝ).2) ∧
    ∀ i, ∀ x ∈ p.manifold, x.2 = p.1 i → ∃ v ∈ tangentSpace p.manifold x, v.2 ≠ 0

/-- The simplices of degree `k`, as a subspace of the product of `ℝ^(k+1)` and the space of
closed submanifolds of `V × ℝ` with the slab topology. -/
abbrev PreCobPoint (k : ℕ) : Type u :=
  {p : PreCobPair V n k // IsPreCobPair V n p}

variable {V n}

/-- The simplex with the levels composed with a monotone map, and the same submanifold. -/
def PreCobPoint.reindex {k m : ℕ} (θ : Fin (k + 1) →o Fin (m + 1)) (x : PreCobPoint V n m) :
    PreCobPoint V n k :=
  ⟨(x.1.1 ∘ θ, x.1.2), x.2.1.comp θ.monotone, x.2.2.1, fun _ => x.2.2.2 _⟩

theorem PreCobPoint.continuous_reindex {k m : ℕ} (θ : Fin (k + 1) →o Fin (m + 1)) :
    Continuous (PreCobPoint.reindex θ : PreCobPoint V n m → PreCobPoint V n k) :=
  Continuous.subtype_mk (((Pi.continuous_precomp (θ : Fin (k + 1) → Fin (m + 1))).comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _

variable (V n)

/-- The simplicial space of non-compact `n`-dimensional bordisms embedded in `V × ℝ`: in degree
`k` the pairs of a submanifold `M ⊆ V × ℝ` on which the height is proper and of levels
`t_0 ≤ ⋯ ≤ t_k` none of which is a critical value, with the topology of the product of
`ℝ^(k+1)` and the space of closed submanifolds of `V × ℝ` with the slab topology, in which
nearby submanifolds are controlled on whole slabs `V × [-R, R]`; simplicial operators reindex
the levels.

See more: lurie-classification-tft-cobordism-hypothesis p.36
See more: lurie-classification-tft-cobordism-hypothesis p.36
Convention: the topology is that of Galatius–Madsen–Tillmann–Weiss: near `M` are the submanifolds equal over a slab `V × [-R, R]` to a `C^∞`-small displacement of `M`, so things move off to infinity only along `ℝ`. `V` is meant finite-dimensional; any norm gives its topology. A point of `M` is critical when all tangent vectors there are horizontal, so for `n = 0` every point is. -/
def preCob : SimplicialObject TopCat.{u} where
  obj k := TopCat.of (PreCobPoint V n k.unop.len)
  map θ := TopCat.ofHom ⟨_, PreCobPoint.continuous_reindex θ.unop.toOrderHom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The semisimplicial space of the simplices with distinct levels `t_0 < ⋯ < t_k`. -/
def preCobStrict : SemiSimplexCategoryᵒᵖ ⥤ TopCat.{u} where
  obj k := TopCat.of {x : PreCobPoint V n k.unop.len // StrictMono x.1.1}
  map θ := TopCat.ofHom ⟨fun x =>
      ⟨PreCobPoint.reindex (SemiSimplexCategory.homEquiv θ.unop).toOrderHom x.1,
        x.2.comp (SemiSimplexCategory.homEquiv θ.unop).strictMono⟩,
    ((PreCobPoint.continuous_reindex _).comp continuous_subtype_val).subtype_mk _⟩
  map_id k := ConcreteCategory.hom_ext _ _ fun x => by
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
    change x.1.1.1 ∘ SemiSimplexCategory.homEquiv (𝟙 k).unop = x.1.1.1
    rw [unop_id, SemiSimplexCategory.homEquiv_id]
    rfl
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => by
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
    change x.1.1.1 ∘ SemiSimplexCategory.homEquiv (f ≫ g).unop = (x.1.1.1 ∘ _) ∘ _
    rw [unop_comp, SemiSimplexCategory.homEquiv_comp]
    rfl

/-- The inclusion of the semisimplicial space of the simplices with levels `t_0 < ⋯ < t_k`,
open subspaces degree by degree, in the underlying semisimplicial space of all simplices.

See more: lurie-classification-tft-cobordism-hypothesis p.36
Convention: the underlying semisimplicial space is the restriction along the inclusion of the semisimplex category in the simplex category. -/
def preCobStrictInclusion :
    preCobStrict V n ⟶ SemiSimplexCategory.toSimplexCategory.op ⋙ preCob V n where
  app k := TopCat.ofHom ⟨fun x : {x : PreCobPoint V n k.unop.len // StrictMono x.1.1} => x.1,
    continuous_subtype_val⟩
  naturality _ _ _ := rfl

end HigherBord
