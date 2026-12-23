/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.ThomHomomorphism
import Canon.Lemmas.KTheory.FHT.Witness

/-!
# The Pontryagin product

Let a compact group `G` of unitary matrices act on itself by conjugation.  An isomorphism of the
exterior square of a twisting with its pull-back along the multiplication `m : G × G → G` gives the
twisted `K`-theory of `G` a product: the push-forward of exterior products along `m`.

## Main definitions

* `KTheory.MultiplicationIso.IsAssociative`: compatibility with triple products.
* `KTheory.suspendedSquare`: the pairing for the exterior products.
* `KTheory.ConjugationTwisting.mulTube`: the tubular neighbourhood for the push-forward.
* `KTheory.ConjugationTwisting.IsPontryaginProduct`: the Pontryagin product.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section multiplication

variable {G H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} (μ : MultiplicationIso τ)

/-- The isomorphism `μ` over the multiplication is **compatible with triple products**: the two
isomorphisms that it gives between the exterior cube of the twisting and its pull-back along
`(g, h, k) ↦ g h k` are isomorphic.  An isomorphism between them is a family of unitary operators
`W p q r` that move the frames `(p q) r` to `p (q r)`, strongly continuous, natural for changes of
frame and invariant under the group. -/
def MultiplicationIso.IsAssociative : Prop :=
  ∃ W : P → P → P → unitary (H →L[ℂ] H),
    (∀ v, Continuous fun x : P × P × P => (W x.1 x.2.1 x.2.2 : H →L[ℂ] H) v) ∧
    (∀ p q r, τ.act (μ.frame (μ.frame p q) r) (W p q r) = μ.frame p (μ.frame q r)) ∧
    (∀ p q r (u v w : unitary (H →L[ℂ] H)),
      μ.left (μ.left u * μ.right v) * μ.right w *
          (W (τ.act p u) (τ.act q v) (τ.act r w) : H →L[ℂ] H) =
        W p q r * (μ.left u * μ.right (μ.left v * μ.right w))) ∧
    ∀ (g : G) p q r, W (g • p) (g • q) (g • r) = W p q r

/-- The pairing of the suspended twisting with itself that an isomorphism over the multiplication
gives. -/
def suspendedSquare (d : ℕ) :
    CompactOperatorBundle.Pairing (τ.suspension d) (τ.suspension d)
      (τ.pullback (⟨Conjugation.mulMap.1.comp ⟨fun y => (y.1.1, y.2.1), by fun_prop⟩,
        fun g y => Conjugation.mulMap.2 g (y.1.1, y.2.1)⟩ :
          EquivariantMap G (Suspended G (Conjugation G) d × Suspended G (Conjugation G) d)
            (Conjugation G)))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G
        (Suspended G (Conjugation G) d × Suspended G (Conjugation G) d)
        (Suspended G (Conjugation G) d × Suspended G (Conjugation G) d)) where
  tensor := μ.tensor
  inner_tensor := μ.inner_tensor
  dense_tensor := μ.dense_tensor
  left := μ.left
  left_tensor := μ.left_tensor
  right := μ.right
  right_tensor := μ.right_tensor
  frame p q := ⟨((p.1.1, q.1.1), μ.frame p.1.2 q.1.2), by
    change Conjugation.mulMap.1 (p.1.1.1, q.1.1.1) = τ.proj (μ.frame p.1.2 q.1.2)
    rw [μ.proj_frame, show τ.proj p.1.2 = p.1.1.1 from p.2.symm,
      show τ.proj q.1.2 = q.1.1.1 from q.2.symm]⟩
  continuous_frame := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
    exact μ.continuous_frame.comp
      (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_subtype_val).comp continuous_snd))
  proj_frame _ _ := rfl
  frame_smul g p q := Subtype.ext (Prod.ext rfl (μ.frame_smul g p.1.2 q.1.2))
  frame_act_left p q u := by
    obtain ⟨w, hw, h⟩ := μ.frame_act_left p.1.2 q.1.2 u
    exact ⟨w, hw, Subtype.ext (Prod.ext rfl h)⟩
  frame_act_right p q v := by
    obtain ⟨w, hw, h⟩ := μ.frame_act_right p.1.2 q.1.2 v
    exact ⟨w, hw, Subtype.ext (Prod.ext rfl h)⟩

end multiplication

namespace ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {d : ℕ}

variable (G) in
/-- The orthogonal projection of the matrices on the Lie algebra of the group. -/
def lieProjection : MatrixConj G →ₗ[ℝ] AdjointSpace G :=
  ((entries (G := G)).symm.toLinearMap ∘ₗ
    ((adjointSubspace G).map (entries (G := G)).toLinearMap).starProjection.toLinearMap ∘ₗ
      (entries (G := G)).toLinearMap).codRestrict (adjointSubspace G) fun A => by
    obtain ⟨B, hB, h⟩ := Submodule.mem_map.1
      (((adjointSubspace G).map (entries (G := G)).toLinearMap).starProjection_apply_mem
        (entries A))
    simpa [← h] using hB

/-- The projection commutes with the action of the group by conjugation. -/
theorem lieProjection_smul (g : G) (A : MatrixConj G) :
    lieProjection G (g • A) = g • lieProjection G A := by
  let K := (adjointSubspace G).map (entries (G := G)).toLinearMap
  have h : ∀ B : MatrixConj G, entries (lieProjection G B).out = K.starProjection (entries B) :=
    fun B => (entries (G := G)).apply_symm_apply _
  refine Subtype.ext ((entries (G := G)).injective ((h _).trans ?_))
  refine K.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.mem_map_of_mem (g • lieProjection G A).2) ?_
  rintro _ ⟨C, hC, rfl⟩
  have hg : C = g • g⁻¹ • C := (smul_inv_smul g C).symm
  have h0 := K.starProjection_inner_eq_zero (entries A) (entries (g⁻¹ • C))
    (Submodule.mem_map_of_mem (smul_mem_adjointSubspace G g⁻¹ hC))
  rw [← h, inner_sub_left] at h0
  show ⟪entries (g • A) - entries (g • (lieProjection G A).out), entries C⟫ = 0
  rw [inner_sub_left, hg, inner_entries_smul, inner_entries_smul, h0]

/-- The map of the tubular neighbourhood is continuous. -/
theorem continuous_tubeMap_lieProjection (δ : ℝ) :
    Continuous (tubeMap (G := G) (d := d) (lieProjection G) (squeeze δ)) :=
  ((continuous_tubeMap (lieProjection G) (lieProjection G) (Φ := fun q => squeeze δ q.2)
    (continuous_squeeze.comp continuous_snd)).comp
      (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).congr fun q => by simp

/-- A tubular neighbourhood, of radius `δ`, of the embedding `(g, h) ↦ (g h, g)` of `G × G` in
`G × M`, `M` the matrices, times the Lie algebra `𝔤`: the map of `G × G × M` to `G × M × 𝔤` that
takes `(g, h, A)` to `(g h, g (1 + A' - π A'), π A')`, with `A' = δ A / (1 + ‖A‖)` and `π` the
orthogonal projection on `𝔤`.  The coordinates in `ℝ^d × ℝ^d` are kept. -/
def mulTube (δ : ℝ) : EquivariantMap G (PairSpace G d × MatrixConj G)
    ((Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d) :=
  ⟨⟨fun q =>
      let A : MatrixConj G := MatrixConj.mk (squeeze δ q.2.out)
      (((Conjugation.mk (q.1.1.1.out * q.1.2.1.out), q.1.1.2), MatrixConj.mk
        (toMatrix G q.1.1.1.out * (1 + (A.out - (lieProjection G A).out.out)))),
        (lieProjection G A, q.1.2.2)),
    continuous_tubeMap_lieProjection δ⟩,
    tubeMap_smul lieProjection_smul (squeeze_smul δ)⟩

/-- It lies over the multiplication. -/
theorem targetMap_mulTube (δ : ℝ) (q : PairSpace G d × MatrixConj G) :
    (targetMap d).1 ((mulTube δ).1 q) = (sourceMap d).1 q :=
  rfl

variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G (Conjugation G) H P) [CompactSpace G]

/-- The class `y` is the **Pontryagin product** of `a` and `b` in degree `-d`, for `d` the dimension
of the group: the push-forward `m_!(a ⊠ b)` of their exterior product along the multiplication
`m : G × G → G`, for the orientation `S`.  That it is this push-forward, for every tubular
neighbourhood, is `KTheory.ConjugationTwisting.isPontryaginProduct_iff_pushforward`.

Convention: the source's consistent orientation is an argument: the isomorphism `μ` of twistings, compatible with triple products, and spinors `S` of `𝔤 × ℝ^d`, which exist for simply connected `G`; degree `-d` is `d = dim G` by periodicity.

In the source the twisting also contains one by the adjoint representation.  For a compact, simply
connected group that one is trivial (`KTheory.Spinors.exists_isCliffordTrivial`) and the spinors `S`
exist (`KTheory.Spinors.nonempty_spinOrientation`).  For every compact group, `SO(3)` too, it is
accounted for by the degree of the adjoint representation.  There two classes have exactly one
product, `KTheory.ConjugationTwisting.exists_existsUnique_isPontryaginProductIn_adjoint`.  Where `S`
exists, the Thom isomorphisms identify it with the product here,
`KTheory.ConjugationTwisting.exists_addEquiv_isPontryaginProduct`.

The exterior product `a ⊠ b` is a class for the pull-back of the twisting along `m`, which `μ`
identifies with the exterior square, compatibly with triple products.  Let `M` be the matrices.  The
normal bundle of the embedding `(g, h) ↦ (g h, g)` of `G × G` in `G × M` has as sum with the Lie
algebra `𝔤` the trivial bundle `M`, and `mulTube` is an open embedding of this sum.  So `m_!(a ⊠ b)`
is the class whose product with the Thom classes of `M` and of `𝔤 × ℝ^d` is the extension by zero of
the product of `a ⊠ b` with the Thom class of `M`.  The tube has any small radius `δ`, all being
isotopic.

As `K`-theory has period two, the degree `-d` is `dim G`.  The Thom class of the spinors of
`𝔤 × ℝ^d`, which orient the multiplication, brings the exterior product from degree `-2d` to `-d`;
the spinors of `M`, on both sides, do not matter.  The spinors of `𝔤 × ℝ^d` also orient the
push-forward from the identity element, and no other orientation of `G` is chosen.

See more: teleman-five-lectures-tft p.11
See more: fht-consistent-orientation-moduli p.6 -/
def IsPontryaginProduct (μ : MultiplicationIso τ) (S : SpinOrientation G d)
    (a b y : τ.TwistedKDegree d) : Prop :=
  μ.IsAssociative ∧ d = Module.finrank ℝ (AdjointSpace G) ∧
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ hδ : IsOpenEmbedding (mulTube (G := G) (d := d) δ).1,
    τ.pushOpen (sourceMap d) (targetMap d) (mulTube δ) (targetMap_mulTube δ) hδ
        (τ.thomHom (pairMul d) S.matrices
          ((suspendedSquare μ d).exteriorProduct IsHomeomorph.id a b)).1 =
      (τ.thomHom (baseMap d) S.lie (τ.thomHom (EquivariantMap.fst :
        EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)) S.matrices y)).1

end ConjugationTwisting

end KTheory
