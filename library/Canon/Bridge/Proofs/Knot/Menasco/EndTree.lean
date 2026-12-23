/-
The edges over the tori of the ends in the tree of a cut that contains them.
-/
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Other.Proofs.Lemmas.Manifold.Torus.TimesInterval
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ParallelRegion

/-!
# The edges over the tori of the ends

Let a two-sided surface `X` contain tori `D j`, each of which cuts off an end in the shape of a
half collar, and let the open half collars miss `X`.  In the tree of `X` a vertex over an open half
collar then has one edge only, this edge lies over the torus, and each edge over a torus has such
an end.  When `X` consists of the tori alone the tree is a star about the vertex of the rest.

## Main results

* `Canon.TwoSidedCut.eq_of_side_liesOver_end`, `Canon.TwoSidedCut.liesOver_of_side_liesOver_end`,
  `Canon.TwoSidedCut.side_ofSubset_liesOver_end`: the ends of the edges over the tori;
* `Canon.manifoldInterior_eq_univ_of_cover`, `Canon.isPi1Injective_of_cover`: surfaces in parts;
* `Canon.TwoSidedCut.exists_centre`: the star.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Topology.Homotopy
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon

namespace Piece

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {W A : Set M}

/-- A piece lies over a part of its set. -/
def LiesOver (A : Set M) (v : Piece x₀ W) : Prop :=
  ∃ (x : M) (hx : x ∈ W) (p : Quotient x₀ x), of hx p = v ∧ x ∈ A

/-- Over a part that paths in the set do not leave, a piece lies with all its classes. -/
theorem liesOver_of_iff
    (hA : ∀ {x y : M} (η : Path x y), (∀ t, η t ∈ W) → x ∈ A → y ∈ A)
    {x : M} (hx : x ∈ W) (p : Quotient x₀ x) : LiesOver A (of hx p) ↔ x ∈ A := by
  refine ⟨?_, fun h => ⟨x, hx, p, rfl, h⟩⟩
  rintro ⟨y, hy, q, he, hyA⟩
  obtain ⟨η, hη, -⟩ := of_eq_of_iff.1 he
  exact hA η hη hyA

/-- Loops keep what a piece lies over. -/
theorem LiesOver.smul {v : Piece x₀ W} (h : LiesOver A v) (g : FundamentalGroup M x₀) :
    LiesOver A (g • v) := by
  obtain ⟨x, hx, p, rfl, hxA⟩ := h
  exact ⟨x, hx, _, (smul_of g hx p).symm, hxA⟩

/-- A piece that lies over one part lies over each larger one. -/
theorem LiesOver.mono {B : Set M} {v : Piece x₀ W} (h : LiesOver A v) (hAB : A ⊆ B) :
    LiesOver B v := by
  obtain ⟨x, hx, p, hv, hxA⟩ := h
  exact ⟨x, hx, p, hv, hAB hxA⟩

end Piece

/-- A set in finitely many closed parts that do not meet is a surface without boundary if the
parts are. -/
theorem manifoldInterior_eq_univ_of_cover {M : Type*} [TopologicalSpace M] [T2Space M]
    {κ : Type*} [Finite κ] (S : κ → Set M) {U : Set M} (hU : U = ⋃ k, S k)
    (hcl : ∀ k, IsClosed (S k)) (hd : Pairwise fun j k => Disjoint (S j) (S k))
    (hi : ∀ k, manifoldInterior 2 (S k) = univ) : manifoldInterior 2 U = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hU.subset x.2)
  have hL : S k ⊆ U := hU.symm ▸ subset_iUnion S k
  set R := ⋃ j ∈ {j | j ≠ k}, S j
  have hR : IsClosed R := (toFinite _).isClosed_biUnion fun j _ => hcl j
  have : Nonempty (S k) := ⟨⟨x, hk⟩⟩
  have hj : IsOpenEmbedding (inclusion hL) := ⟨IsEmbedding.inclusion hL, by
    rw [range_inclusion]
    convert (hR.preimage continuous_subtype_val).isOpen_compl using 1
    refine ext fun z => ⟨fun h h' => ?_, fun h => ?_⟩
    · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 h'
      exact (hd hj).ne_of_mem hzj h rfl
    · obtain ⟨j, hzj⟩ := mem_iUnion.1 (hU.subset z.2)
      rcases eq_or_ne j k with rfl | hjk
      · exact hzj
      · exact absurd (mem_iUnion₂.2 ⟨j, hjk, hzj⟩) h⟩
  exact (OpenPartialHomeomorph.mem_manifoldInterior_iff
    (hj.toOpenPartialHomeomorph (inclusion hL)) (mem_univ (⟨x, hk⟩ : S k))).1
      (hi k ▸ mem_univ _)

/-- A set in finitely many closed parts that do not meet is π₁-injective if the parts are. -/
theorem isPi1Injective_of_cover {M : Type*} [TopologicalSpace M] {κ : Type*} [Finite κ]
    (S : κ → Set M) {U : Set M} (hU : U = ⋃ k, S k) (hcl : ∀ k, IsClosed (S k))
    (hd : Pairwise fun j k => Disjoint (S j) (S k)) (hi : ∀ k, IsPi1Injective (S k)) :
    IsPi1Injective U := fun x => by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hU.subset x.2)
  have hL : S k ⊆ U := hU.symm ▸ subset_iUnion S k
  set R := ⋃ j ∈ {j | j ≠ k}, S j
  have hR : IsClosed R := (toFinite _).isClosed_biUnion fun j _ => hcl j
  let L' : Set U := Subtype.val ⁻¹' S k
  let ψ : C(L', S k) := ⟨fun z => ⟨z.1.1, z.2⟩, by fun_prop⟩
  let ψ' : C(S k, L') := ⟨fun z => ⟨⟨z.1, hL z.2⟩, z.2⟩, by fun_prop⟩
  have hcl' : IsClopen L' := ⟨(hcl k).preimage continuous_subtype_val, by
    convert (hR.preimage (continuous_subtype_val : Continuous
      (Subtype.val : U → M))).isOpen_compl using 1
    refine ext fun z => ⟨fun h h' => ?_, fun h => ?_⟩
    · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 h'
      exact (hd hj).ne_of_mem hzj h rfl
    · obtain ⟨j, hzj⟩ := mem_iUnion.1 (hU.subset z.2)
      rcases eq_or_ne j k with rfl | hjk
      · exact hzj
      · exact absurd (mem_iUnion₂.2 ⟨j, hjk, hzj⟩) h⟩
  have hb := bijective_map_val_of_connectedComponent_subset (L := L') (x := x) hk
    (hcl'.connectedComponent_subset hk)
  intro a a' haa
  obtain ⟨a, rfl⟩ := hb.2 a
  obtain ⟨a', rfl⟩ := hb.2 a'
  have hψ : Injective (FundamentalGroup.map ψ ⟨x, hk⟩) :=
    fundamentalGroup_map_injective_of_comp (g := ψ') (fundamentalGroup_map_id_injective _)
  refine congrArg _ (hψ (hi k (ψ ⟨x, hk⟩) ?_))
  rw [← fundamentalGroup_map_comp_apply, ← fundamentalGroup_map_comp_apply]
  exact ((fundamentalGroup_map_comp_apply _ _ _ _).trans haa).trans
    (fundamentalGroup_map_comp_apply _ _ _ _).symm

namespace TwoSidedCut

variable {M : Type} [TopologicalSpace M] (X : TwoSidedCut M) {ι : Type*}
  (D : ι → TwoSidedCut M)

/-- A closed half collar is its open half and its torus. -/
theorem collar_Iic_subset (C : TwoSidedCut M) :
    C.collar '' (univ ×ˢ Iic 0) ⊆ C.collar '' (univ ×ˢ Iio 0) ∪ C.surface := by
  rintro _ ⟨⟨s, t⟩, ⟨-, ht : t ≤ 0⟩, rfl⟩
  rcases ht.lt_or_eq with ht | rfl
  · exact .inl ⟨(s, t), ⟨trivial, ht⟩, rfl⟩
  · exact .inr (C.collar_mem_surface_iff.2 rfl)

/-- Off the surface, paths do not leave an open half collar. -/
theorem mem_end_of_path (hcl : ∀ j, IsClosed ((D j).collar '' (univ ×ˢ Iic 0)))
    (hDX : ∀ j, (D j).surface ⊆ X.surface) (j : ι) {x y : M} (η : Path x y)
    (hη : ∀ t, η t ∈ X.surfaceᶜ) (hx : x ∈ (D j).collar '' (univ ×ˢ Iio 0)) :
    y ∈ (D j).collar '' (univ ×ˢ Iio 0) := by
  have hsub : range η ⊆ (D j).collar '' (univ ×ˢ Iio 0) ∪
      ((D j).collar '' (univ ×ˢ Iic 0))ᶜ := range_subset_iff.2 fun t => by
    by_cases h : η t ∈ (D j).collar '' (univ ×ˢ Iic 0)
    · exact .inl (((D j).collar_Iic_subset h).resolve_right fun h' => hη t (hDX j h'))
    · exact .inr h
  exact (isPreconnected_range η.continuous).subset_left_of_subset_union
    ((D j).isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Iio)) (hcl j).isOpen_compl
    (disjoint_compl_right.mono_left (image_mono (prod_mono le_rfl Iio_subset_Iic_self))) hsub
    ⟨x, ⟨0, η.source⟩, hx⟩ ⟨1, η.target⟩

/-- A fibre of the surface that reaches an open half collar lies in the whole collar and starts on
its torus. -/
theorem fibre_mem_end (hcl : ∀ j, IsClosed ((D j).collar '' (univ ×ˢ Iic 0)))
    (hDX : ∀ j, (D j).surface ⊆ X.surface)
    (hNX : ∀ j, Disjoint ((D j).collar '' (univ ×ˢ Iio 0)) X.surface) {j : ι} {z : M}
    (hz : z ∈ X.surface) {a : ℝ} (ha : a ≠ 0)
    (hzN : X.collar (⟨z, hz⟩, a) ∈ (D j).collar '' (univ ×ˢ Iio 0)) :
    z ∈ (D j).surface ∧ ∀ u, X.fibrePath ⟨z, hz⟩ 0 a u ∈ range (D j).collar := by
  set N := (D j).collar '' (univ ×ˢ Iio 0)
  set Nb := (D j).collar '' (univ ×ˢ Iic 0)
  have hNNb : N ⊆ Nb := image_mono (prod_mono le_rfl Iio_subset_Iic_self)
  have hJ : X.collar '' ({⟨z, hz⟩} ×ˢ ((fun u : ℝ => u * a) '' Ioc 0 1)) ⊆ N := by
    have hpre : IsPreconnected
        (X.collar '' (({⟨z, hz⟩} : Set X.surface) ×ˢ ((fun u : ℝ => u * a) '' Ioc 0 1))) :=
      (isPreconnected_singleton.prod (isPreconnected_Ioc.image _
        (continuous_mul_const a).continuousOn)).image _ X.isOpenEmbedding.continuous.continuousOn
    refine hpre.subset_left_of_subset_union
      ((D j).isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Iio)) (hcl j).isOpen_compl
      (disjoint_compl_right.mono_left hNNb) ?_ ⟨_, ⟨(⟨z, hz⟩, a),
        ⟨rfl, 1, right_mem_Ioc.2 one_pos, one_mul a⟩, rfl⟩, hzN⟩
    rintro _ ⟨⟨s, t⟩, ⟨-, u, hu, rfl⟩, rfl⟩
    have hX' : X.collar (s, u * a) ∉ X.surface := fun h =>
      mul_ne_zero hu.1.ne' ha (X.collar_mem_surface_iff.1 h)
    by_cases h : X.collar (s, u * a) ∈ Nb
    · exact .inl (((D j).collar_Iic_subset h).resolve_right fun h' => hX' (hDX j h'))
    · exact .inr h
  have hzb : z ∈ Nb := by
    refine (hcl j).closure_subset (closure_mono (hJ.trans hNNb) ?_)
    have ht : Filter.Tendsto (fun u : ℝ => X.collar (⟨z, hz⟩, u * a)) (𝓝[>] 0) (𝓝 z) :=
      ((X.isOpenEmbedding.continuous.comp (by fun_prop)).tendsto' 0 z
        (by simp [X.collar_zero])).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with u hu
    exact ⟨(⟨z, hz⟩, u * a), ⟨rfl, u, hu, rfl⟩, rfl⟩
  have hzD : z ∈ (D j).surface :=
    ((D j).collar_Iic_subset hzb).resolve_left fun h => disjoint_left.1 (hNX j) h hz
  refine ⟨hzD, fun u => ?_⟩
  rw [fibrePath_apply, AffineMap.lineMap_apply_ring', sub_zero, add_zero]
  rcases eq_or_lt_of_le u.2.1 with h0 | h0
  · rw [← h0, zero_mul, X.collar_zero]
    exact (D j).surface_subset_range hzD
  · exact image_subset_range _ _ (hJ ⟨(⟨z, hz⟩, (u : ℝ) * a), ⟨rfl, u, ⟨h0, u.2.2⟩, rfl⟩, rfl⟩)

variable {x₀ : M}

/-- An edge with an end over an open half collar is the only edge at that end. -/
theorem eq_of_side_liesOver_end (hcl : ∀ j, IsClosed ((D j).collar '' (univ ×ˢ Iic 0)))
    (hDX : ∀ j, (D j).surface ⊆ X.surface)
    (hNX : ∀ j, Disjoint ((D j).collar '' (univ ×ˢ Iio 0)) X.surface) {r : ℝ} (hr : r ≠ 0)
    {j : ι} {c : Piece x₀ X.surface}
    (hN : (X.side hr c).LiesOver ((D j).collar '' (univ ×ˢ Iio 0))) {r' : ℝ} (hr' : r' ≠ 0)
    {c' : Piece x₀ X.surface} (heq : X.side hr' c' = X.side hr c) : c' = c := by
  obtain ⟨y, hy, p, rfl⟩ := c.exists_of
  obtain ⟨y', hy', p', rfl⟩ := c'.exists_of
  rw [X.side_of, Piece.liesOver_of_iff (X.mem_end_of_path D hcl hDX j)] at hN
  rw [X.side_of, X.side_of] at heq
  obtain ⟨η, hη, hq⟩ := Piece.of_eq_of_iff.1 heq.symm
  have hηN : ∀ t, η t ∈ (D j).collar '' (univ ×ˢ Iio 0) := fun t =>
    X.mem_end_of_path D hcl hDX j (initialSegment η t) (fun u => by
      obtain ⟨u', hu'⟩ : ∃ u', initialSegment η t u = η u' := ⟨_, rfl⟩
      exact hu' ▸ hη u') hN
  have hN' : X.collar (⟨y', hy'⟩, r') ∈ (D j).collar '' (univ ×ˢ Iio 0) := η.target ▸ hηN 1
  obtain ⟨hyD, hyf⟩ := X.fibre_mem_end D hcl hDX hNX hy hr hN
  obtain ⟨hyD', hyf'⟩ := X.fibre_mem_end D hcl hDX hNX hy' hr' hN'
  -- the path back to the torus, pushed into it
  set θ : Path y y' :=
    (((X.fibrePath ⟨y, hy⟩ 0 r).cast (X.collar_zero _).symm rfl).trans η).trans
      ((X.fibrePath ⟨y', hy'⟩ 0 r').cast (X.collar_zero _).symm rfl).symm
  have hθ : ∀ u, θ u ∈ range (D j).collar := by
    have hsub : range θ ⊆ range (D j).collar := by
      simp only [θ, Path.trans_range, Path.symm_range, union_subset_iff]
      exact ⟨⟨range_subset_iff.2 fun u => hyf u,
        range_subset_iff.2 fun u => image_subset_range _ _ (hηN u)⟩,
        range_subset_iff.2 fun u => hyf' u⟩
    exact fun u => hsub (mem_range_self u)
  have hq' : p' = p.trans (qmk θ) := by
    simp only [θ, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rw [← X.out_eq ⟨y, hy⟩ r, ← X.out_eq ⟨y', hy'⟩ r']
    have := congrArg (fun q => Path.Homotopic.Quotient.trans q (X.out ⟨y', hy'⟩ r').symm) hq
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at this
    simp only [this, Path.Homotopic.Quotient.trans_assoc]
  let θ' : Path ((⟨y, hyD⟩ : (D j).surface), (0 : ℝ)) ((⟨y', hyD'⟩ : (D j).surface), 0) :=
    ((((({ toFun := fun u => ⟨θ u, hθ u⟩
           continuous_toFun := θ.continuous.subtype_mk _
           source' := rfl
           target' := rfl } :
      Path (⟨θ 0, hθ 0⟩ : range (D j).collar) ⟨θ 1, hθ 1⟩)).map (D j).continuous_coord)).cast
        ((D j).isOpenEmbedding.injective ((((D j).collar_zero _).trans θ.source.symm).trans
          ((D j).collar_coord ⟨θ 0, hθ 0⟩).symm))
        ((D j).isOpenEmbedding.injective ((((D j).collar_zero _).trans θ.target.symm).trans
          ((D j).collar_coord ⟨θ 1, hθ 1⟩).symm)))
  let η' := θ'.map continuous_fst
  have h1 := (D j).map_collar_eq (qmk θ') (qmk (η'.prod (Path.refl (0 : ℝ)))) (by
    show qmk (θ'.map continuous_fst) = qmk _
    rfl)
  refine (Piece.of_eq_of_iff.2 ⟨η'.map continuous_subtype_val,
    fun u => hDX j (η' u).2, ?_⟩).symm
  rw [hq']
  congr 1
  have h2 := congrArg (fun q : Quotient _ _ =>
    q.cast ((D j).collar_zero ⟨y, hyD⟩).symm ((D j).collar_zero ⟨y', hyD'⟩).symm) h1
  simp only [← Path.Homotopic.Quotient.mk_map] at h2
  refine Eq.trans ?_ (h2.trans ?_) <;> refine congrArg qmk (Path.ext (funext fun u => ?_))
  · exact ((D j).collar_coord ⟨θ u, hθ u⟩).symm
  · exact (D j).collar_zero (η' u)

/-- An edge with an end over an open half collar lies over its torus. -/
theorem liesOver_of_side_liesOver_end (hcl : ∀ j, IsClosed ((D j).collar '' (univ ×ˢ Iic 0)))
    (hDX : ∀ j, (D j).surface ⊆ X.surface)
    (hNX : ∀ j, Disjoint ((D j).collar '' (univ ×ˢ Iio 0)) X.surface)
    {c : Piece x₀ X.surface} {u : Piece x₀ X.surfaceᶜ} {j : ι}
    (hcu : X.minus c = u ∨ X.plus c = u)
    (hu : u.LiesOver ((D j).collar '' (univ ×ˢ Iio 0))) : c.LiesOver (D j).surface := by
  obtain ⟨y, hy, p, rfl⟩ := c.exists_of
  rcases hcu with rfl | rfl <;> change (X.side _ (Piece.of hy p)).LiesOver _ at hu <;>
    rw [X.side_of, Piece.liesOver_of_iff (X.mem_end_of_path D hcl hDX j)] at hu
  · exact ⟨y, hy, p, rfl, (X.fibre_mem_end D hcl hDX hNX hy (by norm_num) hu).1⟩
  · exact ⟨y, hy, p, rfl, (X.fibre_mem_end D hcl hDX hNX hy one_ne_zero hu).1⟩

/-- An edge over the torus of an end has an end over the open half collar. -/
theorem side_ofSubset_liesOver_end
    (hDX : ∀ j, (D j).surface ⊆ X.surface)
    (hNX : ∀ j, Disjoint ((D j).collar '' (univ ×ˢ Iio 0)) X.surface) (j : ι)
    (v : Piece x₀ (D j).surface) :
    (X.minus (Piece.ofSubset (hDX j) v)).LiesOver ((D j).collar '' (univ ×ˢ Iio 0)) ∨
      (X.plus (Piece.ofSubset (hDX j) v)).LiesOver ((D j).collar '' (univ ×ˢ Iio 0)) := by
  obtain ⟨x, hx, p, rfl⟩ := v.exists_of
  show (X.minus (Piece.of (hDX j hx) p)).LiesOver _ ∨ (X.plus (Piece.of (hDX j hx) p)).LiesOver _
  let fj : ℝ → M := fun u => (D j).collar (⟨x, hx⟩, u)
  have hfjc : Continuous fj := (D j).isOpenEmbedding.continuous.comp (by fun_prop)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (X.isOpenEmbedding.isOpen_range.preimage hfjc) 0
    (show fj 0 ∈ range X.collar by
      show (D j).collar (⟨x, hx⟩, 0) ∈ _
      rw [(D j).collar_zero]; exact X.surface_subset_range (hDX j hx))
  let γ : Path x (fj (-(ε / 2))) :=
    (((Path.segment (0 : ℝ) (-(ε / 2))).map hfjc)).cast ((D j).collar_zero ⟨x, hx⟩).symm rfl
  have hγ : ∀ u, γ u ∈ range X.collar := fun u => hball <| by
    rw [Metric.mem_ball, dist_zero_right, Path.segment_apply,
      AffineMap.lineMap_apply_ring', sub_zero, add_zero, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg u.2.1, abs_of_pos (half_pos hε)]
    nlinarith [u.2.2]
  obtain ⟨⟨s, t⟩, hst⟩ := γ.target ▸ hγ 1
  have hN : fj (-(ε / 2)) ∈ (D j).collar '' (univ ×ˢ Iio 0) :=
    ⟨(⟨x, hx⟩, -(ε / 2)), ⟨trivial, show -(ε / 2) < 0 by linarith⟩, rfl⟩
  have ht : t ≠ 0 := fun h => disjoint_left.1 (hNX j) hN
    (hst ▸ X.collar_mem_surface_iff.2 h)
  have hedge := X.collarLabelling.map_path x _ (X.surface_subset_range (hDX j hx))
    (hst ▸ mem_range_self _) p γ hγ
  have hzero : X.collarLabelling.toFun x (X.surface_subset_range (hDX j hx)) p =
      Piece.of (hDX j hx) p :=
    X.edgeAt_of_mem (X.isOpenEmbedding.injective
      ((X.collar_coord ⟨x, _⟩).trans (X.collar_zero ⟨x, hDX j hx⟩).symm)) _ p
  have hval : ∀ (z : M) (hz : z = X.collar (s, t)) (hzr : z ∈ range X.collar)
      (q : Quotient x₀ z), z ∈ (D j).collar '' (univ ×ˢ Iio 0) →
      (X.minus (X.collarLabelling.toFun z hzr q)).LiesOver ((D j).collar '' (univ ×ˢ Iio 0)) ∨
        (X.plus (X.collarLabelling.toFun z hzr q)).LiesOver
          ((D j).collar '' (univ ×ˢ Iio 0)) := by
    rintro z rfl hzr q hzN
    rw [X.collarLabelling_collar]
    rcases ht.lt_or_gt with h | h
    · refine .inl ?_
      rw [minus, X.side_edgeAt _ ht (by linarith)]
      exact ⟨_, _, q, rfl, hzN⟩
    · refine .inr ?_
      rw [plus, X.side_edgeAt _ ht (by linarith)]
      exact ⟨_, _, q, rfl, hzN⟩
  have := hval _ hst.symm (hst ▸ mem_range_self _) (p.trans (qmk γ)) hN
  rwa [hedge, hzero] at this

/-- When the surface consists of the tori of the ends, the tree is a star: one vertex is an end of
every edge and the other end of every edge has that edge only. -/
theorem exists_centre [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hcl : ∀ j, IsClosed ((D j).collar '' (univ ×ˢ Iic 0)))
    (hX : X.surface = ⋃ j, (D j).surface)
    (hNX : ∀ j, Disjoint ((D j).collar '' (univ ×ˢ Iio 0)) X.surface)
    (c₀ : Piece x₀ X.surface) :
    ∃ u : Piece x₀ X.surfaceᶜ, ∀ c : Piece x₀ X.surface, X.minus c = u ∨ X.plus c = u := by
  classical
  have hDX : ∀ j, (D j).surface ⊆ X.surface := fun j => hX.symm ▸ subset_iUnion (fun i => (D i).surface) j
  -- every edge has an end at which it is alone
  have hleaf : ∀ c : Piece x₀ X.surface, ∃ l, (X.minus c = l ∨ X.plus c = l) ∧
      ∀ c', (X.minus c' = l ∨ X.plus c' = l) → c' = c := fun c => by
    obtain ⟨x, hx, p, rfl⟩ := c.exists_of
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hX.subset hx)
    have key : ∀ {r : ℝ} (hr : r ≠ 0), (X.side hr (Piece.of hx p)).LiesOver
        ((D j).collar '' (univ ×ˢ Iio 0)) → ∀ c', (X.minus c' = X.side hr (Piece.of hx p) ∨
          X.plus c' = X.side hr (Piece.of hx p)) → c' = Piece.of hx p := fun hr hl c' hc' => by
      rcases hc' with h | h <;> exact X.eq_of_side_liesOver_end D hcl hDX hNX hr hl _ h
    rcases X.side_ofSubset_liesOver_end D hDX hNX j (Piece.of hj p) with h | h
    · exact ⟨_, .inl rfl, key _ h⟩
    · exact ⟨_, .inr rfl, key _ h⟩
  choose leaf hleaf₁ hleaf₂ using hleaf
  -- the other end of the first edge is the centre
  obtain ⟨u, hu, hul⟩ : ∃ u, (X.minus c₀ = u ∨ X.plus c₀ = u) ∧ u ≠ leaf c₀ := by
    by_cases h : X.minus c₀ = leaf c₀
    · exact ⟨_, .inr rfl, fun h' => X.minus_ne_plus_self hloc c₀ (h.trans h'.symm)⟩
    · exact ⟨_, .inl rfl, h⟩
  refine ⟨u, fun c => ?_⟩
  -- every vertex is the centre or a free end at it
  have hall : ∀ v : Piece x₀ X.surfaceᶜ,
      v = u ∨ ∃ d, (X.minus d = u ∨ X.plus d = u) ∧ v = leaf d := by
    intro v
    obtain ⟨w⟩ := (X.isTree_graph (x₀ := x₀) hloc).connected.preconnected u v
    suffices h : ∀ {a b} (w : (X.graph x₀).Walk a b),
        (a = u ∨ ∃ d, (X.minus d = u ∨ X.plus d = u) ∧ a = leaf d) →
        b = u ∨ ∃ d, (X.minus d = u ∨ X.plus d = u) ∧ b = leaf d from h w (.inl rfl)
    intro a b w
    induction w with
    | nil => exact id
    | @cons a a' b hadj _ ih =>
      refine fun ha => ih ?_
      obtain ⟨d, hd⟩ : ∃ d, (X.minus d = a ∧ X.plus d = a') ∨ (X.minus d = a' ∧ X.plus d = a) :=
        ((X.graph_adj_iff hloc).1 hadj).elim (fun ⟨d, h⟩ => ⟨d, .inl h⟩)
          fun ⟨d, h⟩ => ⟨d, .inr h⟩
      rcases ha with rfl | ⟨e, he, rfl⟩
      · have hda : X.minus d = a ∨ X.plus d = a := hd.imp (·.1) (·.2)
        have hda' : X.minus d = a' ∨ X.plus d = a' := (hd.imp (·.2) (·.1)).symm
        have hne : a ≠ leaf d := fun h => hul (by
          rw [h]; exact congrArg leaf (hleaf₂ d c₀ (h ▸ hu)).symm)
        refine .inr ⟨d, hda, ?_⟩
        rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hleaf₁ d with h | h
        · exact absurd (h1.symm.trans h) hne
        · exact h2.symm.trans h
        · exact h1.symm.trans h
        · exact absurd (h2.symm.trans h) hne
      · have hde : d = e := hleaf₂ e d (hd.imp (·.1) (·.2))
        subst hde
        have hne : leaf d ≠ u := fun h => hul (by
          conv_lhs => rw [← h]
          exact congrArg leaf (hleaf₂ d c₀ (h.symm ▸ hu)).symm)
        refine .inl ?_
        rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with h | h
        · exact absurd (h1.symm.trans h) hne
        · exact h2.symm.trans h
        · exact h1.symm.trans h
        · exact absurd (h2.symm.trans h) hne
  rcases hall (X.minus c) with h | ⟨d, hd, h⟩
  · exact .inl h
  · exact hleaf₂ d c (.inl h) ▸ hd

end TwoSidedCut

end Canon

end
