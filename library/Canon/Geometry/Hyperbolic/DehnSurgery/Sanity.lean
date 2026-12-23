/-
Tests for the developing map near an ideal vertex of a hyperbolic 3-manifold.
-/
import Canon.Geometry.GX.DevelopingMap.Sanity
import Canon.Geometry.GX.Holonomy.Sanity
import Canon.Geometry.Hyperbolic.DehnSurgery
import Canon.Hyperbolic.DevelopingPair.Sanity
import Canon.Lemmas.FurtherNotions.ChimneyTorus.Examples
import Canon.Lemmas.FurtherNotions.DiscSection

/-!
# Tests for the developing map near an ideal vertex

The deleted neighbourhood `N(v)` of an ideal vertex `v` of a hyperbolic manifold glued from
polyhedra is a hyperbolic manifold, and `UpperHalfSpace.coneDevelop v` is its developing map, with
the holonomy that extends the holonomy of the link of `v`. Corners of polyhedra develop to chimneys.
If the holonomy of the link consists of isometries, a smaller neighbourhood develops onto a
horoball. If it does not, and the link is a torus, then after a translation of the coordinates the
link develops onto the plane without the point `0`, and a smaller neighbourhood onto a solid cone
without its axis.

Examples: the manifold glued from the chimney above the unit square is complete and the
neighbourhood of its ideal vertex develops onto a horoball; the manifold glued from the chimney
above a quadrilateral by `z ↦ 2 z` and `z ↦ i z` is not complete, and the neighbourhood of its ideal
vertex develops onto a solid cone without its axis. Hyperbolic space, taken as one polyhedron, has
no ideal vertex, and neither has a manifold that is glued from bounded polyhedra.
-/

namespace FurtherNotions

open Topology Filter Hyperbolic
open planeSimilarities

noncomputable section

/-! ### Glued manifolds -/

section GluedManifold

variable {M : Type*} [TopologicalSpace M] (G : GluedManifold M)

/-- The polyhedra are closed. -/
theorem GluedManifold.isClosed_polyhedron (i : Fin G.card) : IsClosed (G.polyhedron i) := by
  obtain ⟨c, A, -, h⟩ := G.exists_halfSpaces i
  rw [h, Set.ofPred_forall]
  refine isClosed_iInter fun a => ?_
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ =>
    isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- The polyhedra are three-dimensional: they have interior points. -/
theorem GluedManifold.nonempty_interior (i : Fin G.card) :
    (interior (G.polyhedron i)).Nonempty := by
  obtain ⟨c, A, hA, h⟩ := G.exists_halfSpaces i
  refine ⟨c, mem_interior_iff_mem_nhds.2 ?_⟩
  rw [h]
  refine (eventually_all_finite hA).2 fun a ha => ?_
  rcases eq_or_ne c a with rfl | hca
  · exact .of_forall fun p => le_rfl
  · refine ((continuous_id.dist continuous_const).continuousAt.eventually_lt
      (continuous_id.dist continuous_const).continuousAt ?_).mono fun p hp => hp.le
    exact (dist_self c).trans_lt (dist_pos.2 hca)

/-- The gluing takes closed sets to closed sets. -/
theorem GluedManifold.isClosedMap_glue : IsClosedMap G.glue := by
  have := G.t2Space
  intro C hC
  obtain ⟨S, hS, h⟩ := G.exists_isometries
  refine G.isQuotientMap_glue.isClosed_preimage.1 ?_
  have hg := G.isQuotientMap_glue.continuous
  -- the points that the isometry `g` takes to points of `C` with the same image
  let D (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (j : Fin G.card) :
      Set (Σ i, G.polyhedron i) :=
    {x | ∃ hx : g x.2 ∈ G.polyhedron j, ⟨j, g x.2, hx⟩ ∈ C ∧ G.glue ⟨j, g x.2, hx⟩ = G.glue x}
  have hc : Continuous fun x : Σ i, G.polyhedron i => (x.2 : Hyperbolic.UpperHalfSpace) :=
    continuous_sigma fun _ => continuous_subtype_val
  have hD (g) (j) : IsClosed (D g j) := by
    have hK : IsClosed {x : Σ i, G.polyhedron i | g x.2 ∈ G.polyhedron j} :=
      (G.isClosed_polyhedron j).preimage (g.continuous.comp hc)
    let f (x : {x : Σ i, G.polyhedron i | g x.2 ∈ G.polyhedron j}) : Σ i, G.polyhedron i :=
      ⟨j, g x.1.2, x.2⟩
    have hf : Continuous f :=
      continuous_sigmaMk.comp ((g.continuous.comp (hc.comp continuous_subtype_val)).subtype_mk _)
    have h1 := hK.isClosedEmbedding_subtypeVal.isClosedMap _
      ((hC.preimage hf).inter (isClosed_eq (hg.comp hf) (hg.comp continuous_subtype_val)))
    convert h1 using 1
    ext x
    exact ⟨fun ⟨hx, h⟩ => ⟨⟨x, hx⟩, h, rfl⟩, fun ⟨⟨_, hx⟩, h, e⟩ => e ▸ ⟨hx, h⟩⟩
  have h2 : G.glue ⁻¹' (G.glue '' C) = ⋃ g ∈ S, ⋃ j, D g j := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨g, hg, hgx⟩ := h x y hyx.symm
      refine ⟨g, hg, y.1, hgx ▸ y.2.2, ?_⟩
      obtain ⟨j, y, hy'⟩ := y
      obtain rfl : g x.2 = y := hgx
      exact ⟨hy, hyx⟩
    · rintro ⟨g, hg, j, hx, h1, h2⟩
      exact ⟨_, h1, h2⟩
  rw [h2]
  exact hS.isClosed_biUnion fun g _ => isClosed_iUnion_of_finite fun j => hD g j

/-- A boundary point of a polyhedron is glued to another point: the manifold has no boundary. -/
theorem GluedManifold.exists_ne_of_notMem_interior (x : Σ i, G.polyhedron i)
    (hx : x.2.1 ∉ interior (G.polyhedron x.1)) : ∃ y, y ≠ x ∧ G.glue y = G.glue x := by
  by_contra! h
  refine hx (mem_interior_iff_mem_nhds.2 ?_)
  obtain ⟨φ, hφ, hxφ⟩ := G.exists_mem_atlas (G.glue x)
  obtain ⟨g, hg⟩ := G.glue_eventuallyEq x φ hφ hxφ
  have h1 : ∀ᶠ m in 𝓝 (G.glue x), ∀ y ∈ G.glue ⁻¹' {m}, φ (G.glue y) = g y.2 ∧ y.1 = x.1 :=
    G.isClosedMap_glue.eventually_nhds_fiber _ fun y hy => by
      obtain rfl : y = x := by
        by_contra hne
        exact h y hne hy
      exact hg.and ((isOpen_sigma_fst_preimage {y.1}).mem_nhds rfl)
  have h2 : Tendsto (fun p => φ.symm (g p)) (𝓝 x.2.1) (𝓝 (G.glue x)) := by
    have h3 : Tendsto φ.symm (𝓝 (φ (G.glue x))) (𝓝 (φ.symm (φ (G.glue x)))) :=
      φ.continuousAt_symm (φ.map_source hxφ)
    rw [φ.left_inv hxφ, hg.self_of_nhds] at h3
    exact h3.comp g.continuous.continuousAt
  have h4 : ∀ᶠ p in 𝓝 x.2.1, g p ∈ φ.target :=
    g.continuous.continuousAt.preimage_mem_nhds
      (φ.open_target.mem_nhds (hg.self_of_nhds ▸ φ.map_source hxφ))
  filter_upwards [h2.eventually h1, h4] with p hp hpt
  obtain ⟨y, hy⟩ := G.isQuotientMap_glue.surjective (φ.symm (g p))
  obtain ⟨h5, h6⟩ := hp y hy
  rw [hy, φ.right_inv hpt] at h5
  rw [g.injective h5, ← h6]
  exact y.2.2

/-- The interiors of the polyhedra are disjoint open subsets of the manifold. -/
theorem GluedManifold.isOpenEmbedding_glue_interior : IsOpenEmbedding
    fun x : {x : Σ i, G.polyhedron i // x.2.1 ∈ interior (G.polyhedron x.1)} => G.glue x := by
  refine .of_continuous_injective_isOpenMap
    (G.isQuotientMap_glue.continuous.comp continuous_subtype_val)
    (fun x y h => Subtype.ext (G.eq_of_glue_eq x y h x.2)) fun U hU => ?_
  refine G.isQuotientMap_glue.isOpen_preimage.1 ?_
  have ho : IsOpen {x : Σ i, G.polyhedron i | x.2.1 ∈ interior (G.polyhedron x.1)} :=
    isOpen_sigma_iff.2 fun i => (isOpen_interior (s := G.polyhedron i)).preimage
      continuous_subtype_val
  convert ho.isOpenEmbedding_subtypeVal.isOpenMap U hU using 1
  ext x
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, G.eq_of_glue_eq y x h y.2⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

/-- If no points are glued, each polyhedron is the whole space: a half-space whose boundary is not
glued is no such manifold. -/
theorem GluedManifold.polyhedron_eq_univ_of_injective (h : Function.Injective G.glue)
    (i : Fin G.card) : G.polyhedron i = Set.univ := by
  refine IsClopen.eq_univ ⟨G.isClosed_polyhedron i, ?_⟩
    ((G.nonempty_interior i).mono interior_subset)
  refine isOpen_iff_mem_nhds.2 fun p hp => mem_interior_iff_mem_nhds.1 ?_
  by_contra hx
  obtain ⟨y, hne, hy⟩ := G.exists_ne_of_notMem_interior ⟨i, p, hp⟩ hx
  exact hne (h hy)

end GluedManifold

/-! ### The developing map near an ideal vertex -/

section IdealVertex

variable {M : Type*} [TopologicalSpace M] {G : GluedManifold M} {F Γ : Type*} [TopologicalSpace F]
  [SimplyConnectedSpace F] [Group Γ] [MulAction Γ F] (v : IdealVertex G F Γ)

open UpperHalfSpace

/-- The developing map of the link is equivariant. -/
theorem IdealVertex.dev_smul (γ : Γ) (x : F) : v.dev (γ • x) = v.hol γ • v.dev x :=
  v.isHolonomy.map_smul γ x

/-- The universal cover of the deleted neighbourhood. -/
abbrev IdealVertex.Cover : Type _ := {p : F × ℝ // v.bound p.1 < p.2}

/-- The covering transformations act on the universal cover of the deleted neighbourhood. -/
@[reducible]
def IdealVertex.coverAction : MulAction Γ v.Cover where
  smul γ p := ⟨(γ • p.1.1, stretch (v.hol γ) * p.1.2), by
    change v.bound (γ • p.1.1) < stretch (v.hol γ) * p.1.2
    rw [v.bound_smul]
    exact mul_lt_mul_of_pos_left p.2 (stretch_pos _)⟩
  one_smul p := Subtype.ext (Prod.ext (one_smul Γ p.1.1) (by
    change stretch (v.hol 1) * p.1.2 = p.1.2
    rw [map_one, stretch_one, one_mul]))
  mul_smul γ δ p := Subtype.ext (Prod.ext (mul_smul γ δ p.1.1) (by
    change stretch (v.hol (γ * δ)) * p.1.2 = stretch (v.hol γ) * (stretch (v.hol δ) * p.1.2)
    rw [map_mul, stretch_mul, mul_assoc]))

/-- The developing map is determined by the link up to an isometry of hyperbolic space: another
choice of coordinates moves it by the extension of a similarity. -/
theorem IdealVertex.exists_coneDevelop_eq (w : IdealVertex G F Γ) (h : v.link = w.link) :
    ∃ g : planeSimilarities, ∀ p q, q.1 = (p.1.1, stretch g * p.1.2) →
      coneDevelop w q = extend g (coneDevelop v p) := by
  obtain ⟨φ, e, hv⟩ := v.isHolonomy.exists_isDevelopingMap
  obtain ⟨ψ, e', hw⟩ := w.isHolonomy.exists_isDevelopingMap
  obtain ⟨g, hg, -⟩ := hv.existsUnique_forall_eq_smul (h ▸ hw)
  refine ⟨g, fun p q hpq => Hyperbolic.UpperHalfSpace.ext ?_ (congrArg Prod.snd hpq :)⟩
  exact (congrArg (fun x => w.dev x.1) hpq).trans (hg p.1.1)

/-- The developing map of the link is a local homeomorphism. -/
theorem IdealVertex.isLocalHomeomorph_dev : IsLocalHomeomorph v.dev := by
  have : ContinuousConstSMul planeSimilarities ℂ := ⟨continuous_smul⟩
  obtain ⟨φ, e, h⟩ := v.isHolonomy.exists_isDevelopingMap
  exact h.isLocalHomeomorph

/-- The developing map of the deleted neighbourhood is a local homeomorphism. -/
theorem IdealVertex.isLocalHomeomorph_coneDevelop : IsLocalHomeomorph (coneDevelop v) := by
  have hopen : IsOpen {p : F × ℝ | v.bound p.1 < p.2} :=
    isOpen_lt (v.continuous_bound.comp continuous_fst) continuous_snd
  have h1 : IsLocalHomeomorph (Prod.map v.dev (id : ℝ → ℝ)) := by
    intro p
    obtain ⟨e, he, h⟩ := v.isLocalHomeomorph_dev p.1
    exact ⟨e.prod (OpenPartialHomeomorph.refl _), ⟨he, trivial⟩, by rw [h]; rfl⟩
  have h2 : IsLocalHomeomorph (Hyperbolic.UpperHalfSpace.coords ∘ coneDevelop v) :=
    h1.comp hopen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  refine h2.of_comp Hyperbolic.UpperHalfSpace.isOpenEmbedding_coords.isLocalHomeomorph ?_
  exact Hyperbolic.UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff.2 h2.continuous

/-- The projection of the universal cover to the deleted neighbourhood is a local homeomorphism. -/
theorem IdealVertex.isLocalHomeomorph_ray : IsLocalHomeomorph v.ray := by
  refine IsLocalHomeomorph.mk _ fun p => ?_
  obtain ⟨φ, hφ, hp⟩ := G.exists_mem_atlas (v.ray p)
  obtain ⟨g, hg⟩ := v.ray_eventuallyEq p φ hφ hp
  obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1 hg
  obtain ⟨e, he, hev⟩ := v.isLocalHomeomorph_coneDevelop p
  refine ⟨((e.trans g.toHomeomorph.toOpenPartialHomeomorph).trans φ.symm).restrOpen W hWo, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source]
    refine ⟨⟨⟨he, trivial⟩, ?_⟩, hpW⟩
    change g (e p) ∈ φ.target
    rw [← hev]
    exact (hW p hpW).2 ▸ φ.map_source hp
  · intro q hq
    rw [OpenPartialHomeomorph.restrOpen_source] at hq
    obtain ⟨h1, h2⟩ := hW q hq.2
    change v.ray q = φ.symm (g (e q))
    rw [← hev]
    exact (φ.left_inv h1).symm.trans (congrArg φ.symm h2)

include v in
/-- The universal cover of the link is a Hausdorff space. -/
theorem IdealVertex.t2Space : T2Space F := by
  have := G.t2Space
  refine ⟨fun x y hxy => ?_⟩
  by_cases h : ∃ γ : Γ, γ • x = y
  · obtain ⟨γ, rfl⟩ := h
    have := v.isHolonomy.isQuotientCoveringMap.toContinuousConstSMul
    obtain ⟨U, hU, h⟩ := v.isHolonomy.isQuotientCoveringMap.disjoint x
    obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.1 hU
    refine ⟨W, (γ • ·) '' W, hWo, (isOpenMap_smul γ) W hWo, hxW, ⟨x, hxW, rfl⟩, ?_⟩
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    rintro ⟨z, hz, hz'⟩
    have h1 := h γ ⟨z, Set.image_mono hWU hz', hWU hz⟩
    exact hxy (by rw [h1, one_smul])
  · set t := max (v.bound x) (v.bound y) + 1
    have hx : v.bound x < t := (le_max_left _ _).trans_lt (lt_add_one _)
    have hy : v.bound y < t := (le_max_right _ _).trans_lt (lt_add_one _)
    have hne : v.ray ⟨(x, t), hx⟩ ≠ v.ray ⟨(y, t), hy⟩ := fun he =>
      h (((v.ray_eq_iff _ _).1 he).imp fun γ hγ => hγ.1)
    obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hne
    have key (A : Set M) (hA : IsOpen A) :
        IsOpen {z | ∃ hz : v.bound z < t, v.ray ⟨(z, t), hz⟩ ∈ A} := by
      have h1 : IsOpen {z | v.bound z < t} := isOpen_lt v.continuous_bound continuous_const
      have h2 : Continuous fun z : {z | v.bound z < t} => v.ray ⟨(z.1, t), z.2⟩ :=
        v.isLocalHomeomorph_ray.continuous.comp
          ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
      convert h1.isOpenMap_subtype_val _ (hA.preimage h2) using 1
      ext z
      exact ⟨fun ⟨hz, h⟩ => ⟨⟨z, hz⟩, h, rfl⟩, fun ⟨⟨_, hz⟩, h, e⟩ => e ▸ ⟨hz, h⟩⟩
    refine ⟨_, _, key A hA, key B hB, ⟨hx, hxA⟩, ⟨hy, hyB⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro z ⟨hz, h1⟩ ⟨_, h2⟩
    exact Set.disjoint_left.1 hAB h1 h2

/-- The same vertex in coordinates that are translated by `-z₀`, with a smaller neighbourhood. -/
def IdealVertex.translate (z₀ : ℂ) (b : F → ℝ) (hb : Continuous b) (hvb : ∀ x, v.bound x ≤ b x)
    (hbs : ∀ γ x, b (γ • x) = stretch (v.hol γ) * b x) : IdealVertex G F Γ :=
  let g : planeSimilarities := affine 1 (-z₀) one_ne_zero
  have hg : stretch g = 1 := (stretch_affine _ _ _).trans norm_one
  have hinv : stretch g⁻¹ = 1 := by
    have h := stretch_mul g g⁻¹
    rw [mul_inv_cancel, stretch_one, hg, one_mul] at h
    exact h.symm
  have hconj (γ : Γ) : stretch ((MulAut.conj g).toMonoidHom.comp v.hol γ) = stretch (v.hol γ) := by
    change stretch (g * v.hol γ * g⁻¹) = _
    rw [stretch_mul, stretch_mul, hg, hinv, one_mul, mul_one]
  have hext (x : F) (t : ℝ) (ht : 0 < t) :
      extend g⁻¹ (.mk (g • v.dev x) t ht) = .mk (v.dev x) t ht :=
    Hyperbolic.UpperHalfSpace.ext (inv_smul_smul g _) (by
      change stretch g⁻¹ * t = t
      rw [hinv, one_mul])
  { link := v.link
    dev x := g • v.dev x
    hol := (MulAut.conj g).toMonoidHom.comp v.hol
    isHolonomy := by
      have : ContinuousConstSMul planeSimilarities ℂ := ⟨continuous_smul⟩
      exact v.isHolonomy.conj g
    compactSpace_link := v.compactSpace_link
    bound := b
    bound_pos x := (v.bound_pos x).trans_le (hvb x)
    continuous_bound := hb
    bound_smul γ x := by rw [hconj, hbs]
    ray p := v.ray ⟨p.1, (hvb _).trans_lt p.2⟩
    ray_eq_iff p q := by
      simp only [hconj]
      exact v.ray_eq_iff _ _
    ray_eventuallyEq p φ hφ hp := by
      obtain ⟨g', hg'⟩ := v.ray_eventuallyEq _ φ hφ hp
      have hc : Continuous fun q : {p : F × ℝ // b p.1 < p.2} =>
          (⟨q.1, (hvb _).trans_lt q.2⟩ : {p : F × ℝ // v.bound p.1 < p.2}) :=
        continuous_subtype_val.subtype_mk _
      refine ⟨g' * extend g⁻¹, ((hc.tendsto p).eventually hg').mono fun q hq =>
        ⟨hq.1, hq.2.trans ?_⟩⟩
      exact congrArg g' (hext _ _ _).symm
    exists_corner x := by
      obtain ⟨i, g', U, V, k, hx, hU, hinj, hV, hUV, hmem, h⟩ := v.exists_corner x
      have hconv := affine_image_convexHull 1 (-z₀) one_ne_zero V
      refine ⟨i, g' * extend g⁻¹, U, (g • ·) '' V, k, hx, hU, fun y hy z hz hyz =>
        hinj hy hz (MulAction.injective g hyz), hV.image _, ?_, fun q hq => ?_, fun p hp hpk => ?_⟩
      · rw [← hconv, ← hUV, Set.image_image]
      · have h1 : (extend g⁻¹ q).t = q.t := by rw [extend_t, hinv, one_mul]
        refine (hmem (extend g⁻¹ q) (h1 ▸ hq)).trans ?_
        rw [← hconv, extend_z]
        exact ⟨fun h => ⟨_, h, smul_inv_smul g _⟩, fun ⟨z, hz, e⟩ => by
          rw [← e]
          change g⁻¹ • g • z ∈ _
          rwa [inv_smul_smul]⟩
      · obtain ⟨h1, h2⟩ := h ⟨p.1, (hvb _).trans_lt p.2⟩ hp hpk
        have h3 : (g' * extend g⁻¹) (.mk (g • v.dev p.1.1) p.1.2 ((v.bound_pos p.1.1).trans
            ((hvb _).trans_lt p.2))) = g' (.mk (v.dev p.1.1) p.1.2 ((v.bound_pos p.1.1).trans
            ((hvb _).trans_lt p.2))) := congrArg g' (hext _ _ _)
        refine ⟨h3 ▸ h1, h2.trans (congrArg G.glue ?_)⟩
        exact congrArg (Sigma.mk i) (Subtype.ext h3.symm) }

/-- **If `M` is not complete near `v`**, that is, if some holonomy of the link is not an isometry,
and the link is a torus, so that `Γ` is commutative, then after a translation of the coordinates the
link develops onto the plane without the point `0`, which the holonomy fixes, and a smaller
neighbourhood develops onto a solid cone without its axis. -/
theorem IdealVertex.exists_range_coneDevelop_eq (hΓ : ∀ γ δ : Γ, γ * δ = δ * γ)
    (h : ∃ γ, stretch (v.hol γ) ≠ 1) : ∃ (z₀ : ℂ) (w : IdealVertex G F Γ) (k : ℝ),
      (∀ x, w.dev x = v.dev x - z₀) ∧ (∀ p q, p.1 = q.1 → w.ray p = v.ray q) ∧
      (∀ γ, w.hol γ • (0 : ℂ) = 0) ∧ Set.range w.dev = {0}ᶜ ∧ 0 < k ∧
      Set.range (coneDevelop w) = {q | q.z ≠ 0 ∧ k * ‖q.z‖ < q.t} := by
  have := v.t2Space
  have := v.compactSpace_link
  obtain ⟨γ₀, hγ₀⟩ := h
  obtain ⟨z₀, hz₀, huniq⟩ := existsUnique_smul_eq (v.hol γ₀) hγ₀
  have hfix (γ : Γ) : v.hol γ • z₀ = z₀ := huniq _ (by
    change v.hol γ₀ • v.hol γ • z₀ = v.hol γ • z₀
    rw [← mul_smul, ← map_mul, hΓ, map_mul, mul_smul, hz₀])
  set w₀ := v.translate z₀ v.bound v.continuous_bound (fun _ => le_rfl) v.bound_smul with hw₀
  have hdev (x : F) : w₀.dev x = v.dev x - z₀ := by
    change 1 * v.dev x + -z₀ = _
    ring
  have h0 (γ : Γ) : w₀.hol γ • (0 : ℂ) = 0 := by
    have h1 : (affine 1 (-z₀) one_ne_zero)⁻¹ • (0 : ℂ) = z₀ := by
      rw [inv_smul_eq_iff, affine_smul]
      ring
    change (affine 1 (-z₀) one_ne_zero * v.hol γ * (affine 1 (-z₀) one_ne_zero)⁻¹) • (0 : ℂ) = 0
    rw [mul_smul, mul_smul, h1, hfix, affine_smul]
    ring
  have hst (γ : Γ) (x : F) : ‖w₀.dev (γ • x)‖ = stretch (w₀.hol γ) * ‖w₀.dev x‖ := by
    have h1 := norm_smul_sub_smul (w₀.hol γ) (w₀.dev x) 0
    rwa [h0, sub_zero, sub_zero, ← w₀.dev_smul] at h1
  have hstretch (γ : Γ) : stretch (w₀.hol γ) = stretch (v.hol γ) := by
    obtain ⟨x⟩ : Nonempty F := inferInstance
    exact mul_right_cancel₀ (v.bound_pos x).ne' ((w₀.bound_smul γ x).symm.trans (v.bound_smul γ x))
  have hrange : Set.range w₀.dev = {0}ᶜ :=
    range_eq_compl_zero w₀.isHolonomy.isQuotientCoveringMap w₀.isLocalHomeomorph_dev w₀.dev_smul
      v.continuous_bound v.bound_pos w₀.bound_smul h0 ((hstretch γ₀).trans_ne hγ₀)
  obtain ⟨k, hk, hle⟩ := exists_forall_le_mul w₀.isHolonomy.isQuotientCoveringMap
    w₀.isLocalHomeomorph_dev.continuous.norm
    (fun x => norm_pos_iff.2 (hrange.subset ⟨x, rfl⟩ : w₀.dev x ≠ 0)) hst v.continuous_bound
    w₀.bound_smul
  refine ⟨z₀, v.translate z₀ (fun x => k * ‖w₀.dev x‖)
    (continuous_const.mul w₀.isLocalHomeomorph_dev.continuous.norm) hle fun γ x => ?_, k, hdev, ?_,
    h0, hrange, hk, Set.Subset.antisymm ?_ ?_⟩
  · rw [hst, hstretch, mul_left_comm]
  · rintro ⟨p, hp⟩ ⟨_, hq⟩ rfl
    rfl
  · rintro _ ⟨p, rfl⟩
    exact ⟨hrange.subset ⟨p.1.1, rfl⟩, p.2⟩
  · rintro q ⟨hz, ht⟩
    obtain ⟨x, hx⟩ : q.z ∈ Set.range w₀.dev := hrange.symm.subset hz
    exact ⟨⟨(x, q.t), by
      change k * ‖w₀.dev x‖ < q.t
      rwa [hx]⟩, Hyperbolic.UpperHalfSpace.ext hx rfl⟩

/-- **If `M` is complete near `v`**, that is, if the holonomy of the link consists of isometries,
then a smaller neighbourhood develops onto a horoball. -/
theorem IdealVertex.exists_range_coneDevelop_eq_horoball (h : ∀ γ, stretch (v.hol γ) = 1) :
    ∃ (w : IdealVertex G F Γ) (k : ℝ), w.dev = v.dev ∧ (∀ p q, p.1 = q.1 → w.ray p = v.ray q) ∧
      Set.range w.dev = Set.univ ∧ 0 < k ∧ Set.range (coneDevelop w) = {q | k < q.t} := by
  have := v.compactSpace_link
  have hrange : Set.range v.dev = Set.univ :=
    range_eq_univ v.isHolonomy.isQuotientCoveringMap v.isLocalHomeomorph_dev v.dev_smul h
  obtain ⟨k, hk, hle⟩ := exists_forall_le_mul v.isHolonomy.isQuotientCoveringMap
    (b := fun _ => 1) continuous_const (fun _ => one_pos) (fun γ x => by rw [h, mul_one])
    v.continuous_bound v.bound_smul
  have hdev : (v.translate 0 (fun _ => k) continuous_const (fun x => (hle x).trans_eq (mul_one k))
      fun γ _ => by rw [h, one_mul]).dev = v.dev := funext fun x => by
    change 1 * v.dev x + -0 = _
    ring
  refine ⟨_, k, hdev, ?_, hdev ▸ hrange, hk, Set.Subset.antisymm ?_ fun q hq => ?_⟩
  · rintro ⟨p, hp⟩ ⟨_, hq⟩ rfl
    rfl
  · rintro _ ⟨p, rfl⟩
    exact p.2
  · obtain ⟨x, hx⟩ : q.z ∈ Set.range v.dev := hrange ▸ Set.mem_univ _
    exact ⟨⟨(x, q.t), hq⟩, Hyperbolic.UpperHalfSpace.ext ((congrFun hdev x).trans hx) rfl⟩

/-- The corner of a polyhedron at `v` develops to the chimney above a polygon. -/
theorem IdealVertex.exists_chimney (x : F) : ∃ (U : Set F) (V : Set ℂ) (k : ℝ), x ∈ U ∧ V.Finite ∧
    coneDevelop v '' {p | p.1.1 ∈ U ∧ k < p.1.2} = {q | q.z ∈ convexHull ℝ V ∧ k < q.t} ∧
    ∃ (i : Fin G.card) (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
      ∀ p, p.1.1 ∈ U → k < p.1.2 → ∃ hp : g (coneDevelop v p) ∈ G.polyhedron i,
        v.ray p = G.glue ⟨i, _, hp⟩ := by
  obtain ⟨i, g, U, V, k, hx, hU, -, hV, hUV, -, h⟩ := v.exists_corner x
  obtain ⟨b, hb⟩ := (hU.image v.continuous_bound).bddAbove
  refine ⟨U, V, max k b, hx, hV, Set.Subset.antisymm ?_ ?_, i, g, fun p hp hpk =>
    h p hp ((le_max_left _ _).trans_lt hpk)⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨hUV ▸ ⟨_, hp.1, rfl⟩, hp.2⟩
  · rintro q ⟨hz, ht⟩
    obtain ⟨y, hy, hyz⟩ : q.z ∈ v.dev '' U := hUV ▸ hz
    exact ⟨⟨(y, q.t), (hb ⟨y, hy, rfl⟩).trans_lt ((le_max_right _ _).trans_lt ht)⟩, ⟨hy, ht⟩,
      Hyperbolic.UpperHalfSpace.ext hyz rfl⟩

/-- A manifold glued from bounded polyhedra has no ideal vertex. -/
theorem IdealVertex.isEmpty_of_isBounded (h : ∀ i, Bornology.IsBounded (G.polyhedron i)) :
    IsEmpty (IdealVertex G F Γ) := by
  refine ⟨fun v => ?_⟩
  obtain ⟨x⟩ : Nonempty F := inferInstance
  obtain ⟨i, g, U, V, k, hx, -, -, -, hUV, hU, -⟩ := v.exists_corner x
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 (h i)
  set t := max 1 (k + 1) with ht
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht2 : k < t := by linarith [le_max_right 1 (k + 1)]
  have ht0 : 0 < t := by linarith
  have hs : t ≤ t * Real.exp (|R| + 1) :=
    le_mul_of_one_le_right ht0.le (Real.one_le_exp (by positivity))
  have hmem (s : ℝ) (hs : t ≤ s) : g (.mk (v.dev x) s (ht0.trans_le hs)) ∈ G.polyhedron i :=
    (hU (.mk (v.dev x) s (ht0.trans_le hs)) (ht2.trans_le hs)).2 (hUV ▸ ⟨x, hx, rfl⟩)
  have h1 := hR (hmem _ hs) (hmem t le_rfl)
  rw [g.isometry.dist_eq] at h1
  have h2 := (Hyperbolic.UpperHalfSpace.abs_log_t_sub_log_t_le _ _).trans h1
  change |Real.log (t * Real.exp (|R| + 1)) - Real.log t| ≤ R at h2
  rw [Real.log_mul ht0.ne' (Real.exp_pos _).ne', Real.log_exp, add_sub_cancel_left,
    abs_of_pos (by positivity)] at h2
  linarith [le_abs_self R]

/-- The universal cover of the deleted neighbourhood is simply connected. -/
theorem IdealVertex.simplyConnectedSpace_cover : SimplyConnectedSpace v.Cover := by
  have hb := v.continuous_bound
  have h1 : SimplyConnectedSpace (Set.Ioi (0 : ℝ)) := by
    have := (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, Set.mem_Ioi.2 one_pos⟩
    exact SimplyConnectedSpace.ofContractible _
  have h2 : SimplyConnectedSpace (F × Set.Ioi (0 : ℝ)) := SimplyConnectedSpace.prod
  let e : v.Cover ≃ₜ F × Set.Ioi (0 : ℝ) :=
    { toFun p := (p.1.1, ⟨p.1.2 - v.bound p.1.1, sub_pos.2 p.2⟩)
      invFun q := ⟨(q.1, q.2 + v.bound q.1), lt_add_of_pos_left _ q.2.2⟩
      left_inv p := Subtype.ext (Prod.ext rfl (sub_add_cancel _ _))
      right_inv q := Prod.ext rfl (Subtype.ext (add_sub_cancel_right _ _))
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
        (((continuous_snd.comp continuous_subtype_val).sub
          (hb.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk _)
      continuous_invFun := (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).add
        (hb.comp continuous_fst))).subtype_mk _ }
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- **The deleted neighbourhood is a hyperbolic manifold with developing map `coneDevelop v`.** -/
theorem IdealVertex.exists_developingPair : ∃ (_ : MulAction Γ v.Cover)
    (e : Set.range v.ray ≃ₜ MulAction.orbitRel.Quotient Γ v.Cover) (P : DevelopingPair e),
    (∀ p, e ⟨v.ray p, p, rfl⟩ = Quotient.mk _ p) ∧ P.dev = coneDevelop v ∧
    (∀ γ, P.hol γ = extend (v.hol γ)) ∧
    ∀ φ ∈ P.atlas, ∀ ψ ∈ G.atlas, ∀ x ∈ φ.source, x.1 ∈ ψ.source →
      ∃ g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace, ∀ᶠ y in 𝓝 x,
        φ y = g (ψ y) := by
  let := v.coverAction
  have := G.t2Space
  have := G.secondCountableTopology
  have hF := v.isHolonomy.isQuotientCoveringMap
  have hΓ : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ v.Cover)) Γ :=
    { toIsQuotientMap := isQuotientMap_quotient_mk'
      continuous_const_smul := fun γ => by
        refine Continuous.subtype_mk (.prodMk ?_ ?_) _
        · exact (hF.continuous_const_smul γ).comp (continuous_fst.comp continuous_subtype_val)
        · exact continuous_const.mul (continuous_snd.comp continuous_subtype_val)
      apply_eq_iff_mem_orbit := Quotient.eq''
      disjoint := fun p => by
        obtain ⟨U, hU, h⟩ := hF.disjoint p.1.1
        have hc : Continuous fun q : v.Cover => q.1.1 := continuous_fst.comp continuous_subtype_val
        refine ⟨(fun q : v.Cover => q.1.1) ⁻¹' U, hc.continuousAt.preimage_mem_nhds hU, fun γ => ?_⟩
        rintro ⟨_, ⟨q, hq, rfl⟩, hq'⟩
        exact h γ ⟨_, ⟨q.1.1, hq, rfl⟩, hq'⟩ }
  have hray (p q : v.Cover) : v.ray p = v.ray q ↔ MulAction.orbitRel Γ v.Cover p q := by
    rw [eq_comm, v.ray_eq_iff]
    exact exists_congr fun γ => ⟨fun h => Subtype.ext (Prod.ext h.1 h.2), fun h =>
      ⟨congrArg (fun q : v.Cover => q.1.1) h, congrArg (fun q : v.Cover => q.1.2) h⟩⟩
  let f (p : v.Cover) : Set.range v.ray := ⟨v.ray p, p, rfl⟩
  have hfc : Continuous f := v.isLocalHomeomorph_ray.continuous.subtype_mk _
  have hfo : IsOpenMap f := fun U hU => ⟨_, v.isLocalHomeomorph_ray.isOpenMap U hU, by
    ext ⟨_, p, rfl⟩
    constructor
    · rintro ⟨q, hq, h⟩
      exact ⟨q, hq, Subtype.ext h⟩
    · rintro ⟨q, hq, h⟩
      exact ⟨q, hq, congrArg Subtype.val h⟩⟩
  let e : MulAction.orbitRel.Quotient Γ v.Cover ≃ₜ Set.range v.ray :=
    (Equiv.ofBijective (Quotient.lift f fun p q h => Subtype.ext ((hray p q).2 h))
      ⟨fun p q => Quotient.inductionOn₂ p q fun p q h =>
        Quotient.sound ((hray p q).1 (congrArg Subtype.val h)),
      fun x => x.2.imp' (Quotient.mk _) fun _ h => Subtype.ext h⟩).toHomeomorphOfContinuousOpen
      (hfc.quotient_lift _) (.of_comp continuous_quotient_mk' Quotient.mk_surjective hfo)
  refine ⟨inferInstance, e.symm, DevelopingPair.ofDev e.symm hΓ v.simplyConnectedSpace_cover
    (coneDevelop v) (extend.comp v.hol) v.isLocalHomeomorph_coneDevelop fun γ p => ?_,
    fun p => e.symm_apply_eq.2 rfl, rfl, fun γ => rfl, fun φ hφ ψ hψ x hx hxψ => ?_⟩
  · exact Hyperbolic.UpperHalfSpace.ext (v.dev_smul γ p.1.1) rfl
  · obtain ⟨_, p, rfl⟩ := x
    obtain ⟨g, hg⟩ := hφ p hx
    obtain ⟨g', hg'⟩ := v.ray_eventuallyEq p ψ hψ hxψ
    refine ⟨g * g'⁻¹, eventually_nhds_of_isOpenMap hfo (p := p) ?_⟩
    filter_upwards [hg, hg'] with q hq hq'
    have h1 : φ (f q) = g (coneDevelop v q) := hq
    rw [h1, hq'.2]
    change _ = g (g'.symm (g' _))
    rw [g'.symm_apply_apply]
    rfl

end IdealVertex

/-! ### Examples -/

namespace ChimneyTorus

variable (T : ChimneyTorus)

/-- The product of a torus and a half-line, glued from a chimney. -/
def glued : GluedManifold T.Space where
  toHyperbolicStructure :=
    letI := T.action
    T.pair.toHyperbolicStructure
  card := 1
  polyhedron _ := T.chimney
  glue p := T.glue p.2
  isQuotientMap_glue := T.isQuotientMap_glue.comp (.of_inverse
    (continuous_sigmaMk (σ := fun _ : Fin 1 => T.chimney) (i := 0))
    (continuous_sigma fun _ => continuous_id) fun _ => rfl)
  eq_of_glue_eq := by
    rintro ⟨i, p⟩ ⟨j, q⟩ h hp
    obtain rfl : i = j := Subsingleton.elim i j
    exact congrArg (Sigma.mk i) (T.eq_of_glue_eq p q h hp)
  exists_isometries := by
    obtain ⟨S, hS, h⟩ := T.exists_isometries
    exact ⟨S, hS, fun x y => h x.2 y.2⟩
  glue_eventuallyEq := by
    rintro ⟨i, p⟩ φ hφ hp
    obtain ⟨g, hg⟩ := T.glue_eventuallyEq p φ hφ hp
    have hc : Continuous fun q : Σ _ : Fin 1, T.chimney => q.2 :=
      continuous_sigma fun _ => continuous_id
    exact ⟨g, (hc.tendsto ⟨i, p⟩).eventually hg⟩
  exists_halfSpaces _ := T.exists_halfSpaces

/-- The vertex at infinity of the chimney. -/
def vertex (k : ℝ) (hk : 0 < k) : IdealVertex T.glued ℂ (Multiplicative T.Λ) where
  link := T.link
  dev := T.dev
  hol := T.hol
  isHolonomy := T.isHolonomy
  compactSpace_link := T.compactSpace_link
  bound x := k * T.size (T.dev x)
  bound_pos x := mul_pos hk (T.size_pos x)
  continuous_bound := continuous_const.mul (T.continuous_size.comp T.continuous_dev)
  bound_smul γ x := by rw [T.dev_smul, T.size_smul, mul_left_comm]
  ray p := T.ray p.1.1 p.1.2 ((mul_pos hk (T.size_pos _)).trans p.2)
  ray_eq_iff p q := T.ray_eq_iff p.1.1 q.1.1 p.1.2 q.1.2 _ _
  ray_eventuallyEq p φ hφ hp := by
    obtain ⟨g, hg⟩ :=
      T.ray_eventuallyEq p.1.1 ⟨p.1.2, (mul_pos hk (T.size_pos _)).trans p.2⟩ φ hφ hp
    have hc : Continuous fun q : {q : ℂ × ℝ // k * T.size (T.dev q.1) < q.2} =>
        ((q.1.1, ⟨q.1.2, (mul_pos hk (T.size_pos _)).trans q.2⟩) : ℂ × Set.Ioi (0 : ℝ)) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact ⟨g, (hc.tendsto p).eventually hg⟩
  exists_corner x := by
    obtain ⟨g, U, V, hx, hU, hinj, hV, hUV, hmem, h⟩ := T.exists_corner x
    exact ⟨(0 : Fin 1), g, U, V, 0, hx, hU, hinj, hV, hUV, fun q _ => hUV ▸ hmem q,
      fun p hp _ => h p.1.1 hp p.1.2 _⟩

open UpperHalfSpace

/-- The lattice of the Gaussian integers. -/
abbrev gaussLattice : AddSubgroup ℂ := AddSubgroup.closure {1, Complex.I}

/-- The lattice generated by `log 2` and `π i / 2`. -/
abbrev logLattice : AddSubgroup ℂ :=
  AddSubgroup.closure {(Real.log 2 : ℂ), (Real.pi / 2 : ℝ) * Complex.I}

/-- **The complete example.** The chimney above the unit square, glued by the translations by `1`
and `i`, is a complete manifold with an ideal vertex whose neighbourhood develops onto a horoball.
Its universal cover is the product of the plane and a half-line. -/
theorem exists_square :
    ∃ (G : GluedManifold ((ℂ ⧸ gaussLattice) × Set.Ioi (0 : ℝ)))
      (v : IdealVertex G ℂ (Multiplicative gaussLattice)),
      (∀ i, G.polyhedron i = {p | p.z ∈ Set.Icc 0 1 ×ℂ Set.Icc 0 1}) ∧ v.dev = id ∧
      (∀ γ (z : ℂ), v.hol γ • z = z + γ.toAdd) ∧ Set.range (coneDevelop v) = {q | 1 < q.t} ∧
      ∃ (_ : MulAction (Multiplicative gaussLattice) (ℂ × Set.Ioi (0 : ℝ)))
        (e : _ ≃ₜ MulAction.orbitRel.Quotient (Multiplicative gaussLattice) (ℂ × Set.Ioi (0 : ℝ)))
        (P : DevelopingPair e), P.toHyperbolicStructure = G.toHyperbolicStructure ∧
          P.IsComplete := by
  have hΛ : lattice 1 1 = gaussLattice := by
    rw [lattice, Complex.ofReal_one, one_mul]
  rw [← hΛ]
  refine ⟨square.glued, square.vertex 1 one_pos, fun i => ?_, rfl, fun γ z => ?_,
    Set.Subset.antisymm ?_ fun q hq => ?_, square.action, _, square.pair, rfl, ?_⟩
  · change {p : Hyperbolic.UpperHalfSpace | p.z ∈ convexHull ℝ ({0, 1} ×ℂ {0, 1} : Set ℂ)} = _
    rw [Complex.convexHull_reProdIm, convexHull_pair, segment_eq_Icc zero_le_one]
  · change 1 * z + _ = _
    rw [one_mul]
  · rintro _ ⟨p, rfl⟩
    exact (mul_one 1).symm.trans_lt p.2
  · exact ⟨⟨(q.z, q.t), (mul_one 1).trans_lt hq⟩, rfl⟩
  · let : MulAction (Multiplicative (lattice 1 1)) (ℂ × Set.Ioi (0 : ℝ)) := square.action
    refine DevelopingPair.isComplete_of_bijective_dev ⟨fun p q h =>
      Prod.ext (congrArg Hyperbolic.UpperHalfSpace.z h) (Subtype.ext ?_), fun q =>
      ⟨(q.z, ⟨q.t, q.t_pos⟩), Hyperbolic.UpperHalfSpace.ext rfl (mul_one q.t)⟩⟩
    have h1 : (p.2 : ℝ) * 1 = q.2 * 1 := congrArg Hyperbolic.UpperHalfSpace.t h
    rwa [mul_one, mul_one] at h1

/-- **The incomplete example.** The chimney above the quadrilateral with the vertices `1`, `2`,
`2i`, `i`, glued by the similarities `z ↦ 2 z` and `z ↦ i z`, is a manifold that is not complete. It
has an ideal vertex whose neighbourhood develops onto a solid cone without its axis. -/
theorem exists_cone :
    ∃ (G : GluedManifold ((ℂ ⧸ logLattice) × Set.Ioi (0 : ℝ)))
      (v : IdealVertex G ℂ (Multiplicative logLattice)),
      (∀ i, G.polyhedron i = {p | p.z ∈ convexHull ℝ {1, 2, 2 * Complex.I, Complex.I}}) ∧
      v.dev = Complex.exp ∧ (∀ γ (z : ℂ), v.hol γ • z = Complex.exp γ.toAdd * z) ∧
      Set.range (coneDevelop v) = {q | q.z ≠ 0 ∧ ‖q.z‖ < q.t} ∧
      ∃ (_ : MulAction (Multiplicative logLattice) (ℂ × Set.Ioi (0 : ℝ)))
        (e : _ ≃ₜ MulAction.orbitRel.Quotient (Multiplicative logLattice) (ℂ × Set.Ioi (0 : ℝ)))
        (P : DevelopingPair e), P.toHyperbolicStructure = G.toHyperbolicStructure ∧
          ¬ P.IsComplete := by
  refine ⟨cone.glued, cone.vertex 1 one_pos, fun i => rfl,
    rfl, fun γ z => ?_, Set.Subset.antisymm ?_ ?_, cone.action, _, cone.pair, rfl, fun h => ?_⟩
  · change _ * z + 0 = _
    rw [add_zero]
  · rintro _ ⟨p, rfl⟩
    exact ⟨Complex.exp_ne_zero p.1.1, (one_mul _).symm.trans_lt p.2⟩
  · rintro q ⟨hz, ht⟩
    refine ⟨⟨(Complex.log q.z, q.t), ?_⟩,
      Hyperbolic.UpperHalfSpace.ext (Complex.exp_log hz) rfl⟩
    change 1 * ‖Complex.exp (Complex.log q.z)‖ < q.t
    rwa [Complex.exp_log hz, one_mul]
  · let : MulAction (Multiplicative logLattice) (ℂ × Set.Ioi (0 : ℝ)) := cone.action
    obtain ⟨p, hp⟩ := h.bijective_dev.2 (.mk 0 1 one_pos)
    exact Complex.exp_ne_zero p.1 (congrArg Hyperbolic.UpperHalfSpace.z hp)

end ChimneyTorus

/-- Hyperbolic space, glued from one polyhedron: the whole space. -/
def GluedManifold.hyperbolicSpace : GluedManifold Hyperbolic.UpperHalfSpace where
  t2Space := inferInstance
  secondCountableTopology := inferInstance
  atlas := {.refl _}
  exists_mem_atlas x := ⟨.refl _, rfl, Set.mem_univ x⟩
  compatible := by
    rintro _ rfl _ rfl x -
    exact ⟨.refl _, .of_forall fun _ => rfl⟩
  card := 1
  polyhedron _ := Set.univ
  glue p := p.2.1
  isQuotientMap_glue := .of_inverse
    ((continuous_sigmaMk (σ := fun _ : Fin 1 => (Set.univ : Set Hyperbolic.UpperHalfSpace))
      (i := 0)).comp (continuous_id.subtype_mk fun _ => trivial))
    (continuous_sigma fun _ => continuous_subtype_val) fun _ => rfl
  eq_of_glue_eq := by
    rintro ⟨i, p⟩ ⟨j, q⟩ h -
    obtain rfl : i = j := Subsingleton.elim i j
    exact congrArg (Sigma.mk i) (Subtype.ext h)
  exists_isometries := ⟨{.refl _}, Set.finite_singleton _, fun _ _ h => ⟨.refl _, rfl, h⟩⟩
  glue_eventuallyEq := by
    rintro x _ rfl -
    exact ⟨.refl _, .of_forall fun _ => rfl⟩
  exists_halfSpaces _ := ⟨.mk 0 1 one_pos, ∅, Set.finite_empty, by simp⟩

/-- Hyperbolic space, as one polyhedron, has no ideal vertex: the polygons of a link are bounded. -/
theorem GluedManifold.isEmpty_idealVertex_hyperbolicSpace {F Γ : Type*} [TopologicalSpace F]
    [SimplyConnectedSpace F] [Group Γ] [MulAction Γ F] :
    IsEmpty (IdealVertex GluedManifold.hyperbolicSpace F Γ) := by
  refine ⟨fun v => ?_⟩
  obtain ⟨x⟩ : Nonempty F := inferInstance
  obtain ⟨i, g, U, V, k, -, -, -, hV, -, hU, -⟩ := v.exists_corner x
  refine noncompact_univ ℂ ?_
  convert hV.isCompact_convexHull ℝ
  exact (Set.eq_univ_of_forall fun z => (hU (.mk z (max 1 (k + 1)) (by positivity))
    ((lt_add_one _).trans_le (le_max_right _ _))).1 trivial).symm

end

end FurtherNotions
