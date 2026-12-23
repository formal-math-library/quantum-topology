/-
The singular cohomology sequence of a gluing of polarised manifolds.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GluingExact
import Canon.Lemmas.Manifold.DeRhamPeriods.CutConnecting
import Canon.Lemmas.RelativeCohomology.Collapse

/-!
# The singular sequence of a gluing

For `M` glued from `M₁` and `M₂`, with `S = ∂₁M ∪ M₁`, the folding map carries `(M₂, ∂₁M₂)` to
`(M, S)` and `(M₁, ∂₁M₁)` to `(S, ∂₁M)`, bijectively in cohomology, so the sequence of the
triple `(M, S, ∂₁M)` becomes
`⋯ → H^q(M₂, ∂₁M₂) → H^q(M, ∂₁M) → H^q(M₁, ∂₁M₁) → H^{q+1}(M₂, ∂₁M₂) → ⋯`.
The connecting map is evaluated on a smooth relative cycle of the second piece by the part of
its boundary on the seam.

## Main results

* `AlgebraicTopology.relativeCohomology.bijective_map_of_homeomorph`
* `BVBFV.BoundaryGluing.exists_singularSequence`: the exact sequence, with any coefficients.
* `BVBFV.BoundaryGluing.exists_seamBoundary`: the part of a boundary on the seam.
* `BVBFV.BoundaryGluing.evalChain_connecting`: the values of the connecting map.
-/

open scoped Manifold ContDiff
open Manifold Manifold.DeRhamPeriods Manifold.LocalCohomology AlgebraicTopology Set Function
open SingularSubdivision

set_option maxSynthPendingDepth 3

noncomputable section

namespace AlgebraicTopology

/-- A homeomorphism of pairs induces a bijection in cohomology. -/
theorem relativeCohomology.bijective_map_of_homeomorph {R : Type} [CommRing R] {A : Type}
    [AddCommGroup A] [Module R A] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {S : Set X}
    {T : Set Y} (he : e ⁻¹' T = S) (q : ℕ) :
    Bijective (relativeCohomology.map R A q ⟨e, e.continuous⟩
      fun _ hx => he.superset hx) :=
  relativeCohomology.bijective_map_of_inverse R A q ⟨e, e.continuous⟩
    ⟨e.symm, e.symm.continuous⟩ _
    (fun y hy => he.subset (show e (e.symm y) ∈ T by rwa [e.apply_symm_apply]))
    (ContinuousMap.ext e.symm_apply_apply) (ContinuousMap.ext e.apply_symm_apply)

end AlgebraicTopology

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- The `A`-part of the glued manifold with the image of the first piece. -/
abbrev fstWithPart : Set P.M :=
  P.incl '' P.aPart ∪ G.fold '' range Sum.inl

/-- The folding map, as a continuous map. -/
abbrev foldMap : C(P₁.M ⊕ P₂.M, P.M) :=
  ⟨G.fold, G.contMDiff_fold.continuous⟩

/-- The first piece in the glued manifold. -/
abbrev foldInl : C(P₁.M, P.M) :=
  ⟨G.fold ∘ Sum.inl, G.contMDiff_fold_inl.continuous⟩

/-- The first piece in the union of its image with the `A`-part. -/
def inlMap : C(P₁.M, ↥G.fstWithPart) :=
  ⟨fun x => ⟨G.fold (Sum.inl x), Or.inr ⟨_, mem_range_self x, rfl⟩⟩,
    G.contMDiff_fold_inl.continuous.subtype_mk _⟩

/-- The second piece in the glued manifold. -/
abbrev foldInr : C(P₂.M, P.M) :=
  ⟨G.fold ∘ Sum.inr, G.contMDiff_fold_inr.continuous⟩

theorem isClosed_image_aPart (P : PolarisedManifold n) : IsClosed (P.incl '' P.aPart) :=
  (P.isClopen_aPart.isClosed.isCompact.image P.smooth_incl.continuous).isClosed

theorem image_aPart_subset_boundary (P : PolarisedManifold n) :
    P.incl '' P.aPart ⊆ (𝓡∂ (n + 1)).boundary P.M :=
  (image_subset_range _ _).trans P.incl_spec.2.1.subset

/-- The points of the first piece over `∂₁M` are those of `∂₁M₁`. -/
theorem preimage_foldInl :
    G.foldInl ⁻¹' (P.incl '' P.aPart) = P₁.incl '' P₁.aPart := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, rfl, hzs, hz⟩ := G.exists_mem_of_fold_inl_mem P.isClopen_aPart hx
    obtain ⟨w, hw, -⟩ := G.exists_outer_eq_inl hzs
    exact mem_image_of_mem _ (G.mem_aPart_of_outer.1 z w hw (hz w hw))
  · rintro ⟨z, hz, rfl⟩
    exact G.fold_inl_mem_aPart z hz

theorem mapsTo_foldInl : MapsTo G.foldInl (P₁.incl '' P₁.aPart) (P.incl '' P.aPart) :=
  fun _ hx => G.preimage_foldInl.superset hx

theorem mapsTo_inlMap :
    MapsTo G.inlMap (P₁.incl '' P₁.aPart) (Subtype.val ⁻¹' (P.incl '' P.aPart)) :=
  G.mapsTo_foldInl

/-- The points of the second piece over `∂₁M` and the first piece are those of `∂₁M₂`. -/
theorem preimage_foldInr : G.foldInr ⁻¹' G.fstWithPart = P₂.incl '' P₂.aPart := by
  ext x
  constructor
  · rintro (hx | ⟨_, ⟨w, rfl⟩, hw⟩)
    · obtain ⟨z, rfl, hzs, hz⟩ := G.exists_mem_of_fold_inr_mem P.isClopen_aPart hx
      obtain ⟨w, hw, -⟩ := G.exists_outer_eq_inr hzs
      exact mem_image_of_mem _ (G.mem_aPart_of_outer.2 z w hw (hz w hw))
    · have hcut := G.isCutAlong.2.2.2.2.2.2.1
      by_cases hmem : Sum.inr x ∈ G.fold ⁻¹' range G.seam
      · rw [hcut.2.2.1] at hmem
        rcases hmem with ⟨y, hy⟩ | ⟨y, hy⟩
        · exact absurd hy (by simp)
        · exact ⟨G.seam₂ y, G.seam₂_spec.2.2.2.2 (mem_range_self y), Sum.inr_injective hy⟩
      · have hmem' : Sum.inl w ∉ G.fold ⁻¹' range G.seam := by
          rw [mem_preimage, hw]
          exact hmem
        exact absurd (hcut.2.2.2 hmem' hmem hw) (by simp)
  · rintro ⟨z, hz, rfl⟩
    by_cases hzs : z ∈ range G.seam₂
    · obtain ⟨y, rfl⟩ := hzs
      exact Or.inr ⟨Sum.inl (P₁.incl (G.seam₁ y)), mem_range_self _,
        (congrFun G.fold_comp_seam₁ y).trans (congrFun G.fold_comp_seam₂ y).symm⟩
    · exact Or.inl (G.fold_inr_mem_aPart z ⟨hz, hzs⟩)

theorem mapsTo_foldInr : MapsTo G.foldInr (P₂.incl '' P₂.aPart) G.fstWithPart :=
  fun _ hx => G.preimage_foldInr.superset hx

theorem mapsTo_id : MapsTo (ContinuousMap.id P.M) (P.incl '' P.aPart) G.fstWithPart :=
  fun _ hx => Or.inl hx

/-- The second piece as the complement of the first in their disjoint union. -/
def inrHomeomorph : P₂.M ≃ₜ ↥((range Sum.inl)ᶜ : Set (P₁.M ⊕ P₂.M)) :=
  Topology.IsEmbedding.inr.toHomeomorph.trans
    (Homeomorph.setCongr isCompl_range_inl_range_inr.compl_eq.symm)

/-- The first piece in the disjoint union. -/
def inlHomeomorph : P₁.M ≃ₜ ↥(range Sum.inl : Set (P₁.M ⊕ P₂.M)) :=
  Topology.IsEmbedding.inl.toHomeomorph

variable (R : Type) [CommRing R] (A : Type) [AddCommGroup A] [Module R A]

/-- **The sequence of the gluing in singular cohomology**, with the two isomorphisms. -/
theorem exists_singularSequence :
    (∀ q, Bijective (relativeCohomology.map R A q G.inlMap G.mapsTo_inlMap)) ∧
    (∀ q, Bijective (relativeCohomology.map R A q G.foldInr G.mapsTo_foldInr)) ∧
    ∃ (a : ∀ q, relativeCohomology R P₂.M A (P₂.incl '' P₂.aPart) q →ₗ[R]
          relativeCohomology R P.M A (P.incl '' P.aPart) q)
      (δ : ∀ q, relativeCohomology R P₁.M A (P₁.incl '' P₁.aPart) q →ₗ[R]
          relativeCohomology R P₂.M A (P₂.incl '' P₂.aPart) (q + 1)),
      (∀ q c, a q (relativeCohomology.map R A q G.foldInr G.mapsTo_foldInr c) =
          relativeCohomology.map R A q (ContinuousMap.id P.M) G.mapsTo_id c) ∧
      (∀ q c, δ q (relativeCohomology.map R A q G.inlMap G.mapsTo_inlMap c) =
        relativeCohomology.map R A (q + 1) G.foldInr G.mapsTo_foldInr
          (relativeCohomology.connecting R A G.fstWithPart
            (Subtype.val ⁻¹' (P.incl '' P.aPart)) q c)) ∧
      Injective (a 0) ∧
      (∀ q, LinearMap.range (a q) =
        LinearMap.ker (relativeCohomology.map R A q G.foldInl G.mapsTo_foldInl)) ∧
      (∀ q, LinearMap.range (relativeCohomology.map R A q G.foldInl G.mapsTo_foldInl) =
        LinearMap.ker (δ q)) ∧
      ∀ q, LinearMap.range (δ q) = LinearMap.ker (a (q + 1)) := by
  obtain ⟨C, d, g⟩ := IsCutAlong.exists_isTwoPieceGluing (π := G.foldMap) G.isCutAlong
    (isClosed_image_aPart P) (image_aPart_subset_boundary P) (isClopen_range_inl)
    (by rintro _ ⟨y, rfl⟩; exact mem_range_self _)
    (disjoint_left.2 fun _ ⟨y, hy⟩ ⟨w, hw⟩ => absurd (hw.trans hy.symm) (by simp))
  -- the two homeomorphisms are maps of pairs
  have hU₂ : inrHomeomorph ⁻¹' (Subtype.val ⁻¹' (G.foldMap ⁻¹' (P.incl '' P.aPart) ∪
      range (Sum.inr ∘ P₂.incl ∘ G.seam₂))) = P₂.incl '' P₂.aPart := by
    rw [← G.preimage_foldInr]
    ext x
    refine ⟨fun hx => hx.elim Or.inl fun ⟨y, hy⟩ => ?_, fun hx => ?_⟩
    · have : x = P₂.incl (G.seam₂ y) := Sum.inr_injective hy.symm
      exact G.preimage_foldInr.superset
        ⟨G.seam₂ y, G.seam₂_spec.2.2.2.2 (mem_range_self y), this.symm⟩
    · obtain ⟨z, hz, rfl⟩ := G.preimage_foldInr.subset hx
      by_cases hzs : z ∈ range G.seam₂
      · obtain ⟨y, rfl⟩ := hzs
        exact Or.inr ⟨y, rfl⟩
      · exact Or.inl (G.fold_inr_mem_aPart z ⟨hz, hzs⟩)
  have hU₁ : inlHomeomorph ⁻¹' (IsTwoPieceGluing.pieceMap G.foldMap (range Sum.inl)
      (P.incl '' P.aPart) ⁻¹' (Subtype.val ⁻¹' (P.incl '' P.aPart))) = P₁.incl '' P₁.aPart :=
    G.preimage_foldInl
  have hm : MapsTo (G.foldMap.restrict (range Sum.inl)ᶜ)
      (Subtype.val ⁻¹' (G.foldMap ⁻¹' (P.incl '' P.aPart) ∪
        range (Sum.inr ∘ P₂.incl ∘ G.seam₂))) G.fstWithPart := by
    intro x hx
    obtain ⟨y, rfl⟩ := (inrHomeomorph (P₁ := P₁) (P₂ := P₂)).surjective x
    exact G.mapsTo_foldInr (hU₂.subset hx)
  have hb : MapsTo (G.foldMap.restrict (range Sum.inl))
      (IsTwoPieceGluing.pieceMap G.foldMap (range Sum.inl) (P.incl '' P.aPart) ⁻¹'
        (Subtype.val ⁻¹' (P.incl '' P.aPart))) (P.incl '' P.aPart) := fun _ hx => hx
  have h₂ : ∀ q, Bijective (relativeCohomology.map R A q
      ⟨inrHomeomorph, inrHomeomorph.continuous⟩ fun _ hx => hU₂.superset hx) :=
    fun q => relativeCohomology.bijective_map_of_homeomorph inrHomeomorph hU₂ q
  have h₁ : ∀ q, Bijective (relativeCohomology.map R A q
      ⟨inlHomeomorph, inlHomeomorph.continuous⟩ fun _ hx => hU₁.superset hx) :=
    fun q => relativeCohomology.bijective_map_of_homeomorph inlHomeomorph hU₁ q
  have hk₂ : ∀ q c, relativeCohomology.map R A q
      ⟨inrHomeomorph, inrHomeomorph.continuous⟩ (fun _ hx => hU₂.superset hx)
        (relativeCohomology.map R A q (G.foldMap.restrict (range Sum.inl)ᶜ) hm c) =
      relativeCohomology.map R A q G.foldInr G.mapsTo_foldInr c := fun q c =>
    relativeCohomology.map_map R A q _ _ hm _ c G.mapsTo_foldInr
  have hk₁ : ∀ q c, relativeCohomology.map R A q
      ⟨inlHomeomorph, inlHomeomorph.continuous⟩ (fun _ hx => hU₁.superset hx)
        (relativeCohomology.map R A q
          (IsTwoPieceGluing.pieceMap G.foldMap (range Sum.inl) (P.incl '' P.aPart))
          (mapsTo_preimage _ _) c) =
      relativeCohomology.map R A q G.inlMap G.mapsTo_inlMap c := fun q c => by
    exact relativeCohomology.map_map R A q
      (IsTwoPieceGluing.pieceMap G.foldMap (range Sum.inl) (P.incl '' P.aPart))
      ⟨inlHomeomorph, inlHomeomorph.continuous⟩ (mapsTo_preimage _ _)
      (fun _ hx => hU₁.superset hx) c G.mapsTo_inlMap
  have hkb : ∀ q c, relativeCohomology.map R A q
      ⟨inlHomeomorph, inlHomeomorph.continuous⟩ (fun _ hx => hU₁.superset hx)
        (relativeCohomology.map R A q (G.foldMap.restrict (range Sum.inl)) hb c) =
      relativeCohomology.map R A q G.foldInl G.mapsTo_foldInl c := fun q c =>
    relativeCohomology.map_map R A q _ _ hb _ c G.mapsTo_foldInl
  refine ⟨fun q => ?_, fun q => ?_, ?_⟩
  · exact (funext (hk₁ q)) ▸ (h₁ q).comp (g.bijective_map_piece R A q)
  · exact (funext (hk₂ q)) ▸ (h₂ q).comp (g.bijective_map_compl R A q hm)
  obtain ⟨a, δ, ha, hδ, hinj, hX, hP, hC⟩ := g.exists_exact_sequence R A hm hb G.mapsTo_id
  let E₂ := fun q => LinearEquiv.ofBijective _ (h₂ q)
  let E₁ := fun q => LinearEquiv.ofBijective _ (h₁ q)
  refine ⟨fun q => a q ∘ₗ (E₂ q).symm.toLinearMap,
    fun q => (E₂ (q + 1)).toLinearMap ∘ₗ δ q ∘ₗ (E₁ q).symm.toLinearMap,
    fun q c => ?_, fun q c => ?_, ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hk₂ q c, ← ha q c]
    exact congrArg (a q) ((E₂ q).symm_apply_apply _)
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hk₁ q c, ← hk₂ (q + 1)]
    refine (congrArg (fun x => E₂ (q + 1) (δ q x)) ((E₁ q).symm_apply_apply _)).trans ?_
    rw [hδ]
    rfl
  · exact hinj.comp (E₂ 0).symm.injective
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), hX]
    ext c
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← hkb, map_eq_zero_iff _ (h₁ q).injective]
  · ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff, ← LinearMap.mem_ker (f := δ q), ← hP, LinearMap.mem_range,
      ← hkb]
    exact exists_congr fun c => ((E₁ q).eq_symm_apply).symm
  · rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), hC,
      LinearMap.ker_comp]
    exact Submodule.map_equiv_eq_comap_symm _ _

section Chains

/-- The seam in the first piece. -/
abbrev seamMap₁ : C(G.S, P₁.M) :=
  ⟨P₁.incl ∘ G.seam₁, G.contMDiff_incl_seam₁.continuous⟩

/-- The seam in the second piece. -/
abbrev seamMap₂ : C(G.S, P₂.M) :=
  ⟨P₂.incl ∘ G.seam₂, G.contMDiff_incl_seam₂.continuous⟩

theorem injective_mfderiv_seamMap₂ (x : G.S) :
    Injective (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) x) := by
  obtain ⟨L, hL, -⟩ := G.seam₂_spec.2.2.1 x
  rw [mfderiv_comp x ((P₂.smooth_incl _).mdifferentiableAt (by simp))
    ((G.seam₂_spec.1 x).mdifferentiableAt (by simp))]
  intro v w hvw
  have h := P₂.incl_spec.2.2 _ hvw
  exact L.injective ((hL v).trans (h.trans (hL w).symm))

/-- The smooth chains of the outer part of `∂₁M₂`. -/
abbrev outerChains (q : ℕ) : Submodule ℤ (SChain P₂.M q) :=
  smoothIn (𝓡∂ (n + 1)) (P₂.incl '' (P₂.aPart \ range G.seam₂)) q

/-- **The boundary of a smooth relative cycle of the second piece** is a smooth cycle of the seam
and a chain in the outer part of `∂₁M₂`. -/
theorem exists_seamBoundary {q : ℕ} {a : SChain P₂.M (q + 1)}
    (ha : a ∈ relCycles (𝓡∂ (n + 1)) (P₂.incl '' P₂.aPart) univ (q + 1)) :
    ∃ v ∈ relCycles (𝓡 n) (∅ : Set G.S) univ q,
      sbdry P₂.M q a - push G.seamMap₂ q v ∈ G.outerChains q := by
  obtain ⟨hs, hc⟩ := mem_relCycles.1 ha
  have hA : IsClosed (P₂.incl '' (P₂.aPart \ range G.seam₂)) :=
    ((P₂.isClopen_aPart.diff G.seam₂_spec.2.2.2.1).isClosed.isCompact.image
      P₂.smooth_incl.continuous).isClosed
  have hB : IsClosed (range G.seamMap₂) := (isCompact_range G.seamMap₂.continuous).isClosed
  have hAB : P₂.incl '' (P₂.aPart \ range G.seam₂) ∩ range G.seamMap₂ = ∅ :=
    eq_empty_of_forall_notMem fun x ⟨⟨z, hz, hzx⟩, y, hy⟩ =>
      hz.2 ⟨y, P₂.incl_spec.1.injective (hy.trans hzx.symm)⟩
  have hsub : P₂.incl '' P₂.aPart ⊆
      P₂.incl '' (P₂.aPart \ range G.seam₂) ∪ range G.seamMap₂ := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzs : z ∈ range G.seam₂
    · obtain ⟨y, rfl⟩ := hzs
      exact Or.inr ⟨y, rfl⟩
    · exact Or.inl ⟨z, ⟨hz, hzs⟩, rfl⟩
  obtain ⟨r, b, hr, hb, e, hrs, hbs, hbc⟩ :=
    exists_add_eq_sbdry hA hB hAB (chainsIn_mono hsub hc)
  have hd := sbdry_mem_smoothChains hs.1
  obtain ⟨v, hv, hvb⟩ := exists_smoothChains_push_eq (j := G.seamMap₂) G.contMDiff_incl_seam₂
    (P₂.incl_spec.1.comp G.seam₂_spec.2.1) (fun y => P₂.incl_spec.2.1.subset (mem_range_self _))
    G.injective_mfderiv_seamMap₂ hb fun σ hσ => hd (hbs hσ)
  refine ⟨v, mem_relCycles.2 ⟨⟨hv, fun _ _ => subset_univ _⟩, ?_⟩, ?_⟩
  · cases q with
    | zero => exact trivial
    | succ q =>
      have h0 : sbdry P₂.M q b = 0 := Finsupp.support_eq_empty.1
        (Finset.eq_empty_of_forall_notMem
          fun σ hσ => (hbc hσ ⟨stdSimplex.vertex 0, rfl⟩ : _))
      have hv0 : sbdry G.S q v = 0 := push_injective (φ := G.seamMap₂)
        (P₂.incl_spec.1.comp G.seam₂_spec.2.1).injective (by
          rw [push_sbdry, hvb, h0, map_zero])
      show sbdry G.S q v ∈ chainsIn ∅ q
      rw [hv0]
      exact Submodule.zero_mem _
  · rw [hvb, ← e, add_sub_cancel_right]
    exact ⟨fun σ hσ => hd (hrs hσ), hr⟩

/-- The seam cycle of a relative cycle is a smooth relative cycle of the first piece. -/
theorem push_seamMap₁_mem {q : ℕ} {v : SChain G.S q}
    (hv : v ∈ relCycles (𝓡 n) (∅ : Set G.S) univ q) :
    push G.seamMap₁ q v ∈ relCycles (𝓡∂ (n + 1)) (P₁.incl '' P₁.aPart) univ q :=
  push_mem_relCycles G.contMDiff_incl_seam₁ (mapsTo_empty _ _) hv

/-- **The values of the connecting map** are those of the class on the seam part of the
boundary. -/
theorem evalChain_connecting {q : ℕ} {a : SChain P₂.M (q + 1)}
    (ha : a ∈ relCycles (𝓡∂ (n + 1)) (P₂.incl '' P₂.aPart) univ (q + 1)) {v : SChain G.S q}
    (hv : v ∈ relCycles (𝓡 n) (∅ : Set G.S) univ q)
    (hav : sbdry P₂.M q a - push G.seamMap₂ q v ∈ G.outerChains q)
    (c : relativeCohomology ℝ ↥G.fstWithPart ℝ (Subtype.val ⁻¹' (P.incl '' P.aPart)) q) :
    relativeCohomology.evalChain ℝ ℝ ((chainEquiv (TopCat.of P₂.M) (q + 1)).symm a)
        (symm_mem_relativeCycles ha)
        (relativeCohomology.map ℝ ℝ (q + 1) G.foldInr G.mapsTo_foldInr
          (relativeCohomology.connecting ℝ ℝ G.fstWithPart
            (Subtype.val ⁻¹' (P.incl '' P.aPart)) q c)) =
      relativeCohomology.evalChain ℝ ℝ
        ((chainEquiv (TopCat.of P₁.M) q).symm (push G.seamMap₁ q v))
        (symm_mem_relativeCycles (G.push_seamMap₁_mem hv))
        (relativeCohomology.map ℝ ℝ q G.inlMap G.mapsTo_inlMap c) := by
  have hout : push G.foldInr q (sbdry P₂.M q a - push G.seamMap₂ q v) ∈
      chainsIn (P.incl '' P.aPart) q :=
    push_mem_chainsIn (R := P₂.incl '' (P₂.aPart \ range G.seam₂))
      (by rintro _ ⟨z, hz, rfl⟩; exact G.fold_inr_mem_aPart z hz) hav.2
  obtain ⟨r, hr⟩ := exists_push_val_eq (S := G.fstWithPart)
    (chainsIn_mono subset_union_left hout)
  have hr' : r ∈ chainsIn (Subtype.val ⁻¹' (P.incl '' P.aPart)) q := by
    classical
    intro σ hσ
    rintro _ ⟨t, rfl⟩
    refine hout (show (inclusion G.fstWithPart).comp σ ∈ (SetLike.coe
      (push G.foldInr q (sbdry P₂.M q a - push G.seamMap₂ q v)).support) from ?_) ⟨t, rfl⟩
    rw [← hr, SingularSubdivision.push, Finset.mem_coe, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_support_of_injective
        fun σ σ' e => ContinuousMap.ext fun t => Subtype.ext (DFunLike.congr_fun e t)]
    exact Finset.mem_image_of_mem _ hσ
  refine evalChain_map_connecting G.mapsTo_foldInr G.mapsTo_inlMap c _ _ hr' ?_
  rw [map_add, show push (inclusion G.fstWithPart) q r = _ from hr, ← push_sbdry, map_sub,
    push_push, push_push, push_push]
  have e : ((inclusion G.fstWithPart).comp G.inlMap).comp G.seamMap₁ =
      G.foldInr.comp G.seamMap₂ :=
    ContinuousMap.ext fun y =>
      (congrFun G.fold_comp_seam₁ y).trans (congrFun G.fold_comp_seam₂ y).symm
  rw [e]
  abel

end Chains

end BVBFV.BoundaryGluing
