/-
The cap of a Seifert surface is a locally flat two-sided closed surface of the same genus.
-/
import Canon.Bridge.Proofs.Manifold3.FlatBicollar
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Bridge.Proofs.Manifold3.OrientableTwoSided
import Canon.Bridge.Proofs.Surgery.CappedSurface
import Canon.Lemmas.Manifold3.DehnSurgeryManifold
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.StandardSurface
import Canon.Other.Proofs.Lemmas.Manifold.CappedSurface.TwoSided
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The capped-off surface

Off the centre of the meridian disc the cap of a Seifert surface corresponds, by an open
embedding of the complement of the knot, to the surface without its boundary, and at the centre it
has a bicollar.  So the cap is locally flat; it is the one-point compactification of a once
punctured closed surface of the genus of the Seifert surface, hence a closed surface of that
genus.

## Main results

* `Knot.IsSeifertSurface.hasFlatChartAt`
* `Manifold3.IsCappedOff.isProperSubmanifold`
* `Manifold3.IsCappedOff.isOfType_closed`
* `Manifold3.IsCappedOff.isTwoSided_other`
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- Off the knot a Seifert surface is a locally flat surface. -/
theorem IsSeifertSurface.hasFlatChartAt (hF : IsSeifertSurface K F)
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p ∈ F \ K.carrier) :
    TopManifold.HasFlatChartAt 3 2 F p := by
  obtain ⟨φ, -, hpφ, hflat⟩ := hF.2.1 p hp
  let σ := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 2)).toHomeomorph
  have hσ : ∀ (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3), σ y i = y (Equiv.swap 0 2 i) :=
    fun y i => by
      simp [σ, LinearIsometryEquiv.piLpCongrLeft, Equiv.symm_swap]
  have hmem : ∀ {z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}, z ∈ φ.source →
      (z ∈ F ↔ φ z 0 = 0) :=
    fun hz => TopManifold.mem_iff_of_image_source_inter_eq φ hflat hz
  refine ⟨φ.transHomeomorph σ, hpφ, ?_⟩
  ext v
  constructor
  · rintro ⟨z, ⟨hz, hzF⟩, rfl⟩
    refine ⟨(φ.transHomeomorph σ).map_source hz, (TopManifold.mem_coordPlane_three_two_iff _).2 ?_⟩
    exact (hσ _ 2).trans (by rw [Equiv.swap_apply_right]; exact (hmem hz).1 hzF)
  · rintro ⟨hv, hv2⟩
    have hz : (φ.transHomeomorph σ).symm v ∈ φ.source := (φ.transHomeomorph σ).map_target hv
    refine ⟨_, ⟨hz, (hmem hz).2 ?_⟩, (φ.transHomeomorph σ).right_inv hv⟩
    have h := (φ.transHomeomorph σ).right_inv hv
    have h2 := (TopManifold.mem_coordPlane_three_two_iff _).1 hv2
    rw [← h] at h2
    have h3 := (hσ (φ ((φ.transHomeomorph σ).symm v)) 2).symm.trans h2
    rwa [Equiv.swap_apply_right] at h3

end Knot

namespace Manifold3

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {N : Type} [TopologicalSpace N] {S : Set N}
  {g : ℕ}

/-- A point of the cap and the open embedding that carries the surface off the knot onto the rest
of the cap. -/
theorem IsCappedOff.exists_point_embedding (h : IsCappedOff T F S)
    (hN : Canon.manifoldInterior 3 N = univ) :
    ∃ (p : N) (hp : p ∈ S) (Φ : ↥(K.carrier)ᶜ → N), IsOpenEmbedding Φ ∧
      Φ '' {x | (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ F} = S \ {p} ∧
      ∃ U : Set S, IsOpen U ∧ (⟨p, hp⟩ : S) ∈ U ∧
        ∃ c : U × Ioo (-1 : ℝ) 1 → N, IsOpenEmbedding c ∧ ∀ u : U, c (u, ⟨0, by simp⟩) = u.1 := by
  obtain ⟨p, hp, Φ, hΦ, hA, hU⟩ := h.isCappedOffSurface.exists_embedding_compl hN
  have he : K.carrierᶜ = (Canon.tubeCore T.solidTorus)ᶜ := by rw [T.tubeCore_solidTorus]
  refine ⟨p, hp, Φ ∘ Homeomorph.setCongr he,
    hΦ.comp (Homeomorph.setCongr he).isOpenEmbedding, ?_, hU⟩
  rw [← hA, image_comp]
  refine congrArg (Φ '' ·) (Set.ext fun x => ?_)
  exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx =>
    ⟨(Homeomorph.setCongr he).symm x, hx, (Homeomorph.setCongr he).apply_symm_apply x⟩⟩

/-- The cap of a Seifert surface is a locally flat closed surface. -/
theorem IsCappedOff.isProperSubmanifold [T2Space N] [SecondCountableTopology N]
    (h : IsCappedOff T F S) (hN : Canon.manifoldInterior 3 N = univ) :
    TopManifold.IsProperSubmanifold 3 2 S := by
  obtain ⟨g, hg⟩ := h.1.1
  have hS := h.isSurfaceOfType hg
  have hcpt : IsCompact S := isCompact_iff_compactSpace.2 hS.compactSpace
  obtain ⟨p, hp, Φ, hΦ, himg, hU⟩ := h.exists_point_embedding hN
  have hflat : ∀ x ∈ S, x ≠ p → TopManifold.HasFlatChartAt 3 2 S x := by
    intro x hx hxp
    obtain ⟨a, ha, rfl⟩ := himg.symm.subset (show x ∈ S \ {p} from ⟨hx, hxp⟩)
    have hK : IsOpen (K.carrier)ᶜ :=
      (isCompact_iUnion fun i => K.isCompact_range_component i).isClosed.isOpen_compl
    have h1 : TopManifold.HasFlatChartAt 3 2
        {x : ↥(K.carrier)ᶜ | (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ F} a := by
      have hf : IsOpenEmbedding (Subtype.val : ↥(K.carrier)ᶜ → _) :=
        hK.isOpenEmbedding_subtypeVal
      obtain ⟨ψ, hψ, hψF⟩ := h.1.hasFlatChartAt ⟨ha, a.2⟩
      have : Nonempty ↥(K.carrier)ᶜ := ⟨a⟩
      refine ⟨(hf.toOpenPartialHomeomorph Subtype.val).trans ψ, ⟨mem_univ _, hψ⟩, ?_⟩
      ext v
      constructor
      · rintro ⟨z, ⟨hz, hzF⟩, rfl⟩
        exact ⟨OpenPartialHomeomorph.map_source _ hz,
          (hψF.subset ⟨(z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ⟨hz.2, hzF⟩, rfl⟩).2⟩
      · rintro ⟨hv, hvP⟩
        obtain ⟨z, ⟨hz, hzF⟩, rfl⟩ := hψF.superset ⟨hv.1, hvP⟩
        have hz2 := hv.2
        rw [mem_preimage, ψ.left_inv hz, IsOpenEmbedding.toOpenPartialHomeomorph_target,
          Subtype.range_coe] at hz2
        exact ⟨⟨z, hz2⟩, ⟨⟨mem_univ _, hz⟩, hzF⟩, rfl⟩
    have h2 : TopManifold.HasFlatChartAt 3 2 (S \ {p}) (Φ a) := by
      refine TopManifold.HasFlatChartAt.of_isOpenEmbedding hΦ ?_
      rwa [← himg, hΦ.injective.preimage_image]
    obtain ⟨ψ, hψ, hψS⟩ := h2
    obtain ⟨ψ', hψ', -, hψS'⟩ := Canon.exists_chart_of_inter_eq hψ hψS
      (isClosed_singleton (x := p)).isOpen_compl (by simpa using hxp)
      (show S ∩ {p}ᶜ = S \ {p} ∩ {p}ᶜ by ext; simp)
    exact ⟨ψ', hψ', hψS'⟩
  refine Canon.IsProperlyEmbeddedSurface.isProperSubmanifold
    ⟨hcpt.isClosed, hS.orientable.1, ?_, fun x => ?_⟩
  · rw [Canon.manifoldBoundary, eq_univ_of_forall hS.mem_manifoldInterior, Canon.manifoldBoundary,
      hN, compl_univ, compl_univ, inter_empty, image_empty]
  · rcases eq_or_ne (x : N) p with hxp | hxp
    · obtain ⟨U, hUo, hpU, hc⟩ := hU
      exact ⟨U, hUo, (show x = ⟨p, hp⟩ from Subtype.ext hxp) ▸ hpU, hc⟩
    · -- off the centre, restrict to the open complement of the centre
      have hW : IsOpen ({p}ᶜ : Set N) := isClosed_singleton.isOpen_compl
      let V : TopologicalSpace.Opens N := ⟨{p}ᶜ, hW⟩
      have hb := TopManifold.isLocallyBicollared_of_hasFlatChartAt (M := V)
        (S := Subtype.val ⁻¹' S) (hcpt.isClosed.preimage continuous_subtype_val) fun y hy => by
          obtain ⟨ψ, hψ, hψS⟩ := hflat y hy y.2
          have hV : Nonempty V := ⟨y⟩
          refine ⟨ψ.subtypeRestr hV, ?_, ?_⟩
          · simpa [OpenPartialHomeomorph.subtypeRestr_source] using hψ
          · ext v
            constructor
            · rintro ⟨z, ⟨hz, hzS⟩, rfl⟩
              exact ⟨OpenPartialHomeomorph.map_source _ hz,
                (hψS.subset ⟨(z : N), ⟨hz.2, hzS⟩, rfl⟩).2⟩
            · rintro ⟨hv, hvP⟩
              have hz := (ψ.subtypeRestr hV).map_target hv
              have he := (ψ.subtypeRestr hV).right_inv hv
              obtain ⟨z, ⟨hzs, hzS⟩, hzv⟩ := hψS.superset ⟨he ▸ ψ.map_source hz.2, hvP⟩
              refine ⟨_, ⟨hz, ?_⟩, he⟩
              have : z = ((ψ.subtypeRestr hV).symm v : N) :=
                ψ.injOn hzs hz.2 (hzv.trans he.symm)
              exact (show ((ψ.subtypeRestr hV).symm v : N) ∈ S from this ▸ hzS)
      obtain ⟨U, hUo, hxU, c, hc, hc₀⟩ := hb ⟨⟨x, hxp⟩, x.2⟩
      let ι : ↥(Subtype.val ⁻¹' S : Set V) → S := fun z => ⟨z.1.1, z.2⟩
      have hι : IsOpenEmbedding ι := by
        refine ⟨IsEmbedding.of_comp (g := Subtype.val) (f := ι) (by fun_prop) continuous_subtype_val
          (show IsEmbedding fun z : ↥(Subtype.val ⁻¹' S : Set V) => (z.1.1 : N) from
            IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal), ?_⟩
        have : range ι = Subtype.val ⁻¹' {p}ᶜ := by
          ext y
          exact ⟨fun ⟨z, hz⟩ => hz ▸ z.1.2, fun hy => ⟨⟨⟨y, hy⟩, y.2⟩, rfl⟩⟩
        rw [this]
        exact hW.preimage continuous_subtype_val
      let θ : U ≃ₜ ι '' U := hι.isEmbedding.homeomorphImage U
      refine ⟨ι '' U, hι.isOpenMap U hUo, ⟨_, hxU, rfl⟩,
        fun q => (c (θ.symm q.1, q.2)).1,
        hW.isOpenEmbedding_subtypeVal.comp
          (hc.comp (θ.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding), fun u => ?_⟩
      show (c (θ.symm u, _)).1 = _
      rw [hc₀]
      exact congrArg Subtype.val (congrArg Subtype.val (θ.apply_symm_apply u))

/-- The cap of a Seifert surface of genus `g` is a closed surface of genus `g`. -/
theorem IsCappedOff.isOfType_closed [T2Space N] (h : IsCappedOff T F S)
    (hN : Canon.manifoldInterior 3 N = univ) (hg : Surface.IsOfType F g 1 0) :
    Surface.IsOfType S g 0 0 := by
  have : CompactSpace S := (h.isSurfaceOfType hg).compactSpace
  obtain ⟨p, hp, Φ, hΦ, himg, -⟩ := h.exists_point_embedding hN
  -- the interior of the Seifert surface is the closed surface without a point
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hg.setOf_isPlanarAt
  obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 hP
  have hU : (⋃ j : Fin 0, D j '' ball 0 1) ∪ (({q} : Finset (Surface.standard g)) :
      Set (Surface.standard g)) = {q} := by simp
  let e₁ : {x : Surface.standard g // x ≠ q} ≃ₜ {x : F // Surface.IsPlanarAt x} :=
    (Homeomorph.setCongr (by rw [hU]; rfl)).trans e.symm
  have hpl : ∀ x : F, Surface.IsPlanarAt x →
      (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ K.carrier :=
    fun x hx hK => (h.1.2.2 _ hK).not_isPlanarAt hK hx
  let ψ : {x : F // Surface.IsPlanarAt x} → S := fun x => ⟨Φ ⟨x.1.1, hpl x.1 x.2⟩,
    (himg.subset ⟨_, x.1.2, rfl⟩).1⟩
  have hψ : IsEmbedding ψ := by
    refine IsEmbedding.of_comp ((hΦ.continuous.comp (by fun_prop)).subtype_mk _)
      continuous_subtype_val (hΦ.isEmbedding.comp ?_)
    exact IsEmbedding.of_comp (g := Subtype.val) (by fun_prop) continuous_subtype_val
      (show IsEmbedding fun x : {x : F // Surface.IsPlanarAt x} =>
          ((x.1 : F) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) from
        IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  have hrange : range ψ = {(⟨p, hp⟩ : S)}ᶜ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩ hy
      exact (himg.subset ⟨_, x.1.2, rfl⟩).2 (congrArg Subtype.val hy)
    · intro hy
      obtain ⟨a, ha, hay⟩ := himg.symm.subset
        (show (y : N) ∈ S \ {p} from ⟨y.2, fun hp' => hy (Subtype.ext hp')⟩)
      exact ⟨⟨⟨a, ha⟩, (h.1.2.1 _ ⟨ha, a.2⟩).isPlanarAt⟩, Subtype.ext hay⟩
  have : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
  let e₂ := OnePoint.equivOfIsEmbeddingOfRangeEq (⟨p, hp⟩ : S) (ψ ∘ e₁)
    (hψ.comp e₁.isEmbedding) (by rw [e₁.surjective.range_comp, hrange])
  let e₃ := OnePoint.equivOfIsEmbeddingOfRangeEq q
    (Subtype.val : {x : Surface.standard g // x ≠ q} → _) IsEmbedding.subtypeVal
    (by rw [Subtype.range_coe_subtype]; rfl)
  exact (Surface.isOfType_of_homeomorph_standard (e₂.symm.trans e₃))

/-- In an orientable surgered space the cap of a Seifert surface is two-sided. -/
theorem IsCappedOff.isTwoSided_other (h : IsCappedOff T F S)
    (hN : Canon.IsClosedTopologicalManifold 3 N) (hNo : Canon.IsOrientableManifold 3 N) :
    Canon.IsTwoSided S := by
  have := hN.t2Space
  have := hN.secondCountable
  obtain ⟨g, hg⟩ := h.1.1
  exact (h.isProperSubmanifold hN.interior_eq_univ).isTwoSided_of_isOrientableManifold hN hNo
    (h.isSurfaceOfType hg).orientable

end Manifold3
