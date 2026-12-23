/-
A least Seifert surface whose first piece has onto germs is a fibre surface.
-/
import Canon.KnotFloer.Proofs.Fibred.FibreSurfaceLevels
import Canon.KnotFloer.Proofs.Fibred.FibreSurfaceRegular
import Canon.KnotFloer.Proofs.Fibred.SheetType
import Canon.Manifold3.Hierarchy.Proofs.CutCore
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SphereBalls

/-!
# The fibre surface of a first piece with onto germs

When the exterior of a Seifert surface of least genus, cut along the surface, has onto germs along
both parts of its edge, the levels next to the sheet carry the group of the band between them, so
the band is a product and the knot fibres with the surface as a page.

## Main results

* `FarFloer.FibredDetection.image_carrier_eq`
* `FarFloer.FibredDetection.exists_isPageFunction_toSphereThree_image`
* `FarFloer.FibredDetection.isFibreSurface_toSphereThree_image`
-/

open Canon Canon.Sutured Set Metric Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.FibredDetection

/-- An inclusion of sets of a subspace is bijective on fundamental groups if the inclusion of
their images is. -/
theorem bijective_map_inclusion_of_image {X : Type} [TopologicalSpace X] {s : Set X}
    {A B : Set s} (h : A ⊆ B) (x : A) {L M : Set X} (hL : Subtype.val '' A = L)
    (hM : Subtype.val '' B = M) (hLM : L ⊆ M)
    (hb : ∀ y, Bijective (FundamentalGroup.map (ContinuousMap.inclusion hLM) y)) :
    Bijective (FundamentalGroup.map (ContinuousMap.inclusion h) x) := by
  subst hL hM
  let eA : A ≃ₜ ↥(Subtype.val '' A) := IsEmbedding.subtypeVal.homeomorphImage A
  let eB : B ≃ₜ ↥(Subtype.val '' B) := IsEmbedding.subtypeVal.homeomorphImage B
  have hcomp : (FundamentalGroup.map (ContinuousMap.inclusion hLM) (eA x) : _ → _) ∘
      FundamentalGroup.map (eA : C(A, ↥(Subtype.val '' A))) x =
      FundamentalGroup.map (eB : C(B, ↥(Subtype.val '' B))) (ContinuousMap.inclusion h x) ∘
        FundamentalGroup.map (ContinuousMap.inclusion h) x := funext fun g =>
    (FundamentalGroup.map_comp_apply (ContinuousMap.inclusion hLM)
      (eA : C(A, ↥(Subtype.val '' A))) x g).symm.trans
      (FundamentalGroup.map_comp_apply (eB : C(B, ↥(Subtype.val '' B)))
        (ContinuousMap.inclusion h) x g)
  refine (Bijective.of_comp_iff' (FundamentalGroup.map_homeomorph_bijective eB _) _).1 ?_
  rw [← hcomp]
  exact (hb _).comp (FundamentalGroup.map_homeomorph_bijective eA x)

variable {K : Canon.Knot} {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- The surface in the three-sphere is the ray in the tube of radius `29 / 32` and the level over
one of the angle outside. -/
theorem image_carrier_eq (hX : IsSurfaceExterior F τ E φ) :
    toSphereThree '' F.carrier =
      (toSphereThree ∘ τ) '' (univ ×ˢ {w : ℂ | w.im = 0 ∧ 0 ≤ w.re ∧ ‖w‖ < 29 / 32}) ∪
        {x | x ∉ (toSphereThree ∘ τ) '' (univ ×ˢ ball (0 : ℂ) (29 / 32)) ∧ φ x = 1} := by
  set σ : Circle × ℂ → SphereThree := toSphereThree ∘ τ
  have hσ : IsOpenEmbedding σ := isOpenEmbedding_toSphereThree.comp hX.isOpenEmbedding
  have hσi : ∀ z w (S : Set ℂ), σ (z, w) ∈ σ '' (univ ×ˢ S) ↔ w ∈ S := fun z w S => by
    rw [hσ.injective.mem_set_image]
    simp
  have hS : ∀ z w, σ (z, w) ∈ toSphereThree '' F.carrier ↔ w.im = 0 ∧ 0 ≤ w.re := fun z w => by
    rw [← hX.mem_carrier_iff z w]
    exact toSphereThree_injective.mem_set_image
  ext x
  by_cases h1 : x ∈ σ '' (univ ×ˢ ball (0 : ℂ) 1)
  · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := h1
    rw [mem_ball_zero_iff] at hw
    rw [hS, mem_union, mem_ofPred_eq, hσi, hσi, mem_ball_zero_iff, not_lt, mem_ofPred_eq]
    rcases lt_or_ge ‖w‖ (29 / 32) with hlt | hge
    · simp [hlt, hlt.not_ge]
    · have hw0 : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      have hangle : φ (σ (z, w)) = w / (‖w‖ : ℂ) :=
        hX.angle_tube z w (by linarith) (by linarith)
      rw [hangle, div_eq_one_iff_eq hw0]
      refine ⟨fun ⟨hi, hr⟩ => .inr ⟨hge, ?_⟩, ?_⟩
      · refine Complex.ext ?_ (by simpa using hi)
        rw [Complex.ofReal_re, Complex.norm_def, Complex.normSq_apply, hi, mul_zero, add_zero,
          Real.sqrt_mul_self hr]
      · rintro (⟨hi, hr, -⟩ | ⟨-, he⟩)
        · exact ⟨hi, hr⟩
        · rw [he]
          simp
  · have h29 : x ∉ σ '' (univ ×ˢ ball (0 : ℂ) (29 / 32)) := fun h =>
      h1 (image_mono (prod_mono subset_rfl (ball_subset_ball (by norm_num))) h)
    have hray : x ∉ σ '' (univ ×ˢ {w : ℂ | w.im = 0 ∧ 0 ≤ w.re ∧ ‖w‖ < 29 / 32}) := fun h =>
      h29 (image_mono (prod_mono subset_rfl fun w hw => mem_ball_zero_iff.2 hw.2.2) h)
    have hsheet : x ∈ E.sheet φ ↔ x ∈ toSphereThree '' F.carrier := by
      rw [hX.sheet_eq, image_sdiff toSphereThree_injective, ← image_comp]
      exact and_iff_left h1
    rw [← hsheet]
    refine ⟨fun h => .inr ⟨h29, h.2⟩, ?_⟩
    rintro (h | h)
    exacts [absurd h hray, ⟨hX.side_eq.ge h1, h.2⟩]

/-- **The page function of a least surface with onto germs.**  If the first pieces of a Seifert
surface of least genus have onto germs along both parts of the edge for small widths, its image
in the three-sphere has a page function. -/
theorem exists_isPageFunction_toSphereThree_image (hX : IsSurfaceExterior F τ E φ) {h : ℕ}
    (hh : K.1.HasSeifertGenus h) (hF : F.HasGenus h)
    (H : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P₀ : Piece SphereThree, E.IsAdmissibleWidth φ ε →
      P₀.height = E.cutHeight φ ε →
      (∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
        (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) →
      P₀.filled = ∅ → P₀.IsTaut → IsGermOnto P₀.height P₀.sign)
    {k : _root_.Knot.Link (𝓡 3) SphereThree 1} (hk : k.carrier = K.1.sphereImage) :
    ∃ G, IsPageFunction k (toSphereThree '' F.carrier) G := by
  classical
  set σ : Circle × ℂ → SphereThree := toSphereThree ∘ τ
  obtain ⟨hT, -⟩ := hX.isSeifertFramedTube
  obtain ⟨Θ, ε, hΘ⟩ := exists_isSheetTurning hX
  obtain ⟨δ, hδ0, hδ4, hδε, hband, hlevel⟩ := hΘ.exists_levels hX hh hF H
  have hside : ∀ x, 0 ≤ E.height x ↔ x ∉ σ '' (univ ×ˢ ball (0 : ℂ) 1) := Set.ext_iff.1 hX.side_eq
  have hzero : ∀ x, E.height x = 0 ↔ x ∈ σ '' (univ ×ˢ sphere (0 : ℂ) 1) := Set.ext_iff.1 hX.edge_eq
  have hirr : Manifold3.IsIrreducible {x // 0 ≤ E.height x} := by
    refine NormalSurfaces.Haken.Hierarchy.isIrreducible_side (ManifoldOrientation.sphere 3)
      E.isCompactSide (Chartwise.spheresBoundBalls_sphereThree ?_)
    rw [show {x | 0 < E.height x}ᶜ = σ '' (univ ×ˢ closedBall (0 : ℂ) 1) from Set.ext fun x => by
      rw [mem_compl_iff, mem_ofPred_eq, hX.height_pos_iff, not_not]]
    exact (isConnected_univ.prod ((convex_closedBall _ _).isConnected
      ⟨0, mem_closedBall_self zero_le_one⟩)).image _ hT.isOpenEmbedding.continuous.continuousOn
  let G : C({x // 0 ≤ E.height x}, Circle) :=
    ⟨fun x => ⟨φ x, mem_sphere_zero_iff_norm.2 (hX.isSheet.norm_eq_one x x.2)⟩,
      (hX.isSheet.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have himg : ∀ T : Set Circle, (Subtype.val '' (G ⁻¹' T) : Set SphereThree) =
      {x | 0 ≤ E.height x ∧ ∃ u ∈ T, φ x = u} := fun T => by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, G y, hy, rfl⟩
    · rintro ⟨hx, u, hu, he⟩
      exact ⟨⟨x, hx⟩, by rwa [mem_preimage, show G ⟨x, hx⟩ = u from Subtype.ext he], rfl⟩
  have himgB : (Subtype.val '' (G ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc δ (1 - δ))) :
      Set SphereThree) = {x | 0 ≤ E.height x ∧ ∃ t ∈ Icc δ (1 - δ),
        φ x = Complex.exp ((2 * π * t : ℝ) * Complex.I)} := by
    rw [himg]
    simp [Circle.coe_exp]
  have himgL : ∀ c : ℝ, (Subtype.val '' (G ⁻¹' {Circle.exp (2 * π * c)}) : Set SphereThree) =
      {x | 0 ≤ E.height x ∧ φ x = Complex.exp ((2 * π * c : ℝ) * Complex.I)} := fun c => by
    rw [himg]
    simp [Circle.coe_exp]
  have hpre : ∀ {A : Set {x // 0 ≤ E.height x}}, IsConnected (Subtype.val '' A) → IsConnected A :=
    fun hA => ⟨hA.nonempty.of_image, IsInducing.subtypeVal.isPreconnected_image.1 hA.isPreconnected⟩
  obtain ⟨P, hPinj, hPrange, hP0, hPside, hP1⟩ := hΘ.exists_band_product E.isCompactSide hside
    hzero hirr hδ0 hδ4 hδε (G := G) (fun _ => rfl) (hpre (himgB ▸ hband))
    (fun c hc => hpre ((himgL c).symm ▸ (hlevel c hc).1)) fun c hc hcB x => by
      have hLM : {x | 0 ≤ E.height x ∧ φ x = Complex.exp ((2 * π * c : ℝ) * Complex.I)} ⊆
          {x | 0 ≤ E.height x ∧ ∃ t ∈ Icc δ (1 - δ),
            φ x = Complex.exp ((2 * π * t : ℝ) * Complex.I)} := fun x hx => ⟨hx.1, c, by
        rcases hc with rfl | rfl <;> constructor <;> linarith, hx.2⟩
      exact bijective_map_inclusion_of_image hcB x (himgL c) himgB hLM ((hlevel c hc).2 hLM)
  obtain ⟨g, hg, hgside, hgzero⟩ := exists_outerSide hX
  obtain ⟨Γ, p, q, hlow, -, hhigh, hshell, hbij, hpreΓ, hp, hq, hpq⟩ :=
    hΘ.exists_period hg hgside hgzero hδ0 hδ4 hδε P hPinj hPrange hP0 hPside hP1
  have hcore : range (fun z : Circle => σ (z, 0)) = k.carrier := by
    rw [hk, ← hT.range_core]
  rw [image_carrier_eq hX]
  exact hΘ.exists_isPageFunction_of_period hcore hδ0 hδ4 hδε Γ p q hlow hhigh hshell hbij hpreΓ hp
    hq hpq

/-- **The fibre surface of a least surface with onto germs.**  If the first pieces of a Seifert
surface of least genus have onto germs along both parts of the edge for small widths, its image
in the three-sphere is a fibre surface of the knot. -/
theorem isFibreSurface_toSphereThree_image (hX : IsSurfaceExterior F τ E φ) {h : ℕ}
    (hh : K.1.HasSeifertGenus h) (hF : F.HasGenus h)
    (H : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P₀ : Piece SphereThree, E.IsAdmissibleWidth φ ε →
      P₀.height = E.cutHeight φ ε →
      (∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
        (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) →
      P₀.filled = ∅ → P₀.IsTaut → IsGermOnto P₀.height P₀.sign)
    {k : _root_.Knot.Link (𝓡 3) SphereThree 1} (hk : k.carrier = K.1.sphereImage) :
    _root_.Knot.IsFibreSurface k (toSphereThree '' F.carrier) := by
  obtain ⟨G, hG⟩ := exists_isPageFunction_toSphereThree_image hX hh hF H hk
  obtain ⟨e⟩ := hX.nonempty_homeomorph_sheet
  exact hG.isFibreSurface ((hX.sheet_isOfType hF).of_homeomorph
    (e.trans (isOpenEmbedding_toSphereThree.isEmbedding.homeomorphImage F.carrier)))

end FarFloer.FibredDetection
