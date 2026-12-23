/-
A preferred closure of a knot in a closed oriented 3-manifold is the exterior with a product
attached, relative to the exterior.
-/
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.General.CappedClass
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.General.FibreTwist
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.General.FittedSeifertMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.AttachedProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.PreferredClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Connected

/-!
# Preferred closures relative to the exterior

Let a knot in a closed oriented 3-manifold bound a surface.  The closed manifold of a preferred
closure is diffeomorphic to the exterior of the knot with the product of a punctured torus and a
circle attached.  The diffeomorphism is the identity on the exterior, up to a collar, and keeps the
class of the capped Seifert surface.

## Main results

* `ComplementaryLemmas.PreferredClosure.exists_diffeomorph_cappedDual`: the diffeomorphism.
-/

open Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace ComplementaryLemmas.PreferredClosure

open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior FurtherProofs.InstantonKnot Sutured

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z] [PathConnectedSpace Z]
  {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1} {T : Knot.Tube K} {δ : ℝ}
  {θ : Z → ℂ} {G : KnotClosure K oZ}

/-- Maps to the circle have one class on the image of an embedding if their composites do. -/
theorem sameClassOn_range_of_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {i : X → Y} (hi : IsEmbedding i) {ζ χ : Y → ℂ} (h : SameClassOn univ (ζ ∘ i) (χ ∘ i)) :
    SameClassOn (range i) ζ χ := by
  obtain ⟨l, hl, hlχ⟩ := h
  have h1 (x) : extend i l 0 (i x) = l x := hi.injective.extend_apply l 0 x
  refine ⟨extend i l 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, ← hi.toHomeomorph.comp_continuous_iff']
    exact (continuousOn_univ.1 hl).congr fun x => (h1 x).symm
  · rintro _ ⟨x, rfl⟩
    rw [h1]
    exact hlχ x trivial

omit [PathConnectedSpace Z] in
/-- The exterior of a closure of a knot that bounds a surface is that of a tube with a Seifert map,
whose surface is that of the closure. -/
theorem exists_isSeifertMap_seifertSurface (hK : ∃ F, Knot.IsSeifertSurface K F)
    (G : KnotClosure K oZ) : ∃ (T : Knot.Tube K) (δ : ℝ) (θ : Z → ℂ),
      IsSeifertMap T G.seifertSurface δ θ oZ ∧ range G.inclusion = T.exterior := by
  have : Fact (∃ F, Knot.IsSeifertSurface K F) := ⟨hK⟩
  obtain ⟨T₁, _, ⟨hr, hT₁⟩, ⟨⟨-, hF⟩, hR⟩, -⟩ := G.isSeifertCapping
  obtain ⟨T, δ, θ, hT, h⟩ := exists_seifertMap_of_meetsTubeInRadii hF hT₁ hR
  exact ⟨T, δ, θ, ⟨h.1, hF, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2⟩, hr.trans hT.symm⟩

/-- **A preferred closure is the exterior with a product attached**, relative to the exterior off a
collar, where the capped Seifert surfaces have one class. -/
theorem exists_diffeomorph_thinExterior (h : IsSeifertMap T G.seifertSurface δ θ oZ)
    (hG : IsPreferredClosure G) (hE : range G.inclusion = T.exterior)
    {oY : Manifold.Orientation (𝓡 3) (Closed T)}
    (hY : (oZ.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl) :
    ∃ f : Closed T ≃ₘ⟮𝓡 3, 𝓡 3⟯ G.Y, oY.Preserves G.orientation f ∧
      SameClassOn univ (surfaceDual T) (G.closure.dual ∘ f) ∧
        SameClassOn univ (cappedDual T δ θ ∘ thinExterior T) (G.cappedDual ∘ f ∘ thinExterior T) ∧
          ∀ x (hx : G.inclusion x ∈ (thickTube T).exterior),
            f (thinExterior T ⟨G.inclusion x, hx⟩) = G.closure.inclM x := by
  have : Fact (∃ F, Knot.IsSeifertSurface K F) := ⟨_, h.isSeifertSurface⟩
  have := connectedSpace_knotClosure_of_pathConnectedSpace G
  have hT := h.preservesOrientation
  -- the comparison of the exteriors
  have hTU : closure (range G.inclusion)ᶜ ⊆ (thickTube T).openTube := by
    rw [hE, Knot.Tube.exterior, compl_compl, T.closure_openTube]
    refine iUnion_subset fun i => ?_
    rw [Subsingleton.elim i 0]
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    by_contra h1
    linarith [(apply_mem_exterior_thickTube_iff T).1 h1, mem_closedBall_zero_iff.1 hw]
  obtain ⟨μ, e, Ξ, hμ, hΞ, hK, hμΞ, hs⟩ := exists_isSuturedDiffeo_of_range_eq G.isKnotExterior
    (isKnotExterior_meridianSutures hT) (hE.trans Shell.range_val.symm)
      (thickTube T).isOpen_openTube hTU
  have hμs (x) (hx : G.inclusion x ∈ (thickTube T).exterior) : (μ x).val = G.inclusion x :=
    (hμΞ x).trans (hs _ hx)
  have hKΞ : ∀ y ∉ K.carrier, Ξ y ∉ K.carrier := fun y hy h1 => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 h1
    rw [Subsingleton.elim i 0, ← hK] at ht
    exact hy (mem_iUnion.2 ⟨0, t, Ξ.injective ht⟩)
  -- the classes of the capped surfaces
  have hθ := turnsPositively_of_seifertMap (Subtype.val : T.exterior → Z) h.pos h.le_one
    h.apply_tube
  have hc : SameClassOn univ (G.cappedDual ∘ G.closure.inclM) (cappedDual T δ θ ∘ inclM ∘ μ) :=
    (sameClassOn_inclM_of_eqOn G.isSeifertCapping h.contMDiffOn.continuousOn h.norm_eq_one
      h.eq_one_iff hT hθ Ξ.continuous hKΞ (S := thickTube T) hs).congr (fun _ _ => rfl)
        fun x _ => (congrArg θ (hμΞ x)).symm.trans (h.cappedDual_inclM (μ x)).symm
  have hin (y : (thickTube T).exterior) : (y : Z) ∈ T.exterior :=
    (mem_exterior_iff T _).2 (le_of_lt (mem_exteriorInterior_of_thickTube T y.2))
  have h2 : T 0 (0, 2) ∈ (thickTube T).exterior :=
    (apply_mem_exterior_thickTube_iff T).2 (by norm_num)
  obtain ⟨f, hf, hfs, hfμ⟩ := exists_diffeomorph_of_isSuturedDiffeo hT hY h.isStraight hG hμ hc
    (P := {x | x.val ∈ (thickTube T).exterior})
    ((thickTube T).isClosed_exterior.preimage Shell.isEmbedding_val.continuous).isCompact
    (fun x hx => by
      by_contra h1
      exact (mem_exteriorInterior_of_thickTube T hx).ne' ((Shell.mem_boundary_iff x).1
        (((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).2 h1)))
    (by
      obtain ⟨x, hx⟩ := Shell.range_val.superset (hin ⟨_, h2⟩)
      exact ⟨x, (congrArg (· ∈ (thickTube T).exterior) hx).mpr h2⟩)
  have hfx (x) (hx : G.inclusion x ∈ (thickTube T).exterior) :
      f (thinExterior T ⟨G.inclusion x, hx⟩) = G.closure.inclM x := by
    have h1 : (μ x).val ∈ (thickTube T).exterior := (hμs x hx).symm ▸ hx
    have h3 := hfμ (μ x) h1
    rw [μ.symm_apply_apply, inclM_eq_thinExterior T _ h1] at h3
    rw [← h3]
    exact congrArg (fun y => f (thinExterior T y)) (Subtype.ext (hμs x hx).symm)
  refine ⟨f, hf, hfs, ?_, hfx⟩
  -- the classes on the exterior
  obtain ⟨-, hj, -⟩ := G.isKnotExterior
  let ρ : (thickTube T).exterior → G.M := fun y => hj.toHomeomorph.symm ⟨y, hE.superset (hin y)⟩
  have hρ : Continuous ρ :=
    hj.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hjρ (y : (thickTube T).exterior) : G.inclusion (ρ y) = y :=
    congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply ⟨(y : Z), hE.superset (hin y)⟩)
  refine ((sameClassOn_inclM G.isSeifertCapping h.contMDiffOn.continuousOn h.norm_eq_one
    h.eq_one_iff hT hθ).symm.comp hρ.continuousOn (mapsTo_univ _ _)).congr (fun y _ => ?_)
      fun y _ => ?_
  · exact congrArg θ (hjρ y)
  · have h3 := hfx (ρ y) ((hjρ y).symm ▸ y.2)
    refine congrArg G.cappedDual (h3.symm.trans ?_)
    exact congrArg (fun y => f (thinExterior T y)) (Subtype.ext (hjρ y))

/-- **Preferred closures, relative to the exterior**: the capped Seifert surface has the class of
the Seifert surface together with one copy of the punctured torus. -/
theorem exists_diffeomorph_cappedDual (h : IsSeifertMap T G.seifertSurface δ θ oZ)
    (hG : IsPreferredClosure G) (hE : range G.inclusion = T.exterior)
    {oY : Manifold.Orientation (𝓡 3) (Closed T)}
    (hY : (oZ.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl) :
    ∃ f : Closed T ≃ₘ⟮𝓡 3, 𝓡 3⟯ G.Y, oY.Preserves G.orientation f ∧
      SameClassOn univ (cappedDual T δ θ) (G.cappedDual ∘ f) ∧
        ∀ x (hx : G.inclusion x ∈ (thickTube T).exterior),
          f (thinExterior T ⟨G.inclusion x, hx⟩) = G.closure.inclM x := by
  obtain ⟨f, hf, -, hc, hfx⟩ := exists_diffeomorph_thinExterior h hG hE hY
  have hcap : Continuous G.cappedDual ∧ ∀ y, ‖G.cappedDual y‖ = 1 := by
    obtain ⟨_, _, -, -, -, ⟨hs, hn, -, -⟩, -⟩ := hG.2.2.1
    exact ⟨hs.continuous, hn⟩
  have := isOfType_puncturedTorus.compactSpace
  have := isOfType_puncturedTorus.connectedSpace
  have hcomp := isCompact_iff_compactSpace.1 (thickTube T).isCompact_exterior
  have hC : IsClosed (range (thinExterior T)) :=
    (isCompact_range (isEmbedding_thinExterior T).continuous).isClosed
  have hk := isClosedEmbedding_attachedProduct T
  have hkC (p z w) (hp : attachedProduct T (p, z) ∈ range (thinExterior T)) :
      attachedProduct T (p, w) ∈ range (thinExterior T) := by
    obtain ⟨⟨q, v⟩, ⟨hq, -⟩, e⟩ := (range_thinExterior_inter T).subset ⟨hp, mem_range_self _⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj (hk.injective e)
    exact ((range_thinExterior_inter T).superset ⟨(q, w), ⟨hq, trivial⟩, rfl⟩).1
  obtain ⟨l, hl, hlδ⟩ := exists_log_collapse h.pos h.le_one
  -- the circles of the product are turned
  obtain ⟨ψ, W, hW, hCW, hψ, hψc⟩ := exists_twist hk.continuous hk.injective hC
    (range_thinExterior_union T) hkC (p₀ := puncturedTorusCircle 1)
    ((range_thinExterior_inter T).superset ⟨_, ⟨mem_range_self 1, trivial⟩, rfl⟩).1
    h.contMDiff_cappedDual.continuous h.norm_cappedDual (hcap.1.comp f.continuous)
    (fun _ => hcap.2 _) ⟨fun q => l q.2, (hl.comp continuous_snd).continuousOn, fun q _ =>
      (h.cappedDual_inr _).trans (by rw [torusCoord_zero]; exact hlδ q.2)⟩
    (sameClassOn_range_of_comp (isEmbedding_thinExterior T) hc)
  have hψ' (y) (hy : y ∈ W) : ψ.symm y = y := ψ.symm_apply_eq.2 (hψ y hy).symm
  have hev (y) (hy : y ∈ W) : (ψ.symm.trans f.toHomeomorph) =ᶠ[𝓝 y] f :=
    Filter.eventually_of_mem (hW.mem_nhds hy) fun z hz => congrArg f (hψ' z hz)
  have : ConnectedSpace (Closed T) := by
    have := connectedSpace_knotClosure_of_pathConnectedSpace G
    exact f.symm.surjective.connectedSpace f.symm.continuous
  obtain ⟨f', hf', hfC, hff⟩ := exists_diffeomorph_of_homeomorph (ψ.symm.trans f.toHomeomorph) hW
    ⟨_, hCW (mem_range_self ⟨T 0 (0, 2), (apply_mem_exterior_thickTube_iff T).2 (by norm_num)⟩)⟩
    (fun y hy => ((f.contMDiff y).congr_of_eventuallyEq (hev y hy)).contMDiffWithinAt)
    (fun y hy => (hf y).congr_of_eventuallyEq (hev y hy).symm) hC hCW
  refine ⟨f', hf', ?_, fun x hx => ?_⟩
  · refine ((SameClassOn.of_homotopic hff hcap.1 hcap.2).trans ((hψc.comp
      ψ.symm.continuous.continuousOn (mapsTo_univ _ _)).congr (fun _ _ => rfl) fun y _ => ?_)).symm
    exact congrArg (cappedDual T δ θ) (ψ.apply_symm_apply y)
  · rw [hfC (mem_range_self _), ← hfx x hx]
    exact congrArg f (hψ' _ (hCW (mem_range_self _)))

end ComplementaryLemmas.PreferredClosure
