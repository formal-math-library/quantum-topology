/-
Regions carried onto each other by local diffeomorphisms give equivalent bordisms.
-/
import Canon.Bordism.Relabel
import Canon.Lemmas.Bordism.CylinderRecognition
import Canon.Lemmas.Bordism.OutgoingRegion.Basic
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Transport of regions

Let `W` and `W'` realise the regions `P ⊆ X` and `P' ⊆ X'` with outgoing ends `L` and `L'`, and
let a map `φ : X → X'` be an orientation-preserving local diffeomorphism at the points of `P`,
injective on `P`, with `φ '' P = P'`.  Then the bordisms agree after the outgoing end is relabelled
along the induced diffeomorphism `L ≃ L'`: `BordismB.IsOutgoingRegion.exists_equiv_relabelOut`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB

namespace IsOutgoingRegion

variable {m : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
  {X' : Type} [TopologicalSpace X'] [T2Space X']
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X'] [IsManifold (𝓡∂ (m + 1)) ∞ X']
  {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {o' : Manifold.Orientation (𝓡∂ (m + 1)) X'}
  {P : Set X} {P' : Set X'} {L L' : ClosedOrientedManifold m}
  {W : BordismB (ClosedOrientedManifold.empty m) L}
  {W' : BordismB (ClosedOrientedManifold.empty m) L'}
  {j : W.carrier → X} {j' : W'.carrier → X'}

omit [T2Space X] [IsManifold (𝓡∂ (m + 1)) ∞ X] in
/-- A point of a bordism from the empty manifold is a boundary point exactly when it is the foot
of the outgoing collar. -/
theorem mem_outEnd_iff_isBoundaryPoint
    (W : BordismB (ClosedOrientedManifold.empty m) L) (w : W.carrier) :
    w ∈ W.outCollar '' {p | p.1.1 0 = 0} ↔ w ∈ (𝓡∂ (m + 1)).boundary W.carrier := by
  rw [W.boundary_eq, Set.image_eq_empty.2
    (Set.eq_empty_of_isEmpty ({p | p.1.1 0 = 0} :
      Set (EuclideanHalfSpace 1 × (ClosedOrientedManifold.empty m).carrier))), Set.empty_union]

/-- **Regions carried onto each other are equivalent bordisms.**  If `φ` is an
orientation-preserving local diffeomorphism at the points of `P`, injective on `P`, with image
`P'`, then for a diffeomorphism `g : L ≃ L'` of the ends, covered by `φ`, the bordism `W` with its
end relabelled along `g` is equivalent to `W'`. -/
theorem exists_equiv_relabelOut (h : IsOutgoingRegion o P W j)
    (h' : IsOutgoingRegion o' P' W' j') {φ : X → X'}
    (hφ : ∀ x ∈ P, IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ φ x)
    (hφo : ∀ x ∈ P, o.PreservesAt o' φ x) (hinj : Set.InjOn φ P) (hφP : φ '' P = P') :
    ∃ (g : L.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ L'.carrier) (hg : L.orientation.Preserves L'.orientation g),
      (W.relabelOut g hg).Equiv W' ∧
        ∀ y, j' (W'.outCollar (Manifold.halfLineMk 0, g y)) =
          φ (j (W.outCollar (Manifold.halfLineMk 0, y))) := by
  have hmem : ∀ w, j w ∈ P := fun w => h.range_eq ▸ mem_range_self w
  have hψex : ∀ w, ∃ z, j' z = φ (j w) := fun w => by
    have : φ (j w) ∈ range j' := by
      rw [h'.range_eq, ← hφP]
      exact mem_image_of_mem φ (hmem w)
    exact this
  have hθex : ∀ z, ∃ w, φ (j w) = j' z := fun z => by
    have : j' z ∈ φ '' P := by
      rw [hφP, ← h'.range_eq]
      exact mem_range_self z
    obtain ⟨x, hx, hxz⟩ := this
    rw [← h.range_eq] at hx
    obtain ⟨w, rfl⟩ := hx
    exact ⟨w, hxz⟩
  choose ψ hψ using hψex
  choose θ hθ using hθex
  have hleft : ∀ w, θ (ψ w) = w := fun w =>
    h.injective (hinj (hmem _) (hmem _) ((hθ _).trans (hψ w)))
  have hright : ∀ z, ψ (θ z) = z := fun z => h'.injective ((hψ _).trans (hθ z))
  have hψs : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ ψ := fun w => by
    refine h'.contMDiffAt_of_comp ?_
    refine (((hφ _ (hmem w)).contMDiffAt).comp w (h.contMDiff w)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun v => hψ v
  have hθc : Continuous θ :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := ⟨ψ, θ, hleft, hright⟩)
      hψs.continuous
  have hθs : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ θ := fun z => by
    refine h.contMDiffAt_of_comp ?_
    have hd := hφ _ (hmem (θ z))
    have h1 : ContMDiffAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (hd.localInverse ∘ j') z := by
      refine ContMDiffAt.comp z ?_ (h'.contMDiff z)
      rw [← hθ z]
      exact hd.localInverse_contMDiffAt
    refine h1.congr_of_eventuallyEq ?_
    have h2 : ContinuousAt (fun v => j (θ v)) z := (h.continuous.comp hθc).continuousAt
    filter_upwards [h2.eventually hd.localInverse_eventuallyEq_left] with v hv
    change j (θ v) = hd.localInverse (j' v)
    rw [← hθ v]
    exact hv.symm
  let Ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier :=
    ⟨⟨ψ, θ, hleft, hright⟩, hψs, hθs⟩
  have hbd : ∀ w, w ∈ W.outCollar '' {p | p.1.1 0 = 0} ↔
      Ψ w ∈ W'.outCollar '' {p | p.1.1 0 = 0} := fun w => by
    rw [mem_outEnd_iff_isBoundaryPoint, mem_outEnd_iff_isBoundaryPoint]
    change (𝓡∂ (m + 1)).IsBoundaryPoint w ↔ (𝓡∂ (m + 1)).IsBoundaryPoint (Ψ w)
    rw [(𝓡∂ (m + 1)).isBoundaryPoint_iff_not_isInteriorPoint,
      (𝓡∂ (m + 1)).isBoundaryPoint_iff_not_isInteriorPoint,
      (Ψ.isLocalDiffeomorph w).isInteriorPoint_iff (by simp)]
  -- orientation
  have hint : ∀ w, w ∉ W.outCollar '' {p | p.1.1 0 = 0} →
      W.orientation.PreservesAt W'.orientation Ψ w := fun w hw => by
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := j')
      (h'.preservesAt _ fun hb => hw ((hbd w).2 hb)) ?_
      ((h'.contMDiff _).mdifferentiableAt (by simp)) ((hψs w).mdifferentiableAt (by simp))
    refine (Manifold.Orientation.PreservesAt.comp (hφo _ (hmem w)) (h.preservesAt w hw)
      ((hφ _ (hmem w)).mdifferentiableAt (by simp))
      ((h.contMDiff w).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun v => (hψ v).symm
  have hΨo : W.orientation.Preserves W'.orientation Ψ := fun w => by
    by_cases hw : w ∈ W.outCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := exists_eq_outCollar_zero hw
      have hU : IsPreconnected ((fun t : ℝ => W.outCollar (Manifold.halfLineMk t, y)) '' Ici 0) :=
        isPreconnected_Ici.image _ (W.continuous_outCollar.comp
          (Manifold.continuous_halfLineMk.prodMk continuous_const)).continuousOn
      refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
        (n := ∞) (by simp) hU (fun v _ => Ψ.isLocalDiffeomorph v)
        (x₀ := W.outCollar (Manifold.halfLineMk 1, y)) ⟨1, mem_Ici.2 zero_le_one, rfl⟩ ?_
        ⟨0, mem_Ici.2 le_rfl, rfl⟩
      refine hint _ ?_
      rintro ⟨p, hp, hpe⟩
      have h1 := W.injective_outCollar hpe
      have h2 : Manifold.halfLineCoord p.1 = 1 := by
        rw [h1, Manifold.halfLineCoord_mk_of_nonneg zero_le_one]
      exact one_ne_zero (h2.symm.trans hp)
    · exact hint w hw
  -- the diffeomorphism of the ends
  have hgex : ∀ y, ∃ y', Ψ (W.outCollar (Manifold.halfLineMk 0, y)) =
      W'.outCollar (Manifold.halfLineMk 0, y') := fun y =>
    exists_eq_outCollar_zero ((hbd _).1
      ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
  have hkex : ∀ y', ∃ y, Ψ.symm (W'.outCollar (Manifold.halfLineMk 0, y')) =
      W.outCollar (Manifold.halfLineMk 0, y) := fun y' => by
    refine exists_eq_outCollar_zero ((hbd _).2 ?_)
    rw [Ψ.apply_symm_apply]
    exact ⟨(Manifold.halfLineMk 0, y'), Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  choose g hg using hgex
  choose k hk using hkex
  have hgk : ∀ y', g (k y') = y' := fun y' => by
    have h1 := hg (k y')
    rw [← hk y', Ψ.apply_symm_apply] at h1
    exact (Prod.mk.inj (W'.injective_outCollar h1)).2.symm
  have hkg : ∀ y, k (g y) = y := fun y => by
    have h1 := hk (g y)
    rw [← hg y, Ψ.symm_apply_apply] at h1
    exact (Prod.mk.inj (W.injective_outCollar h1)).2.symm
  have hsm : ∀ {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace (m + 1)) A]
      {K K' : ClosedOrientedManifold m} (c : EuclideanHalfSpace 1 × K.carrier → A)
      (V : BordismB (ClosedOrientedManifold.empty m) K') (F : A → V.carrier) (f : K.carrier →
        K'.carrier), ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c →
      ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ F →
      (∀ y, F (c (Manifold.halfLineMk 0, y)) = V.outCollar (Manifold.halfLineMk 0, f y)) →
      ContMDiff (𝓡 m) (𝓡 m) ∞ f := by
    intro A _ _ K K' c V F f hc hF hf y
    have hd := V.isLocalDiffeomorph_outCollar (Manifold.halfLineMk 0, f y)
    let u : K.carrier → V.carrier := fun z => F (c (Manifold.halfLineMk 0, z))
    have hu : ContMDiffAt (𝓡 m) (𝓡∂ (m + 1)) ∞ u y :=
      (hF.comp (hc.comp (contMDiff_const.prodMk contMDiff_id))) y
    have huy : u y = V.outCollar (Manifold.halfLineMk 0, f y) := hf y
    have h1 : ContMDiffAt (𝓡 m) (𝓡 m) ∞ (fun z => (hd.localInverse (u z)).2) y :=
      contMDiffAt_snd.comp y
        ((ContMDiffAt.comp y (by rw [huy]; exact hd.localInverse_contMDiffAt) hu :
          ContMDiffAt (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) ∞ (hd.localInverse ∘ u) y))
    refine h1.congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ v in 𝓝 (u y), V.outCollar (hd.localInverse v) = v := by
      rw [huy]
      exact hd.localInverse_eventuallyEq_right
    filter_upwards [hu.continuousAt.eventually h2] with z hz
    have h3 : V.outCollar (hd.localInverse (u z)) =
        V.outCollar (Manifold.halfLineMk 0, f z) := hz.trans (hf z)
    exact (congrArg Prod.snd (V.injective_outCollar h3)).symm
  let G : L.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ L'.carrier :=
    ⟨⟨g, k, hkg, hgk⟩, hsm W.outCollar W' Ψ g W.isLocalDiffeomorph_outCollar.contMDiff
      Ψ.contMDiff hg, hsm W'.outCollar W Ψ.symm k W'.isLocalDiffeomorph_outCollar.contMDiff
      Ψ.symm.contMDiff hk⟩
  have hGo : L.orientation.Preserves L'.orientation G := by
    let c : EuclideanHalfSpace 1 × L'.carrier → W'.carrier :=
      Ψ ∘ W.outCollar ∘ Prod.map id G.symm
    have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c := fun p =>
      IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W'.carrier
        (isLocalDiffeomorph_comp_prodMap_id G.symm W.isLocalDiffeomorph_outCollar p)
        (Ψ.isLocalDiffeomorph _)
    have hcinj : Injective c :=
      Ψ.injective.comp (injective_comp_prodMap_id G.symm W.injective_outCollar)
    have hc0 : ∀ y, c (Manifold.halfLineMk 0, y) = W'.outCollar (Manifold.halfLineMk 0, y) :=
      fun y => (hg (k y)).trans (by rw [hgk])
    obtain ⟨Φ, ε, hε, hΦ, -, hΦo⟩ := Manifold.exists_diffeomorph_comp_collar_eq hc hcinj
      W'.isLocalDiffeomorph_outCollar W'.injective_outCollar hc0
    have hΦ' := hΦo _ _ (Manifold.Orientation.neg_preserves_iff.2 W'.reverses_outCollar)
    intro y
    have hcomp : (halfLine.prod L.orientation).PreservesAt (-W'.orientation)
        (Φ ∘ Ψ ∘ W.outCollar) (Manifold.halfLineMk 0, y) := by
      have h1 : (halfLine.prod L.orientation).PreservesAt (-W'.orientation)
          (Ψ ∘ W.outCollar) (Manifold.halfLineMk 0, y) :=
        Manifold.Orientation.PreservesAt.comp (Manifold.Orientation.PreservesAt.neg (hΨo _))
          (W.reverses_outCollar (Manifold.halfLineMk 0, y))
          (Ψ.contMDiff.mdifferentiable (by simp) _)
          (W.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp) _)
      have h2 := Manifold.Orientation.PreservesAt.neg
        (hΦ' (Ψ (W.outCollar (Manifold.halfLineMk 0, y))))
      exact Manifold.Orientation.PreservesAt.comp h2 h1
        (Φ.contMDiff.mdifferentiable (by simp) _)
        ((Ψ.contMDiff.comp W.isLocalDiffeomorph_outCollar.contMDiff).mdifferentiable (by simp) _)
    have hev : (Φ ∘ Ψ ∘ W.outCollar) =ᶠ[𝓝 (Manifold.halfLineMk 0, y)]
        W'.outCollar ∘ Prod.map id G := by
      filter_upwards [setOf_coord_lt_mem_nhds hε y] with p hp
      have h3 := hΦ (p.1, G p.2) hp
      change Φ (Ψ (W.outCollar (p.1, G.symm (G p.2)))) = _ at h3
      rw [G.symm_apply_apply] at h3
      exact h3
    have hprod : (halfLine.prod L.orientation).PreservesAt (halfLine.prod L'.orientation)
        (Prod.map id G) (Manifold.halfLineMk 0, y) :=
      Manifold.Orientation.PreservesAt.of_comp_left (g := W'.outCollar)
        (W'.reverses_outCollar _) (hcomp.congr_of_eventuallyEq hev)
        (W'.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp) _)
        ((contMDiff_id.prodMap G.contMDiff).mdifferentiable (by simp) _)
    exact hprod.snd_of_prodMap (Manifold.Orientation.preservesAt_id _ _)
      ((G.isLocalDiffeomorph y).mfderivToContinuousLinearEquiv (by simp)).bijective
      mdifferentiableAt_id (G.contMDiff.mdifferentiable (by simp) _)
  refine ⟨G, hGo, equiv_of_boundary Ψ hΨo (fun x => isEmptyElim x) (fun y' => ?_), fun y => ?_⟩
  · change Ψ (W.outCollar (Manifold.halfLineMk 0, k y')) = _
    rw [hg (k y'), hgk]
  · change j' (W'.outCollar (Manifold.halfLineMk 0, g y)) = _
    rw [← hg y]
    exact hψ _

end IsOutgoingRegion

end BordismB
