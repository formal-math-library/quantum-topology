/-
Moving the base point of an end of a piece along a path.
-/
import Canon.Lemmas.Bordism.BoundaryFrame
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Defs
import Canon.Lemmas.FloerAnalysis.Naturality.BasedDiffeomorphism
import Canon.Lemmas.Manifold.IsotopyAlongPath
import Canon.Lemmas.Manifold.LevelCollar
import Canon.Lemmas.Manifold.Morse
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph

/-!
# Moving the base point along a path

A path `γ` from the base point of a three-manifold to `z` gives a based diffeomorphism `d` to the
manifold based at `z`: an isotopy of the identity with track homotopic to `γ` ends there.  On a
piece with a height the isotopy extends along a collar by levels, so a piece and its copy with the
arc lengthened by `γ` at an end are isomorphic over `d` at that end and the identity at the
other.

## Main results

* `FloerAnalysis.exists_pointPush`: the diffeomorphism and the two isomorphisms of pieces.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Manifold

noncomputable section

namespace FloerAnalysis

/-- The image of a path under the end of a homotopy of the identity is homotopic to the reverse
track of its first point, followed by the path and the track of its last point. -/
private theorem homotopic_of_tracks {M : Type*} [TopologicalSpace M] {Ψ : ℝ → M → M}
    (hΨ : Continuous fun w : ℝ × M => Ψ w.1 w.2) (h0 : ∀ x, Ψ 0 x = x) {p q p' q' : M}
    (a : Path p q) (α : Path p p') (β : Path q q') (b : Path p' q')
    (hα : ∀ u : I, α u = Ψ u p) (hβ : ∀ u : I, β u = Ψ u q) (hb : ∀ t, b t = Ψ 1 (a t)) :
    b.Homotopic (α.symm.trans (a.trans β)) := by
  let F : (ContinuousMap.id M).Homotopy ⟨Ψ 1, hΨ.comp (continuous_const.prodMk continuous_id)⟩ :=
    { toFun := fun w => Ψ w.1 w.2
      continuous_toFun :=
        hΨ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x => h0 x
      map_one_left := fun x => rfl }
  obtain ⟨H⟩ := Path.Homotopic.map_trans_evalAt F a
  have hq : q' = Ψ 1 q := β.target.symm.trans (hβ 1)
  have key : (a.trans β).Homotopic (α.trans b) := by
    have htrans : ∀ {x y w x' y' w' : M} (c : Path x y) (d : Path y w) (c' : Path x' y')
        (d' : Path y' w'), (∀ t, c t = c' t) → (∀ t, d t = d' t) →
          ∀ t, c.trans d t = c'.trans d' t := fun c d c' d' h h' t => by
      simp [Path.trans_apply, h, h']
    exact ⟨(H.pathCast rfl hq).cast
      (Path.ext (funext fun t => htrans _ _ _ _ (fun _ => rfl) (fun u => (hβ u).symm) t))
      (Path.ext (funext fun t => htrans _ _ _ _ (fun u => (hα u).symm) (fun u => (hb u).symm) t))⟩
  exact (((Path.Homotopic.refl α.symm).hcomp key).trans <|
    (Path.Homotopic.trans_assoc _ _ _).symm.trans <|
      ((Path.Homotopic.symm_trans α).hcomp (Path.Homotopic.refl b)).trans
        (Path.Homotopic.refl_trans b)).symm

/-- An isotopy of an end of a connected four-manifold extends by levels of a function which
vanishes on the end, fixing a collar of the other end. -/
private theorem exists_endPush {X N N' : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] [ConnectedSpace X]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [CompactSpace N] [T2Space N] [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
    {c₀ : EuclideanHalfSpace 1 × N → X} {c₁ : EuclideanHalfSpace 1 × N' → X}
    (hc₀ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c₀) (hi₀ : Injective c₀)
    (hb : ∀ y, (𝓡∂ 4).IsBoundaryPoint (c₀ (halfLineMk 0, y)))
    (hc₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c₁) (x₁ : N')
    (hdisj : Disjoint (range c₀) (range c₁)) {g : X → ℝ}
    (hg : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ g) (hnn : ∀ x, 0 ≤ g x)
    (hg0 : ∀ y, g (c₀ (halfLineMk 0, y)) = 0)
    (hint : ∀ x, IsCriticalPoint (𝓡∂ 4) g x → (𝓡∂ 4).IsInteriorPoint x)
    (o : Manifold.Orientation (𝓡∂ 4) X) {φ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × N => φ p.1 p.2)
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × N => (φ p.1).symm p.2)
    (hφ0 : ∀ y, φ 0 y = y) :
    ∃ Ψ : ℝ → X ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ X,
      Continuous (fun p : ℝ × X => Ψ p.1 p.2) ∧ (∀ x, Ψ 0 x = x) ∧ o.Preserves o (Ψ 1) ∧
      (∀ t y, Ψ t (c₀ (halfLineMk 0, y)) = c₀ (halfLineMk 0, φ t y)) ∧
      (∀ t, ∀ x ∈ range c₁, Ψ t x = x) ∧ ∀ t x, g (Ψ t x) = g x := by
  obtain ⟨c, hc, hi, hc0, hsub, hlev⟩ := exists_collar_levels hc₀ hi₀ hb hg hnn hg0 fun y hy =>
    disjoint_left.1 (𝓡∂ 4).disjoint_interior_boundary (hint _ hy) (hb y)
  obtain ⟨Ψ, hΨ, h0, hend, hoff, -, hkeep⟩ := exists_levelPush hc hi hφ hφ' hφ0
  have hfix : ∀ t, ∀ x ∈ range c₁, Ψ t x = x := fun t x hx =>
    hoff t x fun h => disjoint_left.1 hdisj (hsub h) hx
  refine ⟨Ψ, hΨ, h0, ?_, fun t y => ?_, hfix, hkeep g hlev⟩
  · exact o.preserves_diffeomorph_of_eq_off (C := (range c₁)ᶜ) (by simp) (Ψ 1) isPreconnected_univ
      hc₁.isLocalHomeomorph.isOpenMap.isOpen_range.isClosed_compl (subset_univ _)
      (fun x hx => hfix 1 x (not_not.1 hx)) (x₀ := c₁ (halfLineMk 0, x₁)) (mem_univ _)
      fun h => h (mem_range_self _)
  · rw [← hc0, hend, hc0]

/-- **Moving the base point.**  A path `γ` from the base point to `z` gives a based diffeomorphism
`d` to the manifold based at `z` over which, and over the identity at the other end, every piece
with a height that ends, or starts, at the manifold is isomorphic to its copy with the arc
lengthened by `γ` there. -/
theorem exists_pointPush {X : BasedThreeManifold} {z : X.carrier} (γ : Path X.basepoint z) :
    ∃ d : BasedDiffeomorphism X { X with basepoint := z },
      (∀ {X₀ : BasedThreeManifold} (Q : Piece X₀ X), Q.IsHeight →
        ∀ a : Path (Q.cob.bordism.inEnd X₀.basepoint) (Q.cob.bordism.outEnd z),
          a.Homotopic (Q.cob.arc.trans (γ.map Q.cob.bordism.outEnd.continuous)) →
            Q.IsIso (⟨⟨Q.cob.bordism, a⟩, Q.fn⟩ : Piece X₀ { X with basepoint := z })
              (BasedDiffeomorphism.id X₀) d) ∧
      ∀ {Z : BasedThreeManifold} (Q : Piece X Z), Q.IsHeight →
        ∀ a : Path (Q.cob.bordism.inEnd z) (Q.cob.bordism.outEnd Z.basepoint),
          a.Homotopic ((γ.map Q.cob.bordism.inEnd.continuous).symm.trans Q.cob.arc) →
            Q.IsIso (⟨⟨Q.cob.bordism, a⟩, Q.fn⟩ : Piece { X with basepoint := z } Z)
              d (BasedDiffeomorphism.id Z) := by
  obtain ⟨φ, hφ, hφ', hor, hφ0, -, δ, hδ, hδγ⟩ :=
    exists_isotopy_track_homotopic X.orientation γ
  refine ⟨⟨φ 1, hor 1, (hδ 1).symm.trans δ.target⟩, fun {X₀} Q hQ a ha => ?_,
    fun {Z} Q hQ a ha => ?_⟩
  · let W := Q.cob.bordism
    obtain ⟨Ψ, hΨ, h0, hpres, hend, hfix, hkeep⟩ :=
      exists_endPush (g := fun x => 1 - Q.fn x) W.isLocalDiffeomorph_outCollar
        W.injective_outCollar W.isBoundaryPoint_outEnd W.isLocalDiffeomorph_inCollar X₀.basepoint
        W.disjoint_range.symm (contMDiff_const.sub hQ.contMDiff)
        (fun x => sub_nonneg.2 (hQ.mem_Icc x).2)
        (fun y => sub_eq_zero.2 ((hQ.eq_one_iff (W.outEnd y)).2 (mem_range_self y)).symm)
        (fun x hx => hQ.isInteriorPoint x ((isCriticalPoint_const_sub_iff 1).1 hx))
        W.orientation hφ hφ' hφ0
    have hin : ∀ t x, Ψ t (W.inEnd x) = W.inEnd x := fun t x => hfix t _ (mem_range_self _)
    refine ⟨Ψ 1, hpres, fun x => hin 1 x, fun y => hend 1 y, fun x => ?_, ?_⟩
    · exact sub_right_injective (hkeep 1 x)
    have hz : W.outEnd z = Ψ 1 (W.outEnd X.basepoint) :=
      (congrArg W.outEnd (δ.target.symm.trans (hδ 1))).trans (hend 1 _).symm
    have hb := homotopic_of_tracks (Ψ := fun t => Ψ t) hΨ h0 Q.cob.arc (Path.refl _)
      (δ.map W.outEnd.continuous) ((Q.cob.arc.map (Ψ 1).continuous).cast (hin 1 _).symm hz)
      (fun u => (hin u _).symm) (fun u => (congrArg W.outEnd (hδ u)).trans (hend u _).symm)
      fun _ => rfl
    rw [Path.refl_symm] at hb
    exact hb.trans <| (Path.Homotopic.refl_trans _).trans <|
      ((Path.Homotopic.refl Q.cob.arc).hcomp (hδγ.map W.outEnd)).trans ha.symm
  · let W := Q.cob.bordism
    have hbd : ∀ y, (𝓡∂ 4).IsBoundaryPoint (W.inEnd y) := fun y => by
      show W.inEnd y ∈ (𝓡∂ 4).boundary W.carrier
      rw [W.boundary_eq]
      exact Or.inl ⟨(halfLineMk 0, y), by simp [halfLineMk], rfl⟩
    obtain ⟨Ψ, hΨ, h0, hpres, hend, hfix, hkeep⟩ :=
      exists_endPush (g := Q.fn) W.isLocalDiffeomorph_inCollar W.injective_inCollar hbd
        W.isLocalDiffeomorph_outCollar Z.basepoint W.disjoint_range hQ.contMDiff
        (fun x => (hQ.mem_Icc x).1) (fun y => (hQ.eq_zero_iff (W.inEnd y)).2 (mem_range_self y))
        hQ.isInteriorPoint W.orientation hφ hφ' hφ0
    have hout : ∀ t y, Ψ t (W.outEnd y) = W.outEnd y := fun t y => hfix t _ (mem_range_self _)
    refine ⟨Ψ 1, hpres, fun x => hend 1 x, fun y => hout 1 y, hkeep 1, ?_⟩
    have hz : W.inEnd z = Ψ 1 (W.inEnd X.basepoint) :=
      (congrArg W.inEnd (δ.target.symm.trans (hδ 1))).trans (hend 1 _).symm
    have hb := homotopic_of_tracks (Ψ := fun t => Ψ t) hΨ h0 Q.cob.arc
      (δ.map W.inEnd.continuous) (Path.refl _)
      ((Q.cob.arc.map (Ψ 1).continuous).cast hz (hout 1 _).symm)
      (fun u => (congrArg W.inEnd (hδ u)).trans (hend u _).symm) (fun u => (hout u _).symm)
      fun _ => rfl
    exact hb.trans <|
      ((hδγ.map W.inEnd).symm₂.hcomp (Path.Homotopic.trans_refl Q.cob.arc)).trans ha.symm

end FloerAnalysis
