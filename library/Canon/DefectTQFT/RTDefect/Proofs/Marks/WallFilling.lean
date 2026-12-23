/-
Smooth models of topological walls in a bordism.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Marks.SmoothBand
import Canon.DefectTQFT.RTDefect.Proofs.Topology.SurfaceModel
import Canon.DefectTQFT.RTDefect.Proofs.Value.Images

/-!
# Walls have fillings

For any smooth models of the circles on the two ends, topological walls of a bordism that are
tame inside and products near the ends have a smooth model which restricts to those on the ends.

## Main results

* `FieldTheoryResults.RTDefect.exists_isEndFlat`: the walls after the motion of the ends.
* `FieldTheoryResults.RTDefect.nonempty_wallFilling`: fillings exist.
* `FieldTheoryResults.RTDefect.hasStates`: every surface with tame circles has a state.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory BordismB DefectTQFT.RTDefect
open scoped Manifold ContDiff unitInterval

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

variable {S S' : BordismB.ExtendedSurface} {V : BordismB S.surface S'.surface}
  {W : WallPattern θ V.carrier} {Wᵢ : WallPattern θ S.surface.carrier}
  {Wₒ : WallPattern θ S'.surface.carrier}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Near an end the pushed walls are the middles of the annuli of a state. -/
private theorem end_spec {P : BordismB.ExtendedSurface} {Wp : WallPattern θ P.surface.carrier}
    (a : CircleMarks Wp) {j : EuclideanHalfSpace 1 × P.surface.carrier → V.carrier}
    (G : V.carrier ≃ₜ V.carrier) {ε : ℝ}
    (hG : ∀ p, Manifold.halfLineCoord p.1 ≤ ε → G (j p) = j (p.1, a.motion.last p.2))
    (hS : ∀ p, Manifold.halfLineCoord p.1 < ε → (j p ∈ W.support ↔ p.2 ∈ Wp.support))
    (hF : ∀ p, Manifold.halfLineCoord p.1 < ε → (j p ∈ W.front ↔ p.2 ∈ Wp.front))
    {u : EuclideanHalfSpace 1} (hu : Manifold.halfLineCoord u < ε) :
    (∀ i z r, j (u, a.model.annulus i (z, r)) ∈ G '' W.support ↔ r = 0) ∧
    (∀ y, j (u, y) ∈ G '' W.support → ∃ i z, a.model.annulus i (z, (0 : ℝ)) = y) ∧
    ∀ i z, (∀ᶠ r in 𝓝[>] (0 : ℝ), j (u, a.model.annulus i (z, r)) ∈ G '' W.front) ∧
      ∀ᶠ r in 𝓝[<] (0 : ℝ), j (u, a.model.annulus i (z, r)) ∉ G '' W.front := by
  have hpre : ∀ y, G (j (u, a.motion.last.symm y)) = j (u, y) := fun y => by
    rw [hG (u, a.motion.last.symm y) hu.le, Homeomorph.apply_symm_apply]
  have hmem : ∀ y, j (u, y) ∈ G '' W.support ↔ a.motion.last.symm y ∈ Wp.support := fun y => by
    rw [← hpre y, G.injective.mem_set_image, hS (u, _) hu]
  have hmemF : ∀ y, j (u, y) ∈ G '' W.front ↔ a.motion.last.symm y ∈ Wp.front := fun y => by
    rw [← hpre y, G.injective.mem_set_image, hF (u, _) hu]
  have hmid : ∀ y, a.motion.last.symm y ∈ Wp.support ↔
      ∃ i z, a.model.annulus i (z, (0 : ℝ)) = y := fun y => by
    constructor
    · intro hy
      have : y ∈ a.motion.last '' Wp.support := ⟨_, hy, a.motion.last.apply_symm_apply y⟩
      rw [a.image_support] at this
      obtain ⟨⟨i, z⟩, hiz⟩ := this
      exact ⟨i, z, hiz⟩
    · rintro ⟨i, z, rfl⟩
      have : a.model.annulus i (z, 0) ∈ a.motion.last '' Wp.support :=
        a.image_support ▸ mem_range_self (i, z)
      obtain ⟨x, hx, hxy⟩ := this
      rwa [← hxy, Homeomorph.symm_apply_apply]
  refine ⟨fun i z r => ?_, fun y hy => (hmid y).1 ((hmem y).1 hy), fun i z => ?_⟩
  · rw [hmem, hmid]
    refine ⟨fun ⟨i', z', e₁⟩ => ?_, fun hr => ⟨i, z, by rw [hr]⟩⟩
    exact (congrArg (fun p : Fin a.model.count × (Circle × ℝ) => p.2.2)
      (a.model.injective (a₁ := (i', z', 0)) (a₂ := (i, z, r)) e₁)).symm
  · simp only [hmemF]
    exact a.front i z

omit [Preadditive C] [MonoidalPreadditive C] in
/-- **The walls after the motion of the ends**: a motion of the bordism extending the motions of
two states carries the walls to a set which near the ends is the middle of their bands. -/
theorem exists_isEndFlat (h : IsWallBordism V W Wᵢ Wₒ) (a : CircleMarks Wᵢ) (b : CircleMarks Wₒ) :
    ∃ (G : Motion V.carrier) (ε : ℝ),
      (∀ s x, G.toHomeomorph s (V.inEnd x) = V.inEnd (a.motion.toHomeomorph s x)) ∧
      (∀ s x, G.toHomeomorph s (V.outEnd x) = V.outEnd (b.motion.toHomeomorph s x)) ∧
      IsEndFlat V a.model.annulus b.model.annulus (G.last '' W.support) (G.last '' W.front) ε := by
  obtain ⟨ε₁, hε₁, h₁⟩ := h.inEnd.exists_depth
  obtain ⟨ε₂, hε₂, h₂⟩ := h.outEnd.exists_depth
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  obtain ⟨G, hGi, hGo, hGb, -⟩ := exists_endMotion V a.motion b.motion hε
  have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) ≤ ε := by simp [hε.le]
  have hI : ∀ {u}, Manifold.halfLineCoord u < ε → _ := fun {u} hu =>
    end_spec a (j := V.inCollar) G.last (fun p hp => hGi 1 p hp)
      (fun p hp => (h₁ p.1 (lt_of_lt_of_le hp (min_le_left _ _)) p.2).1)
      (fun p hp => (h₁ p.1 (lt_of_lt_of_le hp (min_le_left _ _)) p.2).2.1) (u := u) hu
  have hO : ∀ {u}, Manifold.halfLineCoord u < ε → _ := fun {u} hu =>
    end_spec b (j := V.outCollar) G.last (fun p hp => hGo 1 p hp)
      (fun p hp => (h₂ p.1 (lt_of_lt_of_le hp (min_le_right _ _)) p.2).1)
      (fun p hp => (h₂ p.1 (lt_of_lt_of_le hp (min_le_right _ _)) p.2).2.1) (u := u) hu
  refine ⟨G, ε, fun s x => hGi s (Manifold.halfLineMk 0, x) h0,
    fun s x => hGo s (Manifold.halfLineMk 0, x) h0,
    ⟨hε, G.last.isClosedMap _ h.isTameOn.isClosed, fun x hx hxi => ?_, fun q hq => ?_,
      fun x hx hxz => ?_, fun u w hu => ?_⟩⟩
  · obtain ⟨y, hy, rfl⟩ := hx
    have hyi : y ∈ (𝓡∂ (2 + 1)).interior V.carrier := by
      rw [← ModelWithCorners.compl_boundary, mem_compl_iff] at hxi ⊢
      exact fun h' => hxi ((hGb 1 y).2 h')
    obtain ⟨φ, hφy, hφ⟩ := h.isTameOn.exists_chart y ⟨hy, hyi⟩
    refine ⟨G.last.symm.toOpenPartialHomeomorph.trans φ, ⟨trivial, by simpa using hφy⟩,
      fun z hz => ?_⟩
    have hzφ : G.last.symm z ∈ φ.source := hz.2
    obtain ⟨hs, hp, hn⟩ := hφ _ hzφ
    have himg : ∀ T : Set V.carrier, z ∈ G.last '' T ↔ G.last.symm z ∈ T := fun T => by
      conv_lhs => rw [← G.last.apply_symm_apply z]
      exact G.last.injective.mem_set_image
    exact ⟨(himg _).trans hs, fun hh => (himg _).2 (hp hh), fun hh h' => hn hh ((himg _).1 h')⟩
  · obtain ⟨u, ⟨i | i, z⟩, r⟩ := q
    · exact (hI hq).1 i z r
    · exact (hO hq).1 i z r
  · rcases hxz with ⟨⟨u, y⟩, hu, rfl⟩ | ⟨⟨u, y⟩, hu, rfl⟩
    · obtain ⟨i, z, rfl⟩ := (hI hu).2.1 y hx
      exact ⟨(u, (.inl i, z), 0), rfl⟩
    · obtain ⟨i, z, rfl⟩ := (hO hu).2.1 y hx
      exact ⟨(u, (.inr i, z), 0), rfl⟩
  · obtain ⟨i | i, z⟩ := w
    · exact (hI hu).2.2 i z
    · exact (hO hu).2.2 i z

variable (k) in
/-- **Walls have fillings**: for all states of the two ends there is a smooth model of the walls
restricting to them. -/
theorem nonempty_wallFilling (h : IsWallBordism V W Wᵢ Wₒ) (a : CircleMarks Wᵢ)
    (b : CircleMarks Wₒ) : Nonempty (WallFilling k W a b) := by
  obtain ⟨G, ε, hGi, hGo, hflat⟩ := exists_isEndFlat h a b
  obtain ⟨L, _, _, _, _, _, β, rim, T, hT, hβ, hβi, hrim, hrimi, hbd, ⟨δ, hδ, hprod⟩,
    himg, hfront⟩ := hflat.exists_smoothBand a.model.isLocalDiffeomorph
      b.model.isLocalDiffeomorph a.model.injective b.model.injective
  obtain ⟨F, hF, hF0, hF1, hFfix⟩ := hT
  let m₁ : Motion V.carrier := motionOfIsotopy F hF hF0
  have hm₁ : m₁.last = T := Homeomorph.ext fun x => congrArg Prod.snd (hF1 x)
  have hm₁fix : ∀ s, ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier, m₁.toHomeomorph s x = x :=
    fun s x hx => congrArg Prod.snd (hFfix s x hx)
  let m : Motion V.carrier := G.trans m₁
  have hlast : m.last = G.last.trans T := by rw [Motion.last_trans, hm₁]
  have hend : ∀ s, (∀ x, m.toHomeomorph s (V.inEnd x) = V.inEnd (a.motion.toHomeomorph s x)) ∧
      ∀ x, m.toHomeomorph s (V.outEnd x) = V.outEnd (b.motion.toHomeomorph s x) := by
    refine fun s => ⟨fun x => ?_, fun x => ?_⟩ <;> show m₁.toHomeomorph s (G.toHomeomorph s _) = _
    · rw [hGi]
      refine hm₁fix s _ (V.boundary_eq ▸ .inl ⟨_, ?_, rfl⟩)
      simp [Manifold.halfLineMk]
    · rw [hGo]
      refine hm₁fix s _ (V.boundary_eq ▸ .inr ⟨_, ?_, rfl⟩)
      simp [Manifold.halfLineMk]
  have hpre : ∀ y, m.last.symm (β (y, 0)) ∈ W.support := fun y => by
    have : β (y, 0) ∈ T '' (G.last '' W.support) := himg ▸ mem_range_self y
    obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := this
    rw [hlast, ← hxy]
    simpa using hx
  let col : L → WallAlgebra θ := fun y => W.colour ⟨_, hpre y⟩
  have hcont : Continuous fun y : L => (⟨_, hpre y⟩ : W.support) :=
    (m.last.symm.continuous.comp
      (hβ.contMDiff.continuous.comp (Continuous.prodMk_left 0))).subtype_mk _
  have hcol : IsLocallyConstant col := (IsLocallyConstant.iff_eventually_eq _).2 fun y =>
    (hcont.tendsto y).eventually (h.isTameOn.eventually_colour_eq _)
  obtain ⟨ε₁, hε₁, h₁⟩ := h.inEnd.exists_depth
  obtain ⟨ε₂, hε₂, h₂⟩ := h.outEnd.exists_depth
  have hz : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 := by simp
  have hcol' : ∀ i, col (rim i (Manifold.halfLineMk 0, 1)) =
      Sum.elim a.model.algebra b.model.algebra i := by
    intro i
    rcases i with i | i
    · have hβ0 : β (rim (.inl i) (Manifold.halfLineMk 0, 1), 0) =
          V.inEnd (a.model.annulus i (1, 0)) := hprod _ _ (hz.trans_lt hδ) 1 0
      have hp : m.last.symm (β (rim (.inl i) (Manifold.halfLineMk 0, 1), 0)) =
          V.inCollar (Manifold.halfLineMk 0, a.motion.last.symm (a.model.annulus i (1, 0))) := by
        rw [hβ0, m.last.symm_apply_eq]
        show _ = m.toHomeomorph 1 (V.inEnd _)
        rw [(hend 1).1]
        exact congrArg V.inEnd (a.motion.last.apply_symm_apply _).symm
      have hs := (h₁ _ (hz.trans_lt hε₁) _).1.1 (hp ▸ hpre _)
      exact (congrArg W.colour (Subtype.ext (a2 := ⟨_, hp ▸ hpre _⟩) hp)).trans
        (((h₁ _ (hz.trans_lt hε₁) _).2.2 _ hs).trans (a.colour_eq i 1 hs))
    · have hβ0 : β (rim (.inr i) (Manifold.halfLineMk 0, 1), 0) =
          V.outEnd (b.model.annulus i (1, 0)) := hprod _ _ (hz.trans_lt hδ) 1 0
      have hp : m.last.symm (β (rim (.inr i) (Manifold.halfLineMk 0, 1), 0)) =
          V.outCollar (Manifold.halfLineMk 0, b.motion.last.symm (b.model.annulus i (1, 0))) := by
        rw [hβ0, m.last.symm_apply_eq]
        show _ = m.toHomeomorph 1 (V.outEnd _)
        rw [(hend 1).2]
        exact congrArg V.outEnd (b.motion.last.apply_symm_apply _).symm
      have hs := (h₂ _ (hz.trans_lt hε₂) _).1.1 (hp ▸ hpre _)
      exact (congrArg W.colour (Subtype.ext (a2 := ⟨_, hp ▸ hpre _⟩) hp)).trans
        (((h₂ _ (hz.trans_lt hε₂) _).2.2 _ hs).trans (b.colour_eq i 1 hs))
  obtain ⟨M, j, -, hMj, hMb, hMc, -⟩ := exists_wallModel_of_band k (P := a.model) (P' := b.model)
    V β hβ hβi rim hrim hrimi hbd
    ⟨δ, hδ, fun u hu z r => ⟨fun i => hprod (.inl i) u hu z r, fun i => hprod (.inr i) u hu z r⟩⟩
    col hcol hcol'
  refine ⟨⟨m, fun s x => (hend s).1 x, fun s x => (hend s).2 x, M, ?_, fun i x => ?_,
    fun i x hx => ?_⟩⟩
  · rw [hlast]
    show (fun x => T (G.last x)) '' W.support = _
    rw [← Set.image_image T G.last, himg]
    ext y
    simp only [mem_range, mem_iUnion, hMb]
    exact ⟨fun ⟨x, hx⟩ => by obtain ⟨⟨i, x'⟩, rfl⟩ := hMj.surjective x; exact ⟨i, x', hx⟩,
      fun ⟨i, x', hx⟩ => ⟨_, hx⟩⟩
  · have hmF : ∀ r, m.last.symm (M.band i (x, r)) ∈ W.front ↔
        T.symm (β (j i x, r)) ∈ G.last '' W.front := fun r => by
      rw [hMb, hlast]
      show G.last.symm (T.symm (β (j i x, r))) ∈ W.front ↔ _
      rw [← G.last.injective.mem_set_image, G.last.apply_symm_apply]
    exact ⟨(hfront (j i x)).1.mono fun r hr => (hmF r).2 hr,
      (hfront (j i x)).2.mono fun r hr h' => hr ((hmF r).1 h')⟩
  · refine Eq.trans ?_ (hMc i x).symm
    exact congrArg W.colour (Subtype.ext (congrArg m.last.symm (hMb i x 0)))

omit [Preadditive C] [MonoidalPreadditive C] in
/-- **States exist**: every surface with tame circles has a smooth model. -/
theorem hasStates (θ : 𝟭 C ≅ 𝟭 C) : HasStates θ := fun X => nonempty_circleMarks X.pattern X.isTameOn

end FieldTheoryResults.RTDefect

end
