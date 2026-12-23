/-
Two handles standing on four discs of the bottom surface.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Discs
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Signs
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.TopHandle
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Standardise
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Slope

/-!
# Configurations of two handles

Two successive handles of index one which do not meet stand on four disjoint discs of the bottom
surface: the feet of the second are pushed down through the top of the first, and the belt of the
first is lifted through the top of the second.  Such configurations are classified by the
components in which the four centres lie: corresponding components give translations of the two
handles with one middle diffeomorphism, which carry the belts and the lifted circle along.

## Main definitions

* `BordismPresentation.Surgery.Standing`: two handles standing on four discs.
* `BordismPresentation.Surgery.IsConfiguration`: classes and circles which are represented so.

## Main results

* `BordismPresentation.Surgery.IsConfiguration.exists_translate`: the classification.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

variable {K L M K' L' M' : ClosedOrientedManifold 2}

/-- The four planes of a configuration. -/
def fourPlanes {X : Type*} (d D : Bool → EuclideanSpace ℝ (Fin 2) → X) :
    Bool × Bool → EuclideanSpace ℝ (Fin 2) → X :=
  fun p => bif p.1 then D p.2 else d p.2

/-- The handles `W₁` and `W₂` stand on the discs `d` and `D` of the bottom surface: the feet `F` of
the second lie over `D` in the top of the first, and they come from smooth feet by an
orientation-preserving homeomorphism; `a` and `b` are the belts and `a'` lies over `a` in the top
of the second. -/
structure Standing (W₁ : BordismB K L) (W₂ : BordismB L M)
    (d D : Bool → EuclideanSpace ℝ (Fin 2) → K.carrier)
    (F : Bool → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → L.carrier)
    (e₁ : K.carrier × I → W₁.carrier)
    (h₁ : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W₁.carrier)
    (e₂ : L.carrier × I → W₂.carrier)
    (h₂ : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W₂.carrier)
    (a : C(Circle, L.carrier)) (b a' : C(Circle, M.carrier)) : Prop where
  /-- The first handle. -/
  first : IsHandlePieces W₁ d e₁ h₁
  /-- The second handle. -/
  second : FeetParts W₂ F e₂ h₂
  /-- The second pair of discs is smooth. -/
  isLocalDiffeomorph : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (D i)
  /-- The four discs are embedded and disjoint. -/
  injective : Injective (uncurry (fourPlanes d D))
  /-- The feet of the second handle lie over the second pair. -/
  outEnd_feet : ∀ i z, W₁.outEnd (F i z) = e₁ (D i z, 1)
  /-- These feet come from smooth ones. -/
  origin : ∃ (d₂ : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier) (J : L.carrier ≃ₜ L.carrier),
    IsOneHandle W₂ d₂ ∧ L.orientation.HomeomorphPreserves L.orientation J ∧
      ∀ i (z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1), F i z = J (d₂ i z)
  /-- The first belt. -/
  belt₁ : ∀ u, W₁.outEnd (a u) = h₁ (⟨1 / 2, by norm_num, by norm_num⟩, discBoundary u)
  /-- The second belt. -/
  belt₂ : ∀ u, W₂.outEnd (b u) = h₂ (⟨1 / 2, by norm_num, by norm_num⟩, discBoundary u)
  /-- The lifted circle. -/
  lift : ∀ u, W₂.outEnd (a' u) = e₂ (a u, 1)

/-- The classes `x`, `y` with the circles `a`, `b`, `a'` are represented by two handles standing on
four discs with centres in the components of the given points, the first pair under the first
handle. -/
def IsConfiguration (x : K ⟶ L) (y : L ⟶ M) (a : C(Circle, L.carrier))
    (b a' : C(Circle, M.carrier)) (pts : Bool × Bool → K.carrier) : Prop :=
  ∃ (W₁ : BordismB K L) (W₂ : BordismB L M) (d D : Bool → EuclideanSpace ℝ (Fin 2) → K.carrier)
    (F : Bool → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → L.carrier)
    (e₁ : K.carrier × I → W₁.carrier)
    (h₁ : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W₁.carrier)
    (e₂ : L.carrier × I → W₂.carrier)
    (h₂ : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W₂.carrier)
    (a₀ : C(Circle, L.carrier)) (b₀ a₀' : C(Circle, M.carrier)),
    x = Hom.mk W₁ ∧ y = Hom.mk W₂ ∧ Standing W₁ W₂ d D F e₁ h₁ e₂ h₂ a₀ b₀ a₀' ∧
      SameCircle a a₀ ∧ SameCircle b b₀ ∧ SameCircle a' a₀' ∧
      ∀ p, fourPlanes d D p 0 ∈ connectedComponent (pts p)

/-- An isometric reparametrisation of the closed disc by a linear map. -/
def discHomeomorph (R : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hR : ∀ v, ‖R v‖ = ‖v‖) :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  R.toHomeomorph.subtype fun v => by simp [hR]

/-- The identity or the reflection keeps the norm. -/
theorem norm_apply_of_refl_or_reflect
    {R : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hR : R = ContinuousLinearEquiv.refl ℝ _ ∨ R = Canon.Cone.reflectPlane)
    (v : EuclideanSpace ℝ (Fin 2)) : ‖R v‖ = ‖v‖ := by
  rcases hR with rfl | rfl
  exacts [rfl, norm_reflectPlane v]

/-- A circle carried by an embedding onto the same circle read through a reflection of the disc is
the same circle. -/
theorem sameCircle_of_apply_eq {X : Type*} [TopologicalSpace X]
    {R : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hR : R = ContinuousLinearEquiv.refl ℝ _ ∨ R = Canon.Cone.reflectPlane)
    {γ γ' : C(Circle, X)}
    (h : ∀ u v, discHomeomorph R (norm_apply_of_refl_or_reflect hR) (discBoundary u) =
      discBoundary v → γ u = γ' v) : SameCircle γ γ' := by
  rcases hR with rfl | rfl
  · obtain rfl : γ = γ' := ContinuousMap.ext fun u => h u u (Subtype.ext rfl)
    exact SameCircle.refl γ
  · obtain rfl : γ = γ'.comp (Homeomorph.inv Circle : C(Circle, Circle)) :=
      ContinuousMap.ext fun u => h u u⁻¹ (Subtype.ext (IsBeltAt.reflectPlane_discBoundary u))
    exact .inr (.refl _)

/-- A circle moved by isotopic maps. -/
theorem sameCircle_of_areIsotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : X ≃ₜ Y} (h : Canon.AreIsotopic f g) (γ : C(Circle, X)) :
    SameCircle ((g : C(X, Y)).comp γ) ((f : C(X, Y)).comp γ) := by
  have hfg : (f : C(X, Y)).Homotopic (g : C(X, Y)) := by
    simpa using h.homotopic_comp (ContinuousMap.id Y)
  exact .inl (hfg.symm.comp (.refl γ))

/-- A homeomorphism isotopic to an orientation-preserving diffeomorphism preserves orientation. -/
theorem homeomorphPreserves_of_areIsotopic {θ : L.carrier ≃ₜ L'.carrier}
    {g : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier} (hg : L.orientation.Preserves L'.orientation g)
    (h : Canon.AreIsotopic θ g.toHomeomorph) :
    L.orientation.HomeomorphPreserves L'.orientation θ := by
  obtain ⟨Q, hQ, hQ0, hQ1⟩ := exists_family_of_areIsotopic h
  let P : I → L'.carrier ≃ₜ L'.carrier := fun t => g.toHomeomorph.symm.trans (Q (σ t))
  have hP : Continuous fun p : I × L'.carrier => P p.1 p.2 :=
    hQ.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (g.toHomeomorph.symm.continuous.comp continuous_snd))
  have hP0 : P 0 = 1 := by
    ext y
    simp [P, hQ1]
  have h1 := Surface.homeomorphPreserves_of_isotopy (o := L'.orientation) hP hP0
    (fun _ _ _ => BoundarylessManifold.isInteriorPoint) 1
  have hgp : L.orientation.HomeomorphPreserves L'.orientation g.toHomeomorph :=
    (ModularFunctor.preserves_iff_homeomorphPreserves g).1 hg
  have h2 := hgp.trans_of_isInteriorPoint h1 fun _ _ => BoundarylessManifold.isInteriorPoint
  rwa [show g.toHomeomorph.trans (P 1) = θ by ext x; simp [P, hQ0]] at h2

/-- **Configurations are classified by components.**  When the four centres of two configurations
lie in components which correspond under an orientation-preserving diffeomorphism, the handles
are translates of one another by diffeomorphisms `f₀`, `g₁`, `g₂` of the three surfaces, which
carry the belts and the lifted circle to those of the other. -/
theorem IsConfiguration.exists_translate {x : K ⟶ L} {y : L ⟶ M} {a : C(Circle, L.carrier)}
    {b a' : C(Circle, M.carrier)} {pts : Bool × Bool → K.carrier} {x' : K' ⟶ L'} {y' : L' ⟶ M'}
    {c : C(Circle, L'.carrier)} {d' c' : C(Circle, M'.carrier)}
    {pts' : Bool × Bool → K'.carrier} (hc : IsConfiguration x y a b a' pts)
    (hc' : IsConfiguration x' y' c d' c' pts') (f : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K'.carrier)
    (hf : K.orientation.Preserves K'.orientation f)
    (hpts : ∀ p, pts' p ∈ connectedComponent (f (pts p))) :
    ∃ (f₀ : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K'.carrier)
      (hf₀ : K.orientation.Preserves K'.orientation f₀)
      (g₁ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier)
      (hg₁ : L.orientation.Preserves L'.orientation g₁)
      (g₂ : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier)
      (hg₂ : M.orientation.Preserves M'.orientation g₂),
      (∀ z, f₀ z ∈ connectedComponent (f z)) ∧
      x ≫ (Hom.ofDiffeo g₁ hg₁ : L ⟶ L') = (Hom.ofDiffeo f₀ hf₀ : K ⟶ K') ≫ x' ∧
      y ≫ (Hom.ofDiffeo g₂ hg₂ : M ⟶ M') = (Hom.ofDiffeo g₁ hg₁ : L ⟶ L') ≫ y' ∧
      SameCircle ((g₁.toHomeomorph : C(L.carrier, L'.carrier)).comp a) c ∧
      SameCircle ((g₂.toHomeomorph : C(M.carrier, M'.carrier)).comp b) d' ∧
      SameCircle ((g₂.toHomeomorph : C(M.carrier, M'.carrier)).comp a') c' := by
  obtain ⟨W₁, W₂, d, D, F, e₁, h₁, e₂, h₂, a₀, b₀, a₀', rfl, rfl, S, ha, hb, ha', hd⟩ := hc
  obtain ⟨V₁, V₂, δ, Δ, G, u₁, k₁, u₂, k₂, c₀, d₀, c₀', rfl, rfl, T, hc, hd', hc', hδ⟩ := hc'
  -- the four discs
  have hl : ∀ {X : ClosedOrientedManifold 2} {d D : Bool → EuclideanSpace ℝ (Fin 2) → X.carrier},
      IsDiscPair d → (∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (D i)) →
      ∀ p, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (fourPlanes d D p) := by
    rintro X d D hd hD ⟨_ | _, i⟩
    exacts [hd.isLocalDiffeomorph i, hD i]
  obtain ⟨f₀, R, hf₀, hf₀c, hR, hf₀R⟩ := exists_diffeomorph_eqOn_discs_reflect
    (hl S.first.disc S.isLocalDiffeomorph) S.injective (hl T.first.disc T.isLocalDiffeomorph)
    T.injective f hf fun p => by
      have h1 : f (fourPlanes d D p 0) ∈ connectedComponent (f (pts p)) :=
        f.toHomeomorph.continuous.image_connectedComponent_subset (pts p) ⟨_, hd p, rfl⟩
      rw [← connectedComponent_eq h1, connectedComponent_eq (hpts p)]
      exact hδ p
  have hRn : ∀ p v, ‖R p v‖ = ‖v‖ := fun p => norm_apply_of_refl_or_reflect (hR p)
  have hf₀p : K.orientation.HomeomorphPreserves K'.orientation f₀.toHomeomorph :=
    (ModularFunctor.preserves_iff_homeomorphPreserves f₀).1 hf₀
  have hR1 : R (false, true) = R (false, false) :=
    reflect_eq_of_homeomorphPreserves S.first.isOneHandle T.first.isOneHandle hf₀p
      (R := fun i => R (false, i)) (fun i => hR _) fun i v hv => hf₀R (false, i) v hv
  let r : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    discHomeomorph (R (false, false)) (hRn _)
  -- the first handles
  obtain ⟨Θ₁, hΘin, hΘe, hΘh⟩ := S.first.feetParts.exists_homeomorph
    (T.first.feetParts.reparam r) f₀.toHomeomorph fun i z => by
      have h := hf₀R (false, i) z z.2
      cases i
      · exact h.symm
      · exact (congrArg (fun A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) =>
          δ true (A z)) hR1).symm.trans h.symm
  obtain ⟨θ₁, hθ₁, hθ₁g⟩ := exists_comm_of_homeomorph Θ₁ hΘin
    S.first.feetParts.exists_inEnd_mem_connectedComponent hf₀
    ⟨Homeomorph.refl I |>.prodCongr f₀.toHomeomorph, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨g₁, hg₁i⟩ := Canon.exists_diffeomorph_areIsotopic θ₁
  obtain ⟨hg₁, heq₁⟩ := hθ₁g g₁ hg₁i
  -- the feet of the second handles
  have hinj : Injective V₁.outEnd := injective_outEnd V₁
  have hfeet : ∀ i (z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      θ₁ (F i z) = G i (discHomeomorph (R (true, i)) (hRn _) z) := fun i z => hinj <| by
    rw [← hθ₁, S.outEnd_feet, hΘe, T.outEnd_feet]
    exact congrArg (fun w => u₁ (w, 1)) (hf₀R (true, i) z z.2)
  obtain ⟨d₂, J, hW₂, hJ, hFJ⟩ := S.origin
  obtain ⟨δ₂, J', hV₂, hJ', hGJ⟩ := T.origin
  have hR2 : R (true, true) = R (true, false) :=
    reflect_eq_of_homeomorphPreserves hW₂ hV₂ (P := (J.trans θ₁).trans J'.symm)
      ((hJ.trans_of_isInteriorPoint (homeomorphPreserves_of_areIsotopic hg₁ hg₁i)
        fun _ _ => BoundarylessManifold.isInteriorPoint).trans_of_isInteriorPoint
          (hJ'.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint)
          fun _ _ => BoundarylessManifold.isInteriorPoint)
      (R := fun i => R (true, i)) (fun i => hR _) fun i v hv => by
        show J'.symm (θ₁ (J (d₂ i v))) = _
        rw [← hFJ i ⟨v, hv⟩, hfeet, hGJ, Homeomorph.symm_apply_apply]
        rfl
  let s : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    discHomeomorph (R (true, false)) (hRn _)
  obtain ⟨Θ₂, hΘin₂, hΘe₂, hΘh₂⟩ := S.second.exists_homeomorph (T.second.reparam s) θ₁
    fun i z => by
      rw [hfeet]
      cases i
      · rfl
      · exact congrArg (G true) (Subtype.ext (congrArg (fun A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ]
          EuclideanSpace ℝ (Fin 2) => A z) hR2).symm)
  obtain ⟨θ₂, hθ₂, hθ₂g⟩ := exists_comm_of_homeomorph Θ₂ hΘin₂
    S.second.exists_inEnd_mem_connectedComponent hg₁ hg₁i
  obtain ⟨g₂, hg₂i⟩ := Canon.exists_diffeomorph_areIsotopic θ₂
  obtain ⟨hg₂, heq₂⟩ := hθ₂g g₂ hg₂i
  -- the circles
  have key₁ : ∀ w v, r (discBoundary w) = discBoundary v → θ₁ (a₀ w) = c₀ v := fun w v hwv =>
    hinj <| by rw [← hθ₁, S.belt₁, hΘh, T.belt₁, ← hwv]
  have key₂ : ∀ w v, s (discBoundary w) = discBoundary v → θ₂ (b₀ w) = d₀ v := fun w v hwv =>
    injective_outEnd V₂ <| by rw [← hθ₂, S.belt₂, hΘh₂, T.belt₂, ← hwv]
  refine ⟨f₀, hf₀, g₁, hg₁, g₂, hg₂, hf₀c, heq₁, heq₂, ?_, ?_, ?_⟩
  · exact ((ha.map _).trans (sameCircle_of_areIsotopic hg₁i a₀)).trans
      ((sameCircle_of_apply_eq (hR (false, false))
        (γ := (θ₁ : C(L.carrier, L'.carrier)).comp a₀) key₁).trans hc.symm)
  · exact ((hb.map _).trans (sameCircle_of_areIsotopic hg₂i b₀)).trans
      ((sameCircle_of_apply_eq (hR (true, false))
        (γ := (θ₂ : C(M.carrier, M'.carrier)).comp b₀) key₂).trans hd'.symm)
  · refine ((ha'.map _).trans (sameCircle_of_areIsotopic hg₂i a₀')).trans
      ((sameCircle_of_apply_eq (hR (false, false))
        (γ := (θ₂ : C(M.carrier, M'.carrier)).comp a₀') fun w v hwv => ?_).trans hc'.symm)
    refine injective_outEnd V₂ ?_
    show V₂.outEnd (θ₂ (a₀' w)) = _
    rw [← hθ₂, S.lift, hΘe₂, T.lift]
    exact congrArg (fun q => u₂ (q, 1)) (key₁ w v hwv)

end BordismPresentation.Surgery
