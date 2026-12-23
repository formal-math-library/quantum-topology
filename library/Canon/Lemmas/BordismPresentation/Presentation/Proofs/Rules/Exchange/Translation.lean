/-
Translations of handles of index one from corresponding components, and translated sides.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Linking

/-!
# Translations between sides

Two handles of index one whose feet lie on components which correspond under a diffeomorphism of
the incoming surfaces are translates by one with the same map of components.  The second handles
of two sides of one composite are translates by a middle diffeomorphism; when it carries the first
belt to the first belt the sides differ by a diffeomorphism of the incoming surface which keeps
the composite and so every component which is not a sphere.

## Main definitions

* `BordismPresentation.Surgery.Side.IsAdmissible`: sides with a known opposite side.

## Main results

* `BordismPresentation.Surgery.IsBelt.exists_isTranslate_bottom`: translation from the feet.
* `BordismPresentation.Surgery.Side.exists_middle`: the middle diffeomorphism.
* `BordismPresentation.Surgery.Side.exists_lift`: its lift.
* `BordismPresentation.Surgery.Side.mem_connectedComponent_of_comp_eq`: kept components.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

universe w v u

variable {K L M L' M' : ClosedOrientedManifold 2} {x : L ⟶ M} {x' : L' ⟶ M'}
  {γ : C(Circle, M.carrier)} {γ' : C(Circle, M'.carrier)}

/-- A handle stands on the centres of its feet. -/
theorem IsBelt.exists_feet_standsOn (hx : IsBelt x γ) :
    ∃ (W : BordismB L M) (d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier)
      (e : L.carrier × I → W.carrier)
      (h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier),
      x = Hom.mk W ∧ IsHandlePieces W d e h ∧
        (∀ u, W.outEnd (γ u) = h (⟨1 / 2, by norm_num, by norm_num⟩, discBoundary u)) ∧
        StandsOn x γ fun i => d i 0 := by
  obtain ⟨W, d, e, h, rfl, H, hγ, hd, hfib⟩ := hx.exists_feet
  refine ⟨W, d, e, h, rfl, H, hγ, fun z => ⟨fun hz => ?_, fun ⟨i, hi⟩ =>
    (hd i).congr hi mem_connectedComponent⟩⟩
  by_cases hne : d false 0 ∈ connectedComponent z
  · exact ⟨false, mem_connectedComponent_symm hne⟩
  · obtain ⟨i, hi, -⟩ := hfib hz (hd false) hne
    exact ⟨i, mem_connectedComponent_symm hi⟩

/-- **Translation from the feet.**  Two handles of index one are translates by a diffeomorphism
with the component map of a given one which carries the feet to the feet. -/
theorem IsBelt.exists_isTranslate_bottom (hx : IsBelt x γ) (hx' : IsBelt x' γ')
    (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier) (hf : L.orientation.Preserves L'.orientation f)
    (hlink : ∀ z, Linked x z (γ 1) ↔ Linked x' (f z) (γ' 1)) :
    ∃ f' hf' g hg, (Piece.one γ hx).IsTranslate f' hf' g hg (Piece.one γ' hx') ∧
      ∀ z, f' z ∈ connectedComponent (f z) := by
  obtain ⟨W, d, e, h, rfl, H, hγ, hst₀⟩ := hx.exists_feet_standsOn
  obtain ⟨W', d', e', h', rfl, H', hγ', hst⟩ := hx'.exists_feet_standsOn
  -- the order of the feet
  obtain ⟨δ, k, T, hγT, hδ⟩ : ∃ δ k, IsHandlePieces W' δ e' k ∧
      (∀ u, W'.outEnd (γ' u) = k (⟨1 / 2, by norm_num, by norm_num⟩, discBoundary u)) ∧
      ∀ i, δ i 0 ∈ connectedComponent (f (d i 0)) := by
    rcases forall_mem_or_forall_mem_not (p := fun i => d' i 0) (q := fun i => f (d i 0))
      (fun i => (hst _).1 ((hlink _).1 (hst₀.linked i))) (fun j => by
        obtain ⟨i, hi⟩ := (hst₀ (f.symm (d' j 0))).1
          ((hlink _).2 (by rw [f.apply_symm_apply]; exact hst.linked j))
        have := (apply_mem_connectedComponent f.toHomeomorph (x := d i 0)
          (y := f.symm (d' j 0))).2 hi
        exact ⟨i, mem_connectedComponent_symm (by simpa using this)⟩) with hh | hh
    · exact ⟨d', h', H', hγ', fun i => mem_connectedComponent_symm (hh i)⟩
    · refine ⟨_, _, H'.swap, fun u => ?_, fun i => mem_connectedComponent_symm (hh i)⟩
      rw [hγ']
      exact congrArg h' (Prod.ext (Subtype.ext (by norm_num [unitInterval.coe_symm_eq])) rfl)
  obtain ⟨f₀, R, hf₀, hf₀c, hR, hf₀R⟩ := exists_diffeomorph_eqOn_discs_reflect
    H.disc.isLocalDiffeomorph H.disc.injective T.disc.isLocalDiffeomorph T.disc.injective f hf hδ
  have hR1 : R true = R false := reflect_eq_of_homeomorphPreserves H.isOneHandle T.isOneHandle
    ((ModularFunctor.preserves_iff_homeomorphPreserves f₀).1 hf₀) hR hf₀R
  let r : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    discHomeomorph (R false) (norm_apply_of_refl_or_reflect (hR _))
  obtain ⟨Θ, hΘin, -, hΘh⟩ := H.feetParts.exists_homeomorph (T.feetParts.reparam r)
    f₀.toHomeomorph fun i v => by
      have h := hf₀R i v v.2
      cases i
      · exact h.symm
      · exact (congrArg (fun A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) =>
          δ true (A v)) hR1).symm.trans h.symm
  obtain ⟨θ, hθ, hθg⟩ := exists_comm_of_homeomorph Θ hΘin
    H.feetParts.exists_inEnd_mem_connectedComponent hf₀
    ⟨Homeomorph.refl I |>.prodCongr f₀.toHomeomorph, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨g, hgi⟩ := Canon.exists_diffeomorph_areIsotopic θ
  obtain ⟨hg, heq⟩ := hθg g hgi
  refine ⟨f₀, hf₀, g, hg, ⟨heq, rfl, .none, .some ?_⟩, hf₀c⟩
  refine (sameCircle_of_areIsotopic hgi γ).trans
    (sameCircle_of_apply_eq (hR false) (γ := (θ : C(M.carrier, M'.carrier)).comp γ) fun w v hwv =>
      injective_outEnd W' ?_)
  show W'.outEnd (θ (γ w)) = _
  rw [← hθ, hγ, hΘh, hγT, ← hwv]

namespace Side

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  {X : K ⟶ M} {a b : C(Circle, M.carrier)}

/-- A side is admissible unless its second belt is null-homotopic, its first is not and the first
handle joins two components. -/
def IsAdmissible (Q : Side X a b) : Prop :=
  ¬a.Nullhomotopic ∨ Q.belt₁.Nullhomotopic ∨
    ∀ z z', Linked Q.fst z (Q.belt₁ 1) → Linked Q.fst z' (Q.belt₁ 1) → z' ∈ connectedComponent z

/-- The composite of a side ascends. -/
theorem isAscending (Q : Side X a b) {W : BordismB K M} (e : X = Hom.mk W) :
    Handle.IsAscending W :=
  isAscending_comp (fun _ e' => Q.isBelt_fst.isAscending e')
    (fun _ e' => Q.isBelt_snd.isAscending e') (Q.comp_eq.trans e)

/-- **Kept components.**  A diffeomorphism which keeps the composite of a side keeps every
component which is not a sphere. -/
theorem mem_connectedComponent_of_comp_eq (Q : Side X a b)
    {f : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier} {hf : K.orientation.Preserves K.orientation f}
    (h : (Hom.ofDiffeo f hf : K ⟶ K) ≫ X = X) {z : K.carrier}
    (hz : ¬Surface.IsOfType (connectedComponent z) 0 0 0) : f z ∈ connectedComponent z := by
  by_contra hne
  obtain ⟨W, e⟩ := Hom.exists_rep X
  subst e
  exact hz ((actsThroughTracks_of_comp_eq (Q.isAscending rfl) h).isOfType_zero hne)

/-- **The middle diffeomorphism** of two sides with one composite and circles. -/
theorem exists_middle (Q Q' : Side X a b) :
    ∃ (k : Q.middle.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Q'.middle.carrier)
      (hk : Q.middle.orientation.Preserves Q'.middle.orientation k),
      (Piece.one Q.belt₂ Q.isBelt_snd).IsTranslate k hk (Diffeomorph.refl (𝓡 2) M.carrier ∞)
        (preserves_refl M) (.one Q'.belt₂ Q'.isBelt_snd) ∧
      Carried Q'.snd (some ((k.toHomeomorph : C(Q.middle.carrier, Q'.middle.carrier)).comp Q.belt₁))
        (some b) := by
  obtain ⟨k, hk, h⟩ := exists_isTranslate_one_of_sameCircle Q.isBelt_snd Q'.isBelt_snd
    (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M)
    (Q.sameCircle.symm.trans Q'.sameCircle)
  exact ⟨k, hk, h, Q.carried.translate h.comm⟩

/-- **The first belts correspond, or both are null-homotopic.** -/
theorem sameCircle_or_nullhomotopic (Q' : Side X a b) {c : C(Circle, Q'.middle.carrier)}
    (h : Carried Q'.snd (some c) (some b)) :
    SameCircle c Q'.belt₁ ∨ (c.Nullhomotopic ∧ Q'.belt₁.Nullhomotopic) :=
  sameCircle_or_nullhomotopic_of_carried (fun _ e => Q'.isBelt_snd.isAscending e) h Q'.carried

/-- **The lift** of a middle diffeomorphism which carries the first belt to the first belt. -/
theorem exists_lift (S : StandardPieces D Z) (Q Q' : Side X a b)
    {k : Q.middle.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Q'.middle.carrier}
    {hk : Q.middle.orientation.Preserves Q'.middle.orientation k}
    (h : (Piece.one Q.belt₂ Q.isBelt_snd).IsTranslate k hk (Diffeomorph.refl (𝓡 2) M.carrier ∞)
      (preserves_refl M) (.one Q'.belt₂ Q'.isBelt_snd))
    (hc : SameCircle ((k.toHomeomorph : C(Q.middle.carrier, Q'.middle.carrier)).comp Q.belt₁)
      Q'.belt₁) :
    ∃ (f : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier) (hf : K.orientation.Preserves K.orientation f),
      (Hom.ofDiffeo f hf : K ⟶ K) ≫ X = X ∧
      (∀ z w, Linked Q.fst z w ↔ Linked Q'.fst (f z) (k w)) ∧
      Q.value S = S.mapOf _ (diffeoClasses.ofDiffeo f hf) ≫ Q'.value S := by
  obtain ⟨f, hf, h₁⟩ := exists_isTranslate_one_of_sameCircle Q.isBelt_fst Q'.isBelt_fst k hk hc
  have hid : (Hom.ofDiffeo (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M) : M ⟶ M) =
      𝟙 M := Hom.ofDiffeo_refl _
  refine ⟨f, hf, ?_, fun z w => (linked_iff_of_comm h₁.comm z w).symm, ?_⟩
  · have e := Q.comp_eq_of_translate Q' h₁.comm h.comm
    rw [hid, Category.comp_id] at e
    exact e.symm
  · have e := value_comp_mapOf S Q Q' h₁ h
    rwa [S.mapOf_ofDiffeo_eq_id hid, Category.comp_id] at e

end Side

end BordismPresentation.Surgery
