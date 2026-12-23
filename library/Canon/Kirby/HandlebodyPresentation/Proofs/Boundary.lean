/-
The algebraic form of front boundary equivalence of 2-handlebodies.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.Anomaly
import Canon.Lemmas.Kirby.Handlebody.TradeFactor

/-!
# Front boundary equivalence in algebraic form

A trade says that the integral form on the first factor of the copairing is the integral element,
a blow-up that the integral form is one on the image of the unit under the ribbon morphism.  The
trade around one strand gives the others, and with it one blow-up gives the other.

## Main results

* `HandleCalculus.boundaryRel_trade`, `HandleCalculus.boundaryRel_blowUp`: the two identities hold
  up to front boundary equivalence.
* `HandleCalculus.map_eq_of_boundaryRel`: a monoidal functor with the two identities takes front
  boundary equivalent 2-handlebodies to one morphism.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace HandleCalculus

open Kirby

open HandlebodyCat KirbyDiagram KirbyTangleCat ActionAlgebra

attribute [local instance] strandPairing

/-- A separate unknot of framing `1` or `-1` is the integral form on the twisted unit. -/
theorem ofDiagram_framedUnknot (b : Bool) :
    ofDiagram (g := 0) (h := 0) (framedUnknot b) =
      unitHandle ≫ ribbonHandleSigned b ≫ integralHandle := by
  obtain ⟨_, _, e, -⟩ := represents_framedUnknot b
  refine hom_ext (Eq.trans ?_ e.symm)
  show 𝟙 _ ≫ homMk (framedUnknot b) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]
  exact Category.assoc cupOne (bundleTwist b strand ▷ strand) capOne

/-- The empty diagram is the identity. -/
theorem ofDiagram_id_zero :
    ofDiagram (g := 0) (h := 0) (KirbyDiagram.id 0) = 𝟙 (𝟙_ HandlebodyCat) :=
  hom_ext ((Category.id_comp _).trans (Category.comp_id _))

/-- A morphism beside the identity of the unit on its left is itself. -/
theorem id_tensorMor (U : (HandlebodyCat.mk 0) ⟶ ⟨0⟩) :
    tensorMor (𝟙 (HandlebodyCat.mk 0)) U = U :=
  hom_ext (by
    have h := idClass_zero_pairsTensor (tangle U)
    simp only [eqToHom_refl] at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _)))

/-- Front boundary equivalent diagrams give front boundary equivalent 2-handlebodies. -/
theorem boundaryRel_ofDiagram {g h : ℕ} {D E : KirbyDiagram (2 * g) (2 * h)}
    (hDE : FrontBoundaryEquiv D E) : boundaryRel (ofDiagram D) (ofDiagram E) :=
  (FrontBoundaryRel.refl _).comp (FrontBoundaryRel.comp hDE (FrontBoundaryRel.refl _))

/-- Up to front boundary equivalence the integral form on the first factor of the copairing is the
integral element. -/
theorem boundaryRel_trade :
    boundaryRel (copairingHandle ≫ integralHandle ▷ one ≫ (λ_ one).hom) cointegralHandle := by
  rw [← bentHandle_meridianCircle, ← bentHandle_ring]
  have h : FrontBoundaryEquiv (cup.comp ((meridianCircle 1).tensor (KirbyDiagram.id 1)))
      (cup.comp ((KirbyDiagram.ring 1).tensor (KirbyDiagram.id 1))) :=
    .comp_congr (.deformation (.refl _)) (.tensor_congr (.symm (.trade 1)) (.deformation (.refl _)))
  exact boundaryRel_ofDiagram (g := 0) (h := 1) h

/-- Up to front boundary equivalence the integral form is one on the image of the unit under the
ribbon morphism. -/
theorem boundaryRel_blowUp :
    boundaryRel (unitHandle ≫ ribbonHandleSigned true ≫ integralHandle)
      (𝟙 (𝟙_ HandlebodyCat)) := by
  rw [← ofDiagram_framedUnknot, ← ofDiagram_id_zero]
  exact boundaryRel_ofDiagram (g := 0) (h := 0) (.blowUp true)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (J : HandlebodyCat ⥤ C) [J.Monoidal]

/-- **A monoidal functor with the two identities** takes front boundary equivalent 2-handlebodies to
one morphism. -/
theorem map_eq_of_boundaryRel
    (hf : J.map (copairingHandle ≫ integralHandle ▷ one ≫ (λ_ one).hom) = J.map cointegralHandle)
    (hn : J.map (unitHandle ≫ ribbonHandleSigned true ≫ integralHandle) =
      J.map (𝟙 (𝟙_ HandlebodyCat)))
    {X Y : HandlebodyCat} {W W' : X ⟶ Y} (h : boundaryRel W W') : J.map W = J.map W' := by
  have hdef : ∀ {g h : ℕ} {D E : KirbyDiagram (2 * g) (2 * h)}, TwoDeformation D E →
      J.map (ofDiagram D) = J.map (ofDiagram E) := fun h =>
    congrArg J.map (hom_ext (congrArg (fun t => idClass _ ≫ t ≫ idClass _) (homMk_sound h)))
  have htrade : ∀ (n : ℕ) {g h : ℕ} (T : Context n n (2 * g) (2 * h)),
      J.map (ofDiagram (T.fill (KirbyDiagram.ring n))) =
        J.map (ofDiagram (T.fill (meridianCircle n))) := by
    intro n g h T
    obtain ⟨V, h₁, h₂⟩ := exists_ofDiagram_fill_trade n T
    rw [h₁, h₂]
    simp only [J.map_comp, Functor.Monoidal.map_whiskerLeft]
    rw [← hf]
    simp only [J.map_comp]
  have htensor : ∀ {X Y X' Y' : HandlebodyCat} (V : X ⟶ Y) {U U' : X' ⟶ Y'},
      J.map U = J.map U' → J.map (V ⊗ₘ U) = J.map (V ⊗ₘ U') := fun V U U' e => by
    rw [Functor.Monoidal.map_tensor, Functor.Monoidal.map_tensor, e]
  have hright : ∀ {X Y : HandlebodyCat} (V : X ⟶ Y) (U : (HandlebodyCat.mk 0) ⟶ ⟨0⟩),
      J.map U = J.map (𝟙 (𝟙_ HandlebodyCat)) → J.map (tensorMor V U) = J.map V := fun V U e => by
    refine (htensor V e).trans (congrArg J.map (hom_ext ?_))
    exact pairsTensor_idClass_zero (tangle V)
  have hunknot : ∀ p : Bool,
      J.map (ofDiagram (g := 0) (h := 0) (framedUnknot p)) = J.map (𝟙 (𝟙_ HandlebodyCat)) := by
    have ht : J.map (ofDiagram (g := 0) (h := 0) (framedUnknot true)) =
        J.map (𝟙 (𝟙_ HandlebodyCat)) := by rw [ofDiagram_framedUnknot, hn]
    intro p
    cases p
    swap
    · exact ht
    obtain ⟨n, P, h₁, h₂⟩ := exists_trade_framedUnknots
    have e : J.map (ofDiagram (g := 0) (h := 0) ((framedUnknot true).tensor (framedUnknot false))) =
        J.map (𝟙 (𝟙_ HandlebodyCat)) := by
      rw [hdef (g := 0) (h := 0) h₁, ← htrade n (g := 0) (h := 0) P, hdef (g := 0) (h := 0) h₂,
        ofDiagram_id_zero]
    rw [ofDiagram_tensor_closed (g := 0) (h := 0)] at e
    refine Eq.trans ?_ e
    refine (congrArg J.map (id_tensorMor _)).symm.trans ?_
    change J.map (_ ⊗ₘ _) = J.map (_ ⊗ₘ _)
    rw [Functor.Monoidal.map_tensor, Functor.Monoidal.map_tensor]
    erw [ht]
    rfl
  have hblow : ∀ p {g h : ℕ} (T : Context 0 0 (2 * g) (2 * h)),
      J.map (ofDiagram (T.fill (framedUnknot p))) =
        J.map (ofDiagram (T.fill (KirbyDiagram.id 0))) := fun p g h T => by
    rw [hdef (Quotient.exact (T.homMk_fill_closed (framedUnknot p))), ofDiagram_tensor_closed]
    exact hright _ _ (hunknot p)
  suffices main : ∀ {a b : ℕ} {f f' : KirbyDiagram a b}, FrontBoundaryEquiv f f' →
      ∀ {g h : ℕ} (T : Context a b (2 * g) (2 * h)),
        J.map (ofDiagram (T.fill f)) = J.map (ofDiagram (T.fill f')) by
    obtain ⟨D, hD⟩ := homMk_surjective (tangle W)
    obtain ⟨D', hD'⟩ := homMk_surjective (tangle W')
    rw [boundaryRel, ← hD, ← hD'] at h
    have hV : ∀ (V : X ⟶ Y) (E : KirbyDiagram (2 * X.genus) (2 * Y.genus)),
        homMk E = tangle V → ofDiagram E = V := fun V E hE => hom_ext (by
      change idClass _ ≫ homMk E ≫ idClass _ = _
      rw [hE, tangle_comp_idClass, idClass_comp_tangle])
    have e := main ((frontBoundaryRel_homMk D D').1 h) (g := X.genus) (h := Y.genus) Context.hole
    simp only [Context.fill, hV W D hD, hV W' D' hD'] at e
    exact e
  intro a b f f' hff
  induction hff with
  | deformation h => exact fun T => hdef (T.fill_deformation h)
  | symm _ ih => exact fun T => (ih T).symm
  | trans _ _ ih ih' => exact fun T => (ih T).trans (ih' T)
  | @comp_congr a b c f f' g g' _ _ ih ih' =>
    intro k l T
    have h₁ := ih (T.trans (.compAbove .hole g))
    have h₂ := ih' (T.trans (.compBelow f' .hole))
    simp only [Context.fill_trans, Context.fill] at h₁ h₂
    exact h₁.trans h₂
  | @tensor_congr a b c d f f' g g' _ _ ih ih' =>
    intro k l T
    have h₁ := ih (T.trans (.tensorRight .hole g))
    have h₂ := ih' (T.trans (.tensorLeft f' .hole))
    simp only [Context.fill_trans, Context.fill] at h₁ h₂
    exact h₁.trans h₂
  | trade n => exact fun T => htrade n T
  | blowUp p => exact fun T => hblow p T

end HandleCalculus
