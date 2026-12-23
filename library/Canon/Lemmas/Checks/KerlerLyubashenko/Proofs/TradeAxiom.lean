/-
Axiom (f) and the trades of 1-handles for 2-handles.
-/
import Canon.Kirby.HandlebodyPresentation.Proofs.Factorizable
import Canon.Kirby.KerlerLyubashenko.Proofs.Invariance
import Canon.Lemmas.CategoryTheory.BPHopf.Transfer

/-!
# Axiom (f) is what makes Kerler–Lyubashenko functors invariant under trades

The integral form applied to the copairing of a handle and the integral element of the handle
differ by one trade of a 2-handle for a 1-handle, so they have the same front boundary and the same
signature.  A Kerler–Lyubashenko functor takes them to the two sides of axiom `(f)`.  So the axiom
holds for the integral and the cointegral of the functor exactly when the functor sees front
boundaries and signatures only, and exactly when it factors through cobordisms with signatures.

## Main results

* `Checks.KerlerLyubashenko.isFactorizingPair_iff_map_trade`: axiom `(f)` read on one trade.
* `Checks.KerlerLyubashenko.isFactorizingPair_iff_boundary_signature`: axiom `(f)` holds exactly
  when equal front boundaries and signatures give equal values.
* `Checks.KerlerLyubashenko.isFactorizingPair_iff_factors`: axiom `(f)` holds exactly when the
  functor factors through cobordisms with signatures.
-/

universe w v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace Checks.KerlerLyubashenko

open Kirby HandlebodyCat KirbyDiagram KirbyTangleCat

/-- The integral form on the first factor of the copairing of a handle and the integral element
differ by a trade, so they are one cobordism with signature. -/
theorem signedBoundary_map_trade :
    signedBoundaryFunctor.map (copairingHandle ≫ integralHandle ▷ one ≫ (λ_ one).hom) =
      signedBoundaryFunctor.map cointegralHandle := by
  rw [← bentHandle_meridianCircle, ← bentHandle_ring]
  have h : TradeEquiv (cup.comp ((meridianCircle 1).tensor (KirbyDiagram.id 1)))
      (cup.comp ((KirbyDiagram.ring 1).tensor (KirbyDiagram.id 1))) :=
    .comp_congr (.refl _) (.tensor_congr (.symm (.trade 1)) (.refl _))
  exact CategoryTheory.Quotient.sound tradeRel
    ((TradeRel.refl _).comp (TradeRel.comp h (TradeRel.refl _)))

/-- The integral form on the unit, a 2-handle on an unknot of framing zero, and the counit of the
integral element, where a 1-handle is left, are one cobordism with signature. -/
theorem signedBoundary_map_closed :
    signedBoundaryFunctor.map (unitHandle ≫ integralHandle) =
      signedBoundaryFunctor.map (cointegralHandle ≫ counitHandle) := by
  rw [signedBoundaryFunctor.map_comp cointegralHandle, ← signedBoundary_map_trade,
    ← signedBoundaryFunctor.map_comp, ← copairingHandle_counit_right]
  simp only [Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, ← unitors_equal, leftUnitor_naturality]

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] {J : HandlebodyCat ⥤ C} [J.Braided]
  {E : RibbonCategory.LyubashenkoEnd C} {l : E.obj ⟶ 𝟙_ C} {L : 𝟙_ C ⟶ E.obj}

open BPHopfObj.Transfer in
/-- Axiom `(f)` for the integral and the cointegral of a Kerler–Lyubashenko functor says that the
functor has equal values on the two sides of the trade on one handle. -/
theorem isFactorizingPair_iff_map_trade (hJ : IsKerlerLyubashenko J E l L) :
    E.IsFactorizingPair l L ↔
      J.map (copairingHandle ≫ integralHandle ▷ one ≫ (λ_ one).hom) = J.map cointegralHandle := by
  refine ⟨fun h => hJ.map_copairingHandle_integral h, fun h => ?_⟩
  obtain ⟨H, hH, -⟩ := exists_bpHopfObj_one_proved
  obtain ⟨-, -, -, e, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hJ
  obtain ⟨K, ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩, e', -, -, -, -, -, -, m₇, m₈, m₉⟩ :=
    BPHopfObj.exists_hasStructureMaps_of_iso J hH e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have s₇ : Sq J e' (unitIso J) H.integral K.integral := m₇
  have s₈ : Sq J (unitIso J) e' H.cointegral K.cointegral := by
    simp [Sq, unitIso, ← m₈]
  have s₉ : Sq J (unitIso J) (tensorIso' J e' e') H.copairing K.copairing := by
    simp [Sq, unitIso, tensorIso', ← m₉]
  have hf : K.copairing ≫ K.integral ▷ E.obj ≫ (λ_ E.obj).hom = K.cointegral := by
    rw [← HandleCalculus.copairing_eq_of_hasStructureMaps hH, ← hH.2.2.2.2.2.2.1,
      ← hH.2.2.2.2.2.2.2] at h
    refine (cancel_epi (unitIso J).hom).1 ?_
    rw [← s₈, ← h]
    exact Eq.symm (Sq.comp J s₉ (Sq.comp J (Sq.whiskerRight J s₇) (Sq.leftUnitor J)))
  have hr : K.ribbon = E.ribbon := Iso.ext k₆
  have hw := K.copairing_eq
  simp only [k₂, k₃, hr] at hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [k₂, k₃, k₇] using K.comul_integral
  · simpa only [k₁, k₄, k₈] using K.cointegral_mul
  · simpa only [k₇, k₈] using K.cointegral_integral
  · simpa only [k₅, k₈] using K.cointegral_antipode
  · simpa only [k₅, k₇] using K.antipode_integral
  · simpa only [hw, k₇, k₈, Category.assoc] using hf

/-- A Kerler–Lyubashenko functor takes the two closed sides of the trade to the integral of the unit
and to the counit of the cointegral. -/
theorem map_closed (hJ : IsKerlerLyubashenko J E l L) :
    ε J ≫ J.map (unitHandle ≫ integralHandle) ≫ η J = E.one ≫ l ∧
      ε J ≫ J.map (cointegralHandle ≫ counitHandle) ≫ η J = L ≫ E.counit := by
  obtain ⟨-, -, -, e, -, h₂, -, h₄, -, -, h₇, h₈⟩ := hJ
  constructor
  · rw [J.map_comp, Category.assoc, h₇, ← h₂]
    simp only [Category.assoc]
  · rw [J.map_comp, Category.assoc, h₄, ← h₈]
    simp only [Category.assoc]

end General

section Linear

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteTensorCategory k C] [Simple (𝟙_ C)] [BraidedCategory C] [RightRigidCategory C]
  [RibbonCategory C] {J : HandlebodyCat ⥤ C} [J.Braided]
  {E : RibbonCategory.LyubashenkoEnd C} {l : E.obj ⟶ 𝟙_ C} {L : 𝟙_ C ⟶ E.obj}

include k in
/-- Axiom `(f)` holds for the integral and the cointegral of a Kerler–Lyubashenko functor exactly
when the functor takes equal values on 2-handlebodies with the same front boundary and the same
signature. -/
theorem isFactorizingPair_iff_boundary_signature (hJ : IsKerlerLyubashenko J E l L) :
    E.IsFactorizingPair l L ↔ ∀ {X Y : HandlebodyCat} (W W' : X ⟶ Y),
      Kirby.boundaryFunctor.map W = Kirby.boundaryFunctor.map W' → signature W = signature W' →
        J.map W = J.map W' := by
  refine ⟨fun h X Y W W' hb hs => hJ.map_eq_of_boundary_of_signature k h hb hs, fun h => ?_⟩
  obtain ⟨hb, hs⟩ :=
    (signedBoundaryFunctor_map_eq_iff_boundarySignatureRel _ _).1 signedBoundary_map_trade
  exact (isFactorizingPair_iff_map_trade hJ).2 (h _ _ hb hs)

include k in
/-- Axiom `(f)` holds for the integral and the cointegral of a Kerler–Lyubashenko functor exactly
when the functor factors, up to isomorphism, through cobordisms with signatures. -/
theorem isFactorizingPair_iff_factors (hJ : IsKerlerLyubashenko J E l L) :
    E.IsFactorizingPair l L ↔
      ∃ J₃ : SignedCobordismCat ⥤ C, Nonempty (signedBoundaryFunctor ⋙ J₃ ≅ J) := by
  refine ⟨fun h => ?_, fun ⟨J₃, ⟨i⟩⟩ => (isFactorizingPair_iff_map_trade hJ).2 ?_⟩
  · obtain ⟨J₃, -, h, -⟩ := hJ.exists_factorisation k h
    exact ⟨J₃, ⟨eqToIso h⟩⟩
  · rw [← cancel_epi (i.hom.app _), ← i.hom.naturality, ← i.hom.naturality, Functor.comp_map,
      Functor.comp_map, signedBoundary_map_trade]

end Linear

end Checks.KerlerLyubashenko
