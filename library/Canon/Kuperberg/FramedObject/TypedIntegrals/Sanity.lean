/-
Tests for systems of integrals of any type.
-/
import Canon.Kuperberg.FramedObject.TypedIntegrals
import Canon.Kuperberg.HopfObject.Sanity
import Canon.Lemmas.Kuperberg.ExteriorLine
import Canon.Lemmas.Kuperberg.TypedBridge
import Canon.Lemmas.Supplements.Kuperberg.TypedSystem
import Canon.Lemmas.Supplements.Kuperberg.IntegralTensor

/-!
# Tests for `Kuperberg.TypedIntegrals`

* The systems of type `𝟙_ C` are the systems `Kuperberg.Integrals`, with the same phase elements,
  twisted integrals and cointegrals and the same contraction.
* A system has exactly one phase element and exactly one dual phase element.
* Sweedler's algebra has a system of integrals. In each of them the right integral is a multiple of
  the coordinate along `g x`, the left one of the coordinate along `x`, the right cointegral is a
  multiple of `x - g x`, the left one of `x + g x`, the phase element is `g`, and the twisted
  integral of index `1` is the left integral.
* The exterior algebra of a line, the source's example `Λ*(ℂ)` (p. 34), as a Hopf object of super
  vector spaces: it has a system of integrals of the type of the odd line and none of the type of
  the unit object; the symmetry of the odd line is `-1`.
-/

namespace Kuperberg

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe v u

section Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {H : C}
  [HopfObj H]

/-- Property (the type is the unit object). The systems of integrals of type `𝟙_ C` are the systems
of integrals `H ⟶ 𝟙_ C` and cointegrals `𝟙_ C ⟶ H` of `Kuperberg.Integrals`, with the same
morphisms. -/
theorem typed_bijective :
    Function.Bijective (Integrals.typed : Integrals H → TypedIntegrals H (𝟙_ C)) :=
  Integrals.typed_bijective

/-- Property. The contraction for integrals of type `𝟙_ C` is the one for integrals `H ⟶ 𝟙_ C`, when
the tensor powers of the unit object are identified with the unit object. Here the crossing `x`
carries the powers `S ^ (n x)` of the antipode and `T ^ (t x)` of the tilt, as in Kuperberg's
rule. -/
theorem typed_contraction [Preadditive C] (P : Integrals H) {S T : Aut H} (hS : S.hom = 𝒮)
    (hT : T.hom = coadjointEnd P.dualPhase (𝒮 ≫ P.dualPhase) ≫ (S ^ (-2 : ℤ)).hom)
    {X : Type*} [DecidableEq X] {lower upper : List (ℤ × List X)}
    (h : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd)) (n t : X → ℤ) :
    (unitPow C lower.length).inv ≫
        P.typed.contraction P.phase P.dualPhase (fun x => (T ^ t x).hom ≫ (S ^ n x).hom) lower
          upper h ≫ (unitPow C upper.length).hom =
      Integrals.IsDiagramValue.contraction P lower upper n t :=
  (TypedIntegrals.contraction_unit rfl rfl hS hT h n t).symm

end Unit

section Phase

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {H : C}
  [HopfObj H] {L : C} (P : TypedIntegrals H L)

/-- The tensor product with an invertible object is an equivalence of categories. -/
theorem isEquivalence_tensorRight {L L' : C} (e : L ⊗ L' ≅ 𝟙_ C) :
    (tensorRight L).IsEquivalence := by
  let u : 𝟭 C ≅ tensorRight L ⋙ tensorRight L' := NatIso.ofComponents
    (fun X => (ρ_ X).symm ≪≫ whiskerLeftIso X e.symm ≪≫ (α_ X L L').symm) fun {X Y} f => by
      show f ≫ (ρ_ Y).inv ≫ Y ◁ e.inv ≫ (α_ Y L L').inv =
        ((ρ_ X).inv ≫ X ◁ e.inv ≫ (α_ X L L').inv) ≫ f ▷ L ▷ L'
      rw [Category.assoc, Category.assoc, ← associator_inv_naturality_left, whisker_exchange_assoc,
        rightUnitor_inv_naturality_assoc]
  let c : tensorRight L' ⋙ tensorRight L ≅ 𝟭 C := NatIso.ofComponents
    (fun X => α_ X L' L ≪≫ whiskerLeftIso X (β_ L' L ≪≫ e) ≪≫ ρ_ X) fun {X Y} f => by
      show f ▷ L' ▷ L ≫ (α_ Y L' L).hom ≫ Y ◁ ((β_ L' L).hom ≫ e.hom) ≫ (ρ_ Y).hom =
        ((α_ X L' L).hom ≫ X ◁ ((β_ L' L).hom ≫ e.hom) ≫ (ρ_ X).hom) ≫ f
      rw [Category.assoc, Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc,
        associator_naturality_left_assoc]
  exact (CategoryTheory.Equivalence.mk (tensorRight L) (tensorRight L') u c).isEquivalence_functor

/-- Property. A system of integrals has exactly one phase element. -/
theorem existsUnique_isPhase : ∃! a : 𝟙_ C ⟶ H, P.IsPhase a := by
  obtain ⟨L', ⟨e⟩⟩ := P.exists_inverse
  have := isEquivalence_tensorRight e
  obtain ⟨a, ha⟩ := (tensorRight L).map_surjective (X := 𝟙_ C) (Y := H)
    ((λ_ L).hom ≫ P.rightCointegral ≫ Δ ≫ H ◁ P.rightIntegral)
  have h : P.IsPhase a := by
    have h1 : a ▷ L = (λ_ L).hom ≫ P.rightCointegral ≫ Δ ≫ H ◁ P.rightIntegral := ha
    rw [TypedIntegrals.IsPhase, h1, Iso.inv_hom_id_assoc]
  exact ⟨a, h, fun b hb => hb.eq P h⟩

/-- Property. A system of integrals has exactly one dual phase element. -/
theorem existsUnique_isDualPhase : ∃! α : H ⟶ 𝟙_ C, P.IsDualPhase α := by
  obtain ⟨L', ⟨e⟩⟩ := P.exists_inverse
  have := isEquivalence_tensorRight e
  obtain ⟨α, hα⟩ := (tensorRight L).map_surjective (X := H) (Y := 𝟙_ C)
    ((H ◁ P.rightCointegral ≫ μ ≫ P.rightIntegral) ≫ (λ_ L).inv)
  have h : P.IsDualPhase α := by
    have h1 : α ▷ L = (H ◁ P.rightCointegral ≫ μ ≫ P.rightIntegral) ≫ (λ_ L).inv := hα
    rw [TypedIntegrals.IsDualPhase, h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨α, h, fun b hb => hb.eq P h⟩

end Phase

section Sweedler

open Hopf Hopf.Sweedler

variable {k : Type u} [Field k]
  (Q : TypedIntegrals (Hopf.fgObject k (Sweedler k)).X (𝟙_ (FGModuleCat.{u} k)))

/-- Example. Sweedler's algebra has a system of integrals of type `𝟙_ C`: minus the coordinate along
`g x`, the coordinate along `x`, the vector `x - g x` and the vector `-(x + g x)`. -/
theorem exists_typedIntegrals_sweedler :
    ∃ Q : TypedIntegrals (Hopf.fgObject k (Sweedler k)).X (𝟙_ (FGModuleCat.{u} k)),
      Q.rightIntegral = fgForm (-coeffGXLin) ∧ Q.leftIntegral = fgForm coeffXLin ∧
        Q.rightCointegral = fgVector (x - gx) ∧ Q.leftCointegral = fgVector (-(x + gx)) :=
  ⟨(sweedlerIntegrals k).typed, rfl, rfl, rfl, rfl⟩

/-- Value. On Sweedler's algebra the right integral is a multiple of the coordinate along `g x`, and
the left integral of the coordinate along `x`. -/
theorem typed_integrals_sweedler :
    (∃ c : k, Q.rightIntegral = fgForm (c • coeffGXLin)) ∧
      ∃ c : k, Q.leftIntegral = fgForm (c • coeffXLin) := by
  obtain ⟨P, rfl⟩ := typed_bijective.2 Q
  exact ⟨rightIntegral_sweedler k P, leftIntegral_sweedler k P⟩

/-- Value. On Sweedler's algebra the right cointegral is a multiple of `x - g x`, and the left
cointegral of `x + g x`. -/
theorem typed_cointegrals_sweedler :
    (∃ c : k, Q.rightCointegral = fgVector (c • (x - gx))) ∧
      ∃ c : k, Q.leftCointegral = fgVector (c • (x + gx)) := by
  obtain ⟨P, rfl⟩ := typed_bijective.2 Q
  exact ⟨rightCointegral_sweedler k P, leftCointegral_sweedler k P⟩

/-- Value. On Sweedler's algebra the left integral takes the value `-1` at the left cointegral,
whereas the other three pairings are `1`. -/
theorem typed_left_pairing_sweedler :
    Q.leftCointegral ≫ Q.leftIntegral = (-1 : k) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  obtain ⟨P, rfl⟩ := typed_bijective.2 Q
  exact leftCointegral_leftIntegral_sweedler k P

/-- Value. On Sweedler's algebra, with the phase element `g`, the twisted integral of index `1`, the
source's `μ_{1/2}`, is the left integral. -/
theorem typed_twistedIntegral_one_sweedler :
    Q.twistedIntegral (fgVector g) 1 = Q.leftIntegral := by
  obtain ⟨P, rfl⟩ := typed_bijective.2 Q
  obtain ⟨P₀, rfl⟩ := integrals_fgObject_eq P
  rw [← toIntegrals_phase_sweedler k P₀, Integrals.typed_twistedIntegral]
  exact Integrals.twistedIntegral_one_eq_leftIntegral P₀.toIntegrals

/-- Value. On Sweedler's algebra the phase element `g` is its own inverse, so the twisted integral
of index `-1`, the source's `μ_{-3/2}`, is the left integral too. -/
theorem typed_twistedIntegral_neg_one_sweedler :
    Q.twistedIntegral (fgVector g) (-1) = Q.leftIntegral := by
  have h : fgVector (k := k) (g : Sweedler k) ≫ 𝒮 = fgVector g := by
    refine (fgVector_comp_fgEnd g (HopfAlgebra.antipode k)).trans ?_
    rw [antipode_g]
  have h1 : Q.twistedIntegral (fgVector g ≫ 𝒮) 1 = Q.leftIntegral := by
    rw [h, typed_twistedIntegral_one_sweedler]
  exact h1

/-- Value. On Sweedler's algebra the phase element is the group-like element `g`. -/
theorem typed_isPhase_sweedler_iff (a : 𝟙_ (FGModuleCat.{u} k) ⟶ (Hopf.fgObject k (Sweedler k)).X) :
    Q.IsPhase a ↔ a = fgVector g := by
  obtain ⟨P, rfl⟩ := typed_bijective.2 Q
  obtain ⟨P₀, rfl⟩ := integrals_fgObject_eq P
  rw [Integrals.typed_isPhase_iff, toIntegrals_phase_sweedler]

end Sweedler

section ExteriorLine

open ExteriorLine

attribute [local instance] ExteriorPlane.symmetric ExteriorLine.hopfObj

/-- Value. The symmetry of the odd line is `-1`. -/
theorem braiding_oddLine_eq :
    (β_ oddLine oddLine).hom = (-1 : ℚ) • 𝟙 (oddLine ⊗ oddLine) := by
  refine TensorCat.VecG.hom_ext fun i j => ?_
  obtain rfl : i = ((), ()) := rfl
  obtain rfl : j = ((), ()) := rfl
  rw [braiding_oddLine, TensorCat.VecG.mat_smul, Matrix.smul_apply,
    ExteriorPlane.intMono_id (oddLine ⊗ oddLine)]
  simp

/-- Example. The exterior algebra of a line has a system of integrals with values in the odd
line. -/
theorem nonempty_typedIntegrals_line : Nonempty (TypedIntegrals line oddLine) :=
  ⟨oddSystem⟩

/-- Fails. The exterior algebra of a line has no system of integrals with values in the unit
object. -/
theorem isEmpty_typedIntegrals_line : IsEmpty (TypedIntegrals line (𝟙_ (ExteriorPlane.Super ℚ))) :=
  ⟨fun Q => isEmpty_integrals.false (typed_bijective.2 Q).choose⟩

end ExteriorLine

end Kuperberg

namespace Supplements.TypedIntegrals

open CategoryTheory MonoidalCategory Kuperberg
open scoped MonObj ComonObj HopfObj

universe v u

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {H : C}
  [HopfObj H] {L X : C}

/-- Property (p. 22 and p. 24). A right integral `r` and a right cointegral `e` of the same
invertible type with `r(e) = 1` belong to exactly one system, as soon as the antipode is invertible.
So a left integral and a left cointegral with the two other normalisations always exist, and they
are unique. -/
theorem existsUnique_of_right [IsIso (𝒮 : H ⟶ H)] (i : L ⊗ X ≅ 𝟙_ C) {r : H ⟶ L} {e : L ⟶ H}
    (hr : Δ ≫ r ▷ H = r ≫ (ρ_ L).inv ≫ L ◁ η) (he : e ▷ H ≫ μ = L ◁ ε ≫ (ρ_ L).hom ≫ e)
    (h : e ≫ r = 𝟙 L) :
    ∃! P : TypedIntegrals H L, P.rightIntegral = r ∧ P.rightCointegral = e :=
  TypedSystem.existsUnique_system i he hr h

/-- Property (Lemma 3.4, for integrals of any type). `f(e₁ x) ⊗ e₂ = f(e) ⊗ 𝒮 x` for a right
integral `f` and a right cointegral `e`. -/
theorem comul_mul_rightIntegral {Y : C} {f : H ⟶ X} {e : Y ⟶ H}
    (hf : Δ ≫ f ▷ H = f ≫ (ρ_ X).inv ≫ X ◁ η) (he : e ▷ H ≫ μ = Y ◁ ε ≫ (ρ_ Y).hom ≫ e) :
    (e ≫ Δ) ▷ H ≫ (α_ H H H).hom ≫ H ◁ (β_ H H).hom ≫ (α_ H H H).inv ≫ (μ ≫ f) ▷ H =
      (e ≫ f) ⊗ₘ 𝒮 := by
  have h := congrArg (fun t => t ≫ f ▷ H) (TypedSystem.comul_mul_rightCointegral he)
  simp only [Category.assoc] at h
  rw [comp_whiskerRight μ f, h]
  calc _ = Y ◁ 𝒮 ≫ e ▷ H ≫ (Δ ≫ f ▷ H) ▷ H ≫ (α_ X H H).hom ≫ X ◁ μ := by
        rw [whisker_exchange]
        monoidal
    _ = Y ◁ 𝒮 ≫ (e ≫ f) ▷ H ≫ X ◁ (λ_ H).inv ≫ X ◁ (η ▷ H ≫ μ) := by
        rw [hf]
        monoidal
    _ = _ := by
        rw [MonObj.one_mul, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id,
          tensorHom_def']

/-- Property (Lemma 3.7). The antipode of a Hopf object with a system of integrals is invertible. -/
theorem isIso_antipode (P : TypedIntegrals H L) : IsIso (𝒮 : H ⟶ H) :=
  TypedSystem.isIso_antipode P

variable (P : TypedIntegrals H L)

/-- Property (Corollary 3.5, for integrals of any type). A right integral `f` with values in any
object is `f(e_R)` after the right integral of the system. -/
theorem rightIntegral_eq {f : H ⟶ X} (hf : Δ ≫ f ▷ H = f ≫ (ρ_ X).inv ≫ X ◁ η) :
    f = P.rightIntegral ≫ P.rightCointegral ≫ f :=
  TypedSystem.rightIntegral_unique P hf

/-- Property (Corollary 3.5, for cointegrals of any type). A right cointegral `g` from any object is
`μ_R(g)` followed by the right cointegral of the system. -/
theorem rightCointegral_eq {g : X ⟶ H} (hg : g ▷ H ≫ μ = X ◁ ε ≫ (ρ_ X).hom ≫ g) :
    g = g ≫ P.rightIntegral ≫ P.rightCointegral :=
  TypedSystem.rightCointegral_unique P hg

/-- Property (Lemma 3.3 and p. 22). The source's tensor `P_R`, the trace over `h` of
`h ⊗ x ↦ 𝒮(𝒮(h₁) x) ⊗ h₂`, is the right integral followed by the right cointegral, up to the
automorphism `u` of `L` for which the symmetry of `L ⊗ L` is `u ⊗ id`: the source's `σ`. -/
theorem integralTensor_eq_comp [HasLeftDual H] {u : L ⟶ L} (hu : u ▷ L = (β_ L L).hom) :
    TypedSystem.integralTensor H = P.rightIntegral ≫ u ≫ P.rightCointegral :=
  TypedSystem.integralTensor_eq_comp H P hu

/-- Property (the transposition relation, pp. 21 and 22). Two copies of the tensor which is `μ_R`
followed by `e_R` exchange their ends up to exactly one scalar `σ`, and `σ² = 1`. -/
theorem existsUnique_transposition {T : H ⟶ H} (hT : T = P.rightIntegral ≫ P.rightCointegral) :
    ∃! σ : 𝟙_ C ⟶ 𝟙_ C, σ ≫ σ = 𝟙 (𝟙_ C) ∧ (T ⊗ₘ T) ≫ (β_ H H).hom =
      (λ_ (H ⊗ H)).inv ≫ σ ▷ (H ⊗ H) ≫ (λ_ (H ⊗ H)).hom ≫ (T ⊗ₘ T) := by
  obtain ⟨L', ⟨i⟩⟩ := P.exists_inverse
  have := isEquivalence_tensorRight i
  obtain ⟨σ, hσ⟩ := (tensorRight L ⋙ tensorRight L).map_surjective (X := 𝟙_ C) (Y := 𝟙_ C)
    ((λ_ L).hom ▷ L ≫ (β_ L L).hom ≫ (λ_ L).inv ▷ L)
  have hσ : σ ▷ L ▷ L = (λ_ L).hom ▷ L ≫ (β_ L L).hom ≫ (λ_ L).inv ▷ L := hσ
  have hinj {s t : 𝟙_ C ⟶ 𝟙_ C} (h : s ▷ L ▷ L = t ▷ L ▷ L) : s = t :=
    (tensorRight L ⋙ tensorRight L).map_injective h
  have hnat (s : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
      (λ_ X).inv ≫ s ▷ X ≫ (λ_ X).hom ≫ f = f ≫ (λ_ Y).inv ≫ s ▷ Y ≫ (λ_ Y).hom := by
    rw [← leftUnitor_naturality, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]
  have hs (s : 𝟙_ C ⟶ 𝟙_ C) : (λ_ (L ⊗ L)).inv ≫ s ▷ (L ⊗ L) ≫ (λ_ (L ⊗ L)).hom =
      (λ_ L).inv ▷ L ≫ s ▷ L ▷ L ≫ (λ_ L).hom ▷ L := by monoidal
  have key (s : 𝟙_ C ⟶ 𝟙_ C) : (T ⊗ₘ T) ≫ (β_ H H).hom =
      (λ_ (H ⊗ H)).inv ≫ s ▷ (H ⊗ H) ≫ (λ_ (H ⊗ H)).hom ≫ (T ⊗ₘ T) ↔ s = σ := by
    rw [hnat, hT, ← tensorHom_comp_tensorHom, Category.assoc, BraidedCategory.braiding_naturality,
      Category.assoc, ← hnat, reassoc_of% hs]
    constructor
    · intro h
      have h1 := congrArg (fun t => (P.rightCointegral ⊗ₘ P.rightCointegral) ≫ t ≫
        (P.rightIntegral ⊗ₘ P.rightIntegral)) h
      simp only [Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc,
        P.rightCointegral_rightIntegral, id_tensorHom_id, Category.id_comp, Category.comp_id] at h1
      refine hinj ?_
      rw [hσ, h1]
      simp
    · rintro rfl
      rw [hσ]
      simp
  refine ⟨σ, ⟨hinj ?_, (key σ).2 rfl⟩, fun s h => (key s).1 h.2⟩
  rw [comp_whiskerRight, comp_whiskerRight, hσ]
  simp

/-- Property. Two systems of integrals of a Hopf object, of types `L` and `X`, differ by exactly one
isomorphism of `L` and `X`. -/
theorem existsUnique_iso (Q : TypedIntegrals H X) :
    ∃! u : L ≅ X, Q.rightIntegral = P.rightIntegral ≫ u.hom ∧
      Q.leftIntegral = P.leftIntegral ≫ u.hom ∧ Q.rightCointegral = u.inv ≫ P.rightCointegral ∧
      Q.leftCointegral = u.inv ≫ P.leftCointegral :=
  TypedSystem.existsUnique_iso P Q

/-- Property (p. 24 and p. 27). The left integral is the twisted integral of index `1`, the source's
`μ_{1/2}`: the right integral after the product with the phase element. -/
theorem twistedIntegral_one {a : 𝟙_ C ⟶ H} (ha : P.IsPhase a) :
    P.twistedIntegral a 1 = P.leftIntegral :=
  TypedSystem.twistedIntegral_one P ha

/-- Property (p. 24 and p. 27). The left cointegral is the twisted cointegral of index `1`, the
source's `e_{1/2}`: the right cointegral with the dual phase element on the second factor of its
coproduct. -/
theorem twistedCointegral_one {α : H ⟶ 𝟙_ C} (hα : P.IsDualPhase α) :
    P.twistedCointegral α 1 = P.leftCointegral :=
  TypedSystem.twistedCointegral_one P hα

/-- Property (the order of the factors). One lower circle meets the crossings `0, 1, 2` in this
order, one upper circle meets them in the order `1, 2, 0`. The first factor of the coproduct of the
cointegral goes to the crossing `0` and becomes the last factor of the product in the integral. -/
theorem contraction_three (a : 𝟙_ C ⟶ H) (α : H ⟶ 𝟙_ C) (f : Fin 3 → (H ⟶ H)) (m m' : ℤ) (h) :
    P.contraction a α f [(m, [0, 1, 2])] [(m', [1, 2, 0])] h =
      (P.twistedCointegral α m ≫ Δ ≫ H ◁ Δ ≫ (f 0 ⊗ₘ (f 1 ⊗ₘ f 2)) ≫ (β_ H (H ⊗ H)).hom ≫
        μ ▷ H ≫ μ ≫ P.twistedIntegral a m') ▷ 𝟙_ C := by
  rw [TypedIntegrals.contraction]
  have hw : sortWord ([(m, [(0 : Fin 3), 1, 2])].flatMap Prod.snd)
      ([(m', [(1 : Fin 3), 2, 0])].flatMap Prod.snd) 0 = [0, 1] := rfl
  rw [hw]
  change (((P.twistedCointegral α m ≫ (Δ ≫ H ◁ (Δ ≫ H ◁ (Δ ≫ H ◁ ε))) ≫
      (f 0 ⊗ₘ (f 1 ⊗ₘ (f 2 ⊗ₘ 𝟙 (𝟙_ C))))) ⊗ₘ 𝟙 (𝟙_ C)) ≫
      (α_ H (H ⊗ H ⊗ 𝟙_ C) (𝟙_ C)).hom ≫ H ◁ ((α_ H (H ⊗ 𝟙_ C) (𝟙_ C)).hom ≫
        H ◁ ((α_ H (𝟙_ C) (𝟙_ C)).hom ≫ H ◁ (λ_ (𝟙_ C)).hom))) ≫
      (((α_ H H (H ⊗ 𝟙_ C)).inv ≫ (β_ H H).hom ▷ (H ⊗ 𝟙_ C) ≫ (α_ H H (H ⊗ 𝟙_ C)).hom) ≫
        (H ◁ ((α_ H H (𝟙_ C)).inv ≫ (β_ H H).hom ▷ 𝟙_ C ≫ (α_ H H (𝟙_ C)).hom)) ≫ 𝟙 _) ≫ 𝟙 _ ≫
      ((H ◁ (H ◁ (H ◁ (λ_ (𝟙_ C)).inv ≫ (α_ H (𝟙_ C) (𝟙_ C)).inv) ≫
        (α_ H (H ⊗ 𝟙_ C) (𝟙_ C)).inv) ≫ (α_ H (H ⊗ H ⊗ 𝟙_ C) (𝟙_ C)).inv) ≫
        (((H ◁ (H ◁ (H ◁ η ≫ μ) ≫ μ) ≫ μ) ≫ P.twistedIntegral a m') ⊗ₘ 𝟙 (𝟙_ C))) = _
  rw [ComonObj.comul_counit, MonObj.mul_one, MonObj.mul_assoc_assoc,
    BraidedCategory.braiding_tensor_right_hom]
  monoidal

end

/-- Example (Lemma 3.3, the existence of integrals). In a symmetric monoidal category in which
idempotents split, every Hopf object with a dual has a system of integrals of some type. -/
theorem exists_type {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [IsIdempotentComplete C] (H : C) [HopfObj H] [HasLeftDual H] :
    ∃ L : C, Nonempty (TypedIntegrals H L) :=
  TypedSystem.exists_typedIntegrals H

/-- Example. Every finite-dimensional Hopf algebra over a field, as a Hopf object of the category of
finite-dimensional vector spaces, has a system of integrals of the type of the unit object. -/
theorem nonempty_fgObject {k : Type u} [Field k] {A : Type u} [Ring A] [HopfAlgebra k A]
    [Module.Finite k A] :
    Nonempty (TypedIntegrals (Hopf.fgObject k A).X (𝟙_ (FGModuleCat.{u} k))) :=
  nonempty_integrals_fgObject.map Integrals.typed

section Sweedler

open Hopf Hopf.Sweedler

variable {k : Type u} [Field k]
  (Q : TypedIntegrals (Hopf.fgObject k (Sweedler k)).X (𝟙_ (FGModuleCat.{u} k)))

/-- Value. On Sweedler's algebra the dual phase element is the character with the value `-1` at `g`:
the coordinate along `1` minus the coordinate along `g`. -/
theorem isDualPhase_sweedler_iff (α : (Hopf.fgObject k (Sweedler k)).X ⟶ 𝟙_ (FGModuleCat.{u} k)) :
    Q.IsDualPhase α ↔ α = fgForm (coeffOneLin - coeffGLin) := by
  obtain ⟨P, rfl⟩ := typed_bijective.2 Q
  obtain ⟨P₀, rfl⟩ := integrals_fgObject_eq P
  rw [Integrals.typed_isDualPhase_iff, toIntegrals_dualPhase, dualPhase_sweedler]

/-- Value. On Sweedler's algebra the twisted cointegral of index `1`, the source's `e_{1/2}`, is the
left cointegral. -/
theorem twistedCointegral_one_sweedler :
    Q.twistedCointegral (fgForm (coeffOneLin - coeffGLin)) 1 = Q.leftCointegral :=
  twistedCointegral_one Q ((isDualPhase_sweedler_iff Q _).2 rfl)

/-- Value. On Sweedler's algebra the dual phase element is its own inverse, so the twisted
cointegral of index `-1`, the source's `e_{-3/2}`, is the left cointegral too. -/
theorem twistedCointegral_neg_one_sweedler :
    Q.twistedCointegral (fgForm (coeffOneLin - coeffGLin)) (-1) = Q.leftCointegral := by
  have h : 𝒮 ≫ fgForm (k := k) (coeffOneLin - coeffGLin : Sweedler k →ₗ[k] k) =
      fgForm (coeffOneLin - coeffGLin) := by
    refine (fgEnd_comp_fgForm (HopfAlgebra.antipode k) _).trans (congrArg fgForm ?_)
    ext <;> simp
  have h1 : Q.twistedCointegral (𝒮 ≫ fgForm (coeffOneLin - coeffGLin)) 1 = Q.leftCointegral := by
    rw [h, twistedCointegral_one_sweedler]
  exact h1

end Sweedler

end Supplements.TypedIntegrals
