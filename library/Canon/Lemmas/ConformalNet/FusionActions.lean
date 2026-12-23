import Canon.ConformalNet.Fusion
import Canon.Lemmas.VonNeumann.ConnesFusion.BoundedVectors
import Canon.Lemmas.VonNeumann.ConnesFusion.Functoriality

/-!
# Operators on fusions of sectors

The operators `a ⊠ 1` and `1 ⊠ b` of a horizontal fusion are unique, commute, and vanish with
their factor. In a vertical fusion a central element of the middle algebra acts alike from the
right on the first and from the left on the second sector, and a vacuum sector is a faithful
representation of the algebra of either half on whose centre the two actions agree.

## Main results

* `ConformalNet.Sector.Gluing.commute_actsOn`: `a ⊠ 1` and `1 ⊠ b` commute.
* `ConformalNet.Sector.IsVerticalFusion.left_eq_zero`,
  `ConformalNet.Sector.IsVerticalFusion.right_eq_zero`: central elements pass through a vertical
  fusion.
* `ConformalNet.Sector.IsVacuum.left_injective`, `ConformalNet.Sector.IsVacuum.right_eq_left`:
  faithfulness and the two actions of the centre.
-/

universe u

open VonNeumannAlgebra

noncomputable section

namespace VonNeumannAlgebra

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}

namespace RelativeTensorProduct

variable {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}
  (F : RelativeTensorProduct S X Y)

/-- Elementary tensors with zero on the left vanish. -/
theorem zero_tmul (η : Y.space) : F.tmul 0 η = 0 :=
  LinearMap.map_zero₂ F.tmulₗ η

/-- Elementary tensors with zero on the right vanish. -/
theorem tmul_zero (ξ : S.boundedVectors X) : F.tmul ξ 0 = 0 :=
  (F.tmulₗ ξ).map_zero

/-- If `x` acts on `X` as a central `n` does from the right and `n` kills `Y`, then `x` kills the
fusion. -/
theorem left_eq_zero {x : M.toStarSubalgebra} {n : N.toStarSubalgebra}
    (hn : (n : K →L[ℂ] K) ∈ N.commutant) (hx : X.left x = (X.right n).unop)
    (h0 : Y.left n = 0) : F.toBimodule.left x = 0 := by
  refine F.ext_tmul fun ξ η => ?_
  let ξ' : S.boundedVectors X := ⟨ξ.1 ∘L S.rep n, StandardForm.mem_boundedVectors.2 fun y => by
    rw [ContinuousLinearMap.comp_assoc, show S.rep n ∘L (S.right y).unop =
      (S.right y).unop ∘L S.rep n from S.toBimodule.left_right_comm n y,
      ← ContinuousLinearMap.comp_assoc, StandardForm.mem_boundedVectors.1 ξ.2 y,
      ContinuousLinearMap.comp_assoc]⟩
  rw [F.left_tmul x ξ ξ' η (by
      show ξ.1 ∘L S.rep n = X.left x ∘L ξ.1
      rw [hx, ← StandardForm.mem_boundedVectors.1 ξ.2 n, S.right_of_mem_center n hn]),
    F.tmul_balanced ξ ξ' n η rfl, h0, zero_apply, tmul_zero, zero_apply]

/-- If `y` acts on `Y` as a central `n` does from the left and `n` kills `X`, then `y` kills the
fusion. -/
theorem right_eq_zero {y : P.toStarSubalgebra} {n : N.toStarSubalgebra}
    (hn : (n : K →L[ℂ] K) ∈ N.commutant) (h0 : (X.right n).unop = 0)
    (hy : (Y.right y).unop = Y.left n) : (F.toBimodule.right y).unop = 0 := by
  refine F.ext_tmul fun ξ η => ?_
  rw [F.tmul_right, hy, ← F.tmul_balanced ξ 0 n η (by
    show 0 = ξ.1 ∘L S.rep n
    rw [← S.right_of_mem_center n hn, StandardForm.mem_boundedVectors.1 ξ.2 n, h0,
      ContinuousLinearMap.zero_comp]), zero_tmul, zero_apply]

/-- What kills the first factor from the left kills the fusion. -/
theorem left_eq_zero_of_left {x : M.toStarSubalgebra} (h : X.left x = 0) :
    F.toBimodule.left x = 0 := by
  refine F.ext_tmul fun ξ η => ?_
  rw [F.left_tmul x ξ 0 η (by rw [h, ContinuousLinearMap.zero_comp]; rfl), zero_tmul, zero_apply]

end RelativeTensorProduct

namespace Bimodule

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {X Y : Bimodule M N}

/-- Unitary equivalence respects the equations of the left action. -/
theorem IsUnitarilyEquivalent.left_eq_zero (h : X.IsUnitarilyEquivalent Y)
    {x : M.toStarSubalgebra} (hx : X.left x = 0) : Y.left x = 0 := by
  obtain ⟨U, hU, -⟩ := h
  refine ContinuousLinearMap.ext fun v => ?_
  rw [← U.apply_symm_apply v, ← hU, hx, zero_apply, map_zero, zero_apply]

/-- Unitary equivalence respects the equations of the right action. -/
theorem IsUnitarilyEquivalent.right_eq_zero (h : X.IsUnitarilyEquivalent Y)
    {y : N.toStarSubalgebra} (hy : (X.right y).unop = 0) : (Y.right y).unop = 0 := by
  obtain ⟨U, -, hU⟩ := h
  refine ContinuousLinearMap.ext fun v => ?_
  rw [← U.apply_symm_apply v, ← hU, hy, zero_apply, map_zero, zero_apply]

end Bimodule

end VonNeumannAlgebra

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B C : Net}

namespace Sector

section Gluing

variable {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C} {H : Sector D₁ E₁}
    {K : Sector D₂ E₂}
  (G : Gluing H K)

/-- Two operators `1 ⊠ b` are equal. -/
theorem Gluing.actsOnSecond_unique {b : K.space →L[ℂ] K.space} {T T' : G.space →L[ℂ] G.space}
    (h : G.ActsOnSecond b T) (h' : G.ActsOnSecond b T') : T = T' :=
  G.product.ext_tmul fun ξ η => (h ξ η).trans (h' ξ η).symm

/-- Two operators `a ⊠ 1` are equal when `a` commutes with the gluing interval. -/
theorem Gluing.actsOnFirst_unique {a : H.space →L[ℂ] H.space} {T T' : G.space →L[ℂ] G.space}
    (ha : ∀ ξ : G.std.boundedVectors H.firstBimodule,
      a ∘L (ξ.1 : G.std.space →L[ℂ] H.space) ∈ G.std.boundedVectors H.firstBimodule)
    (h : G.ActsOnFirst a T) (h' : G.ActsOnFirst a T') : T = T' :=
  G.product.ext_tmul fun ξ η => (h ξ ⟨_, ha ξ⟩ η rfl).trans (h' ξ ⟨_, ha ξ⟩ η rfl).symm

/-- The operators `a ⊠ 1` and `1 ⊠ b` commute. -/
theorem Gluing.commute_actsOn {a : H.space →L[ℂ] H.space} {b : K.space →L[ℂ] K.space}
    {T T' : G.space →L[ℂ] G.space}
    (ha : ∀ ξ : G.std.boundedVectors H.firstBimodule,
      a ∘L (ξ.1 : G.std.space →L[ℂ] H.space) ∈ G.std.boundedVectors H.firstBimodule)
    (h : G.ActsOnFirst a T) (h' : G.ActsOnSecond b T') : Commute T T' :=
  G.product.ext_tmul fun ξ η => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h' ξ η, h ξ ⟨_, ha ξ⟩ (b η) rfl,
      h ξ ⟨_, ha ξ⟩ η rfl, h' ⟨_, ha ξ⟩ η]

/-- An operator of the upper half left over preserves the bounded vectors. -/
theorem upper_comp_mem_boundedVectors (x : (D₁.alg BiInterval.standard.leftPart).Elements)
    (ξ : G.std.boundedVectors H.firstBimodule) :
    H.upper _ BiInterval.isUpper_leftPart x ∘L (ξ.1 : G.std.space →L[ℂ] H.space) ∈
      G.std.boundedVectors H.firstBimodule :=
  (G.std.boundedVectorsComp (X := H.firstBimodule) (X' := H.firstBimodule)
    (H.firstBimodule.left x) (fun y => H.firstBimodule.left_right_comm x y) ξ).2

/-- The operator `1 ⊠ 0` is zero. -/
theorem Gluing.actsOnSecond_zero {T : G.space →L[ℂ] G.space} (h : G.ActsOnSecond 0 T) : T = 0 :=
  G.actsOnSecond_unique h fun ξ _ => (G.product.tmul_zero ξ).symm

/-- The operator `0 ⊠ 1` is zero. -/
theorem Gluing.actsOnFirst_zero {T : G.space →L[ℂ] G.space} (h : G.ActsOnFirst 0 T) : T = 0 :=
  G.product.ext_tmul fun ξ η =>
    (h ξ 0 η (ContinuousLinearMap.zero_comp _).symm).trans (G.product.zero_tmul η)

end Gluing

variable {D E F : BicolouredNet A B}

/-- The left action of a sector as a bimodule. -/
theorem toBimodule_left (H : Sector D E) (x : (D.alg BiInterval.standard).Elements) :
    H.toBimodule.left x = H.upper _ BiInterval.isUpper_standard x :=
  rfl

/-- The right action of a sector as a bimodule. -/
theorem toBimodule_right (H : Sector D E) (y : (E.alg BiInterval.standard).Elements) :
    (H.toBimodule.right y).unop = H.lower _ BiInterval.isLower_standard_reverse
      (E.map BiInterval.standard.flip y) :=
  rfl

/-- If `x` acts on `H` as a central `n` does from below and `n` kills `K` from above, then `x`
kills the vertical fusion from above. -/
theorem IsVerticalFusion.left_eq_zero {H : Sector D E} {K : Sector E F} {L : Sector D F}
    (hL : IsVerticalFusion H K L) {x : (D.alg BiInterval.standard).Elements}
    {n : (E.alg BiInterval.standard).Elements} (hn : ∀ y, Commute n y)
    (hx : H.toBimodule.left x = (H.toBimodule.right n).unop) (h0 : K.toBimodule.left n = 0) :
    L.toBimodule.left x = 0 := by
  obtain ⟨S, R, hR⟩ := hL
  exact hR.left_eq_zero (R.left_eq_zero
    (mem_commutant_iff.2 fun g hg => congrArg Subtype.val (hn ⟨g, hg⟩).eq.symm) hx h0)

/-- If `y` acts on `K` as a central `n` does from above and `n` kills `H` from below, then `y`
kills the vertical fusion from below. -/
theorem IsVerticalFusion.right_eq_zero {H : Sector D E} {K : Sector E F} {L : Sector D F}
    (hL : IsVerticalFusion H K L) {y : (F.alg BiInterval.standard).Elements}
    {n : (E.alg BiInterval.standard).Elements} (hn : ∀ y, Commute n y)
    (h0 : (H.toBimodule.right n).unop = 0)
    (hy : (K.toBimodule.right y).unop = K.toBimodule.left n) :
    (L.toBimodule.right y).unop = 0 := by
  obtain ⟨S, R, hR⟩ := hL
  exact hR.right_eq_zero (R.right_eq_zero
    (mem_commutant_iff.2 fun g hg => congrArg Subtype.val (hn ⟨g, hg⟩).eq.symm) h0 hy)

/-- What kills the first sector from above kills the vertical fusion from above. -/
theorem IsVerticalFusion.left_eq_zero_of_left {H : Sector D E} {K : Sector E F} {L : Sector D F}
    (hL : IsVerticalFusion H K L) {x : (D.alg BiInterval.standard).Elements}
    (h : H.toBimodule.left x = 0) : L.toBimodule.left x = 0 := by
  obtain ⟨S, R, hR⟩ := hL
  exact hR.left_eq_zero (R.left_eq_zero_of_left h)

/-- A vacuum sector is faithful from above. -/
theorem IsVacuum.left_injective {H : Sector D D} (hH : H.IsVacuum) :
    Function.Injective H.toBimodule.left := by
  obtain ⟨S, U, hl, -⟩ := hH
  intro a b h
  refine S.rep_injective (ContinuousLinearMap.ext fun v => U.injective ?_)
  exact ((hl a v).trans (congrArg (fun T => T (U v)) h)).trans (hl b v).symm

/-- The centre acts alike from both sides on a vacuum sector. -/
theorem IsVacuum.right_eq_left {H : Sector D D} (hH : H.IsVacuum)
    {c : (D.alg BiInterval.standard).Elements} (hc : ∀ y, Commute c y) :
    (H.toBimodule.right c).unop = H.toBimodule.left c := by
  obtain ⟨S, U, hl, hr⟩ := hH
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := U.surjective v
  rw [← hl, ← hr]
  exact congrArg (fun T : S.space →L[ℂ] S.space => U (T v)) (S.right_of_mem_center c
    (mem_commutant_iff.2 fun g hg => congrArg Subtype.val (hc ⟨g, hg⟩).eq.symm))

end Sector

end ConformalNet
