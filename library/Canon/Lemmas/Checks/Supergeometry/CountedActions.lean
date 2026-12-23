/-
Actions of the trivial twist of dimension 0|1 that count components.
-/
import Canon.Lemmas.Supergeometry.FreeGenerator
import Canon.Lemmas.Supergeometry.Line.ConstantTwist
import Canon.Lemmas.Supergeometry.TensorFrames
import Canon.Lemmas.Supergeometry.TwistFunctionals

/-!
# Actions of the trivial twist

On a family of closed manifolds of dimension `0|1` the sections of the twist `T^0` are functions on
the parameters.  They act on functions by multiplication, which may be scaled by a number that
depends on the number of components.

## Main definitions

* `Supermanifold.OddFamily.countAction`: the action that multiplies by `c k` over `k` components.
-/

open TopologicalSpace

noncomputable section

universe u

namespace Supermanifold.OddFamily

variable {S S' : Supermanifold.{u}} {n : ℤ} {c : ℕ → ℝ} {Y : OddFamily S} {U : Opens S.space}
  (hY : IsProperMap Y.proj.toContinuousMap)

/-- The section of `T^0` with the coefficient `c k` in a frame of `k` lines. -/
def countSection (c : ℕ → ℝ) (Y : OddFamily S) : Y.TwistSection 0 where
  coeff {_ k} _ _ := algebraMap ℝ _ (c k)
  coeff_change _ _ f _ _ _ _ _ _ := ((congrArg (· * _) (pow_zero _)).trans
    ((one_mul _).trans (AlgHom.commutes f.onGlobal.toAlgHom _))).symm

theorem parity_countSection (c : ℕ → ℝ) (Y : OddFamily S) :
    (countSection c Y).parity = countSection c Y :=
  TwistSection.ext fun {T k} φ _ => by
    refine (congrArg ((-1) ^ (0 * k) * ·) (AlgEquiv.commutes _ _)).trans ?_
    rw [zero_mul, pow_zero]
    exact one_mul _

/-- The section with the coefficients of `s`, multiplied by `c k` in a frame of `k` lines. -/
def TwistSection.scale (c : ℕ → ℝ) (s : Y.TwistSection n U) : Y.TwistSection n U where
  coeff {_ k} φ h := c k • s.coeff φ h
  coeff_change φ φ' f σ e hb he h h' := by
    rw [s.coeff_change φ φ' f σ e hb he h h', ← mul_smul_comm]
    exact congrArg _ (map_smul f.onGlobal.toAlgHom _ _).symm

/-- The operator on the sections of `T^n` that multiplies by `c k` over `k` components. -/
def countOperator (n : ℤ) (c : ℕ → ℝ) :
    ModuleSheaf.Operator (Y.twistSheaf n hY) (Y.twistSheaf n hY) :=
  let l (U : Opens S.space) :
      (Y.twistSheaf n hY).sections U →ₗ[S.functions U] (Y.twistSheaf n hY).sections U :=
    (Y.twistEquiv n hY U).symm.toLinearMap ∘ₗ
      { toFun := TwistSection.scale c
        map_add' := fun s t => TwistSection.ext fun φ h => smul_add _ _ _
        map_smul' := fun a s => TwistSection.ext fun φ h => (mul_smul_comm _ _ _).symm } ∘ₗ
          (Y.twistEquiv n hY U).toLinearMap
  have hl {U : Opens S.space} (x) : Y.twistEquiv n hY U (l U x) = (Y.twistEquiv n hY U x).scale c :=
    (Y.twistEquiv n hY U).apply_symm_apply _
  have hn {U V : Opens S.space} (h : U ≤ V) (x) :
      l U ((Y.twistSheaf n hY).restrict h x) = (Y.twistSheaf n hY).restrict h (l V x) :=
    (Y.twistEquiv n hY U).injective (by
      rw [hl, twistEquiv_restrict, twistEquiv_restrict, hl]
      rfl)
  { app := fun U => (l U).restrictScalars ℝ
    continuous := (hasBases_twistSheaf hY n).continuous_semilinear (f := .id S)
      (W := Y.twistSheaf n hY) (fun U => (l U).toAddMonoidHom) hn fun U => (l U).map_smul
    natural := hn
    map_smul := fun U => (l U).map_smul
    map_parity := fun U x => (Y.twistEquiv n hY U).injective <| by
      refine (hl _).trans (Eq.trans ?_ ((twistEquiv_parity _ _ _).trans
        (congrArg TwistSection.parity (hl x))).symm)
      rw [twistEquiv_parity]
      exact TwistSection.ext fun {T k} φ h => (mul_smul_comm _ _ _).symm.trans
        (congrArg (_ * ·) (map_smul (T.functions ⊤).parity _ _).symm) }

theorem twistEquiv_countOperator (x : (Y.twistSheaf n hY).sections U) :
    Y.twistEquiv n hY U ((countOperator hY n c).app U x) = (Y.twistEquiv n hY U x).scale c :=
  (Y.twistEquiv n hY U).apply_symm_apply _

theorem countOperator_map {Y' : OddFamily S'} (hY' : IsProperMap Y'.proj.toContinuousMap)
    {f : Hom S' S} {h : Isometry f Y' Y} (hh : h.IsFibrewise) (x : (Y.twistSheaf n hY).sections U) :
    (countOperator hY' n c).app _ ((h.twistMap hY' hY n hh).app U x) =
      (h.twistMap hY' hY n hh).app U ((countOperator hY n c).app U x) :=
  (Y'.twistEquiv n hY' _).injective (by
    rw [twistEquiv_countOperator, twistEquiv_twistMap', twistEquiv_twistMap',
      twistEquiv_countOperator]
    rfl)

theorem countOperator_union {Y₁ Y₂ : OddFamily S} (hY₁ : IsProperMap Y₁.proj.toContinuousMap)
    (hY₂ : IsProperMap Y₂.proj.toContinuousMap) {i₁ : Isometry (.id S) Y₁ Y}
    {i₂ : Isometry (.id S) Y₂ Y} (hc : ∀ k l, c (k + l) = c k * c l)
    (h : Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap))
    (x : (Y₁.twistSheaf n hY₁).sections U) (y : (Y₂.twistSheaf n hY₂).sections U) :
    (countOperator hY n c).app U ((twistMul hY hY₁ hY₂ n i₁ i₂ h).app U x y) =
      (twistMul hY hY₁ hY₂ n i₁ i₂ h).app U ((countOperator hY₁ n c).app U x)
        ((countOperator hY₂ n c).app U y) := by
  refine (Y.twistEquiv n hY U).injective ((TwistSection.existsUnique_isProduct hY₁ hY₂ h _ _).unique
    (fun {T k₁ k₂} φ₁ φ₂ φ h₁ h₂ hφ e₁ e₂ => ?_) (isProduct_twistMul hY hY₁ hY₂ n h _ _))
  rw [twistEquiv_countOperator, twistEquiv_countOperator, twistEquiv_countOperator]
  refine (congrArg (_ • ·) (isProduct_twistMul hY hY₁ hY₂ n h x y φ₁ φ₂ φ h₁ h₂ hφ e₁ e₂)).trans ?_
  have hp : Function.Commute (T.functions ⊤).parity (c k₂ • ·) := fun b => map_smul _ _ b
  rw [hc, ← smul_mul_smul_comm]
  exact congrArg (_ * ·) (hp.iterate_left _ _).symm

theorem countOperator_one (hc : c 0 = 1) (h : IsEmpty Y.total.space) :
    (countOperator hY n c).app ⊤ (Y.twistOne n hY h) = Y.twistOne n hY h := by
  refine (Y.twistEquiv n hY ⊤).injective (TwistSection.ext fun {T k} φ hφ =>
    eq_of_onGlobal_incl fun t => ⟨⊤, trivial, congrArg _ ?_⟩)
  obtain rfl : k = 0 := Nat.eq_zero_of_not_pos fun hk =>
    h.false ((φ.map ⟨0, hk⟩).map.toContinuousMap t)
  rw [twistEquiv_countOperator]
  exact (congrArg (· • _) hc).trans (one_smul ℝ _)

/-- The action of the sections of `T^0` on functions that multiplies by `c k` over `k`
components. -/
def countAction (c : ℕ → ℝ) :
    ModuleSheaf.Bilinear (Y.twistSheaf 0 hY) (functionsSheaf S) (functionsSheaf S) :=
  (mulBilinear S).precomp (pairingOperator hY (parity_countSection c Y)) (.id _)

theorem countAction_map {Y' : OddFamily S'} (hY' : IsProperMap Y'.proj.toContinuousMap)
    {f : Hom S' S} {h : Isometry f Y' Y} (hh : h.IsFibrewise) (x : (Y.twistSheaf 0 hY).sections U)
    (e : (functionsSheaf S).sections U) : (pullbackMap f).app U ((countAction hY c).app U x e) =
      (countAction hY' c).app _ ((h.twistMap hY' hY 0 hh).app U x) ((pullbackMap f).app U e) := by
  refine (map_mul (f.pullback U).toAlgHom _ _).trans (congrArg
    (fun a : S'.functions (Opens.comap f.toContinuousMap U) => a * f.pullback U e) ?_)
  exact (pairingOperator_twistMap hY hY' hh (parity_countSection c Y) (parity_countSection c Y')
    (fun _ => rfl) x).symm

theorem countAction_union {Y₁ Y₂ : OddFamily S} (hY₁ : IsProperMap Y₁.proj.toContinuousMap)
    (hY₂ : IsProperMap Y₂.proj.toContinuousMap) {i₁ : Isometry (.id S) Y₁ Y}
    {i₂ : Isometry (.id S) Y₂ Y} (hc : ∀ k l, c (k + l) = c k * c l)
    (h : Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap))
    (x : (Y₁.twistSheaf 0 hY₁).sections U) (y : (Y₂.twistSheaf 0 hY₂).sections U)
    (e : (functionsSheaf S).sections U) :
    (countAction hY c).app U ((twistMul hY hY₁ hY₂ 0 i₁ i₂ h).app U x y) e =
      (countAction hY₁ c).app U x ((countAction hY₂ c).app U y e) :=
  (congrArg (fun a : S.functions U => a * (show S.functions U from e))
    (pairingOperator_twistMul hY hY₁ hY₂ h (parity_countSection c Y₁) (parity_countSection c Y₂)
      (parity_countSection c Y) (fun {_ k l} _ _ _ _ _ =>
        (congrArg _ (hc k l)).trans (map_mul (algebraMap ℝ _) _ _)) x y)).trans
          (mul_assoc (G := S.functions U) _ _ _)

theorem countAction_one (hc : c 0 = 1) (h : IsEmpty Y.total.space)
    (e : (functionsSheaf S).sections U) : (countAction hY c).app U
      ((Y.twistSheaf 0 hY).restrict le_top (Y.twistOne 0 hY h)) e = e := by
  refine (congrArg (fun a : S.functions U => a * (show S.functions U from e))
    (((pairingOperator hY _).natural le_top _).trans ((congrArg _
      (pairingOperator_twistOne hY h _ fun _ => (congrArg _ hc).trans (map_one _))).trans
        (restrict_one U)))).trans (one_mul (M := S.functions U) _)

/-- The section with coefficient one in a frame of `k` lines multiplies by `c k`. -/
theorem countAction_frameSection {k : ℕ} (φ : Y.Frame S k) (hφ : φ.base = .id S)
    (e : (functionsSheaf S).sections ⊤) : (countAction hY c).app ⊤ (frameSection hY 0 φ hφ) e =
      algebraMap ℝ (S.functions ⊤) (c k) * (show S.functions ⊤ from e) := by
  obtain ⟨⟨f, m⟩, h⟩ := φ
  obtain rfl : f = .id S := hφ
  refine congrArg (fun a : S.functions ⊤ => a * (show S.functions ⊤ from e)) ?_
  refine (S.restrict_refl _ _).symm.trans ((pullTo_pairingOperator hY (parity_countSection c Y)
    (frameSection hY 0 ⟨⟨.id S, m⟩, h⟩ rfl) ⟨⟨.id S, m⟩, h⟩ le_rfl).trans ?_)
  exact (congrArg (· * _) (coeff_frameSection hY 0 _ rfl)).trans (one_mul _)

/-- The coordinate of a function with respect to one is the function itself. -/
theorem coordinate_functionsSheaf (a : S.functions ⊤) :
    (isFreeOn_functionsSheaf S).coordinate.app ⊤ a = a :=
  (mul_one (M := S.functions ⊤) _).symm.trans ((congrArg (fun b : S.functions ⊤ =>
    (show S.functions ⊤ from _) * b) (restrict_one ⊤).symm).trans
      ((isFreeOn_functionsSheaf S).coordinate_smul (U := ⊤) a))

theorem coordinate_countAction {k : ℕ} (φ : Y.Frame S k) (hφ : φ.base = .id S) :
    (isFreeOn_functionsSheaf S).coordinate.app ⊤ ((countAction hY c).app ⊤
      (frameSection hY 0 φ hφ) (1 : S.functions ⊤)) = algebraMap ℝ (S.functions ⊤) (c k) :=
  (coordinate_functionsSheaf _).trans ((countAction_frameSection hY φ hφ _).trans
    (mul_one (algebraMap ℝ (S.functions ⊤) (c k))))

end Supermanifold.OddFamily

end
