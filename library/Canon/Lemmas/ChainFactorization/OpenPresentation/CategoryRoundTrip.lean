/-
The extended category of the open theory of an extended category.
-/
import Canon.ChainFactorization.TCFT.ExtendedCategory
import Canon.Lemmas.ChainFactorization.OpenPresentation.CalabiYauTheory
import Canon.Lemmas.ChainFactorization.OpenPresentation.GeneratorValues

/-!
# From extended categories to theories and back

The extended category of the open theory of an extended category has at a sequence of intervals
the complex of the intervals of the boundary object of that sequence, which are that sequence.
The values of the generators show that this identification respects all of the structure.

## Main definitions

* `ChainFactorization.categoryRoundTrip`: the natural quasi-isomorphism to the identity.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory TheoryCalabiYau
open scoped TensorProduct

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}
  (Φ : UnitalExtendedCalabiYau.{u, u, u} K L d)

/-- An extended category at a sequence of intervals, from the intervals of its boundary object. -/
def readIntervals (α : List (L × L)) :
    Φ.obj (openIntervals (openBoundary α)) →ₗ[K] Φ.obj α :=
  Φ.perm (IntervalPerm.ofEq (openIntervals_openBoundary α))

/-- Reading undoes the identification. -/
theorem readIntervals_ofEq (α : List (L × L)) (x : Φ.obj α) :
    readIntervals Φ α (Φ.perm (IntervalPerm.ofEq (openIntervals_openBoundary α).symm) x) = x := by
  rw [readIntervals, Φ.perm_ofEq_trans, Φ.perm_ofEq_self]

/-- The identification undoes reading. -/
theorem ofEq_readIntervals (α : List (L × L)) (x : Φ.obj (openIntervals (openBoundary α))) :
    Φ.perm (IntervalPerm.ofEq (openIntervals_openBoundary α).symm) (readIntervals Φ α x) = x := by
  rw [readIntervals, Φ.perm_ofEq_trans, Φ.perm_ofEq_self]

/-- The weight of a disc is a sign. -/
theorem weight_mul_weight (g : Disc L) : g.weight * g.weight = 1 := by
  cases g <;> simp [Disc.weight, ← Units.val_mul]

/-- Reading the intervals is a morphism of extended categories. -/
def roundTripMap :
    (extendedCategory K d L).obj ((calabiYauToOpenTCFT K d L).obj Φ) ⟶ Φ where
  app := readIntervals Φ
  app_mem h := Φ.perm_mem _ h
  d_app x := (Φ.d_perm _ x).symm
  app_perm {α β} σ x := by
    conv_lhs => rw [← ofEq_readIntervals Φ α x]
    show readIntervals Φ β (valueChains Φ rfl rfl (surfaceRelabel K d σ.boundaryIso) _) = _
    rw [surfaceRelabel, valueChains_boundaryIso, readIntervals_ofEq]
    rfl
  app_comparison {α β} x y := by
    conv_lhs => rw [← ofEq_readIntervals Φ α x, ← ofEq_readIntervals Φ β y]
    show readIntervals Φ (α ++ β) (valueChains Φ rfl rfl (surfaceRelabel K d (appendIso α β))
      (unionMap Φ (openBoundary α) (openBoundary β) (_ ⊗ₜ _))) = _
    rw [surfaceRelabel, valueChains_appendIso_unionMap, readIntervals_ofEq]
    rfl
  app_act g α x := by
    conv_lhs => rw [← ofEq_readIntervals Φ (α ++ g.source) x]
    show readIntervals Φ (α ++ g.target)
      ((g.weight : K) • valueChains Φ rfl rfl (chainClass K d (g.cellBeside α)) _) = _
    rw [valueChains_cellBeside, ← Int.cast_smul_eq_zsmul K, smul_smul, ← Int.cast_mul,
      weight_mul_weight, Int.cast_one, one_smul, readIntervals_ofEq]
    rfl

variable (K d L) in
/-- The extended category of the open theory of an extended category is that category. -/
def categoryRoundTrip :
    calabiYauToOpenTCFT K d L ⋙ extendedCategory K d L ⟶ 𝟭 _ where
  app Φ := roundTripMap Φ
  naturality _ _ f := UnitalExtendedCalabiYau.Hom.ext (funext fun _ => LinearMap.ext fun x =>
    (f.app_perm _ x).symm)

/-- Reading the intervals is a quasi-isomorphism. -/
theorem quasiIso_categoryRoundTrip :
    UnitalExtendedCalabiYau.quasiIso ((categoryRoundTrip K d L).app Φ) :=
  fun α => isHomologyIso_perm_ofEq Φ (openIntervals_openBoundary α)

end ChainFactorization

end
