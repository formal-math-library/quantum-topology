import Canon.Lemmas.DerivedGeometry.ProperPushforward.ExchangeFactorisation
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Truncations approximate maps into bounded below objects

For a t-structure, a map into a bounded below object factors uniquely through every truncation
`X ⟶ τ^{≥ n} X` with `n` negative enough, and the same stays true after applying an exact functor
that is right t-exact up to a shift. So for a proper map `f'`, whose pushforward has finite
cohomological amplitude, the truncations of a pullback satisfy the hypotheses of
`ProperPushforward.Factorisation.eqvGen_of_value_eq`.

## Main results

* `ProperPushforward.eventually_bijective_truncGEπ_comp`: maps out of truncations.
* `ProperPushforward.eventually_bijective_map_truncGEπ_comp`: maps out of their images.
-/

namespace ProperPushforward

open CategoryTheory Filter Limits Pretriangulated Triangulated

variable {B C : Type*} [Category* B] [Category* C] [Preadditive B] [Preadditive C]
  [HasZeroObject B] [HasZeroObject C] [HasShift B ℤ] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated B] [Pretriangulated C] (t : TStructure B) (t' : TStructure C)

/-- A map into a bounded below object factors uniquely through every low enough truncation. -/
theorem eventually_bijective_truncGEπ_comp (X b : B) (hb : t.plus b) :
    ∀ᶠ n in atBot, Function.Bijective fun h : (t.truncGE n).obj X ⟶ b =>
      (t.truncGEπ n).app X ≫ h := by
  obtain ⟨m, hm⟩ := hb
  filter_upwards [eventually_le_atBot m] with n hn
  have : t.IsGE b n := t.isGE_of_ge b n m hn
  exact ⟨fun f g h => t.from_truncGE_obj_ext h,
    fun f => ⟨t.descTruncGE f n, t.π_descTruncGE f n⟩⟩

variable (F : B ⥤ C) [F.CommShift ℤ] [F.IsTriangulated]

/-- If an exact functor sends objects `≤ n` to objects `≤ n + N`, then a map out of `F X` into a
bounded below object factors uniquely through `F` of every low enough truncation of `X`. -/
theorem eventually_bijective_map_truncGEπ_comp (N : ℤ)
    (hF : ∀ (Y : B) (n : ℤ), t.le n Y → t'.le (n + N) (F.obj Y)) (X : B) (c : C)
    (hc : t'.plus c) :
    ∀ᶠ n in atBot, Function.Bijective fun u : F.obj ((t.truncGE n).obj X) ⟶ c =>
      F.map ((t.truncGEπ n).app X) ≫ u := by
  obtain ⟨m, hm⟩ := hc
  filter_upwards [eventually_le_atBot (m - N - 1)] with n hn
  let T := F.mapTriangle.obj ((t.triangleLTGE n).obj X)
  have hT : T ∈ distTriang C := F.map_distinguished _ (t.triangleLTGE_distinguished n X)
  have h₁ : t'.IsLE T.obj₁ (n - 1 + N) := ⟨hF _ _ (t.le_of_isLE ((t.truncLT n).obj X) (n - 1))⟩
  have hz : ∀ g : T.obj₁ ⟶ c, g = 0 := fun g => t'.zero g (n - 1 + N) m (by lia)
  have : t'.IsLE (T.obj₁⟦(1 : ℤ)⟧) (n - 1 + N - 1) :=
    t'.isLE_shift T.obj₁ (n - 1 + N) 1 (n - 1 + N - 1) (by lia)
  refine ⟨fun u v huv => ?_, fun u => ?_⟩
  · have h₂ : F.map ((t.truncGEπ n).app X) ≫ (u - v) = 0 := by
      rw [Preadditive.comp_sub, sub_eq_zero]
      exact huv
    obtain ⟨w, hw⟩ := Triangle.yoneda_exact₃ T hT (u - v) h₂
    refine sub_eq_zero.1 (hw.trans ?_)
    rw [t'.zero w (n - 1 + N - 1) m (by lia)]
    exact comp_zero
  · obtain ⟨w, hw⟩ := Triangle.yoneda_exact₂ T hT u (hz _)
    exact ⟨w, hw.symm⟩

end ProperPushforward
