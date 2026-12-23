/-
Generators of the twists of dimension 0|1.
-/
import Canon.Lemmas.Supergeometry.DomainMaps
import Canon.Lemmas.Supergeometry.FreeGenerator
import Canon.Lemmas.Supergeometry.TwistProductComm
import Canon.Lemmas.Supergeometry.TwistTensor

/-!
# Generators of the twists

On a family of closed manifolds of dimension `0|1` with a frame the twist `T^n` has the section
with coefficient one in the frame as a generator.  An isometry sends it to the generator of another
frame, up to the multiplier of the twist.

## Main results

* `Supermanifold.OddFamily.isFreeOn_frameSection`: the twist is free on a generator.
* `Supermanifold.OddFamily.twistMap_frameSection`: the pullback of a generator along an isometry.
* `Supermanifold.OddFamily.parity_frameSection`: the parity of a generator.
* `Supermanifold.OddFamily.twistMul_frameSection`: the product of two generators.
-/

open TopologicalSpace

noncomputable section

universe u

namespace Supermanifold.OddFamily

variable {S S' : Supermanifold.{u}} {n : ℤ} {Y : OddFamily S} {Y' : OddFamily S'} {k : ℕ}
  (hY : IsProperMap Y.proj.toContinuousMap) (hY' : IsProperMap Y'.proj.toContinuousMap)

theorem eq_of_coeff_eq {x y : (Y.twistSheaf n hY).sections ⊤} (φ : Y.Frame S k)
    (hφ : φ.base = .id S)
    (h : (Y.twistEquiv n hY ⊤ x).coeff φ = (Y.twistEquiv n hY ⊤ y).coeff φ) : x = y :=
  (Y.twistEquiv n hY ⊤).injective ((TwistSection.bijective_coeff n φ hφ).1 h)

theorem coeff_smul_frameSection (φ : Y.Frame S k) (hφ : φ.base = .id S) (a : S.functions ⊤) :
    (Y.twistEquiv n hY ⊤ (a • frameSection hY n φ hφ)).coeff φ = a := by
  rw [map_smul]
  refine (congrArg₂ (· * ·) ?_ (coeff_frameSection hY n φ hφ)).trans (mul_one a)
  obtain ⟨⟨f, m⟩, h⟩ := φ
  obtain rfl : f = .id S := hφ
  exact Hom.onGlobal_id_apply a

/-- The sections of the twist are the multiples of the generator. -/
theorem isFreeOn_frameSection (φ : Y.Frame S k) (hφ : φ.base = .id S) :
    (Y.twistSheaf n hY).IsFreeOn (frameSection hY n φ hφ) := by
  refine (isBasis_of_coeff_eq_one hY (φ.comp (S.incl ⊤)) (congrArg (Hom.comp · _) hφ)
    (h := le_rfl) ?_).isFreeOn
  rw [TwistSection.coeff_comp, coeff_frameSection]
  exact map_one (S.incl ⊤).onGlobal.toAlgHom

/-- The coefficients of a generator have no zeros. -/
theorem evalAt_coeff_ne_zero {x : (Y.twistSheaf n hY).sections ⊤}
    (hx : (Y.twistSheaf n hY).IsFreeOn x) {T : Supermanifold.{u}} (φ : Y.Frame T k) (t : T.space) :
    T.evalAt (⟨t, trivial⟩ : (⊤ : Opens T.space)) ((Y.twistEquiv n hY ⊤ x).coeff φ) ≠ 0 := by
  obtain ⟨N, y, ht, hy⟩ := exists_isGenerator hY n (φ.base.toContinuousMap t)
  obtain ⟨a, ha⟩ := (hx.bijective N).2 y
  rw [LinearMap.toSpanSingleton_apply] at ha
  subst ha
  let W := Opens.comap φ.base.toContinuousMap N
  have hW : (φ.comp (T.incl W)).IsOver N := fun w _ => w.2
  let ε := (T.sub W).evalAt (⟨⟨t, ht⟩, trivial⟩ : (⊤ : Opens W))
  have hε : (Y.twistEquiv n hY N (a • (Y.twistSheaf n hY).restrict le_top x)).coeff _ hW =
      (φ.comp (T.incl W)).base.pullTo hW a *
        (T.incl W).onGlobal ((Y.twistEquiv n hY ⊤ x).coeff φ) := by
    refine (congrArg (fun s => TwistSection.coeff s _ hW) (map_smul (Y.twistEquiv n hY N)
      (show S.functions N from a) ((Y.twistSheaf n hY).restrict le_top x))).trans
        (congrArg (_ * ·) ?_)
    rw [twistEquiv_restrict]
    exact (Y.twistEquiv n hY ⊤ x).coeff_comp φ (T.incl W)
  intro h
  have h' : ε ((T.incl W).onGlobal ((Y.twistEquiv n hY ⊤ x).coeff φ)) = 0 :=
    (evalAt_onGlobal (T.incl W) _ (⟨t, ht⟩ : W)).trans h
  have e := (hy _ hW).map ε
  rw [hε, map_mul, h', mul_zero] at e
  exact not_isUnit_zero e

/-- The pullback of a generator along an isometry is a generator times the multiplier. -/
theorem twistMap_frameSection {f : Hom S' S} {h : Isometry f Y' Y} (hh : h.IsFibrewise)
    (φ' : Y'.Frame S' k) (hφ' : φ'.base = .id S') (φ : Y.Frame S k) (hφ : φ.base = .id S)
    (σ : Equiv.Perm (Fin k)) (e : Fin k → Isometry f (line S') (line S))
    (he : ∀ i, h.map.comp (φ'.map i).map = (φ.map (σ i)).map.comp (e i).map) :
    (h.twistMap hY' hY n hh).app ⊤ (frameSection hY n φ hφ) =
      multiplier n σ e • frameSection hY' n φ' hφ' := by
  refine eq_of_coeff_eq hY' φ' hφ' (Eq.trans ?_ (coeff_smul_frameSection hY' φ' hφ' _).symm)
  refine (twistEquiv_twistMap hY' hY n h hh ⊤ _ φ' (hh.frame φ') ⟨rfl, fun _ => rfl⟩ le_rfl
    le_rfl).trans ?_
  refine (TwistSection.coeff_change _ φ (hh.frame φ') f σ e ?_ he).trans ?_
  · rw [hφ]
    exact congrArg f.comp hφ'
  · rw [coeff_frameSection]
    exact (congrArg (_ * ·) (map_one f.onGlobal.toAlgHom)).trans (mul_one _)

/-- The generator of a frame with `k` lines has the parity of `n k`. -/
theorem parity_frameSection (φ : Y.Frame S k) (hφ : φ.base = .id S) :
    (Y.twistSheaf n hY).parity ⊤ (frameSection hY n φ hφ) =
      ((-1 : S.functions ⊤) ^ (n.natAbs * k)) • frameSection hY n φ hφ := by
  refine eq_of_coeff_eq hY φ hφ (Eq.trans ?_ (coeff_smul_frameSection hY φ hφ _).symm)
  rw [twistEquiv_parity]
  refine (congrArg (fun a => _ * (S.functions ⊤).parity a) (coeff_frameSection hY n φ hφ)).trans ?_
  rw [map_one, mul_one]

/-- On a disjoint union the product of the generators of frames of the parts is the generator of the
frame made up of them. -/
theorem twistMul_frameSection {Y₁ Y₂ : OddFamily S} (hY₁ : IsProperMap Y₁.proj.toContinuousMap)
    (hY₂ : IsProperMap Y₂.proj.toContinuousMap) {i₁ : Isometry (.id S) Y₁ Y}
    {i₂ : Isometry (.id S) Y₂ Y}
    (h : Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap)) {k₁ k₂ : ℕ}
    (φ₁ : Y₁.Frame S k₁) (hφ₁ : φ₁.base = .id S) (φ₂ : Y₂.Frame S k₂) (hφ₂ : φ₂.base = .id S)
    (φ : Y.Frame S (k₁ + k₂)) (hφ : φ.base = .id S) (h₁ : φ₁.IsImage i₁ (Fin.castAdd k₂) φ)
    (h₂ : φ₂.IsImage i₂ (Fin.natAdd k₁) φ) :
    (twistMul hY hY₁ hY₂ n i₁ i₂ h).app ⊤ (frameSection hY₁ n φ₁ hφ₁) (frameSection hY₂ n φ₂ hφ₂) =
      frameSection hY n φ hφ := by
  refine eq_of_coeff_eq hY φ hφ (Eq.trans ?_ (coeff_frameSection hY n φ hφ).symm)
  refine (isProduct_twistMul hY hY₁ hY₂ n h _ _ φ₁ φ₂ φ le_rfl le_rfl le_rfl h₁ h₂).trans ?_
  refine (congrArg₂ (fun a b => a * (S.functions ⊤).parity^[n.natAbs * k₁] b)
    (coeff_frameSection hY₁ n φ₁ hφ₁) (coeff_frameSection hY₂ n φ₂ hφ₂)).trans ?_
  exact (one_mul _).trans (Function.iterate_fixed (map_one _) _)

end Supermanifold.OddFamily

end
