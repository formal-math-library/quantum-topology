/-
The weight gradings of the rings of intersections of charts.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Overlap
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Scaling
import Canon.Lemmas.RingTheory.LaurentCoaction

/-!
# Weights on charts

Integers `e (b, j)` growing by a constant along each block make the torus act on chains by scaling
the coordinate `(b, j)` with `t ^ e (b, j)`.  Every chart is stable, so the rings of intersections
of charts are graded, compatibly with the restriction maps; the entry `(c, r)` of a frame matrix
at `s` is scaled by `t ^ (e c - e (s r))`.

## Main results

* `CautisKamnitzer.Chain.IsFramedBy.scale`: charts are stable.
* `CautisKamnitzer.Chain.IsUniversalFor.exists_isCoaction`: the coaction, hence the grading.
* `CautisKamnitzer.Chain.IsUniversalFor.coaction_natural`: restriction respects it.
-/

noncomputable section

open LaurentPolynomial LaurentCoaction

namespace CautisKamnitzer

variable {A R R' : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R] [CommRing R']
  [Algebra ℂ R'] {N n : ℕ} {e : Fin 2 × Fin N → ℤ}

/-- The exponents grow by `d` along each block. -/
def IsWeight (e : Fin 2 × Fin N → ℤ) (d : ℤ) : Prop :=
  ∀ (b : Fin 2) (j : Fin N) (h : (j : ℕ) + 1 < N), e (b, ⟨j + 1, h⟩) = e (b, j) + d

/-- Powers of a unit with such exponents commute with `z` up to a unit. -/
theorem IsWeight.isShiftCompatible {d : ℤ} (he : IsWeight e d) {A : Type} [CommRing A] (t : Aˣ) :
    IsShiftCompatible (fun i => t ^ e i) (t ^ d) := fun b j h => by
  show t ^ e (b, ⟨j + 1, h⟩) = t ^ d * t ^ e (b, j)
  rw [he b j h, ← zpow_add, add_comm]

/-- The exponents `2(j+1)` and `2j` of the targets' action on `e_{j+1}` and `f_{j+1}`. -/
theorem isWeight_standard (N : ℕ) :
    IsWeight (fun i : Fin 2 × Fin N => 2 * (i.2 : ℤ) + 2 - 2 * (i.1 : ℕ)) 2 := fun b j h => by
  simp only [Nat.cast_add, Nat.cast_one]
  ring

namespace Chain

/-- The scaled chain lies in the same charts. -/
theorem IsFramedBy.scale {A : Type} [CommRing A] {u : Fin 2 × Fin N → Aˣ} {c : Aˣ}
    (hu : IsShiftCompatible u c) {L : Chain A N n} {s : Frame N n} (h : L.IsFramedBy s) :
    (L.scale hu).IsFramedBy s := fun i => by
  obtain ⟨M, hM⟩ := h i
  have hone (r r' : Fin (i : ℕ)) : M (s i r) r' = (1 : Matrix _ _ A) r r' := by
    rw [← hM.1]; rfl
  refine ⟨Matrix.of fun x r => (u x : A) * M x r * ((u (s i r))⁻¹ : Aˣ), ?_, le_antisymm ?_ ?_⟩
  · ext r r'
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, hone]
    rcases eq_or_ne r r' with rfl | hne
    · rw [Matrix.one_apply_eq, mul_one, Units.mul_inv]
    · rw [Matrix.one_apply_ne hne, mul_zero, zero_mul]
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨fun r => (u (s i r) : A) * v (s i r), funext fun x => ?_⟩
    have h1 := congrFun (hM.mem_iff.1 hv) x
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply] at h1
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      LinearEquiv.coe_coe, scaleEquiv_apply]
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc ((u x : A) * M x r), ← mul_assoc (((u (s i r))⁻¹ : Aˣ) : A), Units.inv_mul,
      one_mul, mul_assoc]
  · rintro _ ⟨a, rfl⟩
    refine ⟨_, hM.mulVec_mem fun r => ((u (s i r))⁻¹ : Aˣ) * a r, funext fun x => ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      LinearEquiv.coe_coe, scaleEquiv_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring

/-- Scaling by equal units gives equal chains. -/
theorem scale_congr {A : Type} [CommRing A] {u u' : Fin 2 × Fin N → Aˣ} {c c' : Aˣ}
    (hu : IsShiftCompatible u c) (hu' : IsShiftCompatible u' c') (h : u = u') (L : Chain A N n) :
    L.scale hu = L.scale hu' := by
  subst h
  rfl

/-- The base change of a chain scaled by powers of a unit. -/
theorem scale_zpow_map {A B : Type} [CommRing A] [CommRing B] {d : ℤ} (he : IsWeight e d)
    (t : Aˣ) (L : Chain A N n) (f : A →+* B) :
    (L.scale (he.isShiftCompatible t)).map f =
      (L.map f).scale (he.isShiftCompatible (Units.map (f : A →* B) t)) := by
  have h' : IsShiftCompatible (fun i => Units.map (f : A →* B) (t ^ e i))
      (Units.map (f : A →* B) (t ^ d)) := fun b j h => by
    show Units.map (f : A →* B) (t ^ e (b, ⟨j + 1, h⟩)) = _
    rw [show t ^ e (b, ⟨j + 1, h⟩) = t ^ d * t ^ e (b, j) from he.isShiftCompatible t b j h,
      map_mul]
  rw [scale_map (he.isShiftCompatible t) L f h']
  exact scale_congr _ _ (funext fun i => map_zpow _ _ _) _

namespace IsUniversalFor

variable {S T : Finset (Frame N n)} {U : Chain R N n} {d : ℤ}

/-- **The weight coaction.** There is exactly one map to Laurent polynomials classifying the
universal chain scaled by `T`, and it is a coaction. -/
theorem exists_isCoaction (hU : U.IsUniversalFor S) (he : IsWeight e d) :
    ∃ ρ : R →ₐ[ℂ] R[T;T⁻¹],
      U.map ρ.toRingHom = (U.map C).scale (he.isShiftCompatible (unitT R)) ∧ IsCoaction ρ := by
  obtain ⟨ρ, hρ, -⟩ := hU.2 (R[T;T⁻¹]) ((U.map C).scale (he.isShiftCompatible (unitT R)))
    fun s hs => ((hU.1 s hs).map C).scale _
  have hkey {B : Type} [CommRing B] [Algebra ℂ B] (g : R →+* B) (x : Bˣ)
      (hg : g.comp (algebraMap ℂ R) = algebraMap ℂ B) (ψ : R →ₐ[ℂ] B)
      (hψ : ψ.toRingHom = (eval₂ g x).comp ρ.toRingHom) :
      U.map ψ.toRingHom = (U.map g).scale (he.isShiftCompatible x) := by
    rw [hψ, ← map_map, hρ, scale_zpow_map he, map_map]
    have h1 : (eval₂ g x).comp C = g := RingHom.ext fun r => eval₂_C g x r
    have h2 : Units.map (eval₂ g x : R[T;T⁻¹] →* B) (unitT R) = x := Units.ext <| by
      show eval₂ g x (unitT R : R[T;T⁻¹]) = x
      rw [coe_unitT, eval₂_T, zpow_one]
    rw [scale_congr _ _ (funext fun i => congrArg (fun y : Bˣ => y ^ e i) h2), h1]
  have halg {B : Type} [CommRing B] [Algebra ℂ B] (g : R →+* B) (x : Bˣ)
      (hg : g.comp (algebraMap ℂ R) = algebraMap ℂ B) :
      ∃ ψ : R →ₐ[ℂ] B, ψ.toRingHom = (eval₂ g x).comp ρ.toRingHom :=
    ⟨{ (eval₂ g x).comp ρ.toRingHom with
        commutes' := fun a => by
          show eval₂ g x (ρ (algebraMap ℂ R a)) = _
          rw [ρ.commutes, LaurentPolynomial.algebraMap_apply, eval₂_C, ← hg]
          rfl }, rfl⟩
  refine ⟨ρ, hρ, isCoaction_of_comp_eq (fun r => ?_) fun r => ?_⟩
  · obtain ⟨ψ, hψ⟩ := halg (RingHom.id R) 1 (RingHom.id_comp _)
    have h := hkey _ _ (RingHom.id_comp _) ψ hψ
    rw [map_id, scale_congr _ (show IsShiftCompatible (1 : Fin 2 × Fin N → Rˣ) 1 from
      fun _ _ _ => (one_mul _).symm) (funext fun i => one_zpow _), scale_one] at h
    exact (DFunLike.congr_fun hψ r).symm.trans
      (DFunLike.congr_fun (hU.algHom_ext (ψ := AlgHom.id ℂ R) (h.trans U.map_id.symm)) r)
  · have hg₁ : (C.comp ρ.toRingHom).comp (algebraMap ℂ R) = algebraMap ℂ (R[T;T⁻¹])[T;T⁻¹] :=
      RingHom.ext fun a => by
        show C (ρ (algebraMap ℂ R a)) = _
        rw [ρ.commutes]
        rfl
    have hg₂ : ((C : R[T;T⁻¹] →+* _).comp C).comp (algebraMap ℂ R) =
        algebraMap ℂ (R[T;T⁻¹])[T;T⁻¹] := RingHom.ext fun a => rfl
    let x : ((R[T;T⁻¹])[T;T⁻¹])ˣ := unitT R[T;T⁻¹]
    let y : ((R[T;T⁻¹])[T;T⁻¹])ˣ := Units.map (C : R[T;T⁻¹] →+* _) (unitT R)
    obtain ⟨ψ₁, hψ₁⟩ := halg _ x hg₁
    obtain ⟨ψ₂, hψ₂⟩ := halg _ (y * x) hg₂
    refine (DFunLike.congr_fun hψ₁ r).symm.trans (Eq.trans ?_ (DFunLike.congr_fun hψ₂ r))
    refine DFunLike.congr_fun (hU.algHom_ext ?_) r
    rw [hkey _ _ hg₁ ψ₁ hψ₁, hkey _ _ hg₂ ψ₂ hψ₂, ← map_map, hρ, scale_zpow_map he, map_map]
    rw [scale_scale (he.isShiftCompatible x) (he.isShiftCompatible y) (fun b j h => by
      show x ^ e (b, ⟨j + 1, h⟩) * y ^ e (b, ⟨j + 1, h⟩) =
        x ^ d * y ^ d * (x ^ e (b, j) * y ^ e (b, j))
      rw [← (Commute.all x y).mul_zpow, ← (Commute.all x y).mul_zpow,
        ← (Commute.all x y).mul_zpow]
      exact he.isShiftCompatible (x * y) b j h)]
    exact scale_congr _ _ (funext fun i => show x ^ e i * y ^ e i = (y * x) ^ e i by
      rw [← (Commute.all x y).mul_zpow, (Commute.all x y).eq]) _

/-- Restriction to a smaller intersection respects the coactions. -/
theorem coaction_natural {V : Chain R' N n} (hU : U.IsUniversalFor S) (he : IsWeight e d)
    {φ : R →ₐ[ℂ] R'} (hφ : U.map φ.toRingHom = V) {ρ : R →ₐ[ℂ] R[T;T⁻¹]}
    (hρ : U.map ρ.toRingHom = (U.map C).scale (he.isShiftCompatible (unitT R)))
    {ρ' : R' →ₐ[ℂ] R'[T;T⁻¹]}
    (hρ' : V.map ρ'.toRingHom = (V.map C).scale (he.isShiftCompatible (unitT R'))) (r : R) :
    ρ' (φ r) = eval₂ (C.comp φ.toRingHom) (unitT R') (ρ r) := by
  let g : R[T;T⁻¹] →+* R'[T;T⁻¹] := eval₂ (C.comp φ.toRingHom) (unitT R')
  let ψ : R →ₐ[ℂ] R'[T;T⁻¹] :=
    { g.comp ρ.toRingHom with
      commutes' := fun a => by
        show eval₂ (C.comp φ.toRingHom) (unitT R') (ρ (algebraMap ℂ R a)) = _
        rw [ρ.commutes, LaurentPolynomial.algebraMap_apply, eval₂_C]
        show C (φ (algebraMap ℂ R a)) = _
        rw [φ.commutes]
        rfl }
  refine DFunLike.congr_fun (hU.algHom_ext (φ := ρ'.comp φ) (ψ := ψ) ?_) r
  show U.map (ρ'.toRingHom.comp φ.toRingHom) = U.map (g.comp ρ.toRingHom)
  have hC : g.comp C = C.comp φ.toRingHom := RingHom.ext fun x => eval₂_C _ _ x
  have hT : Units.map (g : R[T;T⁻¹] →* R'[T;T⁻¹]) (unitT R) = unitT R' := Units.ext <| by
    show eval₂ (C.comp φ.toRingHom) (unitT R') (unitT R : R[T;T⁻¹]) = _
    rw [coe_unitT, eval₂_T, zpow_one]
  rw [← map_map, ← map_map, hφ, hρ', hρ, scale_zpow_map he, U.map_map C g, hC, ← map_map,
    hφ]
  exact (scale_congr _ _ (funext fun i => congrArg (fun y => y ^ e i) hT) _).symm

end IsUniversalFor

end Chain

end CautisKamnitzer
