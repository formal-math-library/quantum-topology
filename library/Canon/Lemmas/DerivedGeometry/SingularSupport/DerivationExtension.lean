import Canon.DerivedGeometry.DG.HomBaseChange
import Canon.Lemmas.DerivedGeometry.DGHom.Derivation
import Canon.Lemmas.DerivedGeometry.SingularSupport.CellOperators

/-!
# Extending odd derivations to odd cells

An odd derivation of a connective algebra extends to an extension by cells of degree one attached
along functions, with arbitrary functions as values on the cells, and a null homotopy of a power
of its operator on a semifree module base changes to the extension.

* `DerivedGeometry.CellExtension.exists_oddDerivation_extension`: the extension;
* `DerivedGeometry.SemifreeModule.exists_homotopy_chiMap_baseChange`: the null homotopy.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k]

namespace CellExtension

variable [Algebra ℚ k] {B : CommDGAlgCat.{u} k} (E : CellExtension B)

/-- **Extension to odd cells.** An odd derivation extends with given functions as the values on
odd cells attached along functions. -/
theorem exists_oddDerivation_extension (hB : ∀ e : ℤ, e < 0 → ∀ a ∈ B.obj.deg e, a = 0)
    (hn : ∀ i, E.degree i = 1) (g : E.Index → B.obj.carrier) (hg : ∀ i, g i ∈ B.obj.deg 0)
    (hval : ∀ i, E.val i = FreeExtension.monomial B E.degree 0 (g i))
    (δ : oddDerivations B.obj) (c : E.Index → B.obj.carrier) (hc : ∀ i, c i ∈ B.obj.deg 0) :
    ∃ δ' : oddDerivations E.total.obj,
      (∀ a, δ'.1 (E.incl.hom.toAlgHom a) = E.incl.hom.toAlgHom (δ.1 a)) ∧
        ∀ i, δ'.1 (E.gen i) = E.incl.hom.toAlgHom (c i) := by
  classical
  let v : E.Index → FreeExtension B E.degree := fun i => FreeExtension.monomial B E.degree 0 (c i)
  have hv : ∀ i, v i ∈ FreeExtension.deg B E.degree ((E.degree i : ℤ) - 1) := fun i =>
    FreeExtension.monomial_mem_deg (hc i) (by rw [hn i]; simp)
  let D : FreeExtension B E.degree →ₗ[k] FreeExtension B E.degree :=
    FreeExtension.mapCoeff E.degree δ.1 + FreeExtension.contraction hv
  have hD : ∀ q, D q = FreeExtension.mapCoeff E.degree δ.1 q + FreeExtension.contraction hv q :=
    fun q => LinearMap.add_apply _ _ _
  have hmem : ∀ {N : ℤ} {p : FreeExtension B E.degree}, p ∈ FreeExtension.deg B E.degree N →
      D p ∈ FreeExtension.deg B E.degree (N - 1) := fun hp => by
    rw [hD]
    exact add_mem (FreeExtension.mapCoeff_mem hp) (FreeExtension.contraction_mem hv hp)
  have hmul : ∀ {N : ℤ} {p : FreeExtension B E.degree} (q : FreeExtension B E.degree),
      p ∈ FreeExtension.deg B E.degree N →
        D (p * q) = D p * q + (N.negOnePow : ℤ) • (p * D q) := fun q hp => by
    simp only [hD, FreeExtension.mapCoeff_mul δ q hp, FreeExtension.contraction_mul hv q hp,
      add_mul, mul_add, smul_add]
    abel
  have hδg : ∀ i, δ.1 (g i) = 0 := fun i => hB (0 - 1) (by norm_num) _ (δ.2.1 (hg i))
  have hdc : ∀ i, B.obj.d (c i) = 0 := fun i => hB (0 - 1) (by norm_num) _ (B.obj.d_mem (hc i))
  have hanti : ∀ p, D (FreeExtension.deriv E.val_mem p) + FreeExtension.deriv E.val_mem (D p) = 0 :=
    fun p => by
    let K : FreeExtension B E.degree →ₗ[k] FreeExtension B E.degree :=
      D ∘ₗ FreeExtension.deriv E.val_mem + FreeExtension.deriv E.val_mem ∘ₗ D
    change K p = 0
    refine FreeExtension.eq_zero_of_leibniz K 0 (fun {N p} q hp => ?_) (fun a => ?_)
      (s := Set.univ) (fun i _ => ?_) (FreeExtension.mem_monomialsIn_univ p)
    · simp only [K, LinearMap.add_apply, LinearMap.comp_apply, zero_mul, Int.negOnePow_zero,
        Units.val_one, one_smul, FreeExtension.deriv_mul E.val_mem q hp, hmul q hp, map_add,
        map_zsmul, FreeExtension.deriv_mul E.val_mem q (hmem hp),
        FreeExtension.deriv_mul E.val_mem _ hp, hmul q (FreeExtension.deriv_mem E.val_mem hp),
        hmul _ hp, smul_add, smul_smul, ← Units.val_mul, Int.units_mul_self, Int.negOnePow_sub,
        Int.negOnePow_one, mul_add, add_mul, mul_neg, mul_one, Units.val_neg, neg_smul]
      abel
    · simp only [K, LinearMap.add_apply, LinearMap.comp_apply, FreeExtension.deriv_coeff, hD,
        FreeExtension.mapCoeff_monomial, FreeExtension.contraction_coeff, add_zero, δ.2.2.2,
        map_neg, neg_add_cancel]
    · simp only [K, LinearMap.add_apply, LinearMap.comp_apply, FreeExtension.deriv_gen, hval, hD,
        FreeExtension.mapCoeff_monomial, FreeExtension.contraction_coeff, add_zero, hδg, map_zero,
        zero_add, FreeExtension.contraction_gen, v]
      rw [FreeExtension.gen, FreeExtension.mapCoeff_monomial, oddDerivations_one, map_zero,
        zero_add, FreeExtension.deriv_coeff, hdc, map_zero]
  let D' : E.total.obj.carrier →ₗ[k] E.total.obj.carrier := D
  have hmul' : ∀ a b : E.total.obj.carrier,
      D' (a * b) = D' a * b + Twist.twist E.total.obj a * D' b := fun a b => by
    induction a using DirectSum.Decomposition.inductionOn E.total.obj.deg with
    | zero => simp
    | add u v hu hv =>
      simp only [add_mul, map_add, hu, hv]
      abel
    | @homogeneous N u =>
      rw [Twist.twist_apply u.2, smul_mul_assoc]
      exact hmul b u.2
  refine ⟨⟨D', fun {n a} ha => hmem ha, hmul', fun a => eq_neg_of_add_eq_zero_left (hanti a)⟩,
    fun a => (hD _).trans ?_, fun i => (hD _).trans ?_⟩
  · rw [show (E.incl.hom.toAlgHom a : FreeExtension B E.degree) =
      FreeExtension.monomial B E.degree 0 a from rfl, FreeExtension.mapCoeff_monomial,
      FreeExtension.contraction_coeff, add_zero]
    rfl
  · rw [show (E.gen i : FreeExtension B E.degree) = FreeExtension.gen B E.degree i from rfl,
      FreeExtension.contraction_gen, FreeExtension.gen, FreeExtension.mapCoeff_monomial,
      oddDerivations_one, map_zero, zero_add]
    rfl

end CellExtension

namespace SemifreeModule

variable {A A' : DGAlgCat.{u} k} (φ : A ⟶ A') {F : SemifreeModule A} {δ : oddDerivations A}
  {δ' : oddDerivations A'} (h : ∀ a, δ'.1 (φ.toAlgHom a) = φ.toAlgHom (δ.1 a))
include h

/-- A null homotopy of a power of the operator of a derivation base changes. -/
theorem exists_homotopy_chiMap_baseChange {p : ℕ}
    (hnil : ∃ η ∈ DGModule.gradedHom F.toDGModule F.toDGModule (-2 * (p : ℤ) + 1),
      ∀ x, F.toDGModule.d (η x) + η (F.toDGModule.d x) = (⇑(F.chiMap δ))^[p] x) :
    ∃ η ∈ DGModule.gradedHom (F.baseChange φ).toDGModule (F.baseChange φ).toDGModule
        (-2 * (p : ℤ) + 1),
      ∀ x, (F.baseChange φ).toDGModule.d (η x) + η ((F.baseChange φ).toDGModule.d x) =
        (⇑((F.baseChange φ).chiMap δ'))^[p] x := by
  obtain ⟨η, hη, hd⟩ := hnil
  let T := (F.baseChange φ).toDGModule
  let H : T.carrier →+ T.carrier := homBaseChange (F := F) (G := F) φ (-2 * (p : ℤ) + 1) η
  have hH : H ∈ DGModule.gradedHom T T (-2 * (p : ℤ) + 1) := homBaseChange_mem hη
  let P : T.carrier →+ T.carrier :=
    AddMonoidHom.mk' (⇑((F.baseChange φ).chiMap δ'))^[p]
      (iterate_map_add ((F.baseChange φ).chiMap δ') p)
  have hP : P ∈ DGModule.gradedHom T T (-2 * (p : ℤ) + 1 - 1) := by
    refine ⟨fun {m x} hx => ?_, fun {e a} _ x => ?_⟩
    · change (⇑((F.baseChange φ).chiMap δ'))^[p] x ∈ _
      rw [show m + (-2 * (p : ℤ) + 1 - 1) = m + p * -2 by ring]
      suffices hq : ∀ q : ℕ, (⇑((F.baseChange φ).chiMap δ'))^[q] x ∈ T.deg (m + q * -2) from hq p
      intro q
      induction q with
      | zero => simpa using hx
      | succ q ih =>
        rw [Function.iterate_succ_apply', show m + ((q + 1 : ℕ) : ℤ) * -2 = m + q * -2 + -2 by
          push_cast; ring]
        exact ((F.baseChange φ).chiMap_mem δ').1.1 ih
    · change (⇑((F.baseChange φ).chiMap δ'))^[p] (a • x) = _
      rw [Int.negOnePow_even _ (Even.mul_right ⟨-(p : ℤ), by ring⟩ e), Units.val_one, one_smul]
      exact Function.Commute.iterate_left
        (f := (⇑((F.baseChange φ).chiMap δ'))) (g := fun y => a • y)
        (fun y => chiMap_smul δ' (F.baseChange φ) a y) p x
  have key : DGModule.homD T T (-2 * (p : ℤ) + 1) H = P := by
    refine hom_ext_gen (φ := φ) (DGModule.homD_mem _ _ hH) hP fun i => ?_
    have hit : ∀ (q : ℕ) (y : F.toDGModule.carrier),
        (⇑((F.baseChange φ).chiMap δ'))^[q] (F.baseChangeUnit φ y) =
          F.baseChangeUnit φ ((⇑(F.chiMap δ))^[q] y) := fun q => by
      induction q with
      | zero => exact fun _ => rfl
      | succ q ih =>
        intro y
        rw [Function.iterate_succ_apply, chiMap_baseChange F φ h, ih,
          Function.iterate_succ_apply]
    refine Eq.trans ?_ (hit p _).symm
    rw [show DGModule.homD T T (-2 * (p : ℤ) + 1) H = _ from homD_homBaseChange hη]
    refine (homBaseChange_toBaseChange (DGModule.homD_mem _ _ hη) _).trans (congrArg _ ?_)
    have hh := DGModule.homD_apply F.toDGModule F.toDGModule (-2 * (p : ℤ) + 1) η (F.gen i).val
    rw [Int.negOnePow_odd _ ⟨-(p : ℤ), by ring⟩, Units.val_neg, Units.val_one, neg_smul, one_smul,
      sub_neg_eq_add, hd] at hh
    exact hh
  refine ⟨H, hH, fun x => ?_⟩
  have := DFunLike.congr_fun key x
  rw [DGModule.homD_apply, Int.negOnePow_odd _ ⟨-(p : ℤ), by ring⟩, Units.val_neg, Units.val_one,
    neg_smul, one_smul, sub_neg_eq_add] at this
  exact this

end SemifreeModule

end DerivedGeometry
