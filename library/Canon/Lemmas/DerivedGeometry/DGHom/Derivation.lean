import Canon.DerivedGeometry.DG.HomComplex
import Canon.DerivedGeometry.DG.SemifreeModule

/-!
# The operator of an odd derivation on semifree modules

A derivation `δ` of degree `-1` of a dg algebra that anticommutes with the differential acts on
a semifree module through the coefficients in the given basis.  That map is not linear; its
commutator with the differential, `chi δ F = d δ + δ d`, is a linear cycle of degree `-2`,
natural up to homotopy and compatible with base change.

* `DerivedGeometry.oddDerivations A`: the derivations.
* `DerivedGeometry.SemifreeModule.chi δ F`: the operator.
* `DerivedGeometry.SemifreeModule.chi_natural`: naturality up to homotopy.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k}

open Twist DGModule

/-- The derivations of degree `-1` anticommuting with the differential. -/
def oddDerivations (A : DGAlgCat.{u} k) : Submodule k (A.carrier →ₗ[k] A.carrier) where
  carrier := {δ | (∀ {n : ℤ} {a : A.carrier}, a ∈ A.deg n → δ a ∈ A.deg (n - 1)) ∧
    (∀ a b, δ (a * b) = δ a * b + twist A a * δ b) ∧ ∀ a, δ (A.d a) = -A.d (δ a)}
  add_mem' {δ ε} hδ hε := ⟨fun ha => add_mem (hδ.1 ha) (hε.1 ha),
    fun a b => by simp only [LinearMap.add_apply, hδ.2.1, hε.2.1, add_mul, mul_add]; abel,
    fun a => by simp only [LinearMap.add_apply, hδ.2.2, hε.2.2, map_add, neg_add]⟩
  zero_mem' := ⟨fun _ => zero_mem _, fun _ _ => by simp, fun _ => by simp⟩
  smul_mem' c δ hδ := ⟨fun ha => Submodule.smul_mem _ c (hδ.1 ha),
    fun a b => by simp [hδ.2.1, smul_add],
    fun a => by simp [hδ.2.2, smul_neg]⟩

variable (δ : oddDerivations A)

theorem oddDerivations_twist (a : A.carrier) : δ.1 (twist A a) = -twist A (δ.1 a) := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]
  | @homogeneous n a =>
    rw [twist_apply a.2, twist_apply (δ.2.1 a.2), map_zsmul, ← neg_smul, Int.negOnePow_sub]
    simp

theorem oddDerivations_one : δ.1 1 = 0 := by
  have h := δ.2.2.1 1 1
  rw [one_mul, mul_one, twist_apply (SetLike.one_mem_graded A.deg), Int.negOnePow_zero,
    Units.val_one, one_smul, one_mul, left_eq_add] at h
  exact h

theorem twist_twist (a : A.carrier) : twist A (twist A a) = a := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous n a => rw [twist_apply a.2, map_zsmul, twist_apply a.2, smul_smul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

namespace SemifreeModule

variable (F : SemifreeModule A)

/-- The derivation acting on the coefficients. -/
noncomputable def connection : F.toDGModule.carrier →+ F.toDGModule.carrier :=
  Finsupp.mapRange.addMonoidHom δ.1.toAddMonoidHom

theorem connection_smul (a : A.carrier) (x : F.toDGModule.carrier) :
    F.connection δ (a • x) = δ.1 a • x + twist A a • F.connection δ x :=
  Finsupp.ext fun i => δ.2.2.1 a ((show F.basis →₀ A.carrier from x) i)

theorem connection_mem {n : ℤ} {x : F.toDGModule.carrier} (hx : x ∈ F.toDGModule.deg n) :
    F.connection δ x ∈ F.toDGModule.deg (n - 1) := fun i => by
  rw [show n - 1 - F.degree i = n - F.degree i - 1 by ring]
  exact δ.2.1 (hx i)

/-- The operator `d δ + δ d` of an odd derivation. -/
noncomputable def chiMap : F.toDGModule.carrier →+ F.toDGModule.carrier :=
  homD F.toDGModule F.toDGModule (-1) (F.connection δ)

theorem chiMap_apply (x : F.toDGModule.carrier) :
    F.chiMap δ x = F.toDGModule.d (F.connection δ x) + F.connection δ (F.toDGModule.d x) := by
  rw [chiMap, homD_apply]
  simp

theorem d_smul_any (a : A.carrier) (x : F.toDGModule.carrier) :
    F.toDGModule.d (a • x) = A.d a • x + twist A a • F.toDGModule.d x :=
  extendD_smul F.differential a x

theorem chiMap_smul (a : A.carrier) (x : F.toDGModule.carrier) :
    F.chiMap δ (a • x) = a • F.chiMap δ x := by
  simp only [chiMap_apply, F.d_smul_any, connection_smul, map_add, smul_add, δ.2.2.2,
    twist_twist, oddDerivations_twist δ, Twist.d_twist, neg_smul]
  abel

theorem chiMap_gen (i : F.basis) :
    F.chiMap δ (F.gen i).val = F.connection δ (F.toDGModule.d (F.gen i).val) := by
  have h₀ : F.connection δ (F.gen i).val = 0 :=
    (Finsupp.mapRange_single (hf := map_zero _) ..).trans
      ((congrArg (Finsupp.single i) (oddDerivations_one δ)).trans (Finsupp.single_zero i))
  rw [chiMap_apply, h₀, map_zero, zero_add]

theorem chiMap_mem : F.chiMap δ ∈ homCycles F.toDGModule F.toDGModule (-2) := by
  refine ⟨⟨fun {m x} hx => ?_, fun {e a} _ x => ?_⟩, ?_⟩
  · rw [chiMap_apply, show m + -2 = m - 1 - 1 by ring]
    exact add_mem (F.toDGModule.d_mem (F.connection_mem δ hx))
      (F.connection_mem δ (F.toDGModule.d_mem hx))
  · rw [chiMap_smul, Int.negOnePow_even _ ⟨-e, by ring⟩, Units.val_one, one_smul]
  · change homD F.toDGModule F.toDGModule (-2) _ = 0
    rw [show (-2 : ℤ) = -1 - 1 from rfl]
    exact homD_homD _ _ (-1) _

/-- Linear maps out of a semifree module are determined by the generators. -/
theorem gradedHom_ext {N : DGModule A} {n : ℤ} {f g : F.toDGModule.carrier →+ N.carrier}
    (hf : f ∈ gradedHom F.toDGModule N n) (hg : g ∈ gradedHom F.toDGModule N n)
    (h : ∀ i, f (F.gen i).val = g (F.gen i).val) : f = g := by
  refine AddMonoidHom.ext fun (x : F.basis →₀ A.carrier) => ?_
  induction x using Finsupp.induction_linear with
  | zero => exact (map_zero f).trans (map_zero g).symm
  | add x y hx hy =>
    exact (map_add f x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add g x y).symm)
  | single i c =>
    induction c using DirectSum.Decomposition.inductionOn A.deg with
    | zero =>
      rw [Finsupp.single_zero]
      exact (map_zero f).trans (map_zero g).symm
    | add a b ha hb =>
      rw [Finsupp.single_add]
      exact (map_add f _ _).trans ((congrArg₂ (· + ·) ha hb).trans (map_add g _ _).symm)
    | @homogeneous e c =>
      have hc : (Finsupp.single i (c : A.carrier) : F.basis →₀ A.carrier) =
          (c : A.carrier) • (Finsupp.single i 1 : F.basis →₀ A.carrier) := by simp
      rw [hc]
      refine (hf.2 c.2 (F.gen i).val).trans ?_
      rw [h i]
      exact (hg.2 c.2 (F.gen i).val).symm

/-- The class of the operator of an odd derivation. -/
noncomputable def chi : homHomology F.toDGModule F.toDGModule (-2) :=
  homClass ⟨F.chiMap δ, F.chiMap_mem δ⟩

variable {F} (G : SemifreeModule A)

/-- The operators commute with cycles up to homotopy. -/
theorem chi_natural_boundary {n : ℤ} {f : F.toDGModule.carrier →+ G.toDGModule.carrier}
    (hf : f ∈ homCycles F.toDGModule G.toDGModule n) :
    (G.chiMap δ).comp f - f.comp (F.chiMap δ) ∈
      homBoundaries F.toDGModule G.toDGModule (n + -2) := by
  have hD : homD F.toDGModule G.toDGModule n f = 0 := hf.2
  have h₁ := homD_comp (M := F.toDGModule) (P := G.toDGModule) (-1) n (G.connection δ) f
  have h₂ := homD_comp (M := F.toDGModule) (P := G.toDGModule) n (-1) f (F.connection δ)
  rw [hD, AddMonoidHom.comp_zero, smul_zero, add_zero] at h₁
  rw [hD, AddMonoidHom.zero_comp, zero_add, add_comm (-1 : ℤ) n] at h₂
  refine ⟨(G.connection δ).comp f - (n.negOnePow : ℤ) • f.comp (F.connection δ),
    ⟨fun {m x} hx => ?_, fun {e a} ha x => ?_⟩, ?_⟩
  · rw [show m + (n + -2 + 1) = m + n - 1 by ring]
    refine sub_mem (G.connection_mem δ (hf.1.1 hx)) (zsmul_mem ?_ _)
    rw [show m + n - 1 = m - 1 + n by ring]
    exact hf.1.1 (F.connection_mem δ hx)
  · simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.coe_comp,
      Function.comp_apply, hf.1.2 ha, map_zsmul, connection_smul, twist_apply ha, map_add,
      hf.1.2 (δ.2.1 ha), smul_assoc, smul_add, smul_sub, smul_smul, ← Units.val_mul,
      ← Int.negOnePow_add, smul_comm a]
    rw [show (n + n * (e - 1)).negOnePow = (n * e).negOnePow by congr 1; ring,
      show (n + (e + n * e)).negOnePow = ((n + -2 + 1) * e + n).negOnePow by
        rw [Int.negOnePow_eq_iff]; exact ⟨e, by ring⟩,
      show (n * e + e).negOnePow = ((n + -2 + 1) * e).negOnePow by
        rw [Int.negOnePow_eq_iff]; exact ⟨e, by ring⟩]
    abel
  · rw [show n + -2 + 1 = n + -1 by ring, map_sub, map_zsmul, h₁, h₂, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]
    rfl

/-- The operators commute with the homotopy classes of maps. -/
theorem chi_natural {n l : ℤ} (h : -2 + n = l) (h' : n + -2 = l)
    (f : homHomology F.toDGModule G.toDGModule n) :
    homComp h' (G.chi δ) f = homComp h f (F.chi δ) := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective f
  subst h'
  simp only [chi, homComp_homClass]
  refine QuotientAddGroup.eq_iff_sub_mem.2 ?_
  exact AddSubgroup.mem_addSubgroupOf.2 (chi_natural_boundary δ G f.2)

section BaseChange

variable (F) {δ} (φ : A ⟶ B) {δB : oddDerivations B}

/-- The map to the base change, between the underlying dg modules. -/
noncomputable def baseChangeUnit :
    F.toDGModule.carrier →+ (F.baseChange φ).toDGModule.carrier :=
  F.toBaseChange φ

theorem baseChangeUnit_d (x : F.toDGModule.carrier) :
    (F.baseChange φ).toDGModule.d (F.baseChangeUnit φ x) =
      F.baseChangeUnit φ (F.toDGModule.d x) :=
  (F.toBaseChange_d φ x).symm

theorem baseChangeUnit_connection (h : ∀ a, δB.1 (φ.toAlgHom a) = φ.toAlgHom (δ.1 a))
    (x : F.toDGModule.carrier) :
    (F.baseChange φ).connection δB (F.baseChangeUnit φ x) =
      F.baseChangeUnit φ (F.connection δ x) :=
  Finsupp.ext fun i => h ((show F.basis →₀ A.carrier from x) i)

/-- The operator is compatible with base change. -/
theorem chiMap_baseChange (h : ∀ a, δB.1 (φ.toAlgHom a) = φ.toAlgHom (δ.1 a))
    (x : F.toDGModule.carrier) :
    (F.baseChange φ).chiMap δB (F.baseChangeUnit φ x) = F.baseChangeUnit φ (F.chiMap δ x) := by
  rw [chiMap_apply, chiMap_apply, baseChangeUnit_d, baseChangeUnit_connection _ φ h,
    baseChangeUnit_connection _ φ h, baseChangeUnit_d, map_add]

end BaseChange

end SemifreeModule

end DerivedGeometry
