import Canon.AlgebraicTopology.Quasicategory.DGAlgebra
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# The telescope of an endomorphism of a commutative dg algebra

The colimit `T` of `A → A → A → ⋯` along an endomorphism `e`.  When `e` is idempotent on homology,
the map `i : A → T` of the first stage is surjective on homology and kills exactly the classes that
`e` kills, so the homology of `T` splits the idempotent.

## Main definitions and results

* `CommDGAlgCat.telescope e`, with the maps `CommDGAlgCat.toTelescope e n` of the stages;
* `CommDGAlgCat.exists_sub_toTelescope_zero`: surjectivity on homology;
* `CommDGAlgCat.exists_d_eq_toTelescope_zero_iff`: the kernel on homology.
-/

universe u

open CategoryTheory DirectSum

noncomputable section

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} (e : A ⟶ A)

/-- The transition maps of the telescope. -/
abbrev telescopeMap (m n : ℕ) (_ : m ≤ n) : A.obj.carrier →ₐ[k] A.obj.carrier :=
  e.hom.toAlgHom ^ (n - m)

instance : DirectedSystem (fun _ : ℕ => A.obj.carrier) (telescopeMap e · · ·) where
  map_self m x := by simp
  map_map i j l hij hjl x := by
    rw [← AlgHom.mul_apply, ← pow_add]
    congr 2
    omega

/-- The underlying algebra of the telescope. -/
abbrev TelescopeCarrier : Type u :=
  DirectLimit (fun _ : ℕ => A.obj.carrier) (telescopeMap e)

/-- The map of a stage. -/
def telescopeStage (n : ℕ) : A.obj.carrier →ₐ[k] TelescopeCarrier e where
  toFun x := ⟦⟨n, x⟩⟧
  map_one' := (DirectLimit.one_def n).symm
  map_mul' _ _ := (DirectLimit.mul_def (f := telescopeMap e) n _ _).symm
  map_zero' := (DirectLimit.zero_def n).symm
  map_add' _ _ := (DirectLimit.add_def (f := telescopeMap e) n _ _).symm
  commutes' r := (DirectLimit.algebraMap_def n r).symm

variable {e}

theorem exists_telescopeStage (q : TelescopeCarrier e) : ∃ n x, telescopeStage e n x = q :=
  DirectLimit.induction _ (fun n x => ⟨n, x, rfl⟩) q

theorem telescopeStage_eq_iff {n m : ℕ} {x y : A.obj.carrier} :
    telescopeStage e n x = telescopeStage e m y ↔
      ∃ l, n ≤ l ∧ m ≤ l ∧ (e.hom.toAlgHom ^ (l - n)) x = (e.hom.toAlgHom ^ (l - m)) y := by
  refine Quotient.eq.trans ⟨?_, ?_⟩
  · rintro ⟨l, hn, hm, h⟩
    exact ⟨l, hn, hm, h⟩
  · rintro ⟨l, hn, hm, h⟩
    exact ⟨l, hn, hm, h⟩

theorem telescopeStage_pow (n j : ℕ) (x : A.obj.carrier) :
    telescopeStage e (n + j) ((e.hom.toAlgHom ^ j) x) = telescopeStage e n x :=
  telescopeStage_eq_iff.2 ⟨n + j, le_rfl, Nat.le_add_right n j, by simp⟩

theorem telescopeStage_succ (n : ℕ) (x : A.obj.carrier) :
    telescopeStage e (n + 1) (e.hom.toAlgHom x) = telescopeStage e n x := by
  simpa using telescopeStage_pow (e := e) n 1 x

theorem pow_mem_deg {p : ℤ} {x : A.obj.carrier} (hx : x ∈ A.obj.deg p) (j : ℕ) :
    (e.hom.toAlgHom ^ j) x ∈ A.obj.deg p := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', AlgHom.mul_apply]
    exact e.hom.map_mem ih

theorem d_pow (j : ℕ) (x : A.obj.carrier) :
    A.obj.d ((e.hom.toAlgHom ^ j) x) = (e.hom.toAlgHom ^ j) (A.obj.d x) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', AlgHom.mul_apply, AlgHom.mul_apply, ← e.hom.map_d, ih]

theorem exists_pow_eq_zero {n : ℕ} {x : A.obj.carrier} (h : telescopeStage e n x = 0) :
    ∃ j, (e.hom.toAlgHom ^ j) x = 0 := by
  obtain ⟨l, -, -, hl⟩ := telescopeStage_eq_iff.1 (h.trans (map_zero (telescopeStage e n)).symm)
  exact ⟨l - n, hl.trans (map_zero _)⟩

variable (e)

/-- The pieces of the telescope. -/
def telescopeDeg (p : ℤ) : Submodule k (TelescopeCarrier e) where
  carrier := {q | ∃ n, ∃ x ∈ A.obj.deg p, telescopeStage e n x = q}
  zero_mem' := ⟨0, 0, zero_mem _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨n, x, hx, rfl⟩ ⟨m, y, hy, rfl⟩
    refine ⟨n + m, _, add_mem (pow_mem_deg (e := e) hx m) (pow_mem_deg (e := e) hy n), ?_⟩
    rw [map_add, telescopeStage_pow, add_comm n m, telescopeStage_pow]
  smul_mem' := by
    rintro c _ ⟨n, x, hx, rfl⟩
    exact ⟨n, c • x, Submodule.smul_mem _ c hx, map_smul _ c x⟩

theorem telescopeStage_mem (n : ℕ) {p : ℤ} {x : A.obj.carrier} (hx : x ∈ A.obj.deg p) :
    telescopeStage e n x ∈ telescopeDeg e p :=
  ⟨n, x, hx, rfl⟩

/-- The decomposition of a stage, in the pieces of the telescope. -/
def telescopeSplitStage (n : ℕ) :
    A.obj.carrier →ₗ[k] ⨁ p, telescopeDeg e p :=
  (DirectSum.lmap fun p => (telescopeStage e n).toLinearMap.restrict
    fun _ hx => telescopeStage_mem e n (p := p) hx) ∘ₗ
      (decomposeLinearEquiv A.obj.deg).toLinearMap

theorem telescopeSplitStage_of_mem (n : ℕ) {p : ℤ} {x : A.obj.carrier} (hx : x ∈ A.obj.deg p) :
    telescopeSplitStage e n x =
      DirectSum.of (fun p => telescopeDeg e p) p ⟨telescopeStage e n x, telescopeStage_mem e n hx⟩ := by
  show DirectSum.lmap _ (decompose A.obj.deg x) = _
  rw [decompose_of_mem A.obj.deg hx, DirectSum.lmap_of]
  rfl

theorem telescopeSplitStage_compat (n m : ℕ) (hnm : n ≤ m) (x : A.obj.carrier) :
    telescopeSplitStage e m (telescopeMap e n m hnm x) = telescopeSplitStage e n x := by
  induction x using Decomposition.inductionOn A.obj.deg with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous p x =>
    rw [telescopeSplitStage_of_mem e m (pow_mem_deg (e := e) x.2 _),
      telescopeSplitStage_of_mem e n x.2]
    congr 1
    refine Subtype.ext ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
    show telescopeStage e (n + j) ((e.hom.toAlgHom ^ (n + j - n)) x.1) = _
    rw [Nat.add_sub_cancel_left, telescopeStage_pow]

/-- The grading of the telescope. -/
@[reducible] def telescopeGradedAlgebra : GradedAlgebra (telescopeDeg e) where
  one_mem := ⟨0, 1, SetLike.one_mem_graded A.obj.deg, map_one _⟩
  mul_mem := by
    rintro i j _ _ ⟨n, x, hx, rfl⟩ ⟨m, y, hy, rfl⟩
    refine ⟨n + m, _, SetLike.mul_mem_graded (pow_mem_deg (e := e) hx m)
      (pow_mem_deg (e := e) hy n), ?_⟩
    rw [map_mul, telescopeStage_pow, add_comm n m, telescopeStage_pow]
  decompose' := DirectLimit.Module.lift k ℕ _ (telescopeMap e) (telescopeSplitStage e)
    fun n m h x => telescopeSplitStage_compat e n m h x
  left_inv q := by
    obtain ⟨n, x, rfl⟩ := exists_telescopeStage q
    show DirectSum.coeAddMonoidHom (telescopeDeg e) (telescopeSplitStage e n x) = _
    induction x using Decomposition.inductionOn A.obj.deg with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | @homogeneous p x => rw [telescopeSplitStage_of_mem e n x.2, DirectSum.coeAddMonoidHom_of]
  right_inv z := by
    induction z using DirectSum.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | of p q =>
      obtain ⟨_, n, x, hx, rfl⟩ := q
      rw [DirectSum.coeAddMonoidHom_of]
      exact telescopeSplitStage_of_mem e n hx

/-- The differential of the telescope. -/
def telescopeDiff : TelescopeCarrier e →ₗ[k] TelescopeCarrier e :=
  DirectLimit.Module.lift k ℕ _ (telescopeMap e)
    (fun n => (telescopeStage e n).toLinearMap ∘ₗ A.obj.d) fun n m hnm x => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
      show telescopeStage e (n + j) (A.obj.d ((e.hom.toAlgHom ^ (n + j - n)) x)) = _
      rw [Nat.add_sub_cancel_left, d_pow, telescopeStage_pow]
      rfl

theorem telescopeDiff_stage (n : ℕ) (x : A.obj.carrier) :
    telescopeDiff e (telescopeStage e n x) = telescopeStage e n (A.obj.d x) :=
  rfl

/-- The colimit of `A → A → ⋯` along `e`. -/
def telescope : CommDGAlgCat.{u} k where
  obj :=
    { carrier := TelescopeCarrier e
      deg := telescopeDeg e
      gradedAlgebra := telescopeGradedAlgebra e
      d := telescopeDiff e
      d_mem := by
        rintro p _ ⟨n, x, hx, rfl⟩
        exact telescopeStage_mem e n (A.obj.d_mem hx)
      d_d q := by
        obtain ⟨n, x, rfl⟩ := exists_telescopeStage q
        rw [telescopeDiff_stage, telescopeDiff_stage, A.obj.d_d, map_zero]
      d_mul := by
        rintro p _ q ⟨n, x, hx, rfl⟩
        obtain ⟨m, y, rfl⟩ := exists_telescopeStage q
        have key : ∀ (l : ℕ) {a : A.obj.carrier} (b : A.obj.carrier), a ∈ A.obj.deg p →
            telescopeDiff e (telescopeStage e l a * telescopeStage e l b) =
              telescopeDiff e (telescopeStage e l a) * telescopeStage e l b +
                (p.negOnePow : ℤ) •
                  (telescopeStage e l a * telescopeDiff e (telescopeStage e l b)) := by
          intro l a b ha
          rw [← map_mul, telescopeDiff_stage, telescopeDiff_stage, telescopeDiff_stage,
            A.obj.d_mul b ha, map_add, map_zsmul, map_mul, map_mul]
        have h := key (n + m) ((e.hom.toAlgHom ^ n) y) (pow_mem_deg (e := e) hx m)
        rw [telescopeStage_pow, add_comm n m, telescopeStage_pow] at h
        exact h }
  property := fun {p q x' y'} hx' hy' => by
    obtain ⟨n, x, hx, rfl⟩ := hx'
    obtain ⟨m, y, hy, rfl⟩ := hy'
    have key : ∀ (l : ℕ) {a b : A.obj.carrier}, a ∈ A.obj.deg p → b ∈ A.obj.deg q →
        telescopeStage e l a * telescopeStage e l b =
          ((p * q).negOnePow : ℤ) • (telescopeStage e l b * telescopeStage e l a) := by
      intro l a b ha hb
      rw [← map_mul, A.property ha hb, map_zsmul, map_mul]
    have h := key (n + m) (pow_mem_deg (e := e) hx m) (pow_mem_deg (e := e) hy n)
    rw [telescopeStage_pow, add_comm n m, telescopeStage_pow] at h
    exact h

/-- The map of a stage. -/
def toTelescope (n : ℕ) : A ⟶ telescope e :=
  ObjectProperty.homMk
    { toAlgHom := telescopeStage e n
      map_mem := fun hx => telescopeStage_mem e n hx
      map_d := fun _ => rfl }

theorem toTelescope_apply (n : ℕ) (x : A.obj.carrier) :
    (toTelescope e n).hom.toAlgHom x = telescopeStage e n x :=
  rfl

variable {e}

/-- A connective algebra has a connective telescope. -/
theorem telescope_eq_zero_of_neg (hA : ∀ m : ℤ, m < 0 → ∀ a ∈ A.obj.deg m, a = 0) (m : ℤ)
    (hm : m < 0) : ∀ q ∈ (telescope e).obj.deg m, q = 0 := by
  rintro _ ⟨n, x, hx, rfl⟩
  rw [hA m hm x hx, map_zero]
  rfl

variable (he : ∀ p, ∀ x ∈ A.obj.deg p, A.obj.d x = 0 →
  ∃ y, A.obj.d y = e.hom.toAlgHom (e.hom.toAlgHom x) - e.hom.toAlgHom x)
include he

theorem exists_d_eq_pow_sub {p : ℤ} {x : A.obj.carrier} (hx : x ∈ A.obj.deg p)
    (hdx : A.obj.d x = 0) : ∀ j : ℕ,
    ∃ y, A.obj.d y = (e.hom.toAlgHom ^ (j + 1)) x - e.hom.toAlgHom x
  | 0 => ⟨0, by simp⟩
  | j + 1 => by
    obtain ⟨y, hy⟩ := exists_d_eq_pow_sub hx hdx j
    obtain ⟨w, hw⟩ := he p x hx hdx
    refine ⟨e.hom.toAlgHom y + w, ?_⟩
    rw [map_add, ← e.hom.map_d, hy, hw, map_sub, pow_succ' _ (j + 1), AlgHom.mul_apply,
      sub_add_sub_cancel]

/-- **The first stage is surjective on homology.** -/
theorem exists_sub_toTelescope_zero {p : ℤ} {q : (telescope e).obj.carrier}
    (hq : q ∈ (telescope e).obj.deg p) (hdq : (telescope e).obj.d q = 0) :
    ∃ x ∈ A.obj.deg p, A.obj.d x = 0 ∧
      ∃ w, (telescope e).obj.d w = (toTelescope e 0).hom.toAlgHom x - q := by
  obtain ⟨n, x₀, hx₀, rfl⟩ := hq
  change telescopeDiff e (telescopeStage e n x₀) = 0 at hdq
  rw [telescopeDiff_stage] at hdq
  obtain ⟨i, hi⟩ := exists_pow_eq_zero hdq
  obtain ⟨x, hx, hdx, m, hm⟩ : ∃ x ∈ A.obj.deg p, A.obj.d x = 0 ∧
      ∃ m, telescopeStage e m x = telescopeStage e n x₀ :=
    ⟨_, pow_mem_deg (e := e) hx₀ i, (d_pow i x₀).trans hi, n + i, telescopeStage_pow n i x₀⟩
  rw [← hm]
  obtain ⟨y, hy⟩ := exists_d_eq_pow_sub he hx hdx m
  obtain ⟨w, hw⟩ := he p x hx hdx
  refine ⟨e.hom.toAlgHom x, e.hom.map_mem hx, by rw [← e.hom.map_d, hdx, map_zero],
    telescopeStage e m y + telescopeStage e (m + 1) w, ?_⟩
  change telescopeDiff e (telescopeStage e m y + telescopeStage e (m + 1) w) =
    telescopeStage e 0 (e.hom.toAlgHom x) - telescopeStage e m x
  rw [map_add, telescopeDiff_stage, telescopeDiff_stage, hy, hw, map_sub, map_sub,
    telescopeStage_succ, telescopeStage_succ, pow_succ, AlgHom.mul_apply]
  rw [show telescopeStage e m ((e.hom.toAlgHom ^ m) (e.hom.toAlgHom x)) =
    telescopeStage e 0 (e.hom.toAlgHom x) by simpa using telescopeStage_pow (e := e) 0 m (e.hom.toAlgHom x)]
  abel

/-- **The kernel of the first stage on homology.** -/
theorem exists_d_eq_toTelescope_zero_iff {p : ℤ} {x : A.obj.carrier} (hx : x ∈ A.obj.deg p)
    (hdx : A.obj.d x = 0) :
    (∃ w, (telescope e).obj.d w = (toTelescope e 0).hom.toAlgHom x) ↔
      ∃ y, A.obj.d y = e.hom.toAlgHom x := by
  refine ⟨fun ⟨w, hw⟩ => ?_, fun ⟨y, hy⟩ => ⟨telescopeStage e 1 y, ?_⟩⟩
  · obtain ⟨n, y, rfl⟩ := exists_telescopeStage w
    change telescopeStage e n (A.obj.d y) = telescopeStage e 0 x at hw
    obtain ⟨l, hn, -, hl⟩ := telescopeStage_eq_iff.1 hw
    obtain ⟨v, hv⟩ := exists_d_eq_pow_sub he hx hdx l
    refine ⟨e.hom.toAlgHom ((e.hom.toAlgHom ^ (l - n)) y) - v, ?_⟩
    rw [map_sub, ← e.hom.map_d, d_pow, hl, hv, pow_succ', AlgHom.mul_apply, Nat.sub_zero,
      sub_sub_cancel]
  · change telescopeDiff e (telescopeStage e 1 y) = telescopeStage e 0 x
    rw [telescopeDiff_stage, hy, telescopeStage_succ]

end CommDGAlgCat

end
