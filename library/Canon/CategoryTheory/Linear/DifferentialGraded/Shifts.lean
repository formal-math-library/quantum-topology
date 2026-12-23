import Canon.Lemmas.CategoryTheory.AInfinity.SplitSum
import Mathlib.Tactic.Ring

/-!
# Formal shifts in an A∞-category

The formal shifts `X[s]` of the objects `X` of an A∞-category `A` are the objects of an A∞-category,
in which the maps of degree `n` from `X[s]` to `Y[t]` are the maps of degree `n + t - s` from `X` to
`Y`.

## Main definitions

* `CategoryTheory.AInfinityCategory.shifts`: the A∞-category of the formal shifts of the objects.
-/

universe w u

open Quiver

namespace CategoryTheory

variable {k : Type w} [CommRing k]

namespace GradedLinearQuiver

variable {Q : GradedLinearQuiver.{w, u} k}

/-- The formal shifts `X[s]`, written as pairs `(X, s)`, of the objects of a graded quiver. The maps
of degree `n` from `X[s]` to `Y[t]` are the maps of degree `n + t - s` from `X` to `Y`. -/
def shifts (Q : GradedLinearQuiver.{w, u} k) : GradedLinearQuiver.{w, u} k where
  Obj := Q.Obj × ℤ
  Hom X Y := Q.Hom X.1 Y.1
  homDeg X Y n := Q.homDeg X.1 Y.1 (n + (Y.2 - X.2))
  isInternal X Y := by
    obtain ⟨h, h'⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
      (Q.isInternal X.1 Y.1)
    exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨h.comp (Equiv.addRight (Y.2 - X.2)).injective,
        ((Equiv.addRight (Y.2 - X.2)).iSup_comp (g := Q.homDeg X.1 Y.1)).trans h'⟩

namespace shifts

/-- The arrow from `X` to `Y` that an arrow from `X[s]` to `Y[t]` is. -/
def arrow {X Y : Q.shifts.Obj} (e : X ⟶ Y) : X.1 ⟶ Y.1 := ⟨e.1 + (Y.2 - X.2), e.2⟩

/-- The path in `Q` that a path of formal shifts is. -/
def path {X : Q.shifts.Obj} : ∀ {Y : Q.shifts.Obj}, Path X Y → Path X.1 Y.1
  | _, .nil => .nil
  | _, .cons p e => (path p).cons (arrow e)

/-- The exponent `∑ᵢ (s₀ - sᵢ₋₁) (|aᵢ| - 1)` of the sign that belongs to the path of the maps
`aᵢ : Xᵢ₋₁[sᵢ₋₁] → Xᵢ[sᵢ]`, where `|aᵢ|` is the degree of `aᵢ` in `Q`. -/
def sign {X : Q.shifts.Obj} : ∀ {Y : Q.shifts.Obj}, Path X Y → ℤ
  | _, .nil => 0
  | _, .cons (b := Y) p e => sign p + (X.2 - Y.2) * ((arrow e).1 - 1)

variable {X Y Z : Q.shifts.Obj}

theorem path_comp (p : Path X Y) (q : Path Y Z) : path (p.comp q) = (path p).comp (path q) := by
  induction q with
  | nil => rfl
  | cons q e ih => exact congrArg (Path.cons · (arrow e)) ih

theorem length_path (p : Path X Y) : (path p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih => exact congrArg (· + 1) ih

theorem pathDeg_path (p : Path X Y) : pathDeg (path p) = pathDeg p + (Y.2 - X.2) := by
  induction p with
  | nil => simp [path, pathDeg]
  | cons p e ih =>
    simp only [path, pathDeg, ih, arrow]
    ring

theorem sign_comp (p : Path X Y) (q : Path Y Z) : sign (p.comp q) =
    sign p + sign q + (X.2 - Y.2) * (pathDeg (path q) - (path q).length) := by
  induction q with
  | nil => simp [sign, path, pathDeg]
  | cons q e ih =>
    rw [Path.comp_cons, sign, ih, sign, path, pathDeg, Path.length_cons, Nat.cast_succ]
    ring

theorem splitSum_path {M : Type*} [AddCommMonoid M] (H : ∀ Z, Path X.1 Z → Path Z Y.1 → M)
    (t : Path X Y) : splitSum (fun _ p q => H _ (path p) (path q)) t = splitSum H (path t) := by
  induction t with
  | nil => simp [path]
  | cons t e ih =>
    refine (splitSum_cons _ t e).trans ?_
    exact (congrArg (· + _) (ih fun _ p q => H _ p (q.cons (arrow e)))).trans
      (splitSum_cons H (path t) (arrow e)).symm

end shifts

end GradedLinearQuiver

open GradedLinearQuiver shifts

namespace AInfinityCategory

variable {Q : GradedLinearQuiver.{w, u} k} (A : AInfinityCategory Q)

theorem μ_zsmul {X Y Z W : Q.Obj} {n : ℤ} (p : Path X Y) (z : ℤ) (f : Q.homDeg Y Z n)
    (s : Path Z W) : A.μ ((p.cons ⟨n, z • f⟩).comp s) = z • A.μ ((p.cons ⟨n, f⟩).comp s) :=
  map_zsmul (AddMonoidHom.mk' (fun f => A.μ ((p.cons ⟨n, f⟩).comp s)) fun f g => A.μ_add p f g s) z f

namespace shifts

/-- The operations on the maps of formal shifts: those of `A`, up to sign. -/
def mu {X Y : Q.shifts.Obj} (p : Path X Y) : Q.shifts.Hom X Y :=
  ((sign p).negOnePow : ℤ) • A.μ (path p)

theorem mu_mem {X Y : Q.shifts.Obj} (p : Path X Y) :
    mu A p ∈ Q.shifts.homDeg X Y (pathDeg p + 2 - p.length) := zsmul_mem (by
  have h := A.μ_mem (path p)
  rwa [length_path, pathDeg_path, add_right_comm, add_sub_right_comm] at h) _

theorem relation {X Y : Q.shifts.Obj} (t : Path X Y) :
    insertionSum (fun q => ⟨_, mu A q, mu_mem A q⟩) (mu A) t = 0 := by
  let H (Z : Q.Obj) (p : Path X.1 Z) : Path Z Y.1 → Q.Hom X.1 Y.1 := splitSum fun _ r s =>
    ((pathDeg p - p.length).negOnePow : ℤ) • A.μ ((p.cons ⟨_, A.μ r, A.μ_mem r⟩).comp s)
  have h0 : ((sign t).negOnePow : ℤ) • splitSum H (path t) = 0 :=
    (congrArg _ (A.relation (path t))).trans (zsmul_zero _)
  refine Eq.trans ?_ h0
  rw [← splitSum_path, insertionSum_eq_splitSum]
  let F : Q.Hom X.1 Y.1 →+ Q.Hom X.1 Y.1 :=
    DistribSMul.toAddMonoidHom _ ((sign t).negOnePow : ℤ)
  refine Eq.trans ?_ (map_splitSum F _ t).symm
  refine splitSum_congr fun Z p q hpq => ?_
  refine Eq.trans ?_ ((congrArg F (splitSum_path _ q).symm).trans (map_splitSum F _ q)).symm
  refine splitSum_congr fun W r s hrs => ?_
  let e : Z ⟶ W := ⟨_, mu A r, mu_mem A r⟩
  have he : arrow e = ⟨pathDeg (path r) + 2 - (path r).length,
      ((sign r).negOnePow : ℤ) • ⟨_, A.μ_mem (path r)⟩⟩ := by
    refine arrow_ext ?_ rfl
    simp only [arrow, e, pathDeg_path, length_path]
    ring
  have hs : ((pathDeg p - p.length).negOnePow : ℤ) * (sign ((p.cons e).comp s)).negOnePow *
      (sign r).negOnePow = (sign t).negOnePow * (pathDeg (path p) - (path p).length).negOnePow := by
    norm_cast
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
    refine ⟨X.2 - Z.2, ?_⟩
    rw [← hpq, ← hrs, sign_comp, sign, sign_comp, sign_comp, he, path_comp, pathDeg_comp,
      Path.length_comp, pathDeg_path p, length_path p]
    push_cast
    ring
  change ((pathDeg p - p.length).negOnePow : ℤ) • ((sign ((p.cons e).comp s)).negOnePow : ℤ) •
    A.μ (path ((p.cons e).comp s)) = ((sign t).negOnePow : ℤ) •
      ((pathDeg (path p) - (path p).length).negOnePow : ℤ) •
        A.μ (((path p).cons ⟨_, A.μ (path r), A.μ_mem (path r)⟩).comp (path s))
  rw [path_comp, path, he, μ_zsmul, smul_smul, smul_smul, smul_smul, hs]

end shifts

/-- The A∞-category of the formal shifts `X[s]` of the objects of an A∞-category `A`. The operations
are those of `A` with the sign `(-1)^e`, `e = ∑ᵢ (s₀ - sᵢ₋₁) (|aᵢ| - 1)`, on maps
`aᵢ : Xᵢ₋₁[sᵢ₋₁] → Xᵢ[sᵢ]`. -/
def shifts : AInfinityCategory Q.shifts where
  μ := shifts.mu A
  μ_mem := shifts.mu_mem A
  μ_nil X := (congrArg _ (A.μ_nil X.1)).trans (zsmul_zero _)
  μ_add {X Y Z W n} p f g s := by
    have h (e : Y ⟶ Z) : sign ((p.cons e).comp s) = sign p + (X.2 - Y.2) * ((arrow e).1 - 1) +
        sign s + (X.2 - Z.2) * (pathDeg (path s) - (path s).length) := sign_comp (p.cons e) s
    simp only [shifts.mu, path_comp, h]
    exact (congrArg _ (A.μ_add (path p) f g (path s))).trans (zsmul_add _ _ _)
  μ_smul {X Y Z W n} p c f s := by
    have h (e : Y ⟶ Z) : sign ((p.cons e).comp s) = sign p + (X.2 - Y.2) * ((arrow e).1 - 1) +
        sign s + (X.2 - Z.2) * (pathDeg (path s) - (path s).length) := sign_comp (p.cons e) s
    simp only [shifts.mu, path_comp, h]
    exact (congrArg _ (A.μ_smul (path p) c f (path s))).trans
      (smul_comm (_ : ℤ) c (_ : Q.Hom X.1 W.1))
  relation := shifts.relation A

end AInfinityCategory

end CategoryTheory
