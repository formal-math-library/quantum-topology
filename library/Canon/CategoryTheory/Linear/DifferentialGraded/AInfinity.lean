import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Combinatorics.Quiver.Path
import Mathlib.LinearAlgebra.Quotient.Bilinear

universe w u u' u''

open Quiver

namespace CategoryTheory

structure GradedLinearQuiver (k : Type w) [CommRing k] where
  Obj : Type u
  Hom : Obj → Obj → Type u
  [addCommGroup : ∀ X Y, AddCommGroup (Hom X Y)]
  [module : ∀ X Y, Module k (Hom X Y)]
  homDeg : ∀ X Y, ℤ → Submodule k (Hom X Y)
  isInternal : ∀ X Y, DirectSum.IsInternal (homDeg X Y)

namespace GradedLinearQuiver
variable {k : Type w} [CommRing k] {Q : GradedLinearQuiver.{w, u} k}
attribute [instance] addCommGroup module

instance (Q : GradedLinearQuiver.{w, u} k) : Quiver Q.Obj := ⟨fun X Y => Σ n : ℤ, Q.homDeg X Y n⟩

def pathDeg {X : Q.Obj} : ∀ {Y : Q.Obj}, Path X Y → ℤ
  | _, .nil => 0
  | _, .cons p e => pathDeg p + e.1

def splits {X : Q.Obj} : ∀ {Y : Q.Obj}, Path X Y → List (Σ Z : Q.Obj, Path X Z × Path Z Y)
  | _, .nil => [⟨X, .nil, .nil⟩]
  | _, .cons t e => (splits t).map (fun a => ⟨a.1, a.2.1, a.2.2.cons e⟩) ++ [⟨_, t.cons e, .nil⟩]

def insertionSum {M : Type*} [AddCommGroup M] (ins : ∀ {Z W : Q.Obj}, Path Z W → (Z ⟶ W))
    {X Y : Q.Obj} (φ : Path X Y → M) (t : Path X Y) : M :=
  ((splits t).map fun a => ((splits a.2.2).map fun b =>
    ((pathDeg a.2.1 - a.2.1.length).negOnePow : ℤ) •
      φ ((a.2.1.cons (ins b.2.1)).comp b.2.2)).sum).sum

def cuts {R : GradedLinearQuiver.{w, u'} k} {φ : Q.Obj → R.Obj}
    (F : ∀ {Z W : Q.Obj}, Path Z W → (φ Z ⟶ φ W)) {X : Q.Obj} :
    ∀ {Y : Q.Obj}, Path X Y → List (Σ Z : Q.Obj, Path (φ X) (φ Z) × Path Z Y)
  | _, .nil => [⟨X, .nil, .nil⟩]
  | _, .cons t e => (cuts F t).flatMap fun c =>
      [⟨c.1, c.2.1, c.2.2.cons e⟩, ⟨_, c.2.1.cons (F (c.2.2.cons e)), .nil⟩]

def idMap {X : Q.Obj} : ∀ {Y : Q.Obj}, Path X Y → Q.Hom X Y
  | _, .cons .nil e => e.2
  | _, _ => 0

theorem arrow_ext {X Y : Q.Obj} {e e' : X ⟶ Y} (h₁ : e.1 = e'.1)
    (h₂ : (e.2 : Q.Hom X Y) = e'.2) : e = e' := by
  obtain ⟨n, x, hx⟩ := e
  obtain ⟨n', x', hx'⟩ := e'
  dsimp only at h₁ h₂
  subst h₁ h₂
  rfl

theorem pathDeg_single {X Y : Q.Obj} (e : X ⟶ Y) :
    pathDeg (Path.nil.cons e) + 2 - ((Path.nil.cons e).length : ℤ) = e.1 + 1 := by
  simp only [pathDeg, Path.length_cons, Path.length_nil, Nat.cast_add, Nat.cast_zero,
    Nat.cast_one]
  omega

theorem pathDeg_pair {X Y Z : Q.Obj} (e : X ⟶ Y) (e' : Y ⟶ Z) :
    pathDeg ((Path.nil.cons e).cons e') + 2 - (((Path.nil.cons e).cons e').length : ℤ) =
      e.1 + e'.1 := by
  simp only [pathDeg, Path.length_cons, Path.length_nil, Nat.cast_add, Nat.cast_zero,
    Nat.cast_one]
  omega

theorem cons_comp {X Y Z W : Q.Obj} (p : Path X Y) (e : Y ⟶ Z) (s : Path Z W) :
    (p.cons e).comp s = p.comp ((Path.nil.cons e).comp s) := by
  rw [← Path.comp_assoc]
  rfl

theorem splits_eq_cons {X : Q.Obj} : ∀ {Y : Q.Obj} (t : Path X Y), ∃ l,
    splits t = ⟨X, .nil, t⟩ :: l ∧ ∀ a ∈ l, 1 ≤ a.2.1.length
  | _, .nil => ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩
  | _, .cons t e => by
    obtain ⟨l, hl, hl'⟩ := splits_eq_cons t
    rw [splits, hl, List.map_cons, List.cons_append]
    refine ⟨_, rfl, fun a ha => ?_⟩
    rw [List.mem_append, List.mem_map, List.mem_singleton] at ha
    rcases ha with ⟨b, hb, rfl⟩ | rfl
    · exact hl' b hb
    · exact Nat.le_add_left 1 _

theorem splits_eq_append {X : Q.Obj} :
    ∀ {Y : Q.Obj} (t : Path X Y), ∃ l : List (Σ Z : Q.Obj, Path X Z × Path Z Y),
    splits t = l ++ [⟨Y, t, .nil⟩] ∧ ∀ a ∈ l, 1 ≤ a.2.2.length
  | _, .nil => ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩
  | _, .cons t e => by
    rw [splits]
    refine ⟨_, rfl, fun a ha => ?_⟩
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    exact Nat.le_add_left 1 _

theorem sum_map_flatMap_pair {α β M : Type*} [AddCommMonoid M] (l : List α) (x y : α → β)
    (g : β → M) :
    ((l.flatMap fun c => [x c, y c]).map g).sum = (l.map fun c => g (x c) + g (y c)).sum := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, ih]

theorem cuts_deg {R : GradedLinearQuiver.{w, u'} k} {φ : Q.Obj → R.Obj}
    (F : ∀ {Z W : Q.Obj}, Path Z W → (φ Z ⟶ φ W))
    (hF : ∀ {Z W : Q.Obj} (p : Path Z W), (F p).1 = pathDeg p + 1 - p.length) {X : Q.Obj} :
    ∀ {Y : Q.Obj} (t : Path X Y), ∀ c ∈ cuts F t,
      pathDeg c.2.1 - c.2.1.length + (pathDeg c.2.2 - c.2.2.length) = pathDeg t - t.length
  | _, .nil, c, hc => by
    rw [cuts, List.mem_singleton] at hc
    subst hc
    rfl
  | _, .cons t e, c, hc => by
    rw [cuts, List.mem_flatMap] at hc
    obtain ⟨c', hc', hc⟩ := hc
    have ih := cuts_deg F hF t c' hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp only [pathDeg, Path.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
      omega
    · have h := hF (c'.2.2.cons e)
      simp only [pathDeg, Path.length_cons, Path.length_nil, Nat.cast_add, Nat.cast_one,
        Nat.cast_zero] at ih h ⊢
      omega

theorem cuts_deg_cons {R : GradedLinearQuiver.{w, u'} k} {φ : Q.Obj → R.Obj}
    (F : ∀ {Z W : Q.Obj}, Path Z W → (φ Z ⟶ φ W))
    (hF : ∀ {Z W : Q.Obj} (p : Path Z W), (F p).1 = pathDeg p + 1 - p.length) {X Y : Q.Obj}
    (t : Path X Y) (c : Σ Z : Q.Obj, Path (φ X) (φ Z) × Path Z Y) (hc : c ∈ cuts F t)
    (x : φ c.1 ⟶ φ Y) (hx : x.1 = pathDeg c.2.2 + 1 - c.2.2.length) :
    pathDeg (c.2.1.cons x) + 1 - ((c.2.1.cons x).length : ℤ) = pathDeg t + 1 - t.length := by
  have hd := cuts_deg F hF t c hc
  simp only [pathDeg, Path.length_cons, Nat.cast_add, Nat.cast_one]
  omega

theorem idMap_mem {X : Q.Obj} : ∀ {Y : Q.Obj} (p : Path X Y),
    idMap p ∈ Q.homDeg X Y (pathDeg p + 1 - p.length)
  | _, .nil => zero_mem _
  | _, .cons .nil e => by
    have h : pathDeg (Path.nil.cons e) + 1 - ((Path.nil.cons e).length : ℤ) = e.1 := by
      simp only [pathDeg, Path.length_cons, Path.length_nil, Nat.cast_add, Nat.cast_zero,
        Nat.cast_one]
      omega
    rw [h]
    exact e.2.2
  | _, .cons (.cons _ _) _ => zero_mem _

theorem idMap_cons_cons {X Y Z W : Q.Obj} (p : Path X Y) (e' : Y ⟶ Z) (e : Z ⟶ W) :
    idMap ((p.cons e').cons e) = 0 := rfl

theorem idMap_eq_zero {X : Q.Obj} : ∀ {Y : Q.Obj} (p : Path X Y), p.length ≠ 1 → idMap p = 0
  | _, .nil, _ => rfl
  | _, .cons .nil _, h => absurd rfl h
  | _, .cons (.cons _ _) _, _ => rfl

theorem idMap_arrow {X Y : Q.Obj} (e : X ⟶ Y) :
    (⟨_, idMap (Path.nil.cons e), idMap_mem (Path.nil.cons e)⟩ : X ⟶ Y) = e := by
  refine arrow_ext ?_ rfl
  dsimp only
  simp only [pathDeg, Path.length_cons, Path.length_nil, Nat.cast_add, Nat.cast_zero,
    Nat.cast_one]
  omega

end GradedLinearQuiver

open GradedLinearQuiver

structure AInfinityCategory {k : Type w} [CommRing k] (Q : GradedLinearQuiver.{w, u} k) where
  μ : ∀ {X Y : Q.Obj}, Path X Y → Q.Hom X Y
  μ_mem : ∀ {X Y : Q.Obj} (p : Path X Y), μ p ∈ Q.homDeg X Y (pathDeg p + 2 - p.length)
  μ_nil : ∀ X : Q.Obj, μ (Path.nil : Path X X) = 0
  μ_add : ∀ {X Y Z W : Q.Obj} {n : ℤ} (p : Path X Y) (f g : Q.homDeg Y Z n) (s : Path Z W),
    μ ((p.cons ⟨n, f + g⟩).comp s) = μ ((p.cons ⟨n, f⟩).comp s) + μ ((p.cons ⟨n, g⟩).comp s)
  μ_smul : ∀ {X Y Z W : Q.Obj} {n : ℤ} (p : Path X Y) (c : k) (f : Q.homDeg Y Z n) (s : Path Z W),
    μ ((p.cons ⟨n, c • f⟩).comp s) = c • μ ((p.cons ⟨n, f⟩).comp s)
  relation : ∀ {X Y : Q.Obj} (t : Path X Y), insertionSum (fun q => ⟨_, μ q, μ_mem q⟩) μ t = 0

namespace AInfinityCategory
variable {k : Type w} [CommRing k] {Q : GradedLinearQuiver.{w, u} k} (A : AInfinityCategory Q)

def IsDG : Prop := ∀ {X Y : Q.Obj} (p : Path X Y), 3 ≤ p.length → A.μ p = 0

def mu1 (X Y : Q.Obj) (n : ℤ) : Q.homDeg X Y n →ₗ[k] Q.Hom X Y where
  toFun f := A.μ (Path.nil.cons ⟨n, f⟩)
  map_add' f g := A.μ_add .nil f g .nil
  map_smul' c f := A.μ_smul .nil c f .nil

def mu2 {X Y Z : Q.Obj} (a : X ⟶ Y) (b : Y ⟶ Z) : Q.Hom X Z := A.μ ((Path.nil.cons a).cons b)

def mu3 {X Y Z W : Q.Obj} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) : Q.Hom X W :=
  A.μ (((Path.nil.cons a).cons b).cons c)

theorem mu1_mem {X Y : Q.Obj} {n : ℤ} (a : Q.homDeg X Y n) :
    A.mu1 X Y n a ∈ Q.homDeg X Y (n + 1) := by
  have h := A.μ_mem (Path.nil.cons ⟨n, a⟩)
  rwa [pathDeg_single] at h

theorem mu2_mem {X Y Z : Q.Obj} {n m : ℤ} (a : Q.homDeg X Y n) (b : Q.homDeg Y Z m) :
    A.mu2 ⟨n, a⟩ ⟨m, b⟩ ∈ Q.homDeg X Z (n + m) := by
  have h := A.μ_mem ((Path.nil.cons (⟨n, a⟩ : X ⟶ Y)).cons (⟨m, b⟩ : Y ⟶ Z))
  rwa [pathDeg_pair] at h

def cycles (n : ℤ) (X Y : Q.Obj) : Submodule k (Q.homDeg X Y n) := LinearMap.ker (A.mu1 X Y n)

def boundaries (n : ℤ) (X Y : Q.Obj) : Submodule k (Q.homDeg X Y n) :=
  (LinearMap.range (A.mu1 X Y (n - 1))).comap (Q.homDeg X Y n).subtype

abbrev cohomology (n : ℤ) (X Y : Q.Obj) : Type u :=
  A.cycles n X Y ⧸ (A.boundaries n X Y).comap (A.cycles n X Y).subtype

abbrev cohomologyZero (X Y : Q.Obj) : Type u := A.cohomology 0 X Y

def cyclesComp (n m : ℤ) (X Y Z : Q.Obj) :
    A.cycles m Y Z →ₗ[k] A.cycles n X Y →ₗ[k] A.cohomology (n + m) X Z :=
  LinearMap.mk₂ k (fun (b : A.cycles m Y Z) (a : A.cycles n X Y) => (n.negOnePow : ℤ) •
      Submodule.Quotient.mk (⟨⟨_, A.mu2_mem a.1 b.1⟩, by
        have hz : ∀ {X' Y' Z' W' : Q.Obj} {i : ℤ} (p : Path X' Y') (x : Q.Hom Y' Z')
            (hx : x ∈ Q.homDeg Y' Z' i), x = 0 → ∀ s : Path Z' W',
              A.μ ((p.cons ⟨i, ⟨x, hx⟩⟩).comp s) = 0 := by
          rintro X' Y' Z' W' i p x hx rfl s
          have h := A.μ_add p ⟨0, hx⟩ ⟨0, hx⟩ s
          rwa [show (⟨0, hx⟩ + ⟨0, hx⟩ : Q.homDeg Y' Z' i) = ⟨0, hx⟩ from
            Subtype.ext (add_zero 0), left_eq_add] at h
        have ha : A.μ (Path.nil.cons (⟨n, a.1⟩ : X ⟶ Y)) = 0 := LinearMap.mem_ker.1 a.2
        have hb : A.μ (Path.nil.cons (⟨m, b.1⟩ : Y ⟶ Z)) = 0 := LinearMap.mem_ker.1 b.2
        have hr := A.relation ((Path.nil.cons (⟨n, a.1⟩ : X ⟶ Y)).cons (⟨m, b.1⟩ : Y ⟶ Z))
        simp only [insertionSum, splits, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append, List.sum_cons, List.sum_nil, A.μ_nil, hz, smul_zero, add_zero,
          zero_add, pathDeg, Path.length_nil, Nat.cast_zero, sub_self, Int.negOnePow_zero,
          Units.val_one, one_smul, ha, hb] at hr
        show A.μ (Path.nil.cons (⟨n + m, ⟨_, A.mu2_mem a.1 b.1⟩⟩ : X ⟶ Z)) = 0
        refine Eq.trans ?_ hr
        refine congrArg (fun e : X ⟶ Z => A.μ (Path.nil.cons e)) (arrow_ext ?_ rfl)
        simp only [Path.length_cons, Path.length_nil]
        omega⟩ : A.cycles (n + m) X Z))
    (fun b b' a => by
      refine Eq.trans ?_ (smul_add _ _ _)
      refine congrArg _ (Eq.trans ?_ (Submodule.Quotient.mk_add _))
      exact congrArg _ (Subtype.ext (Subtype.ext (A.μ_add (Path.nil.cons ⟨n, a.1⟩) b.1 b'.1 .nil))))
    (fun c b a => by
      refine Eq.trans ?_ (smul_comm c _ _).symm
      refine congrArg _ (Eq.trans ?_ (Submodule.Quotient.mk_smul _ _ _))
      exact congrArg _ (Subtype.ext (Subtype.ext (A.μ_smul (Path.nil.cons ⟨n, a.1⟩) c b.1 .nil))))
    (fun b a a' => by
      refine Eq.trans ?_ (smul_add _ _ _)
      refine congrArg _ (Eq.trans ?_ (Submodule.Quotient.mk_add _))
      exact congrArg _ (Subtype.ext (Subtype.ext (A.μ_add .nil a.1 a'.1 (Path.nil.cons ⟨m, b.1⟩)))))
    (fun c b a => by
      refine Eq.trans ?_ (smul_comm c _ _).symm
      refine congrArg _ (Eq.trans ?_ (Submodule.Quotient.mk_smul _ _ _))
      exact congrArg _ (Subtype.ext (Subtype.ext (A.μ_smul .nil c a.1 (Path.nil.cons ⟨m, b.1⟩)))))

def cohomologyComp (n m : ℤ) (X Y Z : Q.Obj) :
    A.cohomology m Y Z →ₗ[k] A.cohomology n X Y →ₗ[k] A.cohomology (n + m) X Z :=
  LinearMap.liftQ₂ _ _ (A.cyclesComp n m X Y Z)
    (fun b hb => LinearMap.mem_ker.2 (LinearMap.ext fun a => by
      obtain ⟨b', hb'⟩ := hb
      rw [LinearMap.zero_apply, cyclesComp, LinearMap.mk₂_apply,
        (Submodule.Quotient.mk_eq_zero _).2, smul_zero]
      have hz : ∀ {X' Y' Z' W' : Q.Obj} {i : ℤ} (p : Path X' Y') (x : Q.Hom Y' Z')
          (hx : x ∈ Q.homDeg Y' Z' i), x = 0 → ∀ s : Path Z' W',
            A.μ ((p.cons ⟨i, ⟨x, hx⟩⟩).comp s) = 0 := by
        rintro X' Y' Z' W' i p x hx rfl s
        have h := A.μ_add p ⟨0, hx⟩ ⟨0, hx⟩ s
        rwa [show (⟨0, hx⟩ + ⟨0, hx⟩ : Q.homDeg Y' Z' i) = ⟨0, hx⟩ from
          Subtype.ext (add_zero 0), left_eq_add] at h
      have hR : ∀ {i j : ℤ} (x : Q.Hom X Z) (hx : x ∈ Q.homDeg X Z i), i = j →
          A.μ (Path.nil.cons ⟨i, ⟨x, hx⟩⟩) ∈ LinearMap.range (A.mu1 X Z j) := by
        rintro i j x hx rfl
        exact ⟨⟨x, hx⟩, rfl⟩
      have key : ∀ (R : Submodule k (Q.Hom X Z)) (u : ℤˣ) (x y : Q.Hom X Z),
          x + (u : ℤ) • y = 0 → x ∈ R → y ∈ R := by
        intro R u x y h hx
        have h2 := zsmul_mem ((eq_neg_of_add_eq_zero_right h).symm ▸ R.neg_mem hx) (u : ℤ)
        rwa [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at h2
      have ha : A.μ (Path.nil.cons (⟨n, a.1⟩ : X ⟶ Y)) = 0 := LinearMap.mem_ker.1 a.2
      have hr := A.relation ((Path.nil.cons (⟨n, a.1⟩ : X ⟶ Y)).cons (⟨_, b'⟩ : Y ⟶ Z))
      simp only [insertionSum, splits, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.sum_cons, List.sum_nil, A.μ_nil, hz, smul_zero, add_zero,
        zero_add, pathDeg, Path.length_nil, Nat.cast_zero, sub_self, Int.negOnePow_zero,
        Units.val_one, one_smul, ha] at hr
      show A.μ ((Path.nil.cons (⟨n, a.1⟩ : X ⟶ Y)).cons ⟨m, b.1⟩) ∈
        LinearMap.range (A.mu1 X Z (n + m - 1))
      rw [congrArg (fun e : Y ⟶ Z => A.μ ((Path.nil.cons (⟨n, a.1⟩ : X ⟶ Y)).cons e))
        (arrow_ext (e' := ⟨_, ⟨_, A.μ_mem (Path.nil.cons (⟨_, b'⟩ : Y ⟶ Z))⟩⟩) ?_ hb'.symm)]
      · exact key _ _ _ _ hr (hR _ _ (by simp only [Path.length_cons, Path.length_nil]; omega))
      · simp only [pathDeg, Path.length_cons, Path.length_nil]
        omega))
    (fun a ha => LinearMap.mem_ker.2 (LinearMap.ext fun b => by
      obtain ⟨a', ha'⟩ := ha
      rw [LinearMap.zero_apply, LinearMap.flip_apply, cyclesComp, LinearMap.mk₂_apply,
        (Submodule.Quotient.mk_eq_zero _).2, smul_zero]
      have hz : ∀ {X' Y' Z' W' : Q.Obj} {i : ℤ} (p : Path X' Y') (x : Q.Hom Y' Z')
          (hx : x ∈ Q.homDeg Y' Z' i), x = 0 → ∀ s : Path Z' W',
            A.μ ((p.cons ⟨i, ⟨x, hx⟩⟩).comp s) = 0 := by
        rintro X' Y' Z' W' i p x hx rfl s
        have h := A.μ_add p ⟨0, hx⟩ ⟨0, hx⟩ s
        rwa [show (⟨0, hx⟩ + ⟨0, hx⟩ : Q.homDeg Y' Z' i) = ⟨0, hx⟩ from
          Subtype.ext (add_zero 0), left_eq_add] at h
      have hR : ∀ {i j : ℤ} (x : Q.Hom X Z) (hx : x ∈ Q.homDeg X Z i), i = j →
          A.μ (Path.nil.cons ⟨i, ⟨x, hx⟩⟩) ∈ LinearMap.range (A.mu1 X Z j) := by
        rintro i j x hx rfl
        exact ⟨⟨x, hx⟩, rfl⟩
      have hb : A.μ (Path.nil.cons (⟨m, b.1⟩ : Y ⟶ Z)) = 0 := LinearMap.mem_ker.1 b.2
      have hr := A.relation ((Path.nil.cons (⟨_, a'⟩ : X ⟶ Y)).cons (⟨m, b.1⟩ : Y ⟶ Z))
      simp only [insertionSum, splits, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.sum_cons, List.sum_nil, A.μ_nil, hz, smul_zero, add_zero,
        zero_add, pathDeg, Path.length_nil, Nat.cast_zero, sub_self, Int.negOnePow_zero,
        Units.val_one, one_smul, hb] at hr
      show A.μ ((Path.nil.cons (⟨n, a.1⟩ : X ⟶ Y)).cons ⟨m, b.1⟩) ∈
        LinearMap.range (A.mu1 X Z (n + m - 1))
      rw [congrArg (fun e : X ⟶ Y => A.μ ((Path.nil.cons e).cons (⟨m, b.1⟩ : Y ⟶ Z)))
        (arrow_ext (e' := ⟨_, ⟨_, A.μ_mem (Path.nil.cons (⟨_, a'⟩ : X ⟶ Y))⟩⟩) ?_ ha'.symm)]
      · exact (eq_neg_of_add_eq_zero_left hr) ▸ Submodule.neg_mem _
          (hR _ _ (by simp only [Path.length_cons, Path.length_nil]; omega))
      · simp only [pathDeg, Path.length_cons, Path.length_nil]
        omega))

def IsCohomologicalUnit (X : Q.Obj) (u : Q.Hom X X) : Prop :=
  ∃ hu : u ∈ Q.homDeg X X 0, A.mu1 X X 0 ⟨u, hu⟩ = 0 ∧ ∀ (W : Q.Obj) (n : ℤ),
    (∀ a : Q.homDeg W X n, A.mu1 W X n a = 0 →
      (n.negOnePow : ℤ) • A.mu2 ⟨n, a⟩ ⟨0, u, hu⟩ - a ∈ LinearMap.range (A.mu1 W X (n - 1))) ∧
    ∀ a : Q.homDeg X W n, A.mu1 X W n a = 0 →
      A.mu2 ⟨0, u, hu⟩ ⟨n, a⟩ - a ∈ LinearMap.range (A.mu1 X W (n - 1))

def IsCUnital : Prop := ∀ X : Q.Obj, ∃ u, A.IsCohomologicalUnit X u

def IsCohomologicalIso {X Y : Q.Obj} (f : Q.homDeg X Y 0) : Prop :=
  A.mu1 X Y 0 f = 0 ∧ ∃ g : Q.homDeg Y X 0, A.mu1 Y X 0 g = 0 ∧
    A.IsCohomologicalUnit X (A.mu2 ⟨0, f⟩ ⟨0, g⟩) ∧ A.IsCohomologicalUnit Y (A.mu2 ⟨0, g⟩ ⟨0, f⟩)

def IsShift (X SX : Q.Obj) : Prop :=
  ∃ c : Q.homDeg SX X 1, A.mu1 SX X 1 c = 0 ∧ ∀ (T : Q.Obj) (n : ℤ),
    (∀ a : Q.homDeg T SX n, A.mu1 T SX n a = 0 →
      A.mu2 ⟨n, a⟩ ⟨1, c⟩ ∈ LinearMap.range (A.mu1 T X n) →
        (a : Q.Hom T SX) ∈ LinearMap.range (A.mu1 T SX (n - 1))) ∧
    ∀ b : Q.homDeg T X (n + 1), A.mu1 T X (n + 1) b = 0 → ∃ a : Q.homDeg T SX n,
      A.mu1 T SX n a = 0 ∧ A.mu2 ⟨n, a⟩ ⟨1, c⟩ - b ∈ LinearMap.range (A.mu1 T X n)

def IsExactTriangle {X Y Z : Q.Obj} (f : Q.homDeg X Y 0) (g : Q.homDeg Y Z 0)
    (h : Q.homDeg Z X 1) : Prop :=
  A.mu1 X Y 0 f = 0 ∧ A.mu1 Y Z 0 g = 0 ∧ A.mu1 Z X 1 h = 0 ∧
  ∃ κ : Q.homDeg X Z (-1), A.mu1 X Z (-1) κ = -A.mu2 ⟨0, f⟩ ⟨0, g⟩ ∧ ∀ (T : Q.Obj) (n : ℤ),
    let Φ := fun (x : Q.homDeg T X (n + 1)) (y : Q.homDeg T Y n) =>
      A.mu2 ⟨_, x⟩ ⟨_, κ⟩ + A.mu2 ⟨_, y⟩ ⟨0, g⟩ + A.mu3 ⟨_, x⟩ ⟨0, f⟩ ⟨0, g⟩
    let IsConeCycle := fun (x : Q.homDeg T X (n + 1)) (y : Q.homDeg T Y n) =>
      A.mu1 T X (n + 1) x = 0 ∧ A.mu1 T Y n y + A.mu2 ⟨_, x⟩ ⟨0, f⟩ = 0
    (∀ x y, IsConeCycle x y → Φ x y ∈ LinearMap.range (A.mu1 T Z (n - 1)) →
      ∃ (x' : Q.homDeg T X n) (y' : Q.homDeg T Y (n - 1)),
        A.mu1 T X n x' = x ∧ A.mu1 T Y (n - 1) y' + A.mu2 ⟨_, x'⟩ ⟨0, f⟩ = y) ∧
    (∀ z : Q.homDeg T Z n, A.mu1 T Z n z = 0 → ∃ x y, IsConeCycle x y ∧
      Φ x y - z ∈ LinearMap.range (A.mu1 T Z (n - 1))) ∧
    ∀ x y (z : Q.homDeg T Z n), IsConeCycle x y → Φ x y - z ∈ LinearMap.range (A.mu1 T Z (n - 1)) →
      A.mu2 ⟨_, z⟩ ⟨1, h⟩ - x ∈ LinearMap.range (A.mu1 T X n)

def IsTriangulated : Prop :=
  Nonempty Q.Obj ∧ (∀ X, ∃ SX, A.IsShift X SX) ∧ (∀ SX, ∃ X, A.IsShift X SX) ∧ ∀ (X Y : Q.Obj)
    (f : Q.homDeg X Y 0), A.mu1 X Y 0 f = 0 → ∃ (Z : Q.Obj) (g : Q.homDeg Y Z 0)
      (h : Q.homDeg Z X 1), A.IsExactTriangle f g h

inductive IsGeneratedBy (S : Set Q.Obj) : Q.Obj → Prop
  | of {X} : X ∈ S → IsGeneratedBy S X
  | iso {X Y} (f : Q.homDeg X Y 0) : IsGeneratedBy S X → A.IsCohomologicalIso f → IsGeneratedBy S Y
  | shift {X SX} : IsGeneratedBy S X → A.IsShift X SX → IsGeneratedBy S SX
  | desusp {X SX} : IsGeneratedBy S SX → A.IsShift X SX → IsGeneratedBy S X
  | cone {X Y Z} (f : Q.homDeg X Y 0) (g : Q.homDeg Y Z 0) (h : Q.homDeg Z X 1) :
      IsGeneratedBy S X → IsGeneratedBy S Y → A.IsExactTriangle f g h → IsGeneratedBy S Z

end AInfinityCategory

open AInfinityCategory

structure AInfinityFunctor {k : Type w} [CommRing k] {Q : GradedLinearQuiver.{w, u} k}
    {R : GradedLinearQuiver.{w, u'} k} (A : AInfinityCategory Q) (B : AInfinityCategory R) where
  obj : Q.Obj → R.Obj
  map : ∀ {X Y : Q.Obj}, Path X Y → R.Hom (obj X) (obj Y)
  map_mem : ∀ {X Y : Q.Obj} (p : Path X Y), map p ∈ R.homDeg _ _ (pathDeg p + 1 - p.length)
  map_nil : ∀ X : Q.Obj, map (Path.nil : Path X X) = 0
  map_add : ∀ {X Y Z W : Q.Obj} {n : ℤ} (p : Path X Y) (f g : Q.homDeg Y Z n) (s : Path Z W),
    map ((p.cons ⟨n, f + g⟩).comp s) = map ((p.cons ⟨n, f⟩).comp s) + map ((p.cons ⟨n, g⟩).comp s)
  map_smul : ∀ {X Y Z W : Q.Obj} {n : ℤ} (p : Path X Y) (c : k) (f : Q.homDeg Y Z n)
    (s : Path Z W), map ((p.cons ⟨n, c • f⟩).comp s) = c • map ((p.cons ⟨n, f⟩).comp s)
  relation : ∀ {X Y : Q.Obj} (t : Path X Y),
    ((cuts (φ := obj) (fun p => ⟨_, map p, map_mem p⟩) t).map fun c =>
      B.μ (c.2.1.cons ⟨_, map c.2.2, map_mem c.2.2⟩)).sum =
    insertionSum (fun q => ⟨_, A.μ q, A.μ_mem q⟩) map t

namespace AInfinityFunctor
variable {k : Type w} [CommRing k] {Q : GradedLinearQuiver.{w, u} k}
  {R : GradedLinearQuiver.{w, u'} k} {A : AInfinityCategory Q} {B : AInfinityCategory R}
  (F : AInfinityFunctor A B)

def map1 {X Y : Q.Obj} {n : ℤ} (a : Q.homDeg X Y n) : R.Hom (F.obj X) (F.obj Y) :=
  F.map (Path.nil.cons ⟨n, a⟩)

def IsCUnital : Prop :=
  A.IsCUnital ∧ B.IsCUnital ∧ ∀ (X : Q.Obj) (u : Q.homDeg X X 0), A.IsCohomologicalUnit X u →
    B.IsCohomologicalUnit (F.obj X) (F.map1 u)

def IsCohomologicallyFullyFaithful : Prop :=
  ∀ (X Y : Q.Obj) (n : ℤ),
    (∀ z : Q.homDeg X Y n, A.mu1 X Y n z = 0 →
      F.map1 z ∈ LinearMap.range (B.mu1 _ _ (n - 1)) →
        (z : Q.Hom X Y) ∈ LinearMap.range (A.mu1 X Y (n - 1))) ∧
    ∀ w : R.homDeg (F.obj X) (F.obj Y) n, B.mu1 _ _ n w = 0 → ∃ z : Q.homDeg X Y n,
      A.mu1 X Y n z = 0 ∧ F.map1 z - w ∈ LinearMap.range (B.mu1 _ _ (n - 1))

def IsQuasiEmbedding : Prop := F.IsCUnital ∧ F.IsCohomologicallyFullyFaithful

def IsQuasiEquivalence : Prop :=
  F.IsQuasiEmbedding ∧ ∀ Y : R.Obj, ∃ (X : Q.Obj) (f : R.homDeg (F.obj X) Y 0),
    B.IsCohomologicalIso f

def IsTriangulatedEnvelope [Nonempty Q.Obj] : Prop :=
  A.IsCUnital ∧ B.IsTriangulated ∧ F.IsCohomologicallyFullyFaithful ∧
    ∀ Y, B.IsGeneratedBy (Set.range F.obj) Y

section id

def id (A : AInfinityCategory Q) : AInfinityFunctor A A where
  obj X := X
  map := idMap
  map_mem := idMap_mem
  map_nil _ := rfl
  map_add p f g s := by
    rcases s with _ | ⟨_ | ⟨s, e'⟩, e⟩
    · rcases p with _ | ⟨p, e''⟩
      · rfl
      · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
  map_smul p c f s := by
    rcases s with _ | ⟨_ | ⟨s, e'⟩, e⟩
    · rcases p with _ | ⟨p, e''⟩
      · rfl
      · exact (smul_zero c).symm
    · exact (smul_zero c).symm
    · exact (smul_zero c).symm
  relation t := by
    have hR : insertionSum (fun q => ⟨_, A.μ q, A.μ_mem q⟩) idMap t = A.μ t := by
      obtain ⟨l, hl, hl'⟩ := splits_eq_cons t
      obtain ⟨l₂, hl₂, hl₂'⟩ := splits_eq_append t
      rw [insertionSum, hl, List.map_cons, List.sum_cons]
      dsimp only
      rw [hl₂, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      rw [List.sum_eq_zero, zero_add, List.sum_eq_zero, add_zero]
      · simp only [pathDeg, Path.length_nil, Nat.cast_zero, sub_self, Int.negOnePow_zero,
          Units.val_one, one_smul]
        rfl
      · intro x hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
        have h1 := hl' a ha
        rw [idMap_eq_zero _ ?_, smul_zero]
        rw [Path.length_comp, Path.length_cons]
        omega
      · intro x hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        have h1 := hl₂' b hb
        rw [idMap_eq_zero _ ?_, smul_zero]
        rw [Path.length_comp, Path.length_cons, Path.length_nil]
        omega
    have hz : ∀ {X' Y' Z' W' : Q.Obj} {i : ℤ} (p : Path X' Y') (x : Q.Hom Y' Z')
        (hx : x ∈ Q.homDeg Y' Z' i), x = 0 → ∀ s : Path Z' W',
          A.μ ((p.cons ⟨i, ⟨x, hx⟩⟩).comp s) = 0 := by
      rintro X' Y' Z' W' i p x hx rfl s
      have h := A.μ_add p ⟨0, hx⟩ ⟨0, hx⟩ s
      rwa [show (⟨0, hx⟩ + ⟨0, hx⟩ : Q.homDeg Y' Z' i) = ⟨0, hx⟩ from
        Subtype.ext (add_zero 0), left_eq_add] at h
    have hz₀ : ∀ {X' Y' Z' : Q.Obj} {i : ℤ} (p : Path X' Y') (x : Q.Hom Y' Z')
        (hx : x ∈ Q.homDeg Y' Z' i), x = 0 → A.μ (p.cons ⟨i, ⟨x, hx⟩⟩) = 0 :=
      fun p x hx h0 => hz p x hx h0 .nil
    have hc : ∀ {X' Y' Z' V : Q.Obj} (t : Path X' Y') (e : Y' ⟶ Z') (s : Path Z' V),
        ((cuts (φ := fun X => X) (fun p => ⟨_, idMap p, idMap_mem p⟩) t).map fun c =>
          A.μ ((c.2.1.cons ⟨_, idMap (c.2.2.cons e), idMap_mem (c.2.2.cons e)⟩).comp s)).sum =
        A.μ ((t.cons e).comp s) := by
      intro X' Y' Z' V t
      induction t generalizing Z' V with
      | nil =>
        intro e s
        simp only [cuts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          idMap_arrow]
      | cons t e' ih =>
        intro e s
        rw [cons_comp (t.cons e') e s, ← ih e' ((Path.nil.cons e).comp s), cuts,
          sum_map_flatMap_pair]
        congr 1
        refine List.map_congr_left fun c _ => ?_
        dsimp only
        rw [hz _ _ _ (idMap_cons_cons _ _ _), zero_add, idMap_arrow, cons_comp]
    rw [hR]
    rcases t with _ | ⟨t, e⟩
    · simp only [cuts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact (hz₀ _ _ _ rfl).trans (A.μ_nil _).symm
    · have h := hc t e .nil
      rw [cuts, sum_map_flatMap_pair]
      simp only [Path.comp_nil] at h
      rw [← h]
      congr 1
      refine List.map_congr_left fun c _ => ?_
      dsimp only
      rw [hz₀ _ (idMap Path.nil) _ rfl, add_zero]

end id

section comp

variable {S : GradedLinearQuiver.{w, u''} k} {C : AInfinityCategory S}

def compMap (G : AInfinityFunctor B C) {X Y : Q.Obj} (t : Path X Y) :
    S.Hom (G.obj (F.obj X)) (G.obj (F.obj Y)) :=
  ((cuts (φ := F.obj) (fun p => ⟨_, F.map p, F.map_mem p⟩) t).map fun c =>
    G.map (c.2.1.cons ⟨_, F.map c.2.2, F.map_mem c.2.2⟩)).sum

structure IsCompFunctor (G : AInfinityFunctor B C) : Prop where
  map_add : ∀ {X Y Z W : Q.Obj} {n : ℤ} (p : Path X Y) (f g : Q.homDeg Y Z n) (s : Path Z W),
    F.compMap G ((p.cons ⟨n, f + g⟩).comp s) =
      F.compMap G ((p.cons ⟨n, f⟩).comp s) + F.compMap G ((p.cons ⟨n, g⟩).comp s)
  map_smul : ∀ {X Y Z W : Q.Obj} {n : ℤ} (p : Path X Y) (c : k) (f : Q.homDeg Y Z n)
    (s : Path Z W),
    F.compMap G ((p.cons ⟨n, c • f⟩).comp s) = c • F.compMap G ((p.cons ⟨n, f⟩).comp s)
  relation : ∀ {X Y : Q.Obj} (t : Path X Y),
    ((cuts (φ := fun X => G.obj (F.obj X)) (fun p => ⟨_, F.compMap G p, (by
        refine list_sum_mem fun _ hx => ?_
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
        have h := G.map_mem (d.2.1.cons ⟨_, F.map d.2.2, F.map_mem d.2.2⟩)
        rwa [cuts_deg_cons _ (fun _ => rfl) p d hd _ rfl] at h)⟩)
      t).map fun c => C.μ (c.2.1.cons ⟨_, F.compMap G c.2.2, (by
        refine list_sum_mem fun _ hx => ?_
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
        have h := G.map_mem (d.2.1.cons ⟨_, F.map d.2.2, F.map_mem d.2.2⟩)
        rwa [cuts_deg_cons _ (fun _ => rfl) c.2.2 d hd _ rfl] at h)⟩)).sum =
    insertionSum (fun q => ⟨_, A.μ q, A.μ_mem q⟩) (F.compMap G) t

def comp (G : AInfinityFunctor B C) (h : F.IsCompFunctor G) : AInfinityFunctor A C where
  obj X := G.obj (F.obj X)
  map := F.compMap G
  map_mem t := (by
    refine list_sum_mem fun _ hx => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    have h := G.map_mem (d.2.1.cons ⟨_, F.map d.2.2, F.map_mem d.2.2⟩)
    rwa [cuts_deg_cons _ (fun _ => rfl) t d hd _ rfl] at h)
  map_nil X := by
    rw [compMap, cuts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have key : ∀ {i : ℤ} (x : R.Hom (F.obj X) (F.obj X)) (hx : x ∈ R.homDeg _ _ i), x = 0 →
        G.map (Path.nil.cons ⟨i, ⟨x, hx⟩⟩) = 0 := by
      rintro i x hx rfl
      have h := G.map_add .nil ⟨0, hx⟩ ⟨0, hx⟩ .nil
      rwa [show (⟨0, hx⟩ + ⟨0, hx⟩ : R.homDeg _ _ i) = ⟨0, hx⟩ from Subtype.ext (add_zero 0),
        left_eq_add] at h
    exact key _ _ (F.map_nil X)
  map_add := h.map_add
  map_smul := h.map_smul
  relation := h.relation

end comp

end AInfinityFunctor

end CategoryTheory
