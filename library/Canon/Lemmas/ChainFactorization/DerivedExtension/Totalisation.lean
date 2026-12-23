/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/AlternatingFaceMapComplex.lean
  Copyright (c) 2021 Joël Riou. Authors: Joël Riou, Adam Topaz, Johan Commelin
-/
/-
Totalisation of complexes with faces.
-/
import Canon.ChainFactorization.DGModule
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Totalisation of complexes with faces

A sequence of modules with square-zero differentials and face maps satisfying the semisimplicial
identities has a total differential, `(-1) ^ n d + ∑ i, (-1) ^ i δ i` on level `n`.

* `FaceComplex.totalD_totalD`: it squares to zero.
* `FaceComplex.isHomologyIso_totalMap`: a map that is a quasi-isomorphism on every level is one on
  totals.
* `FaceComplex.isHomologyIso_augment`: an augmentation with an extra degeneracy is a
  quasi-isomorphism.
-/

universe w v v'

noncomputable section

namespace ChainFactorization.DerivedExtension

open scoped DirectSum

variable (R : Type w) [CommRing R]

/-- Modules with differentials and faces, one for each level. -/
structure FaceComplex where
  /-- The module at a level. -/
  obj : ℕ → ModuleCat.{v} R
  /-- The differential at a level. -/
  d : ∀ n, obj n →ₗ[R] obj n
  /-- The faces. -/
  face : ∀ n, Fin (n + 2) → (obj (n + 1) →ₗ[R] obj n)
  d_d : ∀ n x, d n (d n x) = 0
  d_face : ∀ n i x, d n (face n i x) = face n i (d (n + 1) x)
  face_face : ∀ n {i j : Fin (n + 2)}, i ≤ j → ∀ x,
    face n i (face (n + 1) j.succ x) = face n j (face (n + 1) i.castSucc x)

variable {R}

namespace FaceComplex

variable (C : FaceComplex.{w, v} R)

/-- The total module. -/
abbrev Total : Type v := ⨁ n, C.obj n

/-- The sign of a level. -/
abbrev sign (R : Type w) [CommRing R] (n : ℕ) : R := (-1) ^ n

/-- The alternating sum of the faces out of a level, placed in the total module. -/
def boundary : ∀ n, C.obj n →ₗ[R] C.Total
  | 0 => 0
  | n + 1 => DirectSum.lof R ℕ (fun m => C.obj m) n ∘ₗ ∑ i : Fin (n + 2), sign R (i : ℕ) • C.face n i

/-- The total differential. -/
def totalD : C.Total →ₗ[R] C.Total :=
  DirectSum.toModule R ℕ _ fun n =>
    sign R n • (DirectSum.lof R ℕ (fun m => C.obj m) n ∘ₗ C.d n) + C.boundary n

theorem totalD_lof (n : ℕ) (x : C.obj n) :
    C.totalD (DirectSum.lof R ℕ _ n x) =
      sign R n • DirectSum.lof R ℕ _ n (C.d n x) + C.boundary n x := by
  simp [totalD]

theorem boundary_succ (n : ℕ) (x : C.obj (n + 1)) :
    C.boundary (n + 1) x =
      DirectSum.lof R ℕ _ n (∑ i : Fin (n + 2), sign R (i : ℕ) • C.face n i x) := by
  simp [boundary]

/-- The alternating sum of the faces applied twice is zero. -/
theorem sum_face_face (n : ℕ) (x : C.obj (n + 2)) :
    ∑ i : Fin (n + 2), sign R (i : ℕ) •
      C.face n i (∑ j : Fin (n + 3), sign R (j : ℕ) • C.face (n + 1) j x) = 0 := by
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, ← Finset.sum_product']
  let P := Fin (n + 2) × Fin (n + 3)
  let S : Finset P := {ij : P | (ij.2 : ℕ) ≤ (ij.1 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)), ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    lia
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congr_arg Prod.snd h,
      by simpa [φ, Fin.castSucc_castLT] using! congr_arg Fin.castSucc (congr_arg Prod.fst h)⟩
  · rintro ⟨i', j'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred <| ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa [S] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i, j⟩ hij
    have hji : (j : ℕ) ≤ (i : ℕ) := (Finset.mem_filter.mp hij).right
    have h := C.face_face n (i := j.castLT (lt_of_le_of_lt hji i.isLt)) (j := i)
      (by simpa [Fin.le_def] using hji) x
    rw [Fin.castSucc_castLT] at h
    simp only [φ, Fin.val_succ, Fin.val_castLT, ← neg_smul, h, sign]
    congr 1
    rw [pow_succ]
    ring

theorem totalD_boundary (n : ℕ) (x : C.obj n) :
    C.totalD (C.boundary n x) = -(sign R n • C.boundary n (C.d n x)) := by
  match n with
  | 0 => simp [boundary]
  | 1 =>
    rw [boundary_succ, totalD_lof, boundary_succ]
    simp [boundary, C.d_face, map_neg]
    abel
  | n + 2 =>
    have h : C.boundary (n + 1) (∑ i : Fin (n + 3), sign R (i : ℕ) • C.face (n + 1) i x) = 0 := by
      rw [boundary_succ, C.sum_face_face n x, map_zero]
    rw [boundary_succ, totalD_lof, h, add_zero, boundary_succ]
    simp [C.d_face, map_sum, pow_succ]

/-- The total differential squares to zero. -/
theorem totalD_totalD (x : C.Total) : C.totalD (C.totalD x) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | of n x =>
    rw [← DirectSum.lof_eq_of R, totalD_lof, map_add, map_smul, totalD_lof, C.d_d, map_zero,
      smul_zero, zero_add, totalD_boundary]
    abel

/-- The component of the total differential at a level. -/
theorem totalD_apply_top (x : C.Total) {N : ℕ} (hx : ∀ m, N < m → x m = 0) :
    (C.totalD x) N = sign R N • C.d N (x N) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_of x]
  rw [map_sum, DFinsupp.finsetSum_apply, Finset.sum_eq_single N]
  · rw [← DirectSum.lof_eq_of R, totalD_lof]
    rcases N with _ | n
    · simp [boundary, DirectSum.lof_eq_of]
    · rw [boundary_succ]
      simp [DirectSum.lof_eq_of, DirectSum.smul_apply, DirectSum.of_eq_of_ne]
  · intro m hm hne
    have hle : m ≤ N := not_lt.1 fun h => (DFinsupp.mem_support_iff.1 hm) (hx m h)
    rw [← DirectSum.lof_eq_of R, totalD_lof]
    rcases m with _ | n
    · simp [boundary, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne, hne.symm]
    · rw [boundary_succ]
      simp [DirectSum.lof_eq_of, DirectSum.smul_apply, DirectSum.of_eq_of_ne, hne.symm, show N ≠ n by omega]
  · intro h
    simp [DFinsupp.notMem_support_iff.1 h]

theorem totalD_lof_apply_of_lt {n m : ℕ} (h : n < m) (x : C.obj n) :
    (C.totalD (DirectSum.lof R ℕ _ n x)) m = 0 := by
  rw [totalD_lof]
  rcases n with _ | n
  · simp [boundary, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne, h.ne']
  · rw [boundary_succ]
    simp [DirectSum.lof_eq_of, DirectSum.smul_apply, DirectSum.of_eq_of_ne, h.ne', show m ≠ n by omega]

/-- A map of complexes with faces. -/
@[ext]
structure Hom (E : FaceComplex.{w, v'} R) where
  /-- The map at a level. -/
  app : ∀ n, C.obj n →ₗ[R] E.obj n
  app_d : ∀ n x, app n (C.d n x) = E.d n (app n x)
  app_face : ∀ n i x, app n (C.face n i x) = E.face n i (app (n + 1) x)

variable {C} {E : FaceComplex.{w, v'} R}

/-- The map of totals. -/
def totalMap (φ : Hom C E) : C.Total →ₗ[R] E.Total :=
  DirectSum.toModule R ℕ _ fun n => DirectSum.lof R ℕ (fun m => E.obj m) n ∘ₗ φ.app n

theorem totalMap_lof (φ : Hom C E) (n : ℕ) (x : C.obj n) :
    totalMap φ (DirectSum.lof R ℕ _ n x) = DirectSum.lof R ℕ _ n (φ.app n x) := by
  simp [totalMap]

theorem totalMap_apply (φ : Hom C E) (x : C.Total) (m : ℕ) :
    (totalMap φ x) m = φ.app m (x m) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | of n x =>
    rw [← DirectSum.lof_eq_of R, totalMap_lof]
    rcases eq_or_ne m n with rfl | h
    · simp [DirectSum.lof_eq_of]
    · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne, h]

theorem totalMap_totalD (φ : Hom C E) (x : C.Total) :
    totalMap φ (C.totalD x) = E.totalD (totalMap φ x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | of n x =>
    rw [← DirectSum.lof_eq_of R, totalMap_lof, totalD_lof, totalD_lof, map_add, map_smul,
      totalMap_lof, φ.app_d]
    rcases n with _ | n
    · simp [boundary]
    · simp [boundary_succ, totalMap_lof, φ.app_face]

/-- A relative cycle below a level is a relative boundary. -/
theorem exists_relative_boundary (φ : Hom C E)
    (h : ∀ n, IsHomologyIso (C.d n) (E.d n) (φ.app n)) :
    ∀ (N : ℕ) (x : C.Total) (z : E.Total), (∀ m, N ≤ m → x m = 0) → (∀ m, N ≤ m → z m = 0) →
      C.totalD x = 0 → totalMap φ x = E.totalD z →
      ∃ y w, x = C.totalD y ∧ z = totalMap φ y + E.totalD w := by
  intro N
  induction N with
  | zero =>
    intro x z hx hz _ _
    have hx0 : x = 0 := DFinsupp.ext fun m => hx m m.zero_le
    have hz0 : z = 0 := DFinsupp.ext fun m => hz m m.zero_le
    exact ⟨0, 0, by simp [hx0], by simp [hz0]⟩
  | succ N ih =>
    intro x z hx hz hDx hφ
    have hsign : sign R N * sign R N = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hdx : C.d N (x N) = 0 := by
      have h₁ := C.totalD_apply_top x (N := N) fun m hm => hx m hm
      rw [hDx] at h₁
      simpa [smul_smul, hsign] using (congrArg (sign R N • ·) h₁).symm
    have hφx : φ.app N (x N) = E.d N (sign R N • z N) := by
      have h₁ := E.totalD_apply_top z (N := N) fun m hm => hz m hm
      rw [← hφ, totalMap_apply] at h₁
      rw [h₁, map_smul]
    obtain ⟨y₀, hy₀⟩ := (h N).2.1 (x N) hdx ⟨_, hφx.symm⟩
    obtain ⟨c, hc, w₀, hw₀⟩ := (h N).2.2 (z N - sign R N • φ.app N y₀) (by
      rw [map_sub, map_smul, ← φ.app_d, hy₀, hφx, map_smul, smul_smul, hsign, one_smul, sub_self])
    let u := sign R N • y₀ + c
    let v := sign R N • w₀
    let y₁ := DirectSum.lof R ℕ (fun m => C.obj m) N u
    let w₁ := DirectSum.lof R ℕ (fun m => E.obj m) N v
    have hy₁ : y₁ N = u := by simp [y₁, DirectSum.lof_eq_of]
    have hw₁ : w₁ N = v := by simp [w₁, DirectSum.lof_eq_of]
    have hy₁' : ∀ m, N < m → y₁ m = 0 := fun m hm => by
      simp [y₁, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne, hm.ne']
    have hw₁' : ∀ m, N < m → w₁ m = 0 := fun m hm => by
      simp [w₁, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne, hm.ne']
    have hyN : (C.totalD y₁) N = x N := by
      rw [C.totalD_apply_top y₁ hy₁', hy₁]
      simp [u, hy₀, hc, smul_smul, hsign]
    have hwN : (E.totalD w₁) N = E.d N w₀ := by
      rw [E.totalD_apply_top w₁ hw₁', hw₁]
      simp [v, smul_smul, hsign]
    obtain ⟨y, w, hy, hw⟩ := ih (x - C.totalD y₁) (z - totalMap φ y₁ - E.totalD w₁)
      (fun m hm => by
        rcases hm.eq_or_lt with rfl | hlt
        · simp [hyN]
        · rw [DirectSum.sub_apply, hx m hlt, C.totalD_lof_apply_of_lt hlt, sub_zero])
      (fun m hm => by
        rw [DirectSum.sub_apply, DirectSum.sub_apply, totalMap_apply]
        rcases hm.eq_or_lt with rfl | hlt
        · rw [hwN, hy₁, hw₀]
          simp only [u, map_add, map_smul]
          abel
        · rw [hz m hlt, E.totalD_lof_apply_of_lt hlt, hy₁' m hlt, map_zero, sub_zero, sub_zero])
      (by simp [hDx, totalD_totalD])
      (by simp [hφ, totalMap_totalD, totalD_totalD])
    exact ⟨y₁ + y, w₁ + w, by rw [map_add, ← hy]; abel, by
      rw [map_add, map_add, ← sub_eq_iff_eq_add'.2 hw]; abel⟩

/-- A levelwise quasi-isomorphism gives a quasi-isomorphism of totals. -/
theorem isHomologyIso_totalMap (φ : Hom C E)
    (h : ∀ n, IsHomologyIso (C.d n) (E.d n) (φ.app n)) :
    IsHomologyIso C.totalD E.totalD (totalMap φ) := by
  classical
  have key : ∀ x z, C.totalD x = 0 → totalMap φ x = E.totalD z →
      ∃ y w, x = C.totalD y ∧ z = totalMap φ y + E.totalD w := fun x z =>
    exists_relative_boundary φ h ((DFinsupp.support x ∪ DFinsupp.support z).sup id + 1) x z
      (fun m hm => DFinsupp.notMem_support_iff.1 fun hmem => by
        have := Finset.le_sup (f := id) (Finset.mem_union_left (DFinsupp.support z) hmem)
        simp only [id] at this
        omega)
      (fun m hm => DFinsupp.notMem_support_iff.1 fun hmem => by
        have := Finset.le_sup (f := id) (Finset.mem_union_right (DFinsupp.support x) hmem)
        simp only [id] at this
        omega)
  refine ⟨LinearMap.ext fun x => totalMap_totalD φ x, fun x hx ⟨z, hz⟩ => ?_, fun z hz => ?_⟩
  · obtain ⟨y, w, hy, -⟩ := key x z hx hz.symm
    exact ⟨y, hy.symm⟩
  · obtain ⟨y, w, hy, hw⟩ := key 0 z (by simp) (by simp [hz])
    exact ⟨y, hy.symm, w, by rw [hw]; abel⟩

variable (C) {M : Type v'} [AddCommGroup M] [Module R M] (ε : C.obj 0 →ₗ[R] M)

/-- The augmentation of the total module. -/
def augment : C.Total →ₗ[R] M :=
  DirectSum.toModule R ℕ _ fun n => match n with
    | 0 => ε
    | _ + 1 => 0

@[simp]
theorem augment_lof_zero (x : C.obj 0) : C.augment ε (DirectSum.lof R ℕ _ 0 x) = ε x := by
  simp [augment]

@[simp]
theorem augment_lof_succ (n : ℕ) (x : C.obj (n + 1)) :
    C.augment ε (DirectSum.lof R ℕ _ (n + 1) x) = 0 := by
  simp [augment]

/-- An augmentation with an extra degeneracy is a quasi-isomorphism. -/
theorem isHomologyIso_augment (dM : M →ₗ[R] M) (hε : ∀ x, ε (C.d 0 x) = dM (ε x))
    (hε₁ : ∀ x, ε (C.face 0 0 x) = ε (C.face 0 1 x)) (h₀ : M →ₗ[R] C.obj 0)
    (hh₀ : ∀ m, ε (h₀ m) = m) (hd₀ : ∀ m, C.d 0 (h₀ m) = h₀ (dM m))
    (h : ∀ n, C.obj n →ₗ[R] C.obj (n + 1)) (hd : ∀ n x, C.d (n + 1) (h n x) = h n (C.d n x))
    (hface₀ : ∀ n x, C.face n 0 (h n x) = x)
    (hface₁ : ∀ x, C.face 0 1 (h 0 x) = h₀ (ε x))
    (hfaces : ∀ n (i : Fin (n + 2)) x,
      C.face (n + 1) i.succ (h (n + 1) x) = h n (C.face n i x)) :
    IsHomologyIso C.totalD dM (C.augment ε) := by
  let S : C.Total →ₗ[R] C.Total := DirectSum.toModule R ℕ _ fun n =>
    DirectSum.lof R ℕ (fun m => C.obj m) (n + 1) ∘ₗ h n
  let s₀ : M →ₗ[R] C.Total := DirectSum.lof R ℕ (fun m => C.obj m) 0 ∘ₗ h₀
  have hcomm : ∀ x, C.augment ε (C.totalD x) = dM (C.augment ε x) := fun x => by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | of n x =>
      rw [← DirectSum.lof_eq_of R, totalD_lof]
      match n with
      | 0 => simp [boundary, hε]
      | 1 => simp [boundary_succ, Fin.sum_univ_two, hε₁, sign]
      | n + 2 => simp [boundary_succ]
  have hS : ∀ x, C.totalD (S x) + S (C.totalD x) = x - s₀ (C.augment ε x) := fun x => by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      rw [add_add_add_comm, hx, hy]
      abel
    | of n x =>
      have hSlof : ∀ m (y : C.obj m), S (DirectSum.lof R ℕ _ m y) =
          DirectSum.lof R ℕ _ (m + 1) (h m y) := fun m y => by simp [S]
      rw [← DirectSum.lof_eq_of R, hSlof, totalD_lof, totalD_lof, boundary_succ,
        Fin.sum_univ_succ, hface₀]
      simp only [map_add, map_smul, hSlof, hd]
      match n with
      | 0 =>
        simp only [boundary, LinearMap.zero_apply, map_zero, augment_lof_zero, s₀,
          LinearMap.comp_apply]
        simp [sign, hface₁]
        abel
      | n + 1 =>
        have : ∑ i : Fin (n + 2), sign R ((i.succ : Fin (n + 3)) : ℕ) •
            C.face (n + 1) i.succ (h (n + 1) x) =
              -h n (∑ i : Fin (n + 2), sign R (i : ℕ) • C.face n i x) := by
          simp [hfaces, map_sum, sign, pow_succ]
        rw [this, boundary_succ, hSlof, augment_lof_succ, map_zero, sub_zero]
        simp [sign, pow_succ]
        abel
  refine ⟨LinearMap.ext hcomm, fun x hx ⟨m, hm⟩ => ?_, fun z hz => ?_⟩
  · refine ⟨S x + s₀ m, ?_⟩
    have h₁ := hS x
    rw [hx, map_zero, add_zero, ← hm] at h₁
    rw [map_add, h₁]
    simp [s₀, totalD_lof, boundary, hd₀, sign]
  · refine ⟨s₀ z, ?_, 0, ?_⟩
    · simp [s₀, totalD_lof, boundary, hd₀, hz, sign]
    · simp [s₀, hh₀]

end FaceComplex

end ChainFactorization.DerivedExtension
