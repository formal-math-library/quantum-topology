import Canon.Lemmas.DerivedGeometry.ClosedSupport.KoszulCells
import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.Transpose
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Torsion

/-!
# Torsion modules and Koszul algebras

Modules restricted from `R[e_1, …, e_r]` are torsion at every `f_a`, and a module that is torsion
at every `f_a` and becomes acyclic over `R[e_1, …, e_r]` is acyclic.

* `DerivedGeometry.IsOddCell.isAcyclic_of_baseChange`: one cell.
* `DerivedGeometry.isTorsionAt_restrictScalars_koszulIncl`: restrictions are torsion.
* `DerivedGeometry.isAcyclic_of_baseChange_koszulIncl`: the conservativity.
-/

universe u v

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

open SemifreeModule DGModule

namespace SemifreeModule

variable {k : Type v} [CommRing k] {A B C : DGAlgCat.{u} k}

/-- Base change in two steps is base change along the composite. -/
theorem baseChange_baseChange (M : SemifreeModule A) (φ : A ⟶ B) (ψ : B ⟶ C) :
    (M.baseChange φ).baseChange ψ = M.baseChange (φ ≫ ψ) := by
  unfold baseChange
  congr
  funext i
  exact Finsupp.ext fun _ => rfl

/-- Base change along the identity. -/
theorem baseChange_id (M : SemifreeModule A) : M.baseChange (𝟙 A) = M := by
  obtain ⟨ι, deg, rank, δ, h₁, h₂, h₃⟩ := M
  unfold baseChange
  congr
  funext i
  exact Finsupp.ext fun _ => rfl

end SemifreeModule

namespace SemifreeModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} (M : SemifreeModule A)

/-- Torsion of a semifree module, on combinations of generators. -/
theorem isTorsionAt_iff (f : A.carrier) :
    M.toDGModule.IsTorsionAt f ↔ ∀ (n : ℤ) (z : M.basis →₀ A.carrier), z ∈ M.degSubgroup n →
      extendD A M.differential z = 0 →
        ∃ j : ℕ, ∃ y ∈ M.degSubgroup (n + 1), extendD A M.differential y = f ^ j • z := by
  refine ⟨fun h n z hz hdz => ?_, fun h n z hz => ?_⟩
  · obtain ⟨j, hj⟩ := h n z ⟨hz, hdz⟩
    exact ⟨j, mem_boundaries.1 hj⟩
  · obtain ⟨j, hj⟩ := h n z hz.1 hz.2
    exact ⟨j, mem_boundaries.2 hj⟩

/-- Acyclicity of a semifree module, on combinations of generators. -/
theorem isAcyclic_iff :
    M.toDGModule.IsAcyclic ↔ ∀ (n : ℤ) (z : M.basis →₀ A.carrier), z ∈ M.degSubgroup n →
      extendD A M.differential z = 0 →
        ∃ y ∈ M.degSubgroup (n + 1), extendD A M.differential y = z :=
  ⟨fun h n _ hz hdz => mem_boundaries.1 (h n ⟨hz, hdz⟩),
    fun h n _ hz => mem_boundaries.2 (h n _ hz.1 hz.2)⟩

end SemifreeModule

/-- The powers of a cycle of degree zero. -/
theorem pow_mem_zero {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {a : A.carrier}
    (ha : a ∈ A.deg 0) (hda : A.d a = 0) (j : ℕ) : a ^ j ∈ A.deg 0 ∧ A.d (a ^ j) = 0 := by
  induction j with
  | zero => exact ⟨by simpa using SetLike.one_mem_graded A.deg, by rw [pow_zero, DGAlgCat.d_unit]⟩
  | succ j ih =>
    rw [pow_succ]
    exact ⟨by simpa using SetLike.mul_mem_graded ih.1 ha,
      by rw [A.d_mul a ih.1, ih.2, hda, zero_mul, mul_zero, smul_zero, add_zero]⟩

/-- A scalar of degree zero keeps degrees. -/
theorem smul_mem_zero {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M : SemifreeModule A}
    {a : A.carrier} (ha : a ∈ A.deg 0) {n : ℤ} {x : M.basis →₀ A.carrier}
    (hx : x ∈ M.degSubgroup n) : a • x ∈ M.degSubgroup n := fun i => by
  have := SetLike.GradedMul.mul_mem ha (hx i)
  rwa [zero_add] at this

namespace IsOddCell

variable {k : Type v} [CommRing k] {R A : DGAlgCat.{u} k} {φ : R ⟶ A} {f : R.carrier}
  {e : A.carrier} (h : IsOddCell φ f e) {M : SemifreeModule R}

include h in
/-- The differential of a combination in the base change. -/
theorem extendD_baseChange_combine (u v : M.basis →₀ R.carrier) :
    extendD A (fun i => (M.differential i).mapRange φ.toAlgHom (map_zero _))
        (combine (φ := φ) (e := e) u v) =
      combine (φ := φ) (e := e) (extendD R M.differential u + f • v)
        (-extendD R M.differential v) := by
  refine h.finsupp_ext ?_ ?_
  · rw [h.fstMap_extendD, fstMap_combine, sndMap_combine, fstMap_combine]
  · rw [h.sndMap_extendD, sndMap_combine, sndMap_combine]

include h in
/-- A module torsion at `f` that is acyclic after base change along the cell is acyclic. -/
theorem isAcyclic_of_baseChange (ht : M.toDGModule.IsTorsionAt f)
    (ha : (M.baseChange φ).toDGModule.IsAcyclic) : M.toDGModule.IsAcyclic := by
  rw [SemifreeModule.isAcyclic_iff] at ha ⊢
  rw [SemifreeModule.isTorsionAt_iff] at ht
  have key : ∀ (n : ℤ) (y u : M.basis →₀ R.carrier), y ∈ M.degSubgroup n →
      extendD R M.differential y = 0 → u ∈ M.degSubgroup (n + 1) →
      extendD R M.differential u = f • y →
      ∃ v ∈ M.degSubgroup (n + 1), extendD R M.differential v = y := by
    intro n y u hy hdy hu hdu
    have hd0 : extendD A (fun i => (M.differential i).mapRange φ.toAlgHom (map_zero _))
        (combine (φ := φ) (e := e) (-u) y) = 0 := by
      rw [h.extendD_baseChange_combine, map_neg, hdu, neg_add_cancel, hdy, neg_zero]
      exact h.finsupp_ext (by rw [fstMap_combine, map_zero]) (by rw [sndMap_combine, map_zero])
    obtain ⟨w, hw, hdw⟩ := ha (n + 1) (combine (φ := φ) (e := e) (-u) y)
      (fun i => h.combine_mem M.degree (fun i => neg_mem (hu i))
        (fun i => by rw [add_sub_cancel_right]; exact hy i) i) hd0
    have e₁ : -extendD R M.differential (h.sndMap w) = y :=
      ((h.sndMap_extendD M.differential w).symm.trans (congrArg h.sndMap hdw)).trans
        (h.sndMap_combine _ _)
    refine ⟨-h.sndMap w, neg_mem fun i => ?_, (map_neg _ _).trans e₁⟩
    have := h.snd_mem (show (show M.basis →₀ A.carrier from w) i ∈ A.deg (n + 1 + 1 - M.degree i)
      from hw i)
    rw [show n + 1 - M.degree i = n + 1 + 1 - M.degree i - 1 by ring]
    exact this
  intro n z hz hdz
  obtain ⟨j, u, hu, hdu⟩ := ht n z hz hdz
  induction j generalizing u with
  | zero => exact ⟨u, hu, hdu.trans (by rw [pow_zero, one_smul])⟩
  | succ j ih =>
    obtain ⟨v, hv, hdv⟩ := key n (f ^ j • z) u
      (smul_mem_zero (pow_mem_zero h.base_mem h.d_base j).1 hz)
      (by rw [extendD_zero_smul _ (pow_mem_zero h.base_mem h.d_base j).1
        (pow_mem_zero h.base_mem h.d_base j).2, hdz, smul_zero]) hu
      (by rw [hdu, pow_succ', mul_smul])
    exact ih v hv hdv

include h in
/-- Torsion at a cycle, on the parts of a cycle of the base change. -/
theorem exists_boundary_combine {a : R.carrier} (ha : a ∈ R.deg 0) (hda : R.d a = 0)
    (ht : ∀ (n : ℤ) (z : M.basis →₀ R.carrier), z ∈ M.degSubgroup n →
      extendD R M.differential z = 0 →
        ∃ j : ℕ, ∃ y ∈ M.degSubgroup (n + 1), extendD R M.differential y = a ^ j • z)
    (n : ℤ) (x y : M.basis →₀ R.carrier) (hx : x ∈ M.degSubgroup n)
    (hy : y ∈ M.degSubgroup (n - 1)) (hdx : extendD R M.differential x + f • y = 0)
    (hdy : extendD R M.differential y = 0) :
    ∃ j : ℕ, ∃ p ∈ M.degSubgroup (n + 1), ∃ q ∈ M.degSubgroup n,
      extendD R M.differential p + f • q = a ^ j • x ∧
        -extendD R M.differential q = a ^ j • y := by
  obtain ⟨j, v, hv, hdv⟩ := ht (n - 1) y hy hdy
  rw [sub_add_cancel] at hv
  have hu : a ^ j • x + f • v ∈ M.degSubgroup n :=
    add_mem (smul_mem_zero (pow_mem_zero ha hda j).1 hx) (smul_mem_zero h.base_mem hv)
  have hdu : extendD R M.differential (a ^ j • x + f • v) = 0 := by
    rw [map_add, extendD_zero_smul _ (pow_mem_zero ha hda j).1 (pow_mem_zero ha hda j).2,
      extendD_zero_smul _ h.base_mem h.d_base, hdv, ← mul_smul f, h.base_comm (a ^ j), mul_smul,
      ← smul_add, hdx, smul_zero]
  obtain ⟨i, p, hp, hdp⟩ := ht n (a ^ j • x + f • v) hu hdu
  refine ⟨i + j, p, hp, -(a ^ i • v), neg_mem (smul_mem_zero (pow_mem_zero ha hda i).1 hv), ?_, ?_⟩
  · rw [hdp, smul_add, smul_neg, ← mul_smul f, h.base_comm (a ^ i), ← mul_smul (a ^ i),
      ← mul_smul (a ^ i), ← pow_add, add_neg_cancel_right]
  · rw [map_neg, neg_neg, extendD_zero_smul _ (pow_mem_zero ha hda i).1 (pow_mem_zero ha hda i).2,
      hdv, ← mul_smul, ← pow_add]

include h in
/-- The base change along an odd cell keeps torsion at a cycle of degree zero. -/
theorem isTorsionAt_baseChange {a : R.carrier} (ha : a ∈ R.deg 0) (hda : R.d a = 0)
    (ht : M.toDGModule.IsTorsionAt a) :
    (M.baseChange φ).toDGModule.IsTorsionAt (φ.toAlgHom a) := by
  rw [SemifreeModule.isTorsionAt_iff] at ht ⊢
  intro n (w : M.basis →₀ A.carrier) hw (hdw : extendD A
    (fun i => (M.differential i).mapRange φ.toAlgHom (map_zero _)) w = 0)
  have e₁ := congrArg h.fstMap hdw
  rw [h.fstMap_extendD, map_zero] at e₁
  have e₂ := congrArg h.sndMap hdw
  rw [h.sndMap_extendD, map_zero, neg_eq_zero] at e₂
  obtain ⟨j, p, hp, q, hq, hpq, hdq⟩ := h.exists_boundary_combine ha hda ht n (h.fstMap w)
    (h.sndMap w) (fun i => h.fst_mem (hw i))
    (fun i => by
      have := h.snd_mem (show w i ∈ A.deg (n - M.degree i) from hw i)
      rwa [sub_right_comm] at this) e₁ e₂
  refine ⟨j, combine (φ := φ) (e := e) p q, fun l => h.combine_mem M.degree hp
    (fun l => by rw [add_sub_cancel_right]; exact hq l) l, ?_⟩
  show extendD A (fun i => (M.differential i).mapRange φ.toAlgHom (map_zero _))
    (combine (φ := φ) (e := e) p q) = φ.toAlgHom a ^ j • w
  rw [h.extendD_baseChange_combine, hpq, hdq, ← map_pow]
  refine h.finsupp_ext ?_ ?_
  · rw [fstMap_combine, h.fstMap_smul, h.fst_map]
  · rw [sndMap_combine, h.sndMap_smul, h.snd_map, h.fst_map, zero_smul, zero_add,
      Twist.twist_apply (pow_mem_zero ha hda j).1, Int.negOnePow_zero, Units.val_one, one_smul]

end IsOddCell

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k}

/-- Each function has a null homotopy in the Koszul algebra. -/
theorem exists_koszulGen : ∀ {r : ℕ} (f : Fin r → zeroCycles R) (a : Fin r),
    ∃ e ∈ (koszulAlgebra f).obj.deg 1,
      (koszulAlgebra f).obj.d e = (koszulIncl f).hom.toAlgHom (f a).1
  | 0, _, a => a.elim0
  | r + 1, f, a => by
    refine Fin.lastCases ?_ (fun a => ?_) a
    · exact ⟨_, oneCellGen_mem (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.1
        (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.2,
        d_oneCellGen (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.1
        (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.2⟩
    · obtain ⟨e, he, hde⟩ := exists_koszulGen (Fin.init f) a
      exact ⟨(koszulLastCell f).incl.hom.toAlgHom e, (koszulLastCell f).incl.hom.map_mem he,
        ((koszulLastCell f).incl.hom.map_d e).symm.trans
          (congrArg (koszulLastCell f).incl.hom.toAlgHom hde)⟩

/-- **Modules restricted from the Koszul algebra are torsion at every function.** -/
theorem isTorsionAt_restrictScalars_koszulIncl {r : ℕ} (f : Fin r → zeroCycles R) (a : Fin r)
    (N : DGModule (koszulAlgebra f).obj) :
    (N.restrictScalars (koszulIncl f).hom).IsTorsionAt (f a).1 := by
  obtain ⟨e, he, hde⟩ := exists_koszulGen f a
  exact (isTorsionAt_of_d_eq he hde).restrictScalars

/-- Torsion passes to Koszul algebras. -/
theorem isTorsionAt_baseChange_koszulIncl (c : zeroCycles R) (M : SemifreeModule R.obj)
    (h : M.toDGModule.IsTorsionAt c.1) : ∀ {r : ℕ} (f : Fin r → zeroCycles R),
      (M.baseChange (koszulIncl f).hom).toDGModule.IsTorsionAt
        (zeroCyclesMap (koszulIncl f) c).1
  | 0, f => by
    show (M.baseChange (𝟙 R.obj)).toDGModule.IsTorsionAt c.1
    rw [SemifreeModule.baseChange_id]
    exact h
  | r + 1, f => by
    have h₁ := IsOddCell.isTorsionAt_baseChange
      (oneCell_isOddCell (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.1
        (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.2)
      (zeroCyclesMap (koszulIncl (Fin.init f)) c).2.1
      (zeroCyclesMap (koszulIncl (Fin.init f)) c).2.2
      (isTorsionAt_baseChange_koszulIncl c M h (Fin.init f))
    rw [SemifreeModule.baseChange_baseChange] at h₁
    exact h₁

/-- **A module torsion at every function and acyclic over the Koszul algebra is acyclic.** -/
theorem isAcyclic_of_baseChange_koszulIncl (M : SemifreeModule R.obj) :
    ∀ {r : ℕ} (f : Fin r → zeroCycles R), (∀ a, M.toDGModule.IsTorsionAt (f a).1) →
      (M.baseChange (koszulIncl f).hom).toDGModule.IsAcyclic → M.toDGModule.IsAcyclic
  | 0, f, _, ha => by
    change (M.baseChange (𝟙 R.obj)).toDGModule.IsAcyclic at ha
    rwa [SemifreeModule.baseChange_id] at ha
  | r + 1, f, ht, ha => by
    refine isAcyclic_of_baseChange_koszulIncl M (Fin.init f) (fun a => ht a.castSucc) ?_
    refine IsOddCell.isAcyclic_of_baseChange
      (oneCell_isOddCell (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.1
        (zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last r))).2.2)
      (isTorsionAt_baseChange_koszulIncl _ M (ht (Fin.last r)) (Fin.init f)) ?_
    rw [SemifreeModule.baseChange_baseChange]
    exact ha

end DerivedGeometry
