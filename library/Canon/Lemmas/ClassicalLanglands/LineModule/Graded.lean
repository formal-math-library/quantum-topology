import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.FilteredComplex
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.FiltrationProduct
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Graded modules on the projective line

Filtrations of a module on the projective line over the two charts and their intersection, which
agree on the intersection, have graded modules that form a sheaf on the projective line over the
ring of symbols of the base. The symbol of the derivation is a map to its twist by the differential
forms, and its complex is the graded complex of that of the derivation.
-/

noncomputable section

open MvPolynomial DifferentialFrame DifferentialFrame.Filtration

namespace LineSheaf.FormMap

variable {R D M₀ M₁ M : Type*} [CommRing R] [Ring D] {n : ℕ}
  [AddCommGroup M₀] [Module D M₀] [AddCommGroup M₁] [Module D M₁] [AddCommGroup M] [Module D M]
  {L : LineSheaf D M₀ M₁ M}

/-- Filtrations over the charts that agree on the intersection. -/
structure LineFiltration (f : L.FormMap) (Φ : DifferentialFrame R D n) where
  /-- The filtration over the chart with coordinate `t`. -/
  fil₀ : Φ.Filtration M₀
  /-- The filtration over the chart with coordinate `1 / t`. -/
  fil₁ : Φ.Filtration M₁
  /-- The filtration over the intersection. -/
  fil : Φ.Filtration M
  coord₀_mem : ∀ j, ∀ x ∈ fil₀.level j, L.coord₀ x ∈ fil₀.level j
  coord₁_mem : ∀ j, ∀ x ∈ fil₁.level j, L.coord₁ x ∈ fil₁.level j
  op₀_mem : ∀ j, ∀ x ∈ fil₀.raise.level j, f.op₀ x ∈ fil₀.level j
  op₁_mem : ∀ j, ∀ x ∈ fil₁.raise.level j, f.op₁ x ∈ fil₁.level j
  op_mem : ∀ j, ∀ x ∈ fil.raise.level j, f.op x ∈ fil.level j
  mem_iff₀ : ∀ j y, y ∈ fil.level j ↔ ∃ i, ∃ x ∈ fil₀.level j, L.res₀ x = (L.coord ^ i) y
  mem_iff₁ : ∀ j y, y ∈ fil.level j ↔ ∃ i, ∃ x ∈ fil₁.level j, (L.coord ^ i) (L.res₁ x) = y

namespace LineFiltration

variable {f : L.FormMap} {Φ : DifferentialFrame R D n} (F : f.LineFiltration Φ)

theorem res₀_mem : ∀ j, ∀ x ∈ F.fil₀.level j, L.res₀ x ∈ F.fil.level j :=
  fun j x hx => (F.mem_iff₀ j _).2 ⟨0, x, hx, rfl⟩

theorem res₁_mem : ∀ j, ∀ x ∈ F.fil₁.level j, L.res₁ x ∈ F.fil.level j :=
  fun j x hx => (F.mem_iff₁ j _).2 ⟨0, x, hx, rfl⟩

theorem coord_mem : ∀ j, ∀ x ∈ F.fil.level j, L.coord.toLinearMap x ∈ F.fil.level j := by
  intro j y hy
  obtain ⟨i, x, hx, rfl⟩ := (F.mem_iff₁ j y).1 hy
  exact (F.mem_iff₁ j _).2 ⟨i + 1, x, hx, by rw [pow_succ']; rfl⟩

theorem coord_symm_mem : ∀ j, ∀ x ∈ F.fil.level j, L.coord.symm.toLinearMap x ∈ F.fil.level j := by
  intro j y hy
  obtain ⟨i, x, hx, h⟩ := (F.mem_iff₀ j y).1 hy
  exact (F.mem_iff₀ j _).2 ⟨i + 1, x, hx, by
    rw [h, pow_succ, LinearEquiv.mul_apply]
    exact congrArg _ (L.coord.apply_symm_apply y).symm⟩

theorem pow_mem_level {N : Type*} [AddCommGroup N] [Module D N] (G : Φ.Filtration N)
    (a : Module.End D N) (ha : ∀ j, ∀ m ∈ G.level j, a m ∈ G.level j) (i : ℕ) {j : ℕ} {x : N}
    (hx : x ∈ G.level j) : (a ^ i) x ∈ G.level j := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [pow_succ', Module.End.mul_apply]; exact ha _ _ ih

theorem exists_grMap_pow_cls {N : Type*} [AddCommGroup N] [Module D N] (G : Φ.Filtration N)
    (a : N →ₗ[D] N) (ha : ∀ j, ∀ m ∈ G.level j, a m ∈ G.level j) (i j : ℕ) (x : G.level (j + 1)) :
    ∃ h, ((grMap G G a ha : Module.End (MvPolynomial (Fin n) R) G.Gr) ^ i) (G.cls j x) =
      G.cls j ⟨((a : Module.End D N) ^ i) x, h⟩ := by
  induction i with
  | zero => exact ⟨x.2, rfl⟩
  | succ i ih =>
    obtain ⟨h, hi⟩ := ih
    have h1 : ((a : Module.End D N) ^ (i + 1)) x = a (((a : Module.End D N) ^ i) x) := by
      rw [pow_succ', Module.End.mul_apply]
    refine ⟨h1 ▸ ha _ _ h, ?_⟩
    rw [pow_succ', Module.End.mul_apply, hi, grMap_cls]
    exact G.cls_congr rfl h1.symm

/-- Multiplication by `t` on the graded module of the intersection. -/
def grCoord : F.fil.Gr ≃ₗ[MvPolynomial (Fin n) R] F.fil.Gr :=
  .ofLinearMap (grMap _ _ _ F.coord_mem) (grMap _ _ _ F.coord_symm_mem)
    (by
      rw [grMap_comp]
      exact grMap_id _ (LinearMap.ext L.coord.apply_symm_apply) _)
    (by
      rw [grMap_comp]
      exact grMap_id _ (LinearMap.ext L.coord.symm_apply_apply) _)

theorem exists_grCoord_pow_cls (i j : ℕ) (x : F.fil.level (j + 1)) :
    ∃ h, (F.grCoord ^ i) (F.fil.cls j x) = F.fil.cls j ⟨(L.coord ^ i) x, h⟩ := by
  induction i with
  | zero => exact ⟨x.2, rfl⟩
  | succ i ih =>
    obtain ⟨h, hi⟩ := ih
    have h1 : (L.coord ^ (i + 1)) x = L.coord ((L.coord ^ i) x) := by
      rw [pow_succ', LinearEquiv.mul_apply]
    refine ⟨h1 ▸ F.coord_mem _ _ h, ?_⟩
    rw [pow_succ', LinearEquiv.mul_apply, hi]
    exact (grMap_cls _ _ _ F.coord_mem _ _).trans (F.fil.cls_congr rfl h1.symm)

/-- Multiplication by `t` on the graded module of the first chart. -/
def grCoord₀ : Module.End (MvPolynomial (Fin n) R) F.fil₀.Gr := grMap _ _ _ F.coord₀_mem

/-- Multiplication by `1 / t` on the graded module of the second chart. -/
def grCoord₁ : Module.End (MvPolynomial (Fin n) R) F.fil₁.Gr := grMap _ _ _ F.coord₁_mem

/-- Restriction of symbols from the first chart. -/
def grRes₀ : F.fil₀.Gr →ₗ[MvPolynomial (Fin n) R] F.fil.Gr := grMap _ _ _ F.res₀_mem

/-- Restriction of symbols from the second chart. -/
def grRes₁ : F.fil₁.Gr →ₗ[MvPolynomial (Fin n) R] F.fil.Gr := grMap _ _ _ F.res₁_mem

theorem grCoord_grRes₀ (x : F.fil₀.Gr) : F.grCoord (F.grRes₀ x) = F.grRes₀ (F.grCoord₀ x) := by
  refine LinearMap.congr_fun (f := F.grCoord.toLinearMap ∘ₗ F.grRes₀) (g := F.grRes₀ ∘ₗ F.grCoord₀)
    (gr_linearMap_ext fun j x => ?_) x
  refine ((congrArg F.grCoord (grMap_cls _ _ _ F.res₀_mem j x)).trans
    (grMap_cls _ _ _ F.coord_mem _ _)).trans (Eq.trans (F.fil.cls_congr rfl ?_)
      ((congrArg F.grRes₀ (grMap_cls _ _ _ F.coord₀_mem j x)).trans
        (grMap_cls _ _ _ F.res₀_mem _ _)).symm)
  exact (L.res₀_coord₀ x).symm

theorem grCoord_grRes₁ (x : F.fil₁.Gr) : F.grCoord (F.grRes₁ (F.grCoord₁ x)) = F.grRes₁ x := by
  refine LinearMap.congr_fun (f := F.grCoord.toLinearMap ∘ₗ F.grRes₁ ∘ₗ F.grCoord₁) (g := F.grRes₁)
    (gr_linearMap_ext fun j x => ?_) x
  refine ((congrArg (fun z => F.grCoord (F.grRes₁ z)) (grMap_cls _ _ _ F.coord₁_mem j x)).trans
    ((congrArg F.grCoord (grMap_cls _ _ _ F.res₁_mem _ _)).trans
      (grMap_cls _ _ _ F.coord_mem _ _))).trans (Eq.trans (F.fil.cls_congr rfl ?_)
        (grMap_cls _ _ _ F.res₁_mem _ _).symm)
  exact L.coord_res₁ x

theorem grCoord_pow_grRes₀ (i : ℕ) (x : F.fil₀.Gr) :
    (F.grCoord ^ i) (F.grRes₀ x) = F.grRes₀ ((F.grCoord₀ ^ i) x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ih, grCoord_grRes₀, pow_succ', Module.End.mul_apply]

theorem grCoord_pow_grRes₁ (i : ℕ) (x : F.fil₁.Gr) :
    (F.grCoord ^ i) (F.grRes₁ ((F.grCoord₁ ^ i) x)) = F.grRes₁ x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, LinearEquiv.mul_apply, pow_succ' F.grCoord₁, Module.End.mul_apply,
      grCoord_grRes₁, ih]

/-- A class that a power of an endomorphism lowers is annihilated by a power of its symbol. -/
theorem exists_pow_eq_zero {N : Type*} [AddCommGroup N] [Module D N] (G : Φ.Filtration N)
    (a : N →ₗ[D] N) (ha : ∀ j, ∀ m ∈ G.level j, a m ∈ G.level j) {y : G.Gr}
    (h : ∀ j, ∀ z : G.level (j + 1), G.cls j z = G.part j y →
      ∃ i, ((a : Module.End D N) ^ i) z ∈ G.level j) :
    ∃ i, ((grMap G G a ha : Module.End (MvPolynomial (Fin n) R) G.Gr) ^ i) y = 0 := by
  have h1 : y ∈ Module.End.maxGenEigenspace
      (grMap G G a ha : Module.End (MvPolynomial (Fin n) R) G.Gr) 0 := by
    refine mem_of_part_mem _ fun j => ?_
    obtain ⟨z, hz⟩ := G.exists_eq_cls_part j y
    obtain ⟨i, hi⟩ := h j z hz
    obtain ⟨h2, h3⟩ := exists_grMap_pow_cls G a ha i j z
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨i, by rw [zero_smul, sub_zero, ← hz, h3]; exact (G.cls_eq_zero_iff _).2 hi⟩
  obtain ⟨i, hi⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 h1
  exact ⟨i, by rwa [zero_smul, sub_zero] at hi⟩

/-- The graded modules as a sheaf on the projective line over the ring of symbols. -/
def gr : LineSheaf (MvPolynomial (Fin n) R) F.fil₀.Gr F.fil₁.Gr F.fil.Gr where
  coord₀ := F.grCoord₀
  coord₁ := F.grCoord₁
  coord := F.grCoord
  res₀ := F.grRes₀
  res₁ := F.grRes₁
  res₀_coord₀ x := (F.grCoord_grRes₀ x).symm
  coord_res₁ := F.grCoord_grRes₁
  exists_res₀ y := by
    induction y using F.fil.gr_induction with
    | zero => exact ⟨0, 0, by rw [map_zero, map_zero]⟩
    | add p q hp hq =>
      obtain ⟨i, x, hx⟩ := hp
      obtain ⟨j, y, hy⟩ := hq
      refine ⟨j + i, (F.grCoord₀ ^ j) x + (F.grCoord₀ ^ i) y, ?_⟩
      rw [map_add, ← grCoord_pow_grRes₀, ← grCoord_pow_grRes₀, hx, hy, ← LinearEquiv.mul_apply,
        ← LinearEquiv.mul_apply, ← pow_add, ← pow_add, add_comm i j, map_add]
    | cls j y =>
      obtain ⟨i, x, hx, hy⟩ := (F.mem_iff₀ _ _).1 y.2
      obtain ⟨h, hi⟩ := F.exists_grCoord_pow_cls i j y
      exact ⟨i, F.fil₀.cls j ⟨x, hx⟩, by
        rw [hi]; exact (grMap_cls _ _ _ F.res₀_mem _ _).trans (F.fil.cls_congr rfl hy)⟩
  exists_res₁ y := by
    induction y using F.fil.gr_induction with
    | zero => exact ⟨0, 0, by rw [map_zero, map_zero]⟩
    | add p q hp hq =>
      obtain ⟨i, x, rfl⟩ := hp
      obtain ⟨j, y, rfl⟩ := hq
      refine ⟨j + i, (F.grCoord₁ ^ j) x + (F.grCoord₁ ^ i) y, ?_⟩
      rw [map_add, map_add, add_comm j i, pow_add, LinearEquiv.mul_apply, grCoord_pow_grRes₁,
        ← pow_add, add_comm i j, pow_add, LinearEquiv.mul_apply, grCoord_pow_grRes₁]
    | cls j y =>
      obtain ⟨i, x, hx, hy⟩ := (F.mem_iff₁ _ _).1 y.2
      obtain ⟨h, hi⟩ := F.exists_grCoord_pow_cls i j ⟨L.res₁ x, F.res₁_mem _ _ hx⟩
      exact ⟨i, F.fil₁.cls j ⟨x, hx⟩, by
        rw [show F.grRes₁ _ = _ from grMap_cls _ _ _ F.res₁_mem _ _, hi]
        exact F.fil.cls_congr rfl hy⟩
  exists_coord₀ y hy := exists_pow_eq_zero _ _ _ fun j z hz => by
    have h1 : L.res₀ z ∈ F.fil.level j := by
      have h2 := (grMap_part _ _ _ F.res₀_mem j y).trans
        ((congrArg (F.fil.part j) hy).trans (map_zero _))
      rw [← hz, grMap_cls] at h2
      exact (F.fil.cls_eq_zero_iff _).1 h2
    obtain ⟨i, x, hx, h2⟩ := (F.mem_iff₀ _ _).1 h1
    rw [← L.res₀_pow_coord₀, ← sub_eq_zero, ← map_sub] at h2
    obtain ⟨k, hk⟩ := L.exists_coord₀ _ h2
    rw [map_sub, sub_eq_zero, ← Module.End.mul_apply, ← pow_add] at hk
    exact ⟨k + i, hk ▸ pow_mem_level _ _ F.coord₀_mem k hx⟩
  exists_coord₁ y hy := exists_pow_eq_zero _ _ _ fun j z hz => by
    have h1 : L.res₁ z ∈ F.fil.level j := by
      have h2 := (grMap_part _ _ _ F.res₁_mem j y).trans
        ((congrArg (F.fil.part j) hy).trans (map_zero _))
      rw [← hz, grMap_cls] at h2
      exact (F.fil.cls_eq_zero_iff _).1 h2
    obtain ⟨i, x, hx, h2⟩ := (F.mem_iff₁ _ _).1 h1
    rw [← L.pow_coord_res₁ i (z : M₁), (L.coord ^ i).injective.eq_iff, ← sub_eq_zero,
      ← map_sub] at h2
    obtain ⟨k, hk⟩ := L.exists_coord₁ _ h2
    rw [map_sub, sub_eq_zero, ← Module.End.mul_apply, ← pow_add] at hk
    exact ⟨k + i, hk ▸ pow_mem_level _ _ F.coord₁_mem k hx⟩

/-- The symbol of the derivation by `t`. -/
def grOp₀ : Module.End (MvPolynomial (Fin n) R) F.fil₀.Gr :=
  grMap _ _ _ F.op₀_mem ∘ₗ F.fil₀.grRaise.toLinearMap

/-- The symbol of the derivation by `1 / t`. -/
def grOp₁ : Module.End (MvPolynomial (Fin n) R) F.fil₁.Gr :=
  grMap _ _ _ F.op₁_mem ∘ₗ F.fil₁.grRaise.toLinearMap

/-- The symbol of the derivation by `t` on the intersection. -/
def grOp : Module.End (MvPolynomial (Fin n) R) F.fil.Gr :=
  grMap _ _ _ F.op_mem ∘ₗ F.fil.grRaise.toLinearMap

theorem grOp₀_cls (j : ℕ) (x : F.fil₀.level (j + 1)) :
    F.grOp₀ (F.fil₀.cls j x) =
      F.fil₀.cls (j + 1) ⟨f.op₀ x, F.op₀_mem _ _ (mem_raise_level.2 x.2)⟩ :=
  grMap_grRaise_cls _ _ _ _ _ _

theorem grOp₁_cls (j : ℕ) (x : F.fil₁.level (j + 1)) :
    F.grOp₁ (F.fil₁.cls j x) =
      F.fil₁.cls (j + 1) ⟨f.op₁ x, F.op₁_mem _ _ (mem_raise_level.2 x.2)⟩ :=
  grMap_grRaise_cls _ _ _ _ _ _

theorem grOp_cls (j : ℕ) (x : F.fil.level (j + 1)) :
    F.grOp (F.fil.cls j x) = F.fil.cls (j + 1) ⟨f.op x, F.op_mem _ _ (mem_raise_level.2 x.2)⟩ :=
  grMap_grRaise_cls _ _ _ _ _ _

theorem grRes₀_cls (j : ℕ) (x : F.fil₀.level (j + 1)) :
    F.grRes₀ (F.fil₀.cls j x) = F.fil.cls j ⟨L.res₀ x, F.res₀_mem _ _ x.2⟩ := grMap_cls _ _ _ _ _ _

theorem grRes₁_cls (j : ℕ) (x : F.fil₁.level (j + 1)) :
    F.grRes₁ (F.fil₁.cls j x) = F.fil.cls j ⟨L.res₁ x, F.res₁_mem _ _ x.2⟩ := grMap_cls _ _ _ _ _ _

theorem grCoord_cls (j : ℕ) (x : F.fil.level (j + 1)) :
    F.grCoord (F.fil.cls j x) = F.fil.cls j ⟨L.coord x, F.coord_mem _ _ x.2⟩ :=
  grMap_cls _ _ _ _ _ _

/-- The symbol of the derivation. -/
def symbol : F.gr.FormMap where
  op₀ := F.grOp₀
  op₁ := F.grOp₁
  op := F.grOp
  res₀_op₀ := LinearMap.congr_fun (f := F.grRes₀ ∘ₗ F.grOp₀) (g := F.grOp ∘ₗ F.grRes₀)
    (gr_linearMap_ext fun j x => by
      rw [LinearMap.comp_apply, grOp₀_cls, grRes₀_cls, LinearMap.comp_apply, grRes₀_cls, grOp_cls]
      exact F.fil.cls_congr rfl (f.res₀_op₀ x))
  res₁_op₁ := LinearMap.congr_fun (f := F.grRes₁ ∘ₗ F.grOp₁)
    (g := -(F.grCoord.toLinearMap ∘ₗ F.grCoord.toLinearMap ∘ₗ F.grOp ∘ₗ F.grRes₁))
    (gr_linearMap_ext fun j x => by
      rw [LinearMap.comp_apply, grOp₁_cls, grRes₁_cls, LinearMap.neg_apply]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [grRes₁_cls, grOp_cls, grCoord_cls, grCoord_cls, ← map_neg]
      exact F.fil.cls_congr rfl (f.res₁_op₁ x))

/-- The symbol of the derivation is linear over the functions. -/
theorem symbol_op_coord (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x) (y : F.fil.Gr) :
    F.symbol.op (F.gr.coord y) = F.gr.coord (F.symbol.op y) := by
  refine LinearMap.congr_fun (f := F.grOp ∘ₗ F.grCoord.toLinearMap)
    (g := F.grCoord.toLinearMap ∘ₗ F.grOp) (gr_linearMap_ext fun j x => ?_) y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [grCoord_cls, grOp_cls, grOp_cls, grCoord_cls, F.fil.cls_eq_cls_iff]
  change f.op (L.coord x) - L.coord (f.op x) ∈ _
  rw [h, add_sub_cancel_left]
  exact x.2

end LineFiltration

end LineSheaf.FormMap
