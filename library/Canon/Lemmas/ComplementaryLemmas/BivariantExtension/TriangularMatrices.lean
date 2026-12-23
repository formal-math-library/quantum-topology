/-
Triangular matrices and arrows of bimodules.
-/
import Canon.Morita.BimoduleCat
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Triangular matrices and arrows of bimodules

Let `A` be an algebra over a commutative ring and `T` the algebra of upper triangular two by two
matrices over `A`. A map `f : X → Y` of `(A, B)`-bimodules gives a `(T, B)`-bimodule, whose elements
are the columns with upper entry in `Y` and lower entry in `X`.

## Main definitions

* `ComplementaryLemmas.BivariantExtension.triangular`: the algebra `T`.
* `ComplementaryLemmas.BivariantExtension.columns`: the functor from arrows of `(A, B)`-bimodules to
  `(T, B)`-bimodules; it is full and faithful.
* `ComplementaryLemmas.BivariantExtension.rows`: the functor from arrows of `(C, A)`-bimodules to
  `(C, T)`-bimodules, by rows; it is full and faithful.
* `ComplementaryLemmas.BivariantExtension.topRow`, `lowRow`, `leftColumn`, `rightColumn`: the rows and the
  columns of `T`, as `(A, T)`-bimodules and `(T, A)`-bimodules.
-/

universe u

open CategoryTheory Morita MulOpposite

namespace ComplementaryLemmas.BivariantExtension

section

variable (k A : Type u) [CommRing k] [Ring A] [Algebra k A]

/-- The algebra of upper triangular two by two matrices over `A`. -/
def triangular : Subalgebra k (Matrix (Fin 2) (Fin 2) A) where
  carrier := {M | M 1 0 = 0}
  mul_mem' {M N} hM hN := by
    change (M * N) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hM, hN, zero_mul, mul_zero, add_zero]
  add_mem' {M N} hM hN := by
    change M 1 0 + N 1 0 = 0
    rw [hM, hN, add_zero]
  algebraMap_mem' c := by
    change algebraMap k (Matrix (Fin 2) (Fin 2) A) c 1 0 = 0
    rw [Matrix.algebraMap_matrix_apply, if_neg (by decide)]

end

variable {k A : Type u} [CommRing k] [Ring A] [Algebra k A]

namespace triangular

/-- The triangular matrix with the given entries. -/
def mk (p q r : A) : triangular k A := ⟨!![p, q; 0, r], rfl⟩

variable (k A) in
/-- The upper left entry. -/
def ul : triangular k A →ₐ[k] A where
  toFun t := t.1 0 0
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' s t := by
    change (s.1 * t.1) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, t.2, mul_zero, add_zero]
  commutes' c := by
    change algebraMap k (Matrix (Fin 2) (Fin 2) A) c 0 0 = _
    rw [Matrix.algebraMap_matrix_apply, if_pos rfl]

variable (k A) in
/-- The lower right entry. -/
def lr : triangular k A →ₐ[k] A where
  toFun t := t.1 1 1
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' s t := by
    change (s.1 * t.1) 1 1 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, s.2, zero_mul, zero_add]
  commutes' c := by
    change algebraMap k (Matrix (Fin 2) (Fin 2) A) c 1 1 = _
    rw [Matrix.algebraMap_matrix_apply, if_pos rfl]

variable (k A) in
/-- The upper right entry. -/
def ur : triangular k A →ₗ[k] A where
  toFun t := t.1 0 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The upper right entry of the identity matrix. -/
theorem ur_one : ur k A 1 = 0 := rfl

/-- The upper right entry of a product. -/
theorem ur_mul (s t : triangular k A) :
    ur k A (s * t) = ul k A s * ur k A t + ur k A s * lr k A t := by
  change (s.1 * t.1) 0 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  rfl

/-- Triangular matrices with the same three entries are equal. -/
theorem ext {s t : triangular k A} (h₁ : ul k A s = ul k A t) (h₂ : ur k A s = ur k A t)
    (h₃ : lr k A s = lr k A t) : s = t := Subtype.ext (Matrix.ext fun i j => by
  fin_cases i <;> fin_cases j
  exacts [h₁, h₂, s.2.trans t.2.symm, h₃])

/-- The upper left entry of the matrix with given entries. -/
theorem ul_mk (p q r : A) : ul k A (mk p q r) = p := rfl

/-- The upper right entry of the matrix with given entries. -/
theorem ur_mk (p q r : A) : ur k A (mk p q r) = q := rfl

/-- The lower right entry of the matrix with given entries. -/
theorem lr_mk (p q r : A) : lr k A (mk p q r) = r := rfl

end triangular

open triangular

section

variable {B : Type u} [Ring B] [Algebra k B]

/-- The action of the triangular matrices on the columns with upper entry in `Y` and lower entry
in `X`, for a map `f : X → Y`. -/
def columnAct {X Y : BimoduleCat k A B} (f : X ⟶ Y) :
    triangular k A →ₗ[k] Module.End k (Y.carrier × X.carrier) where
  toFun t :=
    { toFun := fun z => (Y.str.lsmul (ul k A t) z.1 + Y.str.lsmul (ur k A t) (f z.2),
        X.str.lsmul (lr k A t) z.2)
      map_add' := fun z w => by
        ext
        · change Y.str.lsmul _ (z.1 + w.1) + Y.str.lsmul _ (f (z.2 + w.2)) = (_ + _) + (_ + _)
          rw [map_add, map_add, map_add, add_add_add_comm]
        · exact map_add _ _ _
      map_smul' := fun c z => by
        ext
        · change Y.str.lsmul _ (c • z.1) + Y.str.lsmul _ (f (c • z.2)) = c • (_ + _)
          rw [map_smul, map_smul, map_smul, smul_add]
        · exact map_smul _ _ _ }
  map_add' s t := LinearMap.ext fun z => by
    ext
    · change Y.str.lsmul (ul k A (s + t)) z.1 + Y.str.lsmul (ur k A (s + t)) (f z.2) =
        (_ + _) + (_ + _)
      rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        add_add_add_comm]
    · change X.str.lsmul (lr k A (s + t)) z.2 = _ + _
      rw [map_add, map_add, LinearMap.add_apply]
      rfl
  map_smul' c t := LinearMap.ext fun z => by
    ext
    · change Y.str.lsmul (ul k A (c • t)) z.1 + Y.str.lsmul (ur k A (c • t)) (f z.2) =
        c • (_ + _)
      rw [map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        smul_add]
    · change X.str.lsmul (lr k A (c • t)) z.2 = c • _
      rw [map_smul, map_smul, LinearMap.smul_apply]
      rfl

/-- A triangular matrix times a column. -/
theorem columnAct_apply {X Y : BimoduleCat k A B} (f : X ⟶ Y) (t : triangular k A)
    (z : Y.carrier × X.carrier) :
    columnAct f t z = (Y.str.lsmul (ul k A t) z.1 + Y.str.lsmul (ur k A t) (f z.2),
      X.str.lsmul (lr k A t) z.2) := rfl

/-- The left action of a product. -/
theorem lsmul_mul (X : BimoduleCat k A B) (a b : A) (x : X.carrier) :
    X.str.lsmul (a * b) x = X.str.lsmul a (X.str.lsmul b x) :=
  LinearMap.congr_fun (map_mul X.str.lsmul a b) x

/-- A product of triangular matrices acts on columns as a composite. -/
theorem columnAct_mul {X Y : BimoduleCat k A B} (f : X ⟶ Y) (s t : triangular k A)
    (z : Y.carrier × X.carrier) :
    columnAct f (s * t) z = columnAct f s (columnAct f t z) := by
  rw [columnAct_apply, columnAct_apply, columnAct_apply]
  refine Prod.ext ?_ ?_
  · have h₁ : ul k A (s * t) = ul k A s * ul k A t := map_mul (ul k A) s t
    dsimp only
    rw [h₁, ur_mul, lsmul_mul, map_add Y.str.lsmul, LinearMap.add_apply, lsmul_mul, lsmul_mul,
      map_add, BimoduleCat.Hom.map_lsmul, add_assoc]
  · have h₁ : lr k A (s * t) = lr k A s * lr k A t := map_mul (lr k A) s t
    dsimp only
    rw [h₁, lsmul_mul]

/-- The bimodule over the triangular matrices of a map `f : X → Y` of `(A, B)`-bimodules: the
columns with upper entry in `Y` and lower entry in `X`. -/
def columnBimodule {X Y : BimoduleCat k A B} (f : X ⟶ Y) :
    Bimodule k (triangular k A) B (Y.carrier × X.carrier) where
  lsmul := AlgHom.ofLinearMap (columnAct f)
    (LinearMap.ext fun z => by
      rw [columnAct_apply, ur_one, map_one, map_one, map_one, map_one, map_zero,
        LinearMap.zero_apply, add_zero]
      rfl)
    (fun s t => LinearMap.ext fun z => columnAct_mul f s t z)
  rsmul := AlgHom.ofLinearMap
    { toFun := fun b => LinearMap.prodMap (Y.str.rsmul b) (X.str.rsmul b)
      map_add' := fun b c => by rw [map_add, map_add]; rfl
      map_smul' := fun r b => by rw [map_smul, map_smul]; rfl }
    (by
      change LinearMap.prodMap (Y.str.rsmul 1) (X.str.rsmul 1) = 1
      rw [map_one, map_one]; rfl)
    (fun b c => by
      change LinearMap.prodMap (Y.str.rsmul (b * c)) (X.str.rsmul (b * c)) = _
      rw [map_mul Y.str.rsmul, map_mul X.str.rsmul]; rfl)
  lsmul_rsmul t b z := by
    refine Prod.ext ?_ (X.str.lsmul_rsmul _ _ _)
    change Y.str.lsmul _ (Y.str.rsmul b z.1) + Y.str.lsmul _ (f (X.str.rsmul b z.2)) =
      Y.str.rsmul b (_ + _)
    rw [map_add, BimoduleCat.Hom.map_rsmul, Y.str.lsmul_rsmul, Y.str.lsmul_rsmul]

/-- The columns of a map of bimodules, as a functor. -/
def columns : Arrow (BimoduleCat k A B) ⥤ BimoduleCat k (triangular k A) B where
  obj f := BimoduleCat.of (columnBimodule f.hom)
  map {f g} φ := BimoduleCat.Hom.mk'
    (LinearMap.prodMap (BimoduleCat.Hom.toLinearMap φ.right) (BimoduleCat.Hom.toLinearMap φ.left))
    ⟨fun t z => Prod.ext
        (by
          change φ.right (f.right.str.lsmul _ z.1 + f.right.str.lsmul _ (f.hom z.2)) =
            g.right.str.lsmul _ (φ.right z.1) + g.right.str.lsmul _ (g.hom (φ.left z.2))
          rw [map_add, BimoduleCat.Hom.map_lsmul, BimoduleCat.Hom.map_lsmul]
          exact congrArg (fun y => _ + g.right.str.lsmul (ur k A t) y)
            (DFunLike.congr_fun φ.w z.2).symm)
        (BimoduleCat.Hom.map_lsmul φ.left _ _),
      fun b z => Prod.ext (BimoduleCat.Hom.map_rsmul φ.right _ _)
        (BimoduleCat.Hom.map_rsmul φ.left _ _)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A map of arrows is determined by its map of columns. -/
instance faithful_columns : (columns (k := k) (A := A) (B := B)).Faithful where
  map_injective {f g φ ψ} h := by
    refine Arrow.hom_ext _ _ ?_ ?_
    · ext x
      exact congrArg Prod.snd (DFunLike.congr_fun h ((0, x) : f.right.carrier × f.left.carrier))
    · ext y
      exact congrArg Prod.fst (DFunLike.congr_fun h ((y, 0) : f.right.carrier × f.left.carrier))

/-- A matrix with upper left entry alone keeps the upper entry of a column. -/
theorem columnAct_top {X Y : BimoduleCat k A B} (f : X ⟶ Y) (a : A)
    (z : Y.carrier × X.carrier) :
    columnAct f (triangular.mk a 0 0) z = (Y.str.lsmul a z.1, 0) := by
  rw [columnAct_apply, ul_mk, ur_mk, lr_mk, map_zero, map_zero, LinearMap.zero_apply,
    LinearMap.zero_apply, add_zero]

/-- A matrix with lower right entry alone keeps the lower entry of a column. -/
theorem columnAct_low {X Y : BimoduleCat k A B} (f : X ⟶ Y) (a : A)
    (z : Y.carrier × X.carrier) :
    columnAct f (triangular.mk 0 0 a) z = (0, X.str.lsmul a z.2) := by
  rw [columnAct_apply, ul_mk, ur_mk, lr_mk, map_zero, LinearMap.zero_apply,
    LinearMap.zero_apply, add_zero]

/-- The upper right matrix unit applies the map `f`. -/
theorem columnAct_up {X Y : BimoduleCat k A B} (f : X ⟶ Y) (z : Y.carrier × X.carrier) :
    columnAct f (triangular.mk 0 1 0) z = (f z.2, 0) := by
  rw [columnAct_apply, ul_mk, ur_mk, lr_mk, map_one, map_zero, map_zero, LinearMap.zero_apply,
    LinearMap.zero_apply, zero_add, Module.End.one_apply]

/-- The left action of the unit. -/
theorem lsmul_one (X : BimoduleCat k A B) (x : X.carrier) : X.str.lsmul 1 x = x := by
  rw [map_one, Module.End.one_apply]

/-- A map of columns comes from a map of arrows. -/
instance full_columns : (columns (k := k) (A := A) (B := B)).Full where
  map_surjective {f f'} g := by
    let G : f.right.carrier × f.left.carrier →ₗ[k] f'.right.carrier × f'.left.carrier :=
      BimoduleCat.Hom.toLinearMap g
    have hG : ∀ t z, G (columnAct f.hom t z) = columnAct f'.hom t (G z) := g.2.1
    have hGr : ∀ b z, G (f.right.str.rsmul b z.1, f.left.str.rsmul b z.2) =
      (f'.right.str.rsmul b (G z).1, f'.left.str.rsmul b (G z).2) := g.2.2
    have h₁ : ∀ a z, G (f.right.str.lsmul a z.1, 0) = (f'.right.str.lsmul a (G z).1, 0) :=
      fun a z => by rw [← columnAct_top f.hom, hG, columnAct_top]
    have h₂ : ∀ a z, G (0, f.left.str.lsmul a z.2) = (0, f'.left.str.lsmul a (G z).2) :=
      fun a z => by rw [← columnAct_low f.hom, hG, columnAct_low]
    have h₃ : ∀ z, G (f.hom z.2, 0) = (f'.hom (G z).2, 0) := fun z => by
      rw [← columnAct_up f.hom, hG, columnAct_up]
    let gr : f.right ⟶ f'.right := BimoduleCat.Hom.mk'
      (LinearMap.fst k _ _ ∘ₗ G ∘ₗ LinearMap.inl k _ _)
      ⟨fun a y => congrArg Prod.fst (h₁ a (y, 0)), fun b y => by
        have := congrArg Prod.fst (hGr b (y, 0))
        rwa [map_zero] at this⟩
    let gl : f.left ⟶ f'.left := BimoduleCat.Hom.mk'
      (LinearMap.snd k _ _ ∘ₗ G ∘ₗ LinearMap.inr k _ _)
      ⟨fun a x => congrArg Prod.snd (h₂ a (0, x)), fun b x => by
        have := congrArg Prod.snd (hGr b (0, x))
        rwa [map_zero] at this⟩
    refine ⟨Arrow.homMk gl gr ?_, ?_⟩
    · ext x
      exact (congrArg Prod.fst (h₃ (0, x))).symm
    · refine BimoduleCat.Hom.ext (LinearMap.ext fun z => ?_)
      change ((G (z.1, 0)).1, (G (0, z.2)).2) = G z
      have e₁ := h₁ 1 z
      have e₂ := h₂ 1 z
      rw [lsmul_one, lsmul_one] at e₁ e₂
      rw [e₁, e₂]

end

section

variable {C : Type u} [Ring C] [Algebra k C]

/-- The right action of the triangular matrices on the rows with left entry in `X` and right entry
in `Y`, for a map `f : X → Y`. -/
def rowAct {X Y : BimoduleCat k C A} (f : X ⟶ Y) :
    (triangular k A)ᵐᵒᵖ →ₗ[k] Module.End k (X.carrier × Y.carrier) where
  toFun t :=
    { toFun := fun z => (X.str.rsmul (op (ul k A t.unop)) z.1,
        Y.str.rsmul (op (ur k A t.unop)) (f z.1) + Y.str.rsmul (op (lr k A t.unop)) z.2)
      map_add' := fun z w => by
        ext
        · exact map_add _ _ _
        · change Y.str.rsmul _ (f (z.1 + w.1)) + Y.str.rsmul _ (z.2 + w.2) = (_ + _) + (_ + _)
          rw [map_add, map_add, map_add, add_add_add_comm]
      map_smul' := fun c z => by
        ext
        · exact map_smul _ _ _
        · change Y.str.rsmul _ (f (c • z.1)) + Y.str.rsmul _ (c • z.2) = c • (_ + _)
          rw [map_smul, map_smul, map_smul, smul_add] }
  map_add' s t := LinearMap.ext fun z => by
    ext
    · change X.str.rsmul (op (ul k A (s.unop + t.unop))) z.1 = _ + _
      rw [map_add, op_add, map_add, LinearMap.add_apply]
      rfl
    · change Y.str.rsmul (op (ur k A (s.unop + t.unop))) (f z.1) +
        Y.str.rsmul (op (lr k A (s.unop + t.unop))) z.2 = (_ + _) + (_ + _)
      rw [map_add, map_add, op_add, op_add, map_add, map_add, LinearMap.add_apply,
        LinearMap.add_apply, add_add_add_comm]
  map_smul' c t := LinearMap.ext fun z => by
    ext
    · change X.str.rsmul (op (ul k A (c • t.unop))) z.1 = c • _
      rw [map_smul, op_smul, map_smul, LinearMap.smul_apply]
      rfl
    · change Y.str.rsmul (op (ur k A (c • t.unop))) (f z.1) +
        Y.str.rsmul (op (lr k A (c • t.unop))) z.2 = c • (_ + _)
      rw [map_smul, map_smul, op_smul, op_smul, map_smul, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_add]

/-- A row times a triangular matrix. -/
theorem rowAct_apply {X Y : BimoduleCat k C A} (f : X ⟶ Y) (t : (triangular k A)ᵐᵒᵖ)
    (z : X.carrier × Y.carrier) :
    rowAct f t z = (X.str.rsmul (op (ul k A t.unop)) z.1,
        Y.str.rsmul (op (ur k A t.unop)) (f z.1) + Y.str.rsmul (op (lr k A t.unop)) z.2) := rfl

/-- The right action of a product. -/
theorem rsmul_mul (X : BimoduleCat k C A) (a b : A) (x : X.carrier) :
    X.str.rsmul (op (a * b)) x = X.str.rsmul (op b) (X.str.rsmul (op a) x) :=
  LinearMap.congr_fun (map_mul X.str.rsmul (op b) (op a)) x

/-- A product of triangular matrices acts on rows as a composite. -/
theorem rowAct_mul {X Y : BimoduleCat k C A} (f : X ⟶ Y) (s t : (triangular k A)ᵐᵒᵖ)
    (z : X.carrier × Y.carrier) :
    rowAct f (s * t) z = rowAct f s (rowAct f t z) := by
  rw [rowAct_apply, rowAct_apply, rowAct_apply]
  refine Prod.ext ?_ ?_
  · have h₁ : ul k A (s * t).unop = ul k A t.unop * ul k A s.unop := map_mul (ul k A) _ _
    dsimp only
    rw [h₁, rsmul_mul]
  · have h₁ : lr k A (s * t).unop = lr k A t.unop * lr k A s.unop := map_mul (lr k A) _ _
    have h₂ : ur k A (s * t).unop = ul k A t.unop * ur k A s.unop + ur k A t.unop * lr k A s.unop :=
      ur_mul _ _
    dsimp only
    rw [h₁, h₂, rsmul_mul, op_add, map_add Y.str.rsmul, LinearMap.add_apply, rsmul_mul, rsmul_mul,
      map_add, BimoduleCat.Hom.map_rsmul, add_assoc]

/-- The bimodule over the triangular matrices of a map `f : X → Y` of `(C, A)`-bimodules: the
rows with left entry in `X` and right entry in `Y`. -/
def rowBimodule {X Y : BimoduleCat k C A} (f : X ⟶ Y) :
    Bimodule k C (triangular k A) (X.carrier × Y.carrier) where
  lsmul := AlgHom.ofLinearMap
    { toFun := fun c => LinearMap.prodMap (X.str.lsmul c) (Y.str.lsmul c)
      map_add' := fun b c => by rw [map_add, map_add]; rfl
      map_smul' := fun r b => by rw [map_smul, map_smul]; rfl }
    (by
      change LinearMap.prodMap (X.str.lsmul 1) (Y.str.lsmul 1) = 1
      rw [map_one, map_one]; rfl)
    (fun b c => by
      change LinearMap.prodMap (X.str.lsmul (b * c)) (Y.str.lsmul (b * c)) = _
      rw [map_mul Y.str.lsmul, map_mul X.str.lsmul]; rfl)
  rsmul := AlgHom.ofLinearMap (rowAct f)
    (LinearMap.ext fun z => by
      rw [rowAct_apply, unop_one, ur_one, map_one, map_one, op_zero, op_one, map_one, map_one,
        map_zero, LinearMap.zero_apply, zero_add]
      rfl)
    (fun s t => LinearMap.ext fun z => rowAct_mul f s t z)
  lsmul_rsmul c t z := by
    refine Prod.ext (X.str.lsmul_rsmul _ _ _) ?_
    change Y.str.lsmul c (_ + _) =
      Y.str.rsmul _ (f (X.str.lsmul c z.1)) + Y.str.rsmul _ (Y.str.lsmul c z.2)
    rw [map_add, BimoduleCat.Hom.map_lsmul, Y.str.lsmul_rsmul, Y.str.lsmul_rsmul]

/-- The rows of a map of bimodules, as a functor. -/
def rows : Arrow (BimoduleCat k C A) ⥤ BimoduleCat k C (triangular k A) where
  obj f := BimoduleCat.of (rowBimodule f.hom)
  map {f g} φ := BimoduleCat.Hom.mk'
    (LinearMap.prodMap (BimoduleCat.Hom.toLinearMap φ.left) (BimoduleCat.Hom.toLinearMap φ.right))
    ⟨fun b z => Prod.ext (BimoduleCat.Hom.map_lsmul φ.left _ _)
        (BimoduleCat.Hom.map_lsmul φ.right _ _),
      fun t z => Prod.ext (BimoduleCat.Hom.map_rsmul φ.left _ _)
        (by
          change φ.right (f.right.str.rsmul _ (f.hom z.1) + f.right.str.rsmul _ z.2) =
            g.right.str.rsmul _ (g.hom (φ.left z.1)) + g.right.str.rsmul _ (φ.right z.2)
          rw [map_add, BimoduleCat.Hom.map_rsmul, BimoduleCat.Hom.map_rsmul]
          exact congrArg (fun y => g.right.str.rsmul (op (ur k A t.unop)) y + _)
            (DFunLike.congr_fun φ.w z.1).symm)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A map of arrows is determined by its map of rows. -/
instance faithful_rows : (rows (k := k) (A := A) (C := C)).Faithful where
  map_injective {f g φ ψ} h := by
    refine Arrow.hom_ext _ _ ?_ ?_
    · ext x
      exact congrArg Prod.fst (DFunLike.congr_fun h ((x, 0) : f.left.carrier × f.right.carrier))
    · ext y
      exact congrArg Prod.snd (DFunLike.congr_fun h ((0, y) : f.left.carrier × f.right.carrier))

/-- The right action of the unit. -/
theorem rsmul_one (X : BimoduleCat k C A) (x : X.carrier) : X.str.rsmul (op 1) x = x := by
  rw [op_one, map_one, Module.End.one_apply]

/-- A matrix with upper left entry alone keeps the left entry of a row. -/
theorem rowAct_left {X Y : BimoduleCat k C A} (f : X ⟶ Y) (a : A)
    (z : X.carrier × Y.carrier) :
    rowAct f (op (triangular.mk a 0 0)) z = (X.str.rsmul (op a) z.1, 0) := by
  rw [rowAct_apply, unop_op, ul_mk, ur_mk, lr_mk, op_zero, map_zero, LinearMap.zero_apply,
    LinearMap.zero_apply, add_zero]

/-- A matrix with lower right entry alone keeps the right entry of a row. -/
theorem rowAct_right {X Y : BimoduleCat k C A} (f : X ⟶ Y) (a : A)
    (z : X.carrier × Y.carrier) :
    rowAct f (op (triangular.mk 0 0 a)) z = (0, Y.str.rsmul (op a) z.2) := by
  rw [rowAct_apply, unop_op, ul_mk, ur_mk, lr_mk, op_zero, map_zero, map_zero, LinearMap.zero_apply,
    LinearMap.zero_apply, zero_add]

/-- The upper right matrix unit applies the map `f`. -/
theorem rowAct_up {X Y : BimoduleCat k C A} (f : X ⟶ Y) (z : X.carrier × Y.carrier) :
    rowAct f (op (triangular.mk 0 1 0)) z = (0, f z.1) := by
  rw [rowAct_apply, unop_op, ul_mk, ur_mk, lr_mk, op_zero, map_zero, map_zero, LinearMap.zero_apply,
    LinearMap.zero_apply, add_zero, rsmul_one]

/-- A map of rows comes from a map of arrows. -/
instance full_rows : (rows (k := k) (A := A) (C := C)).Full where
  map_surjective {f f'} g := by
    let G : f.left.carrier × f.right.carrier →ₗ[k] f'.left.carrier × f'.right.carrier :=
      BimoduleCat.Hom.toLinearMap g
    have hG : ∀ t z, G (rowAct f.hom t z) = rowAct f'.hom t (G z) := g.2.2
    have hGl : ∀ b z, G (f.left.str.lsmul b z.1, f.right.str.lsmul b z.2) =
      (f'.left.str.lsmul b (G z).1, f'.right.str.lsmul b (G z).2) := g.2.1
    have h₁ : ∀ a z, G (f.left.str.rsmul (op a) z.1, 0) = (f'.left.str.rsmul (op a) (G z).1, 0) :=
      fun a z => by rw [← rowAct_left f.hom, hG, rowAct_left]
    have h₂ : ∀ a z, G (0, f.right.str.rsmul (op a) z.2) =
        (0, f'.right.str.rsmul (op a) (G z).2) :=
      fun a z => by rw [← rowAct_right f.hom, hG, rowAct_right]
    have h₃ : ∀ z, G (0, f.hom z.1) = (0, f'.hom (G z).1) := fun z => by
      rw [← rowAct_up f.hom, hG, rowAct_up]
    let gl : f.left ⟶ f'.left := BimoduleCat.Hom.mk'
      (LinearMap.fst k _ _ ∘ₗ G ∘ₗ LinearMap.inl k _ _)
      ⟨fun b y => by
        have := congrArg Prod.fst (hGl b (y, 0))
        rwa [map_zero] at this, fun a y => congrArg Prod.fst (h₁ a.unop (y, 0))⟩
    let gr : f.right ⟶ f'.right := BimoduleCat.Hom.mk'
      (LinearMap.snd k _ _ ∘ₗ G ∘ₗ LinearMap.inr k _ _)
      ⟨fun b x => by
        have := congrArg Prod.snd (hGl b (0, x))
        rwa [map_zero] at this, fun a x => congrArg Prod.snd (h₂ a.unop (0, x))⟩
    refine ⟨Arrow.homMk gl gr ?_, ?_⟩
    · ext x
      exact (congrArg Prod.snd (h₃ (x, 0))).symm
    · refine BimoduleCat.Hom.ext (LinearMap.ext fun z => ?_)
      change ((G (z.1, 0)).1, (G (0, z.2)).2) = G z
      have e₁ := h₁ 1 z
      have e₂ := h₂ 1 z
      rw [rsmul_one, rsmul_one] at e₁ e₂
      rw [e₁, e₂]

end

section

variable (k A)

/-- The second row of the triangular matrices, an `(A, T)`-bimodule. -/
def lowRow : Bimodule k A (triangular k A) A where
  lsmul := Algebra.lsmul k k A
  rsmul := (Algebra.lsmul k k A).comp (AlgHom.op (lr k A))
  lsmul_rsmul a t x := (mul_assoc a x (lr k A t.unop)).symm

/-- The first row of the triangular matrices, an `(A, T)`-bimodule. -/
def topRow : Bimodule k A (triangular k A) (A × A) :=
  rowBimodule (𝟙 (BimoduleCat.of (Bimodule.regular k A)))

/-- The first column of the triangular matrices, a `(T, A)`-bimodule. -/
def leftColumn : Bimodule k (triangular k A) A A where
  lsmul := (Algebra.lsmul k k A).comp (ul k A)
  rsmul := (Bimodule.regular k A).rsmul
  lsmul_rsmul t a x := smul_comm (ul k A t) a x

/-- The second column of the triangular matrices, a `(T, A)`-bimodule. -/
def rightColumn : Bimodule k (triangular k A) A (A × A) :=
  columnBimodule (𝟙 (BimoduleCat.of (Bimodule.regular k A)))

end

end ComplementaryLemmas.BivariantExtension
