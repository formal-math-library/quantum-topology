/-
Formal direct sums of the objects of a dg symmetric monoidal category.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Basic
import Canon.Lemmas.CategoryTheory.Twisted.Internal

/-!
# Formal direct sums in a dg symmetric monoidal category

The formal direct sums of arbitrary families of objects are the objects of another dg category.  A
morphism is a matrix with finitely many entries in each row, and it is a finite sum of homogeneous
matrices.

## Main definitions

* `CategoryTheory.Sums`: the formal direct sums, a dg symmetric monoidal category.
-/

universe t w v u

noncomputable section

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory
open scoped DirectSum

/-- A formal direct sum of objects of an `R`-linear category. -/
structure Sums (R : Type w) (C : Type u) where
  /-- The index set. -/
  ι : Type t
  /-- The summands. -/
  obj : ι → C

namespace Sums

/-- An object as a formal direct sum. -/
abbrev of {R : Type w} {C : Type u} (Z : C) : Sums.{t} R C := ⟨PUnit, fun _ => Z⟩

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

/-- The morphisms from an object to a formal direct sum. -/
abbrev Row (Z : C) (Y : Sums.{t} R C) := ⨁ j, (Z ⟶ Y.obj j)

/-- The matrices with finitely many entries in each row. -/
abbrev Mat (X Y : Sums.{t} R C) := ∀ i, Row (X.obj i) Y

section Rows

variable {Z Z' : C} {W X Y : Sums.{t} R C} {M : Type*} [AddCommGroup M] [Module R M]

open Classical in
variable (Y) in
/-- A morphism to a summand. -/
def single (j : Y.ι) : (Z ⟶ Y.obj j) →ₗ[R] Row Z Y := DirectSum.lof R Y.ι (fun j => Z ⟶ Y.obj j) j

open Classical in
/-- The linear map on rows with given values at the morphisms to a summand. -/
def lift (F : ∀ j, (Z ⟶ Y.obj j) →ₗ[R] M) : Row Z Y →ₗ[R] M := DirectSum.toModule R Y.ι M F

@[simp]
theorem lift_single (F : ∀ j, (Z ⟶ Y.obj j) →ₗ[R] M) (j : Y.ι) (a : Z ⟶ Y.obj j) :
    lift F (single Y j a) = F j a := by
  classical
  exact DirectSum.toModule_lof (M := fun j => Z ⟶ Y.obj j) R j a

theorem single_apply_self (j : Y.ι) (a : Z ⟶ Y.obj j) : single Y j a j = a := by
  classical
  exact DirectSum.lof_apply (M := fun j => Z ⟶ Y.obj j) R j a

theorem single_apply_of_ne {j k : Y.ι} (h : k ≠ j) (a : Z ⟶ Y.obj j) : single Y j a k = 0 := by
  classical
  exact DirectSum.of_eq_of_ne _ _ _ h

omit [CommRing R] [Linear R C] in
theorem row_ext {r r' : Row Z Y} (h : ∀ j, r j = r' j) : r = r' := DFinsupp.ext h

/-- What is true of morphisms to a summand and of sums is true of all rows. -/
theorem row_induction {P : Row Z Y → Prop} {S : ∀ j, Submodule R (Z ⟶ Y.obj j)} {r : Row Z Y}
    (hr : ∀ j, r j ∈ S j) (zero : P 0) (add : ∀ r r', P r → P r' → P (r + r'))
    (single : ∀ j, ∀ a ∈ S j, P (single Y j a)) : P r := by
  classical
  rw [← DirectSum.sum_support_of r]
  exact Finset.sum_induction _ P add zero fun j _ => single j _ (hr j)

/-- Linear maps on rows that agree on the morphisms to a summand are equal. -/
theorem lift_ext {F G : Row Z Y →ₗ[R] M}
    (h : ∀ j a, F (single Y j a) = G (single Y j a)) (r : Row Z Y) : F r = G r :=
  row_induction (R := R) (S := fun _ => ⊤) (P := fun r => F r = G r) (fun _ => Submodule.mem_top)
    (by rw [map_zero, map_zero]) (fun r r' h h' => by rw [map_add, map_add, h, h'])
    fun j a _ => h j a

variable (Y) in
/-- Composition of a morphism with a row. -/
def precomp : (Z' ⟶ Z) →ₗ[R] Row Z Y →ₗ[R] Row Z' Y :=
  LinearMap.mk₂ R (fun a r => DirectSum.lmap (fun j => Linear.leftComp R (Y.obj j) a) r)
    (fun _ _ r => row_ext fun j => Preadditive.add_comp _ _ _ _ _ (r j))
    (fun _ _ r => row_ext fun j => Linear.smul_comp _ _ _ _ _ (r j))
    (fun _ r r' => map_add _ r r') fun c _ r => map_smul _ c r

theorem precomp_apply (a : Z' ⟶ Z) (r : Row Z Y) (j : Y.ι) : precomp Y a r j = a ≫ r j := rfl

theorem precomp_single (a : Z' ⟶ Z) (j : Y.ι) (b : Z ⟶ Y.obj j) :
    precomp Y a (single Y j b) = single Y j (a ≫ b) := by
  classical
  exact DirectSum.lmap_lof _ _ _

/-- Multiplication of rows with a matrix. -/
def mul (g : Mat X Y) : Row Z X →ₗ[R] Row Z Y :=
  lift fun j => (precomp Y).flip (g j)

theorem mul_single (g : Mat X Y) (j : X.ι) (a : Z ⟶ X.obj j) :
    mul g (single X j a) = precomp Y a (g j) := lift_single _ j a

theorem mul_precomp (g : Mat X Y) (a : Z' ⟶ Z) (r : Row Z X) :
    mul g (precomp X a r) = precomp Y a (mul g r) :=
  lift_ext (F := mul g ∘ₗ precomp X a) (G := precomp Y a ∘ₗ mul g) (fun j b => by
    simp only [LinearMap.comp_apply, precomp_single, mul_single]
    exact row_ext fun k => Category.assoc _ _ _) r

theorem mul_mul (f : Mat W X) (g : Mat X Y) (r : Row Z W) :
    mul g (mul f r) = mul (fun i => mul g (f i)) r :=
  lift_ext (F := mul g ∘ₗ mul f) (fun j a => by
    rw [LinearMap.comp_apply, mul_single, mul_single, mul_precomp]) r

theorem mul_add (f g : Mat X Y) (r : Row Z X) : mul (f + g) r = mul f r + mul g r :=
  lift_ext (G := mul f + mul g) (fun j a => by
    simp only [LinearMap.add_apply, mul_single, Pi.add_apply, map_add]) r

theorem mul_smul (c : R) (f : Mat X Y) (r : Row Z X) : mul (c • f) r = c • mul f r :=
  lift_ext (G := c • mul f) (fun j a => by
    simp only [LinearMap.smul_apply, mul_single, Pi.smul_apply, map_smul]) r

variable (X) in
/-- The identity matrix. -/
def one : Mat X X := fun i => single X i (𝟙 (X.obj i))

theorem mul_one (r : Row Z X) : mul (one X) r = r :=
  lift_ext (G := LinearMap.id) (fun j a => by
    rw [mul_single, one, precomp_single, Category.comp_id, LinearMap.id_apply]) r

theorem one_mul (f : Mat X Y) (i : X.ι) : mul f (one X i) = f i := by
  rw [one, mul_single]
  exact row_ext fun j => Category.id_comp _

end Rows

section Degrees

variable [ChainDGCategory R C] {Z : C} {X Y W : Sums.{t} R C}

variable (X Y) in
/-- The homogeneous matrices. -/
def matDeg (n : ℤ) : Submodule R (Mat X Y) where
  carrier := {f | ∀ i j, f i j ∈ homDeg (X.obj i) (Y.obj j) n}
  add_mem' hf hg i j := add_mem (hf i j) (hg i j)
  zero_mem' _ _ := zero_mem _
  smul_mem' c _ hf i j := Submodule.smul_mem _ c (hf i j)

theorem mul_mem {g : Mat X Y} {p q : ℤ} (hg : g ∈ matDeg X Y q) {r : Row Z X}
    (hr : ∀ i, r i ∈ homDeg Z (X.obj i) p) (j : Y.ι) : mul g r j ∈ homDeg Z (Y.obj j) (p + q) :=
  row_induction (P := fun r => mul g r j ∈ homDeg Z (Y.obj j) (p + q)) hr
    (by rw [map_zero]; exact zero_mem _) (fun r r' h h' => by rw [map_add]; exact add_mem h h')
    fun i a ha => by rw [mul_single]; exact comp_mem ha (hg i j)

variable (X Y) in
/-- An entry of a matrix. -/
def entry (i : X.ι) (j : Y.ι) : Mat X Y →ₗ[R] (X.obj i ⟶ Y.obj j) where
  toFun f := f i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem iSupIndep_matDeg : iSupIndep (matDeg X Y) :=
  iSupIndep_of_components (κ := X.ι × Y.ι) (fun k => entry X Y k.1 k.2)
    (fun _ hf => funext fun i => row_ext fun j => hf (i, j))
    (fun k => (DirectSum.Decomposition.isInternal (homDeg (X.obj k.1) (Y.obj k.2)))
      |>.submodule_iSupIndep) fun _ _ hf k => hf k.1 k.2

variable (X Y) in
/-- The finite sums of homogeneous matrices. -/
def bounded : Submodule R (Mat X Y) := ⨆ n, matDeg X Y n

theorem matDeg_le_bounded (n : ℤ) : matDeg X Y n ≤ bounded X Y := le_iSup (matDeg X Y) n

theorem bounded_induction {P : Mat X Y → Prop} {f : Mat X Y} (hf : f ∈ bounded X Y) (zero : P 0)
    (add : ∀ f g, P f → P g → P (f + g)) (homogeneous : ∀ n, ∀ f ∈ matDeg X Y n, P f) : P f :=
  Submodule.iSup_induction _ (motive := P) hf homogeneous zero add

theorem mul_mem_matDeg {f : Mat W X} {g : Mat X Y} {p q : ℤ} (hf : f ∈ matDeg W X p)
    (hg : g ∈ matDeg X Y q) : (fun i => mul g (f i)) ∈ matDeg W Y (p + q) :=
  fun i j => mul_mem hg (hf i) j

theorem mul_mem_bounded {f : Mat W X} {g : Mat X Y} (hf : f ∈ bounded W X) (hg : g ∈ bounded X Y) :
    (fun i => mul g (f i)) ∈ bounded W Y := by
  refine bounded_induction (P := fun f => (fun i => mul g (f i)) ∈ bounded W Y) hf
    (by simp only [Pi.zero_apply, map_zero]; exact zero_mem _) (fun f f' h h' => ?_)
    fun p f hf => ?_
  · simp only [Pi.add_apply, map_add]
    exact add_mem h h'
  · refine bounded_induction (P := fun g => (fun i => mul g (f i)) ∈ bounded W Y) hg ?_
      (fun g g' h h' => ?_) fun q g hg => matDeg_le_bounded _ (mul_mem_matDeg hf hg)
    · have h (i : W.ι) : mul (0 : Mat X Y) (f i) = 0 := by
        simpa using mul_smul 0 (0 : Mat X Y) (f i)
      simp only [h]
      exact zero_mem _
    · simp only [mul_add]
      exact add_mem h h'

theorem one_mem : one X ∈ matDeg X X 0 := fun i j => by
  classical
  by_cases h : j = i
  · subst h
    rw [one, single_apply_self]
    exact id_mem _
  · rw [one, single_apply_of_ne h]
    exact zero_mem _

instance : Category (Sums.{t} R C) where
  Hom X Y := bounded X Y
  id X := ⟨one X, matDeg_le_bounded 0 one_mem⟩
  comp f g := ⟨fun i => mul g.1 (f.1 i), mul_mem_bounded f.2 g.2⟩
  id_comp f := Subtype.ext (funext fun i => one_mul f.1 i)
  comp_id f := Subtype.ext (funext fun i => mul_one (f.1 i))
  assoc f g h := Subtype.ext (funext fun i => mul_mul g.1 h.1 (f.1 i))

instance : Preadditive (Sums.{t} R C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (bounded X Y))
  add_comp _ _ _ f f' g := Subtype.ext (funext fun i => map_add (mul g.1) (f.1 i) (f'.1 i))
  comp_add _ _ _ f g g' := Subtype.ext (funext fun i => mul_add g.1 g'.1 (f.1 i))

instance : Linear R (Sums.{t} R C) where
  homModule X Y := inferInstanceAs (Module R (bounded X Y))
  smul_comp _ _ _ r f g := Subtype.ext (funext fun i => map_smul (mul g.1) r (f.1 i))
  comp_smul _ _ _ f r g := Subtype.ext (funext fun i => mul_smul r g.1 (f.1 i))

variable (Z Y) in
/-- The differential of rows. -/
def rowD : Row Z Y →ₗ[R] Row Z Y := DirectSum.lmap fun j => d Z (Y.obj j)

theorem rowD_apply (r : Row Z Y) (j : Y.ι) : rowD Z Y r j = d Z (Y.obj j) (r j) := rfl

theorem rowD_single (j : Y.ι) (a : Z ⟶ Y.obj j) :
    rowD Z Y (single Y j a) = single Y j (d Z (Y.obj j) a) := by
  classical
  exact DirectSum.lmap_lof _ _ _

theorem rowD_mul {g : Mat X Y} {q : ℤ} (hg : g ∈ matDeg X Y q) (r : Row Z X) :
    rowD Z Y (mul g r) = mul (fun i => rowD (X.obj i) Y (g i)) r +
      ((q.negOnePow : ℤ) : R) • mul g (rowD Z X r) :=
  lift_ext (F := rowD Z Y ∘ₗ mul g) (G := mul (fun i => rowD (X.obj i) Y (g i)) +
    ((q.negOnePow : ℤ) : R) • mul g ∘ₗ rowD Z X) (fun i a => row_ext fun j => by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, mul_single,
        rowD_single]
      refine (d_comp a (hg i j)).trans ?_
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R]
      rfl) r

theorem rowD_mem {f : Mat X Y} {n : ℤ} (hf : f ∈ matDeg X Y n) :
    (fun i => rowD (X.obj i) Y (f i)) ∈ matDeg X Y (n - 1) := fun i j => d_mem (hf i j)

theorem rowD_mem_bounded {f : Mat X Y} (hf : f ∈ bounded X Y) :
    (fun i => rowD (X.obj i) Y (f i)) ∈ bounded X Y :=
  bounded_induction (P := fun f => (fun i => rowD (X.obj i) Y (f i)) ∈ bounded X Y) hf
    (by simp only [Pi.zero_apply, map_zero]; exact zero_mem _)
    (fun f g h h' => by simp only [Pi.add_apply, map_add]; exact add_mem h h')
    fun n _ hf => matDeg_le_bounded _ (rowD_mem hf)

variable (X Y) in
/-- The differential of matrices. -/
def matD : bounded X Y →ₗ[R] bounded X Y where
  toFun f := ⟨fun i => rowD (X.obj i) Y (f.1 i), rowD_mem_bounded f.2⟩
  map_add' f g := Subtype.ext (funext fun i => map_add (rowD (X.obj i) Y) (f.1 i) (g.1 i))
  map_smul' c f := Subtype.ext (funext fun i => map_smul (rowD (X.obj i) Y) c (f.1 i))

instance : ChainDGCategory R (Sums.{t} R C) where
  homDeg X Y n := (matDeg X Y n).comap (bounded X Y).subtype
  decomposition X Y := (isInternal_iSup iSupIndep_matDeg).chooseDecomposition
  d := matD
  d_mem hf := rowD_mem hf
  d_d f := Subtype.ext (funext fun i => row_ext fun j => d_d (f.1 i j))
  id_mem X := one_mem
  comp_mem hf hg := mul_mem_matDeg hf hg
  d_comp f _ hg := by
    rw [← negOnePow_smul_cast (R := R)]
    exact Subtype.ext (funext fun i => rowD_mul hg (f.1 i))

end Degrees

end Sums

end CategoryTheory
