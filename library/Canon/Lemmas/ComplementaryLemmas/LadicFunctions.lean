import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# `ℓ`-adic functions on a pro-set

For a projective system `X = (X_a)_a` of sets, the ring `ℚ_ℓ ⊗ lim_n colim_a Maps(X_a, ℤ_ℓ/ℓⁿ)`,
as a functor to the commutative `ℚ_ℓ`-algebras.
-/

open CategoryTheory Opposite
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.LadicFunctions

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The ring `ℤ_ℓ/ℓⁿ`. -/
abbrev Residues (n : ℕ) : Type :=
  ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ n}

/-- The reduction `ℤ_ℓ/ℓⁿ⁺¹ → ℤ_ℓ/ℓⁿ`. -/
def residueMap (n : ℕ) : Residues ℓ (n + 1) →+* Residues ℓ n :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
    (pow_dvd_pow (ℓ : ℤ_[ℓ]) n.le_succ))

/-- Composition with a map `g : S → T`, from the functions on `T` to those on `S`. -/
def precomp (n : ℕ) {S T : Type} (g : S ⟶ T) : (T → Residues ℓ n) →ₐ[ℤ_[ℓ]] (S → Residues ℓ n) :=
  AlgHom.pi fun x => Pi.evalAlgHom _ _ (g x)

variable {ℓ} (X Y Z : ℕᵒᵖ ⥤ Type) (n : ℕ)

instance : DirectedSystem (fun a : ℕ => X.obj (op a) → Residues ℓ n)
    fun _ _ h => precomp ℓ n (X.map (homOfLE h).op) where
  map_self a f := funext fun x => by
    change f (X.map (𝟙 _) x) = f x
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_map a b c hab hbc f := funext fun x => by
    change f (X.map _ (X.map _ x)) = f (X.map _ x)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl

variable (ℓ)

/-- The ring `colim_a Maps(X_a, ℤ_ℓ/ℓⁿ)` of functions on a pro-set `X = (X_a)_a`. -/
def StageFunctions : Type :=
  DirectLimit (fun a : ℕ => X.obj (op a) → Residues ℓ n)
    fun _ _ h => precomp ℓ n (X.map (homOfLE h).op)

instance : CommRing (StageFunctions ℓ X n) :=
  inferInstanceAs (CommRing (DirectLimit (fun a : ℕ => X.obj (op a) → Residues ℓ n)
    fun _ _ h => precomp ℓ n (X.map (homOfLE h).op)))

instance : Algebra ℤ_[ℓ] (StageFunctions ℓ X n) :=
  inferInstanceAs (Algebra ℤ_[ℓ] (DirectLimit (fun a : ℕ => X.obj (op a) → Residues ℓ n)
    fun _ _ h => precomp ℓ n (X.map (homOfLE h).op)))

/-- A function on the stage `X_a`, as a function on the pro-set. -/
def ofStage (a : ℕ) : (X.obj (op a) → Residues ℓ n) →+* StageFunctions ℓ X n :=
  DirectLimit.Ring.of (fun a : ℕ => X.obj (op a) → Residues ℓ n)
    (fun _ _ h => precomp ℓ n (X.map (homOfLE h).op)) a

theorem ofStage_precomp {a b : ℕ} (h : a ≤ b) (f : X.obj (op a) → Residues ℓ n) :
    ofStage ℓ X n b (precomp ℓ n (X.map (homOfLE h).op) f) = ofStage ℓ X n a f :=
  DirectLimit.Ring.of_f (G := fun a : ℕ => X.obj (op a) → Residues ℓ n)
    (f := fun _ _ h => precomp ℓ n (X.map (homOfLE h).op)) h f

theorem stage_induction {C : StageFunctions ℓ X n → Prop} (h : ∀ a f, C (ofStage ℓ X n a f))
    (x : StageFunctions ℓ X n) : C x := by
  induction x using DirectLimit.induction with | _ a f
  exact h a f

/-- The map of rings `colim_a Maps(X_a, ℤ_ℓ/ℓⁿ⁺¹) → colim_a Maps(X_a, ℤ_ℓ/ℓⁿ)`. -/
def reduce : StageFunctions ℓ X (n + 1) →+* StageFunctions ℓ X n :=
  DirectLimit.Ring.lift _ _ _
    (fun a => (ofStage ℓ X n a).comp ((residueMap ℓ n).compLeft _)) fun _ _ h f =>
      ofStage_precomp ℓ X n h fun y => residueMap ℓ n (f y)

theorem algebraMap_stage (r : ℤ_[ℓ]) :
    algebraMap ℤ_[ℓ] (StageFunctions ℓ X n) r = ofStage ℓ X n 0 (algebraMap _ _ r) :=
  DirectLimit.algebraMap_def 0 r

/-- The ring `lim_n colim_a Maps(X_a, ℤ_ℓ/ℓⁿ)`: the sequences `(fₙ)` of functions with values in
`ℤ_ℓ/ℓⁿ`, each on some stage of the pro-set, such that `fₙ₊₁` reduces to `fₙ`. -/
def integral : Subalgebra ℤ_[ℓ] (∀ n, StageFunctions ℓ X n) where
  carrier := {f | ∀ n, reduce ℓ X n (f (n + 1)) = f n}
  add_mem' hf hg n := by rw [Pi.add_apply, map_add, hf n, hg n, Pi.add_apply]
  mul_mem' hf hg n := by rw [Pi.mul_apply, map_mul, hf n, hg n, Pi.mul_apply]
  algebraMap_mem' r n := by
    rw [Pi.algebraMap_apply, Pi.algebraMap_apply, algebraMap_stage, algebraMap_stage]
    rfl

variable {X Y Z}

/-- Composition with a map of pro-sets, on functions with values in `ℤ_ℓ/ℓⁿ`. -/
def stageMap (g : X ⟶ Y) : StageFunctions ℓ Y n →+* StageFunctions ℓ X n :=
  DirectLimit.Ring.lift _ _ _ (fun a => (ofStage ℓ X n a).comp
    (precomp ℓ n (g.app (op a))).toRingHom) fun a b h f => by
    refine Eq.trans ?_ (ofStage_precomp ℓ X n h (precomp ℓ n (g.app (op a)) f))
    exact congrArg (ofStage ℓ X n b) (funext fun y =>
      congrArg f (ConcreteCategory.congr_hom (g.naturality (homOfLE h).op) y).symm)

/-- Composition with a map of pro-sets, on sequences of functions. -/
def integralMap (g : X ⟶ Y) : integral ℓ Y →ₐ[ℤ_[ℓ]] integral ℓ X where
  toFun f := ⟨fun n => stageMap ℓ n g (f.1 n), fun n => by
    change reduce ℓ X n (stageMap ℓ (n + 1) g (f.1 (n + 1))) = stageMap ℓ n g (f.1 n)
    rw [← f.2 n]
    generalize f.1 (n + 1) = x
    induction x using stage_induction with | _ a f
    rfl⟩
  map_one' := Subtype.ext (funext fun n => map_one _)
  map_mul' x y := Subtype.ext (funext fun n => map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun n => map_zero _)
  map_add' x y := Subtype.ext (funext fun n => map_add _ _ _)
  commutes' r := Subtype.ext (funext fun n => by
    change stageMap ℓ n g (algebraMap _ _ r) = algebraMap _ _ r
    rw [algebraMap_stage, algebraMap_stage]
    rfl)

theorem integralMap_id : integralMap ℓ (𝟙 X) = AlgHom.id _ _ :=
  AlgHom.ext fun f => Subtype.ext (funext fun n => by
    change stageMap ℓ n (𝟙 X) (f.1 n) = f.1 n
    induction f.1 n using stage_induction with | _ a f
    rfl)

theorem integralMap_comp (g : X ⟶ Y) (h : Y ⟶ Z) :
    integralMap ℓ (g ≫ h) = (integralMap ℓ g).comp (integralMap ℓ h) :=
  AlgHom.ext fun f => Subtype.ext (funext fun n => by
    change stageMap ℓ n (g ≫ h) (f.1 n) = stageMap ℓ n g (stageMap ℓ n h (f.1 n))
    induction f.1 n using stage_induction with | _ a f
    rfl)

/-- The `ℓ`-adic functions `ℚ_ℓ ⊗ lim_n colim_a Maps(X_a, ℤ_ℓ/ℓⁿ)` on a pro-set. -/
def onProSet : (ℕᵒᵖ ⥤ Type)ᵒᵖ ⥤ CommAlgCat.{0} ℚ_[ℓ] where
  obj X := CommAlgCat.of ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] integral ℓ X.unop)
  map g := CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id _ _) (integralMap ℓ g.unop))
  map_id X := by
    rw [unop_id, integralMap_id]
    exact congrArg CommAlgCat.ofHom Algebra.TensorProduct.map_id
  map_comp g h := by
    rw [unop_comp, integralMap_comp]
    exact congrArg CommAlgCat.ofHom (Algebra.TensorProduct.map_comp
      (AlgHom.id ℚ_[ℓ] ℚ_[ℓ]) (AlgHom.id ℚ_[ℓ] ℚ_[ℓ]) _ _)

end ComplementaryLemmas.LadicFunctions
