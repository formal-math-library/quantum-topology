import Canon.CategoryTheory.GradedVecCategories
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# The direct-sum tensor structure on `Vec_M`

The category `Vec_M` of finitely supported families of finite-dimensional complex vector spaces,
with objects `CategoryTheory.gradedVecCategories.VecFamily M`, has finite products, computed
degreewise: `(X × Y)_a = X_a × Y_a`. They make it a cartesian monoidal category, with unit the
zero family. The product functor of this tensor structure is not additive on morphisms:
`0 ⊗ 𝟙 = 0` forces `𝟙 = 0`.

The file also holds the one-dimensional object `line a` concentrated in a degree `a`.
-/

universe w v

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.GradedVecCartesian

open gradedVecCategories

variable {M : Type w}

/-- The family that is zero in every degree. -/
def zeroObj (M : Type w) : VecFamily.{w, v} M :=
  ⟨fun _ => PUnit.{v + 1}, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstanceAs (FiniteDimensional ℂ PUnit),
    Set.Finite.subset Set.finite_empty fun _ h => not_nontrivial PUnit h⟩

/-- The zero family is a terminal object. -/
def isTerminalZeroObj (M : Type w) : IsTerminal (zeroObj.{w, v} M) :=
  IsTerminal.ofUniqueHom (fun X => show X ⟶ zeroObj M from fun _ => 0) fun _ _ =>
    funext fun _ => LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _

/-- The degreewise product of two families. -/
def prodObj (X Y : VecFamily.{w, v} M) : VecFamily.{w, v} M :=
  ⟨fun a => X.space a × Y.space a, fun _ => inferInstance, fun _ => inferInstance, fun a => by
      have : FiniteDimensional ℂ (X.space a) := X.2.2.2.1 a
      have : FiniteDimensional ℂ (Y.space a) := Y.2.2.2.1 a
      exact inferInstanceAs (FiniteDimensional ℂ (X.space a × Y.space a)),
    (X.2.2.2.2.union Y.2.2.2.2).subset fun a (ha : Nontrivial (X.space a × Y.space a)) => by
      by_contra h
      rw [Set.mem_union, not_or] at h
      have h1 : Subsingleton (X.space a) := not_nontrivial_iff_subsingleton.mp h.1
      have h2 : Subsingleton (Y.space a) := not_nontrivial_iff_subsingleton.mp h.2
      exact not_subsingleton (X.space a × Y.space a) inferInstance⟩

/-- The first projection of the degreewise product. -/
def fst (X Y : VecFamily.{w, v} M) : prodObj X Y ⟶ X :=
  fun a => LinearMap.fst ℂ (X.space a) (Y.space a)

/-- The second projection of the degreewise product. -/
def snd (X Y : VecFamily.{w, v} M) : prodObj X Y ⟶ Y :=
  fun a => LinearMap.snd ℂ (X.space a) (Y.space a)

/-- The morphism into the degreewise product with given components. -/
def lift {Z X Y : VecFamily.{w, v} M} (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ prodObj X Y :=
  fun a => LinearMap.prod (f a) (g a)

/-- The degreewise product is a product in `Vec_M`. -/
def isLimitProdObj (X Y : VecFamily.{w, v} M) : IsLimit (BinaryFan.mk (fst X Y) (snd X Y)) :=
  BinaryFan.isLimitMk (fun s => lift s.fst s.snd)
    (fun _ => funext fun _ => LinearMap.ext fun _ => rfl)
    (fun _ => funext fun _ => LinearMap.ext fun _ => rfl)
    (fun s _ h1 h2 => funext fun a => LinearMap.ext fun x => Prod.ext
      (congrArg (fun t : s.pt ⟶ X => t a x) h1)
      (congrArg (fun t : s.pt ⟶ Y => t a x) h2))

/-- The direct-sum tensor structure on `Vec_M`: the cartesian monoidal structure given by the
degreewise products, with unit the zero family. -/
@[instance_reducible]
def cartesian (M : Type w) : CartesianMonoidalCategory (VecFamily.{w, v} M) :=
  .ofChosenFiniteProducts ⟨_, isTerminalZeroObj M⟩ fun X Y => ⟨_, isLimitProdObj X Y⟩

/-- In a cartesian monoidal category with additive hom-sets, `0 ⊗ 𝟙 B = 0` forces `𝟙 B = 0`. -/
theorem id_eq_zero_of_zero_tensorHom_id {C : Type*} [Category C] [Preadditive C]
    [CartesianMonoidalCategory C] {A B : C} (h : (0 : A ⟶ A) ⊗ₘ 𝟙 B = 0) : 𝟙 B = 0 := by
  have h1 : CartesianMonoidalCategory.lift (0 : B ⟶ A) (𝟙 B) ≫ ((0 : A ⟶ A) ⊗ₘ 𝟙 B) ≫
      CartesianMonoidalCategory.snd A B = 𝟙 B := by simp
  rw [← h1, h, zero_comp, comp_zero]

/-- The object of `Vec_M` that is one-dimensional in degree `a` and zero elsewhere: its
component in degree `b` is the space of functions from the proofs of `b = a` to `ℂ`. -/
def line (a : M) : VecFamily.{w, 0} M :=
  ⟨fun b => PLift (b = a) → ℂ, fun _ => inferInstance, fun _ => inferInstance,
    fun b => inferInstanceAs (FiniteDimensional ℂ (PLift (b = a) → ℂ)),
    (Set.finite_singleton a).subset fun b (hb : Nontrivial (PLift (b = a) → ℂ)) => by
      by_contra h
      have : IsEmpty (PLift (b = a)) := ⟨fun x => h x.down⟩
      exact not_subsingleton (PLift (b = a) → ℂ) inferInstance⟩

/-- The component of `line a` in a degree other than `a` is zero. -/
theorem subsingleton_line_space {a b : M} (h : b ≠ a) : Subsingleton ((line a).space b) :=
  have : IsEmpty (PLift (b = a)) := ⟨fun x => h x.down⟩
  inferInstanceAs (Subsingleton (PLift (b = a) → ℂ))

/-- The component of `line a` in degree `a` is `ℂ`. -/
def lineSelfEquiv (a : M) : (line a).space a ≃ₗ[ℂ] ℂ :=
  letI : Unique (PLift (a = a)) := ⟨⟨⟨rfl⟩⟩, fun _ => rfl⟩
  LinearEquiv.funUnique (PLift (a = a)) ℂ ℂ

/-- The object `line a` is not a zero object: its identity is not zero. -/
theorem id_line_ne_zero (a : M) : 𝟙 (line a) ≠ 0 := by
  intro h
  have h1 := congrArg (fun t : line a ⟶ line a => t a (fun _ => (1 : ℂ)) ⟨rfl⟩) h
  exact one_ne_zero h1

/-- The dimensions of the components of `line a`: one in degree `a`, zero elsewhere. -/
theorem finrank_line_space (a b : M) [Decidable (b = a)] :
    Module.finrank ℂ ((line a).space b) = if b = a then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [(lineSelfEquiv b).finrank_eq, Module.finrank_self]
  · have := subsingleton_line_space h
    exact Module.finrank_zero_of_subsingleton

end CategoryTheory.GradedVecCartesian
