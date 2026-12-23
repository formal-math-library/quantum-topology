import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Graded modules

The category of modules over a commutative ring with a grading by the integers, and its forgetful
functor to modules. The maps preserve the degree.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace ComplementaryLemmas.GradedModules

/-- A family of submodules that spans a module is a grading of it as soon as there is, for each
degree, a linear map that is the identity on the submodule of this degree and zero on the others. -/
theorem isInternal_of_projections {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {p : ℤ → Submodule R V} (π : ℤ → V →ₗ[R] V) (h₁ : ∀ n, ∀ v ∈ p n, π n v = v)
    (h₀ : ∀ m n, m ≠ n → ∀ v ∈ p m, π n v = 0) (h : ⨆ n, p n = ⊤) : DirectSum.IsInternal p := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) h
  rw [Submodule.disjoint_def]
  intro v hv hv'
  have hle : ⨆ (m) (_ : m ≠ n), p m ≤ LinearMap.ker (π n) :=
    iSup₂_le fun m hm w hw => h₀ m n hm w hw
  exact (h₁ n v hv).symm.trans (hle hv')

/-- A graded module over `R`: a module that is the direct sum of the submodules of its elements
of degree `n`, for the integers `n`. -/
structure GradedMod (R : Type u) [CommRing R] where
  /-- The module. -/
  carrier : ModuleCat.{u} R
  /-- The submodule of the elements of degree `n`. -/
  piece (n : ℤ) : Submodule R carrier
  /-- The module is the direct sum of these submodules. -/
  isInternal : DirectSum.IsInternal piece

namespace GradedMod

variable {R : Type u} [CommRing R] (X Y Z : GradedMod R)

/-- The linear map on a graded module with given values on the elements of each degree. -/
def desc {M : Type*} [AddCommGroup M] [Module R M] (f : ∀ n, X.piece n →ₗ[R] M) :
    X.carrier →ₗ[R] M :=
  DirectSum.toModule R ℤ M f ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap X.piece) X.isInternal).symm

variable {X} in
/-- The map `desc f` has the given values. -/
theorem desc_of_mem {M : Type*} [AddCommGroup M] [Module R M] (f : ∀ n, X.piece n →ₗ[R] M) {n : ℤ}
    {v : X.carrier} (hv : v ∈ X.piece n) : X.desc f v = f n ⟨v, hv⟩ := by
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap X.piece) X.isInternal).symm v =
      DirectSum.lof R ℤ (fun i => X.piece i) n ⟨v, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_lof X.piece n ⟨v, hv⟩).symm
  rw [desc, LinearMap.comp_apply, LinearEquiv.coe_coe, h, DirectSum.toModule_lof]

variable {X} in
/-- Two linear maps on a graded module agree as soon as they agree on homogeneous elements. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module R M] {f g : X.carrier →ₗ[R] M}
    (h : ∀ n, ∀ v ∈ X.piece n, f v = g v) : f = g := by
  have hle : ⨆ n, X.piece n ≤ LinearMap.eqLocus f g := iSup_le fun n v hv => h n v hv
  rw [X.isInternal.submodule_iSup_eq_top] at hle
  exact LinearMap.ext fun v => hle Submodule.mem_top

/-- The projection of a graded module onto the elements of degree `n`. -/
def proj (n : ℤ) : X.carrier →ₗ[R] X.carrier :=
  X.desc fun m => if m = n then (X.piece m).subtype else 0

variable {X} in
/-- The projection onto the elements of degree `n` fixes them. -/
theorem proj_of_mem {n : ℤ} {v : X.carrier} (hv : v ∈ X.piece n) : X.proj n v = v := by
  rw [proj, desc_of_mem _ hv, if_pos rfl, Submodule.subtype_apply]

variable {X} in
/-- The projection onto the elements of degree `n` is zero on those of another degree. -/
theorem proj_of_mem_of_ne {m n : ℤ} (h : m ≠ n) {v : X.carrier} (hv : v ∈ X.piece m) :
    X.proj n v = 0 := by
  rw [proj, desc_of_mem _ hv, if_neg h, LinearMap.zero_apply]

variable {X} in
/-- An element that has two degrees is zero. -/
theorem eq_zero_of_mem_of_mem {m n : ℤ} (h : m ≠ n) {v : X.carrier} (hm : v ∈ X.piece m)
    (hn : v ∈ X.piece n) : v = 0 :=
  (proj_of_mem hn).symm.trans (proj_of_mem_of_ne h hm)

/-- A map of graded modules: a linear map that preserves the degree. -/
@[ext]
structure Hom where
  /-- The linear map. -/
  toHom : X.carrier ⟶ Y.carrier
  /-- It preserves the degree. -/
  mem (n : ℤ) (v : X.carrier) (hv : v ∈ X.piece n) : toHom v ∈ Y.piece n

instance : Category (GradedMod R) where
  Hom := Hom
  id X := ⟨𝟙 _, fun _ _ hv => hv⟩
  comp f g := ⟨f.toHom ≫ g.toHom, fun n _ hv => g.mem n _ (f.mem n _ hv)⟩

variable {X Y Z}

/-- Two maps of graded modules are equal when their linear maps are. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.toHom = g.toHom) : f = g := Hom.ext h

/-- The linear map of an identity is the identity. -/
@[simp]
theorem id_toHom : (𝟙 X : X ⟶ X).toHom = 𝟙 X.carrier := rfl

/-- The linear map of a composite is the composite of the linear maps. -/
@[simp, reassoc]
theorem comp_toHom (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).toHom = f.toHom ≫ g.toHom := rfl

/-- The functor that forgets the grading. -/
@[simps]
def forget (R : Type u) [CommRing R] : GradedMod R ⥤ ModuleCat.{u} R where
  obj X := X.carrier
  map f := f.toHom

instance : (forget R).Faithful where
  map_injective h := hom_ext h

/-- An isomorphism of modules that preserves the degree in both directions. -/
@[simps]
def isoMk (e : X.carrier ≅ Y.carrier) (h : ∀ n, ∀ v ∈ X.piece n, e.hom v ∈ Y.piece n)
    (h' : ∀ n, ∀ v ∈ Y.piece n, e.inv v ∈ X.piece n) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, h'⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

instance : Zero (X ⟶ Y) := ⟨⟨0, fun n _ _ => (Y.piece n).zero_mem⟩⟩

instance : Add (X ⟶ Y) :=
  ⟨fun f g => ⟨f.toHom + g.toHom, fun n v hv => (Y.piece n).add_mem (f.mem n v hv) (g.mem n v hv)⟩⟩

instance : Neg (X ⟶ Y) := ⟨fun f => ⟨-f.toHom, fun n v hv => (Y.piece n).neg_mem (f.mem n v hv)⟩⟩

instance : Sub (X ⟶ Y) :=
  ⟨fun f g => ⟨f.toHom - g.toHom, fun n v hv => (Y.piece n).sub_mem (f.mem n v hv) (g.mem n v hv)⟩⟩

instance : SMul ℕ (X ⟶ Y) :=
  ⟨fun k f => ⟨k • f.toHom, fun n v hv => (Y.piece n).nsmul_mem (f.mem n v hv) k⟩⟩

instance : SMul ℤ (X ⟶ Y) :=
  ⟨fun k f => ⟨k • f.toHom, fun n v hv => zsmul_mem (f.mem n v hv) k⟩⟩

instance : AddCommGroup (X ⟶ Y) :=
  Function.Injective.addCommGroup Hom.toHom (fun _ _ h => hom_ext h) rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Preadditive (GradedMod R) where
  add_comp _ _ _ f g h := hom_ext (Preadditive.add_comp _ _ _ f.toHom g.toHom h.toHom)
  comp_add _ _ _ f g h := hom_ext (Preadditive.comp_add _ _ _ f.toHom g.toHom h.toHom)

instance : (forget R).Additive where

/-- The graded module with the module `M` in degree `k` and zero in all other degrees. -/
@[simps carrier]
def single (k : ℤ) (M : ModuleCat.{u} R) : GradedMod R where
  carrier := M
  piece n := if n = k then ⊤ else ⊥
  isInternal := by
    refine isInternal_of_projections (fun n => if n = k then LinearMap.id else 0) (fun n v hv => ?_)
      (fun m n h v hv => ?_)
      (eq_top_iff.2 (le_iSup_of_le k (if_pos (c := k = k) rfl).ge))
    · split_ifs at hv ⊢ with h
      · rfl
      · exact ((Submodule.mem_bot R).1 hv).symm
    · split_ifs at hv ⊢ with h₁ h₂
      · exact absurd (h₂.trans h₁.symm) h
      · exact (Submodule.mem_bot R).1 hv
      · rfl
      · rfl

/-- The elements of `single k M` of degree `n` are all elements if `n = k`, and only zero if not. -/
theorem mem_single {k n : ℤ} {M : ModuleCat.{u} R} {v : M} :
    v ∈ (single k M).piece n ↔ n = k ∨ v = 0 := by
  change v ∈ (if n = k then ⊤ else ⊥ : Submodule R M) ↔ _
  split_ifs with h <;> simp [h]

end GradedMod

end ComplementaryLemmas.GradedModules

end
