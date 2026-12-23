import Canon.ChainFactorization.DGModule
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Modules over the dg symmetric monoidal category with one object

The category has one object, the endomorphisms `ℚ` in degree zero and `ℚ ⊗ ℚ = ℚ`.  Here are its
identity functor, the regular module, and modules that fail to be field theories: the zero module,
the regular module with zero pairing, and a contractible complex.
-/

noncomputable section

namespace ChainFactorization

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct

/-- The category with one object and endomorphisms `ℚ`. -/
inductive OnePoint : Type
  /-- The object. -/
  | pt

namespace OnePoint

/-- `ℚ` placed in degree zero. -/
def deg (n : ℤ) : Submodule ℚ ℚ := if n = 0 then ⊤ else ⊥

lemma deg_zero : deg 0 = ⊤ := if_pos rfl

lemma deg_of_ne {n : ℤ} (h : n ≠ 0) : deg n = ⊥ := if_neg h

lemma mem_deg {n : ℤ} {x : ℚ} : x ∈ deg n ↔ n = 0 ∨ x = 0 := by
  rcases eq_or_ne n 0 with rfl | h
  · simp [deg_zero]
  · simp [deg_of_ne h, h]

lemma mul_mem {p q : ℤ} {f g : ℚ} (hf : f ∈ deg p) (hg : g ∈ deg q) : f * g ∈ deg (p + q) := by
  rcases mem_deg.1 hf with rfl | rfl
  · rcases mem_deg.1 hg with rfl | rfl <;> simp [mem_deg]
  · simp

lemma sign_smul {p : ℤ} {f : ℚ} (hf : f ∈ deg p) (q : ℤ) (y : ℚ) :
    (p * q).negOnePow • (f * y) = f * y := by
  rcases mem_deg.1 hf with rfl | rfl <;> simp

/-- The decomposition of `ℚ` into its graded pieces. -/
@[instance_reducible]
def decomposition : DirectSum.Decomposition deg :=
  DirectSum.Decomposition.ofLinearMap _
    (DirectSum.lof ℚ ℤ (fun n => deg n) 0 ∘ₗ
      LinearMap.id.codRestrict (deg 0) fun _ => by simp [deg_zero])
    (by ext; simp)
    (by
      refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun x => ?_
      obtain ⟨x, hx⟩ := x
      rcases mem_deg.1 hx with rfl | rfl
      · simp; rfl
      · have h0 : (⟨0, hx⟩ : deg i) = 0 := rfl
        rw [h0, map_zero, map_zero])

instance : Category.{0} OnePoint where
  Hom _ _ := ℚ
  id _ := (1 : ℚ)
  comp f g := (f * g : ℚ)
  id_comp f := one_mul (f : ℚ)
  comp_id f := mul_one (f : ℚ)
  assoc f g h := mul_assoc (f : ℚ) g h

instance : Preadditive OnePoint where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℚ)
  add_comp _ _ _ f f' g := (show ∀ a b c : ℚ, (a + b) * c = a * c + b * c from add_mul) f f' g
  comp_add _ _ _ f g g' := (show ∀ a b c : ℚ, a * (b + c) = a * b + a * c from mul_add) f g g'

instance : Linear ℚ OnePoint where
  homModule _ _ := inferInstanceAs (Module ℚ ℚ)
  smul_comp _ _ _ r f g :=
    (show ∀ r a b : ℚ, r • a * b = r • (a * b) from smul_mul_assoc) r f g
  comp_smul _ _ _ f r g :=
    (show ∀ r a b : ℚ, a * r • b = r • (a * b) from mul_smul_comm) r f g

instance : ChainDGCategory ℚ OnePoint where
  homDeg _ _ := deg
  decomposition _ _ := decomposition
  d _ _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  id_mem _ := mem_deg.2 (Or.inl rfl)
  comp_mem hf hg := mul_mem hf hg
  d_comp f g hg := by simp

/-- Multiplication of `ℚ`. -/
def mul : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun a b => a * b) add_mul smul_mul_assoc mul_add mul_smul_comm

instance : DGSymmetricMonoidalCategory ℚ OnePoint where
  tensorObj _ _ := .pt
  tensorHom := mul
  tensorHom_mem := fun hf hg => mul_mem hf hg
  d_tensorHom := by
    intro _ _ _ _ p f g _
    exact (show ∀ f g : ℚ, (0 : ℚ) = 0 * g + p.negOnePow • (f * 0) from fun f g => by simp) f g
  tensorHom_id _ _ := mul_one (1 : ℚ)
  tensorHom_comp := by
    intro _ _ _ _ _ _ p q f f' g g' hf _
    exact (show ∀ f g f' g' : ℚ, f ∈ deg p → f * g * (f' * g') =
      (p * q).negOnePow • (f * f' * (g * g')) from fun f g f' g' h => by
        rw [mul_assoc f f', sign_smul h]; ring) f g f' g' hf
  associator _ _ _ := Iso.refl _
  associator_mem _ _ _ := ⟨mem_deg.2 (Or.inl rfl), rfl⟩
  associator_naturality := by
    intro _ _ _ _ _ _ f g h
    exact (show ∀ f g h : ℚ, f * g * h * 1 = 1 * (f * (g * h)) from fun f g h => by ring) f g h
  braiding _ _ := Iso.refl _
  braiding_mem _ _ := ⟨mem_deg.2 (Or.inl rfl), rfl⟩
  braiding_naturality := by
    intro _ _ _ _ p q f g hf _
    exact (show ∀ f g : ℚ, f ∈ deg p → f * g * 1 = (p * q).negOnePow • (1 * (g * f)) from
      fun f g h => by rw [one_mul, mul_one, mul_comm g, sign_smul h]) f g hf
  pentagon _ _ _ _ := (by norm_num : (1 : ℚ) * 1 * (1 * (1 * 1)) = 1 * 1)
  hexagon _ _ _ := (by norm_num : (1 : ℚ) * (1 * 1) = 1 * 1 * (1 * (1 * 1)))
  symmetry _ _ := mul_one (1 : ℚ)

/-- The identity functor, with identity comparison maps. -/
def idFunctor : DGSymmetricMonoidalFunctor ℚ OnePoint OnePoint where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem h := h
  map_d _ := rfl
  μ _ _ := (1 : ℚ)
  μ_mem _ _ := ⟨mem_deg.2 (Or.inl rfl), rfl⟩
  μ_natural f g := (show ∀ a b : ℚ, a * b * 1 = 1 * (a * b) from fun a b => by ring) f g
  associativity _ _ _ := (show (1 : ℚ) * 1 * (1 * 1) = 1 * (1 * 1 * 1) by norm_num)
  symmetry _ _ := (show (1 : ℚ) * 1 = 1 * 1 from rfl)

/-- The identity functor is h-split. -/
theorem isHSplit_idFunctor : idFunctor.IsHSplit := fun X Y => by
  change IsIso ((Quotient.functor (zeroBoundaryRel OnePoint)).map _)
  have h : (⟨idFunctor.μ X Y, idFunctor.μ_mem X Y⟩ :
      (⟨tensorObj (idFunctor.obj X) (idFunctor.obj Y)⟩ : ZeroCycleCategory OnePoint) ⟶
        ⟨idFunctor.obj (tensorObj X Y)⟩) = 𝟙 (⟨tensorObj X Y⟩ : ZeroCycleCategory OnePoint) := rfl
  erw [h, CategoryTheory.Functor.map_id]
  infer_instance

/-- The regular module: `ℚ` with multiplication. -/
def regular : LeftModule.{0, 0, 0, 0} ℚ OnePoint where
  obj _ := ModuleCat.of ℚ ℚ
  deg _ := deg
  decomposition _ := decomposition
  d _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  act := mul
  act_mem := fun hf hm => by
    rw [add_comm]
    exact mul_mem hf hm
  d_act := by
    intro _ _ p f m _
    exact (show ∀ f g : ℚ, (0 : ℚ) = 0 * g + p.negOnePow • (f * 0) from fun f g => by simp) f m
  act_id m := one_mul (m : ℚ)
  act_comp f g m :=
    (show ∀ f g m : ℚ, f * g * m = g * (f * m) from fun f g m => by ring) f g m
  μ _ _ := TensorProduct.lift mul
  μ_mem := fun hm hm' => mul_mem hm hm'
  d_μ := by
    intro _ _ p m m' _
    simp only [TensorProduct.lift.tmul, LinearMap.zero_apply, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, map_zero, add_zero, smul_zero]
  μ_act := by
    intro _ _ _ _ p q f g m m' hm _
    exact (show ∀ f g m m' : ℚ, m ∈ deg p → f * m * (g * m') =
      (p * q).negOnePow • (f * g * (m * m')) from fun f g m m' h => by
        rw [show f * g * (m * m') = m * (f * g * m') by ring, sign_smul h]; ring) f g m m' hm
  μ_assoc m m' m'' :=
    (show ∀ a b c : ℚ, 1 * (a * b * c) = a * (b * c) from fun a b c => by ring) m m' m''
  μ_braiding := by
    intro _ _ p q m m' hm _
    exact (show ∀ a b : ℚ, a ∈ deg p → 1 * (a * b) = (p * q).negOnePow • (b * a) from
      fun a b h => by rw [one_mul, mul_comm b, sign_smul h]) m m' hm

/-- The module with all values zero. -/
def zero : LeftModule.{0, 0, 0, 0} ℚ OnePoint where
  obj _ := ModuleCat.of ℚ PUnit
  deg _ _ := ⊤
  decomposition _ :=
    { decompose' := fun _ => 0
      left_inv := fun _ => Subsingleton.elim (α := PUnit) _ _
      right_inv := fun x => DFinsupp.ext fun i =>
        Subsingleton.elim (α := (⊤ : Submodule ℚ PUnit)) _ _ }
  d _ := 0
  d_mem _ := trivial
  d_d _ := rfl
  act := 0
  act_mem _ _ := trivial
  d_act _ _ := Subsingleton.elim (α := PUnit) _ _
  act_id _ := Subsingleton.elim (α := PUnit) _ _
  act_comp _ _ _ := Subsingleton.elim (α := PUnit) _ _
  μ _ _ := 0
  μ_mem _ _ := trivial
  d_μ _ _ := Subsingleton.elim (α := PUnit) _ _
  μ_act := by
    intros
    exact Subsingleton.elim (α := PUnit) _ _
  μ_assoc _ _ _ := Subsingleton.elim (α := PUnit) _ _
  μ_braiding _ _ := Subsingleton.elim (α := PUnit) _ _

/-- The zero module is h-split. -/
theorem isHSplit_zero : IsHSplit zero := fun a a' => by
  refine ⟨LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _,
    fun x _ _ => ⟨0, ?_⟩, fun z _ => ⟨0, by simp, 0, Subsingleton.elim (α := PUnit) _ _⟩⟩
  have hs : Subsingleton (zero.obj a) := inferInstanceAs (Subsingleton PUnit)
  have : ∀ z : zero.obj a ⊗[ℚ] zero.obj a', z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul u v => rw [hs.elim u 0, TensorProduct.zero_tmul]
    | add u v hu hv => rw [hu, hv, add_zero]
  rw [this x, map_zero]

/-- The regular module with its pairing replaced by zero. -/
def zeroPairing : LeftModule.{0, 0, 0, 0} ℚ OnePoint :=
  { regular with
    μ := fun _ _ => 0
    μ_mem := fun _ _ => zero_mem _
    d_μ := fun _ _ => by simp
    μ_act := fun _ _ _ _ => by simp
    μ_assoc := fun _ _ _ => by simp
    μ_braiding := fun _ _ => by simp }

/-- A bijection between complexes without differential is a quasi-isomorphism. -/
theorem isHomologyIso_of_bijective {M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N]
    [Module ℚ N] {f : M →ₗ[ℚ] N} (h : Function.Bijective f) :
    IsHomologyIso (0 : M →ₗ[ℚ] M) (0 : N →ₗ[ℚ] N) f := by
  refine ⟨by simp, fun x _ hr => ?_, fun z _ => ?_⟩
  · obtain ⟨y, hy⟩ := hr
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact h.1 (by rw [map_zero, ← hy, LinearMap.zero_apply])
  · obtain ⟨x, rfl⟩ := h.2 z
    exact ⟨x, rfl, by simp⟩

/-- The regular module is h-split. -/
theorem isHSplit_regular : IsHSplit regular := fun a a' => by
  have hd : ∀ b, regular.d b = 0 := fun _ => rfl
  have h0 : tensorD regular.toComplexFamily regular.toComplexFamily a a' = 0 :=
    TensorProduct.ext' fun x y => by simp [tensorD, hd]
  rw [h0]
  refine isHomologyIso_of_bijective ?_
  change Function.Bijective (TensorProduct.lift mul)
  rw [show TensorProduct.lift mul = (TensorProduct.lid ℚ ℚ).toLinearMap from
    TensorProduct.ext' fun x y => by simp [mul]]
  exact (TensorProduct.lid ℚ ℚ).bijective

/-- The regular module is unital up to homology. -/
theorem isUnital_regular : HasUnitHomology regular OnePoint.pt := by
  refine ⟨(1 : ℚ), mem_deg.2 (Or.inl rfl), isHomologyIso_of_bijective ?_⟩
  change Function.Bijective (LinearMap.toSpanSingleton ℚ ℚ 1)
  exact ⟨fun x y h => by simpa using h, fun z => ⟨z, by simp⟩⟩

/-- The zero module is not unital up to homology. -/
theorem not_isUnital_zero : ¬ HasUnitHomology zero OnePoint.pt := by
  rintro ⟨x, -, hiso⟩
  obtain ⟨y, hy⟩ := hiso.2.1 (1 : ℚ) rfl ⟨0, Subsingleton.elim (α := PUnit) _ _⟩
  simp at hy

/-- The pairing zero is not h-split. -/
theorem not_isHSplit_zeroPairing : ¬ IsHSplit zeroPairing := fun h => by
  obtain ⟨x, -, y, hy⟩ := (h .pt .pt).2.2 (1 : ℚ) rfl
  have hy : (0 : ℚ) = (1 : ℚ) - 0 := hy
  norm_num at hy

/-- `ℚ × ℚ` in degrees zero and one. -/
def pairDeg (n : ℤ) : Submodule ℚ (ℚ × ℚ) := (deg n).prod (deg (n - 1))

/-- The decomposition of `ℚ × ℚ` into its graded pieces. -/
@[instance_reducible]
def pairDecomposition : DirectSum.Decomposition pairDeg :=
  DirectSum.Decomposition.ofLinearMap _
    (DirectSum.lof ℚ ℤ (fun n => pairDeg n) 0 ∘ₗ
        (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ).codRestrict (pairDeg 0)
          (fun _ => by simp [pairDeg, Submodule.mem_prod, mem_deg]) +
      DirectSum.lof ℚ ℤ (fun n => pairDeg n) 1 ∘ₗ
        (LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ).codRestrict (pairDeg 1)
          (fun _ => by simp [pairDeg, Submodule.mem_prod, mem_deg]))
    (by ext <;> simp [LinearMap.codRestrict])
    (by
      refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun z => ?_
      obtain ⟨⟨x, y⟩, hx, hy⟩ := z
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.add_apply]
      have hzero : ∀ {n : ℤ} (h : ((0, 0) : ℚ × ℚ) ∈ pairDeg n),
          (⟨(0, 0), h⟩ : pairDeg n) = 0 := fun _ => rfl
      rcases eq_or_ne i 0 with rfl | h0
      · obtain rfl : y = 0 := (mem_deg.1 hy).resolve_left (by norm_num)
        simp [LinearMap.codRestrict, hzero]
      · obtain rfl : x = 0 := (mem_deg.1 hx).resolve_left h0
        rcases eq_or_ne i 1 with rfl | h1
        · simp [LinearMap.codRestrict, hzero]
        · obtain rfl : y = 0 := (mem_deg.1 hy).resolve_left (by omega)
          rw [hzero ⟨hx, hy⟩]
          simp)

/-- The contractible complex `ℚ ⟶ ℚ` in degrees one and zero, with zero pairing. -/
def contractible : LeftModule.{0, 0, 0, 0} ℚ OnePoint where
  obj _ := ModuleCat.of ℚ (ℚ × ℚ)
  deg _ := pairDeg
  decomposition _ := pairDecomposition
  d _ := LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ
  d_mem := fun {_ p x} h => ⟨by
    rcases mem_deg.1 h.2 with h' | h'
    · exact mem_deg.2 (Or.inl h')
    · exact mem_deg.2 (Or.inr h'), zero_mem _⟩
  d_d x := by simp
  act := LinearMap.lsmul ℚ (ℚ × ℚ)
  act_mem := by
    intro _ _ p q φ x hφ hx
    obtain rfl | rfl := (mem_deg.1 hφ : p = 0 ∨ φ = (0 : ℚ))
    · rw [add_zero]; exact Submodule.smul_mem _ _ hx
    · show (0 : ℚ) • (x : ℚ × ℚ) ∈ pairDeg _
      rw [zero_smul]; exact zero_mem _
  d_act := by
    intro _ _ p φ x hφ
    refine (show ∀ (a : ℚ) (y : ℚ × ℚ), a ∈ deg p → ((a • y).2, (0 : ℚ)) =
      (0 : ℚ) • y + p.negOnePow • (a • ((y.2, 0) : ℚ × ℚ)) from fun a y h => ?_) φ x hφ
    rcases mem_deg.1 h with rfl | rfl <;> simp
  act_id x := one_smul ℚ (x : ℚ × ℚ)
  act_comp φ ψ x := (show ∀ (a b : ℚ) (y : ℚ × ℚ), (a * b) • y = b • (a • y) from
    fun a b y => by rw [smul_smul, mul_comm]) φ ψ x
  μ _ _ := 0
  μ_mem _ _ := zero_mem _
  d_μ _ _ := by simp
  μ_act _ := by
    intros
    simp
  μ_assoc _ _ _ := by simp
  μ_braiding _ _ := by simp

end OnePoint

end ChainFactorization
