import Canon.ClassicalLanglands.AssociatedBundlePullback
import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedPairing
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The associated bundle of a trivial representation

If a representation `V` is trivial and invariant functions on `P` come from the base, the
associated bundle of `V` is the sum of copies of the structure sheaf indexed by a basis of `V`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct Opposite AlgebraicGeometry

namespace ClassicalLanglands.SquareRoot

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
variable {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)
variable {V : FDComod.{u, u} k H} (htriv : ∀ v : V, V.coact v = v ⊗ₜ[k] (1 : H))

include htriv in
lemma evalCoact_trivial (U : Y.Opens) (v : V) :
    evalCoact f π V U v = (1 : productSections (H := H) f π U) ⊗ₜ v := by
  simp [evalCoact_eq, htriv]

include htriv in
lemma one_tmul_mem (U : Y.Opens) (v : V) :
    (1 : totalSections f π U) ⊗ₜ[k] v ∈ equivariantSections f π α hα V U := by
  change constTwist f π V U _ = actTwist f π α hα V U _
  simp [constTwist, evalCoact_trivial f π htriv]

/-- The constant section with value `v`. -/
def constSection (U : Y.Opens) (v : V) : equivariantSections f π α hα V U :=
  ⟨1 ⊗ₜ v, one_tmul_mem f π α hα htriv U v⟩

lemma equivariantRes_constSection {U U' : Y.Opens} (h : U' ≤ U) (v : V) :
    equivariantRes f π α hα V h (constSection f π α hα htriv U v) =
      constSection f π α hα htriv U' v :=
  Subtype.ext ((LinearMap.rTensor_tmul _ _ _ _).trans
    (congrArg (· ⊗ₜ[k] v) (map_one (totalRes f π h))))

/-- The constant sections at a spanning family span. -/
theorem span_constSection {ι : Type*} (U : Y.Opens) (b : Module.Basis ι k V) :
    Submodule.span (totalSections f π U)
      (Set.range fun i => (constSection f π α hα htriv U (b i)).1) = ⊤ := by
  have h : (fun i => (constSection f π α hα htriv U (b i)).1) =
      (b.baseChange (totalSections f π U) : ι → _) := funext fun i => by
    simp [constSection]
  rw [h, Module.Basis.span_eq]

/-- The map `O → V_P` of the constant section with value `v`. -/
def constHom (v : V) : Scheme.Modules.structureModule Y ⟶ associatedBundle f π α hα V :=
  ⟨{ app := fun U => ModuleCat.ofHom (X := (Scheme.Modules.structureModule Y).val.obj U)
      (Y := (associatedBundle f π α hα V).val.obj U)
      (LinearMap.toSpanSingleton Γ(Y, U.unop) (equivariantSections f π α hα V U.unop)
        (constSection f π α hα htriv U.unop v))
     naturality := fun {U U'} i => ModuleCat.hom_ext <| LinearMap.ext fun r : Γ(Y, U.unop) => by
      refine Eq.trans ?_ ((associatedBundle f π α hα V).val.map_smul i r
        (constSection f π α hα htriv U.unop v)).symm
      exact congrArg (fun z : equivariantSections f π α hα V U'.unop =>
        ((Y.presheaf.map i).hom r) • z)
          (equivariantRes_constSection f π α hα htriv i.unop.le v).symm }⟩

variable (φ : V →ₗ[k] k)

/-- A coordinate of a section, as a function on `P`. -/
def coordTotal (A : Type u) [CommRing A] [Algebra k A] : A ⊗[k] V →ₗ[A] A :=
  ((Algebra.linearMap k A).comp φ).liftBaseChange A

include htriv in
lemma coordTotal_actTwist (U : Y.Opens) (s : totalSections f π U ⊗[k] V) :
    coordTotal φ (productSections (H := H) f π U) (actTwist f π α hα V U s) =
      actMap f π α hα U (coordTotal φ (totalSections f π U) s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [coordTotal, evalCoact_trivial f π htriv]
  | add x y hx hy => simp only [map_add, hx, hy]

lemma coordTotal_rTensor {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A']
    [Algebra k A'] (ψ : A →ₐ[k] A') (s : A ⊗[k] V) :
    coordTotal φ A' (ψ.toLinearMap.rTensor V s) = ψ (coordTotal φ A s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [coordTotal]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (hfix : ∀ (U : Y.Opens) (a : totalSections f π U),
  projMap (H := H) f π U a = actMap f π α hα U a → ∃! r : Γ(Y, U), toTotal f π U r = a)

include htriv hfix in
lemma exists_coord (U : Y.Opens) (s : equivariantSections f π α hα V U) :
    ∃ r : Γ(Y, U), toTotal f π U r = coordTotal φ (totalSections f π U) s.1 := by
  refine (hfix U _ ?_).exists
  rw [← coordTotal_rTensor φ, ← coordTotal_actTwist f π α hα htriv φ]
  exact congrArg _ s.2

/-- A coordinate of a section, as a function on the base. -/
def coordSection (U : Y.Opens) : equivariantSections f π α hα V U →ₗ[Γ(Y, U)] Γ(Y, U) where
  toFun s := (exists_coord f π α hα htriv φ hfix U s).choose
  map_add' s t := app_injective f π α hα hfix U <| by
    simp only [map_add, (exists_coord f π α hα htriv φ hfix U _).choose_spec]
    exact map_add (coordTotal φ (totalSections f π U)) s.1 t.1
  map_smul' r s := app_injective f π α hα hfix U <| by
    simp only [RingHom.id_apply, smul_eq_mul, map_mul,
      (exists_coord f π α hα htriv φ hfix U _).choose_spec]
    exact (coordTotal φ (totalSections f π U)).map_smul (toTotal f π U r) s.1

lemma app_coordSection (U : Y.Opens) (s : equivariantSections f π α hα V U) :
    toTotal f π U (coordSection f π α hα htriv φ hfix U s) =
      coordTotal φ (totalSections f π U) s.1 :=
  (exists_coord f π α hα htriv φ hfix U s).choose_spec

/-- The map `V_P → O` of a linear form on a trivial representation. -/
def coordHom : associatedBundle f π α hα V ⟶ Scheme.Modules.structureModule Y :=
  ⟨{ app := fun U => ModuleCat.ofHom (X := (associatedBundle f π α hα V).val.obj U)
      (Y := (Scheme.Modules.structureModule Y).val.obj U)
      (coordSection f π α hα htriv φ hfix U.unop)
     naturality := fun {U U'} i => ModuleCat.hom_ext <| LinearMap.ext
      fun s : equivariantSections f π α hα V U.unop => by
        refine app_injective f π α hα hfix U'.unop ?_
        refine (app_coordSection f π α hα htriv φ hfix U'.unop _).trans ?_
        refine (coordTotal_rTensor φ (totalRes f π i.unop.le) s.1).trans ?_
        rw [← app_coordSection f π α hα htriv φ hfix U.unop s]
        exact totalRes_toTotal f π i.unop.le _ }⟩

lemma app_sum_apply {M N : Y.Modules} {ι : Type*} (t : Finset ι) (ψ : ι → (M ⟶ N)) (U : Y.Opens)
    (s : Γ(M, U)) : (∑ i ∈ t, ψ i).app U s = ∑ i ∈ t, (ψ i).app U s := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- The bundle of a trivial representation is a sum of copies of the structure sheaf. -/
def trivialIso {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k V) :
    (⨁ fun _ : ι => Scheme.Modules.structureModule Y) ≅ associatedBundle f π α hα V where
  hom := biproduct.desc fun i => constHom f π α hα htriv (b i)
  inv := biproduct.lift fun i => coordHom f π α hα htriv (b.coord i) hfix
  hom_inv_id := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id,
      biproduct.ι_π]
    refine Scheme.Modules.hom_ext _ _ fun U => AddCommGrpCat.ext fun r => ?_
    refine app_injective f π α hα hfix U ?_
    refine (app_coordSection f π α hα htriv _ hfix U _).trans ?_
    refine ((coordTotal (b.coord j) (totalSections f π U)).map_smul (toTotal f π U r)
      ((1 : totalSections f π U) ⊗ₜ b i)).trans ?_
    by_cases hij : i = j
    · subst hij
      simp [coordTotal]
    · simp [coordTotal, hij]
      exact (map_zero (toTotal f π U)).symm
  inv_hom_id := by
    rw [biproduct.lift_desc]
    refine Scheme.Modules.hom_ext _ _ fun U => AddCommGrpCat.ext fun s => ?_
    have h : ∀ x : totalSections f π U ⊗[k] V,
        ∑ i, coordTotal (b.coord i) (totalSections f π U) x • ((1 : totalSections f π U) ⊗ₜ b i) =
          x := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_smul, Finset.sum_add_distrib, hx, hy]
      | tmul a v =>
        conv_rhs => rw [← b.sum_repr v, tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hc : coordTotal (b.coord i) (totalSections f π U) (a ⊗ₜ v) = b.repr v i • a := by
          simp [coordTotal, Algebra.smul_def, mul_comm]
        rw [hc, TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul]
    refine (app_sum_apply _ _ U s).trans ?_
    refine Subtype.ext ((coe_sum_smul f π α hα U
      (fun i => coordSection f π α hα htriv (b.coord i) hfix U s)
      (fun i => constSection f π α hα htriv U (b i))).trans (Eq.trans ?_ (h _)))
    exact Finset.sum_congr rfl fun i _ => congrArg (· • _)
      (app_coordSection f π α hα htriv (b.coord i) hfix U s)

variable {Y₁ P₁ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k)) (π₁ : P₁ ⟶ Y₁)
  (α₁ : pullback (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P₁)
  (hα₁ : α₁ ≫ π₁ = pullback.fst _ _ ≫ π₁)
  (g : Y₁ ⟶ Y) (hg : g ≫ f = f₁) (q : P₁ ⟶ P) (hq : q ≫ π = π₁ ≫ g)
  (hequiv : α₁ ≫ q = productMap f f₁ π π₁ g hg q hq ≫ α)

/-- Constant sections pull back to constant sections. -/
theorem constHom_comparison (v : V) :
    (Scheme.Modules.pullback g).map (constHom f π α hα htriv v) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
          (associatedBundlePullback f f₁ π π₁ α hα α₁ hα₁ g hg q hq hequiv V) =
      Scheme.Modules.unitPullback g ≫ constHom f₁ π₁ α₁ hα₁ htriv v := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right]
  refine Scheme.Modules.hom_ext _ _ fun U => AddCommGrpCat.ext fun r => ?_
  refine Subtype.ext ?_
  change (totalPullback f f₁ π π₁ g hg q hq U).toLinearMap.rTensor V
      (toTotal f π U r • (1 : totalSections f π U) ⊗ₜ v) = _
  rw [totalPullback_smul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  have h : ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (Scheme.Modules.unitPullback g)).app U r = (g.app U).hom r :=
    congrArg (fun φ : Scheme.Modules.structureModule Y ⟶ _ => φ.app U r)
      (Equiv.apply_symm_apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _) _)
  refine Eq.trans ?_ (congrArg (fun z : Γ(Y₁, g ⁻¹ᵁ U) =>
    toTotal f₁ π₁ (g ⁻¹ᵁ U) z • (1 : totalSections f₁ π₁ (g ⁻¹ᵁ U)) ⊗ₜ v) h.symm)
  exact congrArg (· • (1 : totalSections f₁ π₁ (g ⁻¹ᵁ U)) ⊗ₜ v)
    (totalPullback_app f f₁ π π₁ g hg q hq U r)

end ClassicalLanglands.SquareRoot
