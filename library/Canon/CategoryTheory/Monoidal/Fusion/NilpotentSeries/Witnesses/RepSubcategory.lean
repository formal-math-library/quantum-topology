import Canon.Lemmas.Checks.RepNilpotent.CentralKernel
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Tensor subcategories of the representations of a finite group

Let `P` be a class of finite-dimensional representations of a finite group `G` over any field that
contains the unit representation and is closed under subrepresentations, quotients, direct sums and
tensor products. Then `P` consists of the representations on which its common kernel acts trivially.

The functions `g ↦ φ (g v)`, for a vector `v` and a linear form `φ` on a representation in `P`, form
an algebra of functions on `G`, which is itself a representation in `P`. Every representation on
which the common kernel acts trivially embeds into a direct sum of copies of this one.

* `Supplements.NilpotentSeries.coefficientAlgebra`: the algebra.
* `Supplements.NilpotentSeries.prop_of_forall_ρ_eq_id`: the result.
-/

open CategoryTheory MonoidalCategory TensorCat Limits Checks.RepNilpotent

namespace Supplements.NilpotentSeries

universe u

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k G : Type u} [Field k] [Group G]

/-- The functions `g ↦ φ (g v)` for a vector `v` and a linear form `φ` on a representation in `P`
form an algebra. -/
def coefficientAlgebra (P : ObjectProperty (FDRep k G)) [P.IsMonoidal]
    [P.IsClosedUnderFiniteProducts] : Subalgebra k (G → k) where
  carrier := {f | ∃ V : FDRep k G, P V ∧ ∃ (φ : V →ₗ[k] k) (v : V), f = fun g => φ (V.ρ g v)}
  add_mem' := by
    rintro _ _ ⟨V, hV, φ, v, rfl⟩ ⟨W, hW, ψ, w, rfl⟩
    refine ⟨V ⊞ W, P.prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit V W) hV hW,
      φ ∘ₗ fdRepLin biprod.fst + ψ ∘ₗ fdRepLin biprod.snd,
      fdRepLin biprod.inl v + fdRepLin biprod.inr w, funext fun g => ?_⟩
    have h₁ : ∀ x, fdRepLin (biprod.fst : V ⊞ W ⟶ V) (fdRepLin biprod.inl x) = x := fun x =>
      congrArg (fun f => fdRepLin f x) (biprod.inl_fst : biprod.inl ≫ biprod.fst = 𝟙 V)
    have h₂ : ∀ x, fdRepLin (biprod.fst : V ⊞ W ⟶ V) (fdRepLin biprod.inr x) = 0 := fun x =>
      congrArg (fun f => fdRepLin f x) (biprod.inr_fst : biprod.inr ≫ biprod.fst = (0 : W ⟶ V))
    have h₃ : ∀ x, fdRepLin (biprod.snd : V ⊞ W ⟶ W) (fdRepLin biprod.inl x) = 0 := fun x =>
      congrArg (fun f => fdRepLin f x) (biprod.inl_snd : biprod.inl ≫ biprod.snd = (0 : V ⟶ W))
    have h₄ : ∀ x, fdRepLin (biprod.snd : V ⊞ W ⟶ W) (fdRepLin biprod.inr x) = x := fun x =>
      congrArg (fun f => fdRepLin f x) (biprod.inr_snd : biprod.inr ≫ biprod.snd = 𝟙 W)
    simp [← fdRepLin_ρ, h₁, h₂, h₃, h₄]
  mul_mem' := by
    rintro _ _ ⟨V, hV, φ, v, rfl⟩ ⟨W, hW, ψ, w, rfl⟩
    exact ⟨V ⊗ W, P.prop_tensor hV hW, LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ,
      v ⊗ₜ[k] w, rfl⟩
  algebraMap_mem' c := ⟨𝟙_ (FDRep k G), P.prop_unit, LinearMap.id, c, rfl⟩

/-- A morphism of representations whose linear map is injective is a monomorphism. -/
theorem mono_of_injective {V W : FDRep k G} (f : V ⟶ W) (h : Function.Injective (fdRepLin f)) :
    Mono f :=
  ⟨fun _ _ e => fdRepLin_injective (LinearMap.ext fun x => h (congrArg (fun t => fdRepLin t x) e))⟩

/-- A morphism of representations whose linear map is surjective is an epimorphism. -/
theorem epi_of_surjective {V W : FDRep k G} (f : V ⟶ W) (h : Function.Surjective (fdRepLin f)) :
    Epi f :=
  ⟨fun _ _ e => fdRepLin_injective (LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := h x
    exact congrArg (fun t => fdRepLin t y) e)⟩

variable [Finite G] (P : ObjectProperty (FDRep k G)) [P.IsMonoidal] [P.IsClosedUnderFiniteProducts]

/-- The coefficient functions of the representations in `P`, on which the group acts by right
translation. -/
noncomputable def coefficientRep : FDRep k G :=
  FDRep.of (V := coefficientAlgebra P)
    { toFun := fun h =>
        { toFun := fun f => ⟨fun g => (f : G → k) (g * h), by
            obtain ⟨V, hV, φ, v, hf⟩ := f.2
            refine ⟨V, hV, φ, V.ρ h v, funext fun g => ?_⟩
            rw [hf, ← Module.End.mul_apply, ← map_mul]⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by ext; simp
      map_mul' := fun g h => by ext; simp [mul_assoc] }

variable {P}

/-- A linear form `φ` on a representation `V` all of whose coefficient functions lie in the algebra
gives a morphism `v ↦ (g ↦ φ (g v))`. -/
noncomputable def toCoefficientRep {V : FDRep k G} (φ : V →ₗ[k] k)
    (h : ∀ v, (fun g => φ (V.ρ g v)) ∈ coefficientAlgebra P) : V ⟶ coefficientRep P where
  hom := fgModuleCatHomOfLinearMap (W := FGModuleCat.of k (coefficientAlgebra P))
    { toFun := fun v => ⟨fun g => φ (V.ρ g v), h v⟩
      map_add' := fun v w => Subtype.ext (funext fun g => by
        change φ (V.ρ g (v + w)) = φ (V.ρ g v) + φ (V.ρ g w)
        rw [map_add, map_add])
      map_smul' := fun c v => Subtype.ext (funext fun g => by
        change φ (V.ρ g (c • v)) = c • φ (V.ρ g v)
        rw [map_smul, map_smul]) }
  comm g := FGModuleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext <| funext fun h => by
    change φ (V.ρ h (V.ρ g v)) = φ (V.ρ (h * g) v)
    rw [map_mul]
    rfl

variable [P.IsClosedUnderQuotients]

/-- The coefficient functions of the representations in `P` form a representation in `P`. -/
theorem prop_coefficientRep : P (coefficientRep P) := by
  let b := Module.finBasis k (coefficientAlgebra P)
  choose V hV φ v hv using fun i => (b i).2
  let f : ∀ i, V i ⟶ coefficientRep P := fun i =>
    toCoefficientRep (φ i) fun w => ⟨V i, hV i, φ i, w, rfl⟩
  have : Epi (biproduct.desc f) := epi_of_surjective _ fun x => by
    refine ⟨∑ i, b.repr x i • fdRepLin (biproduct.ι V i) (v i), ?_⟩
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (b.sum_repr x)
    rw [map_smul]
    refine congrArg _ ?_
    rw [← LinearMap.comp_apply, ← fdRepLin_comp, biproduct.ι_desc]
    exact Subtype.ext (hv i).symm
  exact P.prop_of_epi (biproduct.desc f)
    (P.prop_of_isLimit_fan (biproduct.isLimit V) hV)

variable [P.IsClosedUnderSubobjects]

/-- A tensor subcategory of the representations of a finite group contains every representation on
which its common kernel acts trivially. No assumption is made on the field. -/
theorem prop_of_forall_ρ_eq_id {V : FDRep k G}
    (hV : ∀ g : G, (∀ W : FDRep k G, P W → Action.ρ W g = 𝟙 W.V) → Action.ρ V g = 𝟙 V.V) :
    P V := by
  have hmem : ∀ (φ : V →ₗ[k] k) (v : V), (fun g => φ (V.ρ g v)) ∈ coefficientAlgebra P := by
    refine fun φ v => mem_subalgebra _ _ fun g h hgh => ?_
    have h₁ : V.ρ (g⁻¹ * h) = 1 := congrArg (fun f => f.hom.hom) (hV _ fun W hW => by
      have hW' : W.ρ h = W.ρ g := LinearMap.ext fun w => eq_of_forall_dual k fun ψ =>
        (hgh _ ⟨W, hW, ψ, w, rfl⟩).symm
      have hW'' : W.ρ (g⁻¹ * h) = 1 := by
        rw [map_mul, hW', ← map_mul, inv_mul_cancel, map_one]
      exact FGModuleCat.hom_ext hW'')
    have h₂ : V.ρ g = V.ρ h := by
      rw [← mul_one (V.ρ g), ← h₁, ← map_mul, mul_inv_cancel_left]
    exact congrArg (fun l : V →ₗ[k] V => φ (l v)) h₂
  let b := Module.finBasis k V
  let c : ∀ i, V ⟶ coefficientRep P := fun i => toCoefficientRep (b.coord i) (hmem _)
  have : Mono (biproduct.lift c) := mono_of_injective _ fun x y hxy => by
    refine b.ext_elem fun i => ?_
    have h := congrArg (fun z => fdRepLin (biproduct.π (fun _ => coefficientRep P) i) z) hxy
    simp only [← LinearMap.comp_apply, ← fdRepLin_comp, biproduct.lift_π] at h
    have h' := congrFun (congrArg Subtype.val h) 1
    change b.coord i (V.ρ 1 x) = b.coord i (V.ρ 1 y) at h'
    rwa [map_one] at h'
  exact P.prop_of_mono (biproduct.lift c)
    (P.prop_of_isLimit_fan (biproduct.isLimit fun _ => coefficientRep P) fun _ =>
      prop_coefficientRep)

end Supplements.NilpotentSeries
