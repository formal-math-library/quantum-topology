import Canon.Lemmas.ComplementaryLemmas.GaloisRepresentation.CountableClosure
import Canon.Lemmas.ComplementaryLemmas.LocalTrait.ContinuousRepresentation

/-!
# Continuous representations are closed under the operations of linear algebra

Let `k` be a topological field and `G` a topological group.  The finite-dimensional representations
of `G` over `k` that are continuous contain the unit and are closed under tensor products, duals,
products, subobjects and quotients.

## Main results

* `ComplementaryLemmas.ContinuousClosure.isContinuousLinear_iff`: a finite-dimensional representation is
  continuous if and only if its orbit maps are.
* `ComplementaryLemmas.ContinuousClosure.closure_isContinuousLinear`: the closure properties.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Module Representation
open ComplementaryLemmas.CountableClosure (toLinear)
open scoped TensorProduct

namespace ComplementaryLemmas.ContinuousClosure

variable {k : Type*} [Field k] [TopologicalSpace k] {G : Type*} [Group G] [TopologicalSpace G]

/-- **The unit.** -/
theorem isContinuousLinear_unit : IsContinuousLinear (𝟙_ (FDRep k G)).ρ :=
  LocalTrait.isContinuousLinear_trivial k G k

/-- **Subobjects.** -/
theorem isContinuousLinear_of_mono {A B : FDRep k G} (i : A ⟶ B) [Mono i]
    (h : IsContinuousLinear B.ρ) : IsContinuousLinear A.ρ :=
  LocalTrait.isContinuousLinear_of_injective (toLinear i)
    ((Rep.mono_iff_injective ((forget₂ (FDRep k G) (Rep k G)).map i)).1 inferInstance)
    (fun g x => Rep.hom_comm_apply ((forget₂ (FDRep k G) (Rep k G)).map i) g x) h

/-- **Quotients.** -/
theorem isContinuousLinear_of_epi {A B : FDRep k G} (i : A ⟶ B) [Epi i]
    (h : IsContinuousLinear A.ρ) : IsContinuousLinear B.ρ := by
  obtain ⟨s, hs⟩ := (toLinear i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2
      ((Rep.epi_iff_surjective ((forget₂ (FDRep k G) (Rep k G)).map i)).1 inferInstance))
  exact LocalTrait.isContinuousLinear_of_comp s (toLinear i) (fun g w =>
    (Rep.hom_comm_apply ((forget₂ (FDRep k G) (Rep k G)).map i) g (s w)).trans
      (congrArg (B.ρ g) (LinearMap.congr_fun hs w))) h

variable [IsTopologicalRing k]

/-- **Orbit maps**: a finite-dimensional representation is continuous if and only if
`g ↦ ρ g v` is continuous for every vector `v`. -/
theorem isContinuousLinear_iff {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {ρ : Representation k G V} : ρ.IsContinuousLinear ↔
      letI := moduleTopology k V
      ∀ v, Continuous fun g => ρ g v := by
  let := moduleTopology k V
  have : IsModuleTopology k V := ⟨rfl⟩
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd k V
  have : ContinuousSMul k V := IsModuleTopology.toContinuousSMul k V
  refine ⟨fun h v => h.comp (continuous_id.prodMk continuous_const), fun h => ?_⟩
  let b := finBasis k V
  have e : (fun p : G × V => ρ p.1 p.2) = fun p => ∑ i, b.coord i p.2 • ρ p.1 (b i) := by
    funext p
    conv_lhs => rw [← b.sum_repr p.2, map_sum]
    simp only [map_smul, Basis.coord_apply]
  refine (continuous_finsetSum _ fun i _ => ?_).congr (congrFun e.symm)
  exact ((IsModuleTopology.continuous_of_linearMap (b.coord i)).comp continuous_snd).smul
    ((h (b i)).comp continuous_fst)

/-- **Tensor products.** -/
theorem isContinuousLinear_tensor {A B : FDRep k G} (hA : IsContinuousLinear A.ρ)
    (hB : IsContinuousLinear B.ρ) : IsContinuousLinear (A ⊗ B).ρ := by
  let := moduleTopology k A
  let := moduleTopology k B
  let := moduleTopology k (A ⊗[k] B)
  have : IsModuleTopology k A := ⟨rfl⟩
  have : IsModuleTopology k B := ⟨rfl⟩
  have : IsModuleTopology k (A ⊗[k] B) := ⟨rfl⟩
  have : ContinuousAdd (A ⊗[k] B) := IsModuleTopology.toContinuousAdd k _
  have : ContinuousSMul k (A ⊗[k] B) := IsModuleTopology.toContinuousSMul k _
  refine isContinuousLinear_iff.2 fun x => ?_
  change A ⊗[k] B at x
  induction x with
  | zero => exact continuous_const.congr fun g => (map_zero ((A ⊗ B).ρ g)).symm
  | add x y hx hy => exact (hx.add hy).congr fun g => (map_add ((A ⊗ B).ρ g) x y).symm
  | tmul a b =>
    exact (IsModuleTopology.continuous_bilinear_of_finite_left (TensorProduct.mk k A B)).comp
      ((isContinuousLinear_iff.1 hA a).prodMk (isContinuousLinear_iff.1 hB b))

/-- **Duals.** -/
theorem isContinuousLinear_dual [ContinuousInv G] {A : FDRep k G} (hA : IsContinuousLinear A.ρ) :
    IsContinuousLinear (FDRep.of (Representation.dual A.ρ)).ρ := by
  let := moduleTopology k A
  let := moduleTopology k (Dual k A)
  have : IsModuleTopology k A := ⟨rfl⟩
  have : ContinuousAdd A := IsModuleTopology.toContinuousAdd k _
  have : IsModuleTopology k (Dual k A) := ⟨rfl⟩
  have : ContinuousAdd (Dual k A) := IsModuleTopology.toContinuousAdd k _
  have : ContinuousSMul k (Dual k A) := IsModuleTopology.toContinuousSMul k _
  refine isContinuousLinear_iff.2 fun (f : Dual k A) => ?_
  let b := finBasis k A
  have e (g : G) : f ∘ₗ A.ρ g⁻¹ = ∑ i, f (A.ρ g⁻¹ (b i)) • b.coord i :=
    b.ext fun j => by simp [Finsupp.single_apply]
  refine (continuous_finsetSum _ fun i _ => ?_).congr fun g => (e g).symm
  exact ((IsModuleTopology.continuous_of_linearMap f).comp
    ((isContinuousLinear_iff.1 hA (b i)).comp continuous_inv)).smul continuous_const

/-- **Products.** -/
theorem isContinuousLinear_prod {A B : FDRep k G} (hA : IsContinuousLinear A.ρ)
    (hB : IsContinuousLinear B.ρ) : IsContinuousLinear (A ⨯ B).ρ := by
  have e : 𝟙 (A ⨯ B) = prod.fst ≫ prod.lift (𝟙 A) 0 + prod.snd ≫ prod.lift 0 (𝟙 B) :=
    Limits.prod.hom_ext
      (by rw [Preadditive.add_comp, Category.assoc, Category.assoc, prod.lift_fst, prod.lift_fst,
        comp_zero, add_zero, Category.comp_id, Category.id_comp])
      (by rw [Preadditive.add_comp, Category.assoc, Category.assoc, prod.lift_snd, prod.lift_snd,
        comp_zero, zero_add, Category.comp_id, Category.id_comp])
  let := moduleTopology k A
  let := moduleTopology k B
  let := moduleTopology k (A ⨯ B : FDRep k G)
  have : IsModuleTopology k A := ⟨rfl⟩
  have : IsModuleTopology k B := ⟨rfl⟩
  have : IsModuleTopology k (A ⨯ B : FDRep k G) := ⟨rfl⟩
  have : ContinuousAdd (A ⨯ B : FDRep k G) := IsModuleTopology.toContinuousAdd k _
  have c {C : FDRep k G} (hC : IsContinuousLinear C.ρ) (p : A ⨯ B ⟶ C) (i : C ⟶ A ⨯ B)
      (x : (A ⨯ B : FDRep k G)) : Continuous fun g => toLinear i (toLinear p ((A ⨯ B).ρ g x)) := by
    let := moduleTopology k C
    have : IsModuleTopology k C := ⟨rfl⟩
    refine ((IsModuleTopology.continuous_of_linearMap (toLinear i)).comp
      (isContinuousLinear_iff.1 hC (toLinear p x))).congr fun g => ?_
    exact congrArg (toLinear i)
      (Rep.hom_comm_apply ((forget₂ (FDRep k G) (Rep k G)).map p) g x).symm
  exact isContinuousLinear_iff.2 fun x => ((c hA prod.fst (prod.lift (𝟙 A) 0) x).add
    (c hB prod.snd (prod.lift 0 (𝟙 B)) x)).congr fun g =>
      (congrArg (fun f => toLinear f ((A ⨯ B).ρ g x)) e).symm

variable (k G) in
/-- **Continuous representations** contain the unit and are closed under tensor products, duals,
products, subobjects and quotients. -/
theorem closure_isContinuousLinear [ContinuousInv G] :
    letI P : ObjectProperty (FDRep k G) := fun A => IsContinuousLinear A.ρ
    P (𝟙_ _) ∧ (∀ A B, P A → P B → P (A ⊗ B)) ∧
      (∀ A, P A → P (FDRep.of (Representation.dual A.ρ))) ∧ (∀ A B, P A → P B → P (A ⨯ B)) ∧
      (∀ {A B : FDRep k G} (i : A ⟶ B), Mono i → P B → P A) ∧
      ∀ {A B : FDRep k G} (i : A ⟶ B), Epi i → P A → P B :=
  ⟨isContinuousLinear_unit, fun _ _ => isContinuousLinear_tensor,
    fun _ => isContinuousLinear_dual, fun _ _ => isContinuousLinear_prod,
    fun i _ => isContinuousLinear_of_mono i, fun i _ => isContinuousLinear_of_epi i⟩

end ComplementaryLemmas.ContinuousClosure
