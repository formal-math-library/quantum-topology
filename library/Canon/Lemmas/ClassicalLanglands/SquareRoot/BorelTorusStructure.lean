/-
The structure of the Lie algebra of a reductive group relative to a Borel subgroup and a torus.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Radical
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusProduct
import Canon.Lemmas.Comodule.WeightBasis

/-!
# The Lie algebra of a reductive group as a representation of its torus

For a connected reductive group with Borel subgroup `B`, maximal torus `T` and unipotent radical
`N`, the representation of `T` on `Lie G` is the sum of a trivial one, that on `n = Lie N` and
its dual. Also `B = T N`.

## Main results

* `HopfAlgebra.BorelTorus.exists_rootDecomposition`: root lines adapted to `B` and `N`.
* `HopfAlgebra.BorelTorus.exists_adjointComodule_iso`: `g|T ≅ t ⊕ n ⊕ n^∨`.
* `HopfAlgebra.BorelTorus.injective_torus_radical`: `B = T N` on functions.
-/

noncomputable section

open Coalgebra TensorProduct WithConv RootPairing Set CategoryTheory

universe u v

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RootDecomposition

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {ι : Type v} [Fintype ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y}
  (F : RootDecomposition φ R)

/-- The torus vectors and the root vectors are a basis: the sum map is bijective. -/
theorem bijective_coprod : Function.Bijective
    ((torusLieHom φ).coprod (Fintype.linearCombination k F.rootVec)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨l, c⟩ h ↦ ?_, fun ξ ↦ ?_⟩
  · simp only [LinearMap.coprod_apply, Fintype.linearCombination_apply, torusLieHom_apply] at h
    obtain ⟨hl, hc⟩ := F.component_mem (W := ⊥) (fun m ξ hξ ↦ by
      rw [(Submodule.mem_bot k).1 hξ, lie_zero]
      exact Submodule.zero_mem _) ((Submodule.mem_bot k).2 h)
    refine Prod.ext (torusLieHom_injective φ F.surjective ?_) (funext fun i ↦ ?_)
    · rw [torusLieHom_apply, (Submodule.mem_bot k).1 hl, Prod.fst_zero, map_zero]
    · exact (smul_eq_zero.1 ((Submodule.mem_bot k).1 (hc i))).resolve_right (F.rootVec_ne_zero i)
  · obtain ⟨l, c, rfl⟩ := F.exists_eq_add_sum ξ
    exact ⟨(l, c), by simp [Fintype.linearCombination_apply, torusLieHom_apply]⟩

/-- The root vectors are linearly independent. -/
theorem linearIndependent_rootVec : LinearIndependent k F.rootVec :=
  Fintype.linearIndependent_iff.2 fun c hc i ↦ by
    have h : ((0 : X →+ k), c) = 0 := F.bijective_coprod.1 (by
      rw [map_zero, LinearMap.coprod_apply, map_zero, zero_add, Fintype.linearCombination_apply,
        hc])
    exact congrFun (congrArg Prod.snd h) i

omit [Fintype ι] [Module.Free ℤ X] [CharZero k] in
/-- The opposite of a root, an involution of the roots. -/
theorem reflectionPerm_self_self (i : ι) :
    R.reflectionPerm (R.reflectionPerm i i) (R.reflectionPerm i i) = i :=
  R.root.injective (by rw [root_reflectionPerm, reflection_apply_self, root_reflectionPerm,
    reflection_apply_self, neg_neg])

end RootDecomposition

namespace BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
  (hH : IsReductive k H)

include hH in
/-- Root lines of the torus for which the Borel subgroup and its unipotent radical are those of a
base. -/
theorem exists_rootDecomposition :
    ∃ (ι : Type u) (_ : Finite ι) (R : RootDatum ι X (Module.Dual ℤ X))
      (F : RootDecomposition P.torus R) (b : R.Base),
      P.borel = F.borelIdeal b ∧ P.radical = F.radicalIdeal b := by
  obtain ⟨ι, hfin, R, -, hred, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective
    fun ξ hξ ↦ IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective
      P.isMaximalTorus hH hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  refine ⟨ι, hfin, R, F, b, hb, P.isUnipotentRadical.unique ?_⟩
  rw [hb]
  exact F.isUnipotentRadical b

include hH in
/-- Multiplication `T × N → B` is injective on functions. -/
theorem injective_torus_radical [P.borel.IsHopfIdeal k] [P.radical.IsHopfIdeal k] :
    Function.Injective (TensorProduct.map P.torusRestriction.toCoalgHom.toLinearMap
      P.radicalRestriction.toCoalgHom.toLinearMap ∘ₗ comul (R := k) (A := H ⧸ P.borel)) := by
  obtain ⟨ι, _, R, F, b, hb, hr⟩ := P.exists_rootDecomposition hH
  refine P.injective_torusRestriction_radicalRestriction fun ξ hξ ↦ ?_
  rw [F.borelLie_eq hb] at hξ
  obtain ⟨_, hτ, u, hu, rfl⟩ := Submodule.mem_sup.1
    (show ξ ∈ LinearMap.range (torusLieHom P.torus) ⊔ F.rootSpan {i | b.IsPos i} from hξ)
  rw [range_torusLieHom] at hτ
  obtain ⟨τ, rfl⟩ := hτ
  refine ⟨τ, fun a ha ↦ ?_⟩
  rw [LieHom.coe_toLinearMap, add_sub_cancel_left]
  exact (F.mem_rootSpan_iff_forall_radicalIdeal b).1 hu a (hr ▸ ha)

include hH in
/-- The representation of the torus on `Lie G` is the sum of a trivial one, that on `n = Lie N`
and the dual of the latter. -/
theorem exists_adjointComodule_iso {n : FDComod k (AddMonoidAlgebra k X)}
    (j : n ⟶ (adjointComodule k H).restrict P.torus.toCoalgHom)
    (hj : Function.Injective (FDComod.Hom.toLinearMap j))
    (hn : ∀ ξ, ξ ∈ LinearMap.range (FDComod.Hom.toLinearMap j) ↔
      ∀ a ∈ P.radical, PointDerivation.toForm k H ξ a = 0) :
    ∃ t : FDComod k (AddMonoidAlgebra k X), (∀ x : t, t.coact x = x ⊗ₜ[k] 1) ∧
      Nonempty ((adjointComodule k H).restrict P.torus.toCoalgHom ≅
        FDComod.prod t (FDComod.prod n (FDComod.dual n))) := by
  classical
  obtain ⟨ι, _, R, F, b, -, hr⟩ := P.exists_rootDecomposition hH
  have := Fintype.ofFinite ι
  have : Module.Finite k (PointDerivation k H) := (adjointComodule k H).isFinite
  have : Module.Finite k (X →+ k) :=
    Module.Finite.of_injective (torusLieHom P.torus) (torusLieHom_injective P.torus P.torus_surjective)
  let t : FDComod k (AddMonoidAlgebra k X) :=
    { carrier := X →+ k
      coact := (TensorProduct.mk k _ (AddMonoidAlgebra k X)).flip 1
      coassoc := LinearMap.ext fun x ↦ by simp [Algebra.TensorProduct.one_def]
      counit := LinearMap.ext fun x ↦ by simp }
  refine ⟨t, fun _ ↦ rfl, ?_⟩
  -- the root vectors of positive roots are a basis of `n`
  let pos := {i // b.IsPos i}
  let d := Fintype.card pos
  let σ : Fin d ≃ pos := (Fintype.equivFin pos).symm
  have hmem : ∀ i : pos, F.rootVec i ∈ LinearMap.range (FDComod.Hom.toLinearMap j) := fun i ↦
    (hn _).2 fun a ha ↦ (F.mem_rootSpan_iff_forall_radicalIdeal b).1
      (F.rootVec_mem_rootSpan i.2) a (hr ▸ ha)
  choose v hv using hmem
  have hli : LinearIndependent k fun m ↦ v (σ m) := by
    refine LinearIndependent.of_comp (FDComod.Hom.toLinearMap j) ?_
    rw [show (FDComod.Hom.toLinearMap j ∘ fun m ↦ v (σ m)) =
      F.rootVec ∘ (Subtype.val ∘ σ) from funext fun m ↦ hv (σ m)]
    exact F.linearIndependent_rootVec.comp _ (Subtype.val_injective.comp σ.injective)
  have hspan : ⊤ ≤ Submodule.span k (Set.range fun m ↦ v (σ m)) := fun x _ ↦ by
    have hx : FDComod.Hom.toLinearMap j x ∈ F.rootSpan {i | b.IsPos i} :=
      (F.mem_rootSpan_iff_forall_radicalIdeal b).2 fun a ha ↦
        (hn _).1 ⟨x, rfl⟩ a (hr.symm ▸ ha)
    have himg : F.rootSpan {i | b.IsPos i} =
        (Submodule.span k (Set.range fun m ↦ v (σ m))).map (FDComod.Hom.toLinearMap j) := by
      rw [Submodule.map_span, RootDecomposition.rootSpan, ← Set.range_comp,
        show (FDComod.Hom.toLinearMap j ∘ fun m ↦ v (σ m)) = fun m ↦ F.rootVec (σ m) from
          funext fun m ↦ hv (σ m)]
      congr 1
      ext ξ
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨σ.symm ⟨i, hi⟩,
          (congrArg (fun x : pos ↦ F.rootVec x.1) (σ.apply_symm_apply _)).trans h⟩,
        fun ⟨m, h⟩ ↦ ⟨_, (σ m).2, h⟩⟩
    rw [himg] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    exact hj hxy ▸ hy
  let bn := Module.Basis.mk hli hspan
  -- weights
  have hg : ∀ i : ι, ((adjointComodule k H).restrict P.torus.toCoalgHom).coact (F.rootVec i) =
      F.rootVec i ⊗ₜ[k] AddMonoidAlgebra.single (R.root i) 1 := fun i ↦
    FDComod.mem_weightSpace.1 ((mem_weightSpace_adjointComodule_iff (φ := P.torus)).2
      fun l ↦ F.lie_torus l i)
  have hg0 : ∀ l : X →+ k, ((adjointComodule k H).restrict P.torus.toCoalgHom).coact
      (torusLie P.torus l) = torusLie P.torus l ⊗ₜ[k] AddMonoidAlgebra.single (0 : X) 1 := fun l ↦
    FDComod.mem_weightSpace.1 ((mem_weightSpace_adjointComodule_iff (φ := P.torus)).2
      fun m ↦ by rw [lie_torusLie_torusLie, map_zero, zero_smul])
  have hbn : ∀ m, n.coact (bn m) = bn m ⊗ₜ[k] AddMonoidAlgebra.single (R.root (σ m)) 1 := fun m ↦ by
    refine FDComod.rTensor_injective _ hj ?_
    rw [← LinearMap.comp_apply, ← FDComod.Hom.comm j, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      Module.Basis.mk_apply, hv, hg]
    rfl
  let bt := Module.finBasis k (X →+ k)
  let bg := (bt.prod (Pi.basisFun k ι)).map
    (LinearEquiv.ofBijective _ F.bijective_coprod)
  have hbg : ∀ s, ((adjointComodule k H).restrict P.torus.toCoalgHom).coact (bg s) =
      bg s ⊗ₜ[k] AddMonoidAlgebra.single (Sum.elim (fun _ ↦ (0 : X)) R.root s) 1 := fun s ↦ by
    cases s with
    | inl m =>
      have h : bg (Sum.inl m) = torusLie P.torus (bt m) := by
        simp [bg, Module.Basis.prod_apply, torusLieHom_apply]
      rw [h]
      exact hg0 _
    | inr i =>
      have h : bg (Sum.inr i) = F.rootVec i := by
        simp [bg, Module.Basis.prod_apply]
      rw [h]
      exact hg _
  have hbt : ∀ m, t.coact (bt m) = bt m ⊗ₜ[k] AddMonoidAlgebra.single (0 : X) 1 := fun _ ↦ rfl
  have hrest := FDComod.coact_prod_of_weightBasis (N := FDComod.dual n) hbn bn.dualBasis
    (w' := fun m ↦ -R.root (σ m)) fun m ↦ by
      exact (congrFun bn.coe_dualBasis m).symm ▸ FDComod.coact_dualBasis_of_weightBasis bn hbn m
  have hall := FDComod.coact_prod_of_weightBasis (M := t) (N := FDComod.prod n (FDComod.dual n)) hbt
    (bn.prod bn.dualBasis) hrest
  -- opposite roots
  let neg : {i // ¬ b.IsPos i} ≃ pos :=
    { toFun := fun i ↦ ⟨R.reflectionPerm i.1 i.1, (Base.IsPos.neg_iff_not b i.1).2 i.2⟩
      invFun := fun i ↦ ⟨R.reflectionPerm i.1 i.1, fun h ↦
        (Base.IsPos.neg_iff_not b i.1).1 h i.2⟩
      left_inv := fun i ↦ Subtype.ext (RootDecomposition.reflectionPerm_self_self i.1)
      right_inv := fun i ↦ Subtype.ext (RootDecomposition.reflectionPerm_self_self i.1) }
  let e : Fin (Module.finrank k (X →+ k)) ⊕ ι ≃
      Fin (Module.finrank k (X →+ k)) ⊕ (Fin d ⊕ Fin d) :=
    Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCompl fun i ↦ b.IsPos i).symm.trans
      (Equiv.sumCongr σ.symm (neg.trans σ.symm)))
  refine FDComod.nonempty_iso_of_weightBasis hbg _ hall e fun s ↦ ?_
  cases s with
  | inl m => rfl
  | inr i =>
    simp only [Sum.elim_inr, e, Equiv.sumCongr_apply, Equiv.trans_apply, Sum.map_inr]
    by_cases hi : b.IsPos i
    · rw [Equiv.sumCompl_symm_apply_of_pos (p := fun i ↦ b.IsPos i) hi]
      simp
    · rw [Equiv.sumCompl_symm_apply_of_neg (p := fun i ↦ b.IsPos i) hi]
      simp [neg, root_reflectionPerm, reflection_apply_self]

end BorelTorus

end HopfAlgebra
