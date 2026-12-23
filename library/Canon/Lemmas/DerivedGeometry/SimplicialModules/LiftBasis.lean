import Canon.Lemmas.DerivedGeometry.SimplicialModules.LevelLift
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Unary
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The values of a lift on tuples of generators form a basis

Lifts at one level are unique up to isomorphism, so the values of the multilinear maps of any
lift on the tuples of generators are bases of its modules.

## Main results

* `DerivedGeometry.ModuleTuple.exists_basis_of_isLevelLift`.
-/

universe u v

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.ModuleTuple

variable {k : Type v} [CommRing k] {A : CommDGAlgCat.{u} k} {n : FinPtd.{u}}
  {P : Fin n.card → SemifreeModule A.obj} {Y : ModuleTuple.{u} k}

/-- The additive map at one position of a composite with a map over the identities. -/
theorem extend_eq_of_comp_eq_id {T : ModuleTuple.{u} k} (f : T ⟶ Y) (g : Y ⟶ T) (h : f ≫ g = 𝟙 T)
    {i : Fin T.index.card} {j : Fin Y.index.card} (hf : fibre f.indexHom j = {i})
    (hg : fibre g.indexHom i = {j}) (x : (T.obj i).carrier) :
    (g.maps i).extend (hg.symm ▸ Finset.mem_singleton_self j)
      ((f.maps j).extend (hf.symm ▸ Finset.mem_singleton_self i) x) = x := by
  have key : ∀ (c : T ⟶ T) (_ : c = 𝟙 T) (hc : i ∈ fibre c.indexHom i),
      (c.maps i).extend hc x = x := by
    rintro c rfl hc
    induction x using DGModule.induction_on with
    | h₀ => simp
    | hadd u v hu hv => rw [map_add, hu, hv]
    | hmem d u hu =>
      rw [MultilinearMap.extend_apply_mem _ _ d u hu]
      change (DGModule.slot _ _ _ _).val = u
      simp
  have hfg : fibre (f ≫ g).indexHom i = {i} := by
    rw [h]
    exact fibre_id i
  exact (extend_comp_maps f g hf hg hfg x).symm.trans (key _ h _)

/-- **The values of a lift on tuples of generators form a basis.** -/
theorem exists_basis_of_isLevelLift
    (ε : (⟨A, n, fun a => (P a).toDGModule⟩ : ModuleTuple.{u} k) ⟶ Y) (hε : IsLevelLift ε)
    (j : Fin Y.index.card) :
    ∃ b : Module.Basis (Gens P (fibre ε.indexHom j)) Y.alg.obj.carrier (Y.obj j).carrier,
      ∀ i, b i = (ε.maps j).toFun (genTuple i) := by
  let t := tensorHom ε.algHom P ε.indexHom
  let T : ModuleTuple.{u} k := tensorTupleObj ε.algHom P ε.indexHom
  obtain ⟨χ, ⟨hχA, hχI, hχ⟩, -⟩ := isLevelLift_tensorHom ε.algHom P ε.indexHom Y (𝟙 _) (𝟙 _) ε
    (Category.comp_id _).symm (Category.comp_id _).symm
  obtain ⟨ψ, ⟨hψA, hψI, hψ⟩, -⟩ := hε T (𝟙 _) (𝟙 _) t (Category.comp_id _).symm
    (Category.comp_id _).symm
  have h₁ : χ ≫ ψ = 𝟙 T := by
    refine (isLevelLift_tensorHom ε.algHom P ε.indexHom T (𝟙 _) (𝟙 _) t
      (Category.comp_id _).symm (Category.comp_id _).symm).unique ⟨?_, ?_, ?_⟩
      ⟨rfl, rfl, Category.comp_id _⟩
    · exact (congrArg₂ (· ≫ ·) hχA hψA).trans (Category.comp_id _)
    · exact (congrArg₂ (· ≫ ·) hχI hψI).trans (Category.comp_id _)
    · rw [← Category.assoc, hχ, hψ]
  have h₂ : ψ ≫ χ = 𝟙 Y := by
    refine (hε Y (𝟙 _) (𝟙 _) ε (Category.comp_id _).symm (Category.comp_id _).symm).unique
      ⟨?_, ?_, ?_⟩ ⟨rfl, rfl, Category.comp_id _⟩
    · exact (congrArg₂ (· ≫ ·) hψA hχA).trans (Category.comp_id _)
    · exact (congrArg₂ (· ≫ ·) hψI hχI).trans (Category.comp_id _)
    · rw [← Category.assoc, hψ, hχ]
  have hf : fibre χ.indexHom j = {j} := by rw [hχI]; exact fibre_id j
  have hg : fibre ψ.indexHom j = {j} := by rw [hψI]; exact fibre_id j
  let S : SemifreeModule Y.alg.obj := semifreeTensor ε.algHom.hom P (fibre ε.indexHom j)
  let L : S.toDGModule.carrier →ₗ[Y.alg.obj.carrier] (Y.obj j).carrier :=
    { toFun := (χ.maps j).extend (hf.symm ▸ Finset.mem_singleton_self j)
      map_add' := map_add _
      map_smul' := fun r x => by
        refine (MultilinearMap.extend_smul (f := χ.maps j) (hf.symm ▸ Finset.mem_singleton_self j)
          hf r x).trans ?_
        exact congrArg (· • _) (congrArg (fun f : Y.alg ⟶ Y.alg => f.hom.toAlgHom r) hχA) }
  let e : S.toDGModule.carrier ≃ₗ[Y.alg.obj.carrier] (Y.obj j).carrier :=
    LinearEquiv.ofBijective L (Function.bijective_iff_has_inverse.2
      ⟨(ψ.maps j).extend (hg.symm ▸ Finset.mem_singleton_self j),
        fun x => extend_eq_of_comp_eq_id χ ψ h₁ hf hg x,
        fun x => extend_eq_of_comp_eq_id ψ χ h₂ hg hf x⟩)
  refine ⟨(Finsupp.basisSingleOne (R := Y.alg.obj.carrier)).map e, fun i => ?_⟩
  refine (Module.Basis.map_apply _ e i).trans ?_
  change (χ.maps j).extend _ ((Finsupp.basisSingleOne (R := Y.alg.obj.carrier)) i) = _
  rw [Finsupp.coe_basisSingleOne]
  change (χ.maps j).extend _ (S.gen i).val = _
  rw [← congrArg (fun K => (Hom.maps K j).toFun (genTuple i)) hχ]
  let z : ∀ l, (T.obj l).Homog := MultilinearMap.values t.maps (genTuple i)
  have h₀ : crossing ε.indexHom (fibre (t ≫ χ).indexHom j)
      (fun a => (genTuple (M := P) i a).degree) = 0 := by
    refine crossing_eq_zero _ fun a ha b hb ⟨hab, l, l', hl, hl', hll⟩ => ?_
    have e₁ : (t ≫ χ).indexHom = ε.indexHom := congrArg Hom.indexHom hχ
    rw [e₁, mem_fibre] at ha hb
    obtain rfl : l = j := Option.some_injective _ (hl.symm.trans ha)
    obtain rfl : l' = l := Option.some_injective _ (hl'.symm.trans hb)
    exact lt_irrefl _ hll
  change _ = ((crossing ε.indexHom (fibre (t ≫ χ).indexHom j)
    (fun a => (genTuple (M := P) i a).degree)).negOnePow : ℤ) • (χ.maps j).toFun z
  rw [h₀, Int.negOnePow_zero, Units.val_one, one_smul, MultilinearMap.toFun_eq_extend _ hf]
  exact congrArg _ (semifreeTensorMap_genTuple _ _ _ i).symm

end DerivedGeometry.ModuleTuple
