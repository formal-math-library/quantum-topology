import Canon.Lemmas.SingularHomology.BijectiveOver

/-!
# The homology of a pull-back

Let `f : E → B` and `φ : S → B` be continuous, and let `f` be bijective on homology.  The pull-back
of `f` along `φ` consists of the pairs of points with equal values.  Its projection to `S` is
bijective on homology too, if `B` is covered by two sets over which `f` is a product with an acyclic
space and an open set `V` that lies over `S` in disjoint sheets, and these sets also cover `S`.

## Main results

* `KirbySiebenmann.bijective_map_pullBackSnd`.
-/

open CategoryTheory Limits AlgebraicTopology Function Set SingularHomology

noncomputable section

namespace KirbySiebenmann

variable {E B S : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace S]
  {f : C(E, B)} {φ : C(S, B)}

variable (f φ) in
/-- The projection of the pull-back of `f` along `φ`. -/
def pullBackSnd : C({w : E × S | f w.1 = φ w.2}, S) :=
  ⟨fun w => w.1.2, continuous_snd.comp continuous_subtype_val⟩

/-- The pull-back of a product with an acyclic space is a product with this space. -/
theorem isAcyclicProductOver_pullBackSnd {U : Set B} (h : IsAcyclicProductOver f U) :
    IsAcyclicProductOver (pullBackSnd f φ) (φ ⁻¹' U) := by
  obtain ⟨P, _, e, hP, hk, he⟩ := h
  have hs (z : f ⁻¹' U) : ((e.symm z).2 : B) = f z :=
    (he (e.symm z)).symm.trans (congrArg (fun z : f ⁻¹' U => f z) (e.apply_symm_apply z))
  have hm (w : pullBackSnd f φ ⁻¹' (φ ⁻¹' U)) : w.1.1.1 ∈ f ⁻¹' U := by
    rw [mem_preimage, w.1.2]
    exact w.2
  have hc : Continuous fun x : P × φ ⁻¹' U => e (x.1, ⟨φ x.2, x.2.2⟩) :=
    e.continuous.comp (continuous_fst.prodMk ((φ.continuous.comp (continuous_subtype_val.comp
      continuous_snd)).subtype_mk fun x => x.2.2))
  have hc' : Continuous fun w : pullBackSnd f φ ⁻¹' (φ ⁻¹' U) => e.symm ⟨w.1.1.1, hm w⟩ :=
    e.symm.continuous.comp ((continuous_fst.comp (continuous_subtype_val.comp
      continuous_subtype_val)).subtype_mk hm)
  refine ⟨P, inferInstance,
    { toFun x := ⟨⟨(e (x.1, ⟨φ x.2, x.2.2⟩), x.2), he _⟩, x.2.2⟩
      invFun w := ((e.symm ⟨w.1.1.1, hm w⟩).1, ⟨w.1.1.2, w.2⟩)
      left_inv x := ?_
      right_inv w := ?_
      continuous_toFun := (((continuous_subtype_val.comp hc).prodMk (continuous_subtype_val.comp
        continuous_snd)).subtype_mk fun x => he _).subtype_mk fun x => x.2.2
      continuous_invFun := (continuous_fst.comp hc').prodMk ((continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk fun w => w.2) },
    hP, hk, fun x => rfl⟩
  · have h1 := congrArg Prod.fst (e.symm_apply_apply (x.1, ⟨φ x.2, x.2.2⟩))
    exact Prod.ext h1 rfl
  · have h1 : ((e.symm ⟨w.1.1.1, hm w⟩).1, (⟨φ w.1.1.2, w.2⟩ : U)) = e.symm ⟨w.1.1.1, hm w⟩ :=
      Prod.ext rfl (Subtype.ext ((hs ⟨w.1.1.1, hm w⟩).trans w.1.2).symm)
    have h2 := congrArg Subtype.val ((congrArg e h1).trans (e.apply_symm_apply _))
    exact Subtype.ext (Subtype.ext (Prod.ext h2 rfl))

/-- Over a sheet the pull-back is bijective on homology if the map itself is so. -/
theorem isBijectiveOver_pullBackSnd {V : Set B} (h : IsBijectiveOver f V) {O : Set S}
    (ψ : O ≃ₜ V) (hψ : ∀ s : O, (ψ s : B) = φ s) : IsBijectiveOver (pullBackSnd f φ) O := by
  have hm (w : pullBackSnd f φ ⁻¹' O) : w.1.1.1 ∈ f ⁻¹' V := by
    rw [mem_preimage, w.1.2]
    exact hψ ⟨w.1.1.2, w.2⟩ ▸ (ψ ⟨w.1.1.2, w.2⟩).2
  have he (z : f ⁻¹' V) : f z = φ (ψ.symm ⟨f z, z.2⟩) := by
    rw [← hψ, ψ.apply_symm_apply]
  have hc : Continuous fun z : f ⁻¹' V => ψ.symm ⟨f z, z.2⟩ :=
    ψ.symm.continuous.comp ((f.continuous.comp continuous_subtype_val).subtype_mk fun z => z.2)
  let e : pullBackSnd f φ ⁻¹' O ≃ₜ f ⁻¹' V :=
    { toFun w := ⟨w.1.1.1, hm w⟩
      invFun z := ⟨⟨(z, ψ.symm ⟨f z, z.2⟩), he z⟩, (ψ.symm ⟨f z, z.2⟩).2⟩
      left_inv w := by
        have h1 : ψ.symm ⟨f w.1.1.1, hm w⟩ = ⟨w.1.1.2, w.2⟩ :=
          ψ.symm_apply_eq.2 (Subtype.ext (w.1.2.trans (hψ ⟨w.1.1.2, w.2⟩).symm))
        exact Subtype.ext (Subtype.ext (Prod.ext rfl (congrArg Subtype.val h1)))
      right_inv z := rfl
      continuous_toFun := (continuous_fst.comp (continuous_subtype_val.comp
        continuous_subtype_val)).subtype_mk hm
      continuous_invFun := ((continuous_subtype_val.prodMk (continuous_subtype_val.comp
        hc)).subtype_mk he).subtype_mk fun z => (ψ.symm ⟨f z, z.2⟩).2 }
  exact bijective_map_of_conj _ (restrictPair (pullBackSnd f φ) (mapsTo_preimage _ O))
    (restrictPair f (mapsTo_preimage f V)) e ψ
    (fun w => Subtype.ext (w.1.2.trans (hψ ⟨w.1.1.2, w.2⟩).symm)) h

/-- The projection of the pull-back is bijective on homology. -/
theorem bijective_map_pullBackSnd
    (hf : ∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)))
    {U V C : Set B} (hU : IsAcyclicProductOver f U) (hC : IsAcyclicProductOver f C)
    (hV : IsOpen V) (hcov : interior U ∪ V ∪ interior C = univ)
    {ι : Type*} {O : ι → Set S} (hO : ∀ i, IsOpen (O i))
    (hd : Pairwise (Function.onFun Disjoint O)) (ψ : ∀ i, O i ≃ₜ V)
    (hψ : ∀ i (s : O i), (ψ i s : B) = φ s)
    (hcov' : interior (φ ⁻¹' U) ∪ (⋃ i, O i) ∪ interior (φ ⁻¹' C) = univ) (k : ℕ) :
    Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (pullBackSnd f φ))) := by
  have hf' : IsBijectiveOver f univ := fun k => (bijective_map_iff_univ _ f k).2 (hf k)
  have hV' : IsBijectiveOver f V := by
    refine .of_union hV isOpen_interior (.of_union (hV.union isOpen_interior) isOpen_interior ?_
      (hU.mono (inter_subset_right.trans interior_subset)).isBijectiveOver)
      (hC.mono (inter_subset_right.trans interior_subset)).isBijectiveOver
    rwa [union_comm, ← union_assoc, hcov]
  have hO' : IsBijectiveOver (pullBackSnd f φ) (⋃ i, O i) :=
    .iUnion hO hd fun i => isBijectiveOver_pullBackSnd hV' (ψ i) (hψ i)
  have hU' := isAcyclicProductOver_pullBackSnd (φ := φ) hU
  have hC' := isAcyclicProductOver_pullBackSnd (φ := φ) hC
  have h1 : IsBijectiveOver (pullBackSnd f φ) univ := by
    rw [← hcov']
    exact .union (isOpen_interior.union (isOpen_iUnion hO)) isOpen_interior
      (.union isOpen_interior (isOpen_iUnion hO) (hU'.mono interior_subset).isBijectiveOver hO'
        (hU'.mono (inter_subset_left.trans interior_subset)).isBijectiveOver)
      (hC'.mono interior_subset).isBijectiveOver
      (hC'.mono (inter_subset_right.trans interior_subset)).isBijectiveOver
  exact (bijective_map_iff_univ _ _ k).1 (h1 k)

end KirbySiebenmann

end
