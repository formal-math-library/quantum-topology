import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.Circle
import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.ConstantMappingSpaces
import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.GroupMean
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.MappingSpace

/-!
# The pullback of D-modules from the point to the classifying prestack of a finite group

Over an algebra over the rational numbers the pullback of D-modules from the point to the
classifying prestack of a finite group is fully faithful, because one can take averages over the
group.

## Main results

* `ComplementaryLemmas.ContractiblePrestack.isFullyFaithful_classifyingPrestack`
-/

universe v u

open CategoryTheory SSet MonoidalCategory Opposite InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace ComplementaryLemmas.ContractiblePrestack

/-- Maps of dg modules over an algebra over the rational numbers can be divided by integers. -/
theorem bijective_nsmul {k : Type v} [CommRing k] [Algebra ℚ k] {A : DGAlgCat.{u} k}
    {M N : DGModule A} {n : ℕ} (hn : n ≠ 0) : Function.Bijective fun f : M ⟶ N => n • f := by
  let c : A.carrier := algebraMap k A.carrier (algebraMap ℚ k (n : ℚ)⁻¹)
  have hc : (n : A.carrier) * c = 1 := by
    rw [← map_natCast (algebraMap k A.carrier), ← map_natCast (algebraMap ℚ k), ← map_mul,
      ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), map_one, map_one]
  have hc' : c = (algebraMap ℚ k (n : ℚ)⁻¹) • (1 : A.carrier) := Algebra.algebraMap_eq_smul_one _
  have h0 : c ∈ A.deg 0 := hc' ▸ Submodule.smul_mem _ _ (SetLike.one_mem_graded A.deg)
  have hd : A.d c = 0 := by rw [hc', map_smul, DGAlgCat.d_unit, smul_zero]
  let g : N ⟶ N :=
    { toLinearMap :=
        { toFun x := c • x
          map_add' := smul_add c
          map_smul' a x := by
            rw [smul_smul, RingHom.id_apply, smul_smul, Algebra.commutes] }
      map_mem h := by
        have := N.smul_mem h0 h
        rwa [zero_add] at this
      map_d x := by
        refine Eq.trans ?_ (N.d_smul x h0).symm
        rw [hd, zero_smul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul]
        rfl }
  have hg : n • g = 𝟙 N := DGModule.hom_ext fun x => by
    refine (map_nsmul (AddMonoidHom.mk' (fun f : N ⟶ N => f.toLinearMap x) fun _ _ => rfl)
      n g).trans ?_
    change n • c • x = x
    rw [← Nat.cast_smul_eq_nsmul A.carrier, smul_smul, hc, one_smul]
  refine Function.bijective_iff_has_inverse.2 ⟨fun f => f ≫ g, fun f => ?_, fun f => ?_⟩
  · change (n • f) ≫ g = f
    rw [Preadditive.nsmul_comp, ← Preadditive.comp_nsmul, hg, Category.comp_id]
  · change n • (f ≫ g) = f
    rw [← Preadditive.comp_nsmul, hg, Category.comp_id]

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Constant families of modules over the nerve of a finite group are fully faithful** in
characteristic zero. -/
theorem isFullyFaithful_constFunctor_semifreeModules (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (G : Type (u + 1)) [Group G] [Finite G] : InfinityCat.IsFullyFaithful
      (constFunctor (nerve (SingleObj G)) (SimplicialNerve (semifreeModules R).Obj)) := by
  have := (isStableCategory_simplicialNerve R).quasicategory
  refine isFullyFaithful_constFunctor_of_isWeakEquivalence fun x y => ?_
  obtain ⟨M, rfl⟩ := CoherentNerve.exists_eq_vertexOf x
  obtain ⟨N, rfl⟩ := CoherentNerve.exists_eq_vertexOf y
  obtain ⟨m⟩ := nonempty_mean (G := G) (A := CoherentNerve.liftedHom M N) (DGModule.mapSpace M N)
    (fun d => Equiv.ulift.trans ((mapSpaceIso M N).app d).toEquiv)
    (fun θ a => toMapSimplex_map θ a.down) fun d => bijective_nsmul Nat.card_pos.ne'
  exact ⟨CoherentNerve.liftedHom M N, (SSet.Ulift.kanComplex_iff _).2 inferInstance, _,
    FurtherTheory.AnimatedEquivalence.isWeakEquivalence_mappingUnit M N,
    isWeakEquivalence_constFunctor m⟩

variable (k) (G : Type (u + 1)) [Group G] [Finite G]

/-- **The pullback of D-modules from the point to the classifying prestack of a finite group is
fully faithful** in characteristic zero. -/
theorem isFullyFaithful_classifyingPrestack : InfinityCat.IsFullyFaithful (underlyingPullback
    (deRhamMap (toPoint (FurtherTheory.IntegralKernel.classifyingPrestack k G)))) := by
  have := HigherCat.kanComplex_nerve_of_groupoid (SingleObj G)
  obtain ⟨_, h₁, h₂, e, he, he'⟩ := exists_isEquivalence_simplicialNerve_dmod_point k
  have h := isFullyFaithful_constFunctor_of_isEquivalence ⟨h₂, h₁, _, he'.symm, he.symm⟩
    (isFullyFaithful_constFunctor_semifreeModules (groundSemifree k) G)
  obtain ⟨Φ, hΦ⟩ := exists_iso_dmod_constantPrestack k (nerve (SingleObj G))
  have := quasicategory_qcoh (deRham (point k))
  have := quasicategory_qcoh (deRham (constantPrestack k (nerve (SingleObj G))))
  have hc := isFullyFaithful_comp_of_quasicategory h
    (isEquivalence_of_isIso Φ.hom).isFullyFaithful_mapSpace
  rwa [hΦ] at hc

end ComplementaryLemmas.ContractiblePrestack

end
