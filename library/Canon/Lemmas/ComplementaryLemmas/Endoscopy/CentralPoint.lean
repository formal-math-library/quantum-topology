/-
The central points of a split reductive group lie in its torus and are semisimple.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Translation
import Canon.Lemmas.ClassicalLanglands.SquareRoot.RegularCentralizer
import Canon.Lemmas.ClassicalLanglands.SquareRoot.RhoPositive
import Canon.NumberTheory.Automorphic.LGroup.Parameter.Basic

/-!
# Central points of a split reductive group

Over an infinite field, a point of a split reductive group that commutes with all points commutes
with the torus, so it is fixed by the cocharacters of the torus, and by the big cell it lies in the
torus. The right translation by a point of the torus acts on functions by a scalar on each weight
space of the torus, so the point is semisimple.

* `ComplementaryLemmas.CentralPoint.exists_torusPoint_eq_of_mem_center`: a central point is a point of the
  torus.
* `ComplementaryLemmas.CentralPoint.isSemisimplePoint_torusPoint`: a point of a torus is semisimple, also
  when the torus is not maximal or the group not reductive.
* `ComplementaryLemmas.CentralPoint.isSemisimplePoint_of_mem_center`: a central point is semisimple.
-/

noncomputable section

open HopfAlgebra Module Polynomial

universe u

namespace ComplementaryLemmas.CentralPoint

section Semisimple

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {f : Module.End K V}

/-- A polynomial in an endomorphism acts on an eigenvector by its value at the eigenvalue. -/
theorem smul_of_eq {v : V} {μ : K} (hv : f v = μ • v) (q : K[X]) :
    q • AEval'.of f v = q.eval μ • AEval'.of f v := by
  by_cases h0 : v = 0
  · simp [h0]
  · exact (congrArg (AEval'.of f) (Module.End.aeval_apply_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 hv, h0⟩)).trans (map_smul _ _ _)

/-- An endomorphism of a vector space that is spanned by its eigenvectors is semisimple. -/
theorem isSemisimple_of_iSup_eigenspace_eq_top (h : ⨆ μ, f.eigenspace μ = ⊤) :
    f.IsSemisimple := by
  let p (v : {v : V // v ≠ 0 ∧ ∃ μ : K, f v = μ • v}) : Submodule K[X] (AEval' f) :=
    Submodule.span K[X] {AEval'.of f v.1}
  refine isSemisimpleModule_of_isSemisimpleModule_submodule' (p := p) (fun v => ?_) ?_
  · obtain ⟨v, h0, μ, hv⟩ := v
    have hne : AEval'.of f v ≠ 0 := by simpa using h0
    have : IsSimpleModule K[X] (p ⟨v, h0, μ, hv⟩) := by
      rw [isSimpleModule_iff_toSpanSingleton_surjective]
      refine ⟨⟨⟨AEval'.of f v, Submodule.mem_span_singleton_self _⟩, 0,
        fun h => hne (congrArg Subtype.val h)⟩, ?_⟩
      rintro ⟨x, hx⟩ hx0 ⟨y, hy⟩
      obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have hq : q.eval μ ≠ 0 := fun h => hx0 (Subtype.ext (by simp [smul_of_eq hv, h]))
      refine ⟨C (r.eval μ / q.eval μ), Subtype.ext ?_⟩
      change C (r.eval μ / q.eval μ) • q • AEval'.of f v = r • AEval'.of f v
      rw [← mul_smul, smul_of_eq hv, smul_of_eq hv, eval_mul, eval_C, div_mul_cancel₀ _ hq]
    infer_instance
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨v, rfl⟩ := (AEval'.of f).surjective x
    have hv : v ∈ ⨆ μ, f.eigenspace μ := h ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem μ v hv =>
      by_cases h0 : v = 0
      · simp [h0]
      · exact Submodule.mem_iSup_of_mem ⟨v, h0, μ, Module.End.mem_eigenspace_iff.1 hv⟩
          (Submodule.mem_span_singleton_self _)
    | zero => simp
    | add v w _ _ hv hw => exact map_add (AEval'.of f) v w ▸ add_mem hv hw

end Semisimple

section Torus

variable {k : Type u} [Field k] {X : Type*}

/-- The linear form on the functions on a torus that reads the coefficient of a character. -/
def coefficientForm (x : X) : AddMonoidAlgebra k X →ₗ[k] k :=
  Finsupp.lapply x ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- The counit of the functions on a torus is the sum of the coefficients. -/
theorem counit_eq_sum (p : AddMonoidAlgebra k X) {S : Finset X} (hS : p.coeff.support ⊆ S) :
    Coalgebra.counit (R := k) p = ∑ x ∈ S, coefficientForm x p := by
  have h : (Coalgebra.counit : AddMonoidAlgebra k X →ₗ[k] k) =
      Finsupp.linearCombination k (fun _ : X => (1 : k)) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap :=
    AddMonoidAlgebra.lhom_ext' fun y => LinearMap.ext_ring (by simp)
  rw [h]
  exact (Finsupp.linearCombination_apply k _).trans
    ((Finsupp.sum_of_support_subset _ hS _ (by simp)).trans
      (Finset.sum_congr rfl fun x _ => mul_one _))

variable [AddCommGroup X]

/-- A point of a torus times the coefficient of a character, in the convolution algebra, is the value
of the character at the point times the coefficient. -/
theorem lift_mul_coefficientForm (t : Multiplicative X →* k) (x : X) :
    WithConv.toConv (AddMonoidAlgebra.lift k k X t).toLinearMap *
        WithConv.toConv (coefficientForm x) =
      t (Multiplicative.ofAdd x) • WithConv.toConv (coefficientForm (k := k) x) := by
  refine WithConv.ofConv_injective ?_
  refine AddMonoidAlgebra.lhom_ext' fun y => LinearMap.ext_ring ?_
  change (WithConv.toConv (AddMonoidAlgebra.lift k k X t).toLinearMap *
    WithConv.toConv (coefficientForm x)).ofConv (AddMonoidAlgebra.single y 1) =
      t (Multiplicative.ofAdd x) * coefficientForm x (AddMonoidAlgebra.single y 1)
  rw [LinearMap.convMul_apply, AddMonoidAlgebra.comul_single]
  by_cases h : x = y
  · simp [coefficientForm, h]
  · simp [coefficientForm, Finsupp.single_eq_of_ne h]

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (torus : H →ₐc[k] AddMonoidAlgebra k X)

/-- The linear form on functions that restricts to the torus and reads the coefficient of a
character. -/
def restrictedForm (x : X) : WithConv (H →ₗ[k] k) :=
  WithConv.toConv (coefficientForm x ∘ₗ (torus : H →ₗc[k] AddMonoidAlgebra k X).toLinearMap)

/-- The counit applied to the second factor is the sum, over the characters of the torus that occur,
of the coefficients of the restriction of the second factor to the torus. -/
theorem exists_finset_sum_restrictedForm (z : TensorProduct k H H) :
    ∃ S : Finset X, ∀ S' : Finset X, S ⊆ S' →
      TensorProduct.rid k H (Coalgebra.counit.lTensor H z) =
        ∑ x ∈ S', TensorProduct.rid k H ((restrictedForm torus x).ofConv.lTensor H z) := by
  classical
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨∅, by simp⟩
  | add z w hz hw =>
    obtain ⟨S, hS⟩ := hz
    obtain ⟨T, hT⟩ := hw
    refine ⟨S ∪ T, fun S' h => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [hS S' (Finset.union_subset_left h), hT S' (Finset.union_subset_right h)]
  | tmul a b =>
    refine ⟨(torus b).coeff.support, fun S' h => ?_⟩
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ← Finset.sum_smul]
    congr 1
    exact (CoalgHomClass.counit_comp_apply torus b).symm.trans (counit_eq_sum _ h)

/-- A point of the torus times the coefficient of a character, as linear forms on the functions of
the group, is the value of the character at the point times the coefficient. -/
theorem torusPoint_mul_restrictedForm (t : Multiplicative X →* k) (x : X) :
    WithConv.toConv ((AddMonoidAlgebra.lift k k X t).toLinearMap ∘ₗ
        (torus : H →ₗc[k] AddMonoidAlgebra k X).toLinearMap) * restrictedForm torus x =
      t (Multiplicative.ofAdd x) • restrictedForm torus x := by
  refine WithConv.ofConv_injective ?_
  refine (LinearMap.convMul_comp_coalgHom_distrib
    (WithConv.toConv (AddMonoidAlgebra.lift k k X t).toLinearMap)
    (WithConv.toConv (coefficientForm x))
    (torus : H →ₗc[k] AddMonoidAlgebra k X)).symm.trans ?_
  rw [lift_mul_coefficientForm]
  rfl

/-- The right translation by a point of the torus is the translation by its linear form. -/
theorem rightTranslation_torusPoint (t : Multiplicative X →* k) :
    LanglandsDual.rightTranslation
        (torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t : Points k H k) =
      formTranslate k H (WithConv.toConv ((AddMonoidAlgebra.lift k k X t).toLinearMap ∘ₗ
        (torus : H →ₗc[k] AddMonoidAlgebra k X).toLinearMap)) := by
  rfl

/-- A point of a torus is semisimple. -/
theorem isSemisimplePoint_torusPoint (t : Multiplicative X →* k) :
    LanglandsDual.IsSemisimplePoint
      (torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t : Points k H k) := by
  refine isSemisimple_of_iSup_eigenspace_eq_top (eq_top_iff.2 fun f _ => ?_)
  obtain ⟨S, hS⟩ := exists_finset_sum_restrictedForm torus (Coalgebra.comul (R := k) f)
  have hf := hS S subset_rfl
  rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at hf
  rw [hf]
  refine Submodule.sum_mem _ fun x _ => Submodule.mem_iSup_of_mem (t (Multiplicative.ofAdd x))
    (Module.End.mem_eigenspace_iff.2 ?_)
  have h := LinearMap.congr_fun (congrArg (formTranslate k H)
    (torusPoint_mul_restrictedForm torus t x)) f
  rw [map_mul, map_smul, ← rightTranslation_torusPoint] at h
  exact h

end Torus

section Centre

variable {k : Type*} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type*}
  [AddCommGroup X] {torus : H →ₐc[k] AddMonoidAlgebra k X}

open LaurentPolynomial in
/-- Over an infinite field, a point that commutes with the points of a torus is fixed by the
cocharacters of the torus. -/
theorem isFixed_of_forall_mul_comm [Infinite k] {z : Points k H k}
    (hz : ∀ t : Multiplicative X →* k,
      z * torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t =
        torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t * z) (n : X →+ ℤ) :
    IsFixed torus n z := by
  refine Points.toAlgHom_injective (AlgHom.ext fun f => ?_)
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_lift (fun m hm => ⟨AddMonoidHom.id ℤ, hm⟩) fun s => ?_
  let τ : k[T;T⁻¹] →ₐ[k] k := AddMonoidAlgebra.lift k k ℤ s
  have h : pointsMap k H τ (cocharConj torus n z) =
      pointsMap k H τ (pointsMap k H (laurentConst k k) z) := by
    have hid : pointsMap k H (τ.comp (laurentConst k k)) z = z :=
      Points.toAlgHom_injective (AlgHom.ext fun f => τ.commutes (z.toAlgHom f))
    rw [cocharConj_apply, map_mul, map_mul, map_inv, pointsMap_torusPoint, pointsMap_pointsMap,
      hid, ← hz, mul_inv_cancel_right]
  have h' := AlgHom.congr_fun (congrArg Points.toAlgHom h) f
  exact (map_sub τ _ _).trans (sub_eq_zero.2 h')

variable {ι Y : Type*} [Finite ι] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]

/-- Over an infinite field, every central point of a split reductive group is a point of the split
torus. -/
theorem exists_torusPoint_eq_of_mem_center [Infinite k] (G : SplitReductiveGroup k H ι X Y)
    {z : Points k H k} (hz : z ∈ Subgroup.center (Points k H k)) :
    ∃ t : Multiplicative X →* k, torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k X) t = z := by
  have := Fintype.ofFinite ι
  obtain ⟨u, hu, -, b, lneg, lpos, -, -, hneg, hpos, hcell⟩ := G.exists_rootHom
  let n : X →+ ℤ :=
    (G.rootDatum.toLinearMap.flip (∑ᶠ (l) (_ : b.IsPos l), G.rootDatum.coroot l)).toAddMonoidHom
  have hn i : n (G.rootDatum.root i) = 2 * b.height i := b.toLinearMap_root_sum_posCoroot i
  have := RootPairing.isAddTorsionFree_left G.rootDatum
  have hsep (x : X) (hx : x ≠ 0) : ∃ φ : X →+ ℤ, φ x ≠ 0 := by
    by_contra! h
    exact hx ((LinearMap.IsPerfPair.bijective_left G.rootDatum.toLinearMap).injective
      (LinearMap.ext fun y => (h (G.rootDatum.toLinearMap.flip y).toAddMonoidHom).trans
        (by simp)))
  refine exists_torusPoint_eq_of_isFixed hu (fun i hi => ?_) (fun i hi => ?_) hsep hcell
    (isFixed_of_forall_mul_comm (fun t => ((Subgroup.mem_center_iff.1 hz) _).symm) n)
  · have h₁ : ¬ 0 < b.height i := fun h => (hneg i).1 hi (b.isPos_iff.2 h)
    have h₂ := b.height_ne_zero i
    rw [hn]
    omega
  · have := b.isPos_iff.1 ((hpos i).1 hi)
    rw [hn]
    omega

end Centre

/-- Over an infinite field, every central point of a split reductive group is semisimple. -/
theorem isSemisimplePoint_of_mem_center {k : Type u} [Field k] [Infinite k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y)
    {z : Points k H k} (hz : z ∈ Subgroup.center (Points k H k)) :
    LanglandsDual.IsSemisimplePoint z := by
  obtain ⟨t, rfl⟩ := exists_torusPoint_eq_of_mem_center G hz
  exact isSemisimplePoint_torusPoint G.torus t

end ComplementaryLemmas.CentralPoint
