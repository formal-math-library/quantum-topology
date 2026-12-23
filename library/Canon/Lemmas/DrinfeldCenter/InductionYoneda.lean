/-
Natural operators on the morphisms from an object to the underlying objects of the Drinfeld
centre, and the trace of the endomorphism of the induced object that represents them.
-/
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.TensorCat.HomTrace
import Canon.Lemmas.Center.InductionDimension

/-!
# Natural operators on `Hom(P, U Y)` and the trace of the representing endomorphism

Let `C` be a pivotal category, linear over an algebraically closed field `k`, whose Drinfeld
centre is a fusion category, let `U` be the forgetful functor of the centre and `I(P)` the
induction of an object `P` of `C` to the centre, with unit `P ⟶ U I(P)`
(`CenterInduction.inductionUnit`).

A family of linear operators `Ψ Y` on the spaces `Hom(P, U Y)` that is natural in the object `Y`
of the centre is represented by an endomorphism `r` of `I(P)`: the adjunction
`Hom(I(P), Y) ≃ Hom(P, U Y)` carries composition with `r` to `Ψ Y`. The main result computes the
trace of `r` in the centre from the traces of the operators on the simple objects.

* `CategoryTheory.Semisimple.Decomposition.trace_leftComp`: for a finite direct sum `Z` of
  members of a Hom-orthogonal family `X` with scalar endomorphisms, the trace of `f ↦ h ≫ f` on
  `Z ⟶ X i` is the sum of the scalars of the diagonal blocks of `h` at the summands of type `i`.
  This is the mirror image of `Decomposition.trace_rightComp`.
* `CategoryTheory.Semisimple.Decomposition.trace_leftComp_eq_trace_rightComp`: composition with
  `h` has the same trace on `Z ⟶ X i` and on `X i ⟶ Z`.
* `TensorCat.DrinfeldCenter.finsum_scalarDim_mul_trace_eq_scalarTrace`: the sum, over the
  classes `a` of simple objects of the centre, of `dim a` times the trace of `Ψ a` is the trace
  of `r`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace CategoryTheory.Semisimple.Decomposition

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {I : Type w} {X : I → C} {Z : C}

/-- The coordinates of a morphism `f : Z ⟶ X i` in the basis of projections to the summands of
type `i` are the scalars of its components `D.incl i t ≫ f`. -/
theorem projEquiv_symm_apply [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I)
    (f : Z ⟶ X i) (t : {j : Fin D.n // D.idx j = i}) :
    (D.projEquiv o hs h0 i).symm f t = scalar hs i (D.incl i t ≫ f) := by
  refine (scalar_eq hs (h0 i) ?_).symm
  rw [← D.incl_comp_projCombination i ((D.projEquiv o hs h0 i).symm f) t]
  congr 1
  exact ((D.projEquiv o hs h0 i).apply_symm_apply f).symm

/-- The projection to a summand of type `i` is the combination of the projections with
coefficient `1` at that summand and `0` elsewhere. -/
theorem projEquiv_single [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I)
    (t : {j : Fin D.n // D.idx j = i}) :
    D.projEquiv o hs h0 i (Pi.single t 1) = D.proj i t := by
  change ∑ s, (Pi.single t (1 : k) : _ → k) s • D.proj i s = D.proj i t
  rw [Finset.sum_eq_single t]
  · rw [Pi.single_eq_same, one_smul]
  · intro s _ hs'
    rw [Pi.single_eq_of_ne hs', zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The trace of pre-composition on a multiplicity space.** Let `Z` be a finite direct sum of
members of a Hom-orthogonal family `X` of nonzero objects with scalar endomorphisms. For an
endomorphism `h` of `Z`, the trace of the linear map `f ↦ h ≫ f` on `Z ⟶ X i` is the sum, over
the summands of type `i`, of the scalars of the diagonal blocks of `h`. -/
theorem trace_leftComp [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I)
    (h : Z ⟶ Z) :
    LinearMap.trace k (Z ⟶ X i) (Linear.leftComp k (X i) h) =
      ∑ t : {j : Fin D.n // D.idx j = i}, scalar hs i (D.incl i t ≫ h ≫ D.proj i t) := by
  rw [LinearMap.trace_eq_matrix_trace k (Module.Basis.ofEquivFun (D.projEquiv o hs h0 i).symm),
    Matrix.trace]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply,
    Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  beta_reduce
  rw [D.projEquiv_single o hs h0 i t, D.projEquiv_symm_apply o hs h0 i]
  rfl

/-- For an endomorphism `h` of a finite direct sum `Z` of members of a Hom-orthogonal family `X`
of nonzero objects with scalar endomorphisms, pre-composition with `h` on `Z ⟶ X i` and
post-composition with `h` on `X i ⟶ Z` have the same trace. -/
theorem trace_leftComp_eq_trace_rightComp (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I)
    (h : Z ⟶ Z) :
    LinearMap.trace k (Z ⟶ X i) (Linear.leftComp k (X i) h) =
      LinearMap.trace k (X i ⟶ Z) (Linear.rightComp k (X i) h) := by
  classical
  rw [D.trace_leftComp o hs h0 i h, D.trace_rightComp o hs h0 i h]

end CategoryTheory.Semisimple.Decomposition

namespace TensorCat

namespace DrinfeldCenter

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [HasFiniteBiproducts C] [PivotalCategoryB C]
  {ι : Type*} [Fintype ι] {X : ι → C}

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- **The trace of the endomorphism representing a natural family of operators.** Let `Ψ` be a
family of linear operators on the spaces `Hom(P, U Y)`, natural in the object `Y` of the
Drinfeld centre, and let `r` be the endomorphism of the induction of `P` that represents it: the
unit of the induction followed by `U r` is `Ψ` applied to the unit. Then the sum, over the
classes `a` of simple objects of the centre, of the dimension of `a` times the trace of `Ψ` at
`a` is the trace of `r` in the centre. -/
theorem finsum_scalarDim_mul_trace_eq_scalarTrace (hZ : IsFusion k (DrinfeldCenter C))
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (h : CenterInduction.IsSplitSemisimple k X) (P : C)
    (Ψ : ∀ Y : DrinfeldCenter C, Module.End k (P ⟶ (forget C).obj Y))
    (hΨ : ∀ {Y Y' : DrinfeldCenter C} (φ : Y ⟶ Y') (f : P ⟶ (forget C).obj Y),
      Ψ Y' (f ≫ (forget C).map φ) = Ψ Y f ≫ (forget C).map φ)
    (r : induction h P ⟶ induction h P)
    (hr : CenterInduction.inductionUnit (fun i => ((X i)ᘁ : C)) P h ≫ (forget C).map r =
      Ψ (induction h P) (CenterInduction.inductionUnit (fun i => ((X i)ᘁ : C)) P h)) :
    ∑ᶠ a : SimpleClass (DrinfeldCenter C), PivotalCategoryB.scalarDim k a.out *
        LinearMap.trace k (P ⟶ (forget C).obj a.out) (Ψ a.out) =
      PivotalCategoryB.scalarTrace k r := by
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian k (DrinfeldCenter C)
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hY := isSplitSemisimple_out k hZ
  have hY0 : ∀ a : SimpleClass (DrinfeldCenter C), 𝟙 a.out ≠ 0 := fun a =>
    SimpleClass.id_out_ne_zero a
  obtain ⟨D⟩ := hY.decomp (induction h P)
  -- the adjunction conjugates composition with `r` into `Ψ`
  have hconj : ∀ Y : DrinfeldCenter C,
      LinearMap.trace k (P ⟶ (forget C).obj Y) (Ψ Y) =
        LinearMap.trace k (induction h P ⟶ Y) (Linear.leftComp k Y r) := by
    intro Y
    let e : (induction h P ⟶ Y) ≃ₗ[k] (P ⟶ (forget C).obj Y) :=
      CenterInduction.inductionHomLinearEquiv (fun i => ((X i)ᘁ : C)) h Y
    rw [← LinearMap.trace_conj' (Linear.leftComp k Y r) e]
    congr 1
    refine LinearMap.ext fun g => ?_
    obtain ⟨p, rfl⟩ := e.surjective g
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    change Ψ Y (CenterInduction.inductionUnit (fun i => ((X i)ᘁ : C)) P h ≫ (forget C).map p) =
      CenterInduction.inductionUnit (fun i => ((X i)ᘁ : C)) P h ≫ (forget C).map (r ≫ p)
    refine (hΨ p _).trans ?_
    refine (congrArg (fun m => m ≫ (forget C).map p) hr.symm).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg (fun m => CenterInduction.inductionUnit (fun i => ((X i)ᘁ : C)) P h ≫ m)
      ((forget C).map_comp r p).symm
  -- the trace of `r` through the multiplicity spaces of the simple objects
  let tr : ∀ A : DrinfeldCenter C, (A ⟶ A) →ₗ[k] k := fun A =>
    { toFun := fun f => PivotalCategoryB.scalarTrace k f
      map_add' := fun f g => by
        rw [scalarTrace_eq_forget, scalarTrace_eq_forget, scalarTrace_eq_forget, forget_map_add]
        exact PivotalCategoryB.scalarTrace_add k hunit _ _
      map_smul' := fun c f => by
        rw [scalarTrace_eq_forget, scalarTrace_eq_forget, forget_map_smul]
        exact PivotalCategoryB.scalarTrace_smul k hunit c _ }
  have key := D.trace_eq_sum_trace_rightComp hY.orth hY.scalar hY0 tr
    (fun _ _ f g => PivotalCategoryB.scalarTrace_comp_comm k f g) r
  refine Eq.trans ?_ key.symm
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hconj a.out, D.trace_leftComp_eq_trace_rightComp hY.orth hY.scalar hY0 a r]
  rfl

end DrinfeldCenter

end TensorCat
