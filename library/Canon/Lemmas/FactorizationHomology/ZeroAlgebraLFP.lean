/-
The zero algebra takes its values in the locally finitely presentable categories.
-/
import Canon.Lemmas.FactorizationHomology.ZeroAlgebraMonoidal
import Canon.Lemmas.PrOperad.LFP
import Canon.Lemmas.PrTensor.ModuleCompact
import Canon.PrTensor.LFPOperad

/-!
# The zero algebra in the locally finitely presentable categories

The category with one object and one morphism is locally finitely presentable and its object is
compact, so the zero
algebra is a map from the ∞-category of surfaces to `PrTensor.LFPOp k`.  Over a nontrivial ring
it is not symmetric monoidal there either.

* `PrTensor.PrCat.isLocallyFinitelyPresentable_zeroCat`, `isFinitelyPresentable_zeroCat`: the
  zero category is locally finitely presentable and its object is compact.
* `FactorizationHomology.zeroAlgebraLFP k s`: the zero algebra, as a map to `LFPOp k`.
* `FactorizationHomology.not_isSymMonFunctor_zeroAlgebraLFP`: it is not a symmetric monoidal
  functor.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat

namespace PrTensor

variable (k : Type w) [CommRing k]

namespace PrCat

/-- The category with one object and one morphism is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_zeroCat :
    IsLocallyFinitelyPresentable.{w} (ZeroCat.{w} k) := by
  have := PrTensor.isLocallyFinitelyPresentable_moduleCat.{w} k
  have := Cardinal.fact_isRegular_aleph0.{w}
  exact ((Discrete.opposite PEmpty.{w + 1}).congrLeft
    (E := ModuleCat.{w} k)).isCardinalLocallyPresentable Cardinal.aleph0.{w}

/-- Every object of the category with one object and one morphism is compact: it is initial. -/
theorem isFinitelyPresentable_zeroCat (z : (zero.{w} k).carrier) :
    IsFinitelyPresentable.{w} z := by
  have := Cardinal.fact_isRegular_aleph0.{w}
  have hK : HasCardinalLT (Arrow (Discrete PEmpty.{1})) Cardinal.aleph0.{w} := by
    have : IsEmpty (Arrow (Discrete PEmpty.{1})) := ⟨fun f => f.left.as.elim⟩
    exact (hasCardinalLT_aleph0_iff _).2 inferInstance
  have : ∀ j : Discrete PEmpty.{1},
      IsCardinalPresentable ((Functor.empty.{0} (zero.{w} k).carrier).obj j) Cardinal.aleph0.{w} :=
    fun j => j.as.elim
  exact isCardinalPresentable_of_isColimit' (asEmptyCocone z)
    (IsInitial.ofUniqueHom (fun Y => eqToHom (Subsingleton.elim z Y))
      fun _ _ => Subsingleton.elim _ _) Cardinal.aleph0 hK

end PrCat

namespace PrOp

/-- The simplices in the image of the nerve of pointed finite sets under the map of the zero
categories lie in `LFPOp k`. -/
theorem zeroNerve_app_mem_LFPOp {d : SimplexCategoryᵒᵖ} (x : (NFin.{w + 2}).obj d) :
    (zeroNerve k).app d x ∈ (LFPOp.{w} k).obj d := by
  rw [mem_LFPOp_iff_forall_edge]
  intro e
  rw [← NatTrans.naturality_apply]
  obtain ⟨X, Y, α, hα⟩ : ∃ (X Y : FinPtd.{w + 2}) (α : X ⟶ Y),
      (NFin.{w + 2}).map e.op x = ComposableArrows.mk₁ α :=
    ComposableArrows.mk₁_surjective _
  have hv : (zeroNerve k).app (op ⦋1⦌) (ComposableArrows.mk₁ α) =
      edge ((zeroFunctor k).map α) :=
    congrArg ((CoherentNerve.ofNerve (PrOp.Fam.{w} k)).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [hα, hv, edge_mem_LFPOp_iff]
  exact ⟨fun _ => PrCat.isLocallyFinitelyPresentable_zeroCat k,
    fun _ => PrCat.isLocallyFinitelyPresentable_zeroCat k,
    fun _ _ j => PrCat.isFinitelyPresentable_zeroCat k _⟩

end PrOp

end PrTensor

namespace FactorizationHomology

open PrTensor

variable (k : Type w) [CommRing k]

/-- The zero algebra, as a map from the ∞-category of surfaces to the ∞-operad of locally
finitely presentable `k`-linear categories. -/
noncomputable def zeroAlgebraLFP (s : Bool) : (Mfld2Op.{w + 1} s).1 ⟶ (LFPOp.{w} k : SSet.{w + 2}) :=
  SSet.Subcomplex.lift (zeroAlgebra k s) (by
    rintro d _ ⟨x, rfl⟩
    exact PrOp.zeroNerve_app_mem_LFPOp k _)

/-- The zero algebra with values in `LFPOp k`, followed by the inclusion, is the zero
algebra. -/
theorem zeroAlgebraLFP_ι (s : Bool) : zeroAlgebraLFP k s ≫ (LFPOp.{w} k).ι = zeroAlgebra k s :=
  SSet.Subcomplex.lift_ι _ _

/-- Over a nontrivial ring the zero algebra is not a symmetric monoidal functor to the locally
finitely presentable categories: the zero category is not their unit. -/
theorem not_isSymMonFunctor_zeroAlgebraLFP [Nontrivial k] (s : Bool) :
    ¬ IsSymMonFunctor (Mfld2Op.{w+1} s).2 ((LFPOp.{w} k).ι ≫ PrOp.proj k)
      (zeroAlgebraLFP k s) := by
  intro h
  let S₀ : Surface.{w+1} s := (Surface.plane.{w+1} s).restrict ⊥
  have he : IsCoCartesianEdge (Mfld2Op.{w+1} s).2 (OperadicNerve.edge
      (OperadicNerve.Fam.Hom.ofEmpty (OperadicNerve.Fam.singleObj _ _ S₀))) :=
    OperadicNerve.isCoCartesianEdge_edge_of_isEmpty
      (inferInstanceAs (IsEmpty ((Surface.plane.{w+1} s).restrict ⊥)))
      (fun Z => Surface.nonempty_unique_hom_of_isEmpty S₀ Z) _
  have h' := h.2 _ he
  set e := (zeroAlgebraLFP k s).app _ (OperadicNerve.edge
    (OperadicNerve.Fam.Hom.ofEmpty (OperadicNerve.Fam.singleObj _ _ S₀))) with he_def
  have he₁ : e.1 = PrOp.edge (PrOp.Fam.Hom.ofObj (D := PrCat.zero.{w} k) (Functor.empty _)) :=
    zeroAlgebra_app_ofEmpty k s S₀
  have hV := PrTensor.isLocallyPresentable_moduleCat.{w} k
  let V : Pr.{w, w, w+1} k := ⟨ModuleCat.{w} k⟩
  let x : V.carrier := ModuleCat.of k k
  have hx : PrOp.edge (PrOp.Fam.Hom.ofObj x) ∈ (LFPOp.{w} k).obj (op ⦋1⦌) :=
    (PrOp.edge_mem_LFPOp_iff _).2 ⟨fun i => i.elim0,
      fun _ => PrTensor.isLocallyFinitelyPresentable_moduleCat.{w} k,
      (PrOp.Fam.Hom.isCompact_ofObj_iff _).2 (PrTensorLemmas.isFinitelyPresentable_regular k)⟩
  let g : (LFPOp.{w} k : SSet.{w + 2}) _⦋1⦌ := ⟨PrOp.edge (PrOp.Fam.Hom.ofObj x), hx⟩
  have hs : (LFPOp.{w} k : SSet.{w + 2}).δ 1 g = (LFPOp.{w} k : SSet.{w + 2}).δ 1 e :=
    Subtype.ext ((PrOp.δ_one_edge _).trans
      ((PrOp.δ_one_edge _).symm.trans (congrArg ((PrOp.{w} k).δ 1) he₁.symm)))
  have h₂ : (NFin.{w + 2}).δ 2 PrOp.unitTriangle.{w} =
      ((LFPOp.{w} k).ι ≫ PrOp.proj k).app _ e :=
    (PrOp.δ_two_unitTriangle _).trans (congrArg ((PrOp.proj k).app _) he₁.symm)
  have h₁ : (NFin.{w + 2}).δ 1 PrOp.unitTriangle.{w} =
      ((LFPOp.{w} k).ι ≫ PrOp.proj k).app _ g :=
    PrOp.δ_one_unitTriangle x
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := h'.exists_two_simplex g hs _ h₂ h₁
  exact not_subsingleton k (ModuleCat.subsingleton_of_isZero
    (PrOp.isZero_of_two_simplex_edge_ofObj_zero (Functor.empty _) x σ.1
      ((congrArg Subtype.val hσ₂).trans he₁) (congrArg Subtype.val hσ₁) hσ))

end FactorizationHomology
