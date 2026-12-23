import Canon.FactorizationHomology.RibbonAlgebra
import Canon.FactorizationHomology.Coefficient.Sanity
import Canon.Lemmas.FactorizationHomology.DiskUnit
import Canon.Lemmas.FactorizationHomology.PresentableCompletion
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IsotopyEquivalence
import Canon.Lemmas.HigherFusion.GappedBoundary.IndExtension
import Canon.Lemmas.TensorCat.SignRibbon
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.PrTensor.IndCompletion.Sanity

/-!
# Tests for the factorization algebra of a ribbon category

The open subsets of a surface:

* the diagram of open subsets sends an open to itself as a surface and an inclusion to its edge
  (`Mfld2Op.opens_app_vertex`, `Mfld2Op.opens_app_edge`), and the restriction of a functor to the
  opens of a surface has its values at these opens (`Mfld2Op.opens_comp_app_vertex`);
* local constancy: an inclusion that is an isotopy equivalence goes to an invertible edge
  (`Mfld2Op.isInvertibleEdge_opens_comp_app`).

The presentable completion of a linear category:

* it is the ind-completion if the category has finite colimits
  (`ComplementaryLemmas.isPresentableCompletion_iff_isIndCompletion`), and an ind-completion with all
  colimits is always one (`ComplementaryLemmas.isPresentableCompletion_of_isIndCompletion`);
* all vector spaces are the presentable completion of the lines, the vector spaces isomorphic to
  the ground field (`ComplementaryLemmas.isPresentableCompletion_lines`), though not an ind-completion
  (`ComplementaryLemmas.not_isIndCompletion_lines`).

Values:

* the plane goes to the presentable completion of the category, and the loop of the rotations of
  the plane to the twist (`IsRibbonFactorizationAlgebra.exists_plane`), so the algebra tells whether
  the twist is trivial (`IsRibbonFactorizationAlgebra.eq_refl`); if the category has finite
  colimits, the plane goes to an ind-completion, as in the source
  (`ComplementaryLemmas.exists_plane_isIndCompletion`);
* a union of planes goes to the value of the disk algebra of the presentable completion
  (`IsRibbonFactorizationAlgebra.app_diskUnion`), and every small surface to a colimit over the
  disks in it (`IsRibbonFactorizationAlgebra.isColimitCocone`).

Non-examples: a functor with the zero category at an empty surface, or at the plane when the
ribbon category is not zero (`not_isRibbonFactorizationAlgebra_of_app_isEmpty_zero`,
`not_isRibbonFactorizationAlgebra_of_app_plane_zero`).

Examples: the factorization homology of the disk algebra of all vector spaces is the factorization
algebra of the finite-dimensional ones (`isRibbonFactorizationAlgebra_fgModuleCat`), and so for the
representations of the group with two elements and a twist that is not trivial
(`isRibbonFactorizationAlgebra_signRepTwist`). It is also the factorization algebra of the lines, a
ribbon category with up to isomorphism one object and only the scalars as morphisms
(`ComplementaryLemmas.isRibbonFactorizationAlgebra_lines`).
-/

namespace ComplementaryLemmas

section Completion

open CategoryTheory CategoryTheory.Limits PrTensor

universe v

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  {B : Type (v + 1)} [Category.{v} B] [Preadditive B] [Linear k B] {I : C ⥤ B} [I.Additive]
  [I.Linear k]

/-- The case of the source: for a category with finite colimits the presentable completion is the
ind-completion. -/
theorem isPresentableCompletion_iff_isIndCompletion [HasFiniteColimits C] :
    IsPresentableCompletion k I ↔ IsIndCompletion I :=
  ⟨fun h => h.1 inferInstance, fun h => ⟨fun _ => h, fun h' => (h' inferInstance).elim⟩⟩

/-- An ind-completion that has all colimits is the presentable completion. -/
theorem isPresentableCompletion_of_isIndCompletion [HasColimitsOfSize.{v, v} B]
    (h : IsIndCompletion I) : IsPresentableCompletion k I :=
  ⟨fun _ => h, fun h' => (h' (hasColimits_ind_of_isIndCompletion h)).elim⟩

/-- The functor of a presentable completion is faithful. -/
theorem IsPresentableCompletion.faithful (h : IsPresentableCompletion k I) : I.Faithful := by
  by_cases hC : HasColimitsOfSize.{v, v} (Ind C)
  · exact (h.1 hC).faithful
  · exact faithful_of_isEquivalence_restrictedYoneda (h.2 hC)

/-- An endomorphism of the identity functor of a presentable completion is determined by its values
on the objects of the category. -/
theorem IsPresentableCompletion.hom_ext (h : IsPresentableCompletion k I) {α β : 𝟭 B ⟶ 𝟭 B}
    (hαβ : ∀ X, α.app (I.obj X) = β.app (I.obj X)) : α = β := by
  by_cases hC : HasColimitsOfSize.{v, v} (Ind C)
  · exact HigherFusion.IndExtension.hom_ext (h.1 hC) (G := 𝟭 _) hαβ
  · exact hom_ext_of_isEquivalence_restrictedYoneda (h.2 hC) hαβ

variable (k)

/-- All vector spaces are the presentable completion of the lines. -/
theorem isPresentableCompletion_lines : IsPresentableCompletion k (isLine k).ι :=
  ⟨fun h => (Lines.not_hasColimits_ind h).elim, fun _ => Lines.isEquivalence_restrictedYoneda k⟩

/-- All vector spaces are not the ind-completion of the lines. -/
theorem not_isIndCompletion_lines : ¬ IsIndCompletion (isLine k).ι := fun h =>
  Lines.not_hasColimits_ind (hasColimits_ind_of_isIndCompletion h)

end Completion

end ComplementaryLemmas

namespace FactorizationHomology

universe u w

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite InfinityCat
open TopologicalSpace PrTensor

section Opens

variable {s : Bool} (M : Surface.{u} s)

/-- An open subset goes to itself, as a surface. -/
theorem Mfld2Op.opens_app_vertex (U : M.OpensCat) :
    (Mfld2Op.opens M).app (op ⦋0⦌) (nerveEquiv.symm U) = Mfld2Op.vertex (M.restrict U.down) := by
  refine Subtype.ext ?_
  refine congrArg ((Mfld2Op.ofNerve s).app (op ⦋0⦌)) ?_
  exact ComposableArrows.ext₀ rfl

/-- An inclusion goes to the edge of the inclusion of surfaces. -/
theorem Mfld2Op.opens_app_edge {U V : M.OpensCat} (f : U ⟶ V) :
    ((Mfld2Op.opens M).app (op ⦋1⦌) (ComposableArrows.mk₁ f)).1 =
      OperadicNerve.edge (Mfld2Op.singleHom (M.homOfLE (leOfHom f.hom))) :=
  congrArg ((CoherentNerve.ofNerve _).app _) (CoherentNerve.mk₁_comp f (opens.functor M))

/-- An inclusion that is an isotopy equivalence goes to an invertible edge of the ∞-category of
surfaces. -/
theorem Mfld2Op.isInvertibleEdge_opens_app {U V : M.OpensCat} (f : U ⟶ V)
    (hf : Surface.IsIsotopyEquivalence (M.homOfLE (leOfHom f.hom))) :
    IsInvertibleEdge (SSet.Edge.mk'
      ((Mfld2Op.opens M).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) := by
  have : SSet.Quasicategory (Mfld2Op.{u} s).1 :=
    OperadicNerve.quasicategory (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)
  have : SSet.InnerFibration (Mfld2Op.{u} s).2 :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _
  obtain ⟨e, he, hinv⟩ := exists_invertible_fibre_edge (q := (Mfld2Op.{u} s).2) (s := NFin.pt 1)
    (Mfld2Op.isInvertibleEdge_edge_singleHom hf) (by
      refine (OperadicNerve.proj_app_edge _).trans
        (Eq.trans ?_ (nerve.σ_zero_nerveEquiv_symm _).symm)
      exact congrArg _ (funext fun i => congrArg some (Subsingleton.elim 0 i)))
  exact (Subtype.ext ((Mfld2Op.opens_app_edge M f).trans he.symm) :
    (Mfld2Op.opens M).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = e) ▸ hinv

variable {V : SSet.{u + 1}}
  (F : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶ V)

/-- The restriction of a functor on surfaces to the open subsets of `M` has at an open subset the
value at that surface. -/
theorem Mfld2Op.opens_comp_app_vertex (U : M.OpensCat) :
    (Mfld2Op.opens M ≫ F).app (op ⦋0⦌) (nerveEquiv.symm U) =
      F.app _ (Mfld2Op.vertex (M.restrict U.down)) :=
  congrArg (F.app (op ⦋0⦌)) (Mfld2Op.opens_app_vertex M U)

/-- Local constancy: the restriction of any functor on surfaces to the open subsets of `M` makes
an inclusion that is an isotopy equivalence invertible. -/
theorem Mfld2Op.isInvertibleEdge_opens_comp_app [SSet.Quasicategory V] {U U' : M.OpensCat}
    (f : U ⟶ U') (hf : Surface.IsIsotopyEquivalence (M.homOfLE (leOfHom f.hom))) :
    IsInvertibleEdge (SSet.Edge.mk'
      ((Mfld2Op.opens M ≫ F).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) :=
  isInvertibleEdge_of_edge_eq (f' := SSet.Edge.mk' _)
    (f := (SSet.Edge.mk' _).map F) rfl
    (IsInvertibleEdge.map (Mfld2Op.isInvertibleEdge_opens_app _ f hf) F)

end Opens

/-- The loop of the rotations of the plane is a 2-simplex of the ∞-category of surfaces. -/
theorem Disk2Op.fullTurnCell_mem_underlying :
    Disk2Op.fullTurnCell.{u}.1 ∈ (underlying (Mfld2Op.{u} false).2).obj (op ⦋2⦌) := by
  refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, ?_⟩
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_ <;>
  · funext (i : Fin 1)
    exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)

section RibbonCategory

variable {k : Type w} [Field k] {C : Type (w + 1)} [Category.{w} C] [EssentiallySmall.{w} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
    (underlying (PrOp.proj.{w} k) : SSet.{w + 2})}

/-- The value at a small surface is a colimit over the disks in it. -/
theorem IsRibbonFactorizationAlgebra.isColimitCocone (h : IsRibbonFactorizationAlgebra k θ F)
    (M : Surface.{w + 1} false) (hM : Small.{w} M) :
    IsColimitCocone (subcomplexOverCocone (Mfld2Op.{w + 1} false).2
        (Disk2Op.{w + 1} false false) (Mfld2Op.vertex M) ≫ F) (F.app _ (Mfld2Op.vertex M)) := by
  obtain ⟨-, B, i₁, i₂, ϑ, I, -, -, -, -, -, 𝔸, -, -, -, hc⟩ := h
  exact hc M hM

/-- The values on unions of planes are those of the disk algebra of the presentable completion of
`C` with the extended twist. -/
theorem IsRibbonFactorizationAlgebra.app_diskUnion (h : IsRibbonFactorizationAlgebra k θ F) :
    ∃ (B : CategoryTheory.Pr.{w, w, w + 1} k) (_ : MonoidalCategory B.carrier)
      (_ : BraidedCategory B.carrier) (ϑ : 𝟭 B.carrier ≅ 𝟭 B.carrier) (I : C ⥤ B.carrier)
      (_ : I.Additive) (_ : I.Linear k)
      (𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k),
      ComplementaryLemmas.IsPresentableCompletion k I ∧ (∀ X, ϑ.hom.app (I.obj X) = I.map (θ.hom.app X)) ∧
        IsDiskAlgebraOf 𝔸 B ϑ ∧
        ∀ (M : Surface.{w + 1} false)
          (hM : Mfld2Op.pt M ∈ (Disk2Op.{w + 1} false false).obj (op ⦋0⦌)),
          (F.app _ (Mfld2Op.vertex M)).1 = 𝔸.app _ ⟨_, hM⟩ := by
  obtain ⟨-, B, i₁, i₂, ϑ, I, hI₁, hI₂, -, hI, hϑ, 𝔸, h𝔸, -, hr, -⟩ := h
  refine ⟨B, i₁, i₂, ϑ, I, hI₁, hI₂, 𝔸, hI, hϑ, h𝔸, fun M hM => ?_⟩
  let v : ((Disk2Op.{w + 1} false false).preimage
      (underlying (Mfld2Op.{w + 1} false).2).ι : SSet.{w + 2}) _⦋0⦌ := ⟨Mfld2Op.vertex M, hM⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) v

/-- Values: the plane goes to the presentable completion of `C`, and the loop of the rotations of
the plane to the twist that extends the one of `C`. -/
theorem IsRibbonFactorizationAlgebra.exists_plane (h : IsRibbonFactorizationAlgebra k θ F) :
    ∃ (B : CategoryTheory.Pr.{w, w, w + 1} k) (ϑ : 𝟭 B.carrier ≅ 𝟭 B.carrier) (I : C ⥤ B.carrier)
      (_ : I.Additive) (_ : I.Linear k), ComplementaryLemmas.IsPresentableCompletion k I ∧
        (∀ X, ϑ.hom.app (I.obj X) = I.map (θ.hom.app X)) ∧
        (F.app _ (Mfld2Op.vertex (Surface.plane.{w + 1} false))).1 = PrOp.pt B ∧
        (F.app _ ⟨Disk2Op.fullTurnCell.1, Disk2Op.fullTurnCell_mem_underlying⟩).1 =
          PrOp.homotopy (PrOp.Fam.twistCell B ϑ) := by
  obtain ⟨-, B, i₁, i₂, ϑ, I, hI₁, hI₂, -, hI, hϑ, 𝔸, h𝔸, -, hr, -⟩ := h
  have he : ((Disk2Op.{w + 1} false false : SSet.{w + 2}).δ 0
      (Disk2Op.embeddingEdge Disk2Op.unitMap)).1 = Mfld2Op.pt (Surface.plane.{w + 1} false) :=
    (Disk2Op.δ_zero_embeddingEdge _).trans rfl
  have hm : Mfld2Op.pt (Surface.plane.{w + 1} false) ∈
      (Disk2Op.{w + 1} false false).obj (op ⦋0⦌) := he ▸ Subtype.prop _
  let v : ((Disk2Op.{w + 1} false false).preimage
      (underlying (Mfld2Op.{w + 1} false).2).ι : SSet.{w + 2}) _⦋0⦌ :=
    ⟨Mfld2Op.vertex (Surface.plane false), hm⟩
  let t : ((Disk2Op.{w + 1} false false).preimage
      (underlying (Mfld2Op.{w + 1} false).2).ι : SSet.{w + 2}) _⦋2⦌ :=
    ⟨⟨Disk2Op.fullTurnCell.1, Disk2Op.fullTurnCell_mem_underlying⟩, Disk2Op.fullTurnCell.2⟩
  have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) v
  have ht := ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋2⦌)) t
  exact ⟨B, ϑ, I, hI₁, hI₂, hI, hϑ, Eq.trans hv (h𝔸.app_pt_plane hm), Eq.trans ht h𝔸.2.2.1⟩

/-- Non-example: the value of a non-zero ribbon category at the plane is not the zero category. -/
theorem not_isRibbonFactorizationAlgebra_of_app_plane_zero (h₁ : 𝟙 (𝟙_ C) ≠ 0)
    (h₀ : (F.app _ (Mfld2Op.vertex (Surface.plane.{w + 1} false))).1 =
      PrOp.pt (PrCat.zero.{w} k)) : ¬ IsRibbonFactorizationAlgebra k θ F := by
  intro h
  obtain ⟨B, ϑ, I, hI₁, hI₂, hI, -, hB, -⟩ := h.exists_plane
  obtain rfl := PrOp.pt_injective (hB.symm.trans h₀)
  have := hI.faithful
  exact h₁ (I.map_injective (Subsingleton.elim _ _))

/-- The factorization algebra of the ribbon category tells whether the twist is trivial. -/
theorem IsRibbonFactorizationAlgebra.eq_refl (h : IsRibbonFactorizationAlgebra k θ F)
    (h' : IsRibbonFactorizationAlgebra k (Iso.refl (𝟭 C)) F) : θ = Iso.refl _ := by
  obtain ⟨B, ϑ, I, hI₁, hI₂, hI, hϑ, hB, ht⟩ := h.exists_plane
  obtain ⟨B', ϑ', I', hI₁', hI₂', hI', hϑ', hB', ht'⟩ := h'.exists_plane
  obtain rfl := PrOp.pt_injective (hB.symm.trans hB')
  have := hI.faithful
  have hc := PrOp.homotopy_injective (ht.symm.trans ht')
  have hid : ϑ'.hom = 𝟙 _ := hI'.hom_ext fun X => (hϑ' X).trans (I'.map_id X)
  ext X
  refine I.map_injective ((hϑ X).symm.trans ?_)
  refine (congrArg (fun a => (PrOp.Fam.Hom.multiIso a).hom.app (fun _ => I.obj X)) hc).trans ?_
  exact (congrArg (fun a => NatTrans.app a (I.obj X)) hid).trans (I.map_id X).symm

/-- Non-example: the value at an empty surface is the unit of `Pr^L_k`, not the zero category. -/
theorem not_isRibbonFactorizationAlgebra_of_app_isEmpty_zero
    {E : Surface.{w + 1} false} [IsEmpty E]
    (h₀ : (F.app _ (Mfld2Op.vertex E)).1 = PrOp.pt (PrCat.zero.{w} k)) :
    ¬ IsRibbonFactorizationAlgebra k θ F := by
  intro h
  obtain ⟨B, i₁, i₂, ϑ, I, -, -, 𝔸, -, -, h𝔸, hval⟩ := h.app_diskUnion
  have hE : Mfld2Op.pt E ∈ (Disk2Op.{w + 1} false false).obj (op ⦋0⦌) :=
    (vertex_mem_fullSubcomplex_iff _).2 fun _ => Surface.IsDiskUnion.of_isEmpty false E
  have he := h𝔸.1.2.2 _ (isCoCartesianEdge_disk2Op_edge_ofEmpty false E)
  let e₀ : (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋1⦌ :=
    ⟨_, edge_ofEmpty_mem_disk2Op false E⟩
  let e := 𝔸.app (op ⦋1⦌) e₀
  have ht : (PrOp.{w} k).δ 0 e = PrOp.pt (PrCat.zero.{w} k) := by
    refine (SSet.δ_naturality_apply 𝔸 0 e₀).symm.trans ?_
    refine Eq.trans (congrArg (𝔸.app _) (Subtype.ext ?_)) ((hval E hE).symm.trans h₀)
    exact OperadicNerve.δ_zero_edge _
  have hs : (PrOp.proj k).app _ ((PrOp.{w} k).δ 1 e) = NFin.pt 0 := by
    refine (congrArg ((PrOp.proj k).app _) (SSet.δ_naturality_apply 𝔸 1 e₀).symm).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h𝔸.1.2.1 _) _).trans
      ((congrArg ((Mfld2Op.{w + 1} false).2.app _) (OperadicNerve.δ_one_edge _)).trans
        (OperadicNerve.proj_ofNerve _ _ _ _ |>.trans
          (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl)))
  obtain ⟨X, Y, g, hg⟩ : ∃ (X Y : PrOp.Fam.{w} k) (g : X ⟶ Y), e = PrOp.edge g :=
    ⟨_, _, PrOp.hom e, (PrOp.edge_hom e).symm⟩
  rw [hg, PrOp.δ_zero_edge] at ht
  obtain rfl := PrOp.vertex_injective ht
  rw [hg, PrOp.δ_one_edge] at hs
  obtain rfl : X = PrOp.Fam.empty k := by
    have hn : X.1 = 0 := congrArg (fun v => (nerveEquiv v).card)
      ((PrOp.proj_app_vertex (PrOp.vertex X)).symm.trans hs)
    obtain ⟨n, c⟩ := X
    obtain rfl : n = 0 := hn
    exact Sigma.ext rfl (heq_of_eq (funext fun i => i.elim0))
  rw [← PrOp.Fam.Hom.ofObj_toObj g] at hg
  exact PrOp.not_isCoCartesianEdge_edge_ofObj_zero _
    ((congrArg (IsCoCartesianEdge (PrOp.proj k)) hg).mp he)

end RibbonCategory

/-- Example: the factorization homology of the disk algebra of the modules over a field, with the
trivial twist, is the factorization algebra of the finite-dimensional vector spaces. -/
theorem isRibbonFactorizationAlgebra_fgModuleCat {k : Type w} [Field k]
    {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
    {F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
      (underlying (PrOp.proj.{w} k) : SSet.{w + 2})}
    (h𝔸 : IsDiskAlgebraOf 𝔸 (PrOp.modules k) (Iso.refl _))
    (hF : IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k) 𝔸 F) :
    IsRibbonFactorizationAlgebra k (Iso.refl (𝟭 (FGModuleCat.{w} k))) F :=
  ⟨TensorCat.isRibbon_refl_of_symmetric, PrOp.modules k, _, _, Iso.refl _, (ModuleCat.isFG k).ι,
    inferInstance, inferInstance, inferInstance,
    ComplementaryLemmas.isPresentableCompletion_of_isIndCompletion
      (isIndCompletion_forget₂_fgModuleCat k), fun _ => rfl, 𝔸, h𝔸, hF⟩

open TensorCat CoendAlgebraLemmas in
/-- Example with a nontrivial twist: the factorization homology of the disk algebra of the
representations of `ℤˣ`, with the action of `-1` as twist, is the factorization algebra of the
finite-dimensional representations. -/
theorem isRibbonFactorizationAlgebra_signRepTwist {k : Type} [Field k]
    {𝔸 : (Disk2Op.{1} false false : SSet.{2}) ⟶ PrOp.{0} k}
    {F : (underlying (Mfld2Op.{1} false).2 : SSet.{2}) ⟶
      (underlying (PrOp.proj.{0} k) : SSet.{2})}
    (h𝔸 : IsDiskAlgebraOf 𝔸 (signReps k) (signRepTwist (ModuleCat.{0} k)))
    (hF : IsSurfaceFactorizationHomology.{1, 0} false false (PrOp.proj k) 𝔸 F) :
    haveI := essentiallySmall_fdRep k ℤˣ
    IsRibbonFactorizationAlgebra k (signRepTwist (FGModuleCat.{0} k)) F :=
  ⟨isRibbon_signRepTwist k, signReps k, _, _, signRepTwist (ModuleCat.{0} k), fdInclusion k ℤˣ,
    inferInstance, inferInstance, braidedFDInclusion k,
    ComplementaryLemmas.isPresentableCompletion_of_isIndCompletion isIndCompletion_fdInclusion,
    fun _ => rfl, 𝔸, h𝔸, hF⟩

end FactorizationHomology

namespace ComplementaryLemmas

section Algebra

open CategoryTheory CategoryTheory.Limits MonoidalCategory InfinityCat PrTensor
open FactorizationHomology

universe v

/-- The case of the source: for a ribbon category with finite colimits the plane goes to an
ind-completion. -/
theorem exists_plane_isIndCompletion {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
    [EssentiallySmall.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteColimits C]
    {θ : 𝟭 C ≅ 𝟭 C} {F : (underlying (Mfld2Op.{v + 1} false).2 : SSet.{v + 2}) ⟶
      (underlying (PrOp.proj.{v} k) : SSet.{v + 2})} (h : IsRibbonFactorizationAlgebra k θ F) :
    ∃ (B : CategoryTheory.Pr.{v, v, v + 1} k) (I : C ⥤ B.carrier), IsIndCompletion I ∧
      (F.app _ (Mfld2Op.vertex (Surface.plane.{v + 1} false))).1 = PrOp.pt B := by
  obtain ⟨B, -, I, hI₁, hI₂, hI, -, hB, -⟩ := h.exists_plane
  exact ⟨B, I, hI.1 inferInstance, hB⟩

/-- Example without finite colimits: the factorization homology of the disk algebra of the modules
over a field, with the trivial twist, is the factorization algebra of the lines, the vector spaces
isomorphic to the ground field. This ribbon category has up to isomorphism one object, and only the
scalars as morphisms. -/
theorem isRibbonFactorizationAlgebra_lines {k : Type v} [Field k]
    {𝔸 : (Disk2Op.{v + 1} false false : SSet.{v + 2}) ⟶ PrOp.{v} k}
    {F : (underlying (Mfld2Op.{v + 1} false).2 : SSet.{v + 2}) ⟶
      (underlying (PrOp.proj.{v} k) : SSet.{v + 2})}
    (h𝔸 : IsDiskAlgebraOf 𝔸 (PrOp.modules k) (Iso.refl _))
    (hF : IsSurfaceFactorizationHomology.{v + 1, v} false false (PrOp.proj k) 𝔸 F) :
    IsRibbonFactorizationAlgebra k (Iso.refl (𝟭 (Lines k))) F :=
  ⟨TensorCat.isRibbon_refl_of_symmetric, PrOp.modules k, _, _, Iso.refl _,
    (isLine k).ι, inferInstance, inferInstance, inferInstance,
    isPresentableCompletion_lines k, fun _ => rfl, 𝔸, h𝔸, hF⟩

end Algebra

end ComplementaryLemmas
