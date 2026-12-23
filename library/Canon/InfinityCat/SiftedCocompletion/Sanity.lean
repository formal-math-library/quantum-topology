import Canon.AlgebraicTopology.Quasicategory.AlgebraicTheory
import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.AlgebraicTopology.Quasicategory.Colimit.Sanity
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization.Sanity
import Canon.AlgebraicTopology.Quasicategory.OpDuality
import Canon.InfinityCat.FiniteCoproducts.Sanity
import Canon.InfinityCat.SiftedCocompletion
import Canon.InfinityCat.SiftedColimits.Sanity
import Canon.Lemmas.FoundationalLemmas.GoodTypes.SiftedProduct
import Canon.Lemmas.InfinityCat.ConstantInitialColimit
import Canon.Lemmas.InfinityCat.DiscreteCoproductCriterion
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.OppositeProducts
import Canon.Lemmas.InfinityCat.StrictFinalColimit
import Canon.Lemmas.FurtherNotions.InfinityTests.DiscretePresheaves
import Canon.Lemmas.FurtherNotions.InfinityTests.GeometricRealization
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.JoyalHorn.Dual
import Canon.Lemmas.SSet.MapsToColimitNerve
import Canon.Models.PresheafChain

/-!
# Tests for the sifted cocompletion

The presheaf that is everywhere the point carries finite coproducts to products, over any base.
So does, over the natural numbers, the presheaf with value the point up to a number and empty
beyond it, a product with an empty factor being empty. The presheaf that is everywhere empty does
not over a point, where the empty coproduct is the point and the empty product is the terminal
space. The sifted cocompletion agrees with the models of the opposite in spaces. Presheaves of sets
on a category are members exactly when they preserve finite products, as the representable ones do;
the constant functions on finite sets fail for the union of two sets.

Among the functors preserving sifted colimits are the identity, the constant maps and the square of
a set, and not the map from the natural numbers with a top element to `0 < 1` that is `1` only at
the top. They preserve geometric realisations, which the maps out of a nontrivial finite group do
not, although they preserve filtered colimits.
-/

namespace InfinityCat

namespace SiftedCocompletionSanity

universe w u

open CategoryTheory Limits Simplicial SSet Opposite

/-- The constant presheaf at a space. -/
noncomputable def constPresheaf (C : SSet.{w + 1}) (y : kanComplexNerve.{w} _⦋0⦌) :
    (SSet.presheaves.{w} C) _⦋0⦌ :=
  diagramVertex (const y : C.op ⟶ kanComplexNerve.{w})

/-- A vertex lies in the sifted cocompletion exactly when it preserves finite products: the
sifted cocompletion is the simplicial set of models of the opposite in spaces. -/
theorem eq_models (C : SSet.{w + 1}) :
    siftedCocompletion C = SSet.models C.op kanComplexNerve.{w} := by
  ext d x
  exact Iff.rfl

/-- The opposite of a constant map is constant. -/
theorem opFunctor_map_const {A B : SSet.{u}} (y : B _⦋0⦌) :
    SSet.opFunctor.map (const y : A ⟶ B) = const (opObjEquiv.symm y) := by
  ext d a
  rfl

/-- The presheaf that is everywhere the point carries finite coproducts to products. -/
theorem constPresheaf_point_mem (C : SSet.{w + 1}) :
    constPresheaf C kanComplexNerve.point ∈ (siftedCocompletion C).obj (op ⦋0⦌) := by
  refine (FullSubcomplexSanity.vertex_mem_iff _).2 ?_
  change PreservesFiniteCoproducts (SSet.opFunctor.map (homOfVertex (constPresheaf C _)))
  rw [constPresheaf, homOfVertex_diagramVertex_eq, opFunctor_map_const]
  intro K _ _ p c _
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  have : Quasicategory kanComplexNerve.{w}.op := JoyalHorn.quasicategory_op
  rw [mapsToColimit_iff]
  refine isColimitCocone_of_eq_const_isHomInitial
    ((isHomTerminal_iff_isHomInitial_op _ _).1 GeometricRealizationSanity.isHomTerminal_point)
    (comp_const _ _) _ ?_
  rw [coconeApex_coconeSpaceMap]
  rfl

/-- Maps out of a discrete simplicial set agree when they agree on vertices. -/
theorem hom_ext_of_discrete {A B : SSet.{u}} [A.HasDimensionLT 1] {f g : A ⟶ B}
    (h : ∀ v, f.app (op ⦋0⦌) v = g.app _ v) : f = g := by
  ext d x
  obtain ⟨⟨n⟩⟩ := d
  obtain ⟨v, rfl⟩ := DiscreteDiagram.exists_eq_map_const n x
  exact (NatTrans.naturality_apply f _ v).trans
    ((congrArg _ (h v)).trans (NatTrans.naturality_apply g _ v).symm)

/-- A space without points is strongly initial. -/
theorem isStronglyInitial_of_isEmpty {y : kanComplexNerve.{w} _⦋0⦌}
    (hy : IsEmpty ((y.obj ⟨⟨0⟩⟩).obj _⦋0⦌)) : IsStronglyInitial y := by
  have : kanComplexNerve.{w}.Quasicategory := kanComplexNerve_isQuasicategory
  rw [KanNerveConstColimit.eq_vertexOf y]
  have hA : ∀ n, IsEmpty ((y.obj ⟨⟨0⟩⟩).obj.obj n) := fun n =>
    ⟨fun x => hy.false ((y.obj ⟨⟨0⟩⟩).obj.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)⟩
  have hE : ∀ n, IsEmpty (SSet.emptyK.{w}.obj.obj n) := fun n =>
    inferInstanceAs (IsEmpty PEmpty)
  let f : SSet.emptyK.{w} ⟶ y.obj ⟨⟨0⟩⟩ := ObjectProperty.homMk
    { app := fun n => ↾fun x => (hE n).elim x
      naturality := fun n _ _ => by ext x; exact (hE n).elim x }
  let g : y.obj ⟨⟨0⟩⟩ ⟶ SSet.emptyK.{w} := ObjectProperty.homMk
    { app := fun n => ↾fun x => (hA n).elim x
      naturality := fun n _ _ => by ext x; exact (hA n).elim x }
  have hfg : f ≫ g = 𝟙 _ := ObjectProperty.hom_ext _ (by ext n x; exact (hE n).elim x)
  have hgf : g ≫ f = 𝟙 _ := ObjectProperty.hom_ext _ (by ext n x; exact (hA n).elim x)
  let I : (nerve.edgeMk f).InvStruct :=
    { inv := nerve.edgeMk g
      homInvId := Classical.choice (by
        rw [← nerve.edgeMk_id]
        exact (nerve.nonempty_compStruct_iff _ _ _).2 hfg)
      invHomId := Classical.choice (by
        rw [← nerve.edgeMk_id]
        exact (nerve.nonempty_compStruct_iff _ _ _).2 hgf) }
  have : SSet.Spc.{w}.Quasicategory := kanComplexNerve_isQuasicategory
  exact TruthValues.isStronglyInitial_emptyV.of_invStruct
    (I.map (CoherentNerve.ofNerve (C := Kan.{w})))

/-- In the opposite of the spaces everything that receives an edge from an empty space is
strongly final. -/
theorem isStronglyFinal_of_edge_empty (y : kanComplexNerve.{w}.op _⦋0⦌)
    (e : Edge (opObjEquiv.symm SSet.emptyV.{w}) y) : IsStronglyFinal y := by
  have hy : IsStronglyInitial (opObjEquiv y : kanComplexNerve.{w} _⦋0⦌) :=
    isStronglyInitial_of_isEmpty ⟨fun a =>
      GeometricRealizationSanity.false_of_edge_to_empty (unoppositeEdge e).edge
        (unoppositeEdge e).src_eq (unoppositeEdge e).tgt_eq a
        (inferInstanceAs (IsEmpty PEmpty))⟩
  exact (isStronglyFinal_iff_isStronglyInitial_op y).2 fun n σ hσ => by
    let i := opFunctorCompOpFunctorIso.{w + 1}.app kanComplexNerve.{w}
    obtain ⟨τ, hτ⟩ := hy n (σ ≫ i.hom) (congrArg (i.hom.app (op ⦋0⦌)) hσ)
    exact ⟨τ ≫ i.inv, by rw [reassoc_of% hτ, Iso.hom_inv_id, Category.comp_id]⟩

/-- A member that is not constant: on the natural numbers, whose finite coproducts are the
maxima, the presheaf that is the point up to `k` and empty beyond carries them to products. -/
theorem chain_mem_and_not_constant (k : PresheafChain.N.{w} _⦋0⦌) :
    PresheafChain.chain.app _ k ∈ (siftedCocompletion PresheafChain.N.{w}).obj (op ⦋0⦌) ∧
      ∃ a b, (homOfVertex (PresheafChain.chain.app _ k)).app _ a = kanComplexNerve.point.{w} ∧
        (homOfVertex (PresheafChain.chain.app _ k)).app _ b = SSet.emptyV.{w} := by
  let F := homOfVertex (PresheafChain.chain.app (op ⦋0⦌) k)
  have hpt : ∀ a, PresheafChain.opNum a ≤ PresheafChain.num k →
      F.app (op ⦋0⦌) a = kanComplexNerve.point.{w} := fun a ha =>
    (PresheafChain.homOfVertex_chain_app k a).trans
      (PresheafChain.truthMap_of_above ((PresheafChain.above_bottom_iff k a).2 ha))
  have hem : ∀ a, ¬ PresheafChain.opNum a ≤ PresheafChain.num k →
      F.app (op ⦋0⦌) a = SSet.emptyV.{w} := fun a ha =>
    (PresheafChain.homOfVertex_chain_app k a).trans
      (PresheafChain.truthMap_of_not_above fun h => ha ((PresheafChain.above_bottom_iff k a).1 h))
  let at' : ℕ → PresheafChain.N.{w}.op _⦋0⦌ := fun n => opObjEquiv.symm (nerveEquiv.symm ⟨n⟩)
  have hat : ∀ n, PresheafChain.opNum (at' n) = n := fun n =>
    (congrArg PresheafChain.num (opObjEquiv.apply_symm_apply _)).trans
      (congrArg ULift.down (nerveEquiv.apply_symm_apply _))
  refine ⟨(FullSubcomplexSanity.vertex_mem_iff _).2 ?_, at' 0, at' (PresheafChain.num k + 1),
    hpt _ (by rw [hat]; exact Nat.zero_le _), hem _ (by rw [hat]; omega)⟩
  change PreservesFiniteCoproducts (SSet.opFunctor.map F)
  intro K _ _ p c hc
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  have : Quasicategory kanComplexNerve.{w}.op := JoyalHorn.quasicategory_op
  rw [mapsToColimit_iff]
  by_cases hall : ∀ v, PresheafChain.opNum (opObjEquiv (p.app (op ⦋0⦌) v)) ≤ PresheafChain.num k
  · let i := opFunctorCompOpFunctorIso.{w + 1}.app PresheafChain.N.{w}
    obtain ⟨c₁, hc₁, -, hcol⟩ := mapsToColimit_of_isIso i.hom hc
    have hle : nerveEquiv (coconeApex c₁) ≤ ⟨PresheafChain.num k⟩ :=
      ((isColimitCocone_nerve_iff_isLUB _ c₁).1 hcol).2 (by
        rintro _ ⟨v, rfl⟩
        exact hall v)
    rw [hc₁] at hle
    have hG : p ≫ SSet.opFunctor.map F =
        SSet.const (opObjEquiv.symm kanComplexNerve.point.{w}) := by
      refine hom_ext_of_discrete fun v => ?_
      change opObjEquiv.symm (F.app (op ⦋0⦌) (opObjEquiv (p.app _ v))) = _
      rw [hpt _ (hall v)]
      rfl
    refine isColimitCocone_of_eq_const_isHomInitial
      ((isHomTerminal_iff_isHomInitial_op _ _).1 GeometricRealizationSanity.isHomTerminal_point)
      hG _ ?_
    rw [coconeApex_coconeSpaceMap]
    exact congrArg opObjEquiv.symm (hpt (opObjEquiv (coconeApex c)) hle)
  · push Not at hall
    obtain ⟨v, hv⟩ := hall
    refine isColimitCocone_of_edge_strictlyFinal v (fun y e => ?_) _
    refine isStronglyFinal_of_edge_empty y (Edge.mk e.edge (e.src_eq.trans ?_) e.tgt_eq)
    exact congrArg opObjEquiv.symm (hem (opObjEquiv (p.app (op ⦋0⦌) v)) (not_le.2 hv))

/-- Over the point the presheaf that is everywhere empty does not carry the empty coproduct to
the empty product. -/
theorem constPresheaf_empty_not_mem :
    constPresheaf (Δ[0] : SSet.{w + 1}) GeometricRealizationSanity.emptyVertex ∉
      (siftedCocompletion (Δ[0] : SSet.{w + 1})).obj (op ⦋0⦌) := by
  intro hmem
  have h : PreservesFiniteCoproducts (SSet.opFunctor.map (homOfVertex (constPresheaf
      (Δ[0] : SSet.{w + 1}) GeometricRealizationSanity.emptyVertex))) :=
    (FullSubcomplexSanity.vertex_mem_iff _).1 hmem
  rw [constPresheaf, homOfVertex_diagramVertex_eq, opFunctor_map_const] at h
  let E : SSet.{w + 1} := DiscreteDiagram.sset PEmpty
  have := FiniteCoproductsSanity.finite_const PEmpty.{w + 2}
  have := FiniteCoproductsSanity.hasDimensionLT_one_const PEmpty.{w + 2}
  have hE : IsInitial E := IsInitial.ofUniqueHom
    (fun Z => { app := fun _ => ↾fun e => PEmpty.elim e
                naturality := fun _ _ _ => by ext e; exact PEmpty.elim e })
    fun Z m => by ext d e; exact PEmpty.elim e
  have hT : IsTerminal (Δ[0] : SSet.{w + 1}).op.op :=
    ((stdSimplex.isTerminalObj₀.{w + 1}).isTerminalObj opEquivalence.{w + 1}.functor
      (Δ[0] : SSet.{w + 1})).isTerminalObj opEquivalence.{w + 1}.functor _
  let p : E ⟶ (Δ[0] : SSet.{w + 1}).op.op := hT.from E
  obtain ⟨c, -⟩ := (coconeApex_bijective_of_isInitial hE p).2 (yonedaEquiv (hT.from Δ[0]))
  have hc : SSet.IsColimitCocone c := (isColimitCocone_iff_isHomInitial_of_isInitial hE p c).2
    (SSet.ColimitChecks.isHomInitial_of_isTerminal hT _)
  obtain ⟨c', ha, -, hc'⟩ := h E p c hc
  have h' := (isColimitCocone_iff_isHomInitial_of_isInitial hE _ c').1 hc'
  rw [ha] at h'
  exact GeometricRealizationSanity.not_isHomTerminal_emptyVertex
    ((isHomTerminal_iff_isHomInitial_op _ _).2 h')

/-- A presheaf of sets on a category, read as a presheaf of discrete spaces, is a member exactly
when it preserves finite products. -/
theorem discretePresheaf_mem_iff {I : Type (w + 1)} [Category.{w} I] (G : Iᵒᵖ ⥤ Type w) :
    discretePresheaf G ∈ (siftedCocompletion (nerve I)).obj (op ⦋0⦌) ↔
      Limits.PreservesFiniteProducts G :=
  (FullSubcomplexSanity.vertex_mem_iff _).trans (preservesFiniteCoproducts_discretePresheaf_iff G)

/-- The representable presheaves of a category are members. -/
theorem representable_mem {I : Type (w + 1)} [Category.{w} I] (X : I) :
    discretePresheaf (yoneda.obj X) ∈ (siftedCocompletion (nerve I)).obj (op ⦋0⦌) :=
  (discretePresheaf_mem_iff _).2 inferInstance

/-- The functions with two values on finite sets form a member. -/
theorem functions_mem :
    discretePresheaf functions ∈ (siftedCocompletion (nerve FintypeCat.{0})).obj (op ⦋0⦌) :=
  (FullSubcomplexSanity.vertex_mem_iff _).2 preservesFiniteCoproducts_functions

/-- The constant functions with two values on finite sets do not: those on two sets need not come
from one on their sum. -/
theorem constantFunctions_not_mem :
    discretePresheaf constantFunctions ∉
      (siftedCocompletion (nerve FintypeCat.{0})).obj (op ⦋0⦌) := fun h =>
  not_preservesFiniteCoproducts_constantFunctions ((FullSubcomplexSanity.vertex_mem_iff _).1 h)

/-- The presheaf of sets without elements is not a member: it has no value on the empty set. -/
theorem noFunctions_not_mem :
    discretePresheaf ((Functor.const _).obj PEmpty) ∉
      (siftedCocompletion (nerve FintypeCat.{0})).obj (op ⦋0⦌) := by
  rw [discretePresheaf_mem_iff]
  intro h
  have := ((Types.isTerminalEquivUnique _) (IsTerminal.isTerminalObj ((Functor.const _).obj PEmpty)
    (⊤_ FintypeCat.{0}ᵒᵖ) terminalIsTerminal)).default
  exact this.elim

/-- A functor is a member exactly when it preserves small sifted colimits. -/
theorem diagramVertex_mem_siftedColimitFunctors_iff {A D : SSet.{u}} (F : A ⟶ D) :
    diagramVertex F ∈ (siftedColimitFunctors.{w} A D).obj (op ⦋0⦌) ↔
      PreservesSiftedColimits.{w} F := by
  refine (FullSubcomplexSanity.vertex_mem_iff _).trans ?_
  change PreservesSiftedColimits.{w} (homOfVertex _) ↔ _
  rw [homOfVertex_diagramVertex_eq]

/-- The members preserve geometric realisations. -/
theorem mapsToColimit_of_mem_siftedColimitFunctors {A D : SSet.{u}} {F : A ⟶ D}
    (hF : diagramVertex F ∈ (siftedColimitFunctors.{w} A D).obj (op ⦋0⦌))
    {V : NDelta.{u} 1 ⟶ A} {c : (coconeSpace V) _⦋0⦌} (hc : SSet.IsColimitCocone c) :
    MapsToColimit F c :=
  (diagramVertex_mem_siftedColimitFunctors_iff F).1 hF _ small_nDelta_one isSifted_nDelta_one _ c hc

/-- The identity preserves sifted colimits. -/
theorem id_mem_siftedColimitFunctors (X : SSet.{u}) :
    diagramVertex (𝟙 X) ∈ (siftedColimitFunctors.{w} X X).obj (op ⦋0⦌) := by
  rw [diagramVertex_mem_siftedColimitFunctors_iff]
  intro K hK _ p c hc
  rw [MapsToColimit, Category.comp_id]
  exact ⟨c, by simp, rfl, hc⟩

/-- The constant map at the greatest element of `0 < 1` preserves sifted colimits. -/
theorem const_one_mem_siftedColimitFunctors :
    diagramVertex (nerveMap (monotone_const (α := Fin 2) (c := (1 : Fin 2))).functor) ∈
      (siftedColimitFunctors.{0} (nerve (Fin 2)) (nerve (Fin 2))).obj (op ⦋0⦌) := by
  rw [diagramVertex_mem_siftedColimitFunctors_iff]
  intro K _ hK p c _
  obtain ⟨k₀⟩ := hK.1
  rw [mapsToColimit_nerve_iff_isLUB]
  refine ⟨?_, fun b hb => hb ⟨k₀, rfl⟩⟩
  rintro _ ⟨k, rfl⟩
  exact le_rfl

/-- The monotone map from the natural numbers with a top to `0 < 1` that is `1` only at the
top. -/
noncomputable def atTop : WithTop ℕ →o Fin 2 where
  toFun x := if x = ⊤ then 1 else 0
  monotone' a b h := by
    by_cases hb : b = ⊤
    · simp only [hb, if_true]
      exact Fin.le_last _
    · have ha : a ≠ ⊤ := fun ha => hb (top_le_iff.1 (ha ▸ h))
      simp [ha, hb]

/-- The map that is `1` only at the top does not preserve the colimit of the natural numbers. -/
theorem atTop_not_mem_siftedColimitFunctors :
    diagramVertex (nerveMap atTop.monotone.functor) ∉
      (siftedColimitFunctors.{0} (nerve (WithTop ℕ)) (nerve (Fin 2))).obj (op ⦋0⦌) := by
  rw [diagramVertex_mem_siftedColimitFunctors_iff]
  intro h
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound SiftedColimitsSanity.chain
    (⊤ : WithTop ℕ) fun _ => le_top
  have hlub : SSet.IsColimitCocone c := by
    refine (isColimitCocone_nerve_iff_isLUB _ c).2 ?_
    rw [hc]
    refine ⟨fun _ _ => le_top, fun b hb => ?_⟩
    induction b with
    | top => exact le_rfl
    | coe n =>
      have h' : ((n + 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) := hb ⟨nerveEquiv.symm (n + 1), rfl⟩
      exact absurd (WithTop.coe_le_coe.1 h') (Nat.not_succ_le_self n)
  have h' := (mapsToColimit_nerve_iff_isLUB _ _ c).1
    (h (nerve ℕ) (fun _ => inferInstance) (isSifted_nerve_of_semilatticeSup ℕ) _ c hlub)
  have h1 : atTop (nerveEquiv (coconeApex c)) ≤ 0 := h'.2 (by
    rintro _ ⟨k, rfl⟩
    exact le_of_eq (show (if ((nerveEquiv k : ℕ) : WithTop ℕ) = ⊤ then (1 : Fin 2) else 0) = 0 from
      if_neg WithTop.coe_ne_top))
  rw [hc] at h1
  exact absurd ((if_pos rfl).symm.trans_le h1) (by decide : ¬ (1 : Fin 2) ≤ 0)

/-- The square of a set, `X ↦ X × X`. -/
abbrev square : Type ⥤ Type :=
  Functor.diag Type ⋙ FoundationalLemmas.GoodTypes.prodFunctor

/-- The square of a set preserves small sifted colimits. -/
theorem square_mem_siftedColimitFunctors :
    diagramVertex (nerveMap square) ∈
      (siftedColimitFunctors.{0} (nerve Type) (nerve Type)).obj (op ⦋0⦌) := by
  rw [diagramVertex_mem_siftedColimitFunctors_iff]
  intro K hK hs
  refine (forall_mapsToColimit_nerve_iff_preservesColimitsOfShape.{0, 1} (nerveMap square)).2
    fun g x hg => ?_
  have h : PreservesColimitsOfShape K (nerveMap (Functor.diag Type)) :=
    preservesColimitsOfShape_nerveMap_of_legs.{0, 1} _ fun p a α hα hu b β hβ => by
      obtain ⟨f₁, h₁, h₁'⟩ := hu b.1 (fun k => (β k).1) fun e => congrArg Prod.fst (hβ e)
      obtain ⟨f₂, h₂, h₂'⟩ := hu b.2 (fun k => (β k).2) fun e => congrArg Prod.snd (hβ e)
      exact ⟨(f₁, f₂), fun k => Prod.ext (h₁ k) (h₂ k), fun m hm =>
        Prod.ext (h₁' m.1 fun k => congrArg Prod.fst (hm k))
          (h₂' m.2 fun k => congrArg Prod.snd (hm k))⟩
  exact FoundationalLemmas.GoodTypes.preservesColimitsOfShape_nerveMap_prodFunctor_of_isSifted hs _ _
    (h g x hg)

/-- The square of a set does not preserve all small colimits: two points have four pairs. -/
theorem not_preservesSmallColimits_square :
    ¬ SSet.PreservesSmallColimits.{0} (nerveMap square) := by
  intro h
  have := (preservesFiniteCoproducts_nerveMap_iff_limits.{0, 1} square).1 fun K _ _ =>
    h K (fun _ => inferInstance)
  obtain ⟨⟨j⟩, y, hy⟩ := Types.jointly_surjective _ (isColimitOfPreserves square
    (Types.binaryCoproductColimit PUnit PUnit)) (Sum.inl PUnit.unit, Sum.inr PUnit.unit)
  cases j
  · exact Sum.inl_ne_inr (congrArg Prod.snd hy)
  · exact Sum.inr_ne_inl (congrArg Prod.fst hy)

/-- The homomorphisms out of a finite group of two elements preserve filtered colimits, but not
geometric realisations. -/
theorem groupMaps_not_mem_siftedColimitFunctors :
    diagramVertex (nerveMap (coyoneda.obj (op (GrpCat.of (Multiplicative (ZMod 2)))))) ∉
      (siftedColimitFunctors.{0} (nerve GrpCat.{0}) (nerve Type)).obj (op ⦋0⦌) := by
  rw [diagramVertex_mem_siftedColimitFunctors_iff]
  exact (preservesFilteredColimits_and_not_preservesSiftedColimits _).2

end SiftedCocompletionSanity

end InfinityCat
