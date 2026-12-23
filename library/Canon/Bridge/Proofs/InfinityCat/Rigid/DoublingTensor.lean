import Canon.Bridge.Proofs.InfinityCat.Rigid.Doubling
import Canon.Bridge.Proofs.InfinityCat.Rigid.ExteriorComposite
import Canon.Bridge.Proofs.InfinityCat.Rigid.FoldUniversal
import Canon.Bridge.Proofs.InfinityCat.Rigid.OperatorColimits
import Canon.Bridge.Proofs.InfinityCat.Rigid.PushforwardValues
import Canon.Lemmas.InfinityCat.Proofs.TensorInvariance

/-!
# The tensor product of a doubled section of operators

The members of the transported section at one and two points are the tensor square of those of
the section: the transport at one point is a universal functor of two variables, and through the
projections it is the exterior product of the two inclusions followed by the functor at the fold.

See more: Lurie, *Higher algebra*, Propositions 3.2.4.7 and 4.8.2.18.

## Main results

* `InfinityCat.ProductOperators.Doubling.isSquareData`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

/-- The values of the universe of infinity-categories are infinity-categories. -/
theorem quasicategory_catInfty_obj (x : CatInfty.{u} _⦋0⦌) : (CatInfty.obj x).obj.Quasicategory :=
  (CatInfty.obj x).property

attribute [local instance] quasicategory_catInfty_obj

/-- The properties of six edges of infinity-categories from which a tensor square is built: `φ`
is a bilinear presentable stable functor through the pair `r₀`, `r₁` which after `a₀ ⊗ a₁` is a
stable tensor product, and `β` preserves colimits. -/
def IsSquareData {x y z₀ z₁ z₂ : CatInfty.{u} _⦋0⦌} (r₀ r₁ φ : Edge x y) (a₀ : Edge z₀ y)
    (a₁ : Edge z₁ y) (β : Edge y z₂) : Prop :=
  ∃ Λ : (CatInfty.obj y).obj ⊗ (CatInfty.obj y).obj ⟶ (CatInfty.obj y).obj,
    IsPresentable.{w} (CatInfty.obj y).obj ∧ SSet.IsStableCategory (CatInfty.obj y).obj ∧
    PreservesColimitsInEachVariable.{w} Λ ∧
    AreNaturallyEquivalent (lift (CatInfty.functor r₀).hom (CatInfty.functor r₁).hom ≫ Λ)
      (CatInfty.functor φ).hom ∧
    IsStableTensorProduct.{w}
      (((CatInfty.functor a₀).hom ⊗ₘ (CatInfty.functor a₁).hom) ≫ Λ) ∧
    SSet.PreservesSmallColimits.{w} (CatInfty.functor β).hom

/-- The properties only depend on the underlying edges. -/
theorem IsSquareData.of_edge_eq {x y z₀ z₁ z₂ x' y' z₀' z₁' z₂' : CatInfty.{u} _⦋0⦌}
    {r₀ r₁ φ : Edge x y} {a₀ : Edge z₀ y} {a₁ : Edge z₁ y} {β : Edge y z₂}
    {r₀' r₁' φ' : Edge x' y'} {a₀' : Edge z₀' y'} {a₁' : Edge z₁' y'} {β' : Edge y' z₂'}
    (hr₀ : r₀.edge = r₀'.edge) (hr₁ : r₁.edge = r₁'.edge) (hφ : φ.edge = φ'.edge)
    (ha₀ : a₀.edge = a₀'.edge) (ha₁ : a₁.edge = a₁'.edge) (hβ : β.edge = β'.edge)
    (h : IsSquareData.{w} r₀' r₁' φ' a₀' a₁' β') : IsSquareData.{w} r₀ r₁ φ a₀ a₁ β := by
  obtain rfl : x = x' := r₀.src_eq.symm.trans ((congrArg _ hr₀).trans r₀'.src_eq)
  obtain rfl : y = y' := r₀.tgt_eq.symm.trans ((congrArg _ hr₀).trans r₀'.tgt_eq)
  obtain rfl : z₀ = z₀' := a₀.src_eq.symm.trans ((congrArg _ ha₀).trans a₀'.src_eq)
  obtain rfl : z₁ = z₁' := a₁.src_eq.symm.trans ((congrArg _ ha₁).trans a₁'.src_eq)
  obtain rfl : z₂ = z₂' := β.tgt_eq.symm.trans ((congrArg _ hβ).trans β'.tgt_eq)
  obtain rfl := Edge.ext hr₀
  obtain rfl := Edge.ext hr₁
  obtain rfl := Edge.ext hφ
  obtain rfl := Edge.ext ha₀
  obtain rfl := Edge.ext ha₁
  obtain rfl := Edge.ext hβ
  exact h

namespace ProductOperators

open ExteriorComposite (vertexUp valEdge transportEdge exists_composite exists_operator
  areNaturallyEquivalent_of_compStruct_edges)

/-- A family of two members is the pair of them. -/
theorem eq_pairFamily (C : Fin 2 → PresentableObj.{w, u}) :
    (⟨2, C⟩ : ProductOperators.{w, u}) = pairFamily (C 0) (C 1) :=
  congrArg _ (funext fun i => by fin_cases i <;> rfl)

/-- A family of one member is that member. -/
theorem eq_singleFamily (D : Fin 1 → PresentableObj.{w, u}) :
    (⟨1, D⟩ : ProductOperators.{w, u}) = singleFamily (D 0) :=
  congrArg _ (funext fun i => congrArg D (Subsingleton.elim i 0))

/-- The index of an operator is read off the projection of its edge. -/
theorem indexFunctor_map_eq {X Y : ProductOperators.{w, u}} {f : X ⟶ Y}
    {e : (SimplicialNerve ProductOperators.{w, u}) _⦋1⦌} (he : (edgeOf f).edge = e)
    {g : FinPtd.of.{u + 1} X.1 ⟶ FinPtd.of Y.1}
    (h : proj.{w, u}.app _ e = ComposableArrows.mk₁ g) : indexFunctor.map f = g := by
  subst he
  have h' := (proj_app_edge_ofNerve f).symm.trans h
  exact eq_of_heq (congr_arg_heq (fun F : ComposableArrows FinPtd.{u + 1} 1 => F.hom) h')

variable {s : NFinUp.{u} ⟶ SimplicialNerve ProductOperators.{w, u}}

/-- **The edges of a doubling have the properties of a tensor square.** -/
theorem Doubling.isSquareData (hB : HasUniversalBilinearMaps.{w, u})
    (hs : s ≫ proj = NFin.ofULift)
    (hsI : ∀ e : NFin.{u} _⦋1⦌, NFin.IsInertEdge e →
      IsCoCartesianEdge proj.{w, u} (s.app _ (ULift.up e)))
    (T : PresentableObj.{w, u}) (hT : SSet.IsStableCategory T.carrier)
    (hobj : ∀ n : ℕ, s.app _ (ULift.up (NFin.pt.{u} n)) = object ⟨n, fun _ => T⟩)
    (E : Doubling s) :
    IsSquareData.{w} ((liftedEdge (NFin.rho.{u} 2 0)).map (E.target ≫ forget))
      ((liftedEdge (NFin.rho.{u} 2 1)).map (E.target ≫ forget))
      ((liftedEdge (NFin.fold.{u} 2)).map (E.target ≫ forget))
      ((MapEdge.component (E.incl 0) (E.ι₀_incl 0) (E.ι₁_incl 0)
        (ULift.up (NFin.pt.{u} 1))).map forget)
      ((MapEdge.component (E.incl 1) (E.ι₀_incl 1) (E.ι₁_incl 1)
        (ULift.up (NFin.pt.{u} 1))).map forget)
      ((MapEdge.component E.back E.ι₀_back E.ι₁_back (ULift.up (NFin.pt.{u} 1))).map forget) := by
  have : Quasicategory (SimplicialNerve ProductOperators.{w, u}) :=
    CoherentNerve.quasicategory_simplicialNerve
  let x₂ : NFinUp.{u} _⦋0⦌ := vertexUp (FinPtd.of.{u} 2)
  let x₁ : NFinUp.{u} _⦋0⦌ := vertexUp (FinPtd.of.{u} 1)
  have ht₀ : ∀ n, proj.{w, u}.app _ (E.target.app _ (ULift.up (NFin.pt.{u} n))) =
      NFin.pt.{u + 1} n := fun n =>
    (ConcreteCategory.congr_hom (congr_app E.target_proj (op ⦋0⦌)) ⟨NFin.pt.{u} n⟩).trans
      (ComposableArrows.ext₀ rfl)
  obtain ⟨C₀, C₁, hy₂⟩ : ∃ C₀ C₁, object (pairFamily C₀ C₁) = E.target.app _ x₂ := by
    obtain ⟨C, hC⟩ := exists_object_eq_of_pt (ht₀ 2)
    exact ⟨C 0, C 1, (congrArg object (eq_pairFamily C)).symm.trans hC⟩
  obtain ⟨T₁, hy₁⟩ : ∃ T₁, object (singleFamily T₁) = E.target.app _ x₁ := by
    obtain ⟨D, hD⟩ := exists_object_eq_of_pt (ht₀ 1)
    exact ⟨D 0, (congrArg object (eq_singleFamily D)).symm.trans hD⟩
  have hx₂ : object (pairFamily T T) = s.app _ x₂ :=
    ((congrArg object (eq_pairFamily fun _ => T)).symm.trans (hobj 2).symm)
  have hx₁ : object (singleFamily T) = s.app _ x₁ := (hobj 1).symm
  -- the operators
  obtain ⟨fr₀, hfr₀⟩ := exists_operator (valEdge E.target (FinPtd.rho.{u} 2 0)) hy₂ hy₁
  obtain ⟨fr₁, hfr₁⟩ := exists_operator (valEdge E.target (FinPtd.rho.{u} 2 1)) hy₂ hy₁
  obtain ⟨ff, hff⟩ := exists_operator (valEdge E.target (FinPtd.fold.{u} 2)) hy₂ hy₁
  obtain ⟨fs₀, hfs₀⟩ := exists_operator (valEdge s (FinPtd.rho.{u} 2 0)) hx₂ hx₁
  obtain ⟨fs₁, hfs₁⟩ := exists_operator (valEdge s (FinPtd.rho.{u} 2 1)) hx₂ hx₁
  obtain ⟨fi₀, hfi₀⟩ := exists_operator
    (MapEdge.component (E.incl 0) (E.ι₀_incl 0) (E.ι₁_incl 0) x₁) hx₁ hy₁
  obtain ⟨fi₁, hfi₁⟩ := exists_operator
    (MapEdge.component (E.incl 1) (E.ι₀_incl 1) (E.ι₁_incl 1) x₁) hx₁ hy₁
  obtain ⟨fb, hfb⟩ := exists_operator
    (MapEdge.component E.back E.ι₀_back E.ι₁_back x₁) hy₁ hx₁
  have hH₀ : ι₀ ≫ E.transport = SSet.uliftFunctor.{u + 1}.map NFin.double.{u} ≫ s := by
    rw [E.ι₀_transport, ← Category.assoc, Ulift.ι₀_prismUp, NFin.ι₀_foldHomotopy]
  obtain ⟨Φ, -, ⟨cH⟩, hd⟩ := exists_composite hH₀ E.ι₁_transport E.ι₀_incl E.ι₁_incl
    E.δ_two_inclPrism E.δ_zero_inclPrism E.δ_one_inclPrism
  obtain ⟨fΦ, hfΦ⟩ := exists_operator Φ hx₂ hy₂
  obtain ⟨fH, hfH⟩ := exists_operator
    (transportEdge E.transport hH₀ E.ι₁_transport (FinPtd.of.{u} 1)) hx₂ hy₁
  obtain ⟨d₀, ⟨c₀⟩, ⟨c₀'⟩⟩ := hd 0
  obtain ⟨d₁, ⟨c₁⟩, ⟨c₁'⟩⟩ := hd 1
  obtain ⟨fd₀, hfd₀⟩ := exists_operator d₀ hx₂ hy₁
  obtain ⟨fd₁, hfd₁⟩ := exists_operator d₁ hx₂ hy₁
  have eH := areNaturallyEquivalent_of_compStruct_edges cH hfΦ hff hfH
  have e₀ := (areNaturallyEquivalent_of_compStruct_edges c₀' hfs₀ hfi₀ hfd₀).symm.trans
    (areNaturallyEquivalent_of_compStruct_edges c₀ hfΦ hfr₀ hfd₀)
  have e₁ := (areNaturallyEquivalent_of_compStruct_edges c₁' hfs₁ hfi₁ hfd₁).symm.trans
    (areNaturallyEquivalent_of_compStruct_edges c₁ hfΦ hfr₁ hfd₁)
  -- the projections
  have hρ : ∀ (t : NFinUp.{u} ⟶ SimplicialNerve ProductOperators.{w, u})
      (_ : t ≫ proj = NFin.ofULift) (j : Fin 2),
      proj.{w, u}.app _ (valEdge t (FinPtd.rho.{u} 2 j)).edge = (NFin.rho.{u + 1} 2 j).edge :=
    fun t ht j => (ConcreteCategory.congr_hom (congr_app ht (op ⦋1⦌))
      ⟨(NFin.rho.{u} 2 j).edge⟩).trans (PrLTensor.ofULift_rho 2 j)
  have htI : ∀ a : NFin.{u} _⦋1⦌, NFin.IsInertEdge a →
      IsCoCartesianEdge proj.{w, u} (E.target.app _ (ULift.up a)) := fun a ha =>
    isCoCartesianEdge_app_of_pushforward hsI E.ι₀_transport E.ι₁_transport
      E.isCoCartesianEdge_transport a ha
  obtain ⟨A₀, hA₀, hr₀⟩ := exists_isEquivalence_of_rho fr₀
    (hfr₀ ▸ htI _ (NFin.isInertEdge_rho 2 0)) (0 : Fin 2) (hfr₀ ▸ hρ _ E.target_proj 0)
  obtain ⟨A₁, hA₁, hr₁⟩ := exists_isEquivalence_of_rho fr₁
    (hfr₁ ▸ htI _ (NFin.isInertEdge_rho 2 1)) (1 : Fin 2) (hfr₁ ▸ hρ _ E.target_proj 1)
  obtain ⟨S₀, hS₀, hs₀⟩ := exists_isEquivalence_of_rho fs₀
    (hfs₀ ▸ hsI _ (NFin.isInertEdge_rho 2 0)) (0 : Fin 2) (hfs₀ ▸ hρ _ hs 0)
  obtain ⟨S₁, hS₁, hs₁⟩ := exists_isEquivalence_of_rho fs₁
    (hfs₁ ▸ hsI _ (NFin.isInertEdge_rho 2 1)) (1 : Fin 2) (hfs₁ ▸ hρ _ hs 1)
  -- the functor of two variables
  let V : SSet.{u} := product (singleFamily T₁)
  have hVq : Quasicategory (product (singleFamily T₁)) := hA₀.2.1
  have : Quasicategory (product (singleFamily T)) := hS₀.2.1
  have : Quasicategory (product (singleFamily T₁) ⊗ product (singleFamily T₁) : SSet.{u}) :=
    quasicategory_tensorObj _ _
  have : Quasicategory (C₀.carrier ⊗ C₁.carrier : SSet.{u}) := quasicategory_tensorObj _ _
  have : Quasicategory (product (pairFamily C₀ C₁)) :=
    quasicategory_of_iso (pairProduct C₀ C₁)
  have hA : IsEquivalence (A₀ ⊗ₘ A₁) := by
    rw [MonoidalCategory.tensorHom_def]
    refine (hA₀.whiskerRight _).comp ((congrArg IsEquivalence ?_).mp
      ((hA₁.whiskerRight (product (singleFamily T₁))).iso_comp_iso (β_ _ _) (β_ _ _)))
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> ext d x <;> rfl
  have hL : IsEquivalence (lift (functorOf fr₀) (functorOf fr₁)) := by
    refine ((isEquivalence_of_isIso (pairProduct C₀ C₁).inv).comp
      hA).of_areNaturallyEquivalent ?_
    refine (congrArg (fun q => AreNaturallyEquivalent q _) ?_).mpr
      (hr₀.prod_lift hr₁).symm
    exact (lift_map _ _ _ _)
  obtain ⟨-, -, G, hG₁, hG₂⟩ := id hL
  let Λ := G ≫ functorOf ff
  have hΛ : AreNaturallyEquivalent (lift (functorOf fr₀) (functorOf fr₁) ≫ Λ) (functorOf ff) := by
    simpa only [Category.assoc, Category.id_comp, Λ] using (hG₁.comp_right (functorOf ff)).symm
  have hff' : indexFunctor.map ff = FinPtd.fold.{u + 1} 2 := by
    refine indexFunctor_map_eq hff (Eq.trans (ConcreteCategory.congr_hom
      (congr_app E.target_proj (op ⦋1⦌)) ⟨(NFin.fold.{u} 2).edge⟩) ?_)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hΛc : PreservesColimitsInEachVariable.{w} Λ :=
    preservesColimitsInEachVariable_of_functorOf ff hff' hA₀ hA₁ hr₀ hr₁ hΛ
  -- the universal functor is the exterior product
  have hH : AreNaturallyEquivalent ((pairProduct T T).hom ≫ functorOf fH)
      ((S₀ ⊗ₘ S₁) ≫ (functorOf fi₀ ⊗ₘ functorOf fi₁) ≫ Λ) := by
    have h₁ := ((hΛ.comp_left (functorOf fΦ)).trans eH.symm).symm
    rw [← Category.assoc, comp_lift] at h₁
    have h₂ := h₁.trans (((e₀.symm.trans (hs₀.comp_right _)).prod_lift
      (e₁.symm.trans (hs₁.comp_right _))).comp_right Λ)
    have h₃ := h₂.comp_left (pairProduct T T).hom
    refine (congrArg (AreNaturallyEquivalent _) ?_).mp h₃
    simp only [← Category.assoc]
    refine congrArg (· ≫ Λ) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> ext d x <;> rfl
  have hproj := isIso_piSSetProj_fin_one fun _ : Fin 1 => T₁.carrier
  have hS : IsStableTensorProduct.{w}
      ((S₀ ⊗ₘ S₁) ≫ (functorOf fi₀ ⊗ₘ functorOf fi₁) ≫ Λ) := by
    refine isStableTensorProduct_foldFunctor hB (f := fH) ?_
      (hfH ▸ E.isCoCartesianEdge_transport x₁) hT
      (isEquivalence_of_isIso (inv (piSSetProj (X := fun _ : Fin 1 => T₁.carrier) 0)))
      ((congrArg (AreNaturallyEquivalent _) ?_).mp hH.symm)
    · refine indexFunctor_map_eq hfH ?_
      refine ((SSet.yonedaEquiv_comp _ proj).symm.trans ?_).trans
        ((component_foldHomotopy_ofULift (FinPtd.of.{u} 1)).trans
          (ComposableArrows.ext₁ rfl rfl ?_))
      · rw [Category.assoc, E.transport_proj]
        rfl
      · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
        funext i
        fin_cases i <;> rfl
    · rw [foldFunctor, Category.assoc, Category.assoc]
      exact congrArg _ ((congrArg _ (IsIso.hom_inv_id _)).trans (Category.comp_id _)).symm
  obtain ⟨-, -, G₀, hG₀, hG₀'⟩ := id hS₀
  obtain ⟨-, -, G₁', hG₁₀, hG₁₁⟩ := id hS₁
  have hG₀e : IsEquivalence G₀ := ⟨inferInstance, inferInstance, S₀, hG₀'.symm, hG₀.symm⟩
  have hG₁e : IsEquivalence G₁' := ⟨inferInstance, inferInstance, S₁, hG₁₁.symm, hG₁₀.symm⟩
  have hext : IsStableTensorProduct.{w} ((functorOf fi₀ ⊗ₘ functorOf fi₁) ≫ Λ) := by
    refine ((hS.precomp_equivalence hG₀e).precomp_equivalence_right hG₁e).of_areNaturallyEquivalent
      ?_
    have h := (((hG₀'.comp_left (fst _ _)).prod_lift (hG₁₁.comp_left (snd _ _))).comp_right
      ((functorOf fi₀ ⊗ₘ functorOf fi₁) ≫ Λ))
    rw [Category.comp_id, Category.comp_id, lift_fst_snd, Category.id_comp] at h
    refine (congrArg (AreNaturallyEquivalent · _) ?_).mp h
    simp only [← Category.assoc]
    refine congrArg (· ≫ Λ) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> ext d x <;> rfl
  have hfb' : indexFunctor.map fb = 𝟙 (FinPtd.of.{u + 1} 1) := by
    refine indexFunctor_map_eq hfb ((SSet.yonedaEquiv_comp _ proj).symm.trans ?_)
    rw [Category.assoc, E.back_proj, component_fst_comp]
    exact (nerve.σ_zero_nerveEquiv_symm (FinPtd.of.{u + 1} 1))
  refine IsSquareData.of_edge_eq (r₀' := (edgeOf fr₀).map forget) (r₁' := (edgeOf fr₁).map forget)
    (φ' := (edgeOf ff).map forget) (a₀' := (edgeOf fi₀).map forget)
    (a₁' := (edgeOf fi₁).map forget) (β' := (edgeOf fb).map forget)
    (congrArg (forget.app _) hfr₀.symm) (congrArg (forget.app _) hfr₁.symm)
    (congrArg (forget.app _) hff.symm) (congrArg (forget.app _) hfi₀.symm)
    (congrArg (forget.app _) hfi₁.symm) (congrArg (forget.app _) hfb.symm) ⟨Λ, ?_⟩
  rw [functor_map_edgeOf, functor_map_edgeOf, functor_map_edgeOf, functor_map_edgeOf,
    functor_map_edgeOf, functor_map_edgeOf]
  exact ⟨isPresentable_product_single _, hext.2.1, hΛc, hΛ, hext,
    preservesSmallColimits_functorOf fb hfb'⟩

end ProductOperators

end InfinityCat
