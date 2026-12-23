import Canon.InfinityCat.EnvelopingAlgebra
import Canon.InfinityCat.LinearFunctors.Sanity
import Canon.InfinityCat.DeltaMonoidal.Sanity
import Canon.InfinityCat.TensorPresentable.Sanity
import Canon.InfinityCat.ExteriorProduct.Sanity
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.InitialValuedFunctors
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits
import Canon.Lemmas.InfinityCat.RelativeTensor.Restriction
import Canon.Lemmas.InfinityCat.TrivialDelta
import Canon.Lemmas.InfinityCat.ZeroStableCategory
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# Tests of enveloping algebras and relative centres

* `id_mem_relativeCentre`: the identity is a point of the centre.
* `comp_toAlgebra_of_mem_relativeCentre`: a point of the centre lies over the enveloping algebra,
  not only over the base.
* `splitMono_of_isEnvelopingAlgebra`: the multiplication retracts both sides.
* `exists_isEquivalence_of_isEnvelopingAlgebra`: two enveloping algebras of one algebra have
  equivalent underlying infinity-categories, compatibly with their universal functors.
* `isEnvelopingAlgebra_zero`: the zero algebra is its own enveloping algebra over the zero
  category: the tensor product of zero categories is zero.
* `not_isEnvelopingAlgebra_monoid`: a nontrivial monoid is not its own enveloping algebra, as
  its discrete infinity-category of elements is not stable.

That sheaves on `X ×_k X` form the enveloping algebra of sheaves on `X` is a theorem.
-/

namespace InfinityCat.EnvelopingAlgebraSanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite MonoidNerve

variable {A C T : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {qT : T ⟶ NDelta.{u} 1} {f : A ⟶ C} {hL hR : C ⟶ T} {m : T ⟶ C}

variable (qC qT m) in
/-- The identity lies in the centre. -/
theorem id_mem_relativeCentre :
    homVertexEquiv _ _ (𝟙 (leftModuleOfFunctor qC m)) ∈
      (relativeCentre.{w} qC qT m).obj (op ⦋0⦌) :=
  LinearFunctorsSanity.id_mem qT (leftModuleOfFunctor.toAlgebra qC m)

variable (qC qT m) in
/-- The points of the centre keep the family in the enveloping algebra. -/
theorem comp_toAlgebra_of_mem_relativeCentre {F : leftModuleOfFunctor qC m ⟶ leftModuleOfFunctor qC m}
    (hF : homVertexEquiv _ _ F ∈ (relativeCentre.{w} qC qT m).obj (op ⦋0⦌)) :
    F ≫ leftModuleOfFunctor.toAlgebra qC m = leftModuleOfFunctor.toAlgebra qC m :=
  ((LinearFunctorsSanity.vertex_mem_cocontinuousLinearFunctors_iff _).1 hF).1.1

/-- The multiplication retracts both sides, so no two objects of the algebra have equal images
on either side. -/
theorem splitMono_of_isEnvelopingAlgebra (h : IsEnvelopingAlgebra.{w} p qC qT f hL hR m) :
    IsSplitMono hL ∧ IsSplitMono hR ∧ IsSplitEpi m :=
  ⟨⟨⟨⟨m, h.2.2.1⟩⟩⟩, ⟨⟨⟨m, h.2.2.2.1⟩⟩⟩, ⟨⟨⟨hL, h.2.2.1⟩⟩⟩⟩

/-- Two enveloping algebras of one algebra are equivalent as tensor products. -/
theorem exists_isEquivalence_of_isEnvelopingAlgebra {T' : SSet.{u}} {qT' : T' ⟶ NDelta.{u} 1}
    {hL' hR' : C ⟶ T'} {m' : T' ⟶ C} (h : IsEnvelopingAlgebra.{w} p qC qT f hL hR m)
    (h' : IsEnvelopingAlgebra.{w} p qC qT' f hL' hR' m') :
    ∃ φ : (deltaUnderlying 1 qT : SSet.{u}) ⟶ deltaUnderlying 1 qT',
      SSet.PreservesSmallColimits.{w} φ ∧ IsEquivalence φ := by
  obtain ⟨P, -, hP⟩ := h.2.2.2.2
  obtain ⟨P', -, hP'⟩ := h'.2.2.2.2
  obtain ⟨φ, h₁, h₂, -⟩ := hP.exists_isEquivalence hP'
  exact ⟨φ, h₁, h₂⟩

/-- **A failing example.**  A nontrivial monoid is not its own enveloping algebra over the
trivial one, though the identities retract each other. -/
theorem not_isEnvelopingAlgebra_monoid (M : Type u) [Monoid M] (x : M) (hx : x ≠ 1) :
    ¬ IsEnvelopingAlgebra.{u} (𝟙 (NDelta.{u} 1)) (proj M) (proj M) (unitMap M) (𝟙 _) (𝟙 _)
      (𝟙 _) := by
  rintro ⟨-, -, -, -, P, -, -, hst, -, -⟩
  obtain ⟨z, -, hz⟩ := hst.exists_zero
  have key (y : M) : object M y = z := by
    obtain ⟨v, -⟩ := (trivialFibrations_toUnit_iff_boundary _).1 (hz (object M y)) 0
      { app := fun n => ↾fun a =>
          (show False by have := a.2; simp [boundary_zero] at this).elim
        naturality := fun _ _ _ => by
          ext a; exact (show False by have := a.2; simp [boundary_zero] at this).elim }
    obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ v
    have hp : (proj M).app _ e.edge.1 =
        ComposableArrows.mk₁ (opHom.{u} (𝟙 (⦋1⦌ : SimplexCategory))) := by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (fibre_ι_comp (proj M) (NDelta.corolla 1)) _) e.edge).trans ?_
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    have hs : (nerve (barFunctor.{u} M).Elements).δ 1 e.edge.1 = vertex M (fun _ : Fin 1 => y) :=
      (congrArg Subtype.val e.src_eq).trans (MonoidNerve.vertex_one M fun _ : Fin 1 => y).symm
    have ht := edge_target M _ hs hp
    refine Subtype.ext (Eq.trans ?_ (congrArg Subtype.val e.tgt_eq))
    refine Eq.trans (MonoidNerve.vertex_one M (fun _ : Fin 1 => y)).symm (ht.trans ?_).symm
    refine congrArg (vertex M) (funext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact segProd_succ (fun _ : Fin 1 => y) 0 Nat.one_pos
  exact hx ((element_object M x).symm.trans
    ((congrArg (element M) ((key x).trans (key 1).symm)).trans (element_object M 1)))

section Zero

/-- If the edges in `U` are exactly those of a section `a` of the target, the target is an
isomorphism on `U`. -/
theorem isIso_arrowEnd {N : SSet.{u}} (U : ((ihom (Δ[1] : SSet.{u})).obj N).Subcomplex)
    (a : N ⟶ (ihom (Δ[1] : SSet.{u})).obj N) (ha : a ≫ arrowEnd N 1 = 𝟙 N)
    (hU : ∀ d x, x ∈ U.obj d ↔ x = (arrowEnd N 1 ≫ a).app d x) :
    IsIso (U.ι ≫ arrowEnd N 1) := by
  have hle : Subcomplex.range a ≤ U := by
    rintro d _ ⟨t, rfl⟩
    exact (hU d _).2 (congrArg (a.app d)
      (ConcreteCategory.congr_hom (NatTrans.congr_app ha d) t)).symm
  refine ⟨⟨Subcomplex.lift a hle, ?_, ?_⟩⟩
  · rw [← cancel_mono U.ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    ext d x
    exact ((hU d _).1 x.2).symm
  · rw [Subcomplex.lift_ι_assoc, ha]

/-- Over the point the marked entry of a family is determined. -/
theorem isIso_selfTensored_toOperad :
    IsIso (selfTensored.toOperad (𝟙 (NDelta.{u} 1))) := by
  refine isIso_arrowEnd _ NDelta.markedArrow ?_ fun d x => ?_
  · rw [NDelta.markedArrow, curry_arrowEnd]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [comp_lift, lift_snd, lift_fst]
    exact ι₁_nerveHomotopy _
  · refine ⟨fun h => ?_, fun h => ⟨fun w => isCoCartesianEdge_id _, ?_⟩⟩
    · exact h.2
    · exact h

/-- Over the point the marked first entry of a family is determined. -/
theorem isIso_rightSelfTensored_toOperad :
    IsIso (rightSelfTensored.toOperad (𝟙 (NDelta.{u} 1))) := by
  refine isIso_arrowEnd _ NDelta.markedFirstArrow ?_ fun d x => ?_
  · rw [NDelta.markedFirstArrow, curry_arrowEnd]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [comp_lift, lift_snd, lift_fst]
    exact ι₁_nerveHomotopy _
  · refine ⟨fun h => ?_, fun h => ⟨fun w => isCoCartesianEdge_id _, ?_⟩⟩
    · exact h.2
    · exact h

/-- A fibre of an isomorphism is terminal. -/
noncomputable def isTerminalFibre {X S : SSet.{u}} (π : X ⟶ S) [IsIso π] (s : S _⦋0⦌) :
    Limits.IsTerminal (fibre π s : SSet.{u}) :=
  Limits.IsTerminal.ofUniqueHom
    (fun _ => SSet.const ⟨(inv π).app _ s, (vertex_mem_fibre_iff _ _ _).2 (app_app_inv π s)⟩)
    fun _ _ => fibre_iso_hom_ext π s _ _ _

/-- Every vertex of the fibre over `[0]` of a terminal pair is initial, so a functor that
preserves colimits in each variable takes initial values there. -/
theorem isHomInitial_app_of_isTerminal {X Y E : SSet.{u}} [Quasicategory E]
    (hX : Limits.IsTerminal X) {H : X ⊗ Y ⟶ E} (hH : PreservesColimitsInEachVariable.{u} H)
    (z : (X ⊗ Y) _⦋0⦌) : IsHomInitial E (H.app _ z) := by
  have h := isHomInitial_app_of_preservesSmallColimits (hH.1 z.2)
    (isZeroVertex_of_isTerminal hX z.1).1
  convert h using 1
  exact congrArg (H.app _) (Prod.ext rfl (SSet.const_app_vertex _ _).symm)

/-- A vertex equivalent to an initial one is initial. -/
theorem isHomInitial_of_invertible {E : SSet.{u}} [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{u} (K.obj n)), HasColimitsOfShape K E)
    {f g : Δ[0] ⟶ E} (hf : IsHomInitial E (yonedaEquiv f)) (h : AreNaturallyEquivalent f g) :
    IsHomInitial E (yonedaEquiv g) := by
  have hp : SSet.PreservesSmallColimits.{u} f := by
    have e : f = SSet.const (yonedaEquiv f) :=
      yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
    rw [e]
    exact preservesSmallColimits_const_of_isHomInitial hf
  have hq : SSet.PreservesSmallColimits.{u} g := by
    rw [preservesSmallColimits_iff] at hp ⊢
    obtain ⟨W, W₀, W₁, hW⟩ := h
    intro K hK c x hc
    obtain ⟨d, z, hd, hz⟩ := hE K hK (ι₀ ≫ c ≫ ι₁ ≫ W)
    rw [← W₁]
    exact IsColimitCocone.of_invertibleTransformation hc.1 W hW
      (by rw [W₀]; exact hp K hK c x hc) hz hd
  exact isHomInitial_app_of_preservesSmallColimits hq
    (isZeroVertex_of_isTerminal stdSimplex.isTerminalObj₀ _).1

/-- An invertible edge makes the constant maps at its ends naturally equivalent. -/
theorem areNaturallyEquivalent_const {E : SSet.{u}} {x y : E _⦋0⦌} (e : Edge x y)
    (he : IsInvertibleEdge e) :
    AreNaturallyEquivalent (SSet.const x : Δ[0] ⟶ E) (SSet.const y) := by
  refine ⟨snd _ _ ≫ yonedaEquiv.symm e.edge, ?_, ?_, fun k => ?_⟩
  · rw [ι₀_snd_yonedaEquiv_symm, e.src_eq]
  · rw [ι₁_snd_yonedaEquiv_symm, e.tgt_eq]
  · refine isInvertibleEdge_of_edge_eq (f := e) ?_ he
    show e.edge = SSet.yonedaEquiv _
    rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

/-- The bar construction of the point over itself lies bijectively over the base. -/
theorem isIso_barToBase :
    IsIso (barToBase (𝟙 (NDelta.{u} 1))
      (rightModuleOfFunctor.toAlgebra (𝟙 (NDelta.{u} 1)) (𝟙 _))
      (leftModuleOfFunctor.toAlgebra (𝟙 (NDelta.{u} 1)) (𝟙 _))) := by
  have := isIso_selfTensored_toOperad.{u}
  have := isIso_rightSelfTensored_toOperad.{u}
  have : IsIso (rightModuleOfFunctor.toAlgebra (𝟙 (NDelta.{u} 1)) (𝟙 _)) := by
    unfold rightModuleOfFunctor.toAlgebra; infer_instance
  have : IsIso (leftModuleOfFunctor.toAlgebra (𝟙 (NDelta.{u} 1)) (𝟙 _)) := by
    unfold leftModuleOfFunctor.toAlgebra; infer_instance
  unfold barToBase
  infer_instance

/-- Balanced functors out of the bar construction of the point take initial values. -/
theorem isHomInitial_of_isBalanced {E : SSet.{u}} [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{u} (K.obj n)), HasColimitsOfShape K E)
    {G : Limits.pullback (rightModuleOfFunctor.toAlgebra (𝟙 (NDelta.{u} 1)) (𝟙 _))
        (leftModuleOfFunctor.toAlgebra (𝟙 (NDelta.{u} 1)) (𝟙 _)) ⟶ E}
    (hG : IsBalancedCocontinuous.{u} (𝟙 _) _ _ G) (v : _) :
    IsHomInitial E (G.app (op ⦋0⦌) v) := by
  let r := rightModuleOfFunctor.toAlgebra (𝟙 (NDelta.{u} 1)) (𝟙 _)
  let l := leftModuleOfFunctor.toAlgebra (𝟙 (NDelta.{u} 1)) (𝟙 _)
  let φ := barToBase (𝟙 (NDelta.{u} 1)) r l
  have := isIso_barToBase.{u}
  have : IsIso r := by
    have := isIso_rightSelfTensored_toOperad.{u}
    unfold r rightModuleOfFunctor.toAlgebra; infer_instance
  let z₀ : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  let w : (fibre φ z₀ : SSet.{u}) _⦋0⦌ :=
    ⟨(inv φ).app _ z₀, (vertex_mem_fibre_iff _ _ _).2 (app_app_inv φ z₀)⟩
  obtain ⟨H, hH, hGH⟩ := hG.2
  have hw : IsHomInitial E (G.app _ w.1) := by
    have h := isHomInitial_app_of_isTerminal (isTerminalFibre (r ≫ 𝟙 _) z₀) hH
      ((barEnds (𝟙 _) r l).app _ w)
    have hc := AreNaturallyEquivalent.comp_left hGH.symm (SSet.const w : Δ[0] ⟶ _)
    have := isHomInitial_of_invertible hE
      (by rw [const_comp, SSet.yonedaEquiv_const]; exact h) hc
    rw [const_comp, SSet.yonedaEquiv_const] at this
    exact this
  obtain ⟨n, hn⟩ := nerveEquiv.symm.surjective (φ.app _ v)
  let g : n ⟶ nerveEquiv z₀ := (show (nerveEquiv z₀).unop ⟶ n.unop from fun k =>
    SimplexCategory.const _ _ 0).op
  let ψ : NDelta.{u} 1 ⟶ Limits.pullback r l := inv φ
  let d : (NDelta.{u} 1) _⦋0⦌ := nerveEquiv.symm n
  let c : (NDelta.{u} 1) _⦋0⦌ := nerveEquiv.symm (nerveEquiv z₀)
  let e : Edge (ψ.app _ d) (ψ.app _ c) := Edge.map (nerve.edgeMk g) ψ
  have hv : ψ.app _ d = v :=
    (congrArg (ψ.app _) hn).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id φ) _) v)
  have hz : ψ.app _ c = w.1 := congrArg (ψ.app _) (nerveEquiv.symm_apply_apply z₀)
  have he : IsInvertibleEdge (e.map G) :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' (G.app _ e.edge)) rfl
      (hG.1 _ (isCoCartesianEdge_of_isIso φ _))
  have h := isHomInitial_of_invertible hE (f := SSet.const (G.app _ (ψ.app _ c)))
    (by rw [SSet.yonedaEquiv_const, hz]; exact hw) (areNaturallyEquivalent_const _ he).symm
  rwa [SSet.yonedaEquiv_const, hv] at h

/-- **An example.**  The zero algebra is its own enveloping algebra over the zero category. -/
theorem isEnvelopingAlgebra_zero :
    IsEnvelopingAlgebra.{u} (𝟙 (NDelta.{u} 1)) (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) := by
  obtain ⟨P, hP⟩ := ExteriorProductSanity.isExteriorProduct_point.{u}
  refine ⟨DeltaMonoidalSanity.isDeltaMonoidal_id,
    MonoidalFunctorModuleSanity.isMonoidalFunctor_id _, Category.id_comp _, Category.id_comp _,
    P, hP, ?_⟩
  let T : SSet.{u} := deltaUnderlying 1 (𝟙 (NDelta.{u} 1))
  have hT : Limits.IsTerminal T := isTerminalFibre _ _
  let e : nerve PUnit.{u + 1} ≅ T := ZeroCategory.isTerminalPoint.uniqueUpToIso hT
  have hq := isStableCategory_of_isTerminal hT
  have := hq.quasicategory
  have hTi (z : T _⦋0⦌) : IsHomInitial T z := (isZeroVertex_of_isTerminal hT z).1
  have hpres {Z : SSet.{u}} (f : Z ⟶ T) : SSet.PreservesSmallColimits.{u} f := by
    rw [hT.hom_ext f (SSet.const (e.hom.app _ (nerveEquiv.symm PUnit.unit)))]
    exact preservesSmallColimits_const_of_isHomInitial (hTi _)
  have hbal : IsBalancedCocontinuous.{u} (𝟙 _) _ _ P := by
    refine ⟨fun s _ => ?_, hT.from _, ⟨fun _ => hpres _, fun _ => hpres _⟩, ?_⟩
    · refine isInvertibleEdge_of_edge_eq (f := Edge.id (T.δ 1 (P.app _ s))) ?_
        (isInvertibleEdge_id _)
      exact SSet.yonedaEquiv.symm.injective (hT.hom_ext _ _)
    · rw [hT.hom_ext (barEnds _ _ _ ≫ hT.from _)]
      exact areNaturallyEquivalent_refl _
  refine (isStableRelativeTensor_iff hbal).2 ⟨⟨inferInstance, ?_⟩, hq, fun E _ hEp hEs => ?_⟩
  · exact (TensorPresentableSanity.exists_isPresentableRelativeTo_iff T).1
      (let ⟨κ, hκ, h⟩ := (TensorPresentableSanity.exists_isPresentableRelativeTo_iff _).2
        ZeroCategory.isPresentable.{u}
      ⟨κ, hκ, TensorPresentableSanity.isPresentableRelativeTo_of_iso e h⟩)
  obtain ⟨z, hz, -⟩ := hEs.exists_zero
  have hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{u} (K.obj n)), HasColimitsOfShape K E :=
    fun _ hK => hasColimitsOfShape_of_isCocomplete hEp.1 hK
  have hc : SSet.PreservesSmallColimits.{u} (SSet.const z : T ⟶ E) :=
    preservesSmallColimits_const_of_isHomInitial hz
  let x : (cocontinuousFunctors.{u} T E : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv T E (SSet.const z), (mem_cocontinuousFunctors_iff _).2
      (by rwa [Equiv.symm_apply_apply])⟩
  refine isEquivalence_of_initialValued ⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩
    ⟨((balancedRestriction hbal E).app _ x).1,
      (vertex_mem_fullSubcomplex_iff _).1 ((balancedRestriction hbal E).app _ x).2⟩
    (fun F hF a => ?_) (fun F hF b => ?_) (balancedRestriction hbal E)
  · exact isHomInitial_app_of_preservesSmallColimits
      ((mem_cocontinuousFunctors_iff F).1 ((vertex_mem_fullSubcomplex_iff _).2 hF)) (hTi a)
  · exact isHomInitial_of_isBalanced hE hF b

end Zero

end InfinityCat.EnvelopingAlgebraSanity
