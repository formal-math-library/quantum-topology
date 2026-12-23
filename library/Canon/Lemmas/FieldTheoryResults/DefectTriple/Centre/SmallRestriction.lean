/-
Restriction of actions from small families to the places of an action.
-/
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.PointedActions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.StandardExtension

/-!
# Actions on small families and their restrictions

Every small family is isomorphic to a standard one, so restriction to the standard families is an
equivalence on the maps that keep inert edges and take families of algebra colours to algebra
vertices.  Restriction from the standard families to the places without the pushforward is a
trivial fibration.  So an action on small families is final exactly when its restriction is a
final action without the pushforward (Lurie, *Higher algebra*, 5.3.1).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.smallActions`: the actions on small families.
* `FieldTheoryResults.DefectTriple.exists_restriction_smallActions`: the restriction to standard families.
* `FieldTheoryResults.DefectTriple.exists_partActions_of_smallActions`: the restriction to the places.
* `FieldTheoryResults.DefectTriple.isHomTerminal_smallActions_iff`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {V : SSet.{u}} (q : V ⟶ NFin.{u}) (Alg : Set (V _⦋0⦌)) (b : V _⦋0⦌)

/-- A map on small families keeps inert edges and takes families of algebra colours to algebra
vertices. -/
def IsSmallAction (g : nerve SmallFamily.{u} ⟶ V) : Prop :=
  (∀ e, IsCoCartesianEdge moduleEnvelope ((smallInclusion ≫ nerveMap splitInclusion).app _ e) →
    IsCoCartesianEdge q (g.app _ e)) ∧
  ∀ X : SmallFamily.{u}, IsAlgebraFamily X.obj → g.app (op ⦋0⦌) (nerveEquiv.symm X) ∈ Alg

/-- The actions on `b` on small families. -/
abbrev smallActions : ((ihom (nerve SmallFamily.{u})).obj V).Subcomplex :=
  relativeSections q smallEnvelope (IsSmallAction q Alg)
    (SSet.const (nerveEquiv.symm smallModule.{u}) : Δ[0] ⟶ nerve SmallFamily.{u}) (SSet.const b)

variable {q Alg b}

/-- An isomorphism of small families is inert. -/
theorem isCoCartesianEdge_smallFamily_iso {X Y : SmallFamily.{u}} (f : X ⟶ Y) [IsIso f] :
    IsCoCartesianEdge moduleEnvelope
      ((smallInclusion ≫ nerveMap splitInclusion).app _ (ComposableArrows.mk₁ f)) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨I⟩ := isInvertibleEdge_nerve_mk₁ f
  exact isCoCartesianEdge_of_isInvertibleEdge (p := moduleEnvelope.{u}) (innerFibration_nerveMap _)
    (Edge.mk' _) ⟨(I.map (smallInclusion ≫ nerveMap splitInclusion)).ofEq rfl⟩

/-- A standard family isomorphic to a family of algebra colours is one. -/
theorem isAlgebraFamily_standardise {X : SmallFamily.{u}} (hX : IsAlgebraFamily X.obj) :
    IsAlgebraFamily (standardise.obj X).obj.obj := fun j hj => by
  obtain ⟨l, s, -, hs, -⟩ := (SmallFamily.onPoints (standardIso X).2.inv).exists_fibre_eq hj
  exact hX s hs

/-- The standard family of the module colour is the module colour itself. -/
theorem standardIso_smallModule :
    standardIso smallModule.{u} = ⟨StandardFamily.module, Iso.refl _⟩ :=
  dif_pos StandardFamily.module.{u}.property

/-- Standardising keeps inert edges. -/
theorem isCoCartesianEdge_standardise (e : (nerve SmallFamily.{u}) _⦋1⦌)
    (he : IsCoCartesianEdge moduleEnvelope
      ((smallInclusion ≫ nerveMap splitInclusion).app _ e)) :
    IsCoCartesianEdge moduleEnvelope ((nerveMap (standardInclusion ⋙ isSmall.ι ⋙
      splitInclusion)).app _ ((nerveMap standardise).app _ e)) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let α : standardise.{u} ⋙ standardInclusion ≅ 𝟭 SmallFamily.{u} :=
    NatIso.ofComponents (fun X => (standardIso X).2) fun f => standardCounit.naturality f
  have h := isCoCartesianEdge_app_end (q := moduleEnvelope.{u}) (innerFibration_nerveMap _)
    (InfinityCat.nerveHomotopy α.inv ≫ smallInclusion ≫ nerveMap splitInclusion) e
    (by
      rw [← Category.assoc, ι₀_nerveHomotopy]
      exact he)
    fun k => by
      refine (congrArg (IsCoCartesianEdge moduleEnvelope) ?_).mpr
        (isCoCartesianEdge_smallFamily_iso (α.inv.app (nerveEquiv k)))
      rw [← Category.assoc, SSet.yonedaEquiv_comp, nerveHomotopy_component]
  rw [← Category.assoc, ι₁_nerveHomotopy] at h
  exact h

/-- **Restriction from the small families to the standard ones** is an equivalence of actions. -/
theorem exists_restriction_smallActions (hq : IsCoCartesianFibration q)
    (hAlg : IsPushforwardClosed q Alg) (hb : q.app _ b = NFin.pt 1) :
    ∃ i : (smallActions q Alg b : SSet.{u}) ⟶ (standardActions q Alg b : SSet.{u}),
      i ≫ (standardActions q Alg b).ι = (smallActions q Alg b).ι ≫
          (MonoidalClosed.pre (nerveMap standardInclusion.{u})).app V ∧
        IsEquivalence i := by
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Mono (SSet.const (nerveEquiv.symm smallModule.{u}) :
      (Δ[0] : SSet.{u}) ⟶ nerve SmallFamily.{u}) := stdSimplex.isTerminalObj₀.mono_from _
  have : Mono (SSet.const (nerveEquiv.symm StandardFamily.module.{u}) :
      (Δ[0] : SSet.{u}) ⟶ nerve StandardFamily.{u}) := stdSimplex.isTerminalObj₀.mono_from _
  have : Mono (nerveMap standardInclusion.{u}) := mono_nerveMap_ι _
  have hσm : standardise.{u}.obj smallModule = StandardFamily.module :=
    congrArg Sigma.fst standardIso_smallModule
  have hmk : ∀ (Y : Σ Y : StandardFamily.{u}, Y.obj ≅ smallModule.{u}),
      Y = ⟨StandardFamily.module, Iso.refl _⟩ →
        ComposableArrows.mk₁ Y.2.hom = ComposableArrows.mk₁ (𝟙 smallModule.{u}) := by
    rintro _ rfl
    rfl
  have hHA : ∀ {C : Type u} [Category.{0} C] {F : C ⥤ C} (η : F ⟶ 𝟭 C) (X : C),
      ComposableArrows.mk₁ (η.app X) = ComposableArrows.mk₁ (𝟙 X) →
      fst (Δ[0] : SSet.{u}) Δ[1] ≫ (SSet.const (nerveEquiv.symm X) : _ ⟶ nerve C) =
        (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{u}) ⟶ nerve C) ▷ Δ[1] ≫
          InfinityCat.nerveHomotopy η := fun {C} _ {F} η X hη => by
    have e : (SSet.const (nerveEquiv.symm X) : (Δ[0] : SSet.{u}) ⟶ nerve C) ▷ Δ[1] =
        snd _ _ ≫ lift (SSet.const (nerveEquiv.symm X)) (𝟙 _) := by
      ext d s <;> rfl
    have hc : lift (SSet.const (nerveEquiv.symm X)) (𝟙 Δ[1]) ≫ InfinityCat.nerveHomotopy η =
        SSet.const (nerveEquiv.symm X) := by
      refine SSet.yonedaEquiv.injective ((nerveHomotopy_component η _).trans ?_)
      rw [Equiv.apply_symm_apply, hη]
      exact ((congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
        (nerve C).map θ.op (nerveEquiv.symm X)) (Subsingleton.elim _ (SimplexCategory.σ 0))).trans
          (nerve.σ₀_mk₀_eq X) :).symm
    refine Eq.trans ?_ ((congrArg (· ≫ InfinityCat.nerveHomotopy η) e).trans
      ((Category.assoc _ _ _).trans (congrArg (snd _ Δ[1] ≫ ·) hc))).symm
    exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm
  have hηm : ComposableArrows.mk₁ (standardCounit.{u}.app smallModule) =
      ComposableArrows.mk₁ (𝟙 smallModule.{u}) :=
    hmk _ standardIso_smallModule
  have hηm₁ : ComposableArrows.mk₁ (standardCounitOn.{u}.app StandardFamily.module) =
      ComposableArrows.mk₁ (𝟙 StandardFamily.module.{u}) := by
    have key : ∀ (Y : Σ Y : StandardFamily.{u}, Y.obj ≅ smallModule.{u}),
        Y = ⟨StandardFamily.module, Iso.refl _⟩ →
          ComposableArrows.mk₁ (ObjectProperty.homMk (X := Y.1) (Y := StandardFamily.module)
            Y.2.hom) = ComposableArrows.mk₁ (𝟙 StandardFamily.module.{u}) := by
      rintro _ rfl
      rfl
    exact key _ standardIso_smallModule
  have h := exists_transport_isEquivalence (q := q) (v := smallEnvelope.{u})
    (P := IsSmallAction q Alg)
    (m := (SSet.const (nerveEquiv.symm smallModule.{u}) : Δ[0] ⟶ nerve SmallFamily.{u}))
    (B := SSet.const b) hq
    (j := nerveMap standardInclusion.{u}) (σ := nerveMap standardise.{u})
    (H := InfinityCat.nerveHomotopy standardCounit.{u}) (jA := 𝟙 _)
    (m₁ := (SSet.const (nerveEquiv.symm StandardFamily.module.{u}) :
      Δ[0] ⟶ nerve StandardFamily.{u}))
    (σA := 𝟙 _) (HA := fst _ _) (H₁ := InfinityCat.nerveHomotopy standardCounitOn.{u})
    (HA₁ := fst _ _)
    ((ι₀_nerveHomotopy _).trans rfl) ((ι₁_nerveHomotopy _).trans rfl)
    ((const_comp _ _).trans ((congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans
      (Category.id_comp _).symm))
    ((Category.id_comp _).trans ((congrArg SSet.const
      (ComposableArrows.ext₀ hσm.symm)).trans (const_comp _ _).symm))
    (hHA _ _ hηm)
    ((nerveHomotopy_comp_nerveMap_eq_whiskerRight standardCounitOn.{u} standardInclusion).trans
      (Eq.trans (show _ = InfinityCat.nerveHomotopy
          (Functor.whiskerLeft standardInclusion.{u} standardCounit) from rfl)
        (whiskerRight_nerveMap_comp_nerveHomotopy standardInclusion standardCounit).symm))
    (hHA _ _ hηm₁)
    (((const_comp _ _).trans (congrArg SSet.const hb)).trans
      ((const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))).symm)
    (fun a => by
      refine (congrArg (IsCoCartesianEdge q) ?_).mpr (isCoCartesianEdge_σ hq.1 b)
      rw [← Category.assoc, lift_fst]
      exact congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => V.map θ.op b)
        (Subsingleton.elim _ _))
    (IsStandardAction q Alg)
    (fun f _ hf => ⟨fun e he => hf.1 _ he, fun X hX =>
      Set.mem_of_eq_of_mem (congrArg (f.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
        (hf.2 X.obj hX)⟩)
    (fun f _ hf w => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp, nerveHomotopy_component]
      exact hf.1 _ (isCoCartesianEdge_smallFamily_iso (standardIso (nerveEquiv w)).2.hom))
    (fun g _ hg w => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp, nerveHomotopy_component]
      refine hg.1 _ ?_
      refine (congrArg (IsCoCartesianEdge moduleEnvelope) ?_).mpr
        (isCoCartesianEdge_smallFamily_iso (standardIso (nerveEquiv w).obj).2.hom)
      exact (nerveMap_app_mk₁ _ _).trans (((congrArg ((nerveMap splitInclusion).app _)
        (nerveMap_app_mk₁ isSmall.ι _)).trans (nerveMap_app_mk₁ _ _)).symm))
    (fun g L _ hg h₀ _ hL => ⟨fun e he => by
      refine isCoCartesianEdge_app_end hq.1 L e ?_ hL
      rw [h₀]
      exact hg.1 _ (isCoCartesianEdge_standardise e he), fun X hX => by
      refine Set.mem_of_eq_of_mem ?_ (hAlg _ (hL (nerveEquiv.symm X))
        (Set.mem_of_eq_of_mem ?_ (hg.2 _ (isAlgebraFamily_standardise hX))))
      · exact (δ_zero_component L _).symm
      · exact (δ_one_component L _).trans ((congrArg (fun φ : nerve SmallFamily.{u} ⟶ V =>
          φ.app (op ⦋0⦌) (nerveEquiv.symm X)) h₀).trans
          (congrArg (g.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))⟩)
  rw [Category.id_comp] at h
  exact h

/-- A map between parts has the values of the map that it restricts. -/
theorem coe_app_of_comp_ι {X Y : SSet.{u}} {A : X.Subcomplex} {B : Y.Subcomplex} {f : X ⟶ Y}
    {r : (A : SSet.{u}) ⟶ (B : SSet.{u})} (h : r ≫ B.ι = A.ι ≫ f) (x : (A : SSet.{u}) _⦋0⦌) :
    (r.app _ x).1 = f.app _ x.1 :=
  congrArg (fun g : (A : SSet.{u}) ⟶ Y => g.app (op ⦋0⦌) x) h

/-- The map of a restricted vertex is the restricted map. -/
theorem homVertexEquiv_symm_of_restriction {K K' : SSet.{u}} {j : K' ⟶ K}
    {A : ((ihom K).obj V).Subcomplex} {B : ((ihom K').obj V).Subcomplex}
    {r : (A : SSet.{u}) ⟶ (B : SSet.{u})} (h : r ≫ B.ι = A.ι ≫ (MonoidalClosed.pre j).app V)
    (x : (A : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv K' V).symm (r.app _ x).1 = j ≫ (homVertexEquiv K V).symm x.1 :=
  (congrArg (homVertexEquiv K' V).symm (coe_app_of_comp_ι h x)).trans
    (homVertexEquiv_symm_pre_app j x.1)

/-- An action on small families restricts to an action without the pushforward. -/
theorem exists_partActions_of_smallActions (hq : IsSymmetricMonoidal q)
    (hAlg : IsPushforwardClosed q Alg) (h0 : ∀ x, q.app _ x = NFin.pt 0 → x ∈ Alg)
    (hb : q.app _ b = NFin.pt 1) (z : (smallActions q Alg b : SSet.{u}) _⦋0⦌) :
    ∃ y : (partActions q Alg b : SSet.{u}) _⦋0⦌, (homVertexEquiv _ V).symm y.1 =
      partInclusion ≫ nerveMap standardInclusion ≫ (homVertexEquiv _ V).symm z.1 := by
  obtain ⟨i, hi, -⟩ := exists_restriction_smallActions hq.isCoCartesianFibration hAlg hb
  obtain ⟨r, hr, -⟩ := exists_trivialFibration_standardActions (b := b) hq hAlg h0
  exact ⟨r.app _ (i.app _ z), (homVertexEquiv_symm_of_restriction hr _).trans
    (congrArg (partInclusion ≫ ·) (homVertexEquiv_symm_of_restriction hi z))⟩

/-- **An action on small families is final exactly when its restriction to the places without the
pushforward is.** -/
theorem isHomTerminal_smallActions_iff (hq : IsSymmetricMonoidal q)
    (hAlg : IsPushforwardClosed q Alg) (h0 : ∀ x, q.app _ x = NFin.pt 0 → x ∈ Alg)
    (hb : q.app _ b = NFin.pt 1) (z : (smallActions q Alg b : SSet.{u}) _⦋0⦌)
    (y : (partActions q Alg b : SSet.{u}) _⦋0⦌)
    (hy : (homVertexEquiv _ V).symm y.1 =
      partInclusion ≫ nerveMap standardInclusion ≫ (homVertexEquiv _ V).symm z.1) :
    IsHomTerminal (smallActions q Alg b : SSet.{u}) z ↔
      IsHomTerminal (partActions q Alg b : SSet.{u}) y := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨i, hi, hie⟩ := exists_restriction_smallActions hc hAlg hb
  obtain ⟨r, hr, hrt⟩ := exists_trivialFibration_standardActions (b := b) hq hAlg h0
  have := hie.1
  have : Quasicategory (partActions q Alg b : SSet.{u}) := quasicategory_relativeSections
  have e : r.app _ (i.app _ z) = y := Subtype.ext ((homVertexEquiv _ V).symm.injective
    (((homVertexEquiv_symm_of_restriction hr _).trans (congrArg (partInclusion ≫ ·)
      (homVertexEquiv_symm_of_restriction hi z))).trans hy.symm))
  rw [← isStronglyFinal_iff_isHomTerminal, ← isStronglyFinal_iff_isHomTerminal, ← e]
  refine ⟨fun h => IsStronglyFinal.app_of_trivialFibration hrt ?_, fun h => ?_⟩
  · exact (isStronglyFinal_iff_isStronglyInitial_op _).2
      (hie.op.isStronglyInitial_app ((isStronglyFinal_iff_isStronglyInitial_op _).1 h))
  · exact (isStronglyFinal_iff_isStronglyInitial_op _).2 (hie.op.isStronglyInitial_of_app
      ((isStronglyFinal_iff_isStronglyInitial_op _).1
        (IsStronglyFinal.of_trivialFibration hrt h)))

end FieldTheoryResults.DefectTriple

end
