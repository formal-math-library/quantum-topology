import Canon.Bridge.Proofs.InfinityCat.PrLTensor.OperatorArrows
import Canon.Bridge.Proofs.InfinityCat.Rigid.OperatorColimits
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.DerivedGeometry.SurfaceTFT.Proofs.BarModel
import Canon.Lemmas.InfinityCat.CatElements.ApexRetraction
import Canon.Lemmas.InfinityCat.KanExtension.ColimitTransport
import Canon.Lemmas.InfinityCat.Proofs.PairAdjunction

/-!
# The functor of two variables at the start of a cone on a bar construction

A cone on the shape of the bar construction in the operad of presentable infinity-categories
carries the two members over `[0]` to its apex by a functor that preserves small colimits in
each of them, when the map of pointed finite sets of that edge forgets neither.

## Main results

* `FieldTheoryResults.SurfaceTFT.exists_productHom_barEdge`: the functor of the edge.
* `FieldTheoryResults.SurfaceTFT.exists_endsPairing`: its factorisation through the two members.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
open InfinityCat InfinityCat.NerveCone InfinityCat.PrLTensor

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

/-- The functor of products of a multilinear map to one member that forgets no variable
preserves colimits separately. -/
theorem preservesColimitsSeparately_productHom {X Y : PresentableFamily.{w, u}} (hY : Y.1 = 1)
    (g : PresentableFamily.toCatFamily X ⟶ PresentableFamily.toCatFamily Y)
    (hm : PresentableFamily.IsMultilinear.{w} g)
    (hidx : ∀ q, CatFamily.index g q ≠ none) :
    PreservesColimitsSeparately.{w} (X := fun i => (X.2 i).carrier) (CatFamily.productHom g) := by
  obtain ⟨n, A⟩ := X
  obtain ⟨m, B⟩ := Y
  obtain rfl : m = 1 := hY
  have hq : ∀ q : Fin n, CatFamily.index g q = some (0 : Fin 1) := fun q => by
    rcases hgq : CatFamily.index g q with _ | k
    · exact absurd hgq (hidx q)
    · exact congrArg some (Subsingleton.elim (α := Fin 1) k 0)
  intro i x
  have key : piSSetInsert i x ≫ CatFamily.productHom g ≫
      piSSetProj (X := fun k => (B k).carrier) 0 =
        piSSetInsert (X := fun q : {q : Fin n // CatFamily.index g q = some (0 : Fin 1)} =>
          (A q.1).carrier) ⟨i, hq i⟩
            (fun q h => x q.1 fun h' => h (Subtype.ext h')) ≫
          CatFamily.operation g (0 : Fin 1) :=
    congrArg (· ≫ CatFamily.operation g (0 : Fin 1)) (piSSetInsert_comp_reindex
      (X := fun q => (A q).carrier) (fun q : {q : Fin n //
        CatFamily.index g q = some (0 : Fin 1)} => q.1) Subtype.val_injective ⟨i, hq i⟩ x)
  have hi := ProductOperators.isIso_piSSetProj_fin_one fun k => (B k).carrier
  refine (congrArg PreservesSmallColimits.{w}
    ((@IsIso.eq_comp_inv _ _ _ _ _ _ hi _ _).2 ((Category.assoc _ _ _).trans key))).mpr ?_
  have := hi
  exact PresentableObj.preservesSmallColimits_comp (hm (0 : Fin 1) _ _)
    (isEquivalence_of_isIso _).preservesSmallColimits

/-- The product of two members is their tensor product. -/
theorem isIso_lift_piSSetProj {ι : Type} {X : ι → SSet.{u}} {i j : ι} (hne : i ≠ j)
    (hall : ∀ l, l = i ∨ l = j) :
    IsIso (lift (piSSetProj i) (piSSetProj j) : piSSet X ⟶ X i ⊗ X j) := by
  classical
  refine ⟨piSSetLift fun l => if h : i = l then fst _ _ ≫ eqToHom (congrArg X h)
    else snd _ _ ≫ eqToHom (congrArg X ((hall l).resolve_left (Ne.symm h)).symm), ?_, ?_⟩
  · refine piSSet_hom_ext fun l => ?_
    rw [Category.assoc, piSSetLift_proj, Category.id_comp]
    split_ifs with h
    · subst h
      rw [eqToHom_refl, Category.comp_id, lift_fst]
    · obtain rfl := (hall l).resolve_left (Ne.symm h)
      rw [eqToHom_refl, Category.comp_id, lift_snd]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, piSSetLift_proj, dif_pos rfl, eqToHom_refl, Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc, lift_snd, piSSetLift_proj, dif_neg hne, eqToHom_refl,
        Category.comp_id, Category.id_comp]

/-- A functor on the product of two members that preserves colimits separately preserves them in
each variable as a functor of two. -/
theorem preservesColimitsInEachVariable_inv_lift {ι : Type} [DecidableEq ι] {X : ι → SSet.{u}}
    {T : SSet.{u}} {φ : piSSet X ⟶ T} (hφ : PreservesColimitsSeparately.{w} φ) {i j : ι}
    (hne : i ≠ j) (hall : ∀ l, l = i ∨ l = j) :
    PreservesColimitsInEachVariable.{w}
      (haveI := isIso_lift_piSSetProj (X := X) hne hall
       inv (lift (piSSetProj i) (piSSetProj j)) ≫ φ) := by
  have := isIso_lift_piSSetProj (X := X) hne hall
  refine ⟨fun y => ?_, fun y => ?_⟩
  · let x : ∀ l, l ≠ i → (X l) _⦋0⦌ := fun l h => ((hall l).resolve_left h).symm ▸ y
    have e : lift (𝟙 (X i)) (SSet.const y) ≫ inv (lift (piSSetProj i) (piSSetProj j)) =
        piSSetInsert i x := by
      rw [IsIso.comp_inv_eq, comp_lift, piSSetInsert_proj_self,
        piSSetInsert_proj_of_ne i x hne.symm]
    rw [← Category.assoc, e]
    exact hφ i x
  · let x : ∀ l, l ≠ j → (X l) _⦋0⦌ := fun l h => ((hall l).resolve_right h).symm ▸ y
    have e : lift (SSet.const y) (𝟙 (X j)) ≫ inv (lift (piSSetProj i) (piSSetProj j)) =
        piSSetInsert j x := by
      rw [IsIso.comp_inv_eq, comp_lift, piSSetInsert_proj_self,
        piSSetInsert_proj_of_ne j x hne]
    rw [← Category.assoc, e]
    exact hφ j x

/-- The edge from the first object of the bar construction to the apex. -/
abbrev barEdge : Edge (X := nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)))
    (barInclusion.{u}.app _ (NDelta.pt fun _ => ⦋0⦌)) apexVertex.{u} :=
  nerve.edgeMk (Join.edge _ (0 : Fin 1))

variable (C : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶ PrLTensor.{w, u})

/-- The map of pointed finite sets of the edge from the first object to the apex forgets
neither point. -/
def ForgetsNoEnd : Prop :=
  ∀ x, (ComposableArrows.hom (proj.app _ (C.app _ (barEdge.{u + 1}).edge)) :
    _ ⟶ _) x ≠ none

variable {C}

/-- The functor of the edge from the first object to the apex is a functor of products that
forgets neither variable. -/
theorem exists_productHom_barEdge (hidx : ForgetsNoEnd C) :
    ∃ o : PresentableFamily.toCatFamily (endsFamily C) ⟶
        PresentableFamily.toCatFamily (vertexFamily (C.app _ (rightVertex _ 0 0))),
      PresentableFamily.IsMultilinear.{w} o ∧ (∀ q, CatFamily.index o q ≠ none) ∧
        ∀ {R : catElements (coneDiagram C) ⟶
            (CatInfty.obj ((coneDiagram C).app _ ⟨apexVertex.{u}⟩)).obj},
          InvertsTransport (coneDiagram C) R →
          AreNaturallyEquivalent (catElements.inclusion (coneDiagram C) apexVertex.{u} ≫ R)
            (𝟙 _) →
          AreNaturallyEquivalent (catElements.inclusion (coneDiagram C)
            (barInclusion.{u}.app _ (NDelta.pt fun _ => ⦋0⦌)) ≫ R)
            (CatFamily.productHom (X := PresentableFamily.toCatFamily (endsFamily C))
              (Y := PresentableFamily.toCatFamily (vertexFamily (C.app _ (rightVertex _ 0 0))))
              o) := by
  obtain ⟨o, ho, hedge, hi⟩ := exists_operatorArrow_toCatInfty
    (C.app _ (barEdge.{u + 1}).edge)
    (x := C.app _ ((nerveMap (Join.inclLeft _ (Fin 1))).app _ (NDelta.pt.{u + 1} fun _ => ⦋0⦌)))
    (y := C.app _ (rightVertex _ 0 0))
    ((SSet.δ_naturality_apply C 1 _).symm.trans (congrArg (C.app _) (barEdge.{u + 1}).src_eq))
    ((SSet.δ_naturality_apply C 0 _).symm.trans (congrArg (C.app _) (barEdge.{u + 1}).tgt_eq))
  refine ⟨o, ho, fun q hq => ?_, fun {R} hR hRi => ?_⟩
  · have hval : ∀ {a : ComposableArrows FinPtd.{u + 1} 1},
        a = ComposableArrows.mk₁ (show FinPtd.of.{u + 1} _ ⟶ FinPtd.of _ from CatFamily.index o) →
          (∀ x, (ComposableArrows.hom a : _ ⟶ _) x ≠ none) → CatFamily.index o q ≠ none := by
      rintro _ rfl h
      exact h q
    exact hval hi hidx hq
  · have : Quasicategory (CatInfty.obj ((coneDiagram C).app _ ⟨apexVertex.{u}⟩)).obj :=
      (CatInfty.obj _).property
    refine (areNaturallyEquivalent_inclusion_comp_of_edge hR barEdge.{u}).trans ?_
    refine ((hRi.comp_left _).trans ?_)
    rw [Category.comp_id]
    refine (congrArg (fun z => AreNaturallyEquivalent z (CatFamily.productHom o)) ?_).mpr
      (areNaturallyEquivalent_refl _)
    have h := (CatTransfer.arrowOfEdge_edge ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj
      (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)))) (ULift.up barEdge.{u}.edge)
        (congrArg ULift.up barEdge.{u}.src_eq) (congrArg ULift.up barEdge.{u}.tgt_eq)).map
          (coneDiagram C))).symm.trans ((congrArg
            (Straightening.arrowOfEdge (C := CatObj.{u})) ?_).trans hedge)
    · exact (Arrow.mk_injective _ _ h :)
    · exact congrArg (toCatInfty.app _) (congrArg (C.app _) (ComposableArrows.ext₁ rfl rfl
        rfl))

/-- A functor on the product of the members over `[0]` that preserves colimits separately
factors through equivalences of the two members by a functor that preserves them in each
variable. -/
theorem exists_endsPairing {ι : Type} [DecidableEq ι] {X : ι → SSet.{u}} {V V' T : SSet.{u}}
    [Quasicategory T] {φ : piSSet X ⟶ T} (hφ : PreservesColimitsSeparately.{w} φ) {i j : ι}
    (hne : i ≠ j) (hall : ∀ l, l = i ∨ l = j) {a : X i ⟶ V} (ha : InfinityCat.IsEquivalence a)
    {b : X j ⟶ V'} (hb : InfinityCat.IsEquivalence b) :
    ∃ H : V ⊗ V' ⟶ T, PreservesColimitsInEachVariable.{w} H ∧
      AreNaturallyEquivalent (lift (piSSetProj i ≫ a) (piSSetProj j ≫ b) ≫ H) φ := by
  have := isIso_lift_piSSetProj (X := X) hne hall
  obtain ⟨qX, qV, a', a₁, a₂⟩ := id ha
  obtain ⟨qY, qV', b', b₁, b₂⟩ := id hb
  have ha' : InfinityCat.IsEquivalence a' := ⟨qV, qX, a, a₂.symm, a₁.symm⟩
  have hb' : InfinityCat.IsEquivalence b' := ⟨qV', qY, b, b₂.symm, b₁.symm⟩
  refine ⟨(a' ⊗ₘ b') ≫ inv (lift (piSSetProj i) (piSSetProj j)) ≫ φ,
    (preservesColimitsInEachVariable_inv_lift hφ hne hall).tensorHom_comp_of_quasicategory
      ha'.preservesSmallColimits hb'.preservesSmallColimits, ?_⟩
  rw [lift_map_assoc, Category.assoc, Category.assoc]
  have e := (((a₁.symm.comp_left (piSSetProj i)).prod_lift
    (b₁.symm.comp_left (piSSetProj j))).comp_right
      (inv (lift (piSSetProj i) (piSSetProj j)) ≫ φ))
  simp only [Category.comp_id] at e
  rwa [← Category.assoc (lift (piSSetProj i) (piSSetProj j)), IsIso.hom_inv_id,
    Category.id_comp] at e

end FieldTheoryResults.SurfaceTFT

end
