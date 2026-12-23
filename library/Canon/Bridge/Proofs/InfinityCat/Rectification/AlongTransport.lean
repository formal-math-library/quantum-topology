/-
Moving the values of slice sections along a natural isomorphism of functors.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.AlongSections
import Canon.Bridge.Proofs.InfinityCat.Rectification.Transformations
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Slice sections along isomorphic functors

For an isomorphism `θ : G ≅ G'` of functors a slice section along `G` and its image along `θ`
have values at the identities joined by an invertible transformation over the inverse of `θ`: the
values at the arrows `θ` and at the identities, read over a category with two isomorphic objects.

## Main results

* `InfinityCat.Rectification.exists_transformation_alongMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Rectification

noncomputable section

variable {I : Type u} [Category.{0} I] {V : SSet.{u}} {q : V ⟶ nerve I} {A : Type u}
  [Category.{0} A] {G G' : A ⥤ I}

/-- Two isomorphic objects. -/
abbrev IsoPair : Type u := Codiscrete (ULift.{u} (Fin 2))

variable (θ : G ≅ G')

/-- The target at an object of the pair. -/
def pairTarget : Fin 2 → (A ⥤ I)
  | 0 => G'
  | 1 => G

/-- The isomorphism from `G` to the target at an object of the pair. -/
def pairIso : ∀ b : Fin 2, G ≅ pairTarget (G := G) (G' := G') b
  | 0 => θ
  | 1 => Iso.refl G

/-- The two functors as a functor on the pair. -/
def pairFunctor : IsoPair.{u} ⥤ (A ⥤ I) where
  obj b := pairTarget (G := G) (G' := G') b.as.down
  map {b c} _ := (pairIso θ b.as.down).inv ≫ (pairIso θ c.as.down).hom
  map_id _ := Iso.inv_hom_id _
  map_comp _ _ := by simp

/-- The isomorphisms out of `G`, as arrows to the two functors. -/
def pairArrow :
    CategoryTheory.Prod.snd IsoPair.{u} A ⋙ G ⟶ Functor.uncurry.obj (pairFunctor θ) where
  app y := (pairIso θ y.1.as.down).hom.app y.2
  naturality y y' g := by
    have key : ∀ {T T' : A ⥤ I} (e : G ≅ T) (e' : G ≅ T') {a a' : A} (k : a ⟶ a'),
        G.map k ≫ e'.hom.app a' = e.hom.app a ≫ (e.inv ≫ e'.hom).app a ≫ T'.map k := by
      intro T T' e e' a a' k
      simp
    exact key (pairIso θ _) (pairIso θ _) g.2

/-- Over one object of the pair the functor on the product is the target there. -/
theorem pairFunctor_map_id (c : Fin 2) {a a' : A} (k : a ⟶ a') :
    ((pairIso θ c).inv ≫ (pairIso θ c).hom).app a ≫ (pairTarget (G := G) (G' := G') c).map k =
      (pairTarget (G := G) (G' := G') c).map k := by
  simp

/-- The invertible edge of the pair. -/
def pairEdge : (nerve IsoPair.{u}) _⦋1⦌ :=
  ComposableArrows.mk₁
    (Codiscrete.iso (Codiscrete.mk (ULift.up 0)) (Codiscrete.mk (ULift.up 1))).hom

theorem isEquivalenceEdge_pairEdge : IsEquivalenceEdge_o (Edge.mk' pairEdge.{u}) := by
  let a : IsoPair.{u} := Codiscrete.mk (ULift.up 0)
  let b : IsoPair.{u} := Codiscrete.mk (ULift.up 1)
  let f : a ⟶ b := (Codiscrete.iso a b).hom
  let g : b ⟶ a := (Codiscrete.iso a b).inv
  obtain ⟨h₁⟩ := (nerve.nonempty_compStruct_iff f g (𝟙 a)).2 rfl
  obtain ⟨h₂⟩ := (nerve.nonempty_compStruct_iff g f (𝟙 b)).2 rfl
  rw [nerve.edgeMk_id] at h₁ h₂
  exact isEquivalenceEdge_of_edge_eq (e := nerve.edgeMk f) rfl ⟨⟨nerve.edgeMk g, h₁, h₂⟩⟩

variable {B : SSet.{u}} (M : B ⟶ (sectionsAlong q G : SSet.{u}))

/-- The values at the identities of a simplex and of its image are joined by an invertible
transformation over the inverse of the isomorphism. -/
theorem exists_transformation_alongMap [Quasicategory V] :
    ∃ h : B ⊗ Δ[1] ⟶ V, ι₀ ≫ h = M ≫ alongMap q θ.hom ≫ alongToTotal q G' ∧
      ι₁ ≫ h = M ≫ alongToTotal q G ∧ IsInvertibleTransformation h ∧
      ∀ v, q.app _ (track h v) = ComposableArrows.mk₁
        (θ.inv.app (((M ≫ alongBase q G).app _ v : ComposableArrows A 0).obj 0)) := by
  let h : B ⊗ Δ[1] ⟶ V := lift (snd _ _ ≫ SSet.yonedaEquiv.symm pairEdge) (fst _ _ ≫ M) ≫
    alongEval q (pairArrow θ)
  have hend : ∀ (c : Fin 2) (Δ : SimplexCategoryᵒᵖ),
      (SSet.yonedaEquiv.symm pairEdge.{u}).app Δ (stdSimplex.const 1 c Δ) =
        (Functor.const _).obj (Codiscrete.mk (ULift.up c)) := fun c Δ =>
    CategoryTheory.Functor.hext (fun _ => by fin_cases c <;> rfl)
      fun _ _ _ => heq_of_eq (Subsingleton.elim _ _)
  have hedge : (SSet.yonedaEquiv.symm pairEdge.{u}).app (op ⦋1⦌)
      (stdSimplex.objMk₁ (n := 1) 1) = pairEdge := by
    refine (congrArg ((SSet.yonedaEquiv.symm pairEdge).app (op ⦋1⦌))
      (show stdSimplex.objMk₁ (n := 1) 1 = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) from
        stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl)).trans ?_
    exact (yonedaEquiv_symm_app_objEquiv_symm _ _).trans ((nerve _).map_id_apply _ _)
  have hM : ∀ v : B _⦋0⦌, M.app _ (B.σ 0 v) = (sectionsAlong q G : SSet.{u}).σ 0 (M.app _ v) :=
    fun v => σ_naturality_apply M 0 v
  refine ⟨h, ?_, ?_, (isInvertibleTransformation_iff_edges h).2 fun v => ?_, fun v => ?_⟩
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    show (alongEval q (pairArrow θ)).app Δ
      ((SSet.yonedaEquiv.symm pairEdge).app Δ (stdSimplex.const 1 0 Δ), M.app Δ x) = _
    rw [hend]
    refine congrArg ((M.app Δ x).1.2.sect.app Δ) (Subtype.ext (Prod.ext rfl ?_))
    refine chain_ext rfl (CategoryTheory.Functor.hext (fun _ => rfl)
      fun l l' g => heq_of_eq (pairFunctor_map_id θ _ _)) fun l => ?_
    refine Eq.trans ?_ (congrArg (eqToHom _ ≫ · ≫ eqToHom _)
      (shift_hom θ.hom (M.app Δ x).1.1 _ l).symm)
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact ((Category.comp_id _).trans (Category.comp_id _)).symm
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    show (alongEval q (pairArrow θ)).app Δ
      ((SSet.yonedaEquiv.symm pairEdge).app Δ (stdSimplex.const 1 1 Δ), M.app Δ x) = _
    rw [hend]
    refine congrArg ((M.app Δ x).1.2.sect.app Δ) (Subtype.ext (Prod.ext rfl ?_))
    refine Eq.trans ?_ (congrArg ((nerveMap (idArrow I)).app Δ) (M.app Δ x).2)
    refine chain_ext rfl (CategoryTheory.Functor.hext (fun _ => rfl)
      fun l l' g => heq_of_eq (pairFunctor_map_id θ _ _)) fun l => ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · let ψ : nerve IsoPair.{u} ⟶ V :=
      lift (𝟙 _) (SSet.const (M.app _ v)) ≫ alongEval q (pairArrow θ)
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
      (isEquivalenceEdge_mk'_app isEquivalenceEdge_pairEdge ψ)
    show (alongEval q (pairArrow θ)).app (op ⦋1⦌)
        (pairEdge, (SSet.const (M.app _ v)).app (op ⦋1⦌) pairEdge) =
      (alongEval q (pairArrow θ)).app (op ⦋1⦌)
        ((SSet.yonedaEquiv.symm pairEdge).app _ (stdSimplex.objMk₁ 1), M.app _ (B.σ 0 v))
    rw [hedge, hM]
    refine congrArg (fun w => (alongEval q (pairArrow θ)).app (op ⦋1⦌) (pairEdge, w)) ?_
    exact congrArg (fun k => (sectionsAlong q G : SSet.{u}).map k _)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  · show q.app _ ((alongEval q (pairArrow θ)).app (op ⦋1⦌)
      ((SSet.yonedaEquiv.symm pairEdge).app _ (stdSimplex.objMk₁ 1), M.app _ (B.σ 0 v))) = _
    rw [hedge, hM]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (alongEval_comp (p := q) (pairArrow θ))
      (op ⦋1⦌)) _).trans ?_
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine (congrArg₂ (· ≫ ·) (Category.comp_id _)
      ((congrArg G.map ((M.app _ v).1.1.map_id 0)).trans (G.map_id _))).trans ?_
    exact Category.comp_id _

end

end InfinityCat.Rectification
