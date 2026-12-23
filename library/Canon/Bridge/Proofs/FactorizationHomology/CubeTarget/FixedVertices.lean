import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Projection
import Canon.Bridge.Proofs.FactorizationHomology.CubeTarget.PointFamilies
import Canon.Bridge.Proofs.FactorizationHomology.CubeTarget.VertexContractible

/-!
# Fixing the vertices over a chain of pointed sets

Restriction to the vertices is a Kan fibration from the part of the classifying diagram of the
little cubes over a chain of pointed sets to the families of points of the parts over its objects.
These are contractible, so the maps with fixed values at the vertices include into the part over
the chain by a weak equivalence.

## Main definitions

* `InfinityCat.NerveChains.column`: the chain of values at an index of a chain of chains.
* `InfinityCat.LittleCubesOperad.fixedPart n x`: the maps over a chain with fixed vertices.

## Main results

* `InfinityCat.LittleCubesOperad.isWeakEquivalence_fixedPart_ι`
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory MonoidalClosed InfinityCat
  HomotopicalAlgebra SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace CategoryTheory

/-- Functors joined by a transformation with identities as components are equal. -/
theorem Functor.eq_of_app_eq_eqToHom {J C : Type*} [Category J] [Category C] {X Y : J ⥤ C}
    (α : X ⟶ Y) (h : ∀ j, X.obj j = Y.obj j) (hα : ∀ j, α.app j = eqToHom (h j)) : X = Y := by
  refine Functor.ext h fun a b f ↦ ?_
  rw [← hα a, ← cancel_mono (eqToHom (h b)), Category.assoc, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id, ← hα b, α.naturality]

end CategoryTheory

namespace SSet

variable {P S B : SSet.{0}}

/-- The part over a vertex lies over it. -/
theorem overSimplex_ι_snd_comp (p : P ⟶ S) (v : S _⦋0⦌) :
    ((overSimplex p v).ι ≫ snd _ _) ≫ p = SSet.const v :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2.symm.trans
    (congrArg (fun g ↦ S.map (Quiver.Hom.op g) v) (Subsingleton.elim _ _))

/-- The simplex of a constant map is degenerate. -/
theorem yonedaEquiv_const_simplex (v : S _⦋0⦌) (l : ℕ) :
    SSet.yonedaEquiv (SSet.const v : (Δ[l] : SSet.{0}) ⟶ S) =
      S.map (SimplexCategory.const ⦋l⦌ ⦋0⦌ 0).op v :=
  rfl

/-- A map lands in the preimage of the simplices of a vertex when it lies over the vertex. -/
theorem range_le_preimage_ofSimplex (p : P ⟶ S) (v : S _⦋0⦌) (u : B ⟶ P)
    (h : u ≫ p = SSet.const v) :
    Subcomplex.range u ≤ (Subcomplex.ofSimplex v).preimage p := by
  rintro d _ ⟨b, rfl⟩
  exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const d.unop ⦋0⦌ 0,
    (ConcreteCategory.congr_hom (NatTrans.congr_app h d) b).symm⟩

/-- A map into the preimage of the simplices of a vertex lies over the vertex. -/
theorem comp_eq_const_of_range_le (p : P ⟶ S) (v : S _⦋0⦌) (u : B ⟶ P)
    (h : Subcomplex.range u ≤ (Subcomplex.ofSimplex v).preimage p) :
    u ≫ p = SSet.const v :=
  SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun b ↦ by
    obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 (h d ⟨b, rfl⟩)
    exact hg.symm.trans (congrArg (fun g ↦ S.map (Quiver.Hom.op g) v) (Subsingleton.elim _ _))

end SSet

namespace InfinityCat.NerveChains

variable {C : Type} [Category.{0} C] {k : ℕ}

/-- The values at an index of chains of chains. -/
abbrev column (r : Fin (k + 1)) : nerve (Core (ComposableArrows C k)) ⟶ nerve C :=
  nerveMap (Core.inclusion _ ⋙ (evaluation (Fin (k + 1)) C).obj r)

/-- The values at a vertex of the classifying diagram are the columns. -/
theorem toCore_evalVertex (r : Fin (k + 1)) :
    toCore C k ≫ (InfinityCat.core _).ι ≫
        Canon.evalVertex (stdSimplex.obj₀Equiv.symm r) (nerve C) = column r := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans ?_)
  rw [Canon.comp_evalVertex, uncurry_curry]
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun F ↦ ?_
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b f ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  let F' : ComposableArrows (Core (ComposableArrows C k)) d.unop.len := F
  show (F'.obj a).of.map (homOfLE le_rfl) ≫ _ = _
  exact (congrArg (· ≫ _) ((F'.obj a).of.map_id r)).trans (Category.id_comp _)

/-- The column of the constant chain at a chain is constant. -/
theorem const_comp_column (g : Core (ComposableArrows C k)) (r : Fin (k + 1)) {B : SSet.{0}} :
    (SSet.const (X := B) (groupoidNerveVertex g)) ≫ column r =
      SSet.const (ComposableArrows.mk₀ (g.of.obj r) : (nerve C) _⦋0⦌) :=
  (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

/-- A simplex of chains whose columns are constant and which has a point at a chain is constant
at the chain. -/
theorem eq_const_of_column {x : ComposableArrows C k} {l : ℕ}
    (F : ComposableArrows (Core (ComposableArrows C k)) l)
    (h : ∀ r, F ⋙ Core.inclusion _ ⋙ (evaluation (Fin (k + 1)) C).obj r =
      (Functor.const (Fin (l + 1))).obj (x.obj r))
    (a : Fin (l + 1)) (ha : (F.obj a).of = x) :
    F = (Functor.const (Fin (l + 1))).obj ⟨x⟩ := by
  have hobj : ∀ b r, ((F.obj b).of).obj r = x.obj r := fun b r ↦
    CategoryTheory.Functor.congr_obj (h r) b
  have happ : ∀ {b c : Fin (l + 1)} (g : b ⟶ c) r,
      ((Core.inclusion _).map (F.map g)).app r = eqToHom ((hobj b r).trans (hobj c r).symm) :=
    fun {b c} g r ↦ by
      have e := CategoryTheory.Functor.congr_hom (h r) g
      change ((Core.inclusion _).map (F.map g)).app r = _ at e
      rw [e, Functor.const_obj_map]
      exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))
  have hall : ∀ b, (F.obj b).of = x := fun b ↦ by
    rcases le_total a b with hab | hab
    · exact (Functor.eq_of_app_eq_eqToHom ((Core.inclusion _).map (F.map (homOfLE hab)))
        (fun r ↦ _) (happ (homOfLE hab))).symm.trans ha
    · exact (Functor.eq_of_app_eq_eqToHom ((Core.inclusion _).map (F.map (homOfLE hab)))
        (fun r ↦ _) (happ (homOfLE hab))).trans ha
  refine CategoryTheory.Functor.ext (fun b ↦ congrArg Core.mk (hall b)) fun b c g ↦ ?_
  apply (Core.inclusion _).map_injective
  refine NatTrans.ext (funext fun r ↦ ?_)
  refine (happ g r).trans ?_
  erw [Category.id_comp, eqToHom_trans, eqToHom_map, eqToHom_app]
  rfl

/-- A simplex over constant columns and through a chain is constant at the chain. -/
theorem eq_const_of_comp_column {x : ComposableArrows C k} {l : ℕ}
    (G : (Δ[l] : SSet.{0}) ⟶ nerve (Core (ComposableArrows C k)))
    (h : ∀ r, G ≫ column r = SSet.const (ComposableArrows.mk₀ (x.obj r) : (nerve C) _⦋0⦌))
    (i : Fin (l + 1))
    (hi : (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ i) : (Δ[0] : SSet.{0}) ⟶ Δ[l]) ≫ G =
      SSet.const (groupoidNerveVertex ⟨x⟩)) :
    G = SSet.const (groupoidNerveVertex ⟨x⟩) := by
  let F : ComposableArrows (Core (ComposableArrows C k)) l := SSet.yonedaEquiv G
  have hcol : ∀ r, F ⋙ Core.inclusion _ ⋙ (evaluation (Fin (k + 1)) C).obj r =
      (Functor.const (Fin (l + 1))).obj (x.obj r) := fun r ↦ by
    exact (((SSet.yonedaEquiv_comp G (column r)).symm.trans
      (congrArg SSet.yonedaEquiv (h r))).trans (SSet.yonedaEquiv_const_simplex _ l)).trans rfl
  have hpt : (F.obj i).of = x := by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hi (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    have e' := ConcreteCategory.congr_hom (NatTrans.congr_app
      (SSet.yonedaEquiv.symm_apply_apply G).symm (op ⦋0⦌))
      ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ i)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))
    exact congrArg (fun F : ComposableArrows (Core (ComposableArrows C k)) 0 ↦ (F.obj 0).of)
      (e'.symm.trans e)
  refine SSet.yonedaEquiv.injective ((eq_const_of_column F hcol i hpt).trans ?_)
  exact Eq.trans rfl (SSet.yonedaEquiv_const_simplex (groupoidNerveVertex (⟨x⟩ : Core (ComposableArrows C k))) l).symm

end InfinityCat.NerveChains

namespace InfinityCat.LittleCubesOperad

open InfinityCat.NerveChains (column)

variable {n k : ℕ} {x : ComposableArrows FinPtd.{0} k}

/-- Edges over one pointed set are invertible. -/
theorem isInvertibleEdge_of_mem_objectPart {m : ℕ} {e : (LittleCubesOperad n) _⦋1⦌}
    (he : e ∈ (objectPart n m).obj (op ⦋1⦌)) : IsInvertibleEdge (Edge.mk' e) := by
  refine FactorizationHomology.ChainLevels.isInvertibleEdge_of_isIso_proj e ?_
  rw [mem_objectPart_iff.1 he]
  exact inferInstanceAs (IsIso (𝟙 (FinPtd.of.{0} m)))

/-- The chain under the values at a vertex is the column of the chain of chains. -/
theorem evalVertex_proj (r : Fin (k + 1)) :
    (InfinityCat.core _).ι ≫ Canon.evalVertex (stdSimplex.obj₀Equiv.symm r) (LittleCubesOperad n) ≫
        proj n = coreProjection n k ≫ column r := by
  have := InfinityCat.NerveChains.isIso_toCore (C := FinPtd.{0}) (k := k)
  have hc : coreProjection n k ≫ InfinityCat.NerveChains.toCore FinPtd.{0} k =
      coreMap ((ihom (Δ[k] : SSet.{0})).map (proj n)) :=
    (Category.assoc _ _ _).trans
      ((congrArg (coreMap _ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))
  refine Eq.trans ?_ (congrArg (coreProjection n k ≫ ·) (NerveChains.toCore_evalVertex r))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  rw [hc]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact ((congrArg (_ ≫ ·) (Canon.ihom_map_evalVertex (proj n) _)).symm.trans
    (Category.assoc _ _ _).symm).trans (congrArg (· ≫ _) (InfinityCat.coreMap_ι _).symm)

variable (n x) in
/-- The part of the classifying diagram over a chain. -/
abbrev shapePart : ((Δ[0] : SSet.{0}) ⊗
    (InfinityCat.core ((ihom (Δ[k] : SSet.{0})).obj (LittleCubesOperad n)) : SSet.{0})).Subcomplex :=
  overSimplex (coreProjection n k) (groupoidNerveVertex (⟨x⟩ : Core (ComposableArrows FinPtd.{0} k)))

/-- The part over a chain, in the classifying diagram. -/
abbrev shapeInclusion : (shapePart n x : SSet.{0}) ⟶
    (InfinityCat.core ((ihom (Δ[k] : SSet.{0})).obj (LittleCubesOperad n)) : SSet.{0}) :=
  (shapePart n x).ι ≫ snd _ _

variable (n x) in
/-- The parts over the objects of a chain. -/
abbrev objectParts (r : Fin (k + 1)) : (LittleCubesOperad n).Subcomplex :=
  objectPart n (x.obj r).card

/-- Over the chain the values at the vertices lie over its objects. -/
theorem shapeInclusion_evalVertex_proj (r : Fin (k + 1)) :
    (shapeInclusion ≫ restrictVertices (LittleCubesOperad n) k ≫ (InfinityCat.core _).ι ≫
        Canon.evalVertex (vertexSetPoint r) (LittleCubesOperad n)) ≫ proj n =
      (SSet.const (X := (shapePart n x : SSet.{0}))
        (ComposableArrows.mk₀ (x.obj r) : NFin.{0} _⦋0⦌)) := by
  refine (congrArg (· ≫ proj n) (congrArg (shapeInclusion ≫ ·)
    (restrictVertices_evalVertex (X := LittleCubesOperad n) r))).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (shapeInclusion ≫ ·)
    ((Category.assoc _ _ _).trans (evalVertex_proj r)))).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ column r) (SSet.overSimplex_ι_snd_comp _ _)).trans
      (NerveChains.const_comp_column _ r))

variable (n x) in
/-- Restriction to the vertices over a chain. -/
def toVertices : (shapePart n x : SSet.{0}) ⟶ (pointsPart (objectParts n x) : SSet.{0}) :=
  Subcomplex.lift (shapeInclusion ≫ restrictVertices (LittleCubesOperad n) k)
    (range_le_pointsPart _ fun r ↦ range_le_preimage_ofSimplex _ _ _
      ((congrArg (· ≫ proj n) (Category.assoc _ _ _)).trans (shapeInclusion_evalVertex_proj r)))

/-- Restriction to the vertices over a chain is a Kan fibration. -/
theorem fibration_toVertices : Fibration (toVertices n x) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨l, ⟨i⟩⟩ := hj
  refine ⟨fun {u v} sq ↦ ?_⟩
  have hlift : HasLiftingProperty (Λ[l + 1, i] : (Δ[l + 1] : SSet.{0}).Subcomplex).ι
      (restrictVertices (LittleCubesOperad n) k) :=
    (SSet.modelCategoryQuillen.fibration_iff _).1 fibration_restrictVertices _ (by
      simp only [J, MorphismProperty.iSup_iff]
      exact ⟨l, ⟨i⟩⟩)
  have sq' : CommSq (u ≫ shapeInclusion) (Λ[l + 1, i] : (Δ[l + 1] : SSet.{0}).Subcomplex).ι
      (restrictVertices (LittleCubesOperad n) k) (v ≫ (pointsPart (objectParts n x)).ι) :=
    ⟨(Category.assoc _ _ _).trans ((congrArg (u ≫ ·) (Subcomplex.lift_ι _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) sq.w).trans (Category.assoc _ _ _))))⟩
  let z := sq'.lift
  let q : (Λ[l + 1, i] : SSet.{0}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm i, fun h ↦ by
    obtain ⟨c, hc⟩ := exists_ne i
    rcases h.ge (Set.mem_univ c) with ⟨_, hc'⟩ | hc'
    · exact hc hc'.symm
    · exact hc hc'⟩
  have hq : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋l + 1⦌ i) =
      SSet.yonedaEquiv.symm q ≫ (Λ[l + 1, i] : (Δ[l + 1] : SSet.{0}).Subcomplex).ι := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact SSet.stdSimplex.ext _ _ fun _ ↦ rfl
  have hσ : z ≫ coreProjection n k = SSet.const (groupoidNerveVertex ⟨x⟩) := by
    refine NerveChains.eq_const_of_comp_column _ (fun r ↦ ?_) i ?_
    · rw [Category.assoc, ← evalVertex_proj, ← Category.assoc ((InfinityCat.core _).ι),
        ← restrictVertices_evalVertex]
      have e : z ≫ restrictVertices (LittleCubesOperad n) k ≫ (InfinityCat.core _).ι ≫
          Canon.evalVertex (vertexSetPoint r) (LittleCubesOperad n) =
            v ≫ pointsEval (objectParts n x) r :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) sq'.fac_right).trans
          (Category.assoc _ _ _))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ proj n) e).trans
        (comp_eq_const_of_range_le _ _ _ (range_comp_pointsEval_le v r)))
    · rw [hq, Category.assoc, ← Category.assoc _ z, sq'.fac_left, Category.assoc u]
      exact (congrArg (fun a ↦ _ ≫ u ≫ a) (SSet.overSimplex_ι_snd_comp _ _)).trans
        ((congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _))
  refine CommSq.HasLift.mk' ⟨SSet.overPointLift z hσ, ?_, ?_⟩
  · exact SSet.hom_ext_overPoint ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (SSet.overPointLift_snd _ _)).trans sq'.fac_left))
  · refine (cancel_mono (pointsPart (objectParts n x)).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (SSet.overPointLift_snd _ _)).trans sq'.fac_right)

variable (n x) in
/-- The maps over a chain with the objects of the chain as values at the vertices. -/
def fixedPart : (shapePart n x : SSet.{0}).Subcomplex :=
  (SSet.chainsAt (LittleCubesOperad n) fun r ↦ vertex n (x.obj r).card).preimage
    (shapeInclusion ≫ (InfinityCat.core _).ι)

/-- **The maps with fixed vertices model the part over a chain.** -/
theorem isWeakEquivalence_fixedPart_ι : Canon.IsWeakEquivalence (fixedPart n x).ι :=
  have := fibration_toVertices (n := n) (x := x)
  SSet.isWeakEquivalence_preimage_chainsAt_ι
    (fun _ _ he ↦ isInvertibleEdge_of_mem_objectPart he) (fun _ ↦ rlp_objectPart n _)
    shapeInclusion (toVertices n x) (Subcomplex.lift_ι _ _) (fun r ↦ vertex n (x.obj r).card)
    fun _ ↦ vertex_mem_objectPart _

end InfinityCat.LittleCubesOperad

end
