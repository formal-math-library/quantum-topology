import Canon.AlgebraicTopology.Quasicategory.Cosmos.Embedding
import Canon.AlgebraicTopology.Quasicategory.Cosmos.InfinityCosmos.Axioms
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete

universe w w' v u

open CategoryTheory Limits Simplicial SimplicialCategory Opposite MonoidalCategory
  HomotopicalAlgebra

namespace SSet

/-- Flexible weights are projectively cofibrant: `∅ → W` lifts against every `p : G ⟶ H` whose
components have the right lifting property against all boundary inclusions `∂Δ[n] ↪ Δ[n]`. -/
theorem IsFlexibleWeight.hasLiftingProperty {J : Type w} [Category.{w'} J]
    [∀ a b : J, HasCoproductsOfShape (a ⟶ b) SSet.{v}] {W : J ⥤ SSet.{v}}
    (hW : IsFlexibleWeight W) {G H : J ⥤ SSet.{v}} (p : G ⟶ H)
    (hp : ∀ (a : J) (n : ℕ), HasLiftingProperty (boundary.{v} n).ι (p.app a)) :
    HasLiftingProperty (initial.to W) p := by
  have hcells :
      (MorphismProperty.ofHoms fun x : ℕ × J ↦ projectiveCell.{w, w', v} x.1 x.2).rlp p := by
    rintro _ _ _ ⟨x⟩
    exact (Adjunction.hasLiftingProperty_iff (evaluationAdjunctionRight SSet.{v} x.2) _ p).2
      (hp x.2 x.1)
  exact MorphismProperty.transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp
    (MorphismProperty.ofHoms fun x : ℕ × J ↦ projectiveCell.{w, w', v} x.1 x.2) ℕ _ hW p hcells

/-- The two legs of the iso-comma weight pick out different endpoints of `𝕀`. -/
theorem isoCommaWeight_map_inl_ne_map_inr :
    isoCommaWeight.{v}.map WalkingCospan.Hom.inl ≠
      isoCommaWeight.{v}.map WalkingCospan.Hom.inr := by
  intro h
  have h3 : (coherentIso.x₁ : coherentIso.{v} _⦋0⦌) = coherentIso.x₀ := yonedaEquiv.symm.injective h
  have h4 := congrArg (fun s : ComposableArrows WalkingIso.{v} 0 ↦ (s.obj 0).as.down) h3
  exact Bool.noConfusion h4

/-- In the iso-tower weight the `n`-th copy of `𝕀` runs from the `n`-th vertex (at `x₀`) to the
image of the `(n + 1)`-st vertex under `ι_{n,n+1}` (at `x₁`). -/
theorem isoTowerWeight_endpoints (n : ℕ) :
    (evaluationLeftAdjoint SSet.{v} (op n)).map (yonedaEquiv.symm coherentIso.x₀) ≫
        Sigma.ι (fun k : ℕ ↦ (evaluationLeftAdjoint SSet.{v} (op k)).obj coherentIso) n ≫
          pushout.inr (Sigma.desc isoTowerAttach.{v}) (Limits.Sigma.map isoTowerBoundary.{v}) =
      Sigma.ι towerRep.{v} n ≫
        pushout.inl (Sigma.desc isoTowerAttach.{v}) (Limits.Sigma.map isoTowerBoundary.{v}) ∧
    (evaluationLeftAdjoint SSet.{v} (op n)).map (yonedaEquiv.symm coherentIso.x₁) ≫
        Sigma.ι (fun k : ℕ ↦ (evaluationLeftAdjoint SSet.{v} (op k)).obj coherentIso) n ≫
          pushout.inr (Sigma.desc isoTowerAttach.{v}) (Limits.Sigma.map isoTowerBoundary.{v}) =
      towerRepSucc n ≫ Sigma.ι towerRep.{v} (n + 1) ≫
        pushout.inl (Sigma.desc isoTowerAttach.{v}) (Limits.Sigma.map isoTowerBoundary.{v}) := by
  have h := pushout.condition (f := Sigma.desc isoTowerAttach.{v})
    (g := Limits.Sigma.map isoTowerBoundary.{v})
  have hn : isoTowerBoundary.{v} n ≫
      Sigma.ι (fun k : ℕ ↦ (evaluationLeftAdjoint SSet.{v} (op k)).obj coherentIso) n ≫
        pushout.inr (Sigma.desc isoTowerAttach.{v}) (Limits.Sigma.map isoTowerBoundary.{v}) =
      isoTowerAttach.{v} n ≫
        pushout.inl (Sigma.desc isoTowerAttach.{v}) (Limits.Sigma.map isoTowerBoundary.{v}) := by
    rw [← Limits.Sigma.ι_map_assoc, ← h, Sigma.ι_desc_assoc]
  constructor
  · have h0 := congrArg (fun t ↦ coprod.inl ≫ t) hn
    simp only [isoTowerBoundary, isoTowerAttach, coprod.inl_desc_assoc] at h0
    exact h0
  · have h1 := congrArg (fun t ↦ coprod.inr ≫ t) hn
    simp only [isoTowerBoundary, isoTowerAttach, coprod.inr_desc_assoc] at h1
    exact h1

/-- The objects of the sequence `X --f--> Y --g--> Z = Z = ⋯`. -/
def seq₂Obj {D : Type*} (X Y Z : D) (n : ℕ) : D :=
  Nat.casesOn n X fun m ↦ Nat.casesOn m Y fun _ ↦ Z

/-- The maps of the sequence `X --f--> Y --g--> Z = Z = ⋯`. -/
def seq₂Map {D : Type*} [Category D] {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∀ n, seq₂Obj X Y Z n ⟶ seq₂Obj X Y Z (n + 1) := fun n ↦
  Nat.casesOn (motive := fun n ↦ seq₂Obj X Y Z n ⟶ seq₂Obj X Y Z (n + 1)) n f fun m ↦
    Nat.casesOn (motive := fun m ↦ seq₂Obj X Y Z (m + 1) ⟶ seq₂Obj X Y Z (m + 1 + 1)) m g
      fun _ ↦ 𝟙 Z

/-- If `P` contains the isomorphisms, a composite of two `P`-maps is an `ℕ`-indexed
transfinite composite of `P`-maps. -/
theorem transfiniteCompositionsOfShape_nat_comp {D : Type*} [Category D]
    {P : MorphismProperty D} (hP : MorphismProperty.isomorphisms D ≤ P) {X Y Z : D}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : P f) (hg : P g) :
    P.transfiniteCompositionsOfShape ℕ (f ≫ g) := by
  let F := Functor.ofSequence (seq₂Map f g)
  have hmap (n : ℕ) : F.map (homOfLE (Nat.le_succ n)) = seq₂Map f g n :=
    Functor.ofSequence_map_homOfLE_succ _ n
  have hiso (k : ℕ) : IsIso (F.map (homOfLE (show 2 ≤ k + 2 by omega))) := by
    induction k with
    | zero =>
      rw [show (homOfLE (show 2 ≤ 0 + 2 by omega) : (2 : ℕ) ⟶ 0 + 2) = 𝟙 2 from rfl, F.map_id]
      infer_instance
    | succ k ih =>
      rw [show (homOfLE (show 2 ≤ k + 1 + 2 by omega) : (2 : ℕ) ⟶ k + 1 + 2) =
        homOfLE (show 2 ≤ k + 2 by omega) ≫ homOfLE (Nat.le_succ (k + 2)) from rfl,
        F.map_comp, hmap]
      have : IsIso (seq₂Map f g (k + 2)) := inferInstanceAs (IsIso (𝟙 Z))
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ ih this
  have hF : F.IsEventuallyConstantFrom 2 := by
    intro j φ
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by have := leOfHom φ; omega⟩
    exact hiso k
  let c := hF.cocone
  refine ⟨⟨⟨F, Iso.refl _, inferInstance, c.ι, hF.isColimitCocone, ?_⟩, fun j _ ↦ ?_⟩⟩
  · have h0 : hF.coconeιApp 0 = F.map (homOfLE (Nat.le_succ 0)) ≫
        F.map (homOfLE (Nat.le_succ 1)) := by
      rw [hF.coconeιApp_eq 0 2 (homOfLE (by omega)) (𝟙 2), ← F.map_comp]
      simp only [Functor.IsEventuallyConstantFrom.isoMap, asIso_inv, F.map_id, IsIso.inv_id,
        Category.comp_id]
      rfl
    rw [hmap, hmap] at h0
    exact (Category.id_comp _).trans h0
  · change P (F.map (homOfLE (Nat.le_succ j)))
    rw [hmap]
    rcases j with _ | _ | j
    · exact hf
    · exact hg
    · exact hP _ (inferInstanceAs (IsIso (𝟙 Z)))

section Flexible

variable {J : Type w} [Category.{w'} J] [∀ a b : J, HasCoproductsOfShape (a ⟶ b) SSet.{v}]

/-- Pushouts of coproducts of projective cells contain the isomorphisms (pushouts of the
empty coproduct). -/
theorem isomorphisms_le_pushouts_cells :
    MorphismProperty.isomorphisms (J ⥤ SSet.{v}) ≤
      (MorphismProperty.coproducts.{max w v}
        (MorphismProperty.ofHoms fun x : ℕ × J ↦ projectiveCell.{w, w', v} x.1 x.2)).pushouts := by
  refine MorphismProperty.isomorphisms_le_pushouts _ fun X ↦
    ⟨⊥_ _, ⊥_ _, 𝟙 _, ?_, initial.to X, inferInstance⟩
  refine MorphismProperty.coproducts_of_small (C := J ⥤ SSet.{v})
    (MorphismProperty.ofHoms fun x : ℕ × J ↦ projectiveCell.{w, w', v} x.1 x.2) _
    (J := PEmpty.{1}) ?_
  exact MorphismProperty.colimitsOfShape.mk'
    (W := MorphismProperty.ofHoms fun x : ℕ × J ↦ projectiveCell.{w, w', v} x.1 x.2)
    (Functor.empty _) (Functor.empty _) (asEmptyCocone (⊥_ (J ⥤ SSet.{v})))
    (asEmptyCocone _) initialIsInitial initialIsInitial (𝟙 _) (fun j ↦ j.as.elim)
    (𝟙 (⊥_ (J ⥤ SSet.{v}))) (fun j ↦ j.as.elim)

/-- A weight `W` is flexible as soon as `∅ → W` factors as `f ≫ g` with `f` and `g`
pushouts of coproducts of projective cells (a two-stage projective cell complex). -/
theorem isFlexibleWeight_of_comp {W : J ⥤ SSet.{v}} {P : J ⥤ SSet.{v}} (f : ⊥_ _ ⟶ P)
    (g : P ⟶ W)
    (hf : (MorphismProperty.coproducts.{max w v}
      (MorphismProperty.ofHoms fun x : ℕ × J ↦ projectiveCell.{w, w', v} x.1 x.2)).pushouts f)
    (hg : (MorphismProperty.coproducts.{max w v}
      (MorphismProperty.ofHoms fun x : ℕ × J ↦ projectiveCell.{w, w', v} x.1 x.2)).pushouts g) :
    IsFlexibleWeight W := by
  rw [IsFlexibleWeight, show initial.to W = f ≫ g from initial.hom_ext _ _]
  exact transfiniteCompositionsOfShape_nat_comp isomorphisms_le_pushouts_cells f g hf hg

/-- `∂Δ[0]` is the empty simplicial set. -/
def isInitialBoundaryZero : IsInitial (∂Δ[0] : SSet.{v}) := by
  rw [boundary_zero]
  exact Subcomplex.isInitialBot

/-- The representable weight `J(a, −)` (that is, `𝟙 × J(a, −)`) is flexible: it is a single
projective `0`-cell. -/
theorem isFlexibleWeight_representable (a : J) :
    IsFlexibleWeight ((evaluationLeftAdjoint SSet.{v} a).obj Δ[0]) := by
  have : (evaluationLeftAdjoint SSet.{v} a).IsLeftAdjoint :=
    ⟨_, ⟨evaluationAdjunctionRight SSet.{v} a⟩⟩
  have hI : IsInitial ((evaluationLeftAdjoint SSet.{v} a).obj (∂Δ[0] : SSet.{v})) :=
    isInitialBoundaryZero.isInitialObj _ _
  refine isFlexibleWeight_of_comp (initial.to _) (𝟙 _) ⟨_, _, projectiveCell 0 a,
    hI.to (⊥_ _), 𝟙 _, MorphismProperty.le_coproducts _ _ ⟨((0 : ℕ), a)⟩, ?_⟩
    (isomorphisms_le_pushouts_cells _ (inferInstanceAs (IsIso (𝟙 _))))
  have : IsIso (hI.to (⊥_ (J ⥤ SSet.{v}))) := isIso_of_isInitial hI initialIsInitial _
  exact IsPushout.of_horiz_isIso ⟨hI.hom_ext _ _⟩

end Flexible

/-- The empty weight on the empty category is flexible: `∅ → ∅` is an identity. -/
theorem isFlexibleWeight_empty :
    IsFlexibleWeight (Functor.empty SSet.{v} : Discrete PEmpty.{1} ⥤ SSet.{v}) := by
  have : IsIso (initial.to (Functor.empty SSet.{v} : Discrete PEmpty.{1} ⥤ SSet.{v})) :=
    have (j : Discrete PEmpty.{1}) : IsIso ((initial.to (Functor.empty SSet.{v})).app j) :=
      j.as.elim
    NatIso.isIso_of_isIso_app _
  exact isFlexibleWeight_of_comp (initial.to _) (𝟙 _)
    (isomorphisms_le_pushouts_cells _ this)
    (isomorphisms_le_pushouts_cells _ (inferInstanceAs (IsIso (𝟙 _))))

/-- A simplex of `∂Δ[1]` is constant at its first vertex. -/
theorem asOrderHom_boundaryOne {n : SimplexCategoryᵒᵖ} (η : (∂Δ[1] : SSet.{v}).obj n)
    (i : Fin (n.unop.len + 1)) :
    stdSimplex.asOrderHom η.1 i = stdSimplex.asOrderHom η.1 0 := by
  obtain ⟨⟨d⟩⟩ := n
  obtain ⟨s, hs⟩ := η
  rw [mem_boundary_iff_notMem_range] at hs
  obtain ⟨j, hj⟩ := hs
  have hmono := (stdSimplex.asOrderHom s).monotone (Fin.zero_le i)
  have key : ∀ a b k : Fin 2, a ≠ k → b ≠ k → b ≤ a → a = b := by decide
  exact key _ _ j (fun hk ↦ hj ⟨i, hk⟩) (fun hk ↦ hj ⟨0, hk⟩) hmono

/-- `∂Δ[1]` is the coproduct of its two vertices `ι 0` (the vertex `1`) and `ι 1` (the
vertex `0`). -/
noncomputable def boundaryOneIsColimit :
    IsColimit (BinaryCofan.mk (boundary.ι.{v} (0 : Fin 2)) (boundary.ι (1 : Fin 2))) := by
  refine evaluationJointlyReflectsColimits _ fun n ↦
    (isColimitMapCoconeBinaryCofanEquiv ((evaluation _ _).obj n) _ _).symm
      (Classical.choice ((Types.binaryCofan_isColimit_iff _).2 ?_))
  obtain ⟨⟨d⟩⟩ := n
  have hsub (a b : (Δ[0] : SSet.{v}) _⦋d⦌) : a = b :=
    stdSimplex.ext _ _ fun i ↦ Fin.ext (by have := (a i).isLt; have := (b i).isLt; omega)
  have hv (k : Fin 2) (a : (Δ[0] : SSet.{v}) _⦋d⦌) (i : Fin (d + 1)) :
      stdSimplex.asOrderHom ((boundary.ι.{v} k).app (op ⦋d⦌) a).1 i = k.succAbove 0 := by
    have h0 : stdSimplex.asOrderHom a i = 0 :=
      Fin.ext (by have := (stdSimplex.asOrderHom a i).isLt; simp only [Fin.val_zero]; omega)
    change k.succAbove (stdSimplex.asOrderHom a i) = _
    rw [h0]
  simp only [BinaryCofan.mk_inl, BinaryCofan.mk_inr, evaluation_obj_map]
  refine ⟨fun a b _ ↦ hsub a b, fun a b _ ↦ hsub a b, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have h := congrArg
      (fun η : (∂Δ[1] : SSet.{v}).obj (op ⦋d⦌) ↦ stdSimplex.asOrderHom η.1 0) hb
    exact absurd ((hv 1 b 0).symm.trans (h.trans (hv 0 a 0))) (by decide)
  · refine codisjoint_iff.2 (Set.eq_univ_of_forall fun η ↦ ?_)
    have hη (k : Fin 2) (hk : stdSimplex.asOrderHom η.1 0 = k.succAbove 0) :
        η = (boundary.ι.{v} k).app (op ⦋d⦌)
          (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) :=
      Subtype.ext (stdSimplex.ext _ _ fun i ↦
        ((asOrderHom_boundaryOne η i).trans hk).trans (hv k _ i).symm)
    obtain h | h : stdSimplex.asOrderHom η.1 0 = (0 : Fin 2).succAbove 0 ∨
        stdSimplex.asOrderHom η.1 0 = (1 : Fin 2).succAbove 0 := by
      generalize stdSimplex.asOrderHom η.1 0 = x
      revert x
      decide
    · exact Or.inl ⟨_, (hη 0 h).symm⟩
    · exact Or.inr ⟨_, (hη 1 h).symm⟩

/-- A coproduct over an index type with a single element `u₀` of copies of `A`, mapped
out by maps all equal to an isomorphism, is an isomorphism. -/
theorem isIso_sigmaDesc {D : Type*} [Category D] {ι : Type*} (u₀ : ι) (hu : ∀ u, u = u₀)
    {A T : D} [HasCoproduct fun _ : ι ↦ A] (x : ι → (A ⟶ T)) (hx : IsIso (x u₀)) :
    IsIso (Sigma.desc x) :=
  ⟨⟨inv (x u₀) ≫ Sigma.ι (fun _ : ι ↦ A) u₀,
    Sigma.hom_ext _ _ fun u ↦ by
      obtain rfl := hu u
      simp only [colimit.ι_desc_assoc, Discrete.functor_obj_eq_as, Cofan.mk_pt, Cofan.mk_ι_app,
        IsIso.hom_inv_id_assoc, Category.comp_id],
    by
      simp only [Category.assoc, colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app,
        IsIso.inv_hom_id]⟩⟩

/-- A coproduct over an empty index type is initial. -/
noncomputable def isInitialSigmaOfIsEmpty {D : Type*} [Category D] {ι : Type*} [IsEmpty ι]
    (A : ι → D) [HasCoproduct A] : IsInitial (∐ A) :=
  IsInitial.ofUniqueHom (fun _ ↦ Sigma.desc fun u ↦ isEmptyElim u)
    fun _ _ ↦ Sigma.hom_ext _ _ fun u ↦ isEmptyElim u

section Comma

/-- The first stage `𝟙 -ι₀-> ∂Δ[1] <-ι₁- 𝟙` of the comma weight: its two points. -/
noncomputable abbrev commaPoints : WalkingCospan ⥤ SSet.{v} :=
  cospan (boundary.ι.{v} (0 : Fin 2)) (boundary.ι (1 : Fin 2))

/-- The map `commaPoints ⟶ 𝟙 -1-> Δ[1] <-0- 𝟙`, the identity at `left` and `right` and
`∂Δ[1] ↪ Δ[1]` at `one`. -/
noncomputable def commaPointsι : commaPoints.{v} ⟶
    cospan (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2)) where
  app
    | WalkingCospan.left => 𝟙 _
    | WalkingCospan.right => 𝟙 _
    | WalkingCospan.one => (boundary.{v} 1).ι
  naturality := by
    rintro _ _ (_ | _ | _) <;>
      simp only [commaPoints, Nat.reduceAdd, Fin.isValue, WidePullbackShape.hom_id,
        CategoryTheory.Functor.map_id, cospan_left, cospan_right, cospan_one, cospan_map_inl,
        cospan_map_inr, boundary.ι_ι, Category.id_comp, Category.comp_id]

/-- The adjunct `J(a, −) × X ⟶ G` of the identity of `X = G a`. -/
noncomputable def adjId (G : WalkingCospan ⥤ SSet.{v}) (a : WalkingCospan) :
    (evaluationLeftAdjoint SSet.{v} a).obj (G.obj a) ⟶ G where
  app j := Sigma.desc fun u : a ⟶ j ↦ G.map u
  naturality _ _ _ := Sigma.hom_ext _ _ fun _ ↦ by
    erw [Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, Sigma.ι_desc, Functor.map_comp]

theorem adjId_app (G : WalkingCospan ⥤ SSet.{v}) (a j : WalkingCospan) :
    (adjId G a).app j = Sigma.desc fun u : a ⟶ j ↦ G.map u := rfl

/-- The second stage is the pushout of the projective `1`-cell at `one`. -/
theorem isPushout_commaCell :
    IsPushout (adjId commaPoints.{v} WalkingCospan.one)
      (projectiveCell.{0, 0, v} 1 WalkingCospan.one) commaPointsι
      (adjId (cospan (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2)))
        WalkingCospan.one) := by
  have w : adjId commaPoints.{v} WalkingCospan.one ≫ commaPointsι =
      projectiveCell.{0, 0, v} 1 WalkingCospan.one ≫
        adjId (cospan (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2)))
          WalkingCospan.one := by
    ext j : 2
    refine Sigma.hom_ext _ _ fun u ↦ ?_
    change Sigma.ι _ u ≫ Sigma.desc _ ≫ _ = Sigma.ι _ u ≫ Sigma.desc _ ≫ Sigma.desc _
    erw [Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc]
    exact commaPointsι.naturality u
  have sq (j : WalkingCospan) : CommSq ((adjId commaPoints.{v} WalkingCospan.one).app j)
      ((projectiveCell.{0, 0, v} 1 WalkingCospan.one).app j) (commaPointsι.app j)
      ((adjId (cospan (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2)))
        WalkingCospan.one).app j) :=
    ⟨NatTrans.congr_app w j⟩
  have hid (G : WalkingCospan ⥤ SSet.{v}) :
      IsIso ((adjId G WalkingCospan.one).app WalkingCospan.one) := by
    have : IsIso (G.map (𝟙 WalkingCospan.one)) := by
      rw [CategoryTheory.Functor.map_id]; infer_instance
    exact isIso_sigmaDesc (𝟙 _) (fun _ ↦ Subsingleton.elim _ _) _ this
  have hcell (a : WalkingCospan) (ha : IsEmpty (WalkingCospan.one ⟶ a)) :
      IsIso ((projectiveCell.{0, 0, v} 1 WalkingCospan.one).app a) :=
    isIso_of_isInitial (isInitialSigmaOfIsEmpty _) (isInitialSigmaOfIsEmpty _) _
  refine IsPushout.of_forall_isPushout_app fun j ↦ ?_
  match j with
  | WalkingCospan.one =>
    exact @IsPushout.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ (hid _) (hid _)
      (sq WalkingCospan.one)
  | WalkingCospan.left =>
    exact @IsPushout.of_vert_isIso _ _ _ _ _ _ _ _ _ _ (hcell _ ⟨by rintro ⟨⟩⟩)
      (inferInstanceAs (IsIso (𝟙 _))) (sq WalkingCospan.left)
  | WalkingCospan.right =>
    exact @IsPushout.of_vert_isIso _ _ _ _ _ _ _ _ _ _ (hcell _ ⟨by rintro ⟨⟩⟩)
      (inferInstanceAs (IsIso (𝟙 _))) (sq WalkingCospan.right)

/-- `adjId G a` at `a` is invertible (the coproduct over `a ⟶ a = {𝟙 a}`). -/
theorem isIso_adjId_app_self (G : WalkingCospan ⥤ SSet.{v}) (a : WalkingCospan) :
    IsIso ((adjId G a).app a) := by
  have : IsIso (G.map (𝟙 a)) := by rw [CategoryTheory.Functor.map_id]; infer_instance
  exact isIso_sigmaDesc (𝟙 _) (fun _ ↦ Subsingleton.elim _ _) _ this

/-- `commaPoints` is the coproduct of the representables `J(left, −)` and
`J(right, −)`: its two points. -/
noncomputable def commaPointsIsColimit :
    IsColimit (BinaryCofan.mk (adjId commaPoints.{v} WalkingCospan.left)
      (adjId commaPoints.{v} WalkingCospan.right)) := by
  refine evaluationJointlyReflectsColimits _ fun j ↦
    (isColimitMapCoconeBinaryCofanEquiv ((evaluation _ _).obj j) _ _).symm ?_
  change IsColimit (BinaryCofan.mk ((adjId commaPoints.{v} WalkingCospan.left).app j)
    ((adjId commaPoints.{v} WalkingCospan.right).app j))
  match j with
  | WalkingCospan.left =>
    have : IsEmpty (WalkingCospan.right ⟶ WalkingCospan.left) := ⟨by rintro ⟨⟩⟩
    exact Classical.choice ((BinaryCofan.isColimit_iff_isIso_inl
      (isInitialSigmaOfIsEmpty _) _).2 (isIso_adjId_app_self _ _))
  | WalkingCospan.right =>
    have : IsEmpty (WalkingCospan.left ⟶ WalkingCospan.right) := ⟨by rintro ⟨⟩⟩
    exact Classical.choice ((BinaryCofan.isColimit_iff_isIso_inr
      (isInitialSigmaOfIsEmpty _) _).2 (isIso_adjId_app_self _ _))
  | WalkingCospan.one =>
    have e₀ : Sigma.ι (fun _ : WalkingCospan.left ⟶ WalkingCospan.one ↦ (Δ[0] : SSet.{v}))
        WalkingCospan.Hom.inl ≫
          (adjId commaPoints.{v} WalkingCospan.left).app WalkingCospan.one =
          boundary.ι (0 : Fin 2) := by
      erw [Sigma.ι_desc]
      rfl
    have e₁ : Sigma.ι (fun _ : WalkingCospan.right ⟶ WalkingCospan.one ↦ (Δ[0] : SSet.{v}))
        WalkingCospan.Hom.inr ≫
          (adjId commaPoints.{v} WalkingCospan.right).app WalkingCospan.one =
          boundary.ι (1 : Fin 2) := by
      erw [Sigma.ι_desc]
      rfl
    refine BinaryCofan.IsColimit.mk _
      (fun f g ↦ boundaryOneIsColimit.desc (BinaryCofan.mk
        (Sigma.ι (fun _ : WalkingCospan.left ⟶ WalkingCospan.one ↦ (Δ[0] : SSet.{v}))
          WalkingCospan.Hom.inl ≫ f)
        (Sigma.ι (fun _ : WalkingCospan.right ⟶ WalkingCospan.one ↦ (Δ[0] : SSet.{v}))
          WalkingCospan.Hom.inr ≫ g)))
      (fun f g ↦ Sigma.hom_ext _ _ fun u ↦ ?_) (fun f g ↦ Sigma.hom_ext _ _ fun u ↦ ?_)
      (fun f g m h₁ h₂ ↦ BinaryCofan.IsColimit.hom_ext boundaryOneIsColimit ?_ ?_)
    · obtain rfl : u = WalkingCospan.Hom.inl := Subsingleton.elim _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) e₀).trans (boundaryOneIsColimit.fac _ ⟨WalkingPair.left⟩))
    · obtain rfl : u = WalkingCospan.Hom.inr := Subsingleton.elim _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) e₁).trans (boundaryOneIsColimit.fac _ ⟨WalkingPair.right⟩))
    · exact (congrArg (· ≫ m) e₀).symm.trans ((Category.assoc _ _ _).trans
        ((congrArg _ h₁).trans
          (boundaryOneIsColimit.fac (BinaryCofan.mk _ _) ⟨WalkingPair.left⟩).symm))
    · exact (congrArg (· ≫ m) e₁).symm.trans ((Category.assoc _ _ _).trans
        ((congrArg _ h₂).trans
          (boundaryOneIsColimit.fac (BinaryCofan.mk _ _) ⟨WalkingPair.right⟩).symm))

/-- The first stage `∅ ⟶ commaPoints` attaches the two projective `0`-cells at `left`
and `right`. -/
theorem commaPoints_cells :
    (MorphismProperty.coproducts.{v} (MorphismProperty.ofHoms fun x : ℕ × WalkingCospan ↦
      projectiveCell.{0, 0, v} x.1 x.2)).pushouts (initial.to commaPoints.{v}) := by
  have hI (a : WalkingCospan) :
      IsInitial ((evaluationLeftAdjoint SSet.{v} a).obj (∂Δ[0] : SSet.{v})) := by
    have : (evaluationLeftAdjoint SSet.{v} a).IsLeftAdjoint :=
      ⟨_, ⟨evaluationAdjunctionRight SSet.{v} a⟩⟩
    exact isInitialBoundaryZero.isInitialObj _ _
  let c₁ := BinaryCofan.mk ((hI WalkingCospan.left).to (⊥_ (WalkingCospan ⥤ SSet.{v})))
    ((hI WalkingCospan.right).to (⊥_ (WalkingCospan ⥤ SSet.{v})))
  have h₁ : IsColimit c₁ := Classical.choice ((BinaryCofan.isColimit_iff_isIso_inl (hI _) _).2
    (isIso_of_isInitial (hI _) initialIsInitial _))
  refine MorphismProperty.pushouts_mk _ (f := 𝟙 (⊥_ (WalkingCospan ⥤ SSet.{v})))
    (q := initial.to commaPoints.{v}) (g := 𝟙 commaPoints.{v})
    (IsPushout.of_horiz_isIso ⟨by simp only [Category.id_comp, Category.comp_id]⟩) ?_
  refine MorphismProperty.coproducts_of_small _ _ (J := WalkingPair) ?_
  refine MorphismProperty.colimitsOfShape.mk' _ _ c₁ _ h₁ commaPointsIsColimit
    (mapPair (projectiveCell.{0, 0, v} 0 WalkingCospan.left)
      (projectiveCell.{0, 0, v} 0 WalkingCospan.right)) ?_
    (initial.to _) ?_
  · rintro ⟨⟨⟩⟩
    · exact MorphismProperty.ofHoms.mk ((0 : ℕ), WalkingCospan.left)
    · exact MorphismProperty.ofHoms.mk ((0 : ℕ), WalkingCospan.right)
  · rintro ⟨⟨⟩⟩ <;> exact (hI _).hom_ext _ _

end Comma

/-- Test (Riehl–Verity, Example 6.2.6): the comma weight `𝟙 -1-> Δ[1] <-0- 𝟙` on the cospan
shape is flexible. It is a two-stage projective cell complex: the `0`-cells at `left` and `right`,
then the `1`-cell at `one` attached along `∂Δ[1] = Δ[0] ⊔ Δ[0]`. -/
theorem isFlexibleWeight_comma :
    IsFlexibleWeight (cospan (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2)) :
      WalkingCospan ⥤ SSet.{v}) :=
  isFlexibleWeight_of_comp.{0, 0, v} (initial.to commaPoints.{v}) commaPointsι
    commaPoints_cells.{v} (MorphismProperty.pushouts_mk _ isPushout_commaCell
      (MorphismProperty.le_coproducts _ _
        (MorphismProperty.ofHoms.mk ((1 : ℕ), WalkingCospan.one))))

/-- `𝕀 ⟶ Δ[0]` has the right lifting property against every `∂Δ[n] ↪ Δ[n]`: an
`n`-simplex of the nerve of the codiscrete category `WalkingIso` is its vertex sequence. -/
theorem hasLiftingProperty_boundary_coherentIso (n : ℕ) :
    HasLiftingProperty (boundary.{v} n).ι (stdSimplex.isTerminalObj₀.from coherentIso.{v}) := by
  constructor
  intro f g sq
  have hT {K : SSet.{v}} (a b : K ⟶ Δ[0]) : a = b := stdSimplex.isTerminalObj₀.hom_ext a b
  cases n with
  | zero =>
    exact ⟨⟨{ l := yonedaEquiv.symm coherentIso.x₀
              fac_left := isInitialBoundaryZero.hom_ext _ _
              fac_right := hT _ _ }⟩⟩
  | succ m =>
    have hv (i : Fin (m + 2)) :
        stdSimplex.obj₀Equiv.symm i ∈ (boundary.{v} (m + 1)).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 (m + 1)]; trivial
    let w : Fin (m + 2) → ULift Bool := fun i ↦ Codiscrete.equivFun (f.app (op ⦋0⦌) ⟨_, hv i⟩) 0
    refine ⟨⟨{ l := yonedaEquiv.symm (Codiscrete.equivFun.symm w)
               fac_left := ?_
               fac_right := hT _ _ }⟩⟩
    ext k x i
    have key := congrArg (fun s ↦ (Codiscrete.equivFun s 0).down)
      (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ k.unop i).op) x)
    exact key

/-- Test (Riehl–Verity, Non-Example 6.2.5): the conical pullback weight, constant at `𝟙` on the
cospan shape, is not flexible. A flexible weight would lift against the objectwise trivial
fibration `(𝟙 -x₁-> 𝕀 <-x₀- 𝟙) ⟶ 𝟙`, whose source has no section since `x₀ ≠ x₁`. -/
theorem not_isFlexibleWeight_pullback :
    ¬ IsFlexibleWeight ((Functor.const WalkingCospan).obj (Δ[0] : SSet.{v})) := by
  intro hW
  let T := (Functor.const WalkingCospan).obj (Δ[0] : SSet.{v})
  let p : isoCommaWeight.{v} ⟶ T :=
    { app _ := stdSimplex.isTerminalObj₀.from _
      naturality _ _ _ := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hp (a : WalkingCospan) (n : ℕ) : HasLiftingProperty (boundary.{v} n).ι (p.app a) := by
    rcases a with _ | (_ | _)
    · exact hasLiftingProperty_boundary_coherentIso n
    all_goals
      exact @HasLiftingProperty.of_right_iso _ _ _ _ _ _ _ _
        (isIso_of_isTerminal stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀ _)
  have := IsFlexibleWeight.hasLiftingProperty hW p hp
  have sq : CommSq (initial.to isoCommaWeight.{v}) (initial.to T) p (𝟙 T) :=
    ⟨initial.hom_ext _ _⟩
  let l := sq.lift
  have h1 := l.naturality WalkingCospan.Hom.inl
  have h2 := l.naturality WalkingCospan.Hom.inr
  have e1 : l.app WalkingCospan.left = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have e2 : l.app WalkingCospan.right = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  simp only [T, Functor.const_obj_map, e1, e2] at h1 h2
  exact isoCommaWeight_map_inl_ne_map_inr (h1.symm.trans h2)

end SSet

namespace CategoryTheory.SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The constant one-object diagram at `A`, weighted by the unit `𝟙`, has the identity cone as a
weighted limit: `Fun(X, A) ≅ Fun(X, A)^𝟙` (the cotensor `A^𝟙 = A`). -/
theorem WeightedCone.isLimit_unit (A : C) :
    (WeightedCone.mk (W := (Functor.const (Discrete PUnit.{1})).obj (𝟙_ SSet.{v}))
      (F := (Functor.const (Discrete PUnit.{1})).obj A) A
      { app := fun _ ↦ eId SSet.{v} A
        naturality := by
          intros
          simp only [Functor.const_obj_map, Functor.comp_map]
          exact (Category.id_comp _).trans ((congrArg (eId SSet.{v} A ≫ ·)
            ((eCoyoneda SSet.{v} A).map_id A)).trans (Category.comp_id _)).symm }).IsLimit := by
  intro B X μ
  have e : (X ⟶[SSet.{v}] A) ◁ eId SSet.{v} A ≫ eComp SSet.{v} X A A = (ρ_ _).hom := by
    rw [← cancel_epi (ρ_ _).inv, e_comp_id, Iso.inv_hom_id]
  have key : ∀ g : B ⟶ (X ⟶[SSet.{v}] A),
      (g ⊗ₘ eId SSet.{v} A) ≫ eComp SSet.{v} X A A = (ρ_ B).hom ≫ g := by
    intro g
    rw [MonoidalCategory.tensorHom_def (C := SSet.{v}), Category.assoc, e,
      MonoidalCategory.rightUnitor_naturality (C := SSet.{v})]
  refine ⟨(ρ_ B).inv ≫ μ.app ⟨⟨⟩⟩, fun j ↦ (key _).trans ?_, fun g hg ↦ ?_⟩
  · obtain ⟨⟨⟩⟩ := j
    exact Iso.hom_inv_id_assoc _ _
  · have h := (key g).symm.trans (hg ⟨⟨⟩⟩)
    rw [← h, Iso.inv_hom_id_assoc]

variable {A B E : C} (g : E ⟶ A) (f : B ⟶ A)

/-- An iso-comma cone carries an isomorphism `𝕀 → Fun(L, A)` from `f q₀` (at `x₀`) to `g q₁`
(at `x₁`), for `E --g--> A <--f-- B` with legs `q₁ : L → E`, `q₀ : L → B`. -/
theorem isoCommaCone_endpoints (c : WeightedCone SSet.isoCommaWeight (cospan g f)) :
    SSet.yonedaEquiv.symm SSet.coherentIso.x₀ ≫ c.π.app WalkingCospan.one =
        c.π.app WalkingCospan.right ≫ eHomWhiskerLeft SSet.{v} c.pt f ∧
      SSet.yonedaEquiv.symm SSet.coherentIso.x₁ ≫ c.π.app WalkingCospan.one =
        c.π.app WalkingCospan.left ≫ eHomWhiskerLeft SSet.{v} c.pt g :=
  ⟨c.π.naturality WalkingCospan.Hom.inr, c.π.naturality WalkingCospan.Hom.inl⟩

/-- `f ↦ g ∘ f` on vertices of `Fun(X, Y)` is postcomposition `Fun(X, g)`. -/
theorem eHomEquiv_comp_eHomWhiskerLeft {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet.{v} f ≫ eHomWhiskerLeft SSet.{v} X g = eHomEquiv SSet.{v} (f ≫ g) := by
  rw [eHomEquiv_comp, eHomWhiskerLeft, unitors_inv_equal, MonoidalCategory.tensorHom_def_assoc,
    ← rightUnitor_inv_naturality_assoc]

variable {J : Type w} [Category.{w'} J]

section Representable

variable [∀ a b : J, HasCoproductsOfShape (a ⟶ b) SSet.{v}]

/-- The `u`-th leg `u ↦ F u` of the representable cone. -/
theorem representableCone_aux (A : SSet.{v}) {X Y Z : C} (g : A ⟶ (X ⟶[SSet.{v}] Y))
    (f : Y ⟶ Z) :
    (g ⊗ₘ eHomEquiv SSet.{v} f) ≫ eComp SSet.{v} X Y Z =
      (ρ_ A).hom ≫ g ≫ eHomWhiskerLeft SSet.{v} X f := by
  rw [eHomWhiskerLeft, MonoidalCategory.tensorHom_def, rightUnitor_inv_naturality_assoc,
    Iso.hom_inv_id_assoc, Category.assoc]

/-- The cone exhibiting `F a` as the limit of `F` weighted by the representable `J(a, −)`: the
`j`-th component sends `u : a ⟶ j` to the vertex `F u` of `Fun(F a, F j)`. -/
noncomputable def representableCone (F : J ⥤ C) (a : J) :
    WeightedCone ((evaluationLeftAdjoint SSet.{v} a).obj (𝟙_ SSet.{v})) F where
  pt := F.obj a
  π :=
    { app j := Limits.Sigma.desc fun u : a ⟶ j ↦ eHomEquiv SSet.{v} (F.map u)
      naturality j k f := by
        refine Sigma.hom_ext _ _ fun u ↦ ?_
        change Sigma.ι _ u ≫ Limits.Sigma.desc _ ≫ Limits.Sigma.desc _ =
          Sigma.ι _ u ≫ Limits.Sigma.desc _ ≫ eHomWhiskerLeft SSet.{v} (F.obj a) (F.map f)
        rw [Sigma.ι_desc_assoc, Sigma.ι_desc, Sigma.ι_desc_assoc,
          eHomEquiv_comp_eHomWhiskerLeft, F.map_comp] }

/-- The Yoneda lemma for weighted limits: `F a` is the limit of `F` weighted by the
representable `J(a, −)`. -/
theorem representableCone_isLimit (F : J ⥤ C) (a : J) : (representableCone F a).IsLimit := by
  intro A X μ
  have hc (j : J) := isColimitOfPreserves (tensorLeft A)
    (colimit.isColimit (Discrete.functor fun _ : a ⟶ j ↦ 𝟙_ SSet.{v}))
  have leg (g' : A ⟶ (X ⟶[SSet.{v}] F.obj a)) (j : J) (u : a ⟶ j) :
      A ◁ Sigma.ι _ u ≫ (g' ⊗ₘ (representableCone F a).π.app j) ≫ eComp SSet.{v} X _ _ =
        (ρ_ A).hom ≫ g' ≫ eHomWhiskerLeft SSet.{v} X (F.map u) := by
    change A ◁ Sigma.ι _ u ≫ (g' ⊗ₘ Limits.Sigma.desc
      (fun u : a ⟶ j ↦ eHomEquiv SSet.{v} (F.map u))) ≫ eComp SSet.{v} X (F.obj a) (F.obj j) = _
    rw [MonoidalCategory.whiskerLeft_comp_tensorHom_assoc, Sigma.ι_desc, representableCone_aux]
  have nat (j : J) (u : a ⟶ j) : A ◁ Sigma.ι _ u ≫ μ.app j =
      A ◁ Sigma.ι (fun _ : a ⟶ a ↦ 𝟙_ SSet.{v}) (𝟙 a) ≫ μ.app a ≫
        eHomWhiskerLeft SSet.{v} X (F.map u) := by
    have h := μ.naturality u
    change A ◁ Limits.Sigma.desc _ ≫ μ.app j = μ.app a ≫ eHomWhiskerLeft SSet.{v} X (F.map u) at h
    refine Eq.trans ?_ (congrArg (A ◁ Sigma.ι (fun _ : a ⟶ a ↦ 𝟙_ SSet.{v}) (𝟙 a) ≫ ·) h)
    erw [← MonoidalCategory.whiskerLeft_comp_assoc, Sigma.ι_desc, Category.id_comp]
    rfl
  refine ⟨(ρ_ A).inv ≫ A ◁ Sigma.ι (fun _ : a ⟶ a ↦ 𝟙_ SSet.{v}) (𝟙 a) ≫ μ.app a,
    fun j ↦ (hc j).hom_ext fun ⟨u⟩ ↦ ?_, fun g' hg' ↦ ?_⟩
  · change A ◁ Sigma.ι _ u ≫ _ = A ◁ Sigma.ι _ u ≫ _
    erw [leg, nat j u, Category.assoc, Iso.hom_inv_id_assoc]
  · have h := leg g' a (𝟙 a)
    erw [hg' a, F.map_id, eHomWhiskerLeft_id, Category.comp_id] at h
    erw [h, Iso.inv_hom_id_assoc]

/-- The representable cone is a flexible weighted limit: the weight `J(a, −)` is a single
projective `0`-cell. -/
theorem representableCone_isFlexibleLimit (F : J ⥤ C) (a : J) :
    (representableCone F a).IsFlexibleLimit := by
  refine ⟨?_, representableCone_isLimit F a⟩
  let e := (evaluationLeftAdjoint SSet.{v} a).mapIso
    (IsTerminal.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
      CartesianMonoidalCategory.isTerminalTensorUnit)
  rw [SSet.IsFlexibleWeight, show initial.to _ = initial.to _ ≫ e.hom from initial.hom_ext _ _]
  exact MorphismProperty.RespectsIso.postcomp ((MorphismProperty.coproducts.{max w v}
    (MorphismProperty.ofHoms fun x : ℕ × J ↦ SSet.projectiveCell.{w, w', v} x.1 x.2)).pushouts
      |>.transfiniteCompositionsOfShape ℕ) e.hom _ (SSet.isFlexibleWeight_representable a)

end Representable

/-- The vertex `ρ_n : L → F_n` of a cone over `W^←`, adjunct to its `n`-th point. -/
noncomputable def isoTowerLeg {F : ℕᵒᵖ ⥤ C} (c : WeightedCone SSet.isoTowerWeight F) (n : ℕ) :
    Δ[0] ⟶ (c.pt ⟶[SSet.{v}] F.obj (op n)) :=
  (evaluationAdjunctionRight SSet.{v} (op n)).homEquiv _ _ (Sigma.ι SSet.towerRep.{v} n ≫
    pushout.inl (Limits.Sigma.desc SSet.isoTowerAttach.{v})
      (Limits.Sigma.map SSet.isoTowerBoundary.{v}) ≫ c.π)

/-- The `𝕀`-simplex `φ_n` of `Fun(L, F_n)` of a cone over `W^←`, adjunct to its `n`-th
copy of `𝕀`. -/
noncomputable def isoTowerCell {F : ℕᵒᵖ ⥤ C} (c : WeightedCone SSet.isoTowerWeight F) (n : ℕ) :
    SSet.coherentIso.{v} ⟶ (c.pt ⟶[SSet.{v}] F.obj (op n)) :=
  (evaluationAdjunctionRight SSet.{v} (op n)).homEquiv _ _
    (Sigma.ι (fun k : ℕ ↦ (evaluationLeftAdjoint SSet.{v} (op k)).obj SSet.coherentIso) n ≫
      pushout.inr (Limits.Sigma.desc SSet.isoTowerAttach.{v})
        (Limits.Sigma.map SSet.isoTowerBoundary.{v}) ≫ c.π)

/-- A cone over `W^←` gives 0-arrows `ρ_n : L → F_n` and `𝕀`-simplices `φ_n` of `Fun(L, F_n)`
from `ρ_n` (at `x₀`) to `f_{n+1,n} ρ_{n+1}` (at `x₁`) (Riehl–Verity, Definition 6.2.15). -/
theorem isoTowerCone_endpoints {F : ℕᵒᵖ ⥤ C} (c : WeightedCone SSet.isoTowerWeight F) (n : ℕ) :
    SSet.yonedaEquiv.symm SSet.coherentIso.x₀ ≫ isoTowerCell c n = isoTowerLeg c n ∧
      SSet.yonedaEquiv.symm SSet.coherentIso.x₁ ≫ isoTowerCell c n =
        isoTowerLeg c (n + 1) ≫
          eHomWhiskerLeft SSet.{v} c.pt (F.map (homOfLE (Nat.le_succ n)).op) := by
  obtain ⟨h0, h1⟩ := SSet.isoTowerWeight_endpoints.{v} n
  let ρ := Sigma.ι SSet.towerRep.{v} (n + 1) ≫
    pushout.inl (Limits.Sigma.desc SSet.isoTowerAttach.{v})
      (Limits.Sigma.map SSet.isoTowerBoundary.{v}) ≫ c.π
  constructor
  · erw [isoTowerCell, ← (evaluationAdjunctionRight SSet.{v} (op n)).homEquiv_naturality_left,
      isoTowerLeg, reassoc_of% h0]
  · erw [isoTowerCell, ← (evaluationAdjunctionRight SSet.{v} (op n)).homEquiv_naturality_left,
      reassoc_of% h1, SSet.towerRepSucc,
      (evaluationAdjunctionRight SSet.{v} (op n)).homEquiv_naturality_right, Equiv.apply_symm_apply]
    have hnat := ρ.naturality (homOfLE (Nat.le_succ n)).op
    change Sigma.ι _ _ ≫ ρ.app (op n) = (Sigma.ι _ (𝟙 _) ≫ ρ.app (op (n + 1))) ≫ _
    erw [Category.assoc, ← hnat, Sigma.ι_desc_assoc, Category.id_comp]
    rfl

end CategoryTheory.SimplicialCategory

namespace CategoryTheory.InfinityCosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The whole underlying category `K₀` as a subcategory. -/
def wholeSubcategory (C : Type u) [Category.{v} C] : Subcategory C where
  obj := Set.univ
  hom _ _ _ := True
  src_mem _ _ _ _ := Set.mem_univ _
  tgt_mem _ _ _ _ := Set.mem_univ _
  id_mem _ _ := trivial
  comp_mem _ _ _ _ _ _ _ := trivial

/-- An isomorphism is an equivalence (`e_*` has inverse `(e⁻¹)_*`). -/
theorem isEquivalence_iso_hom {A B : C} (e : A ≅ B) : IsEquivalence e.hom := by
  intro X
  refine ⟨eHomWhiskerLeft SSet X e.inv, ?_, ?_⟩
  · rw [← eHomWhiskerLeft_comp, e.hom_inv_id, eHomWhiskerLeft_id]
    exact ⟨Iso.refl _⟩
  · rw [← eHomWhiskerLeft_comp, e.inv_hom_id, eHomWhiskerLeft_id]
    exact ⟨Iso.refl _⟩

/-- The vertices of `Fun_ℒ(X, Y)` are exactly the 0-arrows of `ℒ`. -/
theorem _root_.CategoryTheory.Subcategory.homEquiv'_mem_funSpace_iff (S : Subcategory C)
    {X Y : C} (f : X ⟶ Y) :
    homEquiv' X Y f ∈ (S.funSpace X Y).obj (op ⦋0⦌) ↔ S.hom f := by
  have key : ∀ g : ⦋0⦌ ⟶ ⦋0⦌, (sHom X Y).map g.op (homEquiv' X Y f) = homEquiv' X Y f := by
    intro g
    rw [SimplexCategory.hom_zero_zero g]
    simp only [op_id, Functor.map_id, id_apply]
  constructor
  · intro h
    simpa only [key, Equiv.symm_apply_apply] using h 0
  · intro h i
    simpa only [key, Equiv.symm_apply_apply] using h

/-- The composite in `Fun(X, Z)` of the vertices `f` of `Fun(X, Y)` and `g` of
`Fun(Y, Z)` is the vertex `f ≫ g`. -/
theorem homEquiv'_symm_eComp_app (X Y Z : C) (a : sHom X Y _⦋0⦌) (b : sHom Y Z _⦋0⦌) :
    (homEquiv' X Z).symm ((eComp SSet.{v} X Y Z).app _ ((a, b) : (sHom X Y ⊗ sHom Y Z) _⦋0⦌)) =
      (homEquiv' X Y).symm a ≫ (homEquiv' Y Z).symm b := by
  obtain ⟨f, rfl⟩ := (homEquiv' X Y).surjective a
  obtain ⟨g, rfl⟩ := (homEquiv' Y Z).surjective b
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_eq]
  change _ = (sHom X Z).unitHomEquiv ((eHomEquiv SSet.{v}) (f ≫ g))
  rw [eHomEquiv_comp]
  rfl

/-- Composition of `𝒦` restricts to the `Fun_ℒ`: if all vertices of `σ` in `Fun(X, Y)` and of
`τ` in `Fun(Y, Z)` are 0-arrows of `ℒ`, so are all vertices of their composite in `Fun(X, Z)`. -/
theorem _root_.CategoryTheory.Subcategory.eComp_app_mem_funSpace (S : Subcategory C)
    {X Y Z : C} {n : SimplexCategoryᵒᵖ} {σ : (sHom X Y).obj n} {τ : (sHom Y Z).obj n}
    (hσ : σ ∈ (S.funSpace X Y).obj n) (hτ : τ ∈ (S.funSpace Y Z).obj n) :
    (eComp SSet.{v} X Y Z).app n ((σ, τ) : (sHom X Y ⊗ sHom Y Z).obj n) ∈
      (S.funSpace X Z).obj n := by
  intro i
  have h := NatTrans.naturality_apply (eComp SSet.{v} X Y Z)
    (SimplexCategory.const ⦋0⦌ n.unop i).op (x := ((σ, τ) : (sHom X Y ⊗ sHom Y Z).obj n))
  rw [← h]
  change S.hom ((homEquiv' X Z).symm ((eComp SSet.{v} X Y Z).app _
    (((sHom X Y).map _ σ, (sHom Y Z).map _ τ) : (sHom X Y ⊗ sHom Y Z) _⦋0⦌)))
  rw [homEquiv'_symm_eComp_app]
  exact S.comp_mem _ _ (hσ i) (hτ i)

/-- The inclusion `ℒ ↪ 𝒦` has hom maps the subcomplex inclusions `Fun_ℒ(X, Y) ↪ Fun(X, Y)`, which
are monomorphisms, and sends the vertex of a 0-arrow `f` of `ℒ` to the vertex `f` of `Fun(X, Y)`. -/
theorem _root_.CategoryTheory.Subcategory.FullOnPos.inclusion_map (S : Subcategory C)
    {X Y : S.FullOnPos} (f : X ⟶ Y) :
    (Subcategory.FullOnPos.inclusion S).map X Y = (S.funSpace X.1 Y.1).ι ∧
      Mono ((Subcategory.FullOnPos.inclusion S).map X Y) ∧
      eHomEquiv SSet.{v} f ≫ (Subcategory.FullOnPos.inclusion S).map X Y =
        eHomEquiv SSet.{v} f.1 :=
  ⟨rfl, inferInstanceAs (Mono (S.funSpace X.1 Y.1).ι), rfl⟩

/-- For the whole underlying category every simplex of `Fun(X, Y)` is spanned by its 0-arrows. -/
theorem wholeSubcategory_funSpace (X Y : C) : (wholeSubcategory C).funSpace X Y = ⊤ := by
  ext n σ
  simp only [Subcategory.funSpace, wholeSubcategory, op_unop, implies_true, Set.ofPred_true,
    Set.mem_univ, Subfunctor.top_obj, Set.top_eq_univ]

/-- A replete subcategory contains every object isomorphic to one of its objects, and the
isomorphism. -/
theorem _root_.CategoryTheory.Subcategory.IsReplete.obj_hom_of_iso {S : Subcategory C}
    (hS : S.IsReplete) {A B : C}
    (e : A ≅ B) (hA : A ∈ S.obj) : B ∈ S.obj ∧ S.hom e.hom := by
  have he := isEquivalence_iso_hom e
  have hB := (hS.obj_iff e.hom he).1 hA
  exact ⟨hB, hS.hom_of_isEquivalence e.hom hA hB he⟩

/-- The whole underlying category is replete. -/
theorem wholeSubcategory_isReplete : (wholeSubcategory C).IsReplete :=
  ⟨fun _ _ ↦ iff_of_true (Set.mem_univ _) (Set.mem_univ _), fun _ _ _ _ ↦ trivial,
    fun _ _ ↦ trivial⟩

/-- Along a global isofibration an isomorphism out of an object of `ℒ`, with its inverse, lies
in `ℒ`. -/
theorem _root_.CategoryTheory.Subcategory.IsGlobalIsofibration.of_iso {S : Subcategory C}
    (hS : S.IsGlobalIsofibration)
    {A B : C} (e : A ≅ B) (hA : A ∈ S.obj) : B ∈ S.obj ∧ S.hom e.hom ∧ S.hom e.inv :=
  hS e.hom e.inv (by rw [e.hom_inv_id]; exact ⟨Iso.refl _⟩)
    (by rw [e.inv_hom_id]; exact ⟨Iso.refl _⟩) hA

/-- The inclusion of the whole underlying category is a global isofibration. -/
theorem wholeSubcategory_isGlobalIsofibration : (wholeSubcategory C).IsGlobalIsofibration :=
  fun _ _ _ _ _ ↦ ⟨Set.mem_univ _, trivial, trivial⟩

/-- The inclusion of the whole underlying category is a local isofibration (each
`Fun_ℒ(A, B) ⟶ Fun(A, B)` is an isomorphism). -/
theorem wholeSubcategory_isLocalIsofibration : (wholeSubcategory C).IsLocalIsofibration := by
  intro A B _ _
  rw [wholeSubcategory_funSpace]
  exact ⟨inferInstance, fun _ _ _ _ ↦ inferInstance⟩

end CategoryTheory.InfinityCosmos

namespace EmbeddingSanity

open SSet InfinityCosmos Bicategory

/-- The cospan `Δ[1] --δ₀--> Δ[2] <--δ₂-- Δ[1]` in `sSet`. -/
noncomputable def faceCospan : WalkingCospan ⥤ SSet.{u} :=
  cospan (stdSimplex.δ (0 : Fin 3)) (stdSimplex.δ (2 : Fin 3))

/-- Inhabitant: the limit of the cospan `Δ[1] --δ₀--> Δ[2] <--δ₂-- Δ[1]` weighted by the
representable `WalkingCospan(left, −)`: vertex `Δ[1]`, with `π` sending each arrow `u` out of
`left` to the vertex `F u` of `Fun(Δ[1], F −)`. It is a flexible weighted limit
(`representableCone_isFlexibleLimit`: the Yoneda lemma for weighted limits, Kelly, Basic Concepts
of Enriched Category Theory, §3.1, and a single projective `0`-cell). Catalogue:
ht-def-flexible-weighted-limit-2. -/
noncomputable def faceCospanCone :
    WeightedCone ((evaluationLeftAdjoint SSet.{u} WalkingCospan.left).obj (𝟙_ SSet.{u}))
      faceCospan.{u} :=
  representableCone faceCospan.{u} WalkingCospan.left

/-- The inhabitant `faceCospanCone` is a flexible weighted limit cone with vertex `Δ[1]`. -/
theorem faceCospanCone_isFlexibleLimit :
    (faceCospanCone.{u}).IsFlexibleLimit ∧ (faceCospanCone.{u}).pt = Δ[1] :=
  ⟨representableCone_isFlexibleLimit faceCospan.{u} WalkingCospan.left, rfl⟩

/-- Inhabitant: the full subcategory of `𝒬𝒞𝑎𝑡` on the Kan complexes, the discrete ∞-categories of
`𝒬𝒞𝑎𝑡` (Riehl–Verity, Definition 1.2.26 and §6.1), with every functor between them.
Catalogue: ht-def-subcategory-full-on-positive-dimensional-arrows. -/
def kanSubcategory : Subcategory QCat.{u} where
  obj := {A | KanComplex A.obj}
  hom A B _ := KanComplex A.obj ∧ KanComplex B.obj
  src_mem _ _ _ h := h.1
  tgt_mem _ _ _ h := h.2
  id_mem _ h := ⟨h, h⟩
  comp_mem _ _ _ _ _ hf hg := ⟨hf.1, hg.2⟩

/-- The Kan complexes of `𝒬𝒞𝑎𝑡` form a local isofibration: the subcategory is full, so
`Fun_ℒ(A, B) = Fun(A, B)` and each inclusion is an isomorphism, hence a Joyal fibration. -/
theorem kanSubcategory_isLocalIsofibration : (kanSubcategory.{u}).IsLocalIsofibration := by
  intro A B hA hB
  have htop : kanSubcategory.funSpace A B = ⊤ := by
    ext n σ
    exact iff_of_true (fun _ ↦ ⟨hA, hB⟩) trivial
  rw [htop]
  exact ⟨inferInstance, fun _ _ _ _ ↦ inferInstance⟩

/-- The hom-categories of the strict bicategory `QCat`. -/
local instance homCategoryQCat (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- `E` is groupoidal: every 2-cell with codomain `E` in `h𝒬𝒞𝑎𝑡` is invertible, i.e. each
homotopy category `h Fun(X, E)` is a groupoid. -/
def IsGroupoidal (E : QCat.{u}) : Prop :=
  ∀ (X : QCat.{u}) {x y : hoFunctor.obj (sHom X E)} (φ : x ⟶ y), IsIso φ

/-- The point `𝟙_ sSet` is a quasi-category. -/
instance quasicategory_tensorUnit : Quasicategory (𝟙_ SSet.{u}) :=
  ⟨fun _ _ _ _ _ ↦ ⟨CartesianMonoidalCategory.toUnit _,
    CartesianMonoidalCategory.toUnit_unique _ _⟩⟩

/-- The point as an object of `QCat`. -/
noncomputable abbrev ptQ : QCat.{u} := ⟨𝟙_ SSet.{u}, inferInstance⟩

/-- Isomorphic vertices of `Fun(P, Q)` are isomorphic 1-cells of the bicategory `QCat`. -/
theorem nonempty_iso_of_vertexIso {P Q : QCat.{u}} {f g : P ⟶ Q}
    (h : VertexIso (sHom P Q) (homEquiv' P Q f) (homEquiv' P Q g)) : Nonempty (f ≅ g) := by
  obtain ⟨e⟩ := h
  exact ⟨⟨CatEnrichedOrdinary.Hom.mk e.hom, CatEnrichedOrdinary.Hom.mk e.inv,
    CatEnrichedOrdinary.Hom.ext _ _ e.hom_inv_id, CatEnrichedOrdinary.Hom.ext _ _ e.inv_hom_id⟩⟩

/-- A 2-cell of `QCat` is invertible when its underlying morphism of `h Fun(P, Q)` is. -/
theorem isIso_of_isIso_base {P Q : QCat.{u}} {f g : P ⟶ Q} (θ : f ⟶ g)
    (h : IsIso (CatEnrichedOrdinary.Hom.base θ)) : IsIso θ :=
  ⟨⟨CatEnrichedOrdinary.Hom.mk (inv (CatEnrichedOrdinary.Hom.base θ)),
    CatEnrichedOrdinary.Hom.ext _ _ (IsIso.hom_inv_id _),
    CatEnrichedOrdinary.Hom.ext _ _ (IsIso.inv_hom_id _)⟩⟩

/-- The underlying morphism of `h Fun(P, Q)` of an invertible 2-cell of `QCat` is invertible. -/
theorem isIso_base_of_isIso {P Q : QCat.{u}} {f g : P ⟶ Q} (θ : f ⟶ g) [IsIso θ] :
    IsIso (CatEnrichedOrdinary.Hom.base θ) :=
  ⟨⟨CatEnrichedOrdinary.Hom.base (inv θ),
    congrArg CatEnrichedOrdinary.Hom.base (IsIso.hom_inv_id θ),
    congrArg CatEnrichedOrdinary.Hom.base (IsIso.inv_hom_id θ)⟩⟩

/-- In any bicategory, invertibility of 2-cells into `P` transfers along `u : P ⟶ Q` with an
invertible 2-cell `v ≫ u ≅ 𝟙`. -/
theorem isIso_of_whisker {B : Type*} [Bicategory B] {T P Q : B} (u : P ⟶ Q) (v : Q ⟶ P)
    (ε : v ≫ u ≅ 𝟙 Q) (hP : ∀ {a b : T ⟶ P} (θ : a ⟶ b), IsIso θ) {a b : T ⟶ Q}
    (θ : a ⟶ b) : IsIso θ := by
  have := hP (θ ▷ v)
  have h1 : IsIso (θ ▷ (v ≫ u)) := by
    rw [Bicategory.whiskerRight_comp]
    infer_instance
  have h2 : IsIso (θ ▷ 𝟙 Q) := by
    have e : θ ▷ 𝟙 Q = inv (a ◁ ε.hom) ≫ θ ▷ (v ≫ u) ≫ b ◁ ε.hom := by
      rw [← Bicategory.whisker_exchange, IsIso.inv_hom_id_assoc]
    rw [e]
    infer_instance
  rw [Bicategory.whiskerRight_id] at h2
  have e : θ = (rightUnitor a).inv ≫ ((rightUnitor a).hom ≫ θ ≫ (rightUnitor b).inv) ≫
      (rightUnitor b).hom := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [e]
  infer_instance

/-- The equivalence `h R ≌ h Fun(𝟙, R)` of the unit isomorphism `R ≅ R^𝟙`. -/
noncomputable def hoPtEquiv (R : QCat.{u}) :
    CategoryTheory.Equivalence (hoFunctor.obj R.obj) (hoFunctor.obj (sHom ptQ R)) :=
  Cat.equivOfIso (hoFunctor.mapIso (MonoidalClosed.unitNatIso.app R.obj))

/-- `h R` is a groupoid iff every 2-cell of `QCat` out of the point into `R` is invertible. -/
theorem groupoid_iff_ptQ (R : QCat.{u}) :
    (∀ {x y : hoFunctor.obj R.obj} (φ : x ⟶ y), IsIso φ) ↔
      ∀ {a b : ptQ ⟶ R} (θ : a ⟶ b), IsIso θ := by
  constructor
  · intro h a b θ
    apply isIso_of_isIso_base
    have := h ((hoPtEquiv R).inverse.map (CatEnrichedOrdinary.Hom.base θ))
    exact isIso_of_fully_faithful (hoPtEquiv R).inverse _
  · intro h x y φ
    suffices hD : ∀ {x' y' : hoFunctor.obj (sHom ptQ R)} (ψ : x' ⟶ y'), IsIso ψ by
      have := hD ((hoPtEquiv R).functor.map φ)
      exact isIso_of_fully_faithful (hoPtEquiv R).functor _
    intro x' y' ψ
    obtain ⟨a, rfl⟩ := (CatEnrichedOrdinary.homEquiv (a := ptQ) (b := R)).surjective x'
    obtain ⟨b, rfl⟩ := (CatEnrichedOrdinary.homEquiv (a := ptQ) (b := R)).surjective y'
    have := h (CatEnrichedOrdinary.Hom.mk ψ)
    exact isIso_base_of_isIso (CatEnrichedOrdinary.Hom.mk ψ)

/-- The quasi-category `Fun(X, A)` as an object of `QCat`. -/
abbrev funQ (X A : QCat.{u}) : QCat.{u} :=
  ⟨X ⟶[SSet.{u}] A, IsQuasicategoricallyEnriched.quasicategory X A⟩

/-- Groupoidality transfers along `u : Fun(X, A) ⟶ Fun(X, B)` with `v ≫ u ≅ 𝟙` in `h𝒬𝒞𝑎𝑡`. -/
theorem groupoid_transfer {P Q : QCat.{u}} (u : P ⟶ Q) (v : Q ⟶ P) (ε : v ≫ u ≅ 𝟙 Q)
    (hP : ∀ {x y : hoFunctor.obj P.obj} (φ : x ⟶ y), IsIso φ) {x y : hoFunctor.obj Q.obj}
    (φ : x ⟶ y) : IsIso φ :=
  (groupoid_iff_ptQ Q).2 (@isIso_of_whisker QCat.{u} _ ptQ P Q u v ε ((groupoid_iff_ptQ P).1 hP)) φ

/-- Groupoidality is invariant under equivalence in `𝒬𝒞𝑎𝑡`. -/
theorem isGroupoidal_iff_of_isEquivalence {A B : QCat.{u}} (f : A ⟶ B) (hf : IsEquivalence f) :
    IsGroupoidal A ↔ IsGroupoidal B := by
  have key : ∀ X : QCat.{u}, ∃ (u : funQ X A ⟶ funQ X B) (v : funQ X B ⟶ funQ X A),
      Nonempty (u ≫ v ≅ 𝟙 _) ∧ Nonempty (v ≫ u ≅ 𝟙 _) := by
    intro X
    obtain ⟨g, h1, h2⟩ := hf X
    exact ⟨ObjectProperty.homMk (eHomWhiskerLeft SSet X f), ObjectProperty.homMk g,
      nonempty_iso_of_vertexIso h1, nonempty_iso_of_vertexIso h2⟩
  constructor
  · intro hA X x y φ
    obtain ⟨u, v, -, ⟨ε⟩⟩ := key X
    exact groupoid_transfer (P := funQ X A) (Q := funQ X B) u v ε (hA X) φ
  · intro hB X x y φ
    obtain ⟨u, v, ⟨η⟩, -⟩ := key X
    exact groupoid_transfer (P := funQ X B) (Q := funQ X A) v u η (hB X) φ

/-- The full subcategory of `𝒬𝒞𝑎𝑡` on the groupoidal ∞-categories. -/
def groupoidalSubcategory : Subcategory QCat.{u} where
  obj := {A | IsGroupoidal A}
  hom A B _ := IsGroupoidal A ∧ IsGroupoidal B
  src_mem _ _ _ h := h.1
  tgt_mem _ _ _ h := h.2
  id_mem _ h := ⟨h, h⟩
  comp_mem _ _ _ _ _ hf hg := ⟨hf.1, hg.2⟩

/-- Inhabitant: the groupoidal ∞-categories (every 2-cell into them invertible; in `𝒬𝒞𝑎𝑡` these
are the discrete ∞-categories, the Kan complexes) form a replete subcategory of `𝒬𝒞𝑎𝑡`
(Riehl–Verity, Definition 6.3.1 and the example of discrete ∞-categories, §6.1). Catalogue:
ht-def-replete-subcategory. -/
theorem groupoidalSubcategory_isReplete : (groupoidalSubcategory.{u}).IsReplete where
  obj_iff f hf := isGroupoidal_iff_of_isEquivalence f hf
  hom_of_isEquivalence _ hA hB _ := ⟨hA, hB⟩
  hom_of_iso h _ := h

/-- The point is groupoidal: each `h Fun(X, 𝟙)` is the terminal category. -/
theorem isGroupoidal_ptQ : IsGroupoidal ptQ.{u} := by
  intro X x y φ
  have hT : IsTerminal (sHom X ptQ.{u}) :=
    IsTerminal.isTerminalObj (ihom X.obj) _ CartesianMonoidalCategory.isTerminalTensorUnit
  let i : sHom X ptQ.{u} ≅ 𝟙_ SSet.{u} :=
    hT.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  let e := Cat.equivOfIso
    (hoFunctor.mapIso i ≪≫ (asIso (Functor.LaxMonoidal.ε hoFunctor.{u})).symm)
  have : IsIso (e.functor.map φ) := by
    generalize e.functor.obj x = x', e.functor.obj y = y', e.functor.map φ = ψ
    obtain ⟨⟨⟨⟨⟩⟩⟩⟩ := x'
    obtain ⟨⟨⟨⟨⟩⟩⟩⟩ := y'
    obtain ⟨⟨⟨⟨⟨⟩⟩⟩⟩⟩ := ψ
    exact ⟨⟨𝟙 _, rfl, rfl⟩⟩
  exact isIso_of_fully_faithful e.functor φ

/-- The quasi-category `N(Fin 2)` (the nerve of the arrow `0 ⟶ 1`) is not groupoidal: the arrow
is a non-invertible 2-cell out of the point. -/
theorem not_isGroupoidal_nerve_fin_two : ¬ IsGroupoidal ⟨nerve (Fin 2), inferInstance⟩ := by
  intro h
  let R : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
  have h2 : ∀ {a b : ptQ ⟶ R} (θ : a ⟶ b), IsIso θ := fun θ ↦ isIso_of_isIso_base θ (h ptQ _)
  have h3 : ∀ {x y : hoFunctor.obj R.obj} (φ : x ⟶ y), IsIso φ :=
    fun φ ↦ (groupoid_iff_ptQ R).2 h2 φ
  let e := Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of (Fin 2)))
  let φ : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have : IsIso (e.inverse.map φ) := h3 (e.inverse.map φ)
  have : IsIso φ := isIso_of_fully_faithful e.inverse φ
  exact absurd (leOfHom (inv φ)) (by decide)

section PtCosmos

open CartesianMonoidalCategory

/-- The one-object, one-morphism category (the degenerate parameter). -/
def PtCat : Type := Discrete PUnit.{1}

instance : Category.{0} PtCat := inferInstanceAs (Category (Discrete PUnit.{1}))

/-- The unique morphism of `PtCat`. -/
def ptHom (X Y : PtCat) : X ⟶ Y := Discrete.eqToHom (Subsingleton.elim (α := PUnit) _ _)

instance (X Y : PtCat) : Subsingleton (X ⟶ Y) :=
  inferInstanceAs (Subsingleton (Discrete.mk PUnit.unit ⟶ Discrete.mk PUnit.unit))

instance : EnrichedCategory SSet.{0} PtCat where
  Hom _ _ := 𝟙_ SSet.{0}
  id _ := 𝟙 _
  comp _ _ _ := toUnit _
  id_comp _ _ := toUnit_unique _ _
  comp_id _ _ := toUnit_unique _ _
  assoc _ _ _ _ := toUnit_unique _ _

/-- Every functor space of `PtCat` is the point, terminal. -/
def ptIsTerminal_eHom (X Y : PtCat) : IsTerminal (X ⟶[SSet.{0}] Y) := isTerminalTensorUnit

instance : SimplicialCategory PtCat where
  homEquiv := ⟨fun _ ↦ toUnit _, fun _ ↦ ptHom _ _, fun _ ↦ Subsingleton.elim _ _,
    fun _ ↦ (ptIsTerminal_eHom _ _).hom_ext _ _⟩
  homEquiv_id _ := (ptIsTerminal_eHom _ _).hom_ext _ _
  homEquiv_comp _ _ := (ptIsTerminal_eHom _ _).hom_ext _ _

/-- Every map of `PtCat` is an isofibration. -/
instance : CategoryWithFibrations PtCat := ⟨⊤⟩

/-- A cone in `sSet` with terminal apex over a diagram of terminal objects is a limit cone. -/
def isLimitOfTerminal {J : Type*} [Category J] {F : J ⥤ SSet.{0}} (c : Cone F)
    (hc : IsTerminal c.pt) (hF : ∀ j, IsTerminal (F.obj j)) : IsLimit c where
  lift s := hc.from s.pt
  fac _ j := (hF j).hom_ext _ _
  uniq _ _ _ := hc.hom_ext _ _

/-- Every cone in `PtCat` is a simplicially enriched limit: all functor spaces are the point. -/
theorem ptIsEnrichedLimit {J : Type*} [Category J] {F : J ⥤ PtCat} (c : Cone F) :
    IsEnrichedLimit c where
  isLimit := ⟨{ lift _ := ptHom _ _
                fac _ _ := Subsingleton.elim _ _
                uniq _ _ _ := Subsingleton.elim _ _ }⟩
  isLimit_eCoyoneda X :=
    ⟨isLimitOfTerminal _ (ptIsTerminal_eHom X c.pt) fun j ↦ ptIsTerminal_eHom X (F.obj j)⟩

/-- The cone with apex the unique object of `PtCat`. -/
def ptCone {J : Type*} [Category J] (F : J ⥤ PtCat) : Cone F :=
  ⟨⟨⟨⟩⟩, ⟨fun _ ↦ ptHom _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩

/-- Cotensors `A^U = A` in `PtCat`. -/
def ptCotensor (U : SSet.{0}) (A : PtCat) : EnrichedCotensor SSet.{0} U A where
  obj := A
  counit := toUnit _
  isIso_comparison X := isIso_of_isTerminal (ptIsTerminal_eHom X A)
    (IsTerminal.isTerminalObj (ihom U) _ (ptIsTerminal_eHom X A)) _

/-- The terminal ∞-cosmos `PtCat`: every cosmological limit is the point and every
`Fun(X, p)` is an isomorphism, hence a Joyal fibration. -/
instance ptCat_infinityCosmos : InfinityCosmos PtCat where
  quasicategory _ _ := inferInstanceAs (SSet.Quasicategory (𝟙_ SSet.{0}))
  nonempty_cotensor U A := ⟨ptCotensor U A⟩
  exists_product _ F := ⟨ptCone F, ptIsEnrichedLimit _⟩
  exists_pullback F _ := ⟨ptCone F, ptIsEnrichedLimit _⟩
  exists_tower F _ := ⟨ptCone F, ptIsEnrichedLimit _⟩
  fibration_of_isIso _ := ⟨trivial⟩
  fibration_of_isTerminal _ _ := ⟨trivial⟩
  comp := ⟨by intros; trivial⟩
  product _ := ⟨by intros; trivial⟩
  baseChange := ⟨by intros; trivial⟩
  tower _ _ _ _ := ⟨trivial⟩
  leibniz := by intros; exact ⟨trivial⟩
  fun_fibration X A B p _ := by
    have : IsIso (eHomWhiskerLeft SSet.{0} X p) :=
      isIso_of_isTerminal (ptIsTerminal_eHom X A) (ptIsTerminal_eHom X B) _
    exact MorphismProperty.rlp_of_isIso _ _

/-- The empty subcategory (no objects, no 0-arrows). -/
def emptySubcategory (C : Type*) [Category C] : Subcategory C where
  obj := ∅
  hom _ _ _ := False
  src_mem _ _ _ h := h.elim
  tgt_mem _ _ _ h := h.elim
  id_mem _ h := h.elim
  comp_mem _ _ _ _ _ h _ := h

/-- The empty subcategory of the terminal ∞-cosmos is not closed under flexible weighted limits:
it misses the point, the flexible limit of the empty diagram weighted by `∅`. -/
theorem emptySubcategory_not_isClosedUnderFlexibleLimits :
    ¬ (emptySubcategory PtCat).IsClosedUnderFlexibleLimits := by
  intro h
  let c : WeightedCone (Functor.empty SSet.{0} : Discrete PEmpty.{1} ⥤ SSet.{0})
      (Functor.empty PtCat : Discrete PEmpty.{1} ⥤ PtCat) :=
    ⟨⟨⟨⟩⟩, { app j := j.as.elim, naturality j := j.as.elim }⟩
  have hc : c.IsFlexibleLimit := ⟨SSet.isFlexibleWeight_empty, fun A X _ ↦
    ⟨(ptIsTerminal_eHom X c.pt).from A, fun j ↦ j.as.elim,
      fun _ _ ↦ (ptIsTerminal_eHom X c.pt).hom_ext _ _⟩⟩
  exact (h (Discrete PEmpty.{1}) _ _ c hc (fun j ↦ j.as.elim) fun {i} ↦ i.as.elim).1

/-- The cone over the constant tower at the point of `PtCat`, every component the unique map. -/
noncomputable def ptTowerCone :
    SimplicialCategory.WeightedCone SSet.isoTowerWeight.{0}
      ((Functor.const ℕᵒᵖ : PtCat ⥤ ℕᵒᵖ ⥤ PtCat).obj ⟨⟨⟩⟩) where
  pt := ⟨⟨⟩⟩
  π := { app _ := toUnit _, naturality _ _ _ := toUnit_unique _ _ }

/-- Degenerate case: the constant tower at the point of the terminal ∞-cosmos has the point as
its iso-tower. -/
theorem ptTowerCone_isIsoTower :
    SimplicialCategory.IsIsoTower ((Functor.const ℕᵒᵖ : PtCat ⥤ ℕᵒᵖ ⥤ PtCat).obj ⟨⟨⟩⟩)
      ptTowerCone := fun A X _ ↦
  ⟨(ptIsTerminal_eHom X _).from A, fun _ ↦ (ptIsTerminal_eHom X _).hom_ext _ _,
    fun _ _ ↦ (ptIsTerminal_eHom X _).hom_ext _ _⟩

/-- The cone over the constant cospan at the point of `PtCat`, weighted by the iso-comma weight,
every component the unique map. -/
noncomputable def ptIsoCommaCone :
    SimplicialCategory.WeightedCone SSet.isoCommaWeight.{0}
      (cospan (ptHom ⟨⟨⟩⟩ ⟨⟨⟩⟩) (ptHom ⟨⟨⟩⟩ ⟨⟨⟩⟩)) where
  pt := ⟨⟨⟩⟩
  π := { app _ := toUnit _, naturality _ _ _ := toUnit_unique _ _ }

/-- Degenerate case: in the terminal ∞-cosmos the point is the iso-comma of the constant cospan
`pt --id--> pt <--id-- pt`. -/
theorem ptIsoCommaCone_isIsoComma :
    SimplicialCategory.IsIsoComma (ptHom ⟨⟨⟩⟩ ⟨⟨⟩⟩) (ptHom ⟨⟨⟩⟩ ⟨⟨⟩⟩) ptIsoCommaCone :=
  fun A X _ ↦ ⟨(ptIsTerminal_eHom X _).from A, fun _ ↦ (ptIsTerminal_eHom X _).hom_ext _ _,
    fun _ _ ↦ (ptIsTerminal_eHom X _).hom_ext _ _⟩

end PtCosmos

section BoolCosmos

open CartesianMonoidalCategory

/-- The codiscrete category on `Bool`: two objects, one morphism between any two. -/
def BoolCat : Type := Codiscrete Bool

instance : Category.{0} BoolCat := inferInstanceAs (Category (Codiscrete Bool))

instance (X Y : BoolCat) : Subsingleton (X ⟶ Y) :=
  inferInstanceAs (Subsingleton (Codiscrete.mk X.as ⟶ Codiscrete.mk Y.as))

instance : EnrichedCategory SSet.{0} BoolCat where
  Hom _ _ := 𝟙_ SSet.{0}
  id _ := 𝟙 _
  comp _ _ _ := toUnit _
  id_comp _ _ := toUnit_unique _ _
  comp_id _ _ := toUnit_unique _ _
  assoc _ _ _ _ := toUnit_unique _ _

/-- Every functor space of `BoolCat` is the point, terminal. -/
def boolIsTerminal_eHom (X Y : BoolCat) : IsTerminal (X ⟶[SSet.{0}] Y) := isTerminalTensorUnit

instance : SimplicialCategory BoolCat where
  homEquiv := ⟨fun _ ↦ toUnit _, fun _ ↦ ⟨⟩, fun _ ↦ Subsingleton.elim _ _,
    fun _ ↦ (boolIsTerminal_eHom _ _).hom_ext _ _⟩
  homEquiv_id _ := (boolIsTerminal_eHom _ _).hom_ext _ _
  homEquiv_comp _ _ := (boolIsTerminal_eHom _ _).hom_ext _ _

/-- The subcategory of `BoolCat` on the object `true` with its identity only. -/
def trueSubcategory : Subcategory BoolCat where
  obj := {⟨true⟩}
  hom X Y _ := X = ⟨true⟩ ∧ Y = ⟨true⟩
  src_mem _ _ _ h := h.1
  tgt_mem _ _ _ h := h.2
  id_mem _ h := ⟨h, h⟩
  comp_mem _ _ _ _ _ hf hg := ⟨hf.1, hg.2⟩

/-- Non-instance: the subcategory on `true` alone is not a global isofibration, since
`true ≅ false` in `BoolCat` and `false` is not in it. -/
theorem trueSubcategory_not_isGlobalIsofibration :
    ¬ trueSubcategory.IsGlobalIsofibration := by
  intro h
  have := (h.of_iso (Codiscrete.iso ⟨true⟩ ⟨false⟩ : (⟨true⟩ : BoolCat) ≅ ⟨false⟩) rfl).1
  exact Bool.false_ne_true (congrArg Codiscrete.as (Set.mem_singleton_iff.mp this))

end BoolCosmos

end EmbeddingSanity

namespace EmbeddingSanity

open Enriched.FunctorCategory

/-- Currying for the self-enrichment of `SSet`, `(A ⟶ [B, Y]) ≃ (B × A ⟶ Y)`. -/
noncomputable def sHomCurry (A B Y : SSet.{v}) :
    (A ⟶ EnrichedCategory.Hom (V := SSet.{v}) B Y) ≃ (B ⊗ A ⟶ Y) :=
  (Functor.functorHomEquiv B Y A).trans (Functor.homObjEquiv B Y A)

/-- `sHomCurry` is natural in the source `A`. -/
theorem sHomCurry_naturality {A A' B Y : SSet.{v}} (a : A' ⟶ A)
    (h : A ⟶ EnrichedCategory.Hom (V := SSet.{v}) B Y) :
    sHomCurry A' B Y (a ≫ h) = B ◁ a ≫ sHomCurry A B Y h := by
  ext n ⟨b, x⟩
  rfl

/-- `sHomCurry` turns postcomposition `[B, k]` into `≫ k`. -/
theorem sHomCurry_whiskerLeft {A B Y Z : SSet.{v}} (k : Y ⟶ Z)
    (h : A ⟶ EnrichedCategory.Hom (V := SSet.{v}) B Y) :
    sHomCurry A B Z (h ≫ eHomWhiskerLeft SSet.{v} B k) = sHomCurry A B Y h ≫ k := by
  ext n ⟨b, x⟩
  rfl

/-- `sHomCurry` turns precomposition `[k, Y]` into `k ▷ A ≫ ·`. -/
theorem sHomCurry_whiskerRight {A B B' Y : SSet.{v}} (k : B' ⟶ B)
    (h : A ⟶ EnrichedCategory.Hom (V := SSet.{v}) B Y) :
    sHomCurry A B' Y (h ≫ eHomWhiskerRight SSet.{v} k Y) = k ▷ A ≫ sHomCurry A B Y h := by
  ext n ⟨b, x⟩
  rfl

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {J : Type w} [Category.{w'} J]

/-- A family `A × W j ⟶ G j` natural in `j` gives a wedge into `[W j, G j]`. -/
theorem sHomCurry_symm_wedge {W G : J ⥤ SSet.{v}} {A : SSet.{v}} (μ : W ⋙ tensorLeft A ⟶ G)
    {i j : J} (f : i ⟶ j) :
    (sHomCurry A (W.obj i) (G.obj i)).symm ((β_ (W.obj i) A).hom ≫ μ.app i) ≫
        eHomWhiskerLeft SSet.{v} (W.obj i) (G.map f) =
      (sHomCurry A (W.obj j) (G.obj j)).symm ((β_ (W.obj j) A).hom ≫ μ.app j) ≫
        eHomWhiskerRight SSet.{v} (W.map f) (G.obj j) := by
  apply (sHomCurry A (W.obj i) (G.obj j)).injective
  rw [sHomCurry_whiskerLeft, sHomCurry_whiskerRight, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, Category.assoc, ← μ.naturality f,
    BraidedCategory.braiding_naturality_left_assoc]
  rfl

/-- The family `Fun(X, L) ⟶ [W j, Fun(X, F j)]` induced by a weighted cone. -/
noncomputable def coneComparison {W : J ⥤ SSet.{v}} {F : J ⥤ C}
    (c : SimplicialCategory.WeightedCone W F) (X : C) (j : J) :
    (X ⟶[SSet.{v}] c.pt) ⟶
      EnrichedCategory.Hom (V := SSet.{v}) (W.obj j) (X ⟶[SSet.{v}] F.obj j) :=
  (sHomCurry _ _ _).symm ((β_ (W.obj j) _).hom ≫ (X ⟶[SSet.{v}] c.pt) ◁ c.π.app j ≫
    eComp SSet.{v} X c.pt (F.obj j))

/-- On `A`-points, `coneComparison` is composition with the cone, `∘ (g ⊗ π)`. -/
theorem sHomCurry_comp_coneComparison {W : J ⥤ SSet.{v}} {F : J ⥤ C}
    (c : SimplicialCategory.WeightedCone W F) (X : C) (j : J) {A : SSet.{v}}
    (g : A ⟶ (X ⟶[SSet.{v}] c.pt)) :
    sHomCurry _ _ _ (g ≫ coneComparison c X j) =
      (β_ (W.obj j) A).hom ≫ (g ⊗ₘ c.π.app j) ≫ eComp SSet.{v} X c.pt (F.obj j) := by
  rw [sHomCurry_naturality, coneComparison, Equiv.apply_symm_apply,
    BraidedCategory.braiding_naturality_right_assoc, MonoidalCategory.tensorHom_def (C := SSet.{v})]
  exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm

/-- `g : A ⟶ Fun(X, L)` composed with a weighted cone, `A × W j ⟶ Fun(X, F j)`. -/
@[simps]
noncomputable def coneNatTrans {W : J ⥤ SSet.{v}} {F : J ⥤ C}
    (c : SimplicialCategory.WeightedCone W F) (X : C) {A : SSet.{v}}
    (g : A ⟶ (X ⟶[SSet.{v}] c.pt)) : W ⋙ tensorLeft A ⟶ F ⋙ eCoyoneda SSet.{v} X where
  app j := (g ⊗ₘ c.π.app j) ≫ eComp SSet.{v} X c.pt (F.obj j)
  naturality i j f := by
    have h : W.map f ≫ c.π.app j = c.π.app i ≫ eHomWhiskerLeft SSet.{v} c.pt (F.map f) :=
      c.π.naturality f
    change A ◁ W.map f ≫ (g ⊗ₘ c.π.app j) ≫ eComp SSet.{v} X c.pt (F.obj j) =
      ((g ⊗ₘ c.π.app i) ≫ eComp SSet.{v} X c.pt (F.obj i)) ≫
        eHomWhiskerLeft SSet.{v} X (F.map f)
    erw [← Category.assoc, MonoidalCategory.whiskerLeft_comp_tensorHom, h,
      ← MonoidalCategory.tensorHom_comp_whiskerLeft, Category.assoc, Category.assoc,
      eComp_eHomWhiskerLeft]
    rfl

/-- `coneComparison` is the curried form of `coneNatTrans` at the identity. -/
theorem coneComparison_eq {W : J ⥤ SSet.{v}} {F : J ⥤ C}
    (c : SimplicialCategory.WeightedCone W F) (X : C) (j : J) :
    coneComparison c X j = (sHomCurry _ _ _).symm
      ((β_ (W.obj j) _).hom ≫ (coneNatTrans c X (𝟙 _)).app j) := by
  rw [coneComparison, coneNatTrans_app, MonoidalCategory.id_tensorHom]
  rfl

/-- The comparison `Fun(X, L) ⟶ ∫_j [W j, Fun(X, F j)]` induced by a weighted cone. -/
noncomputable def endComparison {W : J ⥤ SSet.{v}} {F : J ⥤ C}
    (c : SimplicialCategory.WeightedCone W F) (X : C)
    [HasEnrichedHom SSet.{v} W (F ⋙ eCoyoneda SSet.{v} X)] :
    (X ⟶[SSet.{v}] c.pt) ⟶ enrichedHom SSet.{v} W (F ⋙ eCoyoneda SSet.{v} X) :=
  end_.lift (coneComparison c X) fun i j f ↦ by
    simp only [coneComparison_eq]
    exact sHomCurry_symm_wedge (coneNatTrans c X (𝟙 _)) f

/-- The `j`-th projection of `endComparison` is `coneComparison`. -/
theorem endComparison_π {W : J ⥤ SSet.{v}} {F : J ⥤ C}
    (c : SimplicialCategory.WeightedCone W F) (X : C)
    [HasEnrichedHom SSet.{v} W (F ⋙ eCoyoneda SSet.{v} X)] (j : J) :
    endComparison c X ≫ enrichedHomπ SSet.{v} W (F ⋙ eCoyoneda SSet.{v} X) j =
      coneComparison c X j :=
  end_.lift_π _ _ j

/-- A natural family `A × W j ⟶ G j` as an `A`-point of `∫_j [W j, G j]`. -/
noncomputable def endPoint {W G : J ⥤ SSet.{v}} [HasEnrichedHom SSet.{v} W G] {A : SSet.{v}}
    (μ : W ⋙ tensorLeft A ⟶ G) : A ⟶ enrichedHom SSet.{v} W G :=
  end_.lift (fun j ↦ (sHomCurry A (W.obj j) (G.obj j)).symm ((β_ (W.obj j) A).hom ≫ μ.app j))
    fun _ _ f ↦ sHomCurry_symm_wedge μ f

/-- An `A`-point of `∫_j [W j, G j]` as a natural family `A × W j ⟶ G j`. -/
@[simps]
noncomputable def pointNatTrans {W G : J ⥤ SSet.{v}} [HasEnrichedHom SSet.{v} W G]
    {A : SSet.{v}} (h : A ⟶ enrichedHom SSet.{v} W G) : W ⋙ tensorLeft A ⟶ G where
  app j := (β_ (W.obj j) A).inv ≫ sHomCurry _ _ _ (h ≫ enrichedHomπ SSet.{v} W G j)
  naturality i j f := by
    change A ◁ W.map f ≫ _ = _ ≫ G.map f
    rw [Category.assoc, ← sHomCurry_whiskerLeft, Category.assoc, enrichedHom_condition,
      ← Category.assoc h, sHomCurry_whiskerRight, ← Category.assoc,
      BraidedCategory.braiding_inv_naturality_right, Category.assoc]

/-- Every `A`-point of the end comes from its natural family. -/
theorem endPoint_pointNatTrans {W G : J ⥤ SSet.{v}} [HasEnrichedHom SSet.{v} W G]
    {A : SSet.{v}} (h : A ⟶ enrichedHom SSet.{v} W G) : endPoint (pointNatTrans h) = h :=
  end_.hom_ext fun j ↦ (end_.lift_π _ _ j).trans (by
    rw [pointNatTrans_app, Iso.hom_inv_id_assoc, Equiv.symm_apply_apply]
    rfl)

/-- `g ≫ endComparison = endPoint μ` is the factorisation condition of `IsLimit`. -/
theorem comp_endComparison_eq_iff {W : J ⥤ SSet.{v}} {F : J ⥤ C}
    (c : SimplicialCategory.WeightedCone W F) (X : C)
    [HasEnrichedHom SSet.{v} W (F ⋙ eCoyoneda SSet.{v} X)] {A : SSet.{v}}
    (g : A ⟶ (X ⟶[SSet.{v}] c.pt)) (μ : W ⋙ tensorLeft A ⟶ F ⋙ eCoyoneda SSet.{v} X) :
    g ≫ endComparison c X = endPoint μ ↔
      ∀ j : J, (g ⊗ₘ c.π.app j) ≫ eComp SSet.{v} X c.pt (F.obj j) = μ.app j := by
  constructor
  · intro h j
    have h' : g ≫ coneComparison c X j =
        (sHomCurry _ _ _).symm ((β_ (W.obj j) A).hom ≫ μ.app j) := by
      erw [← endComparison_π, ← Category.assoc, h]
      exact end_.lift_π _ _ j
    have h'' := congrArg (sHomCurry _ _ _) h'
    erw [sHomCurry_comp_coneComparison, Equiv.apply_symm_apply] at h''
    exact (cancel_epi _).1 h''
  · intro h
    refine end_.hom_ext fun j ↦ ?_
    erw [Category.assoc, endComparison_π]
    refine Eq.trans ?_ (end_.lift_π _ _ j).symm
    apply (sHomCurry _ _ _).injective
    erw [sHomCurry_comp_coneComparison, Equiv.apply_symm_apply, h j]
    rfl

end EmbeddingSanity

namespace CategoryTheory.SimplicialCategory

open Enriched.FunctorCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {J : Type w} [Category.{w'} J]

/-- (A.6.6) on an ordinary index: `c` is a weighted limit iff for every `X` the comparison
`Fun(X, L) ⟶ ∫_j [W j, Fun(X, F j)]` induced by `π` is an isomorphism of simplicial sets.
The end is assumed to exist (the instance hypothesis). Naturality of the comparison in `X` is not
stated here. -/
theorem WeightedCone.isLimit_iff_isIso_endComparison {W : J ⥤ SSet.{v}} {F : J ⥤ C}
    (c : WeightedCone W F) [∀ X : C, HasEnrichedHom SSet.{v} W (F ⋙ eCoyoneda SSet.{v} X)] :
    c.IsLimit ↔ ∀ X : C, IsIso (EmbeddingSanity.endComparison c X) := by
  constructor
  · intro hc X
    rw [isIso_iff_yoneda_map_bijective]
    intro A
    constructor
    · intro g₁ g₂ h
      obtain ⟨g, -, hg⟩ := hc A X (EmbeddingSanity.coneNatTrans c X g₁)
      have e₁ : g₁ ≫ EmbeddingSanity.endComparison c X =
          EmbeddingSanity.endPoint (EmbeddingSanity.coneNatTrans c X g₁) :=
        (EmbeddingSanity.comp_endComparison_eq_iff c X g₁ _).2 fun _ ↦ rfl
      exact (hg g₁ fun _ ↦ rfl).trans (hg g₂
        ((EmbeddingSanity.comp_endComparison_eq_iff c X g₂ _).1 (h.symm.trans e₁))).symm
    · intro h
      obtain ⟨g, hg, -⟩ := hc A X (EmbeddingSanity.pointNatTrans h)
      refine ⟨g, ?_⟩
      dsimp only
      rw [(EmbeddingSanity.comp_endComparison_eq_iff c X g _).2 hg,
        EmbeddingSanity.endPoint_pointNatTrans]
  · intro hc A X μ
    refine ⟨EmbeddingSanity.endPoint μ ≫ inv (EmbeddingSanity.endComparison c X),
      (EmbeddingSanity.comp_endComparison_eq_iff c X _ μ).1 (by simp only [Category.assoc,
        IsIso.inv_hom_id, Category.comp_id]), fun g hg ↦ ?_⟩
    rw [← (EmbeddingSanity.comp_endComparison_eq_iff c X g μ).2 hg, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]

/-- The representable weight `J(a, −)`: for every `X`, `Fun(X, F a) ≅ ∫_j [J(a, j), Fun(X, F j)]`
by composition with the representable cone. -/
theorem representableCone_isIso_endComparison [∀ a b : J, HasCoproductsOfShape (a ⟶ b) SSet.{v}]
    (F : J ⥤ C) (a : J)
    [∀ X : C, HasEnrichedHom SSet.{v} ((evaluationLeftAdjoint SSet.{v} a).obj (𝟙_ SSet.{v}))
      (F ⋙ eCoyoneda SSet.{v} X)] (X : C) :
    IsIso (EmbeddingSanity.endComparison (representableCone F a) X) :=
  (WeightedCone.isLimit_iff_isIso_endComparison _).1 (representableCone_isLimit F a) X

end CategoryTheory.SimplicialCategory
