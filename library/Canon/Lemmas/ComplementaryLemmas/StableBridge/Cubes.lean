import Canon.CategoryTheory.Presentable.DGCategory
import Canon.Lemmas.FoundationalLemmas.Spectrification.FinalSquare
import Canon.Lemmas.InfinityCat.Stable.StablePushouts
import Canon.Lemmas.InfinityCat.TerminalColimit
import Canon.Lemmas.Quasicategory.CartesianSquare
import Canon.Lemmas.Quasicategory.NerveColimitOver

/-!
# Stability by squares and by cubes

The cube of dimension two is a square.  It is strongly cocartesian exactly when the square is a
pushout square: the conditions at the faces of dimension at most one hold for every cube.  So the
infinity-categories that are stable by the condition on cubes are the stable ones.

## Main results

* `ComplementaryLemmas.isStronglyCocartesianCube_iff_isPushoutSquare`
* `ComplementaryLemmas.isStable_iff_isStableCategory`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet SSet.SquareShape InfinityCat

noncomputable section

namespace ComplementaryLemmas

/-- The value of the cocone of the cube at a vertex of the horn. -/
theorem hornIsoSpan_overCylinder_app (k : Fin 3) (t : Fin 2) :
    (hornIsoSpan.{u}.hom ▷ Δ[1] ≫ overCylinder spanSet.{u} ⟨Finset.univ⟩ (fun _ h ↦ h.1)).app
        (op ⦋0⦌) (horn.const 0 0 k _, stdSimplex.obj₀Equiv.symm t) =
      nerveEquiv.symm ⟨if t = 0 then spanInv k else Finset.univ⟩ := by
  have h := hornIsoSpan_hom_app_const.{u} k
  refine (congrArg (fun v ↦ (overCylinder spanSet.{u} ⟨Finset.univ⟩ (fun _ h ↦ h.1)).app (op ⦋0⦌)
    (v, stdSimplex.obj₀Equiv.symm t)) h).trans ?_
  refine nerveEquiv.injective (ULift.ext _ _ ?_)
  fin_cases t <;> rfl

/-- The cocone of the cube is the cocone of the square. -/
theorem hornIsoSpan_comp_overCylinder :
    hornIsoSpan.{u}.hom ▷ Δ[1] ≫ overCylinder spanSet.{u} ⟨Finset.univ⟩ (fun _ h ↦ h.1) =
      spanCollapse ≫ squareCube := by
  refine (horn₂₀.isPushout.map (tensorRight (Δ[1] : SSet.{u}))).hom_ext
    (nerve_hom_ext_of_vertices ?_) (nerve_hom_ext_of_vertices ?_) <;>
    rintro ⟨x, y⟩ <;>
    obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x <;>
    obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  · refine Eq.trans ?_ ((hornIsoSpan_overCylinder_app (if a = 0 then 0 else 1) t).trans
      (Eq.trans ?_ (congrArg
        (fun f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] ↦ squareCube.app _ (f.app _
          (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm t))) ι₀₁_spanCollapse).symm))
    · fin_cases a <;> rfl
    · refine nerveEquiv.injective (ULift.ext _ _ ?_)
      fin_cases a <;> fin_cases t <;> decide
  · refine Eq.trans ?_ ((hornIsoSpan_overCylinder_app (if a = 0 then 0 else 2) t).trans
      (Eq.trans ?_ (congrArg
        (fun f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] ↦ squareCube.app _ (f.app _
          (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm t))) ι₀₂_spanCollapse).symm))
    · fin_cases a <;> rfl
    · refine nerveEquiv.injective (ULift.ext _ _ ?_)
      fin_cases a <;> fin_cases t <;> decide

variable {X : SSet.{u}} [Quasicategory X]

/-- A diagram on a preorder exhibits its value at the greatest element of a subset as the colimit
over this subset. -/
theorem isColimitOver_of_isGreatest {P : Type u} [Preorder P] (q : nerve P ⟶ X) {A : Set P} {t : P}
    (h : IsGreatest A t) : IsColimitOver q A t fun _ ha ↦ h.2 ha := by
  let t' : A := ⟨t, h.1⟩
  have ht : IsTerminal t' := IsTerminal.ofUniqueHom (fun a ↦ homOfLE (h.2 a.2)) fun _ _ ↦
    Subsingleton.elim _ _
  let α : 𝟭 A ⟶ (Functor.const A).obj t' := { app := ht.from }
  have e : overCylinder A t (fun _ ha ↦ h.2 ha) = nerveHomotopy α ≫ nerveIncl A := by
    refine nerve_hom_ext_of_vertices ?_
    rintro ⟨a, s⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    refine nerveEquiv.injective ?_
    fin_cases i <;> rfl
  rw [isColimitOver_iff_isColimitCocone, e, Category.assoc]
  exact isColimitCocone_nerveHomotopy_of_isTerminal ht α (nerveIncl A ≫ q)

/-- **A cube of dimension two is strongly cocartesian exactly when its two triangles form a pushout
square.** -/
theorem isStronglyCocartesianCube_iff_isPushoutSquare (q : cube.{u} 2 ⟶ X) :
    IsStronglyCocartesianCube q ↔ IsPushoutSquare ((unitSquareTriangle 0 1).map (squareCube ≫ q))
      ((unitSquareTriangle 1 0).map (squareCube ≫ q)) := by
  have hv : (squareCube ≫ q).app (op ⦋0⦌) (unitSquareVertex 1 1) =
      q.app (op ⦋0⦌) (nerveEquiv.symm ⟨Finset.univ⟩) := rfl
  have h₁ : ι₁ ≫ overCylinder spanSet.{u} ⟨Finset.univ⟩ (fun _ h ↦ h.1) ≫ q =
      SSet.const (q.app (op ⦋0⦌) (nerveEquiv.symm ⟨Finset.univ⟩)) :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) (ι₁_overCylinder _ _ _))).trans
      (SSet.const_comp _ _)
  have key : IsColimitOver q spanSet ⟨Finset.univ⟩ (fun _ h ↦ h.1) ↔
      IsPushoutSquare ((unitSquareTriangle 0 1).map (squareCube ≫ q))
        ((unitSquareTriangle 1 0).map (squareCube ≫ q)) := by
    rw [isPushoutSquare_iff_isColimitCocone, isColimitOver_iff_isColimitCocone, hv,
      ← isColimitCocone_whiskerRight_iff hornIsoSpan _ _ h₁, ← Category.assoc,
      hornIsoSpan_comp_overCylinder, Category.assoc]
  refine ⟨fun h ↦ key.1 (h ⟨Finset.univ⟩), fun h T ↦ ?_⟩
  by_cases hT : T.down.card ≤ 1
  · have hg : IsGreatest {U | U ≤ T ∧ U.down.card ≤ 1} T := ⟨⟨le_rfl, hT⟩, fun _ hU ↦ hU.1⟩
    exact isColimitOver_of_isGreatest q hg
  · obtain rfl : T = ⟨Finset.univ⟩ := ULift.ext _ _ ((by decide : ∀ U : Finset (Fin 2),
      ¬ U.card ≤ 1 → U = Finset.univ) _ hT)
    exact key.2 h

/-- The coordinate `k` of a subset of `{0, 1}`, which is `1` when `k` belongs to the subset. -/
def memberIndex (k : Fin 2) (U : Finset (Fin 2)) : Fin 2 := if k ∈ U then 1 else 0

/-- The coordinates of a subset are monotone in the subset. -/
theorem memberIndex_mono : ∀ (k : Fin 2) (U V : Finset (Fin 2)), U ⊆ V →
    memberIndex k U ≤ memberIndex k V := by decide

/-- The coordinates of the subset of a corner are those of the corner. -/
theorem memberIndex_cornerSet : ∀ i j : Fin 2,
    memberIndex 0 (cornerSet i j) = i ∧ memberIndex 1 (cornerSet i j) = j := by decide

/-- The cube of dimension two as the square. -/
def cubeSquare : cube.{u} 2 ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] where
  app n := ↾fun s : ComposableArrows (ULift.{u} (Finset (Fin 2))) n.unop.len ↦
    (stdSimplex.objMk ⟨fun i ↦ memberIndex 0 (s.obj i).down, fun _ _ h ↦
        memberIndex_mono 0 _ _ (leOfHom (s.map (homOfLE h)) : s.obj _ ≤ s.obj _)⟩,
      stdSimplex.objMk ⟨fun i ↦ memberIndex 1 (s.obj i).down, fun _ _ h ↦
        memberIndex_mono 1 _ _ (leOfHom (s.map (homOfLE h)) : s.obj _ ≤ s.obj _)⟩)
  naturality _ _ _ := rfl

/-- The square is a retract of the cube of dimension two. -/
theorem squareCube_cubeSquare : squareCube.{u} ≫ cubeSquare = 𝟙 _ := by
  ext n ⟨s, t⟩ <;> refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
  · exact (memberIndex_cornerSet _ _).1
  · exact (memberIndex_cornerSet _ _).2

omit [Quasicategory X]

/-- **A stable infinity-category is stable by the condition on cubes.** -/
theorem isStable_of_isStableCategory (hX : IsStableCategory X) : SSet.IsStable X := by
  have := hX.quasicategory
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  refine ⟨hX.quasicategory, hX.exists_zero, hasFiniteColimits_of_stable hX,
    hasFiniteColimits_of_stable (isStableCategory_op hX), fun q ↦ ?_⟩
  rw [isCartesianCube_iff_isPullbackSquare, isStronglyCocartesianCube_iff_isPushoutSquare]
  exact isPullbackSquare_iff_isPushoutSquare_of_stable hX _

open FoundationalLemmas.Spectrification in
/-- A quasicategory with a zero object whose opposite has finite colimits has fibres. -/
theorem exists_fiber_of_hasFiniteColimits_op [Quasicategory X] (hX : SSet.HasFiniteColimits X.op)
    {v : X _⦋0⦌} (hv : IsZeroVertex X v) {x y : X _⦋0⦌} (f : Edge x y) :
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, z.app _ (unitSquareEdge 1 0 1 1).edge = f.edge ∧
      z.app _ (unitSquareVertex 0 1) = v ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  obtain ⟨a⟩ := (isStronglyInitial_of_isHomInitial hv.1).nonempty_edge x
  obtain ⟨h, ⟨τ⟩⟩ := exists_compStruct a f
  obtain ⟨w, h₁, h₂⟩ := exists_square_map (Edge.CompStruct.idComp h) τ
  obtain ⟨z, hz, hpb⟩ := exists_pullbackSquare_extension hX (squareCospan.ι ≫ w)
  have hc : ∀ {d : SimplexCategoryᵒᵖ} (p : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj d),
      p ∈ squareCospan.obj d → z.app d p = w.app d p := fun p hp ↦
    congrArg (fun φ : (squareCospan : SSet.{u}) ⟶ X ↦ φ.app _ ⟨p, hp⟩) hz
  refine ⟨z, (hc _ ?_).trans ?_, (hc _ ?_).trans ?_, hpb⟩
  · exact Or.inl fun l ↦ by fin_cases l <;> rfl
  · rw [← τ.d₀, ← h₂]
    exact ((unitSquareTriangle 1 0).map w).d₀.symm
  · exact Or.inr fun l ↦ by fin_cases l; rfl
  · exact (NerveSquare.isPushoutSquare_congr (τ₁ := (unitSquareTriangle 0 1).map w)
      (τ₂ := (unitSquareTriangle 1 0).map w) h₁ h₂).2.1

/-- **An infinity-category that is stable by the condition on cubes is stable.** -/
theorem isStableCategory_of_isStable (h : SSet.IsStable X) : IsStableCategory X := by
  obtain ⟨hq, ⟨v, hv⟩, hc, hl, hs⟩ := h
  refine ⟨hq, ⟨v, hv⟩, fun x y f ↦ ?_, fun x'' x g ↦ exists_cofiber_of_hasColimitsOfShape
    (hasColimitsOfShape_of_hasFiniteColimits hc _) ⟨v, hv⟩ g, fun {_ _ _ _ _ _ _ _ _} τ₁ τ₂ _ ↦ ?_⟩
  · obtain ⟨z, hf, hz, hpb⟩ := exists_fiber_of_hasFiniteColimits_op hl hv f
    obtain rfl : z.app _ (unitSquareVertex 1 0) = x :=
      ((unitSquareEdge 1 0 1 1).map z).src_eq.symm.trans ((congrArg (X.δ 1) hf).trans f.src_eq)
    obtain rfl : z.app _ (unitSquareVertex 1 1) = y :=
      ((unitSquareEdge 1 0 1 1).map z).tgt_eq.symm.trans ((congrArg (X.δ 0) hf).trans f.tgt_eq)
    obtain rfl : (unitSquareEdge 1 0 1 1).map z = f := Edge.ext hf
    exact ⟨_, _, _, _, _, _, _, _, hz.symm ▸ hv, hpb⟩
  · obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
    have hz := hs (cubeSquare ≫ z)
    rw [isCartesianCube_iff_isPullbackSquare, isStronglyCocartesianCube_iff_isPushoutSquare,
      ← Category.assoc, squareCube_cubeSquare, Category.id_comp] at hz
    exact (NerveSquare.isPullbackSquare_congr (τ₁ := (unitSquareTriangle 0 1).map z)
      (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂).symm.trans (hz.trans
        (NerveSquare.isPushoutSquare_congr (τ₁ := (unitSquareTriangle 0 1).map z)
          (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂).2.2)

/-- **The two notions of stability agree.** -/
theorem isStable_iff_isStableCategory : SSet.IsStable X ↔ IsStableCategory X :=
  ⟨isStableCategory_of_isStable, isStable_of_isStableCategory⟩

end ComplementaryLemmas
