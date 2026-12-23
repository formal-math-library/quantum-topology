/-
Free actions from functors on unions of pieces that invert the absorption of a collar.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.ActionPairs
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.OneCubeFamilies
import Canon.InfinityCat.CoCartesianSections

/-!
# Free actions from the collar and a split cube

Let a symmetric monoidal functor on unions of pieces invert every map of the collar and a split
cube into the tube that is rectilinear on the collar.  Then the action that it restricts to is
free on the split cube: an arrow to its object and algebra that is invertible on the algebra and
is the split cube in the tube on the object is universal.  The pair at one cube is the family of
the collar and the split cube, and the absorption is its merge followed by such a map (Lurie,
*Higher algebra*, Proposition 4.2.4.2).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.familyEdge`: the value of a functor at a morphism of families.
* `FieldTheoryResults.DefectTriple.actionAtCube_app_restriction`: values of a restricted action.
* `FieldTheoryResults.DefectTriple.isUniversalArrow_colours_of_splitCube`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat InfinityCat.OperadicNerve ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ} {V : SSet.{1}} {q : V ⟶ NFin.{1}}

/-! ### Values at morphisms of families -/

section FamilyEdge

variable (F : defectNerve d n ⟶ V) {X Y Z : DefectFamilies d n}

/-- The value of a functor at a morphism of families. -/
def familyEdge (g : X ⟶ Y) : Edge (F.app _ (vertex X)) (F.app _ (vertex Y)) :=
  (Edge.mk (edge g) (δ_one_edge g) (δ_zero_edge g)).map F

/-- The values at two morphisms and their composite form a triangle. -/
theorem nonempty_compStruct_familyEdge (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (Edge.CompStruct (familyEdge F f) (familyEdge F g) (familyEdge F (f ≫ g))) :=
  let s : Edge.CompStruct (Edge.mk (edge f) (δ_one_edge f) (δ_zero_edge f))
      (Edge.mk (edge g) (δ_one_edge g) (δ_zero_edge g))
      (Edge.mk (edge (f ≫ g)) (δ_one_edge _) (δ_zero_edge _)) :=
    Edge.CompStruct.mk (triangle f g (Path.refl _)) (δ_two_triangle _ _ _) (δ_zero_triangle _ _ _)
      (δ_one_triangle _ _ _)
  ⟨s.map F⟩

/-- Joined morphisms have values of one class. -/
theorem homMk_familyEdge_eq_of_joined [Quasicategory V] {g g' : X ⟶ Y} (hj : Joined g g') :
    Truncated.HomotopyCategory.homMk (familyEdge F g).toTruncated =
      Truncated.HomotopyCategory.homMk (familyEdge F g').toTruncated := by
  let s : Edge.CompStruct (Edge.mk (edge g') (δ_one_edge g') (δ_zero_edge g'))
      (Edge.id (vertex Y)) (Edge.mk (edge g) (δ_one_edge g) (δ_zero_edge g)) :=
    Edge.CompStruct.mk (homotopy hj.somePath) (δ_two_homotopy _)
      ((δ_zero_homotopy _).trans (σ_zero_vertex Y).symm) (δ_one_homotopy _)
  have h := Truncated.HomotopyCategory.homMk_comp_homMk (s.map F).toTruncated
  rw [Edge.map_id, Edge.toTruncated_id] at h
  exact h.symm.trans ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
    (Category.comp_id _))

end FamilyEdge

/-- Changing the end keeps the class of edges. -/
theorem homMk_ofEq_congr [Quasicategory V] {a b b' : V _⦋0⦌} (hb : b = b') {e e' : Edge a b}
    (he : Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated) :
    Truncated.HomotopyCategory.homMk (e.ofEq rfl hb).toTruncated =
      Truncated.HomotopyCategory.homMk (e'.ofEq rfl hb).toTruncated := by
  subst hb
  exact he

/-- Over a degenerate edge the two other edges of a triangle lie over one edge. -/
theorem app_edge_eq_of_compStruct {a b c : V _⦋0⦌} {e : Edge a b} {g : Edge b c} {f : Edge a c}
    (s : Edge.CompStruct e g f) {v : NFin.{1} _⦋0⦌} (hg : q.app _ g.edge = NFin.σ 0 v) :
    q.app _ e.edge = q.app _ f.edge := by
  obtain ⟨x, y, z, α, β, hS⟩ := ComposableArrows.mk₂_surjective
    (q.app _ s.simplex : ComposableArrows FinPtd.{1} 2)
  have h₂ : q.app _ e.edge = ComposableArrows.mk₁ α := by
    rw [← s.d₂, δ_naturality_apply, hS]
    exact nerve.δ₂_mk₂_eq α β
  have h₁ : q.app _ f.edge = ComposableArrows.mk₁ (α ≫ β) := by
    rw [← s.d₁, δ_naturality_apply, hS]
    exact nerve.δ₁_mk₂_eq α β
  have h₀ : ComposableArrows.mk₁ β = NFin.σ 0 v := by
    rw [← hg, ← s.d₀, δ_naturality_apply, hS]
    exact (nerve.δ₀_mk₂_eq α β).symm
  obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective v
  have h₀' : ComposableArrows.mk₁ β = ComposableArrows.mk₁ (𝟙 w) :=
    h₀.trans (nerve.σ_zero_nerveEquiv_symm w)
  obtain rfl : y = w := congrArg (fun S : ComposableArrows FinPtd.{1} 1 => S.obj 0) h₀'
  obtain rfl : z = y := congrArg (fun S : ComposableArrows FinPtd.{1} 1 => S.obj 1) h₀'
  rw [h₂, h₁, mk₁_injective h₀', Category.comp_id]

/-- An edge between values of functors over a fixed map lies over a degenerate edge. -/
theorem exists_app_evalVertex_edge {J : SSet.{1}} {π : J ⟶ NFin.{1}}
    {Z : ((ihom J).obj V).Subcomplex} (hZ : Z ≤ fibre ((ihom J).map q) (homVertexEquiv J _ π))
    (a : J _⦋0⦌) (t : (Z : SSet.{1}) _⦋1⦌) :
    ∃ v, q.app _ ((Z.ι ≫ evalVertex V a).app _ t) = NFin.σ 0 v := by
  have hm : (Z.ι ≫ evalVertex V a).app _ t ∈ (fibre q (π.app _ a)).obj (op ⦋1⦌) :=
    range_evalVertex_le q π a hZ _ ⟨t, rfl⟩
  obtain ⟨φ, hφ⟩ := hm
  refine ⟨π.app _ a, hφ.symm.trans ?_⟩
  obtain rfl : φ = (SimplexCategory.σ (0 : Fin 1)).op := Quiver.Hom.unop_inj
    (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))
  rfl

/-! ### Restricted actions -/

variable {h : d < n}
  {Λ : nerve ModuleFamily.{1} ⟶
    OperadicNerve (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0))}
  {P : nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} d : SSet.{1}) ⟶ defectNerve d n}
  {EP : (FunTensor (defectProj d n) q : SSet.{1}) ⟶
    (FunBitensor moduleEnvelope (cubeFamilies.proj.{1} d) q : SSet.{1})}

/-- The functor of a restricted action. -/
theorem homVertexEquiv_symm_restriction
    (hEP : EP ≫ (FunBitensor moduleEnvelope (cubeFamilies.proj.{1} d) q).ι =
      (FunTensor (defectProj d n) q).ι ≫ (MonoidalClosed.pre P).app V)
    (f : (FunTensor (defectProj d n) q : SSet.{1}) _⦋0⦌) :
    (homVertexEquiv _ V).symm (EP.app _ f).1 = P ≫ (homVertexEquiv _ V).symm f.1 :=
  (congrArg (homVertexEquiv _ V).symm (congrArg (fun φ => φ.app (op ⦋0⦌) f) hEP)).trans
    (InfinityCat.homVertexEquiv_symm_pre_app P f.1)

/-- The value of a restricted action at a family and one cube. -/
theorem actionAtCube_app_restriction
    (hEP : EP ≫ (FunBitensor moduleEnvelope (cubeFamilies.proj.{1} d) q).ι =
      (FunTensor (defectProj d n) q).ι ≫ (MonoidalClosed.pre P).app V)
    (f : (FunTensor (defectProj d n) q : SSet.{1}) _⦋0⦌) (Y : ModuleFamily.{1}) :
    (actionAtCube d q Y).app _ (EP.app _ f) = ((homVertexEquiv _ V).symm f.1).app _
      (P.app (op ⦋0⦌) (nerveEquiv.symm Y, (oneCube.{1} d).1)) :=
  (evalVertex_app_vertex _ _).trans
    (congrArg (fun φ :
        (nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} d : SSet.{1}) : SSet.{1}) ⟶ V =>
        φ.app (op ⦋0⦌) (nerveEquiv.symm Y, (oneCube.{1} d).1))
      (homVertexEquiv_symm_restriction hEP f))

/-- **Free actions on a split cube.**  An arrow to the object and the algebra of the action
restricted from a functor that inverts the absorptions of a collar by the tube is universal when
it is invertible on the algebra and is, at one cube, an identification of the object with the
split cube followed by a map of the split cube into the tube. -/
theorem isUniversalArrow_colours_of_splitCube (hq : InfinityCat.IsSymmetricMonoidal q)
    (hΛ : Λ ≫ HalfIntervals.toClasses = nerveMap HalfIntervals.intervalClasses)
    (hPeq : P = (Λ ⊗ₘ (cubesAsNerve d).hom) ≫
      (intervalCubes d).nerveProd (hE := HalfCubes.continuous_comp (d := d)) ≫
        operadicNerveMap (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp)
          (keepsDisjoint_collarUnions h) (continuous_collarUnions_map h))
    (hP : P ≫ defectProj d n = smashProj moduleEnvelope.{1} (cubeFamilies.proj.{1} d))
    (hEP : EP ≫ (FunBitensor moduleEnvelope (cubeFamilies.proj.{1} d) q).ι =
      (FunTensor (defectProj d n) q).ι ≫ (MonoidalClosed.pre P).app V)
    (f : (FunTensor (defectProj d n) q : SSet.{1}) _⦋0⦌)
    (hu : ∀ (u : collarAndCube h ⟶ onePiece (tubePiece h)) (ρ : AtomMap d false true),
      inclCollar h ≫ u = onePieceHom (atomHom h false true ρ) →
        IsEquivalenceEdge_o (Edge.mk' (((homVertexEquiv _ V).symm f.1).app _
          (singleEdge (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
            (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map u))))
    {x : ((FunTensor (cubeFamilies.proj.{1} d) q : SSet.{1}) ⊗
      (FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) q : SSet.{1}) : SSet.{1}) _⦋0⦌}
    (e : Edge x ((lift (restrictToModuleColour (cubeFamilies.proj.{1} d) q)
      (restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) q)).app _ (EP.app _ f)))
    (halg : InfinityCat.IsInvertibleEdge (e.map (snd _ _)))
    (i : Edge ((objectAtCube d q).app _ x.1)
      (((homVertexEquiv _ V).symm f.1).app _ (vertex (splitCubeFamily (d := d) (n := n)))))
    (hi : InfinityCat.IsInvertibleEdge i)
    (m₁ : Edge (vertex (splitCubeFamily (d := d) (n := n)))
      (P.app (op ⦋0⦌) (nerveEquiv.symm ModuleFamily.module.{1}, (oneCube.{1} d).1)))
    (hm₁ : (defectProj d n).app _ m₁.edge = NFin.σ 0 (NFin.pt 1))
    (k : Edge.CompStruct i ((m₁.map ((homVertexEquiv _ V).symm f.1)).ofEq rfl
      (actionAtCube_app_restriction hEP f ModuleFamily.module).symm)
      (objectComponentAtCube e)) :
    IsUniversalArrow (lift (restrictToModuleColour (cubeFamilies.proj.{1} d) q)
      (restrictToAlgebraFamilies (cubeFamilies.proj.{1} d) q)) e := by
  have hin := hq.isCoCartesianFibration.1
  have := hin
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let F := (homVertexEquiv (defectNerve d n) V).symm f.1
  have hF : IsSymMonFunctor (defectProj d n) q F := (vertex_mem_fullSubcomplex_iff _).1 f.2.2
  let z := EP.app (op ⦋0⦌) f
  have hproj : ∀ w : (defectNerve d n) _⦋1⦌, q.app _ (F.app _ w) = (defectProj d n).app _ w :=
    fun w => congrArg (fun φ => φ.app (op ⦋1⦌) w) hF.1
  -- the marks of the doubled colour and the three morphisms at one cube
  let D : SplitFamily.{1} := doubled moduleColour
  let b : Fin D.obj.card → Bool := fun a =>
    if (SplitFamily.member D).symm a = keptPoint.1 then true else false
  have hbk : ∀ p, b (SplitFamily.member D p) = if p = keptPoint.1 then true else false := fun p =>
    congrArg (fun r => if r = keptPoint.1 then true else false)
      ((SplitFamily.member D).symm_apply_apply p)
  have hne : (addedPoint.{1}).1 ≠ keptPoint.1 := fun e' => addedPoint.2 (e' ▸ keptPoint.2)
  have hbA : b (SplitFamily.member D addedPoint.1) = false := by rw [hbk, if_neg hne]
  have hbK : b (SplitFamily.member D keptPoint.1) = true := by rw [hbk, if_pos rfl]
  have hb : ∀ p, b (D.obj.index p) = true ↔ p ∈ D.obj.points.2 := fun p => by
    rcases eq_addedPoint_or_eq_keptPoint p with rfl | rfl
    · exact iff_of_false (fun e' => Bool.false_ne_true (hbA.symm.trans e')) addedPoint.2
    · exact iff_of_true hbK keptPoint.2
  have hbij : Function.Bijective b := by
    refine ⟨fun a a' e' => ?_, fun c => ?_⟩
    · obtain ⟨p, rfl⟩ := (SplitFamily.member D).surjective a
      obtain ⟨p', rfl⟩ := (SplitFamily.member D).surjective a'
      rcases eq_addedPoint_or_eq_keptPoint p with rfl | rfl <;>
        rcases eq_addedPoint_or_eq_keptPoint p' with rfl | rfl
      · rfl
      · exact absurd (hbA.symm.trans (e'.trans hbK)) Bool.false_ne_true
      · exact absurd (hbA.symm.trans (e'.symm.trans hbK)) Bool.false_ne_true
      · rfl
    · cases c
      exacts [⟨_, hbA⟩, ⟨_, hbK⟩]
  have hA : ∀ p,
      (fun _ : Fin 1 => false) (NonAbsorbing.algebraPoint.{1}.obj.obj.index p) = true ↔
      p ∈ NonAbsorbing.algebraPoint.{1}.obj.obj.points.2 := fun p =>
    iff_of_false Bool.false_ne_true (NonAbsorbing.isAlgebra_algebraPoint.{1} p)
  have hM : ∀ p, (fun _ : Fin 1 => true) (moduleColour.{1}.obj.index p) = true ↔
      p ∈ moduleColour.{1}.obj.points.2 := fun p => iff_of_true rfl (Set.mem_univ p)
  obtain ⟨G₁, hG₁i, hG₁, hD, hVA⟩ := exists_edge_atOneCube hΛ hPeq hP
    (NonAbsorbing.toPoint doubledModule addedPoint).hom b hb (fun _ : Fin 1 => false) hA
  obtain ⟨G₂, hG₂i, hG₂, -, hVM⟩ := exists_edge_atOneCube hΛ hPeq hP
    (NonAbsorbing.toModule doubledModule keptPoint).hom b hb (fun _ : Fin 1 => true) hM
  obtain ⟨Gα, hGαi, hGα, -, -⟩ := exists_edge_atOneCube hΛ hPeq hP
    (absorption moduleColour) b hb (fun _ : Fin 1 => true) hM
  -- the values of the action
  have hvY : ∀ {Y : ModuleFamily.{1}} {T : DefectFamilies d n},
      P.app (op ⦋0⦌) (nerveEquiv.symm Y, (oneCube.{1} d).1) = vertex T →
        F.app _ (vertex T) = (actionAtCube d q Y).app _ z := fun hT =>
    ((actionAtCube_app_restriction hEP f _).trans (congrArg (F.app _) hT)).symm
  have hedge : ∀ {Y Y' : ModuleFamily.{1}} (g : Y ⟶ Y'), (actionEdgeAtCube z g).edge =
      F.app _ (P.app (op ⦋1⦌) (ComposableArrows.mk₁ g,
        (cubeFamilies.{1} d : SSet.{1}).σ 0 (oneCube.{1} d).1)) := fun g =>
    congrArg (fun φ :
        (nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} d : SSet.{1}) : SSet.{1}) ⟶ V =>
      φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g,
      (cubeFamilies.{1} d : SSet.{1}).σ 0 (oneCube.{1} d).1))
      (homVertexEquiv_symm_restriction hEP f)
  let εh := splitAtomsHom h b
  have hidx : ∀ {Y : HalfFamilies d} (G : halfOnes (d := d) b ⟶ Y),
      Fam.Hom.index (εh ≫ (defectFamilies (n := n) h).map G) = Fam.Hom.index G := fun G => by
    funext a
    rcases hGa : G.1 a with u | ⟨j, g⟩
    · exact (Fam.Hom.index_of_eq_inl _ (splitAtomsHom_comp_apply_none h b G hGa)).trans
        (Fam.Hom.index_of_eq_inl G hGa).symm
    · exact (Fam.Hom.index_of_eq_inr _ (splitAtomsHom_comp_apply h b G hGa)).trans
        (Fam.Hom.index_of_eq_inr G hGa).symm
  let W := F.app (op ⦋0⦌) (vertex (splitAtomFamily h b))
  let ε : Edge W ((actionAtCube d q D.obj).app _ z) := (familyEdge F εh).ofEq rfl (hvY hD)
  -- the projection to the algebra
  have hco₁ : IsCoCartesianEdge (defectProj d n)
      (edge (εh ≫ (defectFamilies h).map G₁)) := by
    refine isCoCartesianEdge_splitAtomsHom_collar h b G₁ hbA ?_ fun a ha => ?_
    · exact (congrFun hG₁i _).trans ((congrFun
        (NonAbsorbing.index_toPoint doubledModule addedPoint) _).trans (if_pos rfl))
    · exact (congrFun hG₁i _).trans ((congrFun
        (NonAbsorbing.index_toPoint doubledModule addedPoint) _).trans (if_neg ha))
  let f₁ : Edge W ((actionAtCube d q algebraColour.{1}.obj).app _ z) :=
    (familyEdge F (εh ≫ (defectFamilies h).map G₁)).ofEq rfl (hvY hVA)
  let cA := algebraComponentAtCube e
  have hcA : V.IsInvertibleEdge cA.edge :=
    (isInvertibleEdge_iff_edge _).1 (halg.map (algebraAtCube d q))
  have : IsIso (Truncated.HomotopyCategory.homMk cA.toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk cA).1 hcA
  obtain ⟨p₁, hp₁⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk f₁.toTruncated ≫
      inv (Truncated.HomotopyCategory.homMk cA.toTruncated))
  obtain ⟨k₁⟩ := (TwoCells.nonempty_compStruct_iff p₁ cA f₁).2
    (by rw [hp₁, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
  obtain ⟨cA', hcA'⟩ := TwoCells.exists_homMk_eq
    (inv (Truncated.HomotopyCategory.homMk cA.toTruncated))
  obtain ⟨s₁⟩ := (TwoCells.nonempty_compStruct_iff f₁ cA' p₁).2 (by rw [hp₁, hcA'])
  have hp₁c : IsCoCartesianEdge q p₁.edge := by
    refine s₁.d₁ ▸ IsCoCartesianEdge.long_of_triangle hin _ (s₁.d₂.symm ▸ hF.2 _ hco₁)
      (s₁.d₀.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hin cA' ?_)
    exact (isInvertibleEdge_iff_isIso_homMk cA').2 (hcA' ▸ inferInstance)
  obtain ⟨vA, hvA⟩ := exists_app_evalVertex_edge (q := q) (inf_le_left :
    FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) q ≤ _)
    ((nerveEquiv.symm algebraColour.{1}, (oneCube.{1} d).1) :
      (nerve hasNoModulePoint.{1}.FullSubcategory ⊗ (cubeFamilies.{1} d : SSet.{1})) _⦋0⦌)
    ((snd _ _ : ((FunTensor (cubeFamilies.proj.{1} d) q : SSet.{1}) ⊗
      (FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) q : SSet.{1}) : SSet.{1}) ⟶
        _).app _ e.edge)
  have h₁ : q.app _ p₁.edge = ComposableArrows.mk₁
      (NonAbsorbing.index.map (NonAbsorbing.toPoint doubledModule addedPoint)) :=
    (app_edge_eq_of_compStruct k₁ hvA).trans ((hproj _).trans ((proj_app_edge _).trans
      (congrArg (fun φ => ComposableArrows.mk₁ φ) ((hidx G₁).trans hG₁i))))
  obtain ⟨t₁⟩ := nonempty_compStruct_familyEdge F εh ((defectFamilies h).map G₁)
  obtain ⟨k₁'⟩ := nonempty_compStruct_of_edge_eq t₁ (f' := ε) (g' := actionEdgeAtCube z
    (NonAbsorbing.toPoint doubledModule addedPoint).hom.hom) (h' := f₁) rfl
    ((congrArg (F.app _) hG₁.symm).trans (hedge _).symm) rfl
  -- the projection to the object
  obtain ⟨M, g, hMe, hMg⟩ := exists_edge_eq_of_proj
    (M := onePiece (DefectPiece.cube d n true true))
    (N := onePiece (tubePiece h))
    (m₁.ofEq (pt_eq_vertex (onePiece (DefectPiece.cube d n true true))).symm
      (hVM.trans (pt_eq_vertex (U := FormalUnion.points (DefectPiece.points d n))
        (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
        (onePiece (tubePiece h))).symm)) hm₁
  obtain ⟨π, hπc, hπi, hπj⟩ := exists_splitAtomsHom_tube h b G₂ hbK
    ((congrFun hG₂i _).trans ((congrFun
      (NonAbsorbing.index_toModule doubledModule keptPoint) _).trans (if_pos rfl)))
    (fun a ha => (congrFun hG₂i _).trans ((congrFun
      (NonAbsorbing.index_toModule doubledModule keptPoint) _).trans (if_neg ha)))
    M (Fam.Hom.index_of_eq_inr M hMg)
  let πe : Edge W (F.app _ (vertex (splitCubeFamily (d := d) (n := n)))) := familyEdge F π
  have : IsIso (Truncated.HomotopyCategory.homMk i.toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk i).1 ((isInvertibleEdge_iff_edge _).1 hi)
  obtain ⟨p₂, hp₂⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk πe.toTruncated ≫
      inv (Truncated.HomotopyCategory.homMk i.toTruncated))
  obtain ⟨i', hi'⟩ := TwoCells.exists_homMk_eq
    (inv (Truncated.HomotopyCategory.homMk i.toTruncated))
  obtain ⟨s₂⟩ := (TwoCells.nonempty_compStruct_iff πe i' p₂).2 (by rw [hp₂, hi'])
  obtain ⟨s₂'⟩ := (TwoCells.nonempty_compStruct_iff p₂ i πe).2
    (by rw [hp₂, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
  have hp₂c : IsCoCartesianEdge q p₂.edge := by
    refine s₂.d₁ ▸ IsCoCartesianEdge.long_of_triangle hin _ (s₂.d₂.symm ▸ hF.2 _ hπc)
      (s₂.d₀.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hin i' ?_)
    exact (isInvertibleEdge_iff_isIso_homMk i').2 (hi' ▸ inferInstance)
  let m' := (m₁.map F).ofEq rfl (actionAtCube_app_restriction hEP f ModuleFamily.module).symm
  let cM := objectComponentAtCube e
  obtain ⟨vM, hvM⟩ := exists_app_evalVertex_edge (q := q) (inf_le_left :
    FunTensor (cubeFamilies.proj.{1} d) q ≤ _) (oneCube.{1} d).1
    ((fst _ _ : ((FunTensor (cubeFamilies.proj.{1} d) q : SSet.{1}) ⊗
      (FunBitensor algebraEnvelope (cubeFamilies.proj.{1} d) q : SSet.{1}) : SSet.{1}) ⟶
        _).app _ e.edge)
  have hqi : q.app _ i.edge = NFin.σ 0 vM :=
    (app_edge_eq_of_compStruct k ((hproj _).trans hm₁)).trans hvM
  have h₂ : q.app _ p₂.edge = ComposableArrows.mk₁
      (NonAbsorbing.index.map (NonAbsorbing.toModule doubledModule keptPoint)) := by
    refine (app_edge_eq_of_compStruct s₂' hqi).trans
      ((hproj _).trans ((proj_app_edge _).trans ?_))
    exact congrArg (fun φ => ComposableArrows.mk₁ φ) ((funext fun a => hπi a).trans
      (NonAbsorbing.index_toModule doubledModule keptPoint).symm)
  let f₂ : Edge W ((actionAtCube d q ModuleFamily.module.{1}).app _ z) :=
    (familyEdge F (εh ≫ (defectFamilies h).map G₂)).ofEq rfl (hvY hVM)
  let f₂' : Edge W ((actionAtCube d q ModuleFamily.module.{1}).app _ z) :=
    (familyEdge F (π ≫ M)).ofEq rfl (hvY hVM)
  obtain ⟨t₂'⟩ := nonempty_compStruct_familyEdge F π M
  obtain ⟨r₂⟩ := nonempty_compStruct_of_edge_eq t₂' (f' := πe) (g' := m') (h' := f₂') rfl
    (congrArg (F.app _) hMe.symm) rfl
  have hf₂ : Truncated.HomotopyCategory.homMk f₂.toTruncated =
      Truncated.HomotopyCategory.homMk f₂'.toTruncated :=
    homMk_ofEq_congr _ (homMk_familyEdge_eq_of_joined F hπj)
  obtain ⟨k₂⟩ := (TwoCells.nonempty_compStruct_iff p₂ cM f₂).2 (by
    rw [hf₂, ← (TwoCells.nonempty_compStruct_iff i m' cM).1 ⟨k⟩, hp₂, Category.assoc,
      IsIso.inv_hom_id_assoc, (TwoCells.nonempty_compStruct_iff πe m' f₂').1 ⟨r₂⟩])
  obtain ⟨t₂⟩ := nonempty_compStruct_familyEdge F εh ((defectFamilies h).map G₂)
  obtain ⟨k₂'⟩ := nonempty_compStruct_of_edge_eq t₂ (f' := ε) (g' := actionEdgeAtCube z
    (NonAbsorbing.toModule doubledModule keptPoint).hom.hom) (h' := f₂) rfl
    ((congrArg (F.app _) hG₂.symm).trans (hedge _).symm) rfl
  -- the absorption
  have hall : ∀ a, Fam.Hom.index Gα a = some (0 : Fin 1) := fun a => by
    obtain ⟨p, rfl⟩ := (SplitFamily.member D).surjective a
    refine (congrFun hGαi _).trans (((absorption moduleColour).hom.2 p).trans ?_)
    rw [absorption_map, Option.map_some]
    exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  obtain ⟨μ, u, ρ, hμ, hρ, heq⟩ := exists_splitAtomsHom_merge h b hbij Gα hall
  let αe : Edge W ((actionAtCube d q ModuleFamily.module.{1}).app _ z) :=
    (familyEdge F (εh ≫ (defectFamilies h).map Gα)).ofEq rfl (hvY hVM)
  obtain ⟨tα⟩ := nonempty_compStruct_familyEdge F εh ((defectFamilies h).map Gα)
  obtain ⟨kα⟩ := nonempty_compStruct_of_edge_eq tα (f' := ε) (g' := actionEdgeAtCube z
    (absorption moduleColour).hom) (h' := αe) rfl
    ((congrArg (F.app _) hGα.symm).trans (hedge _).symm) rfl
  have hαe : IsCoCartesianEdge q αe.edge := by
    let s := singleHom (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
      (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map
      (X := (collarAndCube h : Objects _)) (Y := (onePiece (tubePiece h) : Objects _)) u
    obtain ⟨t⟩ := nonempty_compStruct_familyEdge F μ s
    have hinv := isCoCartesianEdge_of_isInvertibleEdge hin (Edge.mk' _) (hu u ρ hρ)
    have hs : singleEdge (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
        (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map u = edge s := by
      let A : Objects (FormalUnion.continuous_comp (UA := DefectPiece.points d n)
        DefectPiece.continuous_comp) := collarAndCube h
      let B : Objects (FormalUnion.continuous_comp (UA := DefectPiece.points d n)
        DefectPiece.continuous_comp) := onePiece (tubePiece h)
      let u' : A ⟶ B := u
      refine (mapOfEnriched_app_edge (single (FormalUnion.points (DefectPiece.points d n))
        FormalUnion.injective_map) u').trans (congrArg edge ?_)
      refine (CoherentNerve.underlying_map _ u').trans ((Equiv.symm_apply_eq _).2 ?_)
      refine (congrArg (((single (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
        (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map).map
          A B).app (op ⦋0⦌))
        (CoherentNerve.constSimplex_zero u').symm).trans ?_
      exact (single_map_constSimplex _ _ u' _).trans (CoherentNerve.constSimplex_zero _)
    rw [hs] at hinv
    refine (congrArg (fun g => IsCoCartesianEdge q (familyEdge F g).edge) heq).mpr ?_
    exact t.d₁ ▸ IsCoCartesianEdge.long_of_triangle hin _ (t.d₂.symm ▸ hF.2 _ hμ)
      (t.d₀.symm ▸ hinv)
  exact isUniversalArrow_colours_of_pair hq e halg p₁ p₂ hp₁c hp₂c h₁ h₂ ε k₁ k₁' k₂ k₂' kα
    hαe

end FieldTheoryResults.DefectTriple

end
