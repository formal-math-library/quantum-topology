import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.SnakeRows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Vertex

/-!
# Curves over two steps are composite

At a map crossing the two steps in the direction of a valid curve the bar construction of the
section of the curve factors through the rows of lines, which are final in a category with a
terminal object: it is an absolute colimit. At the other maps from the unit cell the map itself is
an index of the bar construction. So the family of a valid curve over two steps is composite, in
any symmetric monoidal quasicategory.

## Main results

* `Canon.exists_isColimitCylinder_barMap_of_isCellular`
* `Canon.Planar.isRelativeTensorComposite_curveFamily_of_two`
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon

open MultiSimplex

/-- Cones at a terminal object are natural in the category. -/
theorem terminalCone_comp {K E E' : Type} [SmallCategory K] [SmallCategory E] [SmallCategory E']
    (G : E ⥤ E') (P : K ⥤ E) {t : E} (ht : IsTerminal t) (ht' : IsTerminal (G.obj t)) :
    terminalCone P ht ⋙ G = terminalCone (P ⋙ G) ht' := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
  · obtain ⟨i, x⟩ := x
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, x⟩ ⟨j, z⟩ ⟨h, f⟩
    match i, j with
    | 0, 0 =>
      refine heq_of_eq ?_
      show G.map (𝟙 _ ≫ P.map f) = 𝟙 _ ≫ G.map (P.map f)
      rw [Category.id_comp, Category.id_comp]
    | 0, 1 => exact heq_of_eq (ht'.hom_ext _ _)
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => exact heq_of_eq (ht'.hom_ext _ _)

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {k : MultiSimplex n}

/-- An active map to a map from the unit cell is unique. -/
theorem hom_unitCell_ext {φ : one n ⟶ k} {X : (ActiveOver k)ᵒᵖ} (f g : X ⟶ op ⟨Over.mk φ⟩) :
    f = g :=
  Quiver.Hom.unop_inj (InducedWideCategory.Hom.ext (Over.OverMorphism.ext
    ((eq_endsMap f.unop.2).trans (eq_endsMap g.unop.2).symm)))

/-- At a cellular map from the unit cell every section is composite. -/
theorem exists_isColimitCylinder_barMap_of_isCellular [SSet.Quasicategory (F.obj (op (one n)))]
    (s : NerveSection (nerveMap (Over.forget k).op) F) {φ : one n ⟶ k} (hφ : IsCellular φ) :
    ∃ z, SSet.IsColimitCylinder (barMap s φ) z := by
  let self : BarIndex φ := ⟨⟨Over.mk φ⟩, hφ, by
    show endsMap (one n) ≫ φ = φ
    rw [endsMap_one, Category.id_comp]⟩
  have hsub : ∀ {ψ : BarIndex φ} (f g : self ⟶ ψ), f = g := fun f g ↦
    InducedCategory.hom_ext (InducedWideCategory.Hom.ext (Over.OverMorphism.ext
      ((eq_endsMap f.hom.2).trans (eq_endsMap g.hom.2).symm)))
  have ht : IsTerminal (op self) := terminalOpOfInitial (IsInitial.ofUniqueHom
    (fun ψ ↦ ObjectProperty.homMk (barHom ψ)) fun _ _ ↦ hsub _ _)
  have hT : barCylinder φ = terminalCone (𝟭 _) ht ⋙ (barShape φ).ι.op := by
    refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
    · obtain ⟨i, x⟩ := x
      match i with
      | 0 => rfl
      | 1 => rfl
    · rintro ⟨i, x⟩ ⟨j, z⟩ ⟨h, f⟩
      match i, j with
      | 0, 0 => rfl
      | 0, 1 => exact heq_of_eq (hom_unitCell_ext _ _)
      | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
      | 1, 1 => exact heq_of_eq ((subsingleton_end_unitCell φ).elim _ _)
  refine ⟨(SSet.uliftFunctor.{u, 0}.map (nerveMap (barShape φ).ι.op) ≫ s.activePush).app
    (op ⦋0⦌) ⟨ComposableArrows.mk₀ (op self)⟩, ?_⟩
  rw [← cylinderMap_barCylinder, NerveSection.cylinderMap_eq, hT]
  exact isColimitCylinder_terminalCone (𝟭 _)
    (isWeakEquivalence_nerve_structuredArrow_of_isEquivalence _) ht
    (SSet.uliftFunctor.{u, 0}.map (nerveMap (barShape φ).ι.op) ≫ s.activePush)

namespace Planar

variable {S : SymmetricMonoidalQuasicategory.{u}} {m : ℕ} {k k₀ : MultiSimplex m}
  {p p' : SegalGamma}

section

variable {C : Curve p p' ⦋2⦌} {r : k ⟶ k₀} {y : Fin m} {a : k y ⟶ ⦋2⦌} {φ : one m ⟶ k}

/-- The line over `φ` under itself is terminal among the active maps out of it, reversed. -/
def isTerminalRowBase :
    IsTerminal ((Under.post (rideActive C r y a)).op.obj
      (op (Under.mk (𝟙 (⟨Over.mk φ⟩ : ActiveOver k))))) :=
  terminalOpOfInitial (IsInitial.ofUniqueHom
    (fun U ↦ Under.homMk U.hom (by
      show (rideActive C r y a).map (𝟙 _) ≫ U.hom = U.hom
      rw [CategoryTheory.Functor.map_id, Category.id_comp]))
    fun U f ↦ Under.UnderMorphism.ext (by
      show f.right = U.hom
      rw [← Under.w f]
      exact ((congrArg (· ≫ f.right) ((rideActive C r y a).map_id _)).trans
        (Category.id_comp f.right)).symm))

variable (C r y a φ) in
/-- The objects over `k₀` of the active maps out of the line over `φ`. -/
abbrev rowObjects : RowTarget C r y a φ ⥤ (Over k₀)ᵒᵖ :=
  (Under.forget _ ⋙ wideSubcategoryInclusion (activeOver k₀)).op

variable (C r y a φ) in
/-- The maps back to the line over `φ`. -/
def rowTransform : rowObjects C r y a φ ⋙ (Over.forget k₀).op ⟶
    (Functor.const _).obj (op ((rideActive C r y a).obj ⟨Over.mk φ⟩).obj.left) where
  app z := z.unop.hom.1.left.op
  naturality z z' g := by
    refine (Quiver.Hom.unop_inj ?_).trans (Category.comp_id _).symm
    exact congrArg (fun f ↦ f.1.left) (Under.w g.unop)

/-- The value at the unit cell of the rows of lines. -/
def rowValues (t : NerveSection (nerveMap (Over.forget k₀).op) ((S.gridDiagram m).obj p)) :
    SSet.uliftFunctor.{u, 0}.obj (nerve (RowTarget C r y a φ)) ⟶
      ((S.gridDiagram m).obj p').obj (op (one m)) :=
  NerveSection.pushforwardNerve (G := rowObjects C r y a φ ⋙ (Over.forget k₀).op)
    (t.pullback (nerveMap (rowObjects C r y a φ))) (rowTransform C r y a φ) ≫
    S.diagram.map (rideFoldMap C r y a (Over.mk φ))

theorem map_map_app_apply {P Q R : SegalGamma} (f : P ⟶ Q) (g : Q ⟶ R) {d : SimplexCategoryᵒᵖ}
    (x : (S.diagram.obj P).obj d) :
    (S.diagram.map g).app d ((S.diagram.map f).app d x) = (S.diagram.map (f ≫ g)).app d x :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_comp f g) d) x).symm

/-- Under `φ` the pushed section of a curve has the values of the rows. -/
theorem activePush_eq_rowValues (hC : C.IsValid)
    (t : NerveSection (nerveMap (Over.forget k₀).op) ((S.gridDiagram m).obj p))
    (s : NerveSection (nerveMap (Over.forget k).op) ((S.gridDiagram m).obj p'))
    (hs : ∀ {d : SimplexCategoryᵒᵖ} (e : ComposableArrows (Over k)ᵒᵖ d.unop.len),
      s.app e = (S.diagram.map (rideFoldMap C r y a e.right.unop)).app d
        (t.app ((nerveMap (rideOver C r y a)).app d e)))
    {d : SimplexCategoryᵒᵖ}
    (W : ComposableArrows (Under (⟨Over.mk φ⟩ : ActiveOver k))ᵒᵖ d.unop.len) :
    s.activePush.app d ⟨W ⋙ (Under.forget _).op⟩ =
      (rowValues (φ := φ) t).app d ⟨W ⋙ (Under.post (rideActive C r y a)).op⟩ := by
  let e : ComposableArrows (Over k)ᵒᵖ d.unop.len :=
    W ⋙ (Under.forget _).op ⋙ (wideSubcategoryInclusion (activeOver k)).op
  let U : Under (⟨Over.mk φ⟩ : ActiveOver k) := W.right.unop
  let T := t.app ((nerveMap (rideOver C r y a)).app d e)
  show (S.diagram.map ((levelIndex p' m).map (endsMap U.right.obj.left).op)).app d (s.app e) =
    (S.diagram.map (rideFoldMap C r y a (Over.mk φ))).app d
      ((S.diagram.map ((levelIndex p m).map
        ((piOver (rideFamily C r y a)).map U.hom.1).left.op)).app d T)
  rw [hs e]
  refine (map_map_app_apply _ _ _).trans
    (Eq.trans ?_ (map_map_app_apply _ _ T).symm)
  refine congrArg (fun γ ↦ (S.diagram.map γ).app d T) ?_
  rw [show endsMap U.right.obj.left = U.hom.1.left from (eq_endsMap U.hom.2).symm]
  exact (rideFoldMap_naturality C r y a hC U.hom.1).symm

end

variable (C : Curve p p' ⦋2⦌) (hC : C.IsValid)

include hC in
/-- At a map crossing the two steps the bar construction of a curve is a colimit. -/
theorem exists_isColimitCylinder_barMap_of_two (r : k ⟶ k₀) (y : Fin m) (a : k y ⟶ ⦋2⦌)
    (ha : ∀ x, (a.toOrderHom x : ℕ) = x)
    (t : NerveSection (nerveMap (Over.forget k₀).op) ((S.gridDiagram m).obj p))
    (s : NerveSection (nerveMap (Over.forget k).op) ((S.gridDiagram m).obj p'))
    (hs : ∀ {d : SimplexCategoryᵒᵖ} (e : ComposableArrows (Over k)ᵒᵖ d.unop.len),
      s.app e = (S.diagram.map (rideFoldMap C r y a e.right.unop)).app d
        (t.app ((nerveMap (rideOver C r y a)).app d e)))
    {φ : one m ⟶ k} (hφ0 : ((φ y).toOrderHom 0 : ℕ) = 0) (hφ1 : ((φ y).toOrderHom 1 : ℕ) = 2)
    (hφ : ∀ i, i ≠ y → ((φ i).toOrderHom 1 : ℕ) ≤ ((φ i).toOrderHom 0 : ℕ) + 1) :
    ∃ z, SSet.IsColimitCylinder (barMap s φ) z := by
  have : SSet.Quasicategory (((S.gridDiagram m).obj p').obj (op (one m))) := S.isQuasicategory _
  let z₀ := s.activePush.app (op ⦋0⦌)
    ⟨ComposableArrows.mk₀ (op (⟨Over.mk φ⟩ : ActiveOver k))⟩
  have hk : SSet.ι₁ ≫ barMap s φ = SSet.const z₀ := by
    rw [← cylinderMap_barCylinder, s.ι₁_cylinderMap (barCylinder φ) (op ⟨Over.mk φ⟩) fun _ ↦ rfl]
  let P : (SplitRow.IsThin φ y).FullSubcategory ⥤ (Under (⟨Over.mk φ⟩ : ActiveOver k))ᵒᵖ :=
    SplitRow.thinInclusion φ y ⋙ (barUnderCone φ).op
  have hU : IsTerminal (op (Under.mk (𝟙 (⟨Over.mk φ⟩ : ActiveOver k)))) :=
    terminalOpOfInitial Under.mkIdInitial
  have hT : (𝟭 (Fin 2)).prod (SplitRow.thinInclusion φ y) ⋙ barCylinder φ =
      terminalCone P hU ⋙ (Under.forget _).op := by
    refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
    · obtain ⟨i, x⟩ := x
      match i with
      | 0 => rfl
      | 1 => rfl
    · rintro ⟨i, x⟩ ⟨j, z⟩ ⟨h, f⟩
      match i, j with
      | 0, 0 => rfl
      | 0, 1 => exact heq_of_eq (hom_unitCell_ext _ _)
      | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
      | 1, 1 => exact heq_of_eq ((subsingleton_end_unitCell φ).elim _ _)
  let G := (Under.post (X := (⟨Over.mk φ⟩ : ActiveOver k)) (rideActive C r y a)).op
  let ht' : IsTerminal (G.obj (op (Under.mk (𝟙 _)))) := isTerminalRowBase
  have key : s.cylinderMap ((𝟭 (Fin 2)).prod (SplitRow.thinInclusion φ y) ⋙ barCylinder φ) =
      nerveCylinder _ ≫
        SSet.uliftFunctor.{u, 0}.map (nerveMap (terminalCone (P ⋙ G) ht')) ≫ rowValues t := by
    rw [NerveSection.cylinderMap_eq, hT, ← terminalCone_comp G P hU ht']
    refine congrArg (nerveCylinder _ ≫ ·) (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _
      fun x ↦ ?_)
    obtain ⟨x⟩ := x
    exact activePush_eq_rowValues hC t s hs (x ⋙ terminalCone P hU)
  have hpre := SSet.IsColimitCylinder.precomp_iff hk
    (SSet.uliftFunctor.{u, 0}.map (nerveMap (SplitRow.thinInclusion φ y)))
    fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final _
      (SplitRow.isWeakEquivalence_structuredArrow_thinInclusion hφ) H H'
  rw [← cylinderMap_barCylinder, NerveSection.whiskerRight_cylinderMap, key] at hpre
  refine ⟨z₀, hpre.1 ?_⟩
  have hz : z₀ = (rowValues t).app (op ⦋0⦌)
      ⟨ComposableArrows.mk₀ (G.obj (op (Under.mk (𝟙 (⟨Over.mk φ⟩ : ActiveOver k)))))⟩ := by
    have e := activePush_eq_rowValues (φ := φ) hC t s hs (d := op ⦋0⦌)
      (ComposableArrows.mk₀ (op (Under.mk (𝟙 (⟨Over.mk φ⟩ : ActiveOver k)))))
    refine Eq.trans (congrArg (fun w ↦ s.activePush.app (op ⦋0⦌) ⟨w⟩) ?_) (e.trans
      (congrArg (fun w ↦ (rowValues t).app (op ⦋0⦌) ⟨w⟩) ?_))
    · exact ComposableArrows.ext₀ rfl
    · exact ComposableArrows.ext₀ rfl
  rw [hz]
  exact isColimitCylinder_terminalCone (P ⋙ G)
    (fun e ↦ isWeakEquivalence_structuredArrow_rideRows hC ((ha _).trans hφ0) ((ha _).trans hφ1)
      ha hφ e) ht' (rowValues t)

variable {v v' : MultiSimplex (m + 1)}

/-- **The family of a valid curve over two steps is composite.** -/
theorem isRelativeTensorComposite_curveFamily_of_two (r : v' ⟶ v) (y : Fin m)
    (a : v' y.castSucc ⟶ ⦋2⦌) (ha : ∀ x, (a.toOrderHom x : ℕ) = x)
    (hv : ∀ i : Fin m, i ≠ y → (v' i.castSucc).len ≤ 1)
    (x : ((S.moritaGamma m).obj (p, op v)) _⦋0⦌) :
    (curveFamily C hC r y a x).IsRelativeTensorComposite := by
  intro i φ
  have : SSet.Quasicategory (((S.gridDiagram m).obj p').obj (op (one m))) := S.isQuasicategory _
  have hlen : (((MultiSimplex.firstIndices m).obj v') y).len ≤ 2 := by
    have h₁ := ha (Fin.last _)
    have h₂ := Fin.is_le (a.toOrderHom (Fin.last _))
    have h₃ : (⦋2⦌ : SimplexCategory).len = 2 := rfl
    simp only [Fin.val_last] at h₁
    show (v' y.castSucc).len ≤ 2
    omega
  have hφ : ∀ j, j ≠ y → ((φ j).toOrderHom 1 : ℕ) ≤ ((φ j).toOrderHom 0 : ℕ) + 1 := fun j hj ↦
    (Fin.is_le _).trans ((hv j hj).trans (Nat.le_add_left _ _))
  suffices h : ∃ z, SSet.IsColimitCylinder
      (barMap ((curveFamily C hC r y a x).toSection.atVertex i 0) φ) z by
    obtain ⟨z, hz⟩ := h
    exact ⟨z, hz.exists_homotopy⟩
  by_cases h2 : ((φ y).toOrderHom 0 : ℕ) = 0 ∧ ((φ y).toOrderHom 1 : ℕ) = 2
  · exact exists_isColimitCylinder_barMap_of_two C hC ((MultiSimplex.firstIndices m).map r) y a ha
      (x.1.atVertex ((r (Fin.last m)).toOrderHom i) 0) _
      (fun e ↦ curveSection_atVertex_app C hC r y a x.1 i e) h2.1 h2.2 hφ
  · refine exists_isColimitCylinder_barMap_of_isCellular _ fun j t ↦ ?_
    obtain rfl : t = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    show ((φ j).toOrderHom 1 : ℕ) ≤ (φ j).toOrderHom 0 + 1
    by_cases hj : j = y
    · subst hj
      have := Fin.is_le ((φ j).toOrderHom 1)
      have := Fin.le_def.1 ((φ j).toOrderHom.monotone (Fin.zero_le (1 : Fin 2)))
      by_contra
      exact h2 ⟨by omega, by omega⟩
    · exact hφ j hj

end Planar

end Canon
