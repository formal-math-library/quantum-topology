import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathHomotopy
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.StrictPins
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationColimits

/-!
# Pins joined by paths

In the bisimplicial space of paths of a bisimplicial space, whose two ends are levelwise weak
equivalences, any two pins of a column are the ends of one pin of the constant column, as soon as
the space of objects of the second direction is a trivial fibration over that of points.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.pathCells`, `pathCellsEv`: the paths and their ends.
* `CobordismLow.DimensionTwo.DualPart.exists_square_of_section`: a square with two given sides.
* `CobordismLow.DimensionTwo.DualPart.exists_path_column`: two pins as the ends of one.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable (Y : SimplicialObject (SimplicialObject SSet.{0}))

/-- The bisimplicial space of paths. -/
abbrev pathCells : SimplicialObject (SimplicialObject SSet.{0}) :=
  Y ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ SSet.{0} SSet.{0}).obj (ihom (Δ[1] : SSet.{0}))

/-- An end of the paths. -/
def pathCellsEv (i : Fin 2) : pathCells Y ⟶ Y where
  app a :=
    { app := fun b => pathSpace.ev ((Y.obj a).obj b) i
      naturality := fun _ _ φ => pathSpace.map_ev ((Y.obj a).map φ) i }
  naturality _ _ φ :=
    NatTrans.ext (funext fun b => pathSpace.map_ev ((Y.map φ).app b) i)

variable {Y}

/-- The ends of the paths are levelwise weak equivalences. -/
theorem isWeakEquivalence_pathCellsEv (i : Fin 2) (a b : SimplexCategoryᵒᵖ) :
    HigherCat.IsWeakEquivalence (((pathCellsEv Y i).app a).app b) :=
  isWeakEquivalence_pathSpace_ev _ i

/-- Paths in the rows form Segal spaces. -/
theorem isSegalSpace_pathCells_row (hrows : ∀ a, IsSegalSpace (Y.obj a)) (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((pathCells Y).obj a) := by
  refine (isSegalSpace_iff_of_levelwise ((pathCellsEv Y 0).app a) (fun b => ?_) (fun b => ?_)
    fun b => ?_).2 (hrows a)
  · exact @kanComplex_pathSpace ((Y.obj a).obj (op ⦋b⦌)) ((hrows a).kanComplex_obj (op ⦋b⦌))
  · exact (hrows a).kanComplex_obj (op ⦋b⦌)
  · exact isWeakEquivalence_pathCellsEv 0 a (op ⦋b⦌)

/-- Paths in the columns form Segal spaces. -/
theorem isSegalSpace_pathCells_column (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
    (b : SimplexCategoryᵒᵖ) : IsSegalSpace (pathCells Y ⋙ (evaluation _ _).obj b) := by
  refine (isSegalSpace_iff_of_levelwise
    (Functor.whiskerRight (pathCellsEv Y 0) ((evaluation _ _).obj b)) (fun a => ?_) (fun a => ?_)
    fun a => ?_).2 (hcols b)
  · exact @kanComplex_pathSpace ((Y.obj (op ⦋a⦌)).obj b) ((hcols b).kanComplex_obj (op ⦋a⦌))
  · exact (hcols b).kanComplex_obj (op ⦋a⦌)
  · rw [Functor.whiskerRight_app, evaluation_obj_map]
    exact isWeakEquivalence_pathCellsEv 0 (op ⦋a⦌) b

section Square

variable {E P : SSet.{0}} {p : E ⟶ P}

/-- A square lifts along a trivial fibration with given sides. -/
theorem exists_square_of_rlp (hp : (MorphismProperty.monomorphisms SSet.{0}).rlp p)
    (l b : Fin 2 → ((Δ[1] : SSet.{0}) ⟶ E)) (τ : (Δ[1] : SSet.{0}) ⟶ pathSpace P)
    (hl : ∀ i, τ ≫ pathSpace.ev P i = l i ≫ p)
    (hb : ∀ k, intervalVertex k ≫ τ = pathSpace.ofHom (b k ≫ p))
    (corner : ∀ i k, intervalVertex k ≫ l i = intervalVertex i ≫ b k) :
    ∃ Q : (Δ[1] : SSet.{0}) ⟶ pathSpace E,
      (∀ i, Q ≫ pathSpace.ev E i = l i) ∧ ∀ k, intervalVertex k ≫ Q = pathSpace.ofHom (b k) := by
  let side : Fin 2 → ((Δ[1] : SSet.{0}) ⟶ Δ[1] ⊗ Δ[1]) := fun k =>
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm k))
  obtain ⟨L, hL, -⟩ := SSet.exists_lift_of_family hp
    (Sum.elim (pathSpace.incl (Δ[1] : SSet.{0})) side) (Sum.elim l b) (MonoidalClosed.uncurry τ)
    (by
      rintro (i | k)
      · exact (hl i).symm.trans (pathSpace.comp_ev τ i)
      · refine pathSpace.ofHom_injective ((hb k).symm.trans (Eq.trans ?_
          (intervalVertex_comp_curry_ofHom (MonoidalClosed.uncurry τ) k)))
        rw [MonoidalClosed.curry_uncurry])
    (by
      have meet : ∀ (i k : Fin 2) (m : SimplexCategoryᵒᵖ) (z z' : (Δ[1] : SSet.{0}).obj m),
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm k) : (Δ[1] : SSet.{0}) ⟶ Δ[1]).app m z' =
              z →
            (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{0}) ⟶ Δ[1]).app m z =
              z' →
            (l i).app m z = (b k).app m z' := by
        intro i k m z z' h h'
        have val : ∀ (x : Fin 2) (g : (Δ[1] : SSet.{0}) ⟶ E) (y : (Δ[1] : SSet.{0}).obj m),
            g.app m ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm x) :
                (Δ[1] : SSet.{0}) ⟶ Δ[1]).app m y) =
              (intervalVertex x ≫ g).app m
                ((SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})).app m y) :=
          fun _ _ _ => rfl
        refine ((congrArg ((l i).app m) h.symm).trans (val k (l i) z')).trans ?_
        rw [corner i k]
        refine Eq.trans ?_ ((val i (b k) z).symm.trans (congrArg ((b k).app m) h'))
        exact congrArg ((intervalVertex i ≫ b k).app m)
          (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
      rintro (i | k) (i' | k') m z z' h
      · obtain rfl : i = i' := congrArg (fun r : (Δ[1] : SSet.{0}).obj m =>
          SSet.stdSimplex.asOrderHom r 0) (congrArg Prod.fst h)
        obtain rfl : z = z' := congrArg Prod.snd h
        rfl
      · exact meet i k' m z z' (congrArg Prod.snd h).symm (congrArg Prod.fst h)
      · exact (meet i' k m z' z (congrArg Prod.snd h) (congrArg Prod.fst h).symm).symm
      · obtain rfl : k = k' := congrArg (fun r : (Δ[1] : SSet.{0}).obj m =>
          SSet.stdSimplex.asOrderHom r 0) (congrArg Prod.snd h)
        obtain rfl : z = z' := congrArg Prod.fst h
        rfl)
  refine ⟨MonoidalClosed.curry L, fun i => ?_, fun k => ?_⟩
  · rw [curry_comp_ev]
    exact hL (.inl i)
  · rw [intervalVertex_comp_curry_ofHom]
    exact congrArg pathSpace.ofHom (hL (.inr k))

/-- **A square with two given sides.**  Two paths from one vertex to vertices of a section of a
trivial fibration are two sides of a square whose last side is in the section. -/
theorem exists_square_of_section [SSet.KanComplex P]
    (hp : (MorphismProperty.monomorphisms SSet.{0}).rlp p) (s : P ⟶ E) (hs : s ≫ p = 𝟙 P)
    (v : E _⦋0⦌) (γ : Fin 2 → ((Δ[1] : SSet.{0}) ⟶ E))
    (h₀ : ∀ i, intervalVertex 0 ≫ γ i = SSet.const v) (m : Fin 2 → P _⦋0⦌)
    (h₁ : ∀ i, intervalVertex 1 ≫ γ i = SSet.const (m i) ≫ s) :
    ∃ (Q : (Δ[1] : SSet.{0}) ⟶ pathSpace E) (q : (Δ[1] : SSet.{0}) ⟶ P),
      intervalVertex 0 ≫ Q = pathSpace.ofHom (SSet.const v) ∧
        intervalVertex 1 ≫ Q = pathSpace.ofHom (q ≫ s) ∧
        (∀ i, intervalVertex i ≫ q = SSet.const (m i)) ∧ ∀ i, Q ≫ pathSpace.ev E i = γ i := by
  have : Fibration (lift (pathSpace.ev P 0) (pathSpace.ev P 1)) := fibration_lift_pathSpace_ev P
  obtain ⟨Γ, hΓ₀, hΓ⟩ := exists_path_lift (lift (pathSpace.ev P 0) (pathSpace.ev P 1))
    (pathSpace.ofHom (SSet.const (p.app _ v))) (lift (γ 0 ≫ p) (γ 1 ≫ p)) (by
      rw [comp_lift, comp_lift, pathSpace.ofHom_ev, pathSpace.ofHom_ev, SSet.comp_const,
        ← Category.assoc, ← Category.assoc, h₀, h₀, SSet.const_comp, SSet.comp_const])
  have hγ : ∀ i, Γ ≫ pathSpace.ev P i = γ i ≫ p := by
    intro i
    fin_cases i
    · simpa using congrArg (· ≫ fst P P) hΓ
    · simpa using congrArg (· ≫ snd P P) hΓ
  obtain ⟨q, hq⟩ := pathSpace.exists_ofHom_eq (intervalVertex 1 ≫ Γ)
  have hend : ∀ i, intervalVertex i ≫ q = SSet.const (m i) := fun i => by
    rw [intervalVertex, ← pathSpace.ofHom_ev, hq, Category.assoc, hγ, ← Category.assoc, h₁,
      Category.assoc, hs, Category.comp_id]
  obtain ⟨Q, hQ, hQ'⟩ := exists_square_of_rlp hp γ ![SSet.const v, q ≫ s] Γ hγ
    (fun k => by
      fin_cases k
      · exact hΓ₀.trans (congrArg pathSpace.ofHom (SSet.const_comp v p).symm)
      · exact hq.symm.trans (congrArg pathSpace.ofHom
          ((Category.comp_id q).symm.trans ((congrArg (q ≫ ·) hs.symm).trans
            (Category.assoc _ _ _).symm))))
    (fun i k => by
      fin_cases k
      · exact (h₀ i).trans (SSet.comp_const _ _).symm
      · exact (h₁ i).trans ((congrArg (· ≫ s) (hend i).symm).trans (Category.assoc _ _ _)))
  exact ⟨Q, q, hQ' 0, hQ' 1, hend, hQ⟩

end Square

/-- The vertex of a point of the first level is the point. -/
theorem vertexLeg_π (Z : SimplicialObject (SimplicialObject SSet.{0})) :
    ((vertexLeg Z).app (op ⦋0⦌)).app (op ⦋1⦌) ≫
      vertexPower.π (op ⦋0⦌) ((Z _⦋0⦌) _⦋1⦌) (0 : Fin 1) = 𝟙 _ := by
  change (Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op ⦋1⦌) = 𝟙 _
  rw [SimplexCategory.const_eq_id, op_id, Z.map_id]
  rfl

/-- The path of a pin runs from its column to the degenerate column on its mark. -/
theorem exists_pinPath (c : ((pinned Y _⦋0⦌) _⦋1⦌) _⦋0⦌) :
    ∃ γ : (Δ[1] : SSet.{0}) ⟶ (Y _⦋0⦌) _⦋1⦌,
      pathSpace.ofHom γ = (SSet.const c : Δ[0] ⟶ _) ≫ pinsApp (op ⦋0⦌) (op ⦋1⦌) ≫
          (ihom Δ[1]).map (vertexPower.π (op ⦋0⦌) ((Y _⦋0⦌) _⦋1⦌) (0 : Fin 1)) ∧
        intervalVertex 0 ≫ γ =
          SSet.const ((((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c) ∧
        intervalVertex 1 ≫ γ =
          (SSet.const (((pinnedMark Y).app (op ⦋1⦌)).app (op ⦋0⦌) c : levelPoint Y 0) :
            (Δ[0] : SSet.{0}) ⟶ (Y _⦋0⦌) _⦋0⦌) ≫
          (Y _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op := by
  obtain ⟨γ, hγ⟩ := pathSpace.exists_ofHom_eq ((SSet.const c : Δ[0] ⟶ _) ≫
    pinsApp (op ⦋0⦌) (op ⦋1⦌) ≫
      (ihom Δ[1]).map (vertexPower.π (op ⦋0⦌) ((Y _⦋0⦌) _⦋1⦌) (0 : Fin 1)))
  refine ⟨γ, hγ, ?_, ?_⟩
  · rw [intervalVertex, ← pathSpace.ofHom_ev, hγ, Category.assoc, Category.assoc,
      pathSpace.map_ev, pinsApp_ev_zero_assoc, vertexLeg_π, Category.comp_id, SSet.const_comp]
  · rw [intervalVertex, ← pathSpace.ofHom_ev, hγ, Category.assoc, Category.assoc,
      pathSpace.map_ev, pinsApp_ev_one_assoc]
    rw [SSet.const_comp, SSet.const_comp]
    refine congrArg SSet.const ?_
    change ((Y _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _
      ((discreteVertexMap id).app (op ⦋0⦌) _) = _
    rw [discreteVertexMap_app_zero]
    rfl

/-- A path of paths of columns from a constant one to a path of degenerate columns pins it. -/
theorem exists_pin_of_square (v : ((Y _⦋0⦌) _⦋1⦌) _⦋0⦌)
    (Q : (Δ[1] : SSet.{0}) ⟶ pathSpace ((Y _⦋0⦌) _⦋1⦌)) (q : (Δ[1] : SSet.{0}) ⟶ (Y _⦋0⦌) _⦋0⦌)
    (hQ₀ : intervalVertex 0 ≫ Q = pathSpace.ofHom (SSet.const v))
    (hQ₁ : intervalVertex 1 ≫ Q =
      pathSpace.ofHom (q ≫ (Y _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)) :
    ∃ y : ((pinned (pathCells Y) _⦋0⦌) _⦋1⦌) _⦋0⦌,
      (((pinnedι (pathCells Y)).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) y =
          (pathSpace.const ((Y _⦋0⦌) _⦋1⦌)).app (op ⦋0⦌) v ∧
        (SSet.const y : Δ[0] ⟶ _) ≫ marksApp (op ⦋0⦌) (op ⦋1⦌) =
          vertexPower.lift _ (fun _ =>
            (SSet.const (SSet.yonedaEquiv (pathSpace.ofHom q) : levelPoint (pathCells Y) 0) :
              (Δ[0] : SSet.{0}) ⟶ (discreteSpace (levelPoint (pathCells Y) 0)).obj (op ⦋1⦌))) ∧
        (SSet.const y : Δ[0] ⟶ _) ≫ pinsApp (op ⦋0⦌) (op ⦋1⦌) =
          pathSpace.ofHom (Q ≫ vertexPower.lift (op ⦋0⦌) fun _ => 𝟙 ((pathCells Y _⦋0⦌) _⦋1⦌)) := by
  let B' := (pathCells Y _⦋0⦌) _⦋1⦌
  let sb : B' ⟶ (vertexPower.obj (op ⦋0⦌)).obj B' := vertexPower.lift _ fun _ => 𝟙 _
  let g : levelPoint (pathCells Y) 0 := SSet.yonedaEquiv (pathSpace.ofHom q)
  let marks : (Δ[0] : SSet.{0}) ⟶ (vertexPower.obj (op ⦋0⦌)).obj
      ((discreteSpace (levelPoint (pathCells Y) 0)).obj (op ⦋1⦌)) :=
    vertexPower.lift _ fun _ => SSet.const g
  have h₀ : (SSet.const ((pathSpace.const ((Y _⦋0⦌) _⦋1⦌)).app _ v) : Δ[0] ⟶ B') ≫
      ((vertexLeg (pathCells Y)).app (op ⦋0⦌)).app (op ⦋1⦌) =
        pathSpace.ofHom (Q ≫ sb) ≫ pathSpace.ev _ 0 := by
    refine vertexPower.hom_ext fun w => ?_
    obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [Category.assoc, vertexLeg_π, Category.comp_id, pathSpace.ofHom_ev, Category.assoc,
      Category.assoc, vertexPower.lift_π]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.comp_id Q).symm)
    exact (SSet.const_comp v (pathSpace.const ((Y _⦋0⦌) _⦋1⦌))).symm.trans
      ((pathSpace.const_comp_const v).trans hQ₀.symm)
  have h₁ : marks ≫ ((markLeg (pathCells Y)).app (op ⦋0⦌)).app (op ⦋1⦌) =
        pathSpace.ofHom (Q ≫ sb) ≫ pathSpace.ev _ 1 := by
    refine vertexPower.hom_ext fun w => ?_
    obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [pathSpace.ofHom_ev, Category.assoc, Category.assoc, Category.assoc, vertexPower.lift_π]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.comp_id Q).symm)
    refine Eq.trans ?_ hQ₁.symm
    change marks ≫ (vertexPower.obj _).map ((pointsMap (pathCells Y _⦋0⦌)).app (op ⦋1⦌)) ≫
      vertexPower.π _ _ _ = _
    rw [vertexPower.map_π, ← Category.assoc, vertexPower.lift_π, ← pathSpace.ofHom_map,
      eq_const_yonedaEquiv (pathSpace.ofHom q), SSet.const_comp, SSet.const_comp]
    refine congrArg SSet.const ?_
    simp only [pointsMap]
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
    erw [discreteVertexMap_app_zero]
    rfl
  obtain ⟨y, hy⟩ : ∃ y,
      hoPullback.mk (SSet.const ((pathSpace.const ((Y _⦋0⦌) _⦋1⦌)).app _ v) : Δ[0] ⟶ B') marks
        (pathSpace.ofHom (Q ≫ sb)) h₀ h₁ = SSet.const y := ⟨_, eq_const_yonedaEquiv _⟩
  refine ⟨y, eq_of_const_eq ?_, ?_, ?_⟩
  · refine (SSet.const_comp y _).symm.trans ?_
    rw [← hy]
    exact hoPullback.mk_fst _ _ _ _ _
  · exact (congrArg (· ≫ marksApp (op ⦋0⦌) (op ⦋1⦌)) hy.symm).trans (hoPullback.mk_snd _ _ _ _ _)
  · exact (congrArg (· ≫ pinsApp (op ⦋0⦌) (op ⦋1⦌)) hy.symm).trans
      (hoPullback.mk_path _ _ _ _ _)

/-- **Two pins of a column are the ends of one.**  Over the constant path at a column there is a
pin whose ends are two given pins of the column. -/
theorem exists_path_column (hrows : ∀ a, IsSegalSpace (Y.obj a)) (j : Fin 2)
    (hj : (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))
    (v : ((Y _⦋0⦌) _⦋1⦌) _⦋0⦌) (c : Fin 2 → ((pinned Y _⦋0⦌) _⦋1⦌) _⦋0⦌)
    (hc : ∀ i, (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (c i) = v) :
    ∃ c' : ((pinned (pathCells Y) _⦋0⦌) _⦋1⦌) _⦋0⦌,
      (((pinnedι (pathCells Y)).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c' =
          (pathSpace.const ((Y _⦋0⦌) _⦋1⦌)).app (op ⦋0⦌) v ∧
        ∀ i, (((pinnedMap (pathCellsEv Y i)).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c' = c i := by
  let B := (Y _⦋0⦌) _⦋1⦌
  let P := (Y _⦋0⦌) _⦋0⦌
  have : SSet.KanComplex P := (hrows (op ⦋0⦌)).kanComplex_obj _
  let s : P ⟶ B := (Y _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  have hs : s ≫ (Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op = 𝟙 P := by
    rw [← Functor.map_comp, ← op_comp, ← CategoryTheory.Functor.map_id, ← op_id]
    exact congrArg (fun t : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ => (Y _⦋0⦌).map t.op)
      (Subsingleton.elim _ _)
  choose γ hγ hγ₀ hγ₁ using fun i => exists_pinPath (c i)
  obtain ⟨Q, q, hQ₀, hQ₁, hq, hQ⟩ := exists_square_of_section hj s hs v γ
    (fun i => (hγ₀ i).trans (congrArg SSet.const (hc i))) _ hγ₁
  obtain ⟨y, hy₀, hy₁, hy₂⟩ := exists_pin_of_square v Q q hQ₀ hQ₁
  refine ⟨y, hy₀, fun i => eq_of_const_eq ?_⟩
  refine (SSet.const_comp y _).symm.trans ?_
  have hv := congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋1⦌))
    (vertexLeg_naturality (pathCellsEv Y i))
  have hm := congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋1⦌))
    (markLeg_naturality (pathCellsEv Y i))
  refine pinned_hom_ext_components ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (hoPullback.map_fst _ _ _ hv hm)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((SSet.const_comp y _).trans (congrArg SSet.const hy₀))).trans ?_)
    rw [SSet.const_comp, SSet.const_comp]
    refine congrArg SSet.const (Eq.trans ?_ (hc i).symm)
    exact congrArg (fun t => t.app (op ⦋0⦌) v) (pathSpace.const_ev B i)
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (hoPullback.map_snd _ _ _ hv hm)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hy₁).trans ?_)
    refine vertexPower.hom_ext fun w => ?_
    obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    change (vertexPower.lift _ _ ≫ (vertexPower.obj _).map _) ≫ vertexPower.π _ _ _ = _
    rw [Category.assoc, vertexPower.map_π, ← Category.assoc, vertexPower.lift_π,
      SSet.const_comp, Category.assoc, SSet.const_comp]
    refine congrArg SSet.const ?_
    -- the end of the path of marks is the mark
    have e : intervalVertex i ≫ q = pathSpace.ofHom q ≫ pathSpace.ev P i := by
      rw [pathSpace.ofHom_ev]
    rw [hq, eq_const_yonedaEquiv (pathSpace.ofHom q), SSet.const_comp] at e
    exact (eq_of_const_eq e).symm
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (hoPullback.map_path _ _ _ hv hm)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hy₂).trans ?_)
    refine pathSpace_power_hom_ext fun w => ?_
    obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [Category.assoc, ← Functor.map_comp, pathSpace.ofHom_map, Category.assoc]
    refine Eq.trans (congrArg pathSpace.ofHom ?_) ((hγ i).trans (Category.assoc _ _ _).symm)
    change Q ≫ vertexPower.lift _ (fun _ => 𝟙 _) ≫
      (vertexPower.obj _).map (pathSpace.ev B i) ≫ _ = γ i
    rw [vertexPower.map_π, ← Category.assoc (vertexPower.lift _ _), vertexPower.lift_π,
      Category.id_comp]
    exact hQ i

end CobordismLow.DimensionTwo.DualPart
