/-
The arrows to the sources in the contraction onto an arrow.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.SectionModel
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.LandingCollapse

/-!
# The arrows to the sources in the contraction onto an arrow

The contraction of a vertex of a slice onto an arrow through which its map factors has as its
edge below a map to the source of the arrow whose composite with the arrow is the map.

## Main results

* `SSet.coneSlice.exists_value_chainContract_edge`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite CoherentNerve
open CategoryTheory.SimplicialNerve.HornFilling (pt)
open CartesianMonoidalCategory (fst snd lift)

universe w v u

noncomputable section

namespace SSet

/-- The map given by the image of a vertex of a space of maps. -/
theorem sectionVertexMap_map {P A X : SSet.{u}} (π : A ⟶ X) (b : ((ihom P).obj A) _⦋0⦌) :
    sectionVertexMap (((ihom P).map π).app _ b) = sectionVertexMap b ≫ π := by
  have h : yonedaEquiv.symm (((ihom P).map π).app _ b) = yonedaEquiv.symm b ≫ (ihom P).map π :=
    yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]))
  rw [sectionVertexMap, sectionVertexMap, h, uncurry_natural_right, Category.assoc]

theorem sectionVertexMap_curry {P X : SSet.{u}} {H : SSet.{u}} (F : P ⊗ H ⟶ X) (z : H _⦋0⦌) :
    sectionVertexMap ((curry F).app (op ⦋0⦌) z) = lift (𝟙 P) (SSet.const z) ≫ F := by
  have h : yonedaEquiv.symm ((curry F).app (op ⦋0⦌) z) = yonedaEquiv.symm z ≫ curry F :=
    yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]))
  rw [sectionVertexMap, h, uncurry_natural_left, uncurry_curry, ← Category.assoc]
  refine congrArg (· ≫ F) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
  rw [show (yonedaEquiv.symm z : (Δ[0] : SSet.{u}) ⟶ H) = SSet.const z from
    yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (yonedaEquiv_const z).symm)]
  simp

namespace coneSlice

variable {C : Type w} [Category.{v} C] [SimplicialCategory C] {y : (SimplicialNerve C) _⦋0⦌}

/-- A composite through equal ends. -/
theorem exists_sComp_heq {A₀ B₀ W B : C} {L : SimplexCategoryᵒᵖ} {Da : Arrow A₀} {Db : Arrow B₀}
    (eA : A₀ = W) (eB : B₀ = B) (hDa : Da = Arrow.refl A₀) {G : Arrow B} (hDb : Db ≍ G)
    {u : (SimplicialCategory.sHom Da.obj Db.obj).obj L}
    {s : (SimplicialCategory.sHom A₀ B₀).obj L}
    (h : sComp u (constSimplex Db.hom L) = sComp (constSimplex Da.hom L) s) :
    Db.obj = G.obj ∧ ∃ u' : (SimplicialCategory.sHom W G.obj).obj L, u ≍ u' ∧
      sComp u' (constSimplex G.hom L) ≍ s := by
  subst eA eB hDa
  obtain rfl := eq_of_heq hDb
  exact ⟨rfl, u, HEq.rfl,
    heq_of_eq (h.trans ((congrArg (sComp · s) (constSimplex_id _ L)).trans (sId_comp s)))⟩

/-- A value at a chain between given positions is one at a chain between those. -/
theorem exists_value_heq {m L : SimplexCategoryᵒᵖ} (τ : (SimplicialNerve C).obj m)
    {a b a' b' : Fin (m.unop.len + 1)} (ha : a = a') (hb : b = b')
    (q : SimplicialNerve.HornFilling.Chain.{v} a b L) :
    ∃ q' : SimplicialNerve.HornFilling.Chain.{v} a' b' L, value τ q ≍ value τ q' := by
  subst ha hb
  exact ⟨q, HEq.rfl⟩

/-- The vertices of a simplex of the slice are those before the last one of the simplex that it
is. -/
theorem forget_obj {m : SimplexCategoryᵒᵖ} (x : (overVertex y).obj m) (a : Fin (m.unop.len + 1)) :
    ((overVertex.forget y).app m x).obj (pt a) = x.1.obj (pt a.castSucc) :=
  rfl

/-- The values of a simplex of the slice are values of the simplex that it is. -/
theorem value_forget {m L : SimplexCategoryᵒᵖ} (x : (overVertex y).obj m)
    {a b : Fin (m.unop.len + 1)} (q : SimplicialNerve.HornFilling.Chain.{v} a b L) :
    value ((overVertex.forget y).app m x) q ≍
      value (m := op ⦋m.unop.len + 1⦌) x.1 (a := a.castSucc) (b := b.castSucc)
        (((SimplicialThickening.functor
          (overVertex.initialFace m.unop).toOrderHom.uliftMap).map (pt a) (pt b)).app L q) :=
  HEq.rfl

/-- A contraction onto a chain of arrows runs through the sources of the arrows. -/
theorem forget_chainContract_obj {m : SimplexCategoryᵒᵖ}
    {G : Fin (m.unop.len + 1) → Arrow (point y)} {σ : (overVertex y).obj m}
    {e : (Δ[1] : SSet.{max w v}).obj m} (hG : IsArrowChain G) (h : FactorsChain G σ e)
    (a : Fin (m.unop.len + 1)) :
    ((overVertex.forget y).app m (chainContract G σ e hG h)).obj (pt a) =
      (chainCorner G σ e a.castSucc).obj :=
  (forget_obj _ a).trans rfl

/-- The values of a contraction onto a chain of arrows are those that the arrows lift. -/
theorem value_forget_chainContract {m L : SimplexCategoryᵒᵖ}
    {G : Fin (m.unop.len + 1) → Arrow (point y)} {σ : (overVertex y).obj m}
    {e : (Δ[1] : SSet.{max w v}).obj m} (hG : IsArrowChain G) (h : FactorsChain G σ e)
    {a b : Fin (m.unop.len + 1)} (q : SimplicialNerve.HornFilling.Chain.{v} a b L) :
    value ((overVertex.forget y).app m (chainContract G σ e hG h)) q ≍
      (lifts_chainCorner hG h).app (a := a.castSucc) (b := b.castSucc)
        (((SimplicialThickening.functor
          (overVertex.initialFace m.unop).toOrderHom.uliftMap).map (pt a) (pt b)).app L q) :=
  (value_forget _ q).trans HEq.rfl

/-- The time running over the interval. -/
abbrev runningTime : (Δ[1] : SSet.{u}).obj (op ⦋1⦌) :=
  stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

variable (σ : (overVertex y) _⦋0⦌) (G : Fin 2 → Arrow (point y))
  (hG : IsArrowChain (m := op ⦋1⦌) G)
  (h : FactorsChain (m := op ⦋1⦌) G
    ((overVertex y).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op σ) runningTime.{max w v})

/-- The contraction of a vertex onto an arrow runs along a map to the source of the arrow whose
composite with the arrow is the map at the vertex. -/
theorem exists_value_chainContract_edge {W : C} (eW : σ.1.obj (pt (0 : Fin 2)) = W)
    {L : SimplexCategoryᵒᵖ} (q : SimplicialNerve.HornFilling.Chain.{v} (0 : Fin 2) (1 : Fin 2) L) :
    ((overVertex.forget y).app (op ⦋1⦌) (chainContract G
        ((overVertex y).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op σ) runningTime.{max w v} hG h)).obj
          (pt (1 : Fin 2)) = (G 1).obj ∧
      ∃ u : (SimplicialCategory.sHom W (G 1).obj).obj L,
        value ((overVertex.forget y).app (op ⦋1⦌) (chainContract G
          ((overVertex y).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op σ) runningTime.{max w v} hG h))
            q ≍ u ∧
        ∃ q' : SimplicialNerve.HornFilling.Chain.{v} (0 : Fin 2) (1 : Fin 2) L,
          sComp u (constSimplex (G 1).hom L) ≍ value σ.1 q' := by
  let σ₁ := (overVertex y).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op σ
  let φ := (overVertex.initialFace ⦋1⦌).toOrderHom
  let q₁ : SimplicialNerve.HornFilling.Chain.{v} (0 : Fin 2).castSucc
      (1 : Fin 2).castSucc L :=
    ((SimplicialThickening.functor φ.uliftMap).map (pt (0 : Fin 2)) (pt (1 : Fin 2))).app L q
  have hc₀ : collapseAt (stdSimplex.objEquiv runningTime.{max w v}) (0 : Fin 2).castSucc =
      (0 : Fin 2).castSucc :=
    (overVertex.collapseExtend_castSucc _ _).trans (if_pos (by simp [runningTime]))
  have hc₁ : collapseAt (stdSimplex.objEquiv runningTime.{max w v}) (1 : Fin 2).castSucc =
      Fin.last _ :=
    (overVertex.collapseExtend_castSucc _ _).trans (if_neg (by simp [runningTime]))
  have hD₀ : chainCorner G σ₁ runningTime.{max w v} (0 : Fin 2).castSucc = Arrow.refl _ :=
    chainCorner_fixed (by rw [hc₀]; exact (Fin.castSucc_lt_last _).ne)
  have e₀ : (base σ₁ runningTime.{max w v}).obj (pt (0 : Fin 2).castSucc) = W := by
    refine Eq.trans ?_ eW
    show σ₁.1.obj
      (pt (collapseAt (stdSimplex.objEquiv runningTime.{max w v}) (0 : Fin 2).castSucc)) = _
    rw [hc₀]
    show σ.1.obj (pt ((overVertex.extendLast _).toOrderHom (0 : Fin 2).castSucc)) = _
    rw [overVertex.extendLast_castSucc]
    rfl
  obtain ⟨hobj, u, hu, hu'⟩ := exists_sComp_heq e₀ (base_obj_of_eq_last σ₁ hc₁) hD₀
    (chainCorner_moved hc₁) ((lifts_chainCorner hG h).app_spec q₁)
  refine ⟨(forget_chainContract_obj hG h 1).trans hobj, u,
    (value_forget_chainContract hG h q).trans hu, ?_⟩
  let ψ := (overVertex.extendLast (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).toOrderHom
  let χ := collapseAt (stdSimplex.objEquiv runningTime.{max w v})
  let q₂ := ((SimplicialThickening.functor χ.uliftMap).map (pt _) (pt _)).app L q₁
  let q₃ := ((SimplicialThickening.functor ψ.uliftMap).map (pt _) (pt _)).app L q₂
  have ha : ψ (χ (0 : Fin 2).castSucc) = (0 : Fin 2) := by
    rw [hc₀]
    exact (overVertex.extendLast_castSucc _ _).trans rfl
  have hb : ψ (χ (1 : Fin 2).castSucc) = (1 : Fin 2) := by
    rw [hc₁]
    exact (overVertex.extendLast_last _).trans rfl
  obtain ⟨q', hq'⟩ := exists_value_heq σ.1 ha hb q₃
  exact ⟨q', hu'.trans (HEq.trans HEq.rfl hq')⟩

end coneSlice

end SSet
