import Canon.CobordismGeneral.Values.Proofs.Reversed.EdgeClasses
import Canon.HigherCat.Duals.Witnesses.PicardPaths

/-!
# The morphism of a 1-morphism by the paths of its pins

An edge of the pinned space is an edge with paths from its two vertices to their marks, the pins.
The morphism of a 1-morphism is then the class of that edge carried along the two paths, so pins
which are images of others give morphisms which are images of others.

## Main definitions and results

* `CobordismGeneral.Values.vertexPins`: the path of the pins of a pinned vertex.
* `CobordismGeneral.Values.exists_vertexPins`, `exists_vertexPins_map`
* `CobordismGeneral.Values.exists_comp_mk_pathPoint`: an edge carried along two paths.
* `CobordismGeneral.Values.exists_edgeClass_decomposition`: **the decomposition.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Values

variable {H H' : SimplicialObject (SimplicialObject SSet.{0})}

/-- The path from a pinned vertex to its mark, as a point of the space of paths. -/
def vertexPins (v : levelPoint (pinned H) 0) : Δ[0] ⟶ pathSpace ((H _⦋0⦌) _⦋0⦌) :=
  (SSet.const v : Δ[0] ⟶ _) ≫ pinsApp (op ⦋0⦌) (op ⦋0⦌) ≫
    (ihom Δ[1]).map (vertexPower.π (op ⦋0⦌) ((H _⦋0⦌) _⦋0⦌) (0 : Fin 1))

/-- The pins of a vertex run from the vertex to its mark. -/
theorem exists_vertexPins (v : levelPoint (pinned H) 0) :
    ∃ P : (Δ[1] : SSet.{0}) ⟶ (H _⦋0⦌) _⦋0⦌, pathSpace.ofHom P = vertexPins v ∧
      intervalVertex 0 ≫ P = SSet.const (mapPoint (pinnedι H) v) ∧
      intervalVertex 1 ≫ P = SSet.const (markOf (pinnedMark H) v) := by
  obtain ⟨P, hP⟩ := pathSpace.exists_ofHom_eq (vertexPins v)
  refine ⟨P, hP, ?_, ?_⟩
  · rw [intervalVertex, ← pathSpace.ofHom_ev, hP, vertexPins, Category.assoc, Category.assoc,
      pathSpace.map_ev, pinsApp_ev_zero_assoc]
    refine (congrArg (fun k => _ ≫ _ ≫ k) (?_ : _ = 𝟙 _)).trans
      ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (SSet.const_comp _ _))
    change (H.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) = 𝟙 _
    rw [SimplexCategory.const_eq_id, op_id, H.map_id]
    rfl
  · rw [intervalVertex, ← pathSpace.ofHom_ev, hP, vertexPins, Category.assoc, Category.assoc,
      pathSpace.map_ev, pinsApp_ev_one_assoc]
    rw [SSet.const_comp]
    refine congrArg SSet.const ?_
    change ((H _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app _
      ((discreteVertexMap id).app (op ⦋0⦌) _) = _
    rw [discreteVertexMap_app_zero, SimplexCategory.const_eq_id, op_id,
      CategoryTheory.Functor.map_id]
    rfl

/-- The pins of an image are the images of the pins. -/
theorem vertexPins_map (φ : H ⟶ H') (v : levelPoint (pinned H) 0) :
    vertexPins (mapPoint (pinnedMap φ) v) =
      vertexPins v ≫ (ihom Δ[1]).map ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) := by
  rw [vertexPins, vertexPins]
  refine Eq.trans (congrArg (· ≫ _) (SSet.const_comp v _).symm) ?_
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  refine (hoPullback.map_path_assoc _ _ _
    (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌)) (vertexLeg_naturality φ))
    (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌)) (markLeg_naturality φ)) _).trans ?_
  simp only [← Functor.map_comp]
  exact congrArg (pinsApp (op ⦋0⦌) (op ⦋0⦌) ≫ (ihom Δ[1]).map ·)
    (vertexPower.map_π _ _)

/-- The path of the pins of an image. -/
theorem exists_vertexPins_map (φ : H ⟶ H') (v : levelPoint (pinned H) 0)
    {P : (Δ[1] : SSet.{0}) ⟶ (H _⦋0⦌) _⦋0⦌} (hP : pathSpace.ofHom P = vertexPins v)
    {Q : (Δ[1] : SSet.{0}) ⟶ (H' _⦋0⦌) _⦋0⦌}
    (hQ : pathSpace.ofHom Q = vertexPins (mapPoint (pinnedMap φ) v)) :
    Q = P ≫ (φ.app (op ⦋0⦌)).app (op ⦋0⦌) := by
  refine pathSpace.ofHom_injective (hQ.trans ((vertexPins_map φ v).trans ?_))
  rw [← hP, pathSpace.ofHom_map]

/-- A face of a degenerate simplex is its restriction along the composite. -/
theorem δ_app_σ_app (X : SimplicialObject SSet.{0}) {n : ℕ} (e : (X _⦋n⦌) _⦋0⦌) {i : Fin (n + 2)}
    {j : Fin (n + 1)} {θ : ⦋n⦌ ⟶ ⦋n⦌} (h : SimplexCategory.δ i ≫ SimplexCategory.σ j = θ) :
    (X.δ i).app (op ⦋0⦌) ((X.σ j).app (op ⦋0⦌) e) = (X.map θ.op).app (op ⦋0⦌) e := by
  subst h
  simp only [SimplicialObject.δ, SimplicialObject.σ, ← NatTrans.comp_app_apply,
    ← Functor.map_comp, ← op_comp]

/-- A path is the arrow of the degenerate edge at its start carried along it. -/
theorem ofPaths_σ_const {X : SimplicialObject SSet.{0}} (R : Δ[1] ⟶ X _⦋0⦌)
    {r z : (X _⦋0⦌) _⦋0⦌} (h₀ : intervalVertex 0 ≫ R = SSet.const r)
    (h₁ : intervalVertex 1 ≫ R = SSet.const z) :
    HoArrow.ofPaths X ((X.σ 0).app (op ⦋0⦌) r) (SSet.const r) R
        ((SSet.comp_const _ _).trans (congrArg SSet.const (mapSpace.edgeSource_σ X r).symm))
        (SSet.comp_const _ _)
        (h₀.trans (congrArg SSet.const (mapSpace.edgeTarget_σ X r).symm)) h₁ =
      (pathArrow R).map (constMap X) := by
  obtain rfl : pathEnd R 0 = r :=
    (congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const _)
  obtain rfl : pathEnd R 1 = z :=
    (congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const _)
  refine Eq.trans ?_ (HoArrow.map_mk_pathPoint (constMap X) (constMap_app_zero_apply X _)
    (constMap_app_zero_apply X _) _ _ _ _ _ _ _).symm
  refine HoArrow.ofPaths_congr ?_ ?_ ?_ _ _ _ _ _ _ _ _
  · exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => (X.map θ.op).app (op ⦋0⦌) _) (Subsingleton.elim _ _)
  · rw [constMap_app_zero, Category.comp_id]
  · rw [constMap_app_zero, Category.comp_id]

/-- **An edge carried along two paths from its ends**, after the first path, is the edge followed
by the second. -/
theorem exists_comp_mk_pathPoint {X : SimplicialObject SSet.{0}} (hX : IsSegalSpace X)
    (e : (X _⦋1⦌) _⦋0⦌) {x y : (X _⦋0⦌) _⦋0⦌} (p q : Δ[1] ⟶ X _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource X e))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget X e))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const y) :
    ∃ (es : (⟨edgeSource X e⟩ : HoPoint hX) ⟶ ⟨x⟩)
      (w : (⟨edgeSource X e⟩ : HoPoint hX) ⟶ ⟨edgeTarget X e⟩)
      (et : (⟨edgeTarget X e⟩ : HoPoint hX) ⟶ ⟨y⟩),
      HoPoint.arrow es = (pathArrow p).map (constMap X) ∧
      HoPoint.arrow et = (pathArrow q).map (constMap X) ∧
      HoPoint.arrow w = HoArrow.ofEdge e ∧
      es ≫ (SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint X e p q hp₀ hp₁ hq₀ hq₁)) :
        (⟨x⟩ : HoPoint hX) ⟶ ⟨y⟩) = w ≫ et := by
  have hconst : ∀ (z : (X _⦋0⦌) _⦋0⦌) (i : Fin 2),
      intervalVertex i ≫ (SSet.const z : Δ[1] ⟶ X _⦋0⦌) = SSet.const z := fun z i =>
    SSet.comp_const _ _
  have hs : ∀ (v : Fin 3) (j : Fin 2), triangleVertex X ((X.σ j).app (op ⦋0⦌) e) v =
      (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ ((SimplexCategory.σ j).toOrderHom v)).op).app
        (op ⦋0⦌) e := fun v j => by
    simp only [triangleVertex, SimplicialObject.σ, ← NatTrans.comp_app_apply, ← Functor.map_comp,
      ← op_comp, SimplexCategory.const_comp]
  have hdeg : ∀ v : Fin 2, (X.σ (0 : Fin 1)).app (op ⦋0⦌)
      ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) e) =
      (X.map (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app
        (op ⦋0⦌) e := fun v => by
    simp only [SimplicialObject.σ, ← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp]
  have hone : (X.map (𝟙 (⦋1⦌ : SimplexCategory)).op).app (op ⦋0⦌) e = e := by
    rw [op_id, X.map_id]
    rfl
  have k₁ := HoArrow.isComposite_ofPaths (X := X) ((X.σ 0).app (op ⦋0⦌) e)
    (SSet.const (edgeSource X e)) p q
    (by rw [hs]; exact hconst _ 0) (hconst _ 1) (by rw [hs]; exact hp₀) hp₁
    (by rw [hs]; exact hq₀) hq₁
  have k₂ := HoArrow.isComposite_ofPaths (X := X) ((X.σ 1).app (op ⦋0⦌) e)
    (SSet.const (edgeSource X e)) (SSet.const (edgeTarget X e)) q
    (by rw [hs]; exact hconst _ 0) (hconst _ 1) (by rw [hs]; exact hconst _ 0) (hconst _ 1)
    (by rw [hs]; exact hq₀) hq₁
  obtain ⟨es, hes⟩ := HoPoint.exists_arrow_eq (hZ := hX)
    ((pathArrow p).map (constMap X)) (p := ⟨edgeSource X e⟩) (q := ⟨x⟩)
    ((constMap_app_zero_apply X _).trans
      ((congrArg SSet.yonedaEquiv hp₀).trans (SSet.yonedaEquiv_const _)))
    ((constMap_app_zero_apply X _).trans
      ((congrArg SSet.yonedaEquiv hp₁).trans (SSet.yonedaEquiv_const _)))
  obtain ⟨et, het⟩ := HoPoint.exists_arrow_eq (hZ := hX)
    ((pathArrow q).map (constMap X)) (p := ⟨edgeTarget X e⟩) (q := ⟨y⟩)
    ((constMap_app_zero_apply X _).trans
      ((congrArg SSet.yonedaEquiv hq₀).trans (SSet.yonedaEquiv_const _)))
    ((constMap_app_zero_apply X _).trans
      ((congrArg SSet.yonedaEquiv hq₁).trans (SSet.yonedaEquiv_const _)))
  let w := HoPoint.edgeHom (Z := X) (p := (⟨edgeSource X e⟩ : HoPoint hX))
    (q := ⟨edgeTarget X e⟩) e rfl rfl
  have hw : HoPoint.arrow w = HoArrow.ofEdge e := HoPoint.arrow_edgeHom _ _ _
  refine ⟨es, w, et, hes, het, hw, (HoPoint.isComposite_arrow_iff _ _ (w ≫ et)).1 ?_⟩
  have a₁ : HoArrow.ofPaths X (x := edgeSource X e) (y := y) e (SSet.const _) q
      (hconst _ 0) (hconst _ 1) hq₀ hq₁ = HoPoint.arrow (w ≫ et) := by
    refine HoArrow.IsComposite.unique hX ?_ (HoPoint.isComposite_arrow w et)
    rw [hw, het, ← ofPaths_σ_const q hq₀ hq₁]
    convert k₂ using 1
    · refine Eq.trans ?_ (HoArrow.ofPaths_congr ((δ_app_σ_app X e (j := 1) (i := 2)
        (by decide : _ = 𝟙 (⦋1⦌ : SimplexCategory))).trans hone).symm rfl rfl (hconst _ 0)
          (hconst _ 1) (hconst _ 0) (hconst _ 1) _ _ _ _)
      exact (HoArrow.mk_point_eq_ofEdge (x := edgeSource X e) (y := edgeTarget X e) e rfl
        rfl).symm.trans (congrArg (fun k => (⟨_, _, SSet.π₀.mk k⟩ : HoArrow X))
          (mapSpace.yonedaEquiv_pathPoint_const (X := X) e rfl rfl).symm)
    · exact HoArrow.ofPaths_congr ((δ_app_σ_app X e (j := 1) (i := 0)
        (by decide : _ = SimplexCategory.σ (0 : Fin 1) ≫
          SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).trans (hdeg 1).symm).symm rfl rfl _ _ _ _ _ _ _ _
    · exact HoArrow.ofPaths_congr ((δ_app_σ_app X e (j := 1) (i := 1)
        (by decide : _ = 𝟙 (⦋1⦌ : SimplexCategory))).trans hone).symm rfl rfl _ _ _ _ _ _ _ _
  rw [← a₁, hes, ← ofPaths_σ_const p hp₀ hp₁]
  convert k₁ using 1
  · exact HoArrow.ofPaths_congr ((δ_app_σ_app X e (j := 0) (i := 2)
      (by decide : _ = SimplexCategory.σ (0 : Fin 1) ≫
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans (hdeg 0).symm).symm rfl rfl _ _ _ _ _ _ _ _
  · exact HoArrow.ofPaths_congr ((δ_app_σ_app X e (j := 0) (i := 0)
      (by decide : _ = 𝟙 (⦋1⦌ : SimplexCategory))).trans hone).symm rfl rfl hp₀ hp₁ hq₀ hq₁ _ _ _ _
  · exact HoArrow.ofPaths_congr ((δ_app_σ_app X e (j := 0) (i := 1)
      (by decide : _ = 𝟙 (⦋1⦌ : SimplexCategory))).trans hone).symm rfl rfl _ _ _ _ _ _ _ _

/-- The edge under an edge of the pinned space given by an edge with paths. -/
theorem pinnedι_eq_of_pathPoint
    {x y : levelPoint H 0} {E : levelPoint (pinned H) 1} {e : ((zeroColumn H) _⦋1⦌) _⦋0⦌}
    {p q : Δ[1] ⟶ (H _⦋0⦌) _⦋0⦌} {hp₀ hp₁ hq₀ hq₁}
    (hE : (SSet.const E : Δ[0] ⟶ _) =
      mapSpace.pathPoint (zeroColumn H) (x := x) (y := y) e p q hp₀ hp₁ hq₀ hq₁ ≫ arrowPins x y) :
    mapPoint (pinnedι H) E = e := by
  refine eq_of_const_eq ((SSet.const_comp _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) hE).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (hoPullback.map_fst (𝟙 _) (pairMarks x y) (pairPower _) vertexLeg_one
      (pairMarks_markLeg x y))).trans ?_)
  rw [Category.comp_id]
  exact hoPullback.mk_fst _ _ _ _ _

/-- The pins of the ends of such an edge are its paths. -/
theorem ofHom_eq_vertexPins_of_pathPoint
    {x y : levelPoint H 0} {E : levelPoint (pinned H) 1} {e : ((zeroColumn H) _⦋1⦌) _⦋0⦌}
    {p q : Δ[1] ⟶ (H _⦋0⦌) _⦋0⦌} {hp₀ hp₁ hq₀ hq₁}
    (hE : (SSet.const E : Δ[0] ⟶ _) =
      mapSpace.pathPoint (zeroColumn H) (x := x) (y := y) e p q hp₀ hp₁ hq₀ hq₁ ≫ arrowPins x y)
    (v : Fin 2) : pathSpace.ofHom (![p, q] v) =
      vertexPins (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) E) := by
  rw [vertexPins]
  refine Eq.trans ?_ (congrArg (· ≫ _) (SSet.const_comp E
    (vertexApp (pinned H) (op ⦋1⦌) (op ⦋0⦌) v)))
  rw [Category.assoc, vertexApp_pinsApp, hE]
  simp only [Category.assoc]
  rw [← Category.assoc (arrowPins x y)]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (· ≫ _)
    (hoPullback.map_path (𝟙 _) (pairMarks x y) (pairPower _) vertexLeg_one
      (pairMarks_markLeg x y)).symm))
  refine Eq.trans ?_ ((congrArg (· ≫ (ihom Δ[1]).map _) ((congrArg (· ≫ (ihom Δ[1]).map _)
    (hoPullback.mk_path _ _ _ _ _)).symm.trans (Category.assoc _ _ _))).trans
      (Category.assoc _ _ _))
  rw [pathSpace.ofHom_map, pathSpace.ofHom_map]
  refine congrArg pathSpace.ofHom ?_
  refine (((Category.assoc _ _ _).trans
    (congrArg (lift p q ≫ ·) (vertexPower.lift_π (a := op ⦋1⦌) _ v))).trans ?_).symm
  fin_cases v
  exacts [lift_fst p q, lift_snd p q]

variable (hr : ∀ a, IsSegalSpace (H.obj a))
  (hc : ∀ b, IsSegalSpace (H ⋙ (evaluation _ _).obj b))
  {a b : MarkedBicat (isMarked_pinned hr hc)}

/-- **The morphism of a 1-morphism is its edge carried along its pins.** -/
theorem exists_edgeClass_decomposition (f : a ⟶ b) :
    ∃ (Ps Pt : (Δ[1] : SSet.{0}) ⟶ (H _⦋0⦌) _⦋0⦌)
      (x y : HoPoint (hc (op ⦋0⦌))) (es : x ⟶ edgeHoPoint hc a.mark)
      (w : x ⟶ y) (et : y ⟶ edgeHoPoint hc b.mark),
      pathSpace.ofHom Ps = vertexPins (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) f.edge) ∧
      pathSpace.ofHom Pt = vertexPins (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) f.edge) ∧
      HoPoint.arrow es = (pathArrow Ps).map (constMap (zeroColumn H)) ∧
      HoPoint.arrow et = (pathArrow Pt).map (constMap (zeroColumn H)) ∧
      HoPoint.arrow w = HoArrow.ofEdge (X := zeroColumn H) (mapPoint (pinnedι H) f.edge) ∧
      es ≫ edgeClass hr hc f = w ≫ et := by
  obtain ⟨t, ht⟩ := exists_arrowPins_eq f.edge (marksOf_edge hr hc f)
  obtain ⟨e, p, q, hp₀, hp₁, hq₀, hq₁, h⟩ :=
    mapSpace.exists_eq_pathPoint (zeroColumn H) (SSet.yonedaEquiv.symm t)
  obtain rfl : t = SSet.yonedaEquiv
      (mapSpace.pathPoint (zeroColumn H) e p q hp₀ hp₁ hq₀ hq₁) :=
    SSet.yonedaEquiv.symm_apply_eq.1 h
  have hf : (SSet.const f.edge : Δ[0] ⟶ _) =
      mapSpace.pathPoint (zeroColumn H) e p q hp₀ hp₁ hq₀ hq₁ ≫ arrowPins a.mark b.mark := by
    rw [eq_const_yonedaEquiv (mapSpace.pathPoint (zeroColumn H) e p q hp₀ hp₁ hq₀ hq₁),
      SSet.const_comp, ← ht]
  obtain ⟨es, w, et, hes, het, hw, hcomp⟩ :=
    exists_comp_mk_pathPoint (hc (op ⦋0⦌)) e p q hp₀ hp₁ hq₀ hq₁
  refine ⟨p, q, _, _, es, w, et, ofHom_eq_vertexPins_of_pathPoint hf 0,
    ofHom_eq_vertexPins_of_pathPoint hf 1, hes, het,
    by rw [pinnedι_eq_of_pathPoint hf]; exact hw, ?_⟩
  rw [edgeClass_eq_mk hr hc ht]
  exact hcomp

end CobordismGeneral.Values
