/-
The morphisms between a surface beside planes that enter the coherences of an attachment.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSites
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.OuterDiscs
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.OuterLayers
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.OuterQuad

/-!
# A surface beside two or three planes

* `FactorizationHomology.Bridge.attachFirstQuad`, `mulFirstQuad`, `mulLastQuad`: the first plane
  attached, the first two and the last two multiplied, beside the others.
* `collarAssocQuad`: the layers of associativity beside a further plane; `planesAssocQuad`: the
  associativity of three planes beside the surface.
* `addLastPlane`, `pushedOne`: no plane added, and a surface pushed.
-/

universe u

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface IncreasingMap

variable {X : MarkedPointSurface.{u}} (f : X ⟶ X) (g : plane ⟶ X)
  (hd : Disjoint (range (MarkedPointSurface.forget.map f))
    (range (MarkedPointSurface.forget.map g)))
  (hc : ∀ q ∈ X.marks, q ∈ range (MarkedPointSurface.forget.map f) ∨
    q ∈ range (MarkedPointSurface.forget.map g))

/-- The first of three planes attached, beside the other two. -/
def attachFirstQuad : markedQuad X plane plane plane ⟶ markedTriple X plane plane :=
  quadHom (Y := markedTriple X plane plane) ![0, 0, 1, 2] f g (𝟙 plane) (𝟙 plane)
    ⟨quadValue_disjoint_of hd, quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (1 : Fin 3) ≠ 2 by decide)⟩
    fun j q hq => by
      fin_cases j
      · rcases hc q hq with ⟨x, rfl⟩ | ⟨x, rfl⟩
        exacts [Or.inl (Or.inl (Or.inl ⟨x, rfl⟩)), Or.inl (Or.inl (Or.inr ⟨x, rfl⟩))]
      all_goals exact absurd hq (Finset.notMem_empty _)

variable (X)

theorem quad_covers {Y : coveringClass.{u}.Wide} {α : Fin 4 → Fin Y.fam.1} {B C D}
    {u₀ : X ⟶ Y.fam.2 (α 0)} {u₁ : B ⟶ Y.fam.2 (α 1)} {u₂ : C ⟶ Y.fam.2 (α 2)}
    {u₃ : D ⟶ Y.fam.2 (α 3)}
    (h₀ : ∀ q ∈ (Y.fam.2 (α 0)).marks, q ∈ range (MarkedPointSurface.forget.map u₀))
    (h : ∀ j, j ≠ α 0 → (Y.fam.2 j).marks = ∅) (j : Fin Y.fam.1) (q : (Y.fam.2 j).surface)
    (hq : q ∈ (Y.fam.2 j).marks) :
    (⟨j, q⟩ : Σ j, MarkedPointSurface.forget.obj (Y.fam.2 j)) ∈
      quadValue u₀ ∪ quadValue u₁ ∪ quadValue u₂ ∪ quadValue u₃ := by
  by_cases hj : j = α 0
  · subst hj
    obtain ⟨x, rfl⟩ := h₀ q hq
    exact Or.inl (Or.inl (Or.inl ⟨x, rfl⟩))
  · rw [h j hj] at hq
    exact absurd hq (Finset.notMem_empty _)

/-- The first two of three planes multiplied, beside a surface and the last. -/
def mulFirstQuad : markedQuad X plane plane plane ⟶ markedTriple X plane plane :=
  quadHom (Y := markedTriple X plane plane) ![0, 1, 1, 2] (𝟙 X) leftHalf rightHalf (𝟙 plane)
    ⟨quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint_of disjoint_halves,
      quadValue_disjoint _ _ (show (1 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (1 : Fin 3) ≠ 2 by decide)⟩
    (quad_covers X (hits_id X) fun j hj => by
      fin_cases j
      exacts [absurd rfl hj, rfl, rfl])

/-- The last two of three planes multiplied, beside a surface and the first. -/
def mulLastQuad : markedQuad X plane plane plane ⟶ markedTriple X plane plane :=
  quadHom (Y := markedTriple X plane plane) ![0, 1, 2, 2] (𝟙 X) (𝟙 plane) leftHalf rightHalf
    ⟨quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (1 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint _ _ (show (1 : Fin 3) ≠ 2 by decide),
      quadValue_disjoint_of disjoint_halves⟩
    (quad_covers X (hits_id X) fun j hj => by
      fin_cases j
      exacts [absurd rfl hj, rfl, rfl])

/-- The three planes in the strips of associativity, beside a surface. -/
def planesAssocQuad (t : I) : markedQuad X plane plane plane ⟶ markedPair X plane :=
  quadHom (Y := markedPair X plane) ![0, 1, 1, 1] (𝟙 X) (planeStrip (assocStrip t 0))
    (planeStrip (assocStrip t 1)) (planeStrip (assocStrip t 2))
    ⟨quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide),
      quadValue_disjoint_of (disjoint_planeStrip (assocStrip_lt t).1),
      quadValue_disjoint_of (disjoint_planeStrip fun x y =>
        ((assocStrip_lt t).1 x 0).trans ((assocStrip_lt t).2 0 y)),
      quadValue_disjoint_of (disjoint_planeStrip (assocStrip_lt t).2)⟩
    (quad_covers X (hits_id X) fun j hj => by
      fin_cases j
      exacts [absurd rfl hj, rfl])

theorem continuous_planesAssocQuad : Continuous (planesAssocQuad X) :=
  continuous_quadHom (Y := markedPair X plane) ![0, 1, 1, 1] _ _ _ _ continuous_const
    (continuous_planeStrip _ (continuous_assocStrip 0))
    (continuous_planeStrip _ (continuous_assocStrip 1))
    (continuous_planeStrip _ (continuous_assocStrip 2)) _ _

/-- The components of adding no plane last. -/
def addLastComponent : ∀ i : Fin 2,
    (markedPair X plane).fam.2 i ⟶ (markedTriple X plane plane).fam.2 ((![0, 1] : Fin 2 → Fin 3) i)
  | 0 => 𝟙 X
  | 1 => 𝟙 plane

/-- No plane added after the plane beside a surface. -/
def addLastPlane : markedPair X plane ⟶ markedTriple X plane plane :=
  ⟨Fam.Hom.ofIndexed (X := (markedPair X plane).fam) (Y := (markedTriple X plane plane).fam)
      ![0, 1] (addLastComponent X) (fun _ => injective_markedForget_map _)
      fun i i' h x x' => by
        obtain ⟨rfl, rfl⟩ := Disk2Op.fin_two_lt h
        exact Fam.sigma_mk_ne_of_fst (show (0 : Fin 3) ≠ 1 by decide) _ _,
    fun j q hq => by
      fin_cases j
      · exact ⟨(0 : Fin 2), 𝟙 X, rfl, hits_id X q hq⟩
      all_goals exact absurd hq (Finset.notMem_empty _)⟩

/-- The straight isotopy of a plane beside no plane, beside a surface. -/
def planesUnitPair (t : I) : markedPair X plane ⟶ markedPair X plane :=
  pairMap (𝟙 X) (planeStrip (mix (unitInterval.symm t) IncreasingMap.id negExp)) (hits_id X)
    (hits_unmarked _)

/-! ### Along a collar -/

variable {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S) (hp : Surface.IsProperAtEnd c)

/-- The three layers of associativity along a collar. -/
def collarAssoc (s : I) : CollarLayers 2 :=
  .three (mix s IncreasingMap.squeeze (IncreasingMap.squeeze.comp IncreasingMap.squeeze))
    (mix s (negExp.comp beyond) (beyond.comp IncreasingMap.squeeze))
    (mix s (exp.comp beyond) beyond)
    (fixesNonpos_squeeze.mix (fixesNonpos_squeeze.comp fixesNonpos_squeeze) s)
    (fun x y => (Mfld2Op.attachAssoc_lt s x y).1) fun x y => (Mfld2Op.attachAssoc_lt s x y).2

theorem continuous_collarAssoc (i : Fin 3) :
    Continuous fun q : I × ℝ => (collarAssoc q.1).map i q.2 := by
  fin_cases i <;> exact continuous_mix _ _

/-- A surface and two planes in the layers of associativity, beside a further plane. -/
def collarAssocQuad (s : I) :
    markedQuad (unmarked S) plane plane plane ⟶ markedPair (unmarked S) plane :=
  quadHom (Y := markedPair (unmarked S) plane) ![0, 0, 0, 1]
    (pushedSurface c hp ((collarAssoc s).map 0) (collarAssoc s).fixes)
    (layerPlane c ((collarAssoc s).map 1)) (layerPlane c ((collarAssoc s).map 2)) (𝟙 plane)
    ⟨quadValue_disjoint_of (disjoint_pushedSurface c hp _ ((collarAssoc s).lt 0 1 (by decide))),
      quadValue_disjoint_of (disjoint_pushedSurface c hp _ ((collarAssoc s).lt 0 2 (by decide))),
      quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide),
      quadValue_disjoint_of (disjoint_layerPlane c ((collarAssoc s).lt 1 2 (by decide))),
      quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide),
      quadValue_disjoint _ _ (show (0 : Fin 2) ≠ 1 by decide)⟩
    fun j q hq => by fin_cases j <;> exact absurd hq (Finset.notMem_empty _)

theorem continuous_collarAssocQuad : Continuous (collarAssocQuad c hp) := by
  have h : Continuous collarAssoc := CollarLayers.continuous_of_eval _ continuous_collarAssoc
  exact continuous_quadHom (Y := markedPair (unmarked S) plane) ![0, 0, 0, 1] _ _ _ _
    ((continuous_pushedSurface c hp).comp h) ((continuous_layerPlane c 1).comp h)
    ((continuous_layerPlane c 2).comp h) continuous_const _ _

/-- The surface pushed along the collar, as a family of one. -/
def pushedOne (a : IncreasingMap) (ha : a.FixesNonpos) :
    markedOne (unmarked S) ⟶ markedOne (unmarked S) :=
  ⟨Fam.Hom.ofIndexed (X := (markedOne (unmarked S)).fam) (Y := (markedOne (unmarked S)).fam)
      (fun _ => (0 : Fin 1)) (fun _ => pushedSurface c hp a ha)
      (fun _ => injective_markedForget_map _) fun _ _ h => absurd h Mfld2Op.fin_one_not_lt,
    coversMarks_of_marks_eq_empty _ fun _ => rfl⟩

theorem pushedSurface_congr {a b : IncreasingMap} (e : a = b) (ha : a.FixesNonpos)
    (hb : b.FixesNonpos) : pushedSurface c hp a ha = pushedSurface c hp b hb := by
  subst e
  rfl

theorem pushedSurface_comp (a b : IncreasingMap) (ha : a.FixesNonpos) (hb : b.FixesNonpos) :
    pushedSurface c hp a ha ≫ pushedSurface c hp b hb =
      pushedSurface c hp (a.comp b) (ha.comp hb) :=
  (unmarkedFunctor.map_comp _ _).symm.trans
    (congrArg unmarkedFunctor.map (Surface.push_comp c hp a b ha hb))

theorem layerPlane_pushedSurface (a b : IncreasingMap) (hb : b.FixesNonpos) :
    layerPlane c a ≫ pushedSurface c hp b hb = layerPlane c (a.comp b) :=
  (unmarkedFunctor.map_comp _ _).symm.trans (congrArg unmarkedFunctor.map
    ((Category.assoc _ _ _).trans ((congrArg (Surface.planeProd a IncreasingMap.id ≫ ·)
      (Surface.comp_push c hp b hb)).trans (Category.assoc _ _ _).symm)))

theorem planeStrip_layerPlane (a b : IncreasingMap) :
    planeStrip a ≫ layerPlane c b = layerPlane c (a.comp b) :=
  (unmarkedFunctor.map_comp _ _).symm.trans
    (congrArg unmarkedFunctor.map (Category.assoc _ _ _).symm)

end FactorizationHomology.Bridge

end
