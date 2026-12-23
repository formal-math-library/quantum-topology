/-
The edges at a crossing are large on the rows of the layers.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.EdgeLarge
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.LayerInstanceModels
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.ResolutionKernels
import Canon.Lemmas.Diagram.StepEdges

/-!
# The edges at a crossing on the rows

On a row of `m + 2` points the dots at the places `i` and `i + 1` add up to the difference of the
morphisms of their directions, up to sign.  So a map between the two resolutions of a crossing
whose component is the transform of a morphism `δ` of their kernels kills in the values only what
the sum of the two dots kills, if it leaves the vertical resolution, and reaches all that it
reaches, if it enters it: given that the crossing kernel next to `δ` exchanges the two dots and
the vertical one keeps them.

## Main definitions and results

* `CautisKamnitzer.crossingStepEvalIso`
* `CautisKamnitzer.layerFunctors_along_additive`
* `CautisKamnitzer.ker_crossingEdge_le`, `CautisKamnitzer.range_crossingEdge_le`
-/

noncomputable section

open CategoryTheory Pretriangulated AlgebraicGeometry GradedRingDiagram Diagram

namespace CautisKamnitzer

/-- A factorisation of a natural morphism behind a map passes to isomorphic objects. -/
theorem exists_app_eq_comp_of_iso {C : Type*} [Category* C] {S : C ⥤ C} (τ : 𝟭 C ⟶ S)
    {X X' Z Z' : C} (e : X ≅ Z) (e' : X' ≅ Z') {f : Z ⟶ Z'} {η : X ⟶ X'}
    (hη : η = e.hom ≫ f ≫ e'.inv) (h : ∃ g, τ.app Z = f ≫ g) : ∃ g, τ.app X = η ≫ g := by
  obtain ⟨g, hg⟩ := h
  refine ⟨e'.hom ≫ g ≫ S.map e.inv, ?_⟩
  have hn := τ.naturality e.inv
  simp only [Functor.id_map, Functor.id_obj] at hn
  rw [hη, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc f, ← hg, ← hn,
    Iso.hom_inv_id_assoc]

/-- A factorisation of a natural morphism in front of a map passes to isomorphic objects. -/
theorem exists_app_eq_map_of_iso {C : Type*} [Category* C] {S : C ⥤ C} (τ : 𝟭 C ⟶ S)
    {X X' Z Z' : C} (e : X ≅ Z) (e' : X' ≅ Z') {f : Z ⟶ Z'} {η : X ⟶ X'}
    (hη : η = e.hom ≫ f ≫ e'.inv) (h : ∃ g, τ.app Z' = g ≫ S.map f) :
    ∃ g, τ.app X' = g ≫ S.map η := by
  obtain ⟨g, hg⟩ := h
  refine ⟨e'.hom ≫ g ≫ S.map e.inv, ?_⟩
  have hn := τ.naturality e'.inv
  simp only [Functor.id_map, Functor.id_obj] at hn
  rw [hη, S.map_comp, S.map_comp, Category.assoc, Category.assoc, ← Category.assoc (S.map e.inv),
    ← S.map_comp, Iso.inv_hom_id, S.map_id, Category.id_comp, ← Category.assoc g, ← hg, ← hn,
    Iso.hom_inv_id_assoc]

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The morphism of the unit direction at a place. -/
abbrev placeTheta {n : ℕ} (hn : n < N) (a : ℕ) :=
  directionTheta hn 2 w (Pi.single a 1)

variable {w}

/-- The dots at two neighbouring places add up to the difference of their morphisms, up to
sign. -/
theorem rowDot_add_apply {n : ℕ} (i : ℕ) (X : RowCategory w N n) (h : PLift (n < N)) :
    ((rowDot w N n i).app X + (rowDot w N n (i + 1)).app X) h =
      ((-1 : ℤ) ^ i) • (placeTheta w h.down i - placeTheta w h.down (i + 1)).app (X h) := by
  show ((-1 : ℤ) ^ i) • (placeTheta w h.down i).app (X h) +
    ((-1 : ℤ) ^ (i + 1)) • (placeTheta w h.down (i + 1)).app (X h) = _
  rw [NatTrans.app_sub, smul_sub, pow_succ, mul_neg_one, neg_smul, sub_eq_add_neg]

/-- The sum of two dots factors behind a map if it does on the rows that fit. -/
theorem exists_rowDot_add_eq_comp {n : ℕ} (i : ℕ) {X X' : RowCategory w N n} (η : X ⟶ X')
    (h : ∀ h : PLift (n < N), ∃ g, (placeTheta w h.down i - placeTheta w h.down (i + 1)).app (X h) =
      η h ≫ g) :
    ∃ g : X' ⟶ (rowShift w N n).obj X,
      (rowDot w N n i).app X + (rowDot w N n (i + 1)).app X = η ≫ g := by
  choose g hg using h
  refine ⟨fun h' => ((-1 : ℤ) ^ i) • g h', funext fun h' => ?_⟩
  show _ = η h' ≫ (((-1 : ℤ) ^ i) • g h')
  rw [rowDot_add_apply, hg h', Preadditive.comp_zsmul]

/-- The sum of two dots factors in front of a map if it does on the rows that fit. -/
theorem exists_rowDot_add_eq_map {n : ℕ} (i : ℕ) {X X' : RowCategory w N n} (η : X ⟶ X')
    (h : ∀ h : PLift (n < N), ∃ g,
      (placeTheta w h.down i - placeTheta w h.down (i + 1)).app (X' h) =
        g ≫ (rowDotShift w N n h).map (η h)) :
    ∃ g : X' ⟶ (rowShift w N n).obj X,
      (rowDot w N n i).app X' + (rowDot w N n (i + 1)).app X' = g ≫ (rowShift w N n).map η := by
  choose g hg using h
  refine ⟨fun h' => ((-1 : ℤ) ^ i) • g h', funext fun h' => ?_⟩
  show _ = (((-1 : ℤ) ^ i) • g h') ≫ (rowDotShift w N n h').map (η h')
  rw [rowDot_add_apply, hg h', Preadditive.zsmul_comp]

/-- The sum of additive functors to modules is additive on maps. -/
theorem ofHom_lmap_map_add {C : Type*} [Category* C] [Preadditive C] {I : Type}
    [DecidableEq I] (F : I → C ⥤ ModuleCat.{0} ℂ) (hF : ∀ i, (F i).Additive) {X Y : C}
    (f g : X ⟶ Y) :
    ModuleCat.ofHom (DirectSum.lmap fun i => ((F i).map (f + g)).hom) =
      ModuleCat.ofHom (DirectSum.lmap fun i => ((F i).map f).hom) +
        ModuleCat.ofHom (DirectSum.lmap fun i => ((F i).map g).hom) := by
  refine ModuleCat.hom_ext (DirectSum.linearMap_ext ℂ fun p => LinearMap.ext fun v => ?_)
  have := hF p
  simp [Functor.map_add]

/-- The total cohomology at the point is additive. -/
instance totalValue_additive : (totalValue w N).Additive where
  map_add {_ _ f g} :=
    ofHom_lmap_map_add (fun p : ℤ × ℤ => pointPiece w N p.1 p.2) (fun _ => inferInstance) f g

/-- The values of the words of layers are additive. -/
instance layerFunctors_along_additive (hN : 0 < N) : ∀ (B : List LayerStep) (n : ℕ),
    ((layerFunctors w hN).along B n).Additive
  | [], 0 => ⟨fun {_ _ f g} => (totalValue w N).map_add (f := f ⟨hN⟩) (g := g ⟨hN⟩)⟩
  | [], _ + 1 => ⟨fun {_ _ _ _} => ModuleCat.hom_ext (LinearMap.ext fun _ =>
      Subsingleton.elim (α := PUnit) _ _)⟩
  | s :: B, n => by
    have := layerFunctors_along_additive hN B (afterLayer s n)
    exact inferInstanceAs (layerStepFunctor w N s n ⋙ (layerFunctors w hN).along B _).Additive

variable {m i : ℕ}

variable (w) in
/-- A resolved layer at a crossing acts on a row that fits by the transform of its kernel. -/
def crossingStepEvalIso (hi : i < m + 1) (b e : Bool) (hm : m + 2 < N) :
    layerStepFunctor w N (.inr ((b, e), i)) (m + 2) ⋙ rowEval w N (m + 2) hm ≅
      rowEval w N (m + 2) hm ⋙
        (selfTransform hm.le 2 w).obj (resolutionKernel w hm.le b e ⟨i, hi⟩) :=
  layerStepEvalIso w N (.inr ((b, e), i)) hm hm ≪≫
    Functor.isoWhiskerLeft _ (eqToIso (congrArg
      (fun K => (selfTransform hm.le 2 w).obj K)
      (layerKernel_resolution w b e (Nat.le_of_lt_succ hi) hm.le)))

variable (hN : 0 < N) (hi : i < m + 1) {B : List LayerStep}
  {Y : RowCategory w N (m + 2)}

/-- **An edge out of the vertical resolution is large**: it kills only what the sum of the two dots
above the crossing kills. -/
theorem ker_crossingEdge_le
    {η : (layerStepFunctor w N (.inr ((false, false), i)) (m + 2)).obj Y ⟶
      (layerStepFunctor w N (.inr ((true, true), i)) (m + 2)).obj Y}
    {δ : ∀ hm : m + 2 < N, resolutionKernel w hm.le false false ⟨i, hi⟩ ⟶
      resolutionKernel w hm.le true true ⟨i, hi⟩}
    (hη : ∀ hm : m + 2 < N, η ⟨hm⟩ = (crossingStepEvalIso w hi false false hm).hom.app Y ≫
      ((selfTransform hm.le 2 w).map (δ hm)).app (Y ⟨hm⟩) ≫
        (crossingStepEvalIso w hi true true hm).inv.app Y)
    {K : ∀ hm : m + 2 < N, DerivedCategory (crossingProduct hm.le 2 w).Modules}
    {q : ∀ hm, K hm ⟶ resolutionKernel w hm.le false false ⟨i, hi⟩}
    {p : ∀ hm, resolutionKernel w hm.le true true ⟨i, hi⟩ ⟶ (K hm)⟦(1 : ℤ)⟧}
    (hT : ∀ hm, Triangle.mk (q hm) (δ hm) (p hm) ∈ distTriang _)
    (hK : ∀ hm, TransformsDot hm.le 2 w (K hm) (placeTheta w hm i) (placeTheta w hm (i + 1))
        (Y ⟨hm⟩) ∧ TransformsDot hm.le 2 w (K hm) (placeTheta w hm (i + 1)) (placeTheta w hm i)
        (Y ⟨hm⟩))
    (hA : ∀ (hm : m + 2 < N) (a : ℕ), TransformsDot hm.le 2 w
      (resolutionKernel w hm.le false false ⟨i, hi⟩) (placeTheta w hm a) (placeTheta w hm a)
      (Y ⟨hm⟩)) :
    LinearMap.ker (((layerFunctors w hN).along B (m + 2)).map η).hom ≤
      LinearMap.ker
        ((layerFunctors w hN).dotEnd (.inr ((false, false), i) :: B) Y (B.length, i) +
          (layerFunctors w hN).dotEnd (.inr ((false, false), i) :: B) Y (B.length, i + 1)) := by
  obtain ⟨g, hg⟩ := exists_rowDot_add_eq_comp i η fun h =>
    exists_app_eq_comp_of_iso _ ((crossingStepEvalIso w hi false false h.down).app Y)
      ((crossingStepEvalIso w hi true true h.down).app Y) (hη h.down)
      (exists_app_eq_map_comp (hT h.down) (hK h.down).1 (hK h.down).2 (hA h.down i)
        (hA h.down (i + 1)))
  rw [StepFunctors.dotEnd_cons _ B Y le_rfl, StepFunctors.dotEnd_cons _ B Y le_rfl]
  exact StepFunctors.ker_map_le_ker_dotEnd_add (F := layerFunctors w hN) B hg

/-- **An edge into the vertical resolution is large**: it reaches all that the sum of the two dots
above the crossing reaches. -/
theorem range_crossingEdge_le
    {η : (layerStepFunctor w N (.inr ((true, false), i)) (m + 2)).obj Y ⟶
      (layerStepFunctor w N (.inr ((false, true), i)) (m + 2)).obj Y}
    {δ : ∀ hm : m + 2 < N, resolutionKernel w hm.le true false ⟨i, hi⟩ ⟶
      resolutionKernel w hm.le false true ⟨i, hi⟩}
    (hη : ∀ hm : m + 2 < N, η ⟨hm⟩ = (crossingStepEvalIso w hi true false hm).hom.app Y ≫
      ((selfTransform hm.le 2 w).map (δ hm)).app (Y ⟨hm⟩) ≫
        (crossingStepEvalIso w hi false true hm).inv.app Y)
    {K : ∀ hm : m + 2 < N, DerivedCategory (crossingProduct hm.le 2 w).Modules}
    {j : ∀ hm, resolutionKernel w hm.le false true ⟨i, hi⟩ ⟶ K hm}
    {p : ∀ hm, K hm ⟶ (resolutionKernel w hm.le true false ⟨i, hi⟩)⟦(1 : ℤ)⟧}
    (hT : ∀ hm, Triangle.mk (δ hm) (j hm) (p hm) ∈ distTriang _)
    (hK : ∀ hm, TransformsDot hm.le 2 w (K hm) (placeTheta w hm i) (placeTheta w hm (i + 1))
        (Y ⟨hm⟩) ∧ TransformsDot hm.le 2 w (K hm) (placeTheta w hm (i + 1)) (placeTheta w hm i)
        (Y ⟨hm⟩))
    (hB : ∀ (hm : m + 2 < N) (a : ℕ), TransformsDot hm.le 2 w
      (resolutionKernel w hm.le false true ⟨i, hi⟩) (placeTheta w hm a) (placeTheta w hm a)
      (Y ⟨hm⟩)) :
    LinearMap.range
        ((layerFunctors w hN).dotEnd (.inr ((false, true), i) :: B) Y (B.length, i) +
          (layerFunctors w hN).dotEnd (.inr ((false, true), i) :: B) Y (B.length, i + 1)) ≤
      LinearMap.range (((layerFunctors w hN).along B (m + 2)).map η).hom := by
  obtain ⟨g, hg⟩ := exists_rowDot_add_eq_map i η fun h =>
    exists_app_eq_map_of_iso _ ((crossingStepEvalIso w hi true false h.down).app Y)
      ((crossingStepEvalIso w hi false true h.down).app Y) (hη h.down)
      (exists_app_eq_comp_map (hT h.down) (hK h.down).1 (hK h.down).2 (hB h.down i)
        (hB h.down (i + 1)))
  rw [StepFunctors.dotEnd_cons _ B Y le_rfl, StepFunctors.dotEnd_cons _ B Y le_rfl]
  exact StepFunctors.range_dotEnd_add_le_range_map (F := layerFunctors w hN) B hg

end CautisKamnitzer

end
