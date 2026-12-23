import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.Lemmas.HigherCat.WitnessEdges

/-!
# Simplices with given vertices in the homotopy bicategory of the cells

The simplices of the first direction with given vertices are pinned simplices of the cells of
degree one. So composition witnesses with named sides are composites in the homotopy bicategory,
naturally, and two bracketings which are faces of one tetrahedron differ by the associator.

## Main definitions and results

* `CobordismLurie.DualizablePart.vertexPins`
* `CobordismLurie.DualizablePart.witnessIso`, with `witnessIso_natural`
* `CobordismLurie.DualizablePart.witnessIso_associator`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable

noncomputable section

namespace CobordismLurie.DualizablePart

section Triangle

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}
  {f : MarkedArr h a b} {g : MarkedArr h b c} {l : MarkedArr h a c}

/-- Faces of names are names. -/
theorem face_eqToHom {m l : ℕ} (θ : ⦋l⦌ ⟶ ⦋m⦌) {x y : levelPoint W m} (e : x = y)
    {x' y' : levelPoint W l} (hx : levelMap θ x = x') (hy : levelMap θ y = y') (e' : x' = y') :
    h.isPinned.face θ hx hy (eqToHom (congrArg HoPoint.mk e)) =
      eqToHom (congrArg HoPoint.mk e') := by
  subst e hx hy
  exact h.isPinned.face_id θ rfl

/-- Pasting names of the short sides of one triangle gives the name of its long side. -/
theorem paste_eqToHom {N M : ℕ} {ω : levelPoint W N} {ω' : levelPoint W M}
    {i j k : Fin (N + 1)} {i' j' k' : Fin (M + 1)} {hij : i ≤ j} {hjk : j ≤ k} {hij' : i' ≤ j'}
    {hjk' : j' ≤ k'} (ht : triangleOf W ω i j k = triangleOf W ω' i' j' k')
    (e₁ : edgeOf W ω i j = edgeOf W ω' i' j') (e₂ : edgeOf W ω j k = edgeOf W ω' j' k')
    (e₃ : edgeOf W ω i k = edgeOf W ω' i' k') :
    paste h.isPinned hij hjk hij' hjk' (eqToHom (congrArg HoPoint.mk e₁))
        (eqToHom (congrArg HoPoint.mk e₂)) = eqToHom (congrArg HoPoint.mk e₃) := by
  rw [paste_eq_face h.isPinned (eqToHom (congrArg HoPoint.mk ht))] <;>
    exact face_eqToHom (h := h) _ ht _ _ (by assumption)

/-- The comparison given by a triangle, read in any simplex with that triangle. -/
theorem bracket_comp_triangleIso {N : ℕ} {ω : levelPoint W N} {t : levelPoint W 2}
    {i j k : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k)
    (ht : triangleOf W ω i j k = triangleOf W t 0 1 2) (e₁ : edgeOf W t 0 1 = f.edge)
    (e₂ : edgeOf W t 1 2 = g.edge) (e₃ : edgeOf W t 0 2 = l.edge)
    (a₁ : edgeOf W ω i j = f.edge) (a₂ : edgeOf W ω j k = g.edge)
    (a₃ : edgeOf W ω i k = l.edge) :
    bracket hij hjk (eqToHom (congrArg HoPoint.mk a₁)) (eqToHom (congrArg HoPoint.mk a₂)) ≫
        (show (compArr f g).point ⟶ l.point from (triangleIso e₁ e₂ e₃).hom) =
      eqToHom (congrArg HoPoint.mk a₃) := by
  have key : bracket hij hjk (eqToHom (congrArg HoPoint.mk a₁))
      (eqToHom (congrArg HoPoint.mk a₂)) =
      eqToHom (congrArg HoPoint.mk (a₃.trans e₃.symm)) ≫ triangleBracket e₁ e₂ := by
    rw [← paste_eqToHom (h := h) (hij := hij) (hjk := hjk) (hij' := (by decide : (0 : Fin 3) ≤ 1))
      (hjk' := (by decide : (1 : Fin 3) ≤ 2)) ht (a₁.trans e₁.symm) (a₂.trans e₂.symm)
      (a₃.trans e₃.symm)]
    refine Eq.trans ?_ (paste_bracket _ _ _ _).symm
    exact congrArg₂ (bracket hij hjk) (eqToHom_trans _ _).symm (eqToHom_trans _ _).symm
  rw [key, Category.assoc]
  change _ ≫ triangleBracket e₁ e₂ ≫ inv (triangleBracket e₁ e₂) ≫ _ = _
  rw [IsIso.hom_inv_id_assoc]
  exact eqToHom_trans _ (congrArg HoPoint.mk e₃)

end Triangle

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2))

/-- Objects as a family of marks, constant in the second direction. -/
def vertexMark {m : ℕ} (a : Fin (m + 1) → X.Obj) :
    (Functor.const SimplexCategoryᵒᵖ).obj Δ[0] ⟶ marksRow (X.cells 1) (op ⦋m⦌) :=
  (Functor.const _).map
    (SSet.const (X := Δ[0]) (Y := discrete.obj (Fin (m + 1) → levelPoint (X.cells 1) 0))
      fun i => objMark X (a i))

/-- Levels of objects as the vertices of a simplex of the cells. -/
def vertexInv (m : ℕ) :
    (onePlace n).op ⋙ nestedPower m (X.curry.obj (op ⦋0⦌)) ⟶
      (vertexRows ((X.cells 1) _⦋0⦌)).obj (op ⦋m⦌) where
  app b := vertexPower.lift (op ⦋m⦌) fun v : Fin (m + 1) =>
    (nestedPower.proj m v).app ((onePlace n).op.obj b) ≫ (placeInv X (op ⦋0⦌)).app b
  naturality _ _ β := vertexPower.hom_ext fun v : Fin (m + 1) =>
    (Functor.whiskerLeft (onePlace n).op (nestedPower.proj m v) ≫
      placeInv X (op ⦋0⦌)).naturality β

/-- The vertices of the levels of simplices, as vertices of the cells. -/
theorem vertices_comp_vertexInv (m : ℕ) :
    Functor.whiskerLeft (onePlace n).op (X.vertices m) ≫ vertexInv X m =
      placeInv X (op ⦋m⦌) ≫ (vertexLeg (X.cells 1)).app (op ⦋m⦌) :=
  NatTrans.ext (funext fun b => vertexPower.hom_ext fun v : Fin (m + 1) =>
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (placeInv X (op ⦋0⦌)).app b)
      (congrArg (fun t => t.app ((onePlace n).op.obj b))
        (nestedPower.lift_proj m (fun i => X.curry.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op)
          v)))).trans
      (congrArg (fun t => t.app b) (curryMap_comp_placeInv X (SimplexCategory.const ⦋0⦌ ⦋m⦌ v).op)))

/-- The degenerate levels of objects, as marks. -/
theorem vertexPoint_comp_vertexInv {m : ℕ} (a : Fin (m + 1) → X.Obj) :
    Functor.whiskerLeft (onePlace n).op (X.vertexPoint a) ≫ vertexInv X m =
      vertexMark X a ≫ (markLeg (X.cells 1)).app (op ⦋m⦌) :=
  NatTrans.ext (funext fun b => vertexPower.hom_ext fun v : Fin (m + 1) =>
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (placeInv X (op ⦋0⦌)).app b)
      (congrArg (fun t => t.app ((onePlace n).op.obj b))
        (nestedPower.lift_proj m (fun i => X.objPoint (a i)) v)))).trans
      ((objPoint_comp_placeInv X (a v) b).trans (SSet.const_comp _ _).symm))

/-- **The simplices with given vertices as pinned simplices.** -/
def vertexPins {m : ℕ} (a : Fin (m + 1) → X.Obj) :
    (X.vertexFibre a).zeroSlice ⟶ (pinned (X.cells 1)).obj (op ⦋m⦌) :=
  hoPullbackFunctor.map
    (f := Functor.whiskerLeft (onePlace n).op (X.vertices m))
    (g := Functor.whiskerLeft (onePlace n).op (X.vertexPoint a))
    (placeInv X (op ⦋m⦌)) (vertexMark X a) (vertexInv X m) (vertices_comp_vertexInv X m)
    (vertexPoint_comp_vertexInv X a)

/-- The pinned simplex of a simplex with given vertices. -/
def pinnedSimplex {m : ℕ} (a : Fin (m + 1) → X.Obj) (T : (X.vertexFibre a).Obj) :
    levelPoint (pinned (X.cells 1)) m :=
  ((vertexPins X a).app (op ⦋0⦌)).app (op ⦋0⦌) ((X.vertexFibre a).objZero T)

/-- The arrows are the simplices with two vertices. -/
theorem vertexPins_pair (x y : X.Obj) : vertexPins X ![x, y] = pairPins X x y := by
  unfold vertexPins pairPins
  refine hoPullbackFunctor.map_congr _ _ rfl ?_ ?_
  · exact congrArg (Functor.const SimplexCategoryᵒᵖ).map
      (congrArg SSet.const (funext fun v : Fin 2 => by fin_cases v <;> rfl))
  · exact NatTrans.ext (funext fun b => vertexPower.hom_ext fun v : Fin 2 => by
      fin_cases v <;> rfl)

/-- The witnesses are the simplices with three vertices. -/
theorem vertexPins_triple (x y z : X.Obj) : vertexPins X ![x, y, z] = triplePins X x y z := by
  unfold vertexPins triplePins
  refine hoPullbackFunctor.map_congr _ _ rfl ?_ ?_
  · exact congrArg (Functor.const SimplexCategoryᵒᵖ).map
      (congrArg SSet.const (funext fun v : Fin 3 => by fin_cases v <;> rfl))
  · exact NatTrans.ext (funext fun b => vertexPower.hom_ext fun v : Fin 3 => by
      fin_cases v <;> rfl)

/-- Maps of vertices act on pinned simplices as operators. -/
theorem vertexFibreMap_comp_vertexPins {l m : ℕ} (θ : ⦋l⦌ ⟶ ⦋m⦌) {a : Fin (m + 1) → X.Obj}
    {a' : Fin (l + 1) → X.Obj} (h : ∀ i, a' i = a (θ.toOrderHom i)) (b : SimplexCategoryᵒᵖ) :
    (X.vertexFibreMap θ h).app ((onePlace n).op.obj b) ≫ (vertexPins X a').app b =
      (vertexPins X a).app b ≫ ((pinned (X.cells 1)).map θ.op).app b := by
  have key : (markLeg (X.cells 1)).app (op ⦋m⦌) ≫ (vertexRows ((X.cells 1) _⦋0⦌)).map θ.op =
      (vertexRows (discreteSpace (levelPoint (X.cells 1) 0))).map θ.op ≫
        (markLeg (X.cells 1)).app (op ⦋l⦌) := ((markLeg (X.cells 1)).naturality θ.op).symm
  refine (hoPullback.map_comp (f := (X.vertices m).app ((onePlace n).op.obj b))
    (g := (X.vertexPoint a).app ((onePlace n).op.obj b))
    (f' := (X.vertices l).app ((onePlace n).op.obj b))
    (g' := (X.vertexPoint a').app ((onePlace n).op.obj b))
    (f'' := ((vertexLeg (X.cells 1)).app (op ⦋l⦌)).app b)
    (g'' := ((markLeg (X.cells 1)).app (op ⦋l⦌)).app b) _ _ _
    (congrArg (fun t => t.app ((onePlace n).op.obj b)) (X.vertices_comp_lift θ))
    (congrArg (fun t => t.app ((onePlace n).op.obj b)) (X.vertexPoint_comp_lift θ h)) _ _ _
    (congrArg (fun t => t.app b) (vertices_comp_vertexInv X l))
    (congrArg (fun t => t.app b) (vertexPoint_comp_vertexInv X a'))).trans (Eq.trans ?_
    (hoPullback.map_comp (f := (X.vertices m).app ((onePlace n).op.obj b))
      (g := (X.vertexPoint a).app ((onePlace n).op.obj b))
      (f' := ((vertexLeg (X.cells 1)).app (op ⦋m⦌)).app b)
      (g' := ((markLeg (X.cells 1)).app (op ⦋m⦌)).app b)
      (f'' := ((vertexLeg (X.cells 1)).app (op ⦋l⦌)).app b)
      (g'' := ((markLeg (X.cells 1)).app (op ⦋l⦌)).app b) _ _ _
      (congrArg (fun t => t.app b) (vertices_comp_vertexInv X m))
      (congrArg (fun t => t.app b) (vertexPoint_comp_vertexInv X a))
      (((X.cells 1).map θ.op).app b)
      (((vertexRows (discreteSpace (levelPoint (X.cells 1) 0))).map θ.op).app b)
      (((vertexRows ((X.cells 1) _⦋0⦌)).map θ.op).app b)
      (congrArg (fun t => t.app b) ((vertexLeg (X.cells 1)).naturality θ.op).symm)
      (congrArg (fun t => t.app b) key)).symm)
  refine hoPullback.map_congr _ _ ?_ ?_ ?_
  · exact congrArg (fun t => t.app b) (curryMap_comp_placeInv X θ.op)
  · refine (Category.id_comp ((vertexMark X a').app b)).trans ?_
    refine Eq.trans ?_ (SSet.const_comp (fun i => objMark X (a i))
      (((vertexRows (discreteSpace (levelPoint (X.cells 1) 0))).map θ.op).app b)).symm
    exact congrArg SSet.const (funext fun i => congrArg (objMark X) (h i))
  · refine vertexPower.hom_ext fun v : Fin (l + 1) => ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (placeInv X (op ⦋0⦌)).app b)
      (congrArg (fun t => t.app ((onePlace n).op.obj b))
        (nestedPower.lift_proj l (fun i => nestedPower.proj (Z := X.curry.obj (op ⦋0⦌)) m
          (θ.toOrderHom i)) v)))

/-- A map of vertices sends the pinned simplex to its face. -/
theorem pinnedSimplex_vertexFibreMap {l m : ℕ} (θ : ⦋l⦌ ⟶ ⦋m⦌) {a : Fin (m + 1) → X.Obj}
    {a' : Fin (l + 1) → X.Obj} (h : ∀ i, a' i = a (θ.toOrderHom i)) (T : (X.vertexFibre a).Obj) :
    pinnedSimplex X a' (objMap (X.vertexFibreMap θ h) T) =
      levelMap θ (pinnedSimplex X a T) := by
  refine (congrArg (fun q => ((vertexPins X a').app (op ⦋0⦌)).app (op ⦋0⦌) q)
    (objZero_objMap (X.vertexFibreMap θ h) T)).trans ?_
  exact congrArg (fun g => g.app (op ⦋0⦌) ((X.vertexFibre a).objZero T))
    (vertexFibreMap_comp_vertexPins X θ h (op ⦋0⦌))

/-- A square with two invertible sides, read backwards. -/
theorem comp_inv_eq_inv_comp {C : Type*} [Category* C] {p q p' q' : C} {φ : p ⟶ q}
    {e : p ≅ p'} {e' : q ≅ q'} {ψ : p' ⟶ q'} (h : φ ≫ e'.hom = e.hom ≫ ψ) :
    ψ ≫ e'.inv = e.inv ≫ φ := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Images of a commuting square commute. -/
theorem map_square {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {p q r s : C}
    {f : p ⟶ q} {g : q ⟶ s} {f' : p ⟶ r} {g' : r ⟶ s} (h : f ≫ g = f' ≫ g') :
    F.map f ≫ F.map g = F.map f' ≫ F.map g' := by
  rw [← F.map_comp, h, F.map_comp]

/-- Three commuting squares in a row. -/
theorem comp_three_squares {C : Type*} [Category* C] {a b c d a' b' c' d' : C} {φ : a ⟶ a'}
    {e : a ⟶ b} {e' : a' ⟶ b'} {ψ : b ⟶ b'} {f : b ⟶ c} {f' : b' ⟶ c'} {χ : c ⟶ c'} {g : c ⟶ d}
    {g' : c' ⟶ d'} {ω : d ⟶ d'} (h₁ : φ ≫ e' = e ≫ ψ) (h₂ : ψ ≫ f' = f ≫ χ)
    (h₃ : χ ≫ g' = g ≫ ω) : φ ≫ e' ≫ f' ≫ g' = (e ≫ f ≫ g) ≫ ω := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp only [Category.assoc]

variable {X} (hX : IsCompleteNFoldSegal X)

/-- The composite of two cells along an object, with both arrows named. -/
def horIso {x y z : X.Obj} {f f' : MarkedArr (isMarked_cells hX) (pt hX x) (pt hX y)}
    {g g' : MarkedArr (isMarked_cells hX) (pt hX y) (pt hX z)} (φ : f ≅ f') (ψ : g ≅ g') :
    compArr f g ≅ compArr f' g' where
  hom := horHom hX φ.hom ψ.hom
  inv := horHom hX φ.inv ψ.inv
  hom_inv_id := (horCell_comp _ _ _ _).trans
    ((congrArg₂ horCell φ.hom_inv_id ψ.hom_inv_id).trans (horCell_id _ _))
  inv_hom_id := (horCell_comp _ _ _ _).trans
    ((congrArg₂ horCell φ.inv_hom_id ψ.inv_hom_id).trans (horCell_id _ _))

/-- The associator of three arrows. -/
abbrev assocArr {x y z w : X.Obj} (f : MarkedArr (isMarked_cells hX) (pt hX x) (pt hX y))
    (g : MarkedArr (isMarked_cells hX) (pt hX y) (pt hX z))
    (k : MarkedArr (isMarked_cells hX) (pt hX z) (pt hX w)) :
    compArr (compArr f g) k ≅ compArr f (compArr g k) :=
  isoOfCell (assocIso f g k)

section Witness

variable {x y z : X.Obj}

/-- The composite of two identities along an object is the identity. -/
theorem horHom_id (f : MarkedArr (isMarked_cells hX) (pt hX x) (pt hX y))
    (g : MarkedArr (isMarked_cells hX) (pt hX y) (pt hX z)) :
    horHom hX (𝟙 f) (𝟙 g) = 𝟙 (compArr f g) :=
  horCell_id f g

/-- Composites of cells along an object compose. -/
theorem horHom_comp {f f' f'' : MarkedArr (isMarked_cells hX) (pt hX x) (pt hX y)}
    {g g' g'' : MarkedArr (isMarked_cells hX) (pt hX y) (pt hX z)} (φ : f ⟶ f') (φ' : f' ⟶ f'')
    (ψ : g ⟶ g') (ψ' : g' ⟶ g'') :
    horHom hX φ ψ ≫ horHom hX φ' ψ' = horHom hX (φ ≫ φ') (ψ ≫ ψ') :=
  horCell_comp _ _ _ _

/-- A witness with named sides exhibits the composite of the named arrows. -/
def witnessIso (t : (X.compSpace x y z).Obj) {f : (X.homSpace x y).Obj}
    {g : (X.homSpace y z).Obj} {l : (X.homSpace x z).Obj}
    (e₁ : hoCat.mk (objMap (X.compFirst x y z) t) ≅ hoCat.mk f)
    (e₂ : hoCat.mk (objMap (X.compSecond x y z) t) ≅ hoCat.mk g)
    (e₃ : hoCat.mk (objMap (X.compComposite x y z) t) ≅ hoCat.mk l) :
    compArr ((arrFunctor hX x y).obj (hoCat.mk f)) ((arrFunctor hX y z).obj (hoCat.mk g)) ≅
      (arrFunctor hX x z).obj (hoCat.mk l) :=
  (horIso hX ((arrFunctor hX x y).mapIso e₁) ((arrFunctor hX y z).mapIso e₂)).symm ≪≫
    compIso hX t ≪≫ (arrFunctor hX x z).mapIso e₃

/-- The comparison of a witness with named sides. -/
theorem witnessIso_hom (t : (X.compSpace x y z).Obj) {f : (X.homSpace x y).Obj}
    {g : (X.homSpace y z).Obj} {l : (X.homSpace x z).Obj}
    (e₁ : hoCat.mk (objMap (X.compFirst x y z) t) ≅ hoCat.mk f)
    (e₂ : hoCat.mk (objMap (X.compSecond x y z) t) ≅ hoCat.mk g)
    (e₃ : hoCat.mk (objMap (X.compComposite x y z) t) ≅ hoCat.mk l) :
    (witnessIso hX t e₁ e₂ e₃).hom =
      horHom hX ((arrFunctor hX x y).map e₁.inv) ((arrFunctor hX y z).map e₂.inv) ≫
        (compIso hX t).hom ≫ (arrFunctor hX x z).map e₃.hom :=
  rfl

/-- Arrows of witnesses compatible with arrows of the named sides give commuting squares. -/
theorem witnessIso_natural {t t' : (X.compSpace x y z).Obj} {f f' : (X.homSpace x y).Obj}
    {g g' : (X.homSpace y z).Obj} {l l' : (X.homSpace x z).Obj}
    {e₁ : hoCat.mk (objMap (X.compFirst x y z) t) ≅ hoCat.mk f}
    {e₂ : hoCat.mk (objMap (X.compSecond x y z) t) ≅ hoCat.mk g}
    {e₃ : hoCat.mk (objMap (X.compComposite x y z) t) ≅ hoCat.mk l}
    {e₁' : hoCat.mk (objMap (X.compFirst x y z) t') ≅ hoCat.mk f'}
    {e₂' : hoCat.mk (objMap (X.compSecond x y z) t') ≅ hoCat.mk g'}
    {e₃' : hoCat.mk (objMap (X.compComposite x y z) t') ≅ hoCat.mk l'}
    {a : hoCat.mk f ⟶ hoCat.mk f'} {b : hoCat.mk g ⟶ hoCat.mk g'}
    {c : hoCat.mk l ⟶ hoCat.mk l'} (u : hoCat.mk t ⟶ hoCat.mk t')
    (h₁ : (hoCat.map (X.compFirst x y z)).map u ≫ e₁'.hom = e₁.hom ≫ a)
    (h₂ : (hoCat.map (X.compSecond x y z)).map u ≫ e₂'.hom = e₂.hom ≫ b)
    (h₃ : (hoCat.map (X.compComposite x y z)).map u ≫ e₃'.hom = e₃.hom ≫ c) :
    horHom hX ((arrFunctor hX x y).map a) ((arrFunctor hX y z).map b) ≫
        (witnessIso hX t' e₁' e₂' e₃').hom =
      (witnessIso hX t e₁ e₂ e₃).hom ≫ (arrFunctor hX x z).map c := by
  have sq₁ := map_square (arrFunctor hX x y) (comp_inv_eq_inv_comp h₁)
  have sq₂ := map_square (arrFunctor hX y z) (comp_inv_eq_inv_comp h₂)
  have sq : horHom hX ((arrFunctor hX x y).map a) ((arrFunctor hX y z).map b) ≫
      horHom hX ((arrFunctor hX x y).map e₁'.inv) ((arrFunctor hX y z).map e₂'.inv) =
      horHom hX ((arrFunctor hX x y).map e₁.inv) ((arrFunctor hX y z).map e₂.inv) ≫
        horHom hX ((arrFunctor hX x y).map ((hoCat.map (X.compFirst x y z)).map u))
          ((arrFunctor hX y z).map ((hoCat.map (X.compSecond x y z)).map u)) := by
    refine (horHom_comp hX _ _ _ _).trans ?_
    refine Eq.trans ?_ (horHom_comp hX _ _ _ _).symm
    exact congrArg₂ (horHom hX) sq₁ sq₂
  have sq₃ := map_square (arrFunctor hX x z) h₃
  have sq₂' := compIso_natural hX u
  rw [witnessIso_hom, witnessIso_hom]
  exact comp_three_squares sq sq₂' sq₃

/-- Arrows out of a witness whose sides are named by equalities. -/
theorem witnessIso_natural_eq {t t' : (X.compSpace x y z).Obj} {f f' : (X.homSpace x y).Obj}
    {g g' : (X.homSpace y z).Obj} {l l' : (X.homSpace x z).Obj}
    (p : objMap (X.compFirst x y z) t = f) (q : objMap (X.compSecond x y z) t = g)
    (r : objMap (X.compComposite x y z) t = l)
    {e₁ : hoCat.mk (objMap (X.compFirst x y z) t') ≅ hoCat.mk f'}
    {e₂ : hoCat.mk (objMap (X.compSecond x y z) t') ≅ hoCat.mk g'}
    {e₃ : hoCat.mk (objMap (X.compComposite x y z) t') ≅ hoCat.mk l'}
    (b : hoCat.mk f ⟶ hoCat.mk f') (c : hoCat.mk g ⟶ hoCat.mk g')
    (d : hoCat.mk l ⟶ hoCat.mk l') (u : hoCat.mk t ⟶ hoCat.mk t')
    (h₁ : (hoCat.map (X.compFirst x y z)).map u ≫ e₁.hom = eqToHom (congrArg hoCat.mk p) ≫ b)
    (h₂ : (hoCat.map (X.compSecond x y z)).map u ≫ e₂.hom = eqToHom (congrArg hoCat.mk q) ≫ c)
    (h₃ : (hoCat.map (X.compComposite x y z)).map u ≫ e₃.hom =
      eqToHom (congrArg hoCat.mk r) ≫ d) :
    horHom hX ((arrFunctor hX x y).map b) ((arrFunctor hX y z).map c) ≫
        (witnessIso hX t' e₁ e₂ e₃).hom =
      (witnessIso hX t (eqToIso (congrArg hoCat.mk p)) (eqToIso (congrArg hoCat.mk q))
        (eqToIso (congrArg hoCat.mk r))).hom ≫ (arrFunctor hX x z).map d := by
  subst p q r
  exact witnessIso_natural hX (e₁ := eqToIso rfl) (e₂ := eqToIso rfl) (e₃ := eqToIso rfl) u
    h₁ h₂ h₃

end Witness

/-- Comparisons of composites related by invertible cells to comparisons of two bracketings that
differ by the associator differ by the associator. -/
theorem assocArr_transport {x y z w : X.Obj}
    {f f' : MarkedArr (isMarked_cells hX) (pt hX x) (pt hX y)}
    {g g' : MarkedArr (isMarked_cells hX) (pt hX y) (pt hX z)}
    {k k' : MarkedArr (isMarked_cells hX) (pt hX z) (pt hX w)}
    {fg fg' : MarkedArr (isMarked_cells hX) (pt hX x) (pt hX z)}
    {gk gk' : MarkedArr (isMarked_cells hX) (pt hX y) (pt hX w)}
    {m l l' : MarkedArr (isMarked_cells hX) (pt hX x) (pt hX w)}
    (A : f ≅ f') (B : g ≅ g') (K : k ≅ k') {FG : fg ⟶ fg'} {GK : gk ⟶ gk'} {L : m ⟶ l}
    {L' : m ⟶ l'} {Θ : l ⟶ l'} (hL : L ≫ Θ = L')
    {i₁₂ : compArr f g ⟶ fg} {j₁₂ : compArr f' g' ⟶ fg'}
    (h₁₂ : horHom hX A.hom B.hom ≫ j₁₂ = i₁₂ ≫ FG)
    {i₀₂ : compArr fg k ⟶ m} {j₀₂ : compArr fg' k' ⟶ l}
    (h₀₂ : horHom hX FG K.hom ≫ j₀₂ = i₀₂ ≫ L)
    {i₂₃ : compArr g k ⟶ gk} {j₂₃ : compArr g' k' ⟶ gk'}
    (h₂₃ : horHom hX B.hom K.hom ≫ j₂₃ = i₂₃ ≫ GK)
    {i₁₃ : compArr f gk ⟶ m} {j₁₃ : compArr f' gk' ⟶ l'}
    (h₁₃ : horHom hX A.hom GK ≫ j₁₃ = i₁₃ ≫ L')
    (base : (assocArr hX f g k).hom ≫ horHom hX (𝟙 f) i₂₃ ≫ i₁₃ =
      horHom hX i₁₂ (𝟙 k) ≫ i₀₂) :
    (assocArr hX f' g' k').hom ≫ horHom hX (𝟙 f') j₂₃ ≫ j₁₃ =
      horHom hX j₁₂ (𝟙 k') ≫ j₀₂ ≫ Θ := by
  refine (cancel_epi (horIso hX (horIso hX A B) K).hom).1 ?_
  change horHom hX (horHom hX A.hom B.hom) K.hom ≫ _ =
    horHom hX (horHom hX A.hom B.hom) K.hom ≫ _
  rw [reassoc_of% (show horHom hX (horHom hX A.hom B.hom) K.hom ≫ (assocArr hX f' g' k').hom =
    (assocArr hX f g k).hom ≫ horHom hX A.hom (horHom hX B.hom K.hom) from
      assocIso_naturality _ _ _)]
  rw [← Category.assoc (horHom hX A.hom (horHom hX B.hom K.hom)), horHom_comp, Category.comp_id,
    h₂₃, ← Category.assoc (horHom hX (horHom hX A.hom B.hom) K.hom), horHom_comp,
    Category.comp_id, h₁₂]
  have e₁ : horHom hX A.hom (i₂₃ ≫ GK) = horHom hX (𝟙 f) i₂₃ ≫ horHom hX A.hom GK := by
    rw [horHom_comp, Category.id_comp]
  have e₂ : horHom hX (i₁₂ ≫ FG) K.hom = horHom hX i₁₂ (𝟙 k) ≫ horHom hX FG K.hom := by
    rw [horHom_comp, Category.id_comp]
  rw [e₁, e₂, Category.assoc, Category.assoc, h₁₃, reassoc_of% h₀₂, hL, reassoc_of% base]

section Face

variable {m : ℕ} (a : Fin (m + 1) → X.Obj) (T : (X.vertexFibre a).Obj)

/-- The edge of a simplex between two vertices, as an arrow. -/
abbrev simplexEdge (i j : Fin (m + 1)) (h : i ≤ j) : (X.homSpace (a i) (a j)).Obj :=
  (X.edgeFunctor a i j h).obj T

/-- The pinned edge of an edge of a simplex is that edge of its pinned simplex. -/
theorem edgeOf_pinnedSimplex (i j : Fin (m + 1)) (h : i ≤ j) :
    edgeOf (pinned (X.cells 1)) (pinnedSimplex X a T) i j =
      ((arrFunctor hX (a i) (a j)).obj (hoCat.mk (simplexEdge a T i j h))).edge := by
  refine Eq.trans ?_ (congrArg (fun g => (g.app (op ⦋0⦌)).app (op ⦋0⦌)
    ((X.homSpace (a i) (a j)).objZero (simplexEdge a T i j h))) (vertexPins_pair X (a i) (a j)))
  refine Eq.trans ?_ (pinnedSimplex_vertexFibreMap X (a := a) (a' := ![a i, a j])
    (SimplexCategory.mkOfLe i j h) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) T).symm
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋m⦌ => levelMap θ (pinnedSimplex X a T)) (by
    ext v; fin_cases v <;> simp [SimplexCategory.mkOfLe, sup_of_le_right h] <;> rfl)

variable {a T} {i j k : Fin (m + 1)} (hij : i ≤ j) (hjk : j ≤ k)

/-- The triangle of a simplex on three vertices, as a witness. -/
abbrev simplexFace (a : Fin (m + 1) → X.Obj) (T : (X.vertexFibre a).Obj) (i j k : Fin (m + 1))
    (hij : i ≤ j) (hjk : j ≤ k) : (X.compSpace (a i) (a j) (a k)).Obj :=
  (X.triangleFunctor a i j k hij hjk).obj T

/-- Its first side. -/
theorem compFirst_simplexFace :
    objMap (X.compFirst (a i) (a j) (a k)) (simplexFace a T i j k hij hjk) =
      simplexEdge a T i j hij :=
  (Functor.congr_obj (X.firstEdge_eq_compFirst (a i) (a j) (a k)) _).symm.trans
    (Functor.congr_obj (X.triangleFunctor_firstEdge a i j k hij hjk) T)

/-- Its second side. -/
theorem compSecond_simplexFace :
    objMap (X.compSecond (a i) (a j) (a k)) (simplexFace a T i j k hij hjk) =
      simplexEdge a T j k hjk :=
  (Functor.congr_obj (X.secondEdge_eq_compSecond (a i) (a j) (a k)) _).symm.trans
    (Functor.congr_obj (X.triangleFunctor_secondEdge a i j k hij hjk) T)

/-- Its long side. -/
theorem compComposite_simplexFace :
    objMap (X.compComposite (a i) (a j) (a k)) (simplexFace a T i j k hij hjk) =
      simplexEdge a T i k (hij.trans hjk) :=
  (Functor.congr_obj (X.longEdge_eq_compComposite (a i) (a j) (a k)) _).symm.trans
    (Functor.congr_obj (X.triangleFunctor_longEdge a i j k hij hjk) T)

variable (a T) in
/-- The comparison given by the face on three vertices. -/
def faceIso (i j k : Fin (m + 1)) (hij : i ≤ j) (hjk : j ≤ k) :
    compArr ((arrFunctor hX (a i) (a j)).obj (hoCat.mk (simplexEdge a T i j hij)))
        ((arrFunctor hX (a j) (a k)).obj (hoCat.mk (simplexEdge a T j k hjk))) ≅
      (arrFunctor hX (a i) (a k)).obj (hoCat.mk (simplexEdge a T i k (hij.trans hjk))) :=
  witnessIso hX (simplexFace a T i j k hij hjk)
    (eqToIso (congrArg hoCat.mk (compFirst_simplexFace hij hjk)))
    (eqToIso (congrArg hoCat.mk (compSecond_simplexFace hij hjk)))
    (eqToIso (congrArg hoCat.mk (compComposite_simplexFace hij hjk)))

/-- The comparison of a witness whose sides are named by equalities, read in a simplex. -/
theorem bracket_comp_witnessIso {N : ℕ} {ω : levelPoint (pinned (X.cells 1)) N}
    {i j k : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k) {x y z : X.Obj}
    (t : (X.compSpace x y z).Obj) {f : (X.homSpace x y).Obj}
    {g : (X.homSpace y z).Obj} {l : (X.homSpace x z).Obj}
    (p : objMap (X.compFirst x y z) t = f) (q : objMap (X.compSecond x y z) t = g)
    (r : objMap (X.compComposite x y z) t = l)
    (ht : triangleOf (pinned (X.cells 1)) ω i j k =
      triangleOf (pinned (X.cells 1)) (witnessTriangle x y z t) 0 1 2)
    (a₁ : edgeOf (pinned (X.cells 1)) ω i j = ((arrFunctor hX x y).obj (hoCat.mk f)).edge)
    (a₂ : edgeOf (pinned (X.cells 1)) ω j k = ((arrFunctor hX y z).obj (hoCat.mk g)).edge)
    (a₃ : edgeOf (pinned (X.cells 1)) ω i k = ((arrFunctor hX x z).obj (hoCat.mk l)).edge) :
    bracket hij hjk (eqToHom (congrArg HoPoint.mk a₁)) (eqToHom (congrArg HoPoint.mk a₂)) ≫
        (show (compArr _ _).point ⟶ MarkedArr.point _ from
          (witnessIso hX t (eqToIso (congrArg hoCat.mk p)) (eqToIso (congrArg hoCat.mk q))
            (eqToIso (congrArg hoCat.mk r))).hom) =
      eqToHom (congrArg HoPoint.mk a₃) := by
  subst p q r
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (bracket_comp_triangleIso hij hjk ht
    (edgeOf_witnessTriangle_first hX t) (edgeOf_witnessTriangle_second hX t)
    (edgeOf_witnessTriangle_composite hX t) a₁ a₂ a₃)
  have e : (witnessIso hX t (eqToIso rfl) (eqToIso rfl) (eqToIso rfl)).hom =
      (compIso hX t).hom := by
    rw [witnessIso_hom]
    simp only [eqToIso_refl, Iso.refl_inv, Iso.refl_hom]
    rw [(arrFunctor hX x y).map_id, (arrFunctor hX y z).map_id, horHom_id,
      (arrFunctor hX x z).map_id, Category.comp_id, Category.id_comp]
  exact e

/-- The face's comparison, read in the pinned simplex. -/
theorem bracket_comp_faceIso :
    bracket hij hjk
        (eqToHom (congrArg HoPoint.mk (edgeOf_pinnedSimplex hX a T i j hij)))
        (eqToHom (congrArg HoPoint.mk (edgeOf_pinnedSimplex hX a T j k hjk))) ≫
        (show (compArr _ _).point ⟶ MarkedArr.point _ from (faceIso hX a T i j k hij hjk).hom) =
      eqToHom (congrArg HoPoint.mk (edgeOf_pinnedSimplex hX a T i k (hij.trans hjk))) := by
  have ht : triangleOf (pinned (X.cells 1)) (pinnedSimplex X a T) i j k =
      triangleOf (pinned (X.cells 1))
        (witnessTriangle _ _ _ (simplexFace a T i j k hij hjk)) 0 1 2 := by
    refine Eq.trans ?_ (triangleOf_witnessTriangle (simplexFace a T i j k hij hjk)).symm
    refine Eq.trans ?_ (congrArg (fun g => (g.app (op ⦋0⦌)).app (op ⦋0⦌)
      ((X.compSpace (a i) (a j) (a k)).objZero (simplexFace a T i j k hij hjk)))
      (vertexPins_triple X (a i) (a j) (a k)))
    refine Eq.trans ?_ (pinnedSimplex_vertexFibreMap X (a := a) (a' := ![a i, a j, a k])
      (SimplexCategory.mkOfLeComp i j k hij hjk) (fun v => by fin_cases v <;> rfl) T).symm
    exact congrArg (fun θ : ⦋2⦌ ⟶ ⦋m⦌ => levelMap θ (pinnedSimplex X a T)) (by
      ext v; fin_cases v <;> simp [SimplexCategory.mkOfLeComp, sup_of_le_right hij,
        sup_of_le_right hjk] <;> rfl)
  exact bracket_comp_witnessIso hX hij hjk (simplexFace a T i j k hij hjk)
    (compFirst_simplexFace hij hjk) (compSecond_simplexFace hij hjk)
    (compComposite_simplexFace hij hjk) ht (edgeOf_pinnedSimplex hX a T i j hij)
    (edgeOf_pinnedSimplex hX a T j k hjk) (edgeOf_pinnedSimplex hX a T i k (hij.trans hjk))

/-- Arrows from a face compatible with names of its edges give commuting squares. -/
theorem faceIso_natural {t : (X.compSpace (a i) (a j) (a k)).Obj}
    {f : (X.homSpace (a i) (a j)).Obj} {g : (X.homSpace (a j) (a k)).Obj}
    {l : (X.homSpace (a i) (a k)).Obj}
    {e₁ : hoCat.mk (objMap (X.compFirst (a i) (a j) (a k)) t) ≅ hoCat.mk f}
    {e₂ : hoCat.mk (objMap (X.compSecond (a i) (a j) (a k)) t) ≅ hoCat.mk g}
    {e₃ : hoCat.mk (objMap (X.compComposite (a i) (a j) (a k)) t) ≅ hoCat.mk l}
    (b : hoCat.mk (simplexEdge a T i j hij) ⟶ hoCat.mk f)
    (c : hoCat.mk (simplexEdge a T j k hjk) ⟶ hoCat.mk g)
    (d : hoCat.mk (simplexEdge a T i k (hij.trans hjk)) ⟶ hoCat.mk l)
    (u : hoCat.mk (simplexFace a T i j k hij hjk) ⟶ hoCat.mk t)
    (h₁ : (hoCat.map (X.compFirst (a i) (a j) (a k))).map u ≫ e₁.hom =
      eqToHom (congrArg hoCat.mk (compFirst_simplexFace hij hjk)) ≫ b)
    (h₂ : (hoCat.map (X.compSecond (a i) (a j) (a k))).map u ≫ e₂.hom =
      eqToHom (congrArg hoCat.mk (compSecond_simplexFace hij hjk)) ≫ c)
    (h₃ : (hoCat.map (X.compComposite (a i) (a j) (a k))).map u ≫ e₃.hom =
      eqToHom (congrArg hoCat.mk (compComposite_simplexFace hij hjk)) ≫ d) :
    horHom hX ((arrFunctor hX (a i) (a j)).map b) ((arrFunctor hX (a j) (a k)).map c) ≫
        (witnessIso hX t e₁ e₂ e₃).hom =
      (faceIso hX a T i j k hij hjk).hom ≫ (arrFunctor hX (a i) (a k)).map d :=
  witnessIso_natural_eq hX (compFirst_simplexFace hij hjk) (compSecond_simplexFace hij hjk)
    (compComposite_simplexFace hij hjk) b c d u h₁ h₂ h₃

end Face

section Tetrahedron

variable {a : Fin 4 → X.Obj} (T : (X.vertexFibre a).Obj)

/-- The two bracketings of the faces of a tetrahedron differ by the associator. -/
theorem faceIso_associator :
    (assocArr hX _ _ _).hom ≫
        horHom hX (𝟙 ((arrFunctor hX (a 0) (a 1)).obj (hoCat.mk
          (simplexEdge a T 0 1 (by decide)))))
          (faceIso hX a T 1 2 3 (by decide) (by decide)).hom ≫
          (faceIso hX a T 0 1 3 (by decide) (by decide)).hom =
      horHom hX (faceIso hX a T 0 1 2 (by decide) (by decide)).hom
          (𝟙 ((arrFunctor hX (a 2) (a 3)).obj (hoCat.mk (simplexEdge a T 2 3 (by decide))))) ≫
        (faceIso hX a T 0 2 3 (by decide) (by decide)).hom := by
  let ω := pinnedSimplex X a T
  let e₀ := eqToHom (congrArg (HoPoint.mk (hZ := (isMarked_cells hX).isPinned.segal 1))
    (edgeOf_pinnedSimplex hX a T 0 1 (by decide)))
  let e₁ := eqToHom (congrArg (HoPoint.mk (hZ := (isMarked_cells hX).isPinned.segal 1))
    (edgeOf_pinnedSimplex hX a T 1 2 (by decide)))
  let e₂ := eqToHom (congrArg (HoPoint.mk (hZ := (isMarked_cells hX).isPinned.segal 1))
    (edgeOf_pinnedSimplex hX a T 2 3 (by decide)))
  have := isIso_bracket (h := isMarked_cells hX) (ω := ω)
    (hij := (of_decide_eq_true rfl : (0 : Fin 4) ≤ 1))
    (hjk := (of_decide_eq_true rfl : (1 : Fin 4) ≤ 2)) e₀ e₁
  have := isIso_bracket (h := isMarked_cells hX) (ω := ω)
    (hij := (of_decide_eq_true rfl : (0 : Fin 4) ≤ 2))
    (hjk := (of_decide_eq_true rfl : (2 : Fin 4) ≤ 3))
    (bracket (of_decide_eq_true rfl) (of_decide_eq_true rfl) e₀ e₁) e₂
  show (assocIso _ _ _).hom ≫ horCell _ _ ≫ _ = horCell _ _ ≫ _
  refine (cancel_epi (bracket (h := isMarked_cells hX) (ω := ω)
    (by decide : (0 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3)
    (bracket (by decide : (0 : Fin 4) ≤ 1) (by decide) e₀ e₁) e₂)).1 ?_
  rw [← Category.assoc, bracket_bracket_associator, ← Category.assoc, bracket_horCell,
    ← Category.assoc, bracket_horCell]
  refine Eq.trans ((congrArg (fun u => bracket _ _ _ u ≫ _)
    (bracket_comp_faceIso hX _ _)).trans ?_) (congrArg (fun u => bracket _ _ u _ ≫ _)
      (bracket_comp_faceIso hX _ _)).symm
  refine ((congrArg (fun u => bracket _ _ u _ ≫ _) (Category.comp_id e₀)).trans
    (bracket_comp_faceIso hX _ _)).trans ?_
  exact ((congrArg (fun u => bracket _ _ _ u ≫ _) (Category.comp_id e₂)).trans
    (bracket_comp_faceIso hX _ _)).symm

/-- **Bracketings by witnesses on the faces of a tetrahedron differ by the associator**, for
names of the edges which agree on common edges and up to `θ` on the long one. -/
theorem witnessIso_associator {f : (X.homSpace (a 0) (a 1)).Obj}
    {g : (X.homSpace (a 1) (a 2)).Obj} {k : (X.homSpace (a 2) (a 3)).Obj}
    {fg : (X.homSpace (a 0) (a 2)).Obj} {gk : (X.homSpace (a 1) (a 3)).Obj}
    {l l' : (X.homSpace (a 0) (a 3)).Obj} (θ : hoCat.mk l ⟶ hoCat.mk l')
    (E₀₁ : hoCat.mk (simplexEdge a T 0 1 (by decide)) ≅ hoCat.mk f)
    (E₁₂ : hoCat.mk (simplexEdge a T 1 2 (by decide)) ≅ hoCat.mk g)
    (E₂₃ : hoCat.mk (simplexEdge a T 2 3 (by decide)) ≅ hoCat.mk k)
    (E₀₂ : hoCat.mk (simplexEdge a T 0 2 (by decide)) ≅ hoCat.mk fg)
    (E₁₃ : hoCat.mk (simplexEdge a T 1 3 (by decide)) ≅ hoCat.mk gk)
    (E₀₃ : hoCat.mk (simplexEdge a T 0 3 (by decide)) ≅ hoCat.mk l)
    (E₀₃' : hoCat.mk (simplexEdge a T 0 3 (by decide)) ≅ hoCat.mk l')
    (hθ : E₀₃.hom ≫ θ = E₀₃'.hom)
    {p q p' q'} {p₁ p₂ p₃ q₁ q₂ q₃ p₁' p₂' p₃' q₁' q₂' q₃'}
    (up : hoCat.mk (simplexFace a T 0 1 2 (by decide) (by decide)) ⟶ hoCat.mk p)
    (hp₁ : (hoCat.map (X.compFirst (a 0) (a 1) (a 2))).map up ≫ Iso.hom p₁ =
      eqToHom (congrArg hoCat.mk (compFirst_simplexFace _ _)) ≫ E₀₁.hom)
    (hp₂ : (hoCat.map (X.compSecond (a 0) (a 1) (a 2))).map up ≫ Iso.hom p₂ =
      eqToHom (congrArg hoCat.mk (compSecond_simplexFace _ _)) ≫ E₁₂.hom)
    (hp₃ : (hoCat.map (X.compComposite (a 0) (a 1) (a 2))).map up ≫ Iso.hom p₃ =
      eqToHom (congrArg hoCat.mk (compComposite_simplexFace _ _)) ≫ E₀₂.hom)
    (uq : hoCat.mk (simplexFace a T 0 2 3 (by decide) (by decide)) ⟶ hoCat.mk q)
    (hq₁ : (hoCat.map (X.compFirst (a 0) (a 2) (a 3))).map uq ≫ Iso.hom q₁ =
      eqToHom (congrArg hoCat.mk (compFirst_simplexFace _ _)) ≫ E₀₂.hom)
    (hq₂ : (hoCat.map (X.compSecond (a 0) (a 2) (a 3))).map uq ≫ Iso.hom q₂ =
      eqToHom (congrArg hoCat.mk (compSecond_simplexFace _ _)) ≫ E₂₃.hom)
    (hq₃ : (hoCat.map (X.compComposite (a 0) (a 2) (a 3))).map uq ≫ Iso.hom q₃ =
      eqToHom (congrArg hoCat.mk (compComposite_simplexFace _ _)) ≫ E₀₃.hom)
    (up' : hoCat.mk (simplexFace a T 1 2 3 (by decide) (by decide)) ⟶ hoCat.mk p')
    (hp₁' : (hoCat.map (X.compFirst (a 1) (a 2) (a 3))).map up' ≫ Iso.hom p₁' =
      eqToHom (congrArg hoCat.mk (compFirst_simplexFace _ _)) ≫ E₁₂.hom)
    (hp₂' : (hoCat.map (X.compSecond (a 1) (a 2) (a 3))).map up' ≫ Iso.hom p₂' =
      eqToHom (congrArg hoCat.mk (compSecond_simplexFace _ _)) ≫ E₂₃.hom)
    (hp₃' : (hoCat.map (X.compComposite (a 1) (a 2) (a 3))).map up' ≫ Iso.hom p₃' =
      eqToHom (congrArg hoCat.mk (compComposite_simplexFace _ _)) ≫ E₁₃.hom)
    (uq' : hoCat.mk (simplexFace a T 0 1 3 (by decide) (by decide)) ⟶ hoCat.mk q')
    (hq₁' : (hoCat.map (X.compFirst (a 0) (a 1) (a 3))).map uq' ≫ Iso.hom q₁' =
      eqToHom (congrArg hoCat.mk (compFirst_simplexFace _ _)) ≫ E₀₁.hom)
    (hq₂' : (hoCat.map (X.compSecond (a 0) (a 1) (a 3))).map uq' ≫ Iso.hom q₂' =
      eqToHom (congrArg hoCat.mk (compSecond_simplexFace _ _)) ≫ E₁₃.hom)
    (hq₃' : (hoCat.map (X.compComposite (a 0) (a 1) (a 3))).map uq' ≫ Iso.hom q₃' =
      eqToHom (congrArg hoCat.mk (compComposite_simplexFace _ _)) ≫ E₀₃'.hom) :
    (assocArr hX _ _ _).hom ≫
        horHom hX (𝟙 ((arrFunctor hX (a 0) (a 1)).obj (hoCat.mk f)))
          (witnessIso hX (g := k) (l := gk) (f := g) p' p₁' p₂' p₃').hom ≫
          (witnessIso hX (f := f) (g := gk) (l := l') q' q₁' q₂' q₃').hom =
      horHom hX (witnessIso hX (f := f) (g := g) (l := fg) p p₁ p₂ p₃).hom
          (𝟙 ((arrFunctor hX (a 2) (a 3)).obj (hoCat.mk k))) ≫
        (witnessIso hX (f := fg) (g := k) (l := l) q q₁ q₂ q₃).hom ≫
          (arrFunctor hX (a 0) (a 3)).map θ := by
  have hL := congrArg (arrFunctor hX (a 0) (a 3)).map hθ
  rw [(arrFunctor hX (a 0) (a 3)).map_comp] at hL
  exact assocArr_transport hX ((arrFunctor hX (a 0) (a 1)).mapIso E₀₁)
    ((arrFunctor hX (a 1) (a 2)).mapIso E₁₂) ((arrFunctor hX (a 2) (a 3)).mapIso E₂₃) hL
    (faceIso_natural hX _ _ E₀₁.hom E₁₂.hom E₀₂.hom up hp₁ hp₂ hp₃)
    (faceIso_natural hX _ _ E₀₂.hom E₂₃.hom E₀₃.hom uq hq₁ hq₂ hq₃)
    (faceIso_natural hX _ _ E₁₂.hom E₂₃.hom E₁₃.hom up' hp₁' hp₂' hp₃')
    (faceIso_natural hX _ _ E₀₁.hom E₁₃.hom E₀₃'.hom uq' hq₁' hq₂' hq₃')
    (faceIso_associator hX T)

end Tetrahedron

end CobordismLurie.DualizablePart
