/-
Spaces of arrows of a fold Segal space as hom categories of the homotopy bicategory of its cells.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PinnedTriangle
import Canon.CobordismGeneral.Algebras.Proofs.Reflect.HomSpace
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Product
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# Arrows between two objects as edges of the pinned cells

Let `X` be a complete fold Segal space with at least two directions. The space of arrows from an
object `x` to an object `y` is the part of the pinned edges of the cells of degree one whose marks
are those of `x` and `y`. So its homotopy category is the category of 1-morphisms from `x` to `y`
in the homotopy bicategory of the cells, and a composition witness is a triangle there.

## Main definitions and results

* `FusionFieldTheory.Dualizable.pairPins`, `triplePins`: arrows and witnesses as pinned cells.
* `FusionFieldTheory.Dualizable.pt`, `arrFunctor`: objects as objects of the homotopy bicategory,
  and the equivalence of homotopy categories on arrows, with `mapPoint_pinnedι_arrFunctor`.
* `FusionFieldTheory.Dualizable.arrIdIso`, `compIso`, `compIso_natural`: identities and
  composition witnesses give identities and composites.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge NUpleSimplicialSpace
open CobordismGeneral.Algebras CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.Dualizable

variable {n : ℕ}

/-- A point of a discrete simplicial set is a component. -/
theorem isComponentInclusion_const_discrete {I : Type u} (i : I) :
    IsComponentInclusion (SSet.const (X := Δ[0]) (Y := discrete.obj I) i) where
  injective _ x y _ :=
    (SSet.stdSimplex.objEquiv (n := ⦋0⦌)).injective (Subsingleton.elim _ _)
  mem_range := by
    rintro m s v ⟨x, hx⟩
    exact ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0), hx⟩

/-- Two composites out of a point of a homotopy fibre product with the same projections agree. -/
theorem lift_map_map_eq {K A B C A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C}
    {f₁ : A₁ ⟶ C₁} {g₁ : B₁ ⟶ C₁} {f₂ : A₂ ⟶ C₂} {g₂ : B₂ ⟶ C₂} {f₃ : A₃ ⟶ C₃} {g₃ : B₃ ⟶ C₃}
    {a : K ⟶ A} {b : K ⟶ B} {w : a ≫ f = b ≫ g} {a₃ : K ⟶ A₃} {b₃ : K ⟶ B₃}
    {w₃ : a₃ ≫ f₃ = b₃ ≫ g₃} {α : A ⟶ A₁} {β : B ⟶ B₁} {γ : C ⟶ C₁} {h : f ≫ γ = α ≫ f₁}
    {k : g ≫ γ = β ≫ g₁} {α' : A₁ ⟶ A₂} {β' : B₁ ⟶ B₂} {γ' : C₁ ⟶ C₂}
    {h' : f₁ ≫ γ' = α' ≫ f₂} {k' : g₁ ≫ γ' = β' ≫ g₂} {α₃ : A₃ ⟶ A₂} {β₃ : B₃ ⟶ B₂}
    {γ₃ : C₃ ⟶ C₂} {h₃ : f₃ ≫ γ₃ = α₃ ≫ f₂} {k₃ : g₃ ≫ γ₃ = β₃ ≫ g₂}
    (ea : (a ≫ α) ≫ α' = a₃ ≫ α₃) (eb : (b ≫ β) ≫ β' = b₃ ≫ β₃) :
    (hoPullback.lift w ≫ hoPullback.map α β γ h k) ≫ hoPullback.map α' β' γ' h' k' =
      hoPullback.lift w₃ ≫ hoPullback.map α₃ β₃ γ₃ h₃ k₃ := by
  rw [hoPullback.lift_map, hoPullback.lift_map, hoPullback.lift_map]
  exact hoPullback.lift_congr _ ea eb

/-- A morphism renamed at both ends, renamed back at the target. -/
theorem eqToHom_comp_conj {C : Type*} [Category* C] {a a' b b' : C} (e : a = a') (e' : b = b')
    (U : a' ⟶ b') : eqToHom e ≫ U = (eqToHom e ≫ U ≫ eqToHom e'.symm) ≫ eqToHom e' := by
  subst e e'
  simp

section Triangle

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h} {ω ω' : levelPoint W 2}
  {f f' : MarkedArr h a b} {g g' : MarkedArr h b c} {l l' : MarkedArr h a c}

/-- The bracket from the long side of a triangle with named short sides. -/
def triangleBracket (e₁ : edgeOf W ω 0 1 = f.edge) (e₂ : edgeOf W ω 1 2 = g.edge) :
    h.isPinned.Cell (edgeOf W ω 0 2) (compArr f g).edge :=
  bracket (h := h) (i := (0 : Fin 3)) (j := 1) (k := 2) (by decide) (by decide)
    (eqToHom (congrArg HoPoint.mk e₁)) (eqToHom (congrArg HoPoint.mk e₂))

instance (e₁ : edgeOf W ω 0 1 = f.edge) (e₂ : edgeOf W ω 1 2 = g.edge) :
    IsIso (triangleBracket e₁ e₂) :=
  isIso_bracket _ _

/-- A triangle exhibits its long side as the composite of its short sides. -/
def triangleIso (e₁ : edgeOf W ω 0 1 = f.edge) (e₂ : edgeOf W ω 1 2 = g.edge)
    (e₃ : edgeOf W ω 0 2 = l.edge) : compArr f g ≅ l :=
  isoOfCell ((asIso (triangleBracket e₁ e₂)).symm ≪≫ eqToIso (congrArg HoPoint.mk e₃))

/-- The comparisons of composites given by triangles are natural for cells between their sides
that paste to the cell between their long sides. -/
theorem horCell_comp_triangleIso (e₁ : edgeOf W ω 0 1 = f.edge) (e₂ : edgeOf W ω 1 2 = g.edge)
    (e₃ : edgeOf W ω 0 2 = l.edge) (e₁' : edgeOf W ω' 0 1 = f'.edge)
    (e₂' : edgeOf W ω' 1 2 = g'.edge) (e₃' : edgeOf W ω' 0 2 = l'.edge)
    (U₁ : f ⟶ f') (U₂ : g ⟶ g') (U₃ : l ⟶ l')
    (hp : paste h.isPinned (i := (0 : Fin 3)) (j := 1) (k := 2) (i' := (0 : Fin 3)) (j' := 1)
      (k' := 2) (by decide) (by decide) (by decide) (by decide)
      (eqToHom (congrArg HoPoint.mk e₁) ≫ (show f.point ⟶ f'.point from U₁) ≫
        eqToHom (congrArg HoPoint.mk e₁').symm)
      (eqToHom (congrArg HoPoint.mk e₂) ≫ (show g.point ⟶ g'.point from U₂) ≫
        eqToHom (congrArg HoPoint.mk e₂').symm) =
      eqToHom (congrArg HoPoint.mk e₃) ≫ (show l.point ⟶ l'.point from U₃) ≫
        eqToHom (congrArg HoPoint.mk e₃').symm) :
    (show compArr f g ⟶ compArr f' g' from horCell U₁ U₂) ≫ (triangleIso e₁' e₂' e₃').hom =
      (triangleIso e₁ e₂ e₃).hom ≫ U₃ := by
  have key : triangleBracket e₁ e₂ ≫ horCell U₁ U₂ =
      (eqToHom (congrArg HoPoint.mk e₃) ≫ (show l.point ⟶ l'.point from U₃) ≫
        eqToHom (congrArg HoPoint.mk e₃').symm) ≫ triangleBracket e₁' e₂' := by
    rw [← hp]
    refine (bracket_horCell _ _ _ _).trans (Eq.trans ?_ (paste_bracket _ _ _ _).symm)
    exact congrArg₂ (bracket _ _) (eqToHom_comp_conj _ _ _) (eqToHom_comp_conj _ _ _)
  change (show (compArr f g).point ⟶ (compArr f' g').point from horCell U₁ U₂) ≫
      inv (triangleBracket e₁' e₂') ≫ eqToHom (congrArg HoPoint.mk e₃') =
    (inv (triangleBracket e₁ e₂) ≫ eqToHom (congrArg HoPoint.mk e₃)) ≫
      (show l.point ⟶ l'.point from U₃)
  refine (cancel_epi (triangleBracket e₁ e₂)).1 ?_
  rw [← Category.assoc, key]
  simp

end Triangle

/-- Two commuting squares compose, up to the names of the composites. -/
theorem natural_comp {C : Type*} [Category* C] {ι : Type*} {F G : ι → C} (c : ∀ t, F t ⟶ G t)
    {t t' t'' : ι} {φ : F t ⟶ F t'} {φ' : F t' ⟶ F t''} {φ'' : F t ⟶ F t''} {ψ : G t ⟶ G t'}
    {ψ' : G t' ⟶ G t''} {ψ'' : G t ⟶ G t''} (eφ : φ'' = φ ≫ φ') (eψ : ψ'' = ψ ≫ ψ')
    (h : φ ≫ c t' = c t ≫ ψ) (h' : φ' ≫ c t'' = c t' ≫ ψ') : φ'' ≫ c t'' = c t ≫ ψ'' := by
  rw [eφ, eψ, Category.assoc, h', ← Category.assoc, h, Category.assoc]

section Pins

variable (X : NUpleSimplicialSpace.{u} (n + 2))

/-- The mark of an object. -/
def objMark (x : X.Obj) : levelPoint (X.cells 1) 0 :=
  (X.map (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))).op).app (op ⦋0⦌) x

/-- The object of the mark of an object is the object. -/
theorem markObj_objMark (x : X.Obj) : markObj X (objMark X x) = x := by
  have e : markIndexHom n ≫ toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌)) = 𝟙 _ :=
    funext fun _ => Subsingleton.elim _ _
  have h := congrArg (fun t => (X.map t.op).app (op ⦋0⦌) x) e
  simp only [op_comp, op_id, X.map_comp, X.map_id] at h
  exact h

/-- The levels of the space split in the first direction, as levels of the cells. -/
abbrev placeInv (a : SimplexCategoryᵒᵖ) :
    (onePlace n).op ⋙ X.curry.obj a ⟶ (X.cells 1).obj a :=
  (cellsPlace X).inv.app a

/-- The inverse identification commutes with operators of the first direction. -/
theorem curryMap_comp_placeInv {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a') :
    Functor.whiskerLeft (onePlace n).op (X.curry.map θ) ≫ placeInv X a' =
      placeInv X a ≫ (X.cells 1).map θ :=
  (cellsPlace X).inv.naturality θ

/-- The degenerate levels of an object are its degenerate mark. -/
theorem objPoint_comp_placeInv (x : X.Obj) (b : SimplexCategoryᵒᵖ) :
    (X.objPoint x).app ((onePlace n).op.obj b) ≫ (placeInv X (op ⦋0⦌)).app b =
      SSet.const (((pointsMap ((X.cells 1) _⦋0⦌)).app b).app (op ⦋0⦌) (objMark X x)) := by
  have h := congrArg (· ≫ (placeInv X (op ⦋0⦌)).app b) (const_comp_placeMap X (objMark X x) b)
  rw [markObj_objMark] at h
  refine h.symm.trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) (congrArg (fun t => (t.app (op ⦋0⦌)).app b)
    (cellsPlace X).hom_inv_id)).trans (Category.comp_id _)

/-- Two marks as a family of marks, constant in the second direction. -/
def pairMark (x y : X.Obj) :
    (Functor.const SimplexCategoryᵒᵖ).obj Δ[0] ⟶ marksRow (X.cells 1) (op ⦋1⦌) :=
  (Functor.const _).map
    (SSet.const (X := Δ[0]) (Y := discrete.obj (Fin 2 → levelPoint (X.cells 1) 0))
      ![objMark X x, objMark X y])

/-- Three marks as a family of marks, constant in the second direction. -/
def tripleMark (x y z : X.Obj) :
    (Functor.const SimplexCategoryᵒᵖ).obj Δ[0] ⟶ marksRow (X.cells 1) (op ⦋2⦌) :=
  (Functor.const _).map
    (SSet.const (X := Δ[0]) (Y := discrete.obj (Fin 3 → levelPoint (X.cells 1) 0))
      ![objMark X x, objMark X y, objMark X z])

/-- Two levels of objects as the vertices of an edge of the cells. -/
def endsInv :
    (onePlace n).op ⋙ (X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌)) ⟶
      (vertexRows ((X.cells 1) _⦋0⦌)).obj (op ⦋1⦌) where
  app b := vertexPower.lift (op ⦋1⦌) fun v : Fin 2 =>
    ![fst _ _ ≫ (placeInv X (op ⦋0⦌)).app b, snd _ _ ≫ (placeInv X (op ⦋0⦌)).app b] v
  naturality b b' β := vertexPower.hom_ext fun v : Fin 2 => by
    fin_cases v
    · exact congrArg (fun k => fst _ _ ≫ k) ((placeInv X (op ⦋0⦌)).naturality β)
    · exact congrArg (fun k => snd _ _ ≫ k) ((placeInv X (op ⦋0⦌)).naturality β)

/-- Three levels of objects as the vertices of a triangle of the cells. -/
def cornersInv :
    (onePlace n).op ⋙
        (X.curry.obj (op ⦋0⦌) ⊗ (X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌))) ⟶
      (vertexRows ((X.cells 1) _⦋0⦌)).obj (op ⦋2⦌) where
  app b := vertexPower.lift (op ⦋2⦌) fun v : Fin 3 =>
    ![fst _ _ ≫ (placeInv X (op ⦋0⦌)).app b,
      snd _ _ ≫ fst _ _ ≫ (placeInv X (op ⦋0⦌)).app b,
      snd _ _ ≫ snd _ _ ≫ (placeInv X (op ⦋0⦌)).app b] v
  naturality b b' β := vertexPower.hom_ext fun v : Fin 3 => by
    fin_cases v
    · exact congrArg (fun k => fst _ _ ≫ k) ((placeInv X (op ⦋0⦌)).naturality β)
    · exact congrArg (fun k => snd _ _ ≫ fst _ _ ≫ k) ((placeInv X (op ⦋0⦌)).naturality β)
    · exact congrArg (fun k => snd _ _ ≫ snd _ _ ≫ k) ((placeInv X (op ⦋0⦌)).naturality β)

/-- Source and target of the levels of arrows. -/
abbrev arrowEnds :
    (onePlace n).op ⋙ X.curry.obj (op ⦋1⦌) ⟶
      (onePlace n).op ⋙ (X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌)) :=
  Functor.whiskerLeft (onePlace n).op (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))

/-- The degenerate levels of two objects. -/
abbrev objPair (x y : X.Obj) :
    (onePlace n).op ⋙ (Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj Δ[0] ⟶
      (onePlace n).op ⋙ (X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌)) :=
  Functor.whiskerLeft (onePlace n).op (lift (X.objPoint x) (X.objPoint y))

/-- The corners of the levels of witnesses. -/
abbrev triangleEnds :
    (onePlace n).op ⋙ X.curry.obj (op ⦋2⦌) ⟶
      (onePlace n).op ⋙
        (X.curry.obj (op ⦋0⦌) ⊗ (X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌))) :=
  Functor.whiskerLeft (onePlace n).op (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
    (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)))

/-- The degenerate levels of three objects. -/
abbrev objTriple (x y z : X.Obj) :
    (onePlace n).op ⋙ (Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj Δ[0] ⟶
      (onePlace n).op ⋙
        (X.curry.obj (op ⦋0⦌) ⊗ (X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌))) :=
  Functor.whiskerLeft (onePlace n).op (lift (X.objPoint x) (lift (X.objPoint y) (X.objPoint z)))

/-- Source and target as vertices. -/
theorem ends_comp_endsInv :
    Functor.whiskerLeft (onePlace n).op (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) ≫ endsInv X =
      placeInv X (op ⦋1⦌) ≫ (vertexLeg (X.cells 1)).app (op ⦋1⦌) :=
  NatTrans.ext (funext fun b => vertexPower.hom_ext fun v : Fin 2 => by
    fin_cases v
    · exact congrArg (fun t => t.app b)
        (curryMap_comp_placeInv X (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    · exact congrArg (fun t => t.app b)
        (curryMap_comp_placeInv X (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))

/-- The three corners as vertices. -/
theorem corners_comp_cornersInv :
    Functor.whiskerLeft (onePlace n).op (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
        (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))) ≫ cornersInv X =
      placeInv X (op ⦋2⦌) ≫ (vertexLeg (X.cells 1)).app (op ⦋2⦌) :=
  NatTrans.ext (funext fun b => vertexPower.hom_ext fun v : Fin 3 => by
    fin_cases v
    · exact congrArg (fun t => t.app b)
        (curryMap_comp_placeInv X (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
    · exact congrArg (fun t => t.app b)
        (curryMap_comp_placeInv X (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
    · exact congrArg (fun t => t.app b)
        (curryMap_comp_placeInv X (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))

/-- The degenerate levels of two objects as two marks. -/
theorem objPoints_comp_endsInv (x y : X.Obj) :
    Functor.whiskerLeft (onePlace n).op (lift (X.objPoint x) (X.objPoint y)) ≫ endsInv X =
      pairMark X x y ≫ (markLeg (X.cells 1)).app (op ⦋1⦌) :=
  NatTrans.ext (funext fun b => vertexPower.hom_ext fun v : Fin 2 => by
    fin_cases v
    · exact (objPoint_comp_placeInv X x b).trans (SSet.const_comp _ _).symm
    · exact (objPoint_comp_placeInv X y b).trans (SSet.const_comp _ _).symm)

/-- The degenerate levels of three objects as three marks. -/
theorem objPoints_comp_cornersInv (x y z : X.Obj) :
    Functor.whiskerLeft (onePlace n).op
        (lift (X.objPoint x) (lift (X.objPoint y) (X.objPoint z))) ≫ cornersInv X =
      tripleMark X x y z ≫ (markLeg (X.cells 1)).app (op ⦋2⦌) :=
  NatTrans.ext (funext fun b => vertexPower.hom_ext fun v : Fin 3 => by
    fin_cases v
    · exact (objPoint_comp_placeInv X x b).trans (SSet.const_comp _ _).symm
    · exact (objPoint_comp_placeInv X y b).trans (SSet.const_comp _ _).symm
    · exact (objPoint_comp_placeInv X z b).trans (SSet.const_comp _ _).symm)

/-- **The arrows between two objects as pinned edges.** -/
def pairPins (x y : X.Obj) :
    (X.homSpace x y).zeroSlice ⟶ (pinned (X.cells 1)).obj (op ⦋1⦌) :=
  hoPullbackFunctor.map
    (f := arrowEnds X) (g := objPair X x y)
    (placeInv X (op ⦋1⦌)) (pairMark X x y) (endsInv X) (ends_comp_endsInv X)
    (objPoints_comp_endsInv X x y)

/-- **The composition witnesses over three objects as pinned triangles.** -/
def triplePins (x y z : X.Obj) :
    (X.compSpace x y z).zeroSlice ⟶ (pinned (X.cells 1)).obj (op ⦋2⦌) :=
  hoPullbackFunctor.map
    (f := triangleEnds X) (g := objTriple X x y z)
    (placeInv X (op ⦋2⦌)) (tripleMark X x y z) (cornersInv X) (corners_comp_cornersInv X)
    (objPoints_comp_cornersInv X x y z)

instance (a b : SimplexCategoryᵒᵖ) : IsIso ((placeInv X a).app b) :=
  inferInstanceAs (IsIso (((cellsPlace X).app a).app b).inv)

/-- The pair of ends is a pair of levels of objects. -/
theorem isIso_endsInv (b : SimplexCategoryᵒᵖ) : IsIso ((endsInv X).app b) := by
  let e : ((onePlace n).op ⋙ X.curry.obj (op ⦋0⦌)).obj b ≅ ((X.cells 1).obj (op ⦋0⦌)).obj b :=
    (((cellsPlace X).app (op ⦋0⦌)).app b).symm
  refine ⟨lift (vertexPower.π (op ⦋1⦌) _ (0 : Fin 2) ≫ e.inv)
    (vertexPower.π (op ⦋1⦌) _ (1 : Fin 2) ≫ e.inv),
    CartesianMonoidalCategory.hom_ext _ _ ?_ ?_, vertexPower.hom_ext fun v : Fin 2 => ?_⟩
  · exact ((Category.assoc (fst _ _) e.hom e.inv).trans
      (congrArg (fst _ _ ≫ ·) e.hom_inv_id)).trans (Category.comp_id _)
  · exact ((Category.assoc (snd _ _) e.hom e.inv).trans
      (congrArg (snd _ _ ≫ ·) e.hom_inv_id)).trans (Category.comp_id _)
  · fin_cases v
    · exact ((Category.assoc (vertexPower.π (op ⦋1⦌) _ (0 : Fin 2)) e.inv e.hom).trans
        (congrArg (_ ≫ ·) e.inv_hom_id)).trans (Category.comp_id _)
    · exact ((Category.assoc (vertexPower.π (op ⦋1⦌) _ (1 : Fin 2)) e.inv e.hom).trans
        (congrArg (_ ≫ ·) e.inv_hom_id)).trans (Category.comp_id _)

/-- The arrows between two objects are a union of components of the pinned edges. -/
theorem isComponentInclusion_pairPins (x y : X.Obj) (b : SimplexCategoryᵒᵖ) :
    IsComponentInclusion ((pairPins X x y).app b) :=
  have := isIso_endsInv X b
  IsComponentInclusion.hoPullback_map (f' := (arrowEnds X).app b) (g' := (objPair X x y).app b)
    (f := ((vertexLeg (X.cells 1)).app (op ⦋1⦌)).app b)
    (g := ((markLeg (X.cells 1)).app (op ⦋1⦌)).app b)
    (IsComponentInclusion.of_isIso ((placeInv X (op ⦋1⦌)).app b))
    (isComponentInclusion_const_discrete ![objMark X x, objMark X y])
    (IsComponentInclusion.of_isIso ((endsInv X).app b))
    (congrArg (fun t => t.app b) (ends_comp_endsInv X))
    (congrArg (fun t => t.app b) (objPoints_comp_endsInv X x y))

/-- Every pinned edge with the marks of two objects, at any level, is an arrow between them. -/
theorem mem_range_pairPins {x y : X.Obj} {b : SimplexCategoryᵒᵖ}
    (e : (((pinned (X.cells 1)).obj (op ⦋1⦌)).obj b) _⦋0⦌)
    (he : (((marksLeg (X.cells 1)).app (op ⦋1⦌)).app b).app (op ⦋0⦌) e =
      ![objMark X x, objMark X y]) :
    e ∈ Set.range (((pairPins X x y).app b).app (op ⦋0⦌)) := by
  have := isIso_endsInv X b
  let f : ((X.cells 1).obj (op ⦋1⦌)).obj b ⟶ ((vertexRows ((X.cells 1) _⦋0⦌)).obj (op ⦋1⦌)).obj b :=
    ((vertexLeg (X.cells 1)).app (op ⦋1⦌)).app b
  let g : discrete.obj (Fin 2 → levelPoint (X.cells 1) 0) ⟶
      ((vertexRows ((X.cells 1) _⦋0⦌)).obj (op ⦋1⦌)).obj b :=
    ((markLeg (X.cells 1)).app (op ⦋1⦌)).app b
  obtain ⟨ψ, hψ⟩ := IsComponentInclusion.exists_lift_hoPullback
    (f := f) (g := g) (f' := (arrowEnds X).app b) (g' := (objPair X x y).app b)
    (iY := SSet.const (X := Δ[0]) (Y := discrete.obj (Fin 2 → levelPoint (X.cells 1) 0))
      ![objMark X x, objMark X y])
    (IsComponentInclusion.of_isIso ((placeInv X (op ⦋1⦌)).app b))
    (isComponentInclusion_const_discrete _) (.of_isIso ((endsInv X).app b))
    (congrArg (fun t => t.app b) (ends_comp_endsInv X))
    (congrArg (fun t => t.app b) (objPoints_comp_endsInv X x y))
    (SSet.yonedaEquiv.symm (show (hoPullback f g) _⦋0⦌ from e))
    (fun t => (epi_iff_surjective (((placeInv X (op ⦋1⦌)).app b).app (op ⦋0⦌))).1 inferInstance _)
    (fun t => ⟨t, ((congrArg (fun k => k.app (op ⦋0⦌) t)
      (symm_comp_eq_const (show (hoPullback f g) _⦋0⦌ from e) (hoPullback.snd f g))).trans
        ((const_app_vertex _ t).trans he)).symm.trans rfl⟩)
  exact ⟨SSet.yonedaEquiv ψ, (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hψ).trans (Equiv.apply_symm_apply _ _))⟩

/-- The marks of an arrow are those of its objects. -/
theorem marksLeg_pairPins (x y : X.Obj) (b : SimplexCategoryᵒᵖ)
    (t : ((X.homSpace x y).zeroSlice.obj b) _⦋0⦌) :
    (((marksLeg (X.cells 1)).app (op ⦋1⦌)).app b).app (op ⦋0⦌)
      (((pairPins X x y).app b).app (op ⦋0⦌) t) = ![objMark X x, objMark X y] :=
  congrArg (fun k => k.app (op ⦋0⦌) t) (hoPullback.map_snd _ _ _
    (congrArg (fun t => t.app b) (ends_comp_endsInv X))
    (congrArg (fun t => t.app b) (objPoints_comp_endsInv X x y)))

/-- The arrows between two objects contain the pinned cells between them. -/
theorem containsArrows_pairPins (x y : X.Obj) : ContainsArrows (pairPins X x y) := by
  rintro e ⟨t, ht⟩ -
  refine mem_range_pairPins X e ?_
  exact (congrArg (fun k => k.app (op ⦋0⦌) e)
    (((marksLeg (X.cells 1)).app (op ⦋1⦌)).naturality
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).symm.trans
    ((congrArg ((((marksLeg (X.cells 1)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) ht).symm.trans
      (marksLeg_pairPins X x y (op ⦋0⦌) t))

/-- The pinned edge of an arrow lies over the arrow. -/
theorem pinnedι_pairPins (x y : X.Obj) (b : SimplexCategoryᵒᵖ) :
    (pairPins X x y).app b ≫ ((pinnedι (X.cells 1)).app (op ⦋1⦌)).app b =
      hoPullback.fst _ _ ≫ (placeInv X (op ⦋1⦌)).app b :=
  hoPullback.map_fst _ _ _ (congrArg (fun t => t.app b) (ends_comp_endsInv X))
    (congrArg (fun t => t.app b) (objPoints_comp_endsInv X x y))

/-- The sides of a witness are the faces of its pinned triangle. -/
theorem side_comp_pairPins {x y z p q : X.Obj} (θ : ⦋1⦌ ⟶ ⦋2⦌)
    (γ : X.curry.obj (op ⦋0⦌) ⊗ (X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌)) ⟶
      X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌)) (h₁) (h₂)
    (hγ : ∀ b : SimplexCategoryᵒᵖ, γ.app ((onePlace n).op.obj b) ≫ (endsInv X).app b =
      (cornersInv X).app b ≫ ((vertexPower.map θ.op).app (((X.cells 1) _⦋0⦌).obj b)))
    (hm : ![objMark X p, objMark X q] =
      ![objMark X x, objMark X y, objMark X z] ∘ θ.toOrderHom) (b : SimplexCategoryᵒᵖ) :
    (show X.compSpace x y z ⟶ X.homSpace p q from
        hoPullbackFunctor.map (X.curry.map θ.op) (𝟙 _) γ h₁ h₂).app ((onePlace n).op.obj b) ≫
        (pairPins X p q).app b =
      (triplePins X x y z).app b ≫ ((pinned (X.cells 1)).map θ.op).app b := by
  have key : (markLeg (X.cells 1)).app (op ⦋2⦌) ≫ (vertexRows ((X.cells 1) _⦋0⦌)).map θ.op =
      (vertexRows (discreteSpace (levelPoint (X.cells 1) 0))).map θ.op ≫
        (markLeg (X.cells 1)).app (op ⦋1⦌) := ((markLeg (X.cells 1)).naturality θ.op).symm
  refine (hoPullback.map_comp (f := (triangleEnds X).app b) (g := (objTriple X x y z).app b)
    (f' := (arrowEnds X).app b) (g' := (objPair X p q).app b)
    (f'' := ((vertexLeg (X.cells 1)).app (op ⦋1⦌)).app b)
    (g'' := ((markLeg (X.cells 1)).app (op ⦋1⦌)).app b) _ _ _
    (congrArg (fun t => t.app ((onePlace n).op.obj b)) h₁)
    (congrArg (fun t => t.app ((onePlace n).op.obj b)) h₂) _ _ _
    (congrArg (fun t => t.app b) (ends_comp_endsInv X))
    (congrArg (fun t => t.app b) (objPoints_comp_endsInv X p q))).trans (Eq.trans ?_
    (hoPullback.map_comp (f := (triangleEnds X).app b) (g := (objTriple X x y z).app b)
      (f' := ((vertexLeg (X.cells 1)).app (op ⦋2⦌)).app b)
      (g' := ((markLeg (X.cells 1)).app (op ⦋2⦌)).app b)
      (f'' := ((vertexLeg (X.cells 1)).app (op ⦋1⦌)).app b)
      (g'' := ((markLeg (X.cells 1)).app (op ⦋1⦌)).app b) _ _ _
      (congrArg (fun t => t.app b) (corners_comp_cornersInv X))
      (congrArg (fun t => t.app b) (objPoints_comp_cornersInv X x y z))
      (((X.cells 1).map θ.op).app b)
      (((vertexRows (discreteSpace (levelPoint (X.cells 1) 0))).map θ.op).app b)
      (((vertexRows ((X.cells 1) _⦋0⦌)).map θ.op).app b)
      (congrArg (fun t => t.app b) ((vertexLeg (X.cells 1)).naturality θ.op).symm)
      (congrArg (fun t => t.app b) key)).symm)
  refine hoPullback.map_congr _ _ ?_ ?_ ?_
  · exact congrArg (fun t => t.app b) (curryMap_comp_placeInv X θ.op)
  · refine (Category.id_comp ((pairMark X p q).app b)).trans ?_
    refine Eq.trans ?_ (SSet.const_comp ![objMark X x, objMark X y, objMark X z]
      (((vertexRows (discreteSpace (levelPoint (X.cells 1) 0))).map θ.op).app b)).symm
    exact congrArg SSet.const hm
  · exact hγ b

/-- The first side of a witness is the face opposite the last vertex. -/
theorem compFirst_comp_pairPins (x y z : X.Obj) (b : SimplexCategoryᵒᵖ) :
    (X.compFirst x y z).app ((onePlace n).op.obj b) ≫ (pairPins X x y).app b =
      (triplePins X x y z).app b ≫
        ((pinned (X.cells 1)).map (SimplexCategory.δ (2 : Fin 3)).op).app b :=
  side_comp_pairPins X (SimplexCategory.δ (2 : Fin 3))
    (lift (fst _ _) (snd _ _ ≫ fst _ _)) _ _
    (fun b => vertexPower.hom_ext fun v : Fin 2 => by fin_cases v <;> rfl)
    (funext fun v : Fin 2 => by fin_cases v <;> rfl) b

/-- The second side of a witness is the face opposite the first vertex. -/
theorem compSecond_comp_pairPins (x y z : X.Obj) (b : SimplexCategoryᵒᵖ) :
    (X.compSecond x y z).app ((onePlace n).op.obj b) ≫ (pairPins X y z).app b =
      (triplePins X x y z).app b ≫
        ((pinned (X.cells 1)).map (SimplexCategory.δ (0 : Fin 3)).op).app b :=
  side_comp_pairPins X (SimplexCategory.δ (0 : Fin 3)) (snd _ _) _ _
    (fun b => vertexPower.hom_ext fun v : Fin 2 => by fin_cases v <;> rfl)
    (funext fun v : Fin 2 => by fin_cases v <;> rfl) b

/-- The long side of a witness is the face opposite the middle vertex. -/
theorem compComposite_comp_pairPins (x y z : X.Obj) (b : SimplexCategoryᵒᵖ) :
    (X.compComposite x y z).app ((onePlace n).op.obj b) ≫ (pairPins X x z).app b =
      (triplePins X x y z).app b ≫
        ((pinned (X.cells 1)).map (SimplexCategory.δ (1 : Fin 3)).op).app b :=
  side_comp_pairPins X (SimplexCategory.δ (1 : Fin 3))
    (lift (fst _ _) (snd _ _ ≫ snd _ _)) _ _
    (fun b => vertexPower.hom_ext fun v : Fin 2 => by fin_cases v <;> rfl)
    (funext fun v : Fin 2 => by fin_cases v <;> rfl) b

end Pins

section Zero

variable {Y Y' : NUpleSimplicialSpace.{u} (n + 1)}

/-- The map of the simplicial spaces of the levels `(m, 0, …, 0)` of a map. -/
abbrev levelsMap (f : Y ⟶ Y') : Y.zeroSlice ⟶ Y'.zeroSlice :=
  Functor.whiskerRight (curryMap f) ((evaluation _ _).obj (op (zeroIndex n)))

/-- An arrow, as an arrow of the simplicial space of the levels `(m, 0, …, 0)`. -/
def zeroArrow {x y : Y.Obj} (a : (Y.homSpace x y).Obj) : HoArrow Y.zeroSlice :=
  ⟨Y.objZero x, Y.objZero y, SSet.π₀.mk a⟩

/-- The arrow of an image is the image of the arrow. -/
theorem zeroArrow_objMap (f : Y ⟶ Y') {x y : Y.Obj} (a : (Y.homSpace x y).Obj) :
    zeroArrow (objMap (homSpaceMap f x y) a) = (zeroArrow a).map (levelsMap f) := by
  have key : ∀ {p q p' q' : (Y'.zeroSlice _⦋0⦌) _⦋0⦌} (hp : p = p') (hq : q = q')
      (α : (Y.zeroSlice _⦋1⦌) ⟶ Y'.zeroSlice _⦋1⦌)
      (γ : Y.zeroSlice _⦋0⦌ ⊗ Y.zeroSlice _⦋0⦌ ⟶ Y'.zeroSlice _⦋0⦌ ⊗ Y'.zeroSlice _⦋0⦌)
      (h₁ : lift (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫ γ =
        α ≫ lift (Y'.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (Y'.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (h₂ : lift (SSet.const (Y.objZero x)) (SSet.const (Y.objZero y)) ≫ γ =
        𝟙 (Δ[0] : SSet.{u}) ≫ lift (SSet.const p) (SSet.const q))
      (h₂' : lift (SSet.const (Y.objZero x)) (SSet.const (Y.objZero y)) ≫ γ =
        𝟙 (Δ[0] : SSet.{u}) ≫ lift (SSet.const p') (SSet.const q')),
      (⟨p, q, SSet.π₀.mk ((hoPullback.map α (𝟙 _) γ h₁ h₂).app (op ⦋0⦌) a)⟩ :
        HoArrow Y'.zeroSlice) =
      ⟨p', q', SSet.π₀.mk ((hoPullback.map α (𝟙 _) γ h₁ h₂').app (op ⦋0⦌) a)⟩ := by
    rintro p q p' q' rfl rfl α γ h₁ h₂ h₂'
    rfl
  exact key (objZero_objMap f x) (objZero_objMap f y) ((levelsMap f).app (op ⦋1⦌))
    ((levelsMap f).app (op ⦋0⦌) ⊗ₘ (levelsMap f).app (op ⦋0⦌)) _
    (congrArg (fun t => t.app (op (zeroIndex n)))
      (show lift (Y.objPoint x) (Y.objPoint y) ≫
          ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)) =
        𝟙 _ ≫ lift (Y'.objPoint (objMap f x)) (Y'.objPoint (objMap f y)) by
      ext : 1 <;> simp [objPoint_comp_curryMap]))
    (by
      generalize (levelsMap f).app (op ⦋0⦌) = φ
      ext : 1 <;> simp [SSet.const_comp] <;> rfl)

variable (hY : IsCompleteNFoldSegal Y)

/-- The homotopy category as the category of points and classes of arrows of the simplicial
space of the levels `(m, 0, …, 0)`. -/
def zeroFunctor : hoCat Y ⥤ HoPoint (isCompleteSegalSpace_zeroSlice hY).1 :=
  hoCat.lift (fun p => ⟨Y.objZero p⟩)
    (fun p q => Quot.lift (fun c => SSet.π₀.mk c) fun c d h =>
      (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hY p q) c d).1 h)
    (fun p => congrArg SSet.π₀.mk (Y.idHom_eq_idPoint p))
    (fun _ _ _ t => HoPoint.composite_eq (isCompleteSegalSpace_zeroSlice hY).1 ⟨t, rfl, rfl, rfl⟩)

/-- The image of the class of an arrow. -/
theorem arrow_zeroFunctor_map_homMk {x y : Y.Obj} (a : (Y.homSpace x y).Obj) :
    HoPoint.arrow ((zeroFunctor hY).map (hoCat.homMk a)) = zeroArrow a :=
  congrArg HoPoint.arrow (hoCat.lift_map_homMk _ _ _ _ a)

instance : (zeroFunctor hY).Full where
  map_surjective {p q} f := by
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective f
    exact ⟨hoCat.homMk a, hoCat.lift_map_homMk _ _ _ _ a⟩

instance : (zeroFunctor hY).Faithful where
  map_injective {p q} f g e := by
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hY).1 f
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hY).1 g
    exact hoCat.homMk_eq_of_isEquivalentObj
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hY x y) a b).2
        ((hoCat.lift_map_homMk _ _ _ _ a).symm.trans (e.trans (hoCat.lift_map_homMk _ _ _ _ b))))

end Zero

section Functor

variable {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsCompleteNFoldSegal X)

include hX in
/-- The pinned cells of degree one are marked. -/
theorem isMarked_cells : IsMarked (pinnedMark (X.cells 1)) :=
  isMarked_pinned (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)

/-- An object as an object of the homotopy bicategory of the cells. -/
abbrev pt (x : X.Obj) : MarkedBicat (isMarked_cells hX) :=
  ⟨objMark X x⟩

variable (x y z : X.Obj)

/-- The arrows between two objects, as pinned edges with their classes of cells. -/
def edgeFunctor : hoCat (X.homSpace x y) ⥤ HoPoint ((isMarked_cells hX).isPinned.segal 1) :=
  zeroFunctor (isCompleteNFoldSegal_homSpace hX x y) ⋙ HoPoint.map (pairPins X x y)

/-- **The space of arrows between two objects as 1-morphisms of the homotopy bicategory.** -/
def arrFunctor : hoCat (X.homSpace x y) ⥤ MarkedArr (isMarked_cells hX) (pt hX x) (pt hX y) where
  obj p :=
    { edge := ((edgeFunctor hX x y).obj p).point
      start_eq := (marksOf_levelMap (W := X.cells 1) (SimplexCategory.δ (1 : Fin 2))
        ((edgeFunctor hX x y).obj p).point 0).trans
          (congrFun (marksLeg_pairPins X x y (op ⦋0⦌)
            ((zeroFunctor (isCompleteNFoldSegal_homSpace hX x y)).obj p).point) 0)
      end_eq := (marksOf_levelMap (W := X.cells 1) (SimplexCategory.δ (0 : Fin 2))
        ((edgeFunctor hX x y).obj p).point 0).trans
          (congrFun (marksLeg_pairPins X x y (op ⦋0⦌)
            ((zeroFunctor (isCompleteNFoldSegal_homSpace hX x y)).obj p).point) 1) }
  map f := (edgeFunctor hX x y).map f
  map_id _ := (edgeFunctor hX x y).map_id _
  map_comp _ _ := (edgeFunctor hX x y).map_comp _ _

/-- The pinned edges of arrows form a full subcategory. -/
theorem bijective_map_pairPins
    (p q : HoPoint (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_homSpace hX x y)).1) :
    Function.Bijective fun f : p ⟶ q =>
      (HoPoint.map (hZ' := (isMarked_cells hX).isPinned.segal 1) (pairPins X x y)).map f := by
  refine ⟨fun f g e => HoPoint.arrow_injective
    (hoArrow_map_injective (isComponentInclusion_pairPins X x y)
      (fun _ => ((isMarked_cells hX).isPinned.segal 1).kanComplex_obj _)
      ((HoPoint.arrow_map (pairPins X x y) f).symm.trans
        ((congrArg HoPoint.arrow e).trans (HoPoint.arrow_map (pairPins X x y) g)))), fun f => ?_⟩
  obtain ⟨v, hs, ht, hv⟩ := exists_hoArrow_lift (isComponentInclusion_pairPins X x y)
    (containsArrows_pairPins X x y) (HoPoint.arrow f) (x := p.point) (y := q.point) rfl rfl
  obtain ⟨g, rfl⟩ := HoPoint.exists_arrow_eq v hs ht
  exact ⟨g, HoPoint.arrow_injective hv⟩

instance : (arrFunctor hX x y).Faithful where
  map_injective {_ _} _ _ e := (zeroFunctor (isCompleteNFoldSegal_homSpace hX x y)).map_injective
    ((bijective_map_pairPins hX x y _ _).1 e)

instance : (arrFunctor hX x y).Full where
  map_surjective {p q} f := by
    obtain ⟨g, hg⟩ := (bijective_map_pairPins hX x y
      ((zeroFunctor (isCompleteNFoldSegal_homSpace hX x y)).obj p)
      ((zeroFunctor (isCompleteNFoldSegal_homSpace hX x y)).obj q)).2 f
    obtain ⟨k, rfl⟩ := (zeroFunctor (isCompleteNFoldSegal_homSpace hX x y)).map_surjective g
    exact ⟨k, hg⟩

/-- Every 1-morphism between two objects is an arrow between them. -/
theorem exists_arrFunctor_obj_eq (e : MarkedArr (isMarked_cells hX) (pt hX x) (pt hX y)) :
    ∃ p : (X.homSpace x y).Obj, (arrFunctor hX x y).obj (hoCat.mk p) = e := by
  obtain ⟨t, ht⟩ := mem_range_pairPins X e.edge (marksOf_edge
    (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b) e)
  obtain ⟨p, rfl⟩ := objZero_surjective (X.homSpace x y) t
  obtain ⟨edge, hs, he⟩ := e
  obtain rfl : ((edgeFunctor hX x y).obj (hoCat.mk p)).point = edge := ht
  exact ⟨p, rfl⟩

instance : (arrFunctor hX x y).EssSurj where
  mem_essImage e := by
    obtain ⟨p, rfl⟩ := exists_arrFunctor_obj_eq hX x y e
    exact ⟨hoCat.mk p, ⟨Iso.refl _⟩⟩

instance : (arrFunctor hX x y).IsEquivalence where

/-- The edge of an arrow. -/
theorem edge_arrFunctor (p : (X.homSpace x y).Obj) :
    ((arrFunctor hX x y).obj (hoCat.mk p)).edge =
      ((pairPins X x y).app (op ⦋0⦌)).app (op ⦋0⦌) ((X.homSpace x y).objZero p) :=
  rfl

/-- **The 1-morphism of an arrow lies over the arrow.** -/
theorem mapPoint_pinnedι_arrFunctor (p : (X.homSpace x y).Obj) :
    mapPoint (pinnedι (X.cells 1)) ((arrFunctor hX x y).obj (hoCat.mk p)).edge =
      ((placeInv X (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((hoPullback.fst ((arrowEnds X).app (op ⦋0⦌)) ((objPair X x y).app (op ⦋0⦌))).app
          (op ⦋0⦌) ((X.homSpace x y).objZero p)) :=
  congrArg (fun k => k.app (op ⦋0⦌) ((X.homSpace x y).objZero p))
    (pinnedι_pairPins X x y (op ⦋0⦌))

/-- The pinned edge of an identity arrow is degenerate on the marked point. -/
theorem edge_arrFunctor_idHom :
    ((arrFunctor hX x x).obj (hoCat.mk (X.idHom x))).edge =
      edgeOf (pinned (X.cells 1)) (markedPoint (objMark X x)) 0 0 := by
  let k₀ : (Fin (n + 1) → SimplexCategory)ᵒᵖ := (onePlace n).op.obj (op ⦋0⦌)
  let t : (op (zeroIndex (n + 1)) : (Fin (n + 1) → SimplexCategory)ᵒᵖ) ⟶ k₀ :=
    (toZero k₀.unop).op
  change ((pairPins X x x).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((X.homSpace x x).map t).app (op ⦋0⦌) (X.idHom x)) =
    levelMap (SimplexCategory.mkOfLe (n := 0) 0 (0 ⊔ 0) le_sup_left) (markedPoint (objMark X x))
  unfold idHom markedPoint hoPullbackFunctor.pairPoint
  refine ((congrArg (((pairPins X x x).app (op ⦋0⦌)).app (op ⦋0⦌))
    (SSet.yonedaEquiv_comp _ ((X.homSpace x x).map t)).symm).trans
      (SSet.yonedaEquiv_comp _ ((pairPins X x x).app (op ⦋0⦌))).symm).trans ?_
  refine Eq.trans ?_ (SSet.yonedaEquiv_comp _
    (((pinned (X.cells 1)).map (SimplexCategory.mkOfLe (n := 0) 0 (0 ⊔ 0) le_sup_left).op).app
      (op ⦋0⦌)))
  refine congrArg SSet.yonedaEquiv ?_
  dsimp only [pairPins, hoPullbackFunctor.map, homSpace, hoPullbackFunctor, Bridge.pinned,
    hoPullbackRows]
  refine lift_map_map_eq ?_ ?_
  · rw [show SimplexCategory.mkOfLe (n := 0) 0 (0 ⊔ 0) le_sup_left = SimplexCategory.σ 0 from
      Subsingleton.elim _ _]
    have h₁ : (X.objPoint x).app (op (zeroIndex (n + 1))) ≫ (X.curry.obj (op ⦋0⦌)).map t =
        (X.objPoint x).app k₀ := ((X.objPoint x).naturality t).symm.trans (Category.id_comp _)
    have h₂ : (X.curry.σ 0).app (op (zeroIndex (n + 1))) ≫ (X.curry.obj (op ⦋1⦌)).map t =
        (X.curry.obj (op ⦋0⦌)).map t ≫ (X.curry.σ 0).app k₀ :=
      ((X.curry.σ 0).naturality t).symm
    have h₃ : (X.curry.σ 0).app k₀ ≫ (placeInv X (op ⦋1⦌)).app (op ⦋0⦌) =
        (placeInv X (op ⦋0⦌)).app (op ⦋0⦌) ≫
          ((X.cells 1).map (SimplexCategory.σ 0).op).app (op ⦋0⦌) :=
      congrArg (fun u => u.app (op ⦋0⦌))
        (curryMap_comp_placeInv X (SimplexCategory.σ (0 : Fin 1)).op)
    have h₄ : (X.objPoint x).app k₀ ≫ (placeInv X (op ⦋0⦌)).app (op ⦋0⦌) =
        SSet.const (objMark X x) :=
      (objPoint_comp_placeInv X x (op ⦋0⦌)).trans
        (congrArg SSet.const (pointsMap_app_zero ((X.cells 1) _⦋0⦌) (objMark X x)))
    refine (congrArg (· ≫ (placeInv X (op ⦋1⦌)).app (op ⦋0⦌))
      (((Category.assoc _ _ _).trans (congrArg ((X.objPoint x).app _ ≫ ·) h₂)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)))).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg ((X.objPoint x).app k₀ ≫ ·) h₃).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₄)
  · refine ((congrArg (· ≫ (pairMark X x x).app (op ⦋0⦌)) (Category.id_comp _)).trans
      (Category.id_comp _)).trans ?_
    refine Eq.trans ?_ (SSet.const_comp _ _).symm
    exact congrArg SSet.const (funext fun v : Fin 2 => by fin_cases v <;> rfl)

/-- **The identity arrow is the identity 1-morphism.** -/
def arrIdIso : (arrFunctor hX x x).obj (hoCat.mk (X.idHom x)) ≅ idArr (pt hX x) :=
  have hm : markAt (pinnedMark (X.cells 1)) (markedPoint (objMark X x)) 0 = (pt hX x).mark :=
    (marksOf_levelMap (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (markedPoint (objMark X x)) 0).trans
      (congrFun (marksOf_markedPoint (objMark X x)) 0)
  isoOfCell ((eqToIso (congrArg HoPoint.mk (edge_arrFunctor_idHom hX x))) ≪≫
    asIso (unitCell (h := isMarked_cells hX) (a := pt hX x) (markedPoint (objMark X x)) 0 hm))

/-- The pinned triangle of a composition witness. -/
def witnessTriangle (t : (X.compSpace x y z).Obj) : levelPoint (pinned (X.cells 1)) 2 :=
  ((triplePins X x y z).app (op ⦋0⦌)).app (op ⦋0⦌) ((X.compSpace x y z).objZero t)

variable {x y z}

/-- The first side of the triangle of a witness. -/
theorem edgeOf_witnessTriangle_first (t : (X.compSpace x y z).Obj) :
    edgeOf (pinned (X.cells 1)) (witnessTriangle x y z t) 0 1 =
      ((arrFunctor hX x y).obj (hoCat.mk (objMap (X.compFirst x y z) t))).edge := by
  refine Eq.trans ?_ ((congrArg (fun q => ((pairPins X x y).app (op ⦋0⦌)).app (op ⦋0⦌) q)
    (objZero_objMap (X.compFirst x y z) t)).trans (congrArg (fun g => g.app (op ⦋0⦌)
      ((X.compSpace x y z).objZero t)) (compFirst_comp_pairPins X x y z (op ⦋0⦌)))).symm
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ (witnessTriangle x y z t)) (by decide)

/-- The second side of the triangle of a witness. -/
theorem edgeOf_witnessTriangle_second (t : (X.compSpace x y z).Obj) :
    edgeOf (pinned (X.cells 1)) (witnessTriangle x y z t) 1 2 =
      ((arrFunctor hX y z).obj (hoCat.mk (objMap (X.compSecond x y z) t))).edge := by
  refine Eq.trans ?_ ((congrArg (fun q => ((pairPins X y z).app (op ⦋0⦌)).app (op ⦋0⦌) q)
    (objZero_objMap (X.compSecond x y z) t)).trans (congrArg (fun g => g.app (op ⦋0⦌)
      ((X.compSpace x y z).objZero t)) (compSecond_comp_pairPins X x y z (op ⦋0⦌)))).symm
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ (witnessTriangle x y z t)) (by decide)

/-- The long side of the triangle of a witness. -/
theorem edgeOf_witnessTriangle_composite (t : (X.compSpace x y z).Obj) :
    edgeOf (pinned (X.cells 1)) (witnessTriangle x y z t) 0 2 =
      ((arrFunctor hX x z).obj (hoCat.mk (objMap (X.compComposite x y z) t))).edge := by
  refine Eq.trans ?_ ((congrArg (fun q => ((pairPins X x z).app (op ⦋0⦌)).app (op ⦋0⦌) q)
    (objZero_objMap (X.compComposite x y z) t)).trans (congrArg (fun g => g.app (op ⦋0⦌)
      ((X.compSpace x y z).objZero t)) (compComposite_comp_pairPins X x y z (op ⦋0⦌)))).symm
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ (witnessTriangle x y z t)) (by decide)

/-- **The composite arrow of a witness is the composite of its two sides.** -/
def compIso (t : (X.compSpace x y z).Obj) :
    compArr ((arrFunctor hX x y).obj (hoCat.mk (objMap (X.compFirst x y z) t)))
        ((arrFunctor hX y z).obj (hoCat.mk (objMap (X.compSecond x y z) t))) ≅
      (arrFunctor hX x z).obj (hoCat.mk (objMap (X.compComposite x y z) t)) :=
  triangleIso (edgeOf_witnessTriangle_first hX t) (edgeOf_witnessTriangle_second hX t)
    (edgeOf_witnessTriangle_composite hX t)

/-- The composite of two cells along an object. -/
abbrev horHom {f f' : MarkedArr (isMarked_cells hX) (pt hX x) (pt hX y)}
    {g g' : MarkedArr (isMarked_cells hX) (pt hX y) (pt hX z)} (φ : f ⟶ f') (ψ : g ⟶ g') :
    compArr f g ⟶ compArr f' g' :=
  horCell φ ψ

/-- The cell between the sides of witnesses of an arrow of witnesses. -/
theorem arr_map_homMk {p q : X.Obj} (φ : X.compSpace x y z ⟶ X.homSpace p q)
    (θ : ⦋1⦌ ⟶ ⦋2⦌)
    (hφ : ∀ b : SimplexCategoryᵒᵖ, φ.app ((onePlace n).op.obj b) ≫ (pairPins X p q).app b =
      (triplePins X x y z).app b ≫ ((pinned (X.cells 1)).map θ.op).app b)
    {t t' : (X.compSpace x y z).Obj} (a : ((X.compSpace x y z).homSpace t t').Obj) :
    HoPoint.arrow ((edgeFunctor hX p q).map ((hoCat.map φ).map (hoCat.homMk a))) =
      ((zeroArrow a).map (triplePins X x y z)).map ((pinned (X.cells 1)).map θ.op) := by
  refine (congrArg (fun g => HoPoint.arrow ((edgeFunctor hX p q).map g))
    (hoCat.map_map_homMk φ a)).trans ?_
  refine (HoPoint.arrow_map _ _).trans ((congrArg (HoArrow.map (pairPins X p q))
    ((arrow_zeroFunctor_map_homMk _ _).trans (zeroArrow_objMap φ a))).trans ?_)
  rw [HoArrow.map_map, HoArrow.map_map]
  exact congrArg (fun g => HoArrow.map g (zeroArrow a))
    (NatTrans.ext (funext fun b => hφ b))

/-- The pinned triangle of a witness is a triangle of itself. -/
theorem triangleOf_witnessTriangle (t : (X.compSpace x y z).Obj) :
    triangleOf (pinned (X.cells 1)) (witnessTriangle x y z t) 0 1 2 = witnessTriangle x y z t :=
  (congrArg (fun θ : ⦋2⦌ ⟶ ⦋2⦌ => levelMap θ (witnessTriangle x y z t))
    (show _ = 𝟙 (⦋2⦌ : SimplexCategory) by decide)).trans
      (congrArg (fun g => (g.app (op ⦋0⦌)).app (op ⦋0⦌) (witnessTriangle x y z t))
        ((pinned (X.cells 1)).map_id (op ⦋2⦌)))

/-- The cells between the short sides of the triangles of an arrow of witnesses paste to the one
between the long sides. -/
theorem paste_witness {t t' : (X.compSpace x y z).Obj}
    (a : ((X.compSpace x y z).homSpace t t').Obj) :
    paste (isMarked_cells hX).isPinned (i := (0 : Fin 3)) (j := 1) (k := 2) (i' := (0 : Fin 3))
        (j' := 1) (k' := 2) (by decide) (by decide) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk (edgeOf_witnessTriangle_first hX t)) ≫
          (edgeFunctor hX x y).map ((hoCat.map (X.compFirst x y z)).map (hoCat.homMk a)) ≫
            eqToHom (congrArg HoPoint.mk (edgeOf_witnessTriangle_first hX t')).symm)
        (eqToHom (congrArg HoPoint.mk (edgeOf_witnessTriangle_second hX t)) ≫
          (edgeFunctor hX y z).map ((hoCat.map (X.compSecond x y z)).map (hoCat.homMk a)) ≫
            eqToHom (congrArg HoPoint.mk (edgeOf_witnessTriangle_second hX t')).symm) =
      eqToHom (congrArg HoPoint.mk (edgeOf_witnessTriangle_composite hX t)) ≫
        (edgeFunctor hX x z).map ((hoCat.map (X.compComposite x y z)).map (hoCat.homMk a)) ≫
          eqToHom (congrArg HoPoint.mk (edgeOf_witnessTriangle_composite hX t')).symm := by
  obtain ⟨w, hw⟩ := HoPoint.exists_arrow_eq (hZ := (isMarked_cells hX).isPinned.segal 2)
    ((zeroArrow a).map (triplePins X x y z))
    (p := ⟨triangleOf (pinned (X.cells 1)) (witnessTriangle x y z t) 0 1 2⟩)
    (q := ⟨triangleOf (pinned (X.cells 1)) (witnessTriangle x y z t') 0 1 2⟩)
    (triangleOf_witnessTriangle t).symm (triangleOf_witnessTriangle t').symm
  refine (paste_eq_face (isMarked_cells hX).isPinned w ?_ ?_).trans ?_ <;>
      apply HoPoint.arrow_injective <;> rw [IsPinned.arrow_face, hw]
  · exact (arr_map_homMk hX _ _ (compFirst_comp_pairPins X x y z) a).symm.trans
      (HoPoint.arrow_eqToHom_comp_comp_eqToHom _ _ _).symm
  · exact (arr_map_homMk hX _ _ (compSecond_comp_pairPins X x y z) a).symm.trans
      (HoPoint.arrow_eqToHom_comp_comp_eqToHom _ _ _).symm
  · exact (arr_map_homMk hX _ _ (compComposite_comp_pairPins X x y z) a).symm.trans
      (HoPoint.arrow_eqToHom_comp_comp_eqToHom _ _ _).symm

/-- The composite cell of a class of arrows of witnesses. -/
theorem compIso_natural_homMk {t t' : (X.compSpace x y z).Obj}
    (a : ((X.compSpace x y z).homSpace t t').Obj) :
    horHom hX ((arrFunctor hX x y).map ((hoCat.map (X.compFirst x y z)).map (hoCat.homMk a)))
        ((arrFunctor hX y z).map ((hoCat.map (X.compSecond x y z)).map (hoCat.homMk a))) ≫
          (compIso hX t').hom =
      (compIso hX t).hom ≫
        (arrFunctor hX x z).map ((hoCat.map (X.compComposite x y z)).map (hoCat.homMk a)) := by
  exact horCell_comp_triangleIso _ _ _ _ _ _
    ((arrFunctor hX x y).map ((hoCat.map (X.compFirst x y z)).map (hoCat.homMk a)))
    ((arrFunctor hX y z).map ((hoCat.map (X.compSecond x y z)).map (hoCat.homMk a)))
    ((arrFunctor hX x z).map ((hoCat.map (X.compComposite x y z)).map (hoCat.homMk a)))
    (paste_witness hX a)

/-- **The composite arrows of witnesses are, naturally, the composites of their sides.** -/
theorem compIso_natural {t t' : (X.compSpace x y z).Obj} (u : hoCat.mk t ⟶ hoCat.mk t') :
    horHom hX ((arrFunctor hX x y).map ((hoCat.map (X.compFirst x y z)).map u))
        ((arrFunctor hX y z).map ((hoCat.map (X.compSecond x y z)).map u)) ≫ (compIso hX t').hom =
      (compIso hX t).hom ≫
        (arrFunctor hX x z).map ((hoCat.map (X.compComposite x y z)).map u) := by
  refine hoCat.hom_induction (P := fun {t t'} u =>
    horHom hX ((arrFunctor hX x y).map ((hoCat.map (X.compFirst x y z)).map u))
        ((arrFunctor hX y z).map ((hoCat.map (X.compSecond x y z)).map u)) ≫ (compIso hX t').hom =
      (compIso hX t).hom ≫
        (arrFunctor hX x z).map ((hoCat.map (X.compComposite x y z)).map u)) ?_ ?_ u
  · intro t
    refine (congrArg (· ≫ (compIso hX t).hom) ((congrArg₂ (horHom hX)
      ((congrArg (arrFunctor hX x y).map ((hoCat.map _).map_id _)).trans
        ((arrFunctor hX x y).map_id _))
      ((congrArg (arrFunctor hX y z).map ((hoCat.map _).map_id _)).trans
        ((arrFunctor hX y z).map_id _))).trans (horCell_id _ _))).trans ?_
    refine (Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg ((compIso hX t).hom ≫ ·) ?_))
    exact ((congrArg (arrFunctor hX x z).map ((hoCat.map _).map_id _)).trans
      ((arrFunctor hX x z).map_id _)).symm
  · intro t t' t'' f a ih
    exact natural_comp (fun t => (compIso hX t).hom)
      ((congrArg₂ (horHom hX)
        ((congrArg (arrFunctor hX x y).map ((hoCat.map _).map_comp _ _)).trans
          ((arrFunctor hX x y).map_comp _ _))
        ((congrArg (arrFunctor hX y z).map ((hoCat.map _).map_comp _ _)).trans
          ((arrFunctor hX y z).map_comp _ _))).trans (horCell_comp _ _ _ _).symm)
      ((congrArg (arrFunctor hX x z).map ((hoCat.map _).map_comp _ _)).trans
        ((arrFunctor hX x z).map_comp _ _)) ih (compIso_natural_homMk hX a)

end Functor

end FusionFieldTheory.Dualizable
