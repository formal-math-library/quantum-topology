/-
Composable triples in the homotopy bicategory.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Witness
import Canon.Lemmas.HigherCat.TripleSpace

/-!
# The associator at a composable triple

A composable triple of arrows is a pinned tetrahedron whose faces are the pinned triangles of
its four witnesses, so the comparisons at the four witnesses differ by the associator.

* `HigherFusion.bracket_faces_associator`: the statement for a tetrahedron of marked edges.
* `HigherFusion.pinTriple`, `pinTriple_δ_three` and the like: triples as tetrahedra.
* `HigherFusion.namedCompIso_associator`: the comparisons at the witnesses of a triple.
-/

universe v

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open CobordismGeneral.Algebras BraidedDualizability
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace HigherFusion

section Marked

variable {W : SimplicialObject (SimplicialObject SSet.{v})} {S : Type v}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c d : MarkedBicat h}

/-- The image of an equality cell is an equality cell. -/
theorem face_eqToHom_cell {k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) {x y : levelPoint W k} (e : x = y)
    {x' y' : levelPoint W l} (hx : levelMap θ x = x') (hy : levelMap θ y = y') :
    h.isPinned.face θ hx hy (eqToHom (congrArg HoPoint.mk e)) =
      eqToHom (congrArg HoPoint.mk (hx.symm.trans ((congrArg (levelMap θ) e).trans hy))) := by
  subst e hx hy
  simp only [eqToHom_refl]
  exact h.isPinned.face_id θ rfl

/-- The bracket at a face of a simplex is the bracket in the simplex. -/
theorem bracket_face {N : ℕ} {ω : levelPoint W N} {ω' : levelPoint W 2} {i j k : Fin (N + 1)}
    (hij : i ≤ j) (hjk : j ≤ k) (tri : triangleOf W ω i j k = triangleOf W ω' 0 1 2)
    (e₂ : edgeOf W ω i j = edgeOf W ω' 0 1) (e₀ : edgeOf W ω j k = edgeOf W ω' 1 2)
    (e₁ : edgeOf W ω i k = edgeOf W ω' 0 2) {f : MarkedArr h a b} {g : MarkedArr h b c}
    (α : h.isPinned.Cell (edgeOf W ω' 0 1) f.edge)
    (β : h.isPinned.Cell (edgeOf W ω' 1 2) g.edge) :
    bracket hij hjk (eqToHom (congrArg HoPoint.mk e₂) ≫ α)
        (eqToHom (congrArg HoPoint.mk e₀) ≫ β) =
      eqToHom (congrArg HoPoint.mk e₁) ≫
        bracket (i := (0 : Fin 3)) (j := 1) (k := 2) (by decide) (by decide) α β := by
  rw [← paste_bracket (hij' := (by decide : (0 : Fin 3) ≤ 1))
    (hjk' := (by decide : (1 : Fin 3) ≤ 2)) (eqToHom (congrArg HoPoint.mk e₂))
    (eqToHom (congrArg HoPoint.mk e₀)) α β,
    paste_eq_face h.isPinned (eqToHom (congrArg HoPoint.mk tri))
        (face_eqToHom_cell (h := h) _ tri _ _)
      (face_eqToHom_cell (h := h) _ tri _ _), face_eqToHom_cell (h := h) _ tri]

variable {N : ℕ} {ω : levelPoint W N} {i j k l : Fin (N + 1)} {f : MarkedArr h a b}
  {g : MarkedArr h b c} {q : MarkedArr h c d} {p : MarkedArr h a c} {r : MarkedArr h b d}
  {t : MarkedArr h a d}

/-- The cell of a face: a named long side goes to the composite of named short sides. -/
def faceCell (hij : i ≤ j) (hjk : j ≤ k) (e₂ : edgeOf W ω i j = f.edge)
    (e₀ : edgeOf W ω j k = g.edge) (e₁ : edgeOf W ω i k = p.edge) :
    p.point ⟶ (compArr f g).point :=
  eqToHom (congrArg HoPoint.mk e₁.symm) ≫
    bracket hij hjk (eqToHom (congrArg HoPoint.mk e₂)) (eqToHom (congrArg HoPoint.mk e₀))

/-- **The cells of the four faces of a tetrahedron differ by the associator.** -/
theorem bracket_faces_associator (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l)
    (ef : edgeOf W ω i j = f.edge) (eg : edgeOf W ω j k = g.edge) (eq : edgeOf W ω k l = q.edge)
    (ep : edgeOf W ω i k = p.edge) (er : edgeOf W ω j l = r.edge)
    (et : edgeOf W ω i l = t.edge) :
    faceCell (hij.trans hjk) hkl ep eq et ≫
        horCell (faceCell hij hjk ef eg ep) (𝟙 q.point) ≫ (assocIso f g q).hom =
      faceCell hij (hjk.trans hkl) ef er et ≫
        horCell (𝟙 f.point) (faceCell hjk hkl eg eq er) := by
  simp only [faceCell, Category.assoc]
  refine congrArg (eqToHom (congrArg HoPoint.mk et.symm) ≫ ·) ?_
  rw [← Category.assoc, bracket_horCell, bracket_horCell, eqToHom_trans_assoc, eqToHom_trans_assoc]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact bracket_bracket_associator hij hjk hkl _ _ _

/-- The cells of the four faces of a tetrahedron, with the whiskerings of the bicategory. -/
theorem faceCell_associator {f : a ⟶ b} {g : b ⟶ c} {q : c ⟶ d} {p : a ⟶ c} {r : b ⟶ d}
    {t : a ⟶ d} {F₂ : p ⟶ f ≫ g} {F₁ : t ⟶ p ≫ q} {F₀ : r ⟶ g ≫ q} {F : t ⟶ f ≫ r}
    (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l)
    (ef : edgeOf W ω i j = f.edge) (eg : edgeOf W ω j k = g.edge) (eq : edgeOf W ω k l = q.edge)
    (ep : edgeOf W ω i k = p.edge) (er : edgeOf W ω j l = r.edge)
    (et : edgeOf W ω i l = t.edge) (h₂ : F₂ = faceCell hij hjk ef eg ep)
    (h₁ : F₁ = faceCell (hij.trans hjk) hkl ep eq et) (h₀ : F₀ = faceCell hjk hkl eg eq er)
    (h₃ : F = faceCell hij (hjk.trans hkl) ef er et) :
    F₁ ≫ F₂ ▷ q ≫ (α_ f g q).hom = F ≫ f ◁ F₀ := by
  subst h₂ h₁ h₀ h₃
  exact bracket_faces_associator hij hjk hkl ef eg eq ep er et

end Marked

section Triples

variable {n : ℕ} (X : NUpleSimplicialSpace.{v} (n + 2))

open MonoidalCategory in
/-- Quadruples of objects of the levels, as families over the four vertices of a tetrahedron. -/
def tetraVerticesBack :
    (onePlace n).op ⋙ (X.curry _⦋0⦌ ⊗ (X.curry _⦋0⦌ ⊗ (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌))) ⟶
      (vertexRows ((X.cells 1) _⦋0⦌)).obj (op ⦋3⦌) where
  app b := vertexPower.lift (op ⦋3⦌) fun v : Fin 4 =>
    ![fst _ _ ≫ (cellsLevel X (op ⦋0⦌)).app b,
      (snd _ _ ≫ fst _ _) ≫ (cellsLevel X (op ⦋0⦌)).app b,
      (snd _ _ ≫ snd _ _ ≫ fst _ _) ≫ (cellsLevel X (op ⦋0⦌)).app b,
      (snd _ _ ≫ snd _ _ ≫ snd _ _) ≫ (cellsLevel X (op ⦋0⦌)).app b] v
  naturality b b' ψ := vertexPower.hom_ext fun (v : Fin 4) => by
    have e := (cellsLevel X (op ⦋0⦌)).naturality ψ
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋3⦌) _ v)).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (vertexPower.map_π (a := op ⦋3⦌) _ v)).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) (vertexPower.lift_π (a := op ⦋3⦌) _ v))))).symm))
    fin_cases v
    · exact (congrArg (fst _ _ ≫ ·) e)
    · exact (congrArg ((snd _ _ ≫ fst _ _) ≫ ·) e)
    · exact (congrArg ((snd _ _ ≫ snd _ _ ≫ fst _ _) ≫ ·) e)
    · exact (congrArg ((snd _ _ ≫ snd _ _ ≫ snd _ _) ≫ ·) e)

/-- The spaces of composable triples, inside the pinned tetrahedra. -/
def pinTriple (x y z w : X.Obj) :
    (X.tripleSpace x y z w).zeroSlice ⟶ (pinned (X.cells 1)).obj (op ⦋3⦌) :=
  hoPullbackFunctor.map
    (f := Functor.whiskerLeft (onePlace n).op X.vertices₃)
    (g := Functor.whiskerLeft (onePlace n).op
      (lift (X.objPoint x) (lift (X.objPoint y) (lift (X.objPoint z) (X.objPoint w)))))
    (f' := (vertexLeg (X.cells 1)).app (op ⦋3⦌)) (g' := (markLeg (X.cells 1)).app (op ⦋3⦌))
    (cellsLevel X (op ⦋3⦌))
    (marksPoint X (a := 3) ![levelObject x, levelObject y, levelObject z, levelObject w])
    (tetraVerticesBack X)
    (by
      refine NatTrans.ext (funext fun b => vertexPower.hom_ext fun (v : Fin 4) => ?_)
      refine ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋3⦌) _ v))).trans ?_
      fin_cases v
      · exact curry_map_comp_cellsLevel X (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0).op b
      · exact curry_map_comp_cellsLevel X (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1).op b
      · exact curry_map_comp_cellsLevel X (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2).op b
      · exact curry_map_comp_cellsLevel X (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3).op b)
    (by
      refine NatTrans.ext (funext fun b => vertexPower.hom_ext fun (v : Fin 4) => ?_)
      refine ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋3⦌) _ v))).trans ?_
      fin_cases v
      · exact (objPoint_comp_cellsLevel X x b).trans (marksPoint_comp_π X (a := 3)
          ![levelObject x, levelObject y, levelObject z, levelObject w] b 0).symm
      · exact (objPoint_comp_cellsLevel X y b).trans (marksPoint_comp_π X (a := 3)
          ![levelObject x, levelObject y, levelObject z, levelObject w] b 1).symm
      · exact (objPoint_comp_cellsLevel X z b).trans (marksPoint_comp_π X (a := 3)
          ![levelObject x, levelObject y, levelObject z, levelObject w] b 2).symm
      · exact (objPoint_comp_cellsLevel X w b).trans (marksPoint_comp_π X (a := 3)
          ![levelObject x, levelObject y, levelObject z, levelObject w] b 3).symm)

/-- The pinned tetrahedron of a triple has the face opposite its last vertex. -/
theorem pinTriple_δ_three (x y z w : X.Obj) :
    pinTriple X x y z w ≫ (pinned (X.cells 1)).map (SimplexCategory.δ (3 : Fin 4)).op =
      zeroSliceMap' (X.tripleFace₃ x y z w) ≫ pinComp X x y z := by
  refine NatTrans.ext (funext fun b => ?_)
  change (pinTriple X x y z w).app b ≫ ((pinned (X.cells 1)).map _).app b =
    (zeroSliceMap' (X.tripleFace₃ x y z w)).app b ≫ (pinComp X _ _ _).app b
  dsimp only [pinTriple, pinComp, tripleFace₃, hoPullbackFunctor.map, zeroSliceMap', Bridge.pinned,
    hoPullbackRows, Functor.whiskerLeft_app]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.map_congr _ _ ?_ ?_ ?_
  · exact (curry_map_comp_cellsLevel X (SimplexCategory.δ (3 : Fin 4)).op b).symm
  · refine ((SSet.const_comp _ _).trans (congrArg SSet.const (funext fun (v : Fin 3) => ?_))).trans
      (Category.id_comp _).symm
    fin_cases v <;> rfl
  · refine vertexPower.hom_ext fun (v : Fin 3) => ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋2⦌) _ v))).symm)
    fin_cases v
    all_goals exact vertexPower.lift_π (a := op ⦋3⦌) _ _
  all_goals
    rw [← NatTrans.comp_app, ← NatTrans.comp_app]
    congr 1
    all_goals ext : 1
    all_goals simp [vertices₃, SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp]
    all_goals rfl

/-- The pinned tetrahedron of a triple has the face opposite its third vertex. -/
theorem pinTriple_δ_two (x y z w : X.Obj) :
    pinTriple X x y z w ≫ (pinned (X.cells 1)).map (SimplexCategory.δ (2 : Fin 4)).op =
      zeroSliceMap' (X.tripleFace₂ x y z w) ≫ pinComp X x y w := by
  refine NatTrans.ext (funext fun b => ?_)
  change (pinTriple X x y z w).app b ≫ ((pinned (X.cells 1)).map _).app b =
    (zeroSliceMap' (X.tripleFace₂ x y z w)).app b ≫ (pinComp X _ _ _).app b
  dsimp only [pinTriple, pinComp, tripleFace₂, hoPullbackFunctor.map, zeroSliceMap', Bridge.pinned,
    hoPullbackRows, Functor.whiskerLeft_app]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.map_congr _ _ ?_ ?_ ?_
  · exact (curry_map_comp_cellsLevel X (SimplexCategory.δ (2 : Fin 4)).op b).symm
  · refine ((SSet.const_comp _ _).trans (congrArg SSet.const (funext fun (v : Fin 3) => ?_))).trans
      (Category.id_comp _).symm
    fin_cases v <;> rfl
  · refine vertexPower.hom_ext fun (v : Fin 3) => ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋2⦌) _ v))).symm)
    fin_cases v
    all_goals exact vertexPower.lift_π (a := op ⦋3⦌) _ _
  all_goals
    rw [← NatTrans.comp_app, ← NatTrans.comp_app]
    congr 1
    all_goals ext : 1
    all_goals simp [vertices₃, SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp]
    all_goals rfl

/-- The pinned tetrahedron of a triple has the face opposite its second vertex. -/
theorem pinTriple_δ_one (x y z w : X.Obj) :
    pinTriple X x y z w ≫ (pinned (X.cells 1)).map (SimplexCategory.δ (1 : Fin 4)).op =
      zeroSliceMap' (X.tripleFace₁ x y z w) ≫ pinComp X x z w := by
  refine NatTrans.ext (funext fun b => ?_)
  change (pinTriple X x y z w).app b ≫ ((pinned (X.cells 1)).map _).app b =
    (zeroSliceMap' (X.tripleFace₁ x y z w)).app b ≫ (pinComp X _ _ _).app b
  dsimp only [pinTriple, pinComp, tripleFace₁, hoPullbackFunctor.map, zeroSliceMap', Bridge.pinned,
    hoPullbackRows, Functor.whiskerLeft_app]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.map_congr _ _ ?_ ?_ ?_
  · exact (curry_map_comp_cellsLevel X (SimplexCategory.δ (1 : Fin 4)).op b).symm
  · refine ((SSet.const_comp _ _).trans (congrArg SSet.const (funext fun (v : Fin 3) => ?_))).trans
      (Category.id_comp _).symm
    fin_cases v <;> rfl
  · refine vertexPower.hom_ext fun (v : Fin 3) => ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋2⦌) _ v))).symm)
    fin_cases v
    all_goals exact vertexPower.lift_π (a := op ⦋3⦌) _ _
  all_goals
    rw [← NatTrans.comp_app, ← NatTrans.comp_app]
    congr 1
    all_goals ext : 1
    all_goals simp [vertices₃, SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp]
    all_goals rfl

/-- The pinned tetrahedron of a triple has the face opposite its first vertex. -/
theorem pinTriple_δ_zero (x y z w : X.Obj) :
    pinTriple X x y z w ≫ (pinned (X.cells 1)).map (SimplexCategory.δ (0 : Fin 4)).op =
      zeroSliceMap' (X.tripleFace₀ x y z w) ≫ pinComp X y z w := by
  refine NatTrans.ext (funext fun b => ?_)
  change (pinTriple X x y z w).app b ≫ ((pinned (X.cells 1)).map _).app b =
    (zeroSliceMap' (X.tripleFace₀ x y z w)).app b ≫ (pinComp X _ _ _).app b
  dsimp only [pinTriple, pinComp, tripleFace₀, hoPullbackFunctor.map, zeroSliceMap', Bridge.pinned,
    hoPullbackRows, Functor.whiskerLeft_app]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.map_congr _ _ ?_ ?_ ?_
  · exact (curry_map_comp_cellsLevel X (SimplexCategory.δ (0 : Fin 4)).op b).symm
  · refine ((SSet.const_comp _ _).trans (congrArg SSet.const (funext fun (v : Fin 3) => ?_))).trans
      (Category.id_comp _).symm
    fin_cases v <;> rfl
  · refine vertexPower.hom_ext fun (v : Fin 3) => ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋2⦌) _ v))).symm)
    fin_cases v
    all_goals exact vertexPower.lift_π (a := op ⦋3⦌) _ _
  all_goals
    rw [← NatTrans.comp_app, ← NatTrans.comp_app]
    congr 1
    all_goals ext : 1
    all_goals simp [vertices₃, SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp]
    all_goals rfl

variable {X}

/-- The pinned triangle of a witness. -/
def witnessTriangle {x y z : X.Obj} (t : (X.compSpace x y z).Obj) :
    levelPoint (pinned (X.cells 1)) 2 :=
  ((pinComp X x y z).app (op ⦋0⦌)).app (op ⦋0⦌) ((X.compSpace x y z).objZero t)

/-- The pinned tetrahedron of a composable triple. -/
def tripleTetrahedron {x y z w : X.Obj} (t : (X.tripleSpace x y z w).Obj) :
    levelPoint (pinned (X.cells 1)) 3 :=
  ((pinTriple X x y z w).app (op ⦋0⦌)).app (op ⦋0⦌) ((X.tripleSpace x y z w).objZero t)

/-- Maps commute with the points of objects in the zero slice. -/
theorem zeroSliceMap'_objZero {m : ℕ} {Y Z : NUpleSimplicialSpace.{v} (m + 1)} (φ : Y ⟶ Z)
    (t : Y.Obj) : ((zeroSliceMap' φ).app (op ⦋0⦌)).app (op ⦋0⦌) (Y.objZero t) =
      Z.objZero (objMap φ t) :=
  congrArg (fun e => e.app (op ⦋0⦌) t)
    (φ.naturality (toZero ((consFunctor m).obj (⦋0⦌, zeroIndex m))).op)

/-- The faces of the tetrahedron of a triple are the triangles of its witnesses. -/
theorem levelMap_tripleTetrahedron {x y z w x' y' z' : X.Obj} {θ : ⦋2⦌ ⟶ ⦋3⦌}
    {F : X.tripleSpace x y z w ⟶ X.compSpace x' y' z'}
    (hF : pinTriple X x y z w ≫ (pinned (X.cells 1)).map θ.op =
      zeroSliceMap' F ≫ pinComp X x' y' z')
    (t : (X.tripleSpace x y z w).Obj) :
    levelMap θ (tripleTetrahedron t) = witnessTriangle (objMap F t) := by
  refine (congrArg (fun e => (e.app (op ⦋0⦌)).app (op ⦋0⦌)
    ((X.tripleSpace x y z w).objZero t)) hF).trans ?_
  exact congrArg (((pinComp X x' y' z').app (op ⦋0⦌)).app (op ⦋0⦌)) (zeroSliceMap'_objZero F t)

variable (hX : IsCompleteNFoldSegal X) {x y z : X.Obj}

/-- The pinned triangle of a witness is its point among the triangles. -/
theorem point_witnessPoints (t : (X.compSpace x y z).Obj) :
    ((witnessPoints hX x y z).obj (hoCat.mk t)).point = witnessTriangle t :=
  rfl

/-- **The comparison at a witness that is a face of a simplex**, as a cell of the simplex. -/
theorem pointFunctor_map_namedCompIso {f : (X.homSpace x y).Obj} {g : (X.homSpace y z).Obj}
    {p : (X.homSpace x z).Obj} {t : (X.compSpace x y z).Obj}
    (hf : objMap (X.compFirst x y z) t = f) (hg : objMap (X.compSecond x y z) t = g)
    (hp : objMap (X.compComposite x y z) t = p) {N : ℕ} {ω : levelPoint (pinned (X.cells 1)) N}
    {i j k : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k)
    (tri : triangleOf (pinned (X.cells 1)) ω i j k = witnessTriangle t) :
    ∃ (e₂ : edgeOf (pinned (X.cells 1)) ω i j = ((markedHom hX x y).obj (hoCat.mk f)).edge)
      (e₀ : edgeOf (pinned (X.cells 1)) ω j k = ((markedHom hX y z).obj (hoCat.mk g)).edge)
      (e₁ : edgeOf (pinned (X.cells 1)) ω i k = ((markedHom hX x z).obj (hoCat.mk p)).edge),
      (namedCompIso hX hf hg hp).hom = faceCell hij hjk e₂ e₀ e₁ := by
  subst hf hg hp
  have t₂ : edgeOf (pinned (X.cells 1)) ω i j = edgeOf _ (witnessTriangle t) 0 1 :=
    (IsPinned.levelMap_δ_two ω i j k).symm.trans ((congrArg _ tri).trans (levelMap_δ_two_self _))
  have t₀ : edgeOf (pinned (X.cells 1)) ω j k = edgeOf _ (witnessTriangle t) 1 2 :=
    (IsPinned.levelMap_δ_zero ω hij hjk).symm.trans
      ((congrArg _ tri).trans (levelMap_δ_zero_self _))
  have t₁ : edgeOf (pinned (X.cells 1)) ω i k = edgeOf _ (witnessTriangle t) 0 2 :=
    (IsPinned.levelMap_δ_one ω hij hjk).symm.trans
      ((congrArg _ tri).trans (levelMap_δ_one_self _))
  refine ⟨t₂.trans (edgeOf_triangle_first _ (witnessPoints_δ_two hX x y z) _),
    t₀.trans (edgeOf_triangle_second _ (witnessPoints_δ_zero hX x y z) _),
    t₁.trans (edgeOf_triangle_long _ (witnessPoints_δ_one hX x y z) _), ?_⟩
  simp only [namedCompIso, eqToIso_refl, Iso.trans_refl, Iso.refl_trans]
  refine (pointFunctor_map_triangleCompIsoApp (witnessPoints hX x y z)
    (witnessPoints_δ_two hX x y z) (witnessPoints_δ_zero hX x y z)
    (witnessPoints_δ_one hX x y z) (hoCat.mk t)).trans ?_
  have e := bracket_face (h := isMarked_levelCells hX.1.1) (f := (markedHom hX x y).obj _)
    (g := (markedHom hX y z).obj _) hij hjk
    (tri.trans (triangleOf_self _).symm) t₂ t₀ t₁
    (eqToHom (congrArg HoPoint.mk (edgeOf_triangle_first _ (witnessPoints_δ_two hX x y z) _)))
    (eqToHom (congrArg HoPoint.mk (edgeOf_triangle_second _ (witnessPoints_δ_zero hX x y z) _)))
  simp only [eqToHom_trans] at e
  simp only [faceCell, triangleBracket]
  refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) e.symm)
  exact (eqToHom_trans_assoc _ _ _).symm

/-- **The comparisons at the four witnesses of a composable triple differ by the associator.** -/
theorem namedCompIso_associator {x y z w : X.Obj} (t : (X.tripleSpace x y z w).Obj)
    {f : (X.homSpace x y).Obj} {g : (X.homSpace y z).Obj} {q : (X.homSpace z w).Obj}
    {p : (X.homSpace x z).Obj} {r : (X.homSpace y w).Obj} {c : (X.homSpace x w).Obj}
    (h₃f : objMap (X.compFirst x y z) (objMap (X.tripleFace₃ x y z w) t) = f)
    (h₃g : objMap (X.compSecond x y z) (objMap (X.tripleFace₃ x y z w) t) = g)
    (h₃p : objMap (X.compComposite x y z) (objMap (X.tripleFace₃ x y z w) t) = p)
    (h₂f : objMap (X.compFirst x y w) (objMap (X.tripleFace₂ x y z w) t) = f)
    (h₂r : objMap (X.compSecond x y w) (objMap (X.tripleFace₂ x y z w) t) = r)
    (h₂c : objMap (X.compComposite x y w) (objMap (X.tripleFace₂ x y z w) t) = c)
    (h₁p : objMap (X.compFirst x z w) (objMap (X.tripleFace₁ x y z w) t) = p)
    (h₁q : objMap (X.compSecond x z w) (objMap (X.tripleFace₁ x y z w) t) = q)
    (h₁c : objMap (X.compComposite x z w) (objMap (X.tripleFace₁ x y z w) t) = c)
    (h₀g : objMap (X.compFirst y z w) (objMap (X.tripleFace₀ x y z w) t) = g)
    (h₀q : objMap (X.compSecond y z w) (objMap (X.tripleFace₀ x y z w) t) = q)
    (h₀r : objMap (X.compComposite y z w) (objMap (X.tripleFace₀ x y z w) t) = r) :
    (namedCompIso hX h₁p h₁q h₁c).hom ≫
        (namedCompIso hX h₃f h₃g h₃p).hom ▷ (markedHom hX z w).obj (hoCat.mk q) ≫
          (α_ ((markedHom hX x y).obj (hoCat.mk f)) ((markedHom hX y z).obj (hoCat.mk g))
            ((markedHom hX z w).obj (hoCat.mk q))).hom =
      (namedCompIso hX h₂f h₂r h₂c).hom ≫
        (markedHom hX x y).obj (hoCat.mk f) ◁ (namedCompIso hX h₀g h₀q h₀r).hom := by
  have hθ : ∀ (i j k : Fin 4) (v : Fin 4), SimplexCategory.mkOfLeComp i (i ⊔ j) (i ⊔ j ⊔ k)
      le_sup_left le_sup_left = SimplexCategory.δ v →
      triangleOf (pinned (X.cells 1)) (tripleTetrahedron t) i j k =
        levelMap (SimplexCategory.δ v) (tripleTetrahedron t) := fun i j k v e =>
    congrArg (fun θ => levelMap θ (tripleTetrahedron t)) e
  obtain ⟨a₂, a₀, a₁, ha⟩ := pointFunctor_map_namedCompIso hX h₃f h₃g h₃p
    (by decide : (0 : Fin 4) ≤ 1) (by decide : (1 : Fin 4) ≤ 2)
    ((hθ 0 1 2 3 (by decide)).trans (levelMap_tripleTetrahedron (pinTriple_δ_three X x y z w) t))
  obtain ⟨b₂, b₀, b₁, hb⟩ := pointFunctor_map_namedCompIso hX h₁p h₁q h₁c
    (by decide : (0 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3)
    ((hθ 0 2 3 1 (by decide)).trans (levelMap_tripleTetrahedron (pinTriple_δ_one X x y z w) t))
  obtain ⟨c₂, c₀, c₁, hc⟩ := pointFunctor_map_namedCompIso hX h₂f h₂r h₂c
    (by decide : (0 : Fin 4) ≤ 1) (by decide : (1 : Fin 4) ≤ 3)
    ((hθ 0 1 3 2 (by decide)).trans (levelMap_tripleTetrahedron (pinTriple_δ_two X x y z w) t))
  obtain ⟨d₂, d₀, d₁, hd⟩ := pointFunctor_map_namedCompIso hX h₀g h₀q h₀r
    (by decide : (1 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3)
    ((hθ 1 2 3 0 (by decide)).trans (levelMap_tripleTetrahedron (pinTriple_δ_zero X x y z w) t))
  exact faceCell_associator (h := isMarked_levelCells hX.1.1) _ _ _ a₂ a₀ b₀ a₁ c₀ b₁ ha hb hd hc

end Triples

end HigherFusion

end
