/-
A row of four vertices with outer vertices on a leg, as two rows of pinned edges.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.EdgeReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.StepPins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.EdgePath
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.StepMorphism
import Canon.Lemmas.HigherCat.InvertibleArrow

/-!
# The rows of a row of four vertices

Let the two outer vertices of a cell over four vertices lie on a leg with a given point over an
object.  Paths on the leg to that point pin the outer vertices at the object, so the
two ends of the cell are rows between the object and itself, with a cell between them that is
invertible on each outer side joined to a degenerate edge.  Its long side, read as an arrow on the
leg, is the long side of the cell with its two outer vertices, up to one isomorphism at each end.

## Main results

* `FusionFieldTheory.Handles.exists_stepRows`: **the rows, and the long side in the loops.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (pt isMarked_cells edgeFunctor arrFunctor pairPins objMark
  levelsMap
  objPoint_comp_placeInv placeInv curryMap_comp_placeInv)

noncomputable section

namespace FusionFieldTheory.Handles

open CosliceTwo SimplexFamily

/-- In a contractible space two points are joined by a path. -/
theorem exists_path_of_isWeakEquivalence_toUnit {Z : SSet.{0}} [SSet.KanComplex Z]
    (hZ : IsWeakEquivalence (toUnit Z)) (a b : Z _⦋0⦌) :
    ∃ ρ : Δ[1] ⟶ Z, intervalVertex 0 ≫ ρ = SSet.const a ∧
      intervalVertex 1 ≫ ρ = SSet.const b := by
  have : Subsingleton (SSet.π₀ (𝟙_ SSet.{0})) := ⟨fun x y ↦ by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
    rw [(subsingleton_vertices_of_isTerminal isTerminalTensorUnit).elim x y]⟩
  obtain ⟨e⟩ := Canon.nonempty_edge_of_π₀_mk_eq
    (hZ.bijective_mapπ₀.1 (Subsingleton.elim (SSet.mapπ₀ _ (SSet.π₀.mk a))
      (SSet.mapπ₀ _ (SSet.π₀.mk b))))
  exact ⟨SSet.yonedaEquiv.symm e.edge, intervalVertex_zero_comp_edge e,
    intervalVertex_one_comp_edge e⟩

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {N : ℕ} {a : SimplexCategoryᵒᵖ}

/-- The marks of a pinned point. -/
theorem marks_pinPoint {y : ((Y.obj (op ⦋N⦌)).obj a) _⦋0⦌} (P : VertexPaths y) :
    ((((marksLeg Y).app (op ⦋N⦌)).app a).app (op ⦋0⦌) (HigherCat.Bridge.pinPoint P) :
      Fin (N + 1) → levelPoint Y 0) = P.mark := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  refine (congrArg SSet.yonedaEquiv (hoPullback.mk_snd _ _ _ _ _)).trans ?_
  rfl

/-- The marks of a face of an end of a pinned edge of simplices. -/
theorem marksOf_end_pinPoint {y : ((Y.obj (op ⦋N⦌)).obj (op ⦋1⦌)) _⦋0⦌} (P : VertexPaths y)
    (i : Fin 2) :
    marksOf (a := N) ((((pinned Y).obj (op ⦋N⦌)).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) (HigherCat.Bridge.pinPoint P)) = P.mark :=
  (congrArg (fun f => f.app (op ⦋0⦌) (HigherCat.Bridge.pinPoint P))
    (((marksLeg Y).app (op ⦋N⦌)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)).trans
      (marks_pinPoint P)

/-- The vertex with a constant path as a map from the point. -/
theorem const_vertex {A B C : SSet.{0}} {f : A ⟶ C} {g : B ⟶ C} (x : A _⦋0⦌) (y : B _⦋0⦌)
    (h : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) y)
    (w : (SSet.const x : Δ[0] ⟶ A) ≫ f = SSet.const y ≫ g) :
    (SSet.const (hoPullback.vertex x y h) : Δ[0] ⟶ hoPullback f g) =
      hoPullback.mk (SSet.const x) (SSet.const y)
      ((SSet.const x : Δ[0] ⟶ A) ≫ f ≫ pathSpace.const C)
        (by simp only [Category.assoc, pathSpace.const_ev, Category.comp_id])
        (by simp only [Category.assoc, pathSpace.const_ev, Category.comp_id, w]) := by
  refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_const _).trans ?_)
  exact congrArg SSet.yonedaEquiv (hoPullback.lift_eq_mk (a := (SSet.const x : Δ[0] ⟶ A))
    (b := (SSet.const y : Δ[0] ⟶ B)) w)

/-- **A vertex is joined to every point along a path of its second part**, standing still in the
first part of a homotopy fibre product. -/
def straightPath {A B C : SSet.{0}} {f : A ⟶ C} {g : B ⟶ C} (x : A _⦋0⦌) (P : Δ[1] ⟶ B)
    (w₀ : (SSet.const x : Δ[0] ⟶ A) ≫ f = pathSpace.ofHom (P ≫ g) ≫ pathSpace.ev C 0) :
    Δ[1] ⟶ hoPullback f g :=
  hoPullback.mk (SSet.const x) P (MonoidalClosed.curry (intervalMin ≫ P ≫ g))
    (by
      have hz : (SSet.const x : Δ[0] ⟶ A) ≫ f = intervalVertex 0 ≫ P ≫ g :=
        w₀.trans (pathSpace.ofHom_ev _ _)
      rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
        reassoc_of% lift_const_zero_id_intervalMin,
        ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) x, Category.assoc, hz,
        ← Category.assoc, SSet.comp_const])
    (by rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
      reassoc_of% lift_const_one_id_intervalMin])

/-- The straight path starts at the vertex with a constant path. -/
theorem intervalVertex_zero_straightPath {A B C : SSet.{0}} {f : A ⟶ C} {g : B ⟶ C} (x : A _⦋0⦌)
    {y : B _⦋0⦌} (h : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) y) (P : Δ[1] ⟶ B)
    (h₀ : intervalVertex 0 ≫ P = SSet.const y)
    (w₀ : (SSet.const x : Δ[0] ⟶ A) ≫ f = pathSpace.ofHom (P ≫ g) ≫ pathSpace.ev C 0) :
    intervalVertex 0 ≫ straightPath x P w₀ = SSet.const (hoPullback.vertex x y h) := by
  have hz : (SSet.const x : Δ[0] ⟶ A) ≫ f = intervalVertex 0 ≫ P ≫ g :=
    w₀.trans (pathSpace.ofHom_ev _ _)
  refine (hoPullback.comp_mk _ _ _ _ _ _).trans (Eq.trans ?_
    (const_vertex x y h (by rw [hz, ← Category.assoc, h₀])).symm)
  refine hoPullback.mk_congr _ _ (SSet.comp_const _ _) h₀ ?_
  rw [pathSpace.vertex_zero_comp_curry_intervalMin, ← hz, Category.assoc]

/-- The straight path ends at the point with the path of the second part. -/
theorem intervalVertex_one_straightPath {A B C : SSet.{0}} {f : A ⟶ C} {g : B ⟶ C} (x : A _⦋0⦌)
    {y' : B _⦋0⦌} (P : Δ[1] ⟶ B) (h₁ : intervalVertex 1 ≫ P = SSet.const y')
    (w₀ : (SSet.const x : Δ[0] ⟶ A) ≫ f = pathSpace.ofHom (P ≫ g) ≫ pathSpace.ev C 0)
    (w₁ : (SSet.const y' : Δ[0] ⟶ B) ≫ g = pathSpace.ofHom (P ≫ g) ≫ pathSpace.ev C 1) :
    intervalVertex 1 ≫ straightPath x P w₀ =
      hoPullback.mk (SSet.const x) (SSet.const y') (pathSpace.ofHom (P ≫ g)) w₀ w₁ :=
  (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ (SSet.comp_const _ _) h₁
    (pathSpace.vertex_one_comp_curry_intervalMin _))

/-- The path of an end of a path of edges. -/
def edgeEndPath {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 1)} (γ : Δ[1] ⟶ Y.zeroSlice _⦋1⦌)
    (i : Fin 2) : Δ[1] ⟶ Y.obj (op (zeroIndex (n + 1))) :=
  (γ ≫ Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) ≫ inv (objLevel Y)

/-- **Edges joined by a path are the same morphism up to isomorphisms of their ends.** -/
theorem exists_iso_homOfEdge_of_path {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 1)}
    {e e' : (Y.zeroSlice _⦋1⦌) _⦋0⦌} (γ : Δ[1] ⟶ Y.zeroSlice _⦋1⦌)
    (h₀ : intervalVertex 0 ≫ γ = SSet.const e) (h₁ : intervalVertex 1 ≫ γ = SSet.const e')
    {x y x' y' : Y.Obj} (hs : edgeSource Y.zeroSlice e = Y.objZero x)
    (ht : edgeTarget Y.zeroSlice e = Y.objZero y) (hs' : edgeSource Y.zeroSlice e' = Y.objZero x')
    (ht' : edgeTarget Y.zeroSlice e' = Y.objZero y') :
    ∃ (i : hoCat.mk x' ≅ hoCat.mk x) (j : hoCat.mk y' ≅ hoCat.mk y),
      hoCat.homOfEdge e' hs' ht' ≫ j.hom = i.hom ≫ hoCat.homOfEdge e hs ht ∧
      (∃ (u₀ : intervalVertex 0 ≫ edgeEndPath γ 0 = SSet.const x)
        (u₁ : intervalVertex 1 ≫ edgeEndPath γ 0 = SSet.const x'),
        i.inv = pathHom (edgeEndPath γ 0) u₀ u₁) ∧
      ∃ (u₀ : intervalVertex 0 ≫ edgeEndPath γ 1 = SSet.const y)
        (u₁ : intervalVertex 1 ≫ edgeEndPath γ 1 = SSet.const y'),
        j.inv = pathHom (edgeEndPath γ 1) u₀ u₁ := by
  let end_ (i : Fin 2) : Δ[1] ⟶ Y.obj (op (zeroIndex (n + 1))) := edgeEndPath γ i
  have hend : ∀ {i j : Fin 2} {d : (Y.zeroSlice _⦋1⦌) _⦋0⦌} {z : Y.Obj},
      intervalVertex j ≫ γ = SSet.const d →
      (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) d = Y.objZero z →
      intervalVertex j ≫ end_ i = SSet.const z := fun {i j d z} hd hz => by
    rw [← cancel_mono (objLevel Y)]
    simp only [end_, edgeEndPath, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hd).trans
      ((SSet.const_comp _ _).trans ((congrArg SSet.const hz).trans (SSet.const_comp _ _).symm)))
  have hL : ∀ i, γ ≫ Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op =
      end_ i ≫ objLevel Y := fun i => by
    simp only [end_, edgeEndPath, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have sq := homOfEdge_comp_pathHom γ h₀ h₁ (end_ 0) (end_ 1) (hend h₀ hs) (hend h₁ hs')
    (hend h₀ ht) (hend h₁ ht') (hL 0) (hL 1) hs ht hs' ht'
  have := isIso_pathHom (end_ 0) (hend h₀ hs) (hend h₁ hs')
  have := isIso_pathHom (end_ 1) (hend h₀ ht) (hend h₁ ht')
  refine ⟨(asIso (pathHom (end_ 0) (hend h₀ hs) (hend h₁ hs'))).symm,
    (asIso (pathHom (end_ 1) (hend h₀ ht) (hend h₁ ht'))).symm, ?_,
    ⟨hend h₀ hs, hend h₁ hs', rfl⟩, ⟨hend h₀ ht, hend h₁ ht', rfl⟩⟩
  simp only [Iso.symm_hom, asIso_inv]
  rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
  exact sq.symm

/-- An isomorphism at an end of a path of edges reads an arrow at the object along the path: it
is the comparison of the arrows and the loops followed by the morphism of that end of the path,
backwards. -/
def IsReadAlong {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} {hX : IsCompleteNFoldSegal X}
    {x : X.Obj} {Y : NUpleSimplicialSpace.{0} (n + 1)} {L : (pt hX x ⟶ pt hX x) ⥤ hoCat Y}
    {T : X.homSpace x x ⟶ Y} (N : arrFunctor hX x x ⋙ L ≅ hoCat.map T)
    (γ : Δ[1] ⟶ Y.zeroSlice _⦋1⦌) (i : Fin 2) {t : pt hX x ⟶ pt hX x} {z : hoCat Y}
    (ι : L.obj t ≅ z) : Prop :=
  ∃ (a : (X.homSpace x x).Obj) (b : Y.Obj) (ht : (arrFunctor hX x x).obj (hoCat.mk a) = t)
    (hz : hoCat.mk b = z) (u₀ : intervalVertex 0 ≫ edgeEndPath γ i = SSet.const b)
    (u₁ : intervalVertex 1 ≫ edgeEndPath γ i = SSet.const (objMap T a)),
    ι.inv ≫ eqToHom (congrArg L.obj ht.symm) ≫ N.hom.app (hoCat.mk a) =
      eqToHom hz.symm ≫ pathHom (edgeEndPath γ i) u₀ u₁

/-- **An edge of arrows as a cell of pinned edges, read in the loops.** Its two ends are arrows
with the ends of its pins as edges and it gives the cell of its pins between them.  A reading of the
arrows as a map takes that cell to any edge joined to the image of the edge, up to isomorphisms. -/
theorem exists_arrows_of_pins {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {x : X.Obj} {Y : NUpleSimplicialSpace.{0} (n + 1)}
    {L : (pt hX x ⟶ pt hX x) ⥤ hoCat Y} (T : X.homSpace x x ⟶ Y)
    (N : arrFunctor hX x x ⋙ L ≅ hoCat.map T) (σ : ((X.homSpace x x).zeroSlice _⦋1⦌) _⦋0⦌)
    {E : (((pinned (X.cells 1)) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hE : ((pairPins X x x).app (op ⦋1⦌)).app (op ⦋0⦌) σ = E) {d : (Y.zeroSlice _⦋1⦌) _⦋0⦌}
    (hT : ((levelsMap T).app (op ⦋1⦌)).app (op ⦋0⦌) σ = d) :
    ∃ (t₁ t₂ : pt hX x ⟶ pt hX x) (σt : t₁ ⟶ t₂),
      t₁.edge = edgeSource (pinned (X.cells 1) _⦋1⦌) E ∧
      t₂.edge = edgeTarget (pinned (X.cells 1) _⦋1⦌) E ∧
      HoPoint.arrow (hZ := (isMarked_cells hX).isPinned.segal 1) σt = HoArrow.ofEdge E ∧
      ∀ {Z : NUpleSimplicialSpace.{0} (n + 1)} (S : Z ⟶ Y) (o : (Z.zeroSlice _⦋1⦌) _⦋0⦌)
        {z z' : Z.Obj} (hz : edgeSource Z.zeroSlice o = Z.objZero z)
        (hz' : edgeTarget Z.zeroSlice o = Z.objZero z') (γ : Δ[1] ⟶ Y.zeroSlice _⦋1⦌),
        intervalVertex 0 ≫ γ = SSet.const (((levelsMap S).app (op ⦋1⦌)).app (op ⦋0⦌) o) →
        intervalVertex 1 ≫ γ = SSet.const d →
        ∃ (ι₁ : L.obj t₁ ≅ (hoCat.map S).obj (hoCat.mk z))
          (ι₂ : L.obj t₂ ≅ (hoCat.map S).obj (hoCat.mk z')),
          L.map σt ≫ ι₂.hom = ι₁.hom ≫ (hoCat.map S).map (hoCat.homOfEdge o hz hz') ∧
            IsReadAlong N γ 0 ι₁ ∧ IsReadAlong N γ 1 ι₂ := by
  obtain ⟨a, ha⟩ := objZero_surjective (X.homSpace x x) (edgeSource _ σ)
  obtain ⟨a', ha'⟩ := objZero_surjective (X.homSpace x x) (edgeTarget _ σ)
  refine ⟨(arrFunctor hX x x).obj (hoCat.mk a), (arrFunctor hX x x).obj (hoCat.mk a'),
    (arrFunctor hX x x).map (hoCat.homOfEdge σ ha.symm ha'.symm), ?_, ?_, ?_, ?_⟩
  · exact (congrArg _ ha).trans ((edgeSource_map (pairPins X x x) σ).symm.trans (congrArg _ hE))
  · exact (congrArg _ ha').trans ((edgeTarget_map (pairPins X x x) σ).symm.trans (congrArg _ hE))
  · exact (arrow_edgeFunctor_map_homOfEdge hX σ ha.symm ha'.symm).trans
      (congrArg HoArrow.ofEdge hE)
  intro Z S o z z' hz hz' γ h₀ h₁
  obtain ⟨hs, ht, hS⟩ := exists_map_homOfEdge_levels S o hz hz'
  obtain ⟨hs', ht', hTm⟩ := exists_map_homOfEdge_levels T σ ha.symm ha'.symm
  obtain ⟨i, j, hij, ⟨u₀, u₁, hi⟩, v₀, v₁, hj⟩ := exists_iso_homOfEdge_of_path γ h₀
    (h₁.trans (congrArg SSet.const hT.symm)) hs ht hs' ht'
  refine ⟨N.app (hoCat.mk a) ≪≫ i, N.app (hoCat.mk a') ≪≫ j, ?_,
    ⟨a, _, rfl, rfl, u₀, u₁, ?_⟩, ⟨a', _, rfl, rfl, v₀, v₁, ?_⟩⟩
  rotate_left
  · refine Eq.trans ?_ (hi.trans (Category.id_comp _).symm)
    exact (Category.assoc _ _ _).trans ((congrArg (i.inv ≫ ·)
      ((congrArg (N.inv.app _ ≫ ·) (Category.id_comp _)).trans (Iso.inv_hom_id_app N _))).trans
        (Category.comp_id _))
  · refine Eq.trans ?_ (hj.trans (Category.id_comp _).symm)
    exact (Category.assoc _ _ _).trans ((congrArg (j.inv ≫ ·)
      ((congrArg (N.inv.app _ ≫ ·) (Category.id_comp _)).trans (Iso.inv_hom_id_app N _))).trans
        (Category.comp_id _))
  rw [hS]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((N.hom.naturality (hoCat.homOfEdge σ ha.symm ha'.symm)).trans
      (congrArg (N.hom.app _ ≫ ·) hTm)))).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (N.hom.app _ ≫ ·) hij).trans
    (Category.assoc _ _ _).symm)

variable {X : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X)

/-- An edge of a family of faces between given marks. -/
def rowArr (x : levelPoint (pinned (X.cells 1)) N) (μ : Fin (N + 1) → levelPoint (X.cells 1) 0)
    (hx : marksOf x = μ) {v w : Fin (N + 1)} (h : v ≤ w) :
    (⟨μ v⟩ : MarkedBicat (isMarked_cells hX)) ⟶ ⟨μ w⟩ where
  edge := (ofPoint x).edge h
  start_eq := (marksOf_levelMap (W := X.cells 1) (SimplexCategory.δ (1 : Fin 2)) _ 0).trans
    ((marksOf_levelMap (W := X.cells 1) (SimplexCategory.mkHom (twoChain h))
      x 0).trans (congrFun hx v))
  end_eq := (marksOf_levelMap (W := X.cells 1) (SimplexCategory.δ (0 : Fin 2)) _ 0).trans
    ((marksOf_levelMap (W := X.cells 1) (SimplexCategory.mkHom (twoChain h))
      x 1).trans (congrFun hx w))

/-- A face of the cells of a row is the face of the row. -/
theorem cells_map_placeInv {N M : ℕ} (θ : ⦋M⦌ ⟶ ⦋N⦌)
    (R : ((X.curry _⦋N⦌).obj (op intervalIndex)) _⦋0⦌) :
    (((X.cells 1).map θ.op).app (op ⦋1⦌)).app (op ⦋0⦌)
        (((placeInv X (op ⦋N⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) R) =
      ((placeInv X (op ⦋M⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
        (((X.curry.map θ.op).app (op intervalIndex)).app (op ⦋0⦌) R) :=
  (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌) R) (curryMap_comp_placeInv X θ.op)).symm

variable {F : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : F ⟶ X.curry _⦋0⦌}
  {c : (Functor.const _).obj Δ[0] ⟶ F} {u : X.Obj}
  (hu : c ≫ l = X.objPoint u ≫ (curryMap (𝟙 X)).app (op ⦋0⦌))

include hu in
/-- The point of the leg lies over the object. -/
theorem app_comp_app_eq_objPoint (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    c.app K ≫ l.app K = (X.objPoint u).app K := by
  refine (NatTrans.congr_app hu K).trans ?_
  rw [curryMap_id, NatTrans.id_app, Category.comp_id]

/-- The reading of an arrow at the object in the loops. -/
def arrLoopsIso : arrFunctor hX u u ⋙ legsLoops hX hu ≅ hoCat.map (toLegsHom (𝟙 X) hu hu) :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    (arrFunctor hX u u).asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _

section Side

variable {K : SimplexCategory} (side : ((X.curry _⦋1⦌).obj ((onePlace 0).op.obj (op K))) _⦋0⦌)
  (ρ₀ ρ₁ : Δ[1] ⟶ F.obj ((onePlace 0).op.obj (op K)))

/-- The pins of an arrow at the object whose paths run on the leg. -/
theorem pairPins_mk (w₀ : (SSet.const side : Δ[0] ⟶ _) ≫
      (Dualizable.arrowEnds X).app (op K) =
      pathSpace.ofHom (lift ρ₀ ρ₁ ≫ (l ⊗ₘ l).app ((onePlace 0).op.obj (op K))) ≫
        pathSpace.ev _ 0)
    (w₁ : 𝟙 Δ[0] ≫ (Dualizable.objPair X u u).app (op K) =
      pathSpace.ofHom (lift ρ₀ ρ₁ ≫ (l ⊗ₘ l).app ((onePlace 0).op.obj (op K))) ≫
        pathSpace.ev _ 1)
    (P : VertexPaths (Y := X.cells 1) (N := op ⦋1⦌) (a := op K)
      (((placeInv X (op ⦋1⦌)).app (op K)).app (op ⦋0⦌) side))
    (hm : ∀ v, P.mark v = objMark X u)
    (hp₀ : P.path (0 : Fin 2) = ρ₀ ≫ l.app _ ≫ (placeInv X (op ⦋0⦌)).app (op K))
    (hp₁ : P.path (1 : Fin 2) = ρ₁ ≫ l.app _ ≫ (placeInv X (op ⦋0⦌)).app (op K)) :
    ((pairPins X u u).app (op K)).app (op ⦋0⦌) (SSet.yonedaEquiv
      (hoPullback.mk (SSet.const side) (𝟙 Δ[0]) _ w₀ w₁ : Δ[0] ⟶
        (X.homSpace u u).zeroSlice.obj (op K))) = HigherCat.Bridge.pinPoint P := by
  let f : ((onePlace 0).op ⋙ X.curry _⦋1⦌).obj (op K) ⟶ _ := (Dualizable.arrowEnds X).app (op K)
  let g := (Dualizable.objPair X u u).app (op K)
  have hmap : (pairPins X u u).app (op K) = hoPullback.map (f := f) (g := g)
      (f' := ((vertexLeg (X.cells 1)).app (op ⦋1⦌)).app (op K))
      (g' := ((markLeg (X.cells 1)).app (op ⦋1⦌)).app (op K))
      ((placeInv X (op ⦋1⦌)).app (op K)) ((Dualizable.pairMark X u u).app (op K))
      ((Dualizable.endsInv X).app (op K))
      (congrArg (fun t => t.app (op K)) (Dualizable.ends_comp_endsInv X))
      (congrArg (fun t => t.app (op K)) (Dualizable.objPoints_comp_endsInv X u u)) := rfl
  rw [hmap]
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _
    (congrArg (fun t => t.app (op K)) (Dualizable.ends_comp_endsInv X))
    (congrArg (fun t => t.app (op K)) (Dualizable.objPoints_comp_endsInv X u u))).trans
      (hoPullback.hom_ext ?_ ?_ ?_) <;>
    simp only [HigherCat.Bridge.pinHom, hoPullback.mk_fst, hoPullback.mk_snd, hoPullback.mk_path]
  · exact SSet.const_comp _ _
  · refine vertexPower.hom_ext fun v : Fin 2 => ?_
    refine Eq.trans ?_ (congrArg (fun x => (SSet.const x : Δ[0] ⟶
      discrete.obj (levelPoint (X.cells 1) 0))) (hm v)).symm
    fin_cases v <;> rfl
  · refine (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom ?_)
    refine vertexPower.hom_ext fun v : Fin 2 => ?_
    fin_cases v
    · exact Eq.trans rfl hp₀.symm
    · exact Eq.trans rfl hp₁.symm

end Side

/-- The face of a cell over four vertices on two of them. -/
abbrev rowSide (R : ((X.curry _⦋3⦌).obj (op intervalIndex)) _⦋0⦌) {v w : Fin 4} (h : v ≤ w) :
    ((X.curry _⦋1⦌).obj (op intervalIndex)) _⦋0⦌ :=
  ((X.curry.map (SimplexCategory.mkHom (twoChain h)).op).app (op intervalIndex)).app (op ⦋0⦌) R

/-- A vertex of a cell over four vertices. -/
abbrev rowVertex (R : ((X.curry _⦋3⦌).obj (op intervalIndex)) _⦋0⦌) (v : Fin 4) :
    ((X.curry _⦋0⦌).obj (op intervalIndex)) _⦋0⦌ :=
  ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ v).op).app (op intervalIndex)).app (op ⦋0⦌) R

/-- The side of a triangle of a row is a side of the row. -/
theorem rowSide_eq_δ_map (R : ((X.curry _⦋3⦌).obj (op intervalIndex)) _⦋0⦌) {v w : Fin 4}
    (h : v ≤ w) (d : ⦋2⦌ ⟶ ⦋3⦌) (i : Fin 3) (h₀ : (SimplexCategory.δ i ≫ d).toOrderHom 0 = v)
    (h₁ : (SimplexCategory.δ i ≫ d).toOrderHom 1 = w) :
    rowSide R h = ((X.curry.δ i).app (op intervalIndex)).app (op ⦋0⦌)
      (((X.curry.map d.op).app (op intervalIndex)).app (op ⦋0⦌) R) :=
  (congrArg (fun t => (t.app (op intervalIndex)).app (op ⦋0⦌) R)
    ((congrArg (fun φ => X.curry.map (Quiver.Hom.op φ))
      (show SimplexCategory.mkHom (twoChain h) = SimplexCategory.δ i ≫ d from
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
          fin_cases j
          · exact h₀.symm
          · exact h₁.symm)))).trans (X.curry.map_comp d.op (SimplexCategory.δ i).op))).trans
    (NatTrans.comp_app_apply _ _ _ _)

include hu in
/-- The pins of a row whose outer vertices run on the leg to the object. -/
theorem exists_rowPins (R : ((X.curry _⦋3⦌).obj (op intervalIndex)) _⦋0⦌)
    (ρ₀ ρ₃ : Δ[1] ⟶ F.obj (op intervalIndex)) {z₀ z₃ : (F.obj (op intervalIndex)) _⦋0⦌}
    (hz₀ : (l.app (op intervalIndex)).app (op ⦋0⦌) z₀ = rowVertex R 0)
    (hz₃ : (l.app (op intervalIndex)).app (op ⦋0⦌) z₃ = rowVertex R 3)
    (hρ₀ : intervalVertex 0 ≫ ρ₀ = SSet.const z₀) (hρ₃ : intervalVertex 0 ≫ ρ₃ = SSet.const z₃)
    (hρ₀' : intervalVertex 1 ≫ ρ₀ = c.app (op intervalIndex))
    (hρ₃' : intervalVertex 1 ≫ ρ₃ = c.app (op intervalIndex))
    (Γ₁ Γ₃ : Δ[1] ⟶ (X.curry _⦋1⦌).obj (op intervalIndex))
    (hΓ₁ : intervalVertex 0 ≫ Γ₁ = SSet.const (rowSide R (by decide : (0 : Fin 4) ≤ 1)))
    (hΓ₃ : intervalVertex 0 ≫ Γ₃ = SSet.const (rowSide R (by decide : (2 : Fin 4) ≤ 3)))
    (c₁ c₃ : ((X.curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (hc₁ : intervalVertex 1 ≫ Γ₁ =
      SSet.const (((X.curry _⦋1⦌).map (toZero intervalIndex).op).app (op ⦋0⦌) c₁))
    (hc₃ : intervalVertex 1 ≫ Γ₃ =
      SSet.const (((X.curry _⦋1⦌).map (toZero intervalIndex).op).app (op ⦋0⦌) c₃)) :
    ∃ (Q : VertexPaths (Y := X.cells 1) (N := op ⦋3⦌) (a := op ⦋1⦌)
        (((placeInv X (op ⦋3⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) R))
      (m : CellFamily (isMarked_cells hX)
        (ofPoint (edgeSource (pinned (X.cells 1) _⦋3⦌) (HigherCat.Bridge.pinPoint Q)))
        (ofPoint (edgeTarget (pinned (X.cells 1) _⦋3⦌) (HigherCat.Bridge.pinPoint Q)))),
      (Q.mark (0 : Fin 4) = objMark X u ∧
        Q.path (0 : Fin 4) = ρ₀ ≫ l.app _ ≫ (placeInv X (op ⦋0⦌)).app (op ⦋1⦌)) ∧
      (Q.mark (3 : Fin 4) = objMark X u ∧
        Q.path (3 : Fin 4) = ρ₃ ≫ l.app _ ≫ (placeInv X (op ⦋0⦌)).app (op ⦋1⦌)) ∧
      m = CellFamily.ofEdge (HigherCat.Bridge.pinPoint Q) rfl rfl ∧
      IsIso (m.at_ (by decide : (0 : Fin 4) ≤ 1)) ∧
      IsIso (m.at_ (by decide : (2 : Fin 4) ≤ 3)) := by
  let K : (Fin 1 → SimplexCategory)ᵒᵖ := op intervalIndex
  have hcl := app_comp_app_eq_objPoint hu K
  -- the point of the cells
  let e : (((X.cells 1) _⦋3⦌) _⦋1⦌) _⦋0⦌ :=
    ((placeInv X (op ⦋3⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) R
  have hcm {M : ℕ} (θ : ⦋M⦌ ⟶ ⦋3⦌) := cells_map_placeInv θ R
  let π : Fin 4 → (Δ[1] ⟶ ((X.cells 1) _⦋0⦌) _⦋1⦌) := fun v =>
    (if v = 0 then ρ₀ else ρ₃) ≫ l.app K ≫ (placeInv X (op ⦋0⦌)).app (op ⦋1⦌)
  have hπ₀ : ∀ v, v = 0 ∨ v = 3 → intervalVertex 0 ≫ π v =
      SSet.const (vertexOf (N := op ⦋3⦌) (a := op ⦋1⦌) e v) := by
    rintro v (rfl | rfl) <;> simp only [π, if_true, if_neg (by decide : ¬(3 : Fin 4) = 0)]
    · refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hρ₀).trans
        ((SSet.const_comp _ _).trans (congrArg SSet.const ?_))))
      exact (congrArg (((placeInv X (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)) hz₀).trans (hcm _).symm
    · refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hρ₃).trans
        ((SSet.const_comp _ _).trans (congrArg SSet.const ?_))))
      exact (congrArg (((placeInv X (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)) hz₃).trans (hcm _).symm
  have hπ₁ : ∀ v, v = 0 ∨ v = 3 → intervalVertex 1 ≫ π v =
      SSet.const (degeneratePoint (op ⦋1⦌) (objMark X u)) := by
    have hend : ∀ ρ : Δ[1] ⟶ F.obj K, intervalVertex 1 ≫ ρ = c.app K →
        intervalVertex 1 ≫ ρ ≫ l.app K ≫ (placeInv X (op ⦋0⦌)).app (op ⦋1⦌) =
          SSet.const (degeneratePoint (op ⦋1⦌) (objMark X u)) := fun ρ hρ => by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hρ).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hcl).trans
          ((objPoint_comp_placeInv X u (op ⦋1⦌)).trans (congrArg SSet.const ?_)))))
      exact congrArg (((X.cells 1 _⦋0⦌).map _).app (op ⦋0⦌))
        (discreteVertexMap_app_zero id (objMark X u))
    rintro v (rfl | rfl) <;> simp only [π, if_true, if_neg (by decide : ¬(3 : Fin 4) = 0)]
    · exact hend ρ₀ hρ₀'
    · exact hend ρ₃ hρ₃'
  let J := (onePlace 0).obj ⦋0⦌
  have hzero : (X.curry _⦋1⦌).map (toZero intervalIndex).op =
      (X.curry _⦋1⦌).map (toZero J).op ≫
        (X.curry _⦋1⦌).map ((onePlace 0).map (SimplexCategory.σ (0 : Fin 1))).op := by
    rw [← Functor.map_comp, ← op_comp]
    exact congrArg (fun t => (X.curry _⦋1⦌).map (Quiver.Hom.op t)) (hom_zeroIndex_ext _ _)
  have hπz : ∀ (Γ : Δ[1] ⟶ (X.curry _⦋1⦌).obj K) {v w : Fin 4} (h : v ≤ w),
      intervalVertex 0 ≫ Γ = SSet.const (rowSide R h) →
      ∀ c' : ((X.curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌, intervalVertex 1 ≫ Γ =
          SSet.const (((X.curry _⦋1⦌).map (toZero intervalIndex).op).app (op ⦋0⦌) c') →
      SSet.π₀.mk ((((X.cells 1).map (SimplexCategory.mkHom (twoChain h)).op).app
          (op ⦋1⦌)).app (op ⦋0⦌) e) =
        SSet.π₀.mk (((X.cells 1 _⦋1⦌).σ (0 : Fin 1)).app (op ⦋0⦌)
          (((placeInv X (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
            (((X.curry _⦋1⦌).map (toZero J).op).app (op ⦋0⦌) c'))) := by
    intro Γ v w h h₀ c' h₁
    let P := (placeInv X (op ⦋1⦌)).app (op ⦋1⦌)
    have key := SSet.π₀.sound (edgeOfEndpoints (Γ ≫ P)
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ P) h₀)).trans (SSet.const_comp _ _))
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ P) h₁)).trans (SSet.const_comp _ _)))
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at key
    refine (congrArg SSet.π₀.mk (hcm _)).trans (key.trans (congrArg SSet.π₀.mk ?_))
    refine (congrArg (fun t => (P.app (op ⦋0⦌)) (t.app (op ⦋0⦌) c')) hzero).trans ?_
    exact congrArg (fun t => t.app (op ⦋0⦌) (((X.curry _⦋1⦌).map (toZero J).op).app (op ⦋0⦌) c'))
      ((placeInv X (op ⦋1⦌)).naturality (SimplexCategory.σ (0 : Fin 1)).op)
  obtain ⟨Q, m, hQ, hm, hi₁, hi₃⟩ := exists_pinnedStep hX e (fun _ => objMark X u) π hπ₀ hπ₁
    (hπz Γ₁ _ hΓ₁ c₁ hc₁) (hπz Γ₃ _ hΓ₃ c₃ hc₃)
  exact ⟨Q, m, hQ 0 (Or.inl rfl), hQ 3 (Or.inr rfl), hm, hi₁, hi₃⟩

/-- **The long side of a pinned row is the pins of the arrow at the object** with the paths of
its outer vertices. -/
theorem levelMap_pinPoint_eq_pairPins {K : SimplexCategory}
    (ρ₀ ρ₃ : Δ[1] ⟶ F.obj ((onePlace 0).op.obj (op K)))
    (side : ((X.curry _⦋1⦌).obj ((onePlace 0).op.obj (op K))) _⦋0⦌)
    {e : (((X.cells 1).obj (op ⦋3⦌)).obj (op K)) _⦋0⦌}
    (Q : VertexPaths (Y := X.cells 1) (N := op ⦋3⦌) (a := op K) e)
    (h₀ : Q.mark (0 : Fin 4) = objMark X u ∧
      Q.path (0 : Fin 4) = ρ₀ ≫ l.app _ ≫ (placeInv X (op ⦋0⦌)).app (op K))
    (h₃ : Q.mark (3 : Fin 4) = objMark X u ∧
      Q.path (3 : Fin 4) = ρ₃ ≫ l.app _ ≫ (placeInv X (op ⦋0⦌)).app (op K))
    (he : (((X.cells 1).map
        (SimplexCategory.mkHom (twoChain (by decide : (0 : Fin 4) ≤ 3))).op).app (op K)).app
          (op ⦋0⦌) e = ((placeInv X (op ⦋1⦌)).app (op K)).app (op ⦋0⦌) side)
    (w₀ : (SSet.const side : Δ[0] ⟶ _) ≫ (Dualizable.arrowEnds X).app (op K) =
      pathSpace.ofHom (lift ρ₀ ρ₃ ≫ (l ⊗ₘ l).app ((onePlace 0).op.obj (op K))) ≫
        pathSpace.ev _ 0)
    (w₁ : 𝟙 Δ[0] ≫ (Dualizable.objPair X u u).app (op K) =
      pathSpace.ofHom (lift ρ₀ ρ₃ ≫ (l ⊗ₘ l).app ((onePlace 0).op.obj (op K))) ≫
        pathSpace.ev _ 1) :
    (((pinned (X.cells 1)).map
        (SimplexCategory.mkHom (twoChain (by decide : (0 : Fin 4) ≤ 3))).op).app (op K)).app
          (op ⦋0⦌) (HigherCat.Bridge.pinPoint Q) =
      ((pairPins X u u).app (op K)).app (op ⦋0⦌) (SSet.yonedaEquiv
        (hoPullback.mk (SSet.const side) (𝟙 Δ[0]) _ w₀ w₁ :
          Δ[0] ⟶ (X.homSpace u u).zeroSlice.obj (op K))) := by
  let θ : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkHom (twoChain (by decide : (0 : Fin 4) ≤ 3))
  let P' : VertexPaths (Y := X.cells 1) (N := op ⦋1⦌) (a := op K)
      (((placeInv X (op ⦋1⦌)).app (op K)).app (op ⦋0⦌) side) :=
    ⟨fun v => Q.mark (θ.toOrderHom v), fun v => Q.path (θ.toOrderHom v), fun v => by
      refine (Q.path_start _).trans (congrArg SSet.const ?_)
      refine Eq.trans ?_ (congrArg ((((X.cells 1).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app
        (op K)).app (op ⦋0⦌)) he)
      exact (congrArg (fun t => (t.app (op K)).app (op ⦋0⦌) e) ((congrArg (X.cells 1).map
        (congrArg Quiver.Hom.op (SimplexCategory.const_comp _ θ v).symm)).trans
          ((X.cells 1).map_comp θ.op (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op))),
      fun v => Q.path_end _⟩
  exact (levelMap_pinPoint θ.op Q P' he (fun _ => rfl) (fun _ => rfl)).trans
    (pairPins_mk side ρ₀ ρ₃ w₀ w₁ P' (fun v : Fin 2 => by
      fin_cases v
      · exact h₀.1
      · exact h₃.1) h₀.2 h₃.2).symm

/-- The image on the leg of an arrow at the object whose paths run on the leg. -/
theorem toLegsHom_app_mk {K : SimplexCategory}
    (side : ((X.curry _⦋1⦌).obj ((onePlace 0).op.obj (op K))) _⦋0⦌)
    (P : Δ[1] ⟶ (F ⊗ F).obj ((onePlace 0).op.obj (op K)))
    (w₀ : (SSet.const side : Δ[0] ⟶ _) ≫ X.ends.app ((onePlace 0).op.obj (op K)) =
      pathSpace.ofHom (P ≫ (l ⊗ₘ l).app _) ≫ pathSpace.ev _ 0)
    (w₁ : 𝟙 Δ[0] ≫ (Dualizable.objPair X u u).app (op K) =
      pathSpace.ofHom (P ≫ (l ⊗ₘ l).app _) ≫ pathSpace.ev _ 1)
    (w₁' : (lift c c).app ((onePlace 0).op.obj (op K)) ≫ (l ⊗ₘ l).app _ =
      pathSpace.ofHom (P ≫ (l ⊗ₘ l).app _) ≫ pathSpace.ev _ 1) :
    ((toLegsHom (𝟙 X) hu hu).app ((onePlace 0).op.obj (op K))).app (op ⦋0⦌) (SSet.yonedaEquiv
        (hoPullback.mk (SSet.const side) (𝟙 Δ[0]) _ w₀ w₁ :
          Δ[0] ⟶ (X.homSpace u u).zeroSlice.obj (op K))) =
      SSet.yonedaEquiv (hoPullback.mk (SSet.const side) ((lift c c).app _) _ w₀ w₁' :
        Δ[0] ⟶ hoPullback (X.ends.app ((onePlace 0).op.obj (op K))) ((l ⊗ₘ l).app _)) := by
  have hg : lift (X.objPoint u) (X.objPoint u) ≫
      ((curryMap (𝟙 X)).app (op ⦋0⦌) ⊗ₘ (curryMap (𝟙 X)).app (op ⦋0⦌)) =
        lift c c ≫ (l ⊗ₘ l) := by
    ext : 1 <;> simp [hu]
  have hmap : (toLegsHom (𝟙 X) hu hu).app ((onePlace 0).op.obj (op K)) =
      hoPullback.map (f := (Dualizable.arrowEnds X).app (op K))
        (g := (Dualizable.objPair X u u).app (op K)) (f' := X.ends.app _) (g' := (l ⊗ₘ l).app _)
        (((curryMap (𝟙 X)).app (op ⦋1⦌)).app _) ((lift c c).app _)
        (((curryMap (𝟙 X)).app (op ⦋0⦌) ⊗ₘ (curryMap (𝟙 X)).app (op ⦋0⦌)).app _)
        (NatTrans.congr_app (ends_comp_tensorHom (𝟙 X)) ((onePlace 0).op.obj (op K)))
        (NatTrans.congr_app hg ((onePlace 0).op.obj (op K))) := rfl
  rw [hmap]
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ ?_ ?_ ?_)
  · rw [curryMap_id]
    exact Category.comp_id _
  · exact Category.id_comp _
  · refine (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom ?_)
    refine ((congrArg (fun t => (P ≫ (l ⊗ₘ l).app _) ≫ t)
      (NatTrans.congr_app (?_ : _ = 𝟙 (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌))
        ((onePlace 0).op.obj (op K)))).trans (Category.comp_id _))
    rw [curryMap_id, NatTrans.id_app, MonoidalCategory.id_tensorHom_id]

include hu in
/-- **The long side of a pinned row as an arrow at the object**, read in the loops as the long
side of the row with its two outer vertices. -/
theorem exists_longSide_arrows (R : ((X.curry _⦋3⦌).obj (op intervalIndex)) _⦋0⦌)
    (ρ₀ ρ₃ : Δ[1] ⟶ F.obj (op intervalIndex)) {z₀ z₃ : (F.obj (op intervalIndex)) _⦋0⦌}
    (hz₀ : (l.app (op intervalIndex)).app (op ⦋0⦌) z₀ = rowVertex R 0)
    (hz₃ : (l.app (op intervalIndex)).app (op ⦋0⦌) z₃ = rowVertex R 3)
    (hρ₀ : intervalVertex 0 ≫ ρ₀ = SSet.const z₀) (hρ₃ : intervalVertex 0 ≫ ρ₃ = SSet.const z₃)
    (hρ₀' : intervalVertex 1 ≫ ρ₀ = c.app (op intervalIndex))
    (hρ₃' : intervalVertex 1 ≫ ρ₃ = c.app (op intervalIndex))
    (Q : VertexPaths (Y := X.cells 1) (N := op ⦋3⦌) (a := op ⦋1⦌)
      (((placeInv X (op ⦋3⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) R))
    (hQ₀ : Q.mark (0 : Fin 4) = objMark X u ∧
      Q.path (0 : Fin 4) = ρ₀ ≫ l.app _ ≫ (placeInv X (op ⦋0⦌)).app (op ⦋1⦌))
    (hQ₃ : Q.mark (3 : Fin 4) = objMark X u ∧
      Q.path (3 : Fin 4) = ρ₃ ≫ l.app _ ≫ (placeInv X (op ⦋0⦌)).app (op ⦋1⦌)) :
    ∃ (t₁ t₂ : pt hX u ⟶ pt hX u) (σt : t₁ ⟶ t₂),
      (ofPoint (edgeSource (pinned (X.cells 1) _⦋3⦌) (HigherCat.Bridge.pinPoint Q))).edge
          (by decide : (0 : Fin 4) ≤ 3) = t₁.edge ∧
      (ofPoint (edgeTarget (pinned (X.cells 1) _⦋3⦌) (HigherCat.Bridge.pinPoint Q))).edge
          (by decide : (0 : Fin 4) ≤ 3) = t₂.edge ∧
      HoPoint.arrow (hZ := (isMarked_cells hX).isPinned.segal 1) σt = HoArrow.ofEdge
        ((((pinned (X.cells 1)).map (SimplexCategory.mkHom
          (twoChain (by decide : (0 : Fin 4) ≤ 3))).op).app (op ⦋1⦌)).app (op ⦋0⦌)
            (HigherCat.Bridge.pinPoint Q)) ∧
      ∀ {Z : NUpleSimplicialSpace.{0} 1} (S : Z ⟶ legsHom l l) (o : (Z.zeroSlice _⦋1⦌) _⦋0⦌)
        {x x' : Z.Obj} (hx : edgeSource Z.zeroSlice o = Z.objZero x)
        (hx' : edgeTarget Z.zeroSlice o = Z.objZero x'),
        (∀ hy, (S.app (op intervalIndex)).app (op ⦋0⦌) o =
          hoPullback.vertex (f := X.ends.app (op intervalIndex))
            (g := (l ⊗ₘ l).app (op intervalIndex)) (rowSide R (by decide : (0 : Fin 4) ≤ 3))
            (z₀, z₃) hy) →
        ∃ (ι₁ : (legsLoops hX hu).obj t₁ ≅ (hoCat.map S).obj (hoCat.mk x))
          (ι₂ : (legsLoops hX hu).obj t₂ ≅ (hoCat.map S).obj (hoCat.mk x')),
          (legsLoops hX hu).map σt ≫ ι₂.hom =
              ι₁.hom ≫ (hoCat.map S).map (hoCat.homOfEdge o hx hx') ∧
            ∃ w₀ : (SSet.const (rowSide R (by decide : (0 : Fin 4) ≤ 3)) : Δ[0] ⟶ _) ≫
                X.ends.app (op intervalIndex) = pathSpace.ofHom (lift ρ₀ ρ₃ ≫
                  (l ⊗ₘ l).app (op intervalIndex)) ≫ pathSpace.ev _ 0,
              IsReadAlong (arrLoopsIso hX hu)
                  (straightPath (rowSide R (by decide : (0 : Fin 4) ≤ 3)) (lift ρ₀ ρ₃) w₀ :
                    Δ[1] ⟶ (legsHom l l).zeroSlice _⦋1⦌) 0 ι₁ ∧
                IsReadAlong (arrLoopsIso hX hu)
                  (straightPath (rowSide R (by decide : (0 : Fin 4) ≤ 3)) (lift ρ₀ ρ₃) w₀ :
                    Δ[1] ⟶ (legsHom l l).zeroSlice _⦋1⦌) 1 ι₂ := by
  let K : (Fin 1 → SimplexCategory)ᵒᵖ := op intervalIndex
  have hcl := app_comp_app_eq_objPoint hu K
  let e : (((X.cells 1) _⦋3⦌) _⦋1⦌) _⦋0⦌ :=
    ((placeInv X (op ⦋3⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) R
  have hcm {M : ℕ} (θ : ⦋M⦌ ⟶ ⦋3⦌) := cells_map_placeInv θ R
  let h03 : (0 : Fin 4) ≤ 3 := by decide
  let side := rowSide R h03
  let P : Δ[1] ⟶ (F ⊗ F).obj K := lift ρ₀ ρ₃
  have hy : (X.ends.app K).app (op ⦋0⦌) side = ((l ⊗ₘ l).app K).app (op ⦋0⦌) (z₀, z₃) :=
    Prod.ext (((NatTrans.comp_app_apply _ _ _ _).symm.trans (congrArg
      (fun t => (t.app K).app (op ⦋0⦌) R) ((X.curry.map_comp _ _).symm.trans
        (congrArg (fun t => X.curry.map t) (show _ = (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0).op from
          congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _
            (OrderHom.ext _ _ (funext fun i => rfl)))))))).trans hz₀.symm)
      (((NatTrans.comp_app_apply _ _ _ _).symm.trans (congrArg
      (fun t => (t.app K).app (op ⦋0⦌) R) ((X.curry.map_comp _ _).symm.trans
        (congrArg (fun t => X.curry.map t) (show _ = (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3).op from
          congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _
            (OrderHom.ext _ _ (funext fun i => rfl)))))))).trans hz₃.symm)
  have hP₀ : intervalVertex 0 ≫ P = SSet.const (z₀, z₃) :=
    CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst ρ₀ ρ₃)).trans hρ₀))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd ρ₀ ρ₃)).trans hρ₃))
  have w₀ : (SSet.const side : Δ[0] ⟶ _) ≫ X.ends.app K =
      pathSpace.ofHom (P ≫ (l ⊗ₘ l).app K) ≫ pathSpace.ev _ 0 := by
    refine Eq.trans ?_ (pathSpace.ofHom_ev _ _).symm
    exact (SSet.const_comp _ _).trans ((congrArg SSet.const hy).trans
      ((SSet.const_comp _ _).symm.trans
      ((congrArg (· ≫ (l ⊗ₘ l).app K) hP₀.symm).trans (Category.assoc _ _ _))))
  have w₁ : 𝟙 Δ[0] ≫ (Dualizable.objPair X u u).app (op ⦋1⦌) =
      pathSpace.ofHom (P ≫ (l ⊗ₘ l).app K) ≫ pathSpace.ev _ 1 := by
    refine Eq.trans ((Category.id_comp _).trans (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_))
      ((Category.assoc _ _ _).trans (pathSpace.ofHom_ev _ _).symm :
        (intervalVertex 1 ≫ P) ≫ (l ⊗ₘ l).app K = _)
    · exact Eq.trans rfl (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (tensorHom_fst (l.app K) (l.app K))).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ l.app K) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
            (lift_fst ρ₀ ρ₃)).trans hρ₀'))).trans hcl)))).symm)
    · exact Eq.trans rfl (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (tensorHom_snd (l.app K) (l.app K))).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ l.app K) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
            (lift_snd ρ₀ ρ₃)).trans hρ₃'))).trans hcl)))).symm)
  let σ : ((X.homSpace u u).zeroSlice _⦋1⦌) _⦋0⦌ := SSet.yonedaEquiv
    (hoPullback.mk (SSet.const side) (𝟙 Δ[0]) _ w₀ w₁ :
      Δ[0] ⟶ (X.homSpace u u).zeroSlice.obj (op ⦋1⦌))
  let θ : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkHom (twoChain h03)
  have hside : (((pinned (X.cells 1)).map θ.op).app (op ⦋1⦌)).app (op ⦋0⦌)
      (HigherCat.Bridge.pinPoint Q) = ((pairPins X u u).app (op ⦋1⦌)).app (op ⦋0⦌) σ :=
    levelMap_pinPoint_eq_pairPins ρ₀ ρ₃ side Q hQ₀ hQ₃ (hcm θ) w₀ w₁
  let b : (F ⊗ F).obj K _⦋0⦌ := SSet.yonedaEquiv ((lift c c).app K)
  have hbb : (SSet.const b : Δ[0] ⟶ (F ⊗ F).obj K) = (lift c c).app K :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
  have hP₁ : intervalVertex 1 ≫ P = SSet.const b :=
    Eq.trans (CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst ρ₀ ρ₃)).trans
        (hρ₀'.trans (NatTrans.congr_app (lift_fst c c) K).symm)))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd ρ₀ ρ₃)).trans
        (hρ₃'.trans (NatTrans.congr_app (lift_snd c c) K).symm)))) hbb.symm
  have w₁' : (SSet.const b : Δ[0] ⟶ (F ⊗ F).obj K) ≫ (l ⊗ₘ l).app K =
      pathSpace.ofHom (P ≫ (l ⊗ₘ l).app K) ≫ pathSpace.ev _ 1 :=
    ((congrArg (· ≫ (l ⊗ₘ l).app K) hP₁.symm).trans (Category.assoc _ _ _)).trans
      (pathSpace.ofHom_ev _ _).symm
  let N := arrLoopsIso hX hu
  obtain ⟨t₁, t₂, σt, e₁', e₂', hσt, hloops⟩ := exists_arrows_of_pins hX (toLegsHom (𝟙 X) hu hu) N
    σ hside.symm ((toLegsHom_app_mk hu (K := ⦋1⦌) side P w₀ w₁ (hbb ▸ w₁')).trans
      (congrArg SSet.yonedaEquiv (hoPullback.mk_congr _ _ rfl hbb.symm rfl)))
  refine ⟨t₁, t₂, σt, (edgeSource_map ((pinned (X.cells 1)).map θ.op) _).symm.trans e₁'.symm,
    (edgeTarget_map ((pinned (X.cells 1)).map θ.op) _).symm.trans e₂'.symm, hσt, ?_⟩
  intro Z S o x x' hx hx' ho
  obtain ⟨ι₁, ι₂, hι, k₁, k₂⟩ := hloops S o hx hx' (straightPath side P w₀)
    ((intervalVertex_zero_straightPath side hy P hP₀ w₀).trans
      (congrArg SSet.const (ho hy).symm))
    ((intervalVertex_one_straightPath side P hP₁ w₀ w₁').trans
      (SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)).symm)
  exact ⟨ι₁, ι₂, hι, w₀, k₁, k₂⟩

/-- The cells of pins of a row between the rows of their two ends. -/
abbrev rowCells {e : (((X.cells 1) _⦋3⦌) _⦋1⦌) _⦋0⦌}
    (Q : VertexPaths (Y := X.cells 1) (N := op ⦋3⦌) (a := op ⦋1⦌) e) :
    CellFamily (isMarked_cells hX)
      (ofPoint (edgeSource (pinned (X.cells 1) _⦋3⦌) (HigherCat.Bridge.pinPoint Q)))
      (ofPoint (edgeTarget (pinned (X.cells 1) _⦋3⦌) (HigherCat.Bridge.pinPoint Q))) :=
  CellFamily.ofEdge (HigherCat.Bridge.pinPoint Q) rfl rfl

/-- The marks of either row of pins whose outer vertices are pinned at the object. -/
theorem marksOf_end_rowPins {e : (((X.cells 1) _⦋3⦌) _⦋1⦌) _⦋0⦌}
    (Q : VertexPaths (Y := X.cells 1) (N := op ⦋3⦌) (a := op ⦋1⦌) e)
    (h₀ : Q.mark (0 : Fin 4) = objMark X u) (h₃ : Q.mark (3 : Fin 4) = objMark X u) (i : Fin 2) :
    marksOf (a := 3) ((((pinned (X.cells 1)).obj (op ⦋3⦌)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) (HigherCat.Bridge.pinPoint Q)) =
      ![objMark X u, Q.mark (1 : Fin 4), Q.mark (2 : Fin 4), objMark X u] :=
  (marksOf_end_pinPoint Q i).trans (funext fun v : Fin 4 => by
    fin_cases v
    · exact h₀
    · rfl
    · rfl
    · exact h₃)

include hu in
/-- **The rows of a row of four vertices.** See the module's doc. -/
theorem exists_stepRows (R : ((X.curry _⦋3⦌).obj (op intervalIndex)) _⦋0⦌)
    (ρ₀ ρ₃ : Δ[1] ⟶ F.obj (op intervalIndex)) {z₀ z₃ : (F.obj (op intervalIndex)) _⦋0⦌}
    (hz₀ : (l.app (op intervalIndex)).app (op ⦋0⦌) z₀ = rowVertex R 0)
    (hz₃ : (l.app (op intervalIndex)).app (op ⦋0⦌) z₃ = rowVertex R 3)
    (hρ₀ : intervalVertex 0 ≫ ρ₀ = SSet.const z₀) (hρ₃ : intervalVertex 0 ≫ ρ₃ = SSet.const z₃)
    (hρ₀' : intervalVertex 1 ≫ ρ₀ = c.app (op intervalIndex))
    (hρ₃' : intervalVertex 1 ≫ ρ₃ = c.app (op intervalIndex))
    (Γ₁ Γ₃ : Δ[1] ⟶ (X.curry _⦋1⦌).obj (op intervalIndex))
    (hΓ₁ : intervalVertex 0 ≫ Γ₁ = SSet.const (rowSide R (by decide : (0 : Fin 4) ≤ 1)))
    (hΓ₃ : intervalVertex 0 ≫ Γ₃ = SSet.const (rowSide R (by decide : (2 : Fin 4) ≤ 3)))
    (c₁ c₃ : ((X.curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (hc₁ : intervalVertex 1 ≫ Γ₁ =
      SSet.const (((X.curry _⦋1⦌).map (toZero intervalIndex).op).app (op ⦋0⦌) c₁))
    (hc₃ : intervalVertex 1 ≫ Γ₃ =
      SSet.const (((X.curry _⦋1⦌).map (toZero intervalIndex).op).app (op ⦋0⦌) c₃)) :
    ∃ (Q : VertexPaths (Y := X.cells 1) (N := op ⦋3⦌) (a := op ⦋1⦌)
        (((placeInv X (op ⦋3⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) R))
      (t₁ t₂ : pt hX u ⟶ pt hX u)
      (θ₁ : (⟨(ofPoint (edgeSource (pinned (X.cells 1) _⦋3⦌)
          (HigherCat.Bridge.pinPoint Q))).edge (by decide : (0 : Fin 4) ≤ 3)⟩ :
        HoPoint ((isMarked_cells hX).isPinned.segal 1)) ≅ t₁.point)
      (θ₂ : (⟨(ofPoint (edgeTarget (pinned (X.cells 1) _⦋3⦌)
          (HigherCat.Bridge.pinPoint Q))).edge (by decide : (0 : Fin 4) ≤ 3)⟩ :
        HoPoint ((isMarked_cells hX).isPinned.segal 1)) ≅ t₂.point)
      (σt : t₁ ⟶ t₂),
      (Q.mark (0 : Fin 4) = objMark X u ∧
        Q.path (0 : Fin 4) = ρ₀ ≫ l.app _ ≫ (placeInv X (op ⦋0⦌)).app (op ⦋1⦌)) ∧
      (Q.mark (3 : Fin 4) = objMark X u ∧
        Q.path (3 : Fin 4) = ρ₃ ≫ l.app _ ≫ (placeInv X (op ⦋0⦌)).app (op ⦋1⦌)) ∧
      IsIso ((rowCells hX Q).at_ (by decide : (0 : Fin 4) ≤ 1)) ∧
      IsIso ((rowCells hX Q).at_ (by decide : (2 : Fin 4) ≤ 3)) ∧
      θ₁.hom ≫ σt = (rowCells hX Q).at_ (by decide : (0 : Fin 4) ≤ 3) ≫ θ₂.hom ∧
      ((∃ e, θ₁ = eqToIso e) ∧ ∃ e, θ₂ = eqToIso e) ∧
      ∀ {Z : NUpleSimplicialSpace.{0} 1} (S : Z ⟶ legsHom l l) (o : (Z.zeroSlice _⦋1⦌) _⦋0⦌)
        {x x' : Z.Obj} (hx : edgeSource Z.zeroSlice o = Z.objZero x)
        (hx' : edgeTarget Z.zeroSlice o = Z.objZero x'),
        (∀ hy, (S.app (op intervalIndex)).app (op ⦋0⦌) o =
          hoPullback.vertex (f := X.ends.app (op intervalIndex))
            (g := (l ⊗ₘ l).app (op intervalIndex)) (rowSide R (by decide : (0 : Fin 4) ≤ 3))
            (z₀, z₃) hy) →
        ∃ (ι₁ : (legsLoops hX hu).obj t₁ ≅ (hoCat.map S).obj (hoCat.mk x))
          (ι₂ : (legsLoops hX hu).obj t₂ ≅ (hoCat.map S).obj (hoCat.mk x')),
          (legsLoops hX hu).map σt ≫ ι₂.hom =
              ι₁.hom ≫ (hoCat.map S).map (hoCat.homOfEdge o hx hx') ∧
            ∃ w₀ : (SSet.const (rowSide R (by decide : (0 : Fin 4) ≤ 3)) : Δ[0] ⟶ _) ≫
                X.ends.app (op intervalIndex) = pathSpace.ofHom (lift ρ₀ ρ₃ ≫
                  (l ⊗ₘ l).app (op intervalIndex)) ≫ pathSpace.ev _ 0,
              IsReadAlong (arrLoopsIso hX hu)
                  (straightPath (rowSide R (by decide : (0 : Fin 4) ≤ 3)) (lift ρ₀ ρ₃) w₀ :
                    Δ[1] ⟶ (legsHom l l).zeroSlice _⦋1⦌) 0 ι₁ ∧
                IsReadAlong (arrLoopsIso hX hu)
                  (straightPath (rowSide R (by decide : (0 : Fin 4) ≤ 3)) (lift ρ₀ ρ₃) w₀ :
                    Δ[1] ⟶ (legsHom l l).zeroSlice _⦋1⦌) 1 ι₂ := by
  obtain ⟨Q, m, hQ₀, hQ₃, rfl, hi₁, hi₃⟩ := exists_rowPins hX hu R ρ₀ ρ₃ hz₀ hz₃ hρ₀ hρ₃ hρ₀'
    hρ₃' Γ₁ Γ₃ hΓ₁ hΓ₃ c₁ c₃ hc₁ hc₃
  obtain ⟨t₁, t₂, σt, e₁, e₂, hσt, hloops⟩ := exists_longSide_arrows hX hu R ρ₀ ρ₃ hz₀ hz₃ hρ₀
    hρ₃ hρ₀' hρ₃' Q hQ₀ hQ₃
  refine ⟨Q, t₁, t₂, eqToIso (congrArg HoPoint.mk e₁), eqToIso (congrArg HoPoint.mk e₂), σt,
    hQ₀, hQ₃, hi₁, hi₃, ?_, ⟨⟨_, rfl⟩, _, rfl⟩, hloops⟩
  rw [eqToIso.hom, eqToIso.hom]
  refine (comp_eqToHom_of_arrow_eq (congrArg HoPoint.mk e₁) (congrArg HoPoint.mk e₂) ?_).symm
  exact (HoPoint.arrow_edgeHom _ _ _).trans hσt.symm

end FusionFieldTheory.Handles
