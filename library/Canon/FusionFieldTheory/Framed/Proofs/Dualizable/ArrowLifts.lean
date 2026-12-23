/-
Edges of a fold Segal space with ends near two objects as arrows between them.
-/
import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.FusionFieldTheory.Framed.Proofs.Converse.ArrowClasses
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowEdges
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.Lemmas.HigherCat.SegalInverse

/-!
# Lifts of edges to spaces of arrows

In a complete fold Segal space, an edge whose ends lie in the path components of two objects is
the edge of an arrow between them, in every level, and two morphisms with one component of edges
differ by isomorphisms of their ends.

* `FusionFieldTheory.Dualizable.arrCell`: the cell under an arrow.
* `FusionFieldTheory.Dualizable.exists_homSpace_point`, `exists_arrow_of_cell`: the lifts.
* `FusionFieldTheory.Dualizable.exists_iso_of_arrowClass_eq`: the isomorphisms.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge NUpleSimplicialSpace
open CobordismGeneral.Algebras CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart

namespace FusionFieldTheory.Dualizable

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsCompleteNFoldSegal X)

include hX in
/-- A point of a level with first index `⦋0⦌` lies in the component of the degenerate object of any
of its vertices. -/
theorem π₀_mk_eq_toZero {K : Fin (n + 1) → SimplexCategory} (hK : K 0 = ⦋0⦌)
    (u : zeroIndex (n + 1) ⟶ K) (z : (X.obj (op K)) _⦋0⦌) {x : X.Obj}
    (h : SSet.π₀.mk ((X.map u.op).app (op ⦋0⦌) z) = SSet.π₀.mk (X := X.core) x) :
    SSet.π₀.mk z = SSet.π₀.mk ((X.map (toZero K).op).app (op ⦋0⦌) x) := by
  refine (CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (hX.1.2 0) u
    (fun m hm => absurd hm (Fin.not_lt_zero m)) rfl hK).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine h.trans (congrArg SSet.π₀.mk ?_)
  rw [← NatTrans.comp_app_apply, ← X.map_comp, ← op_comp,
    hom_zeroIndex_ext (u ≫ toZero K) (𝟙 _), op_id, X.map_id]
  rfl

include hX in
/-- An edge of any level with ends in the components of two objects lies over a point of the
space of arrows between them. -/
theorem exists_homSpace_point {x y : X.Obj} {K : Fin n → SimplexCategory}
    (e : ((X.curry _⦋1⦌).obj (op K)) _⦋0⦌)
    (v : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, K))
    (h : ∀ i : Fin 2, SSet.π₀.mk (X := X.core) ((X.map v.op).app (op ⦋0⦌)
      (((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op K)).app (op ⦋0⦌) e)) =
        SSet.π₀.mk (![x, y] i)) :
    ∃ p : ((X.homSpace x y).obj (op K)) _⦋0⦌,
      ((TensorCat.TCPresentation.homSpaceArrow X x y).app (op K)).app (op ⦋0⦌) p = e := by
  let Z := (X.curry _⦋0⦌).obj (op K)
  have : SSet.KanComplex Z := hX.2.1 _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op K)) := kanComplex_tensor Z Z
  let pt₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have c : ∀ z : Z _⦋0⦌, z = (SSet.const z : Δ[0] ⟶ Z).app (op ⦋0⦌) pt₀ := fun z => by simp
  obtain ⟨t, ht, -⟩ := hoPullback.exists_app_fst_eq_of_π₀_mk_eq
    (f := (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op K))
    (g := (lift (X.objPoint x) (X.objPoint y)).app (op K)) e
    pt₀ (π₀_mk_prod_eq ((π₀_mk_eq_toZero hX rfl v _ (h 0)).trans (congrArg SSet.π₀.mk (c _)))
      ((π₀_mk_eq_toZero hX rfl v _ (h 1)).trans (congrArg SSet.π₀.mk (c _))))
  exact ⟨t, ht⟩

/-- Two morphisms with one component of edges differ by isomorphisms of their ends. -/
theorem exists_iso_of_arrowClass_eq {x y x' y' : X.Obj} (f : hoCat.mk x ⟶ hoCat.mk y)
    (f' : hoCat.mk x' ⟶ hoCat.mk y') (h : arrowClass hX f = arrowClass hX f') :
    ∃ (u : hoCat.mk x' ≅ hoCat.mk x) (v : hoCat.mk y ≅ hoCat.mk y'),
      f' = u.hom ≫ f ≫ v.hom := by
  obtain ⟨e, he⟩ := SSet.π₀.mk_surjective (arrowClass hX f)
  obtain ⟨p, q, hp₀, hp₁, hq₀, hq₁, rfl⟩ := exists_pathPoint_eq hX f he.symm
  obtain ⟨p', q', hp'₀, hp'₁, hq'₀, hq'₁, rfl⟩ := exists_pathPoint_eq hX f' (h.symm.trans he.symm)
  let Z := X.zeroSlice
  let s := (Z.σ 0).app (op ⦋0⦌) (edgeSource Z e)
  let t := (Z.σ 0).app (op ⦋0⦌) (edgeTarget Z e)
  have app : ∀ {a b c : ℕ} (α : ⦋a⦌ ⟶ ⦋b⦌) (β : ⦋b⦌ ⟶ ⦋c⦌) (w : (Z _⦋c⦌) _⦋0⦌),
      (Z.map α.op).app (op ⦋0⦌) ((Z.map β.op).app (op ⦋0⦌) w) =
        (Z.map (α ≫ β).op).app (op ⦋0⦌) w := fun α β w => by
    rw [op_comp, Z.map_comp]
    rfl
  have keep : ∀ {j : Fin 3} {l : Fin 2},
      SimplexCategory.δ (n := 1) j ≫ SimplexCategory.σ l = 𝟙 _ →
        (Z.δ j).app (op ⦋0⦌) ((Z.σ l).app (op ⦋0⦌) e) = e := fun hjl => by
    refine (app _ _ e).trans ?_
    rw [hjl, op_id, Z.map_id]
    rfl
  have hs : (Z.δ 2).app (op ⦋0⦌) ((Z.σ (0 : Fin 2)).app (op ⦋0⦌) e) = s := by
    refine (app _ _ e).trans (Eq.trans ?_ (app _ _ e).symm)
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋1⦌ => (Z.map θ.op).app (op ⦋0⦌) e) (by decide)
  have ht : (Z.δ 0).app (op ⦋0⦌) ((Z.σ (1 : Fin 2)).app (op ⦋0⦌) e) = t := by
    refine (app _ _ e).trans (Eq.trans ?_ (app _ _ e).symm)
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋1⦌ => (Z.map θ.op).app (op ⦋0⦌) e) (by decide)
  have src : ∀ {a : (Z _⦋0⦌) _⦋0⦌} {γ : Δ[1] ⟶ Z _⦋0⦌}, intervalVertex 0 ≫ γ = SSet.const a →
      intervalVertex 0 ≫ γ = SSet.const (edgeSource Z ((Z.σ 0).app (op ⦋0⦌) a)) :=
    fun w => w.trans (congrArg SSet.const (mapSpace.edgeSource_σ Z _).symm)
  have tgt : ∀ {a : (Z _⦋0⦌) _⦋0⦌} {γ : Δ[1] ⟶ Z _⦋0⦌}, intervalVertex 0 ≫ γ = SSet.const a →
      intervalVertex 0 ≫ γ = SSet.const (edgeTarget Z ((Z.σ 0).app (op ⦋0⦌) a)) :=
    fun w => w.trans (congrArg SSet.const (mapSpace.edgeTarget_σ Z _).symm)
  have hu := isIso_homMk_pathPoint_σ (x := x') (y := x) (edgeSource Z e) p' p
    (src hp'₀) hp'₁ (tgt hp₀) hp₁
  have hv := isIso_homMk_pathPoint_σ (x := y) (y := y') (edgeTarget Z e) q q'
    (src hq₀) hq₁ (tgt hq'₀) hq'₁
  refine ⟨@asIso _ _ _ _ _ hu, @asIso _ _ _ _ _ hv, ?_⟩
  rw [asIso_hom, asIso_hom, homMk_pathPoint_comp _ (keep (by decide)) ht (keep (by decide))
      p q q' hp₀ hp₁ hq₀ hq₁ (tgt hq'₀) hq'₁ (src hq₀) hp₀ hq'₀,
    homMk_pathPoint_comp _ hs (keep (by decide)) (keep (by decide)) p' p q'
      (src hp'₀) hp'₁ (tgt hp₀) hp₁ hq'₀ hq'₁ hp₀ hp'₀ hq'₀]

section Cells

variable {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsCompleteNFoldSegal X)

/-- The cell of 1-morphisms under an arrow. -/
noncomputable def arrCell {x y : X.Obj} (p : (X.homSpace x y).Obj) : levelPoint (X.cells 1) 1 :=
  mapPoint (pinnedι (X.cells 1)) ((arrFunctor hX x y).obj (hoCat.mk p)).edge

/-- Arrows in one path component lie over cells in one path component. -/
theorem π₀_arrCell_eq {x y : X.Obj} {p q : (X.homSpace x y).Obj}
    (h : SSet.π₀.mk (X := (X.homSpace x y).core) p = SSet.π₀.mk q) :
    SSet.π₀.mk (arrCell hX p) = SSet.π₀.mk (arrCell hX q) := by
  refine ((congrArg SSet.π₀.mk (mapPoint_pinnedι_arrFunctor hX x y p)).trans ?_).trans
    (congrArg SSet.π₀.mk (mapPoint_pinnedι_arrFunctor hX x y q)).symm
  exact π₀_mk_app_eq ((placeInv X (op ⦋1⦌)).app (op ⦋0⦌))
    (π₀_mk_app_eq (hoPullback.fst _ _) (π₀_mk_app_eq ((X.homSpace x y).map (toZero _).op) h))

/-- A cell of 1-morphisms with ends in the components of two objects is the edge under an arrow
between them. -/
theorem exists_arrow_of_cell (φ : levelPoint (X.cells 1) 1) {x y : X.Obj}
    (h : ∀ i : Fin 2, SSet.π₀.mk (X := X.core)
      (markObj X (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) φ)) = SSet.π₀.mk (![x, y] i)) :
    ∃ p : (X.homSpace x y).Obj, arrCell hX p = φ := by
  let K := (onePlace n).obj ⦋0⦌
  let v : zeroIndex (n + 2) ⟶ (consFunctor (n + 1)).obj (⦋0⦌, K) :=
    markIndexHom n ≫ (cellPlaceIso (n := n) ⦋0⦌ ⦋0⦌).inv
  obtain ⟨t, ht⟩ := exists_homSpace_point hX (x := x) (y := y)
    ((placeMap X (op ⦋1⦌) (op ⦋0⦌)).app (op ⦋0⦌) φ) v fun i => by
      refine Eq.trans (congrArg SSet.π₀.mk ?_) (h i)
      refine (congrArg ((X.map v.op).app (op ⦋0⦌)) (congrArg (fun g => g.app (op ⦋0⦌) φ)
        (map_comp_placeMap X (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (op ⦋0⦌))).symm).trans ?_
      refine (congrArg (fun g => g.app (op ⦋0⦌) (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) φ))
        (X.map_comp (cellPlaceIso (n := n) ⦋0⦌ ⦋0⦌).hom.op v.op)).symm.trans ?_
      exact congrArg (fun w => (X.map (Quiver.Hom.op w)).app (op ⦋0⦌)
        (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) φ))
        ((Category.assoc (markIndexHom n) _ _).trans ((congrArg (markIndexHom n ≫ ·)
          (Iso.inv_hom_id _)).trans (Category.comp_id _)))
  obtain ⟨p, rfl⟩ := objZero_surjective (X.homSpace x y) t
  refine ⟨p, (mapPoint_pinnedι_arrFunctor hX x y p).trans
    ((congrArg (((placeInv X (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) ht).trans ?_)⟩
  exact congrArg (fun g => g.app (op ⦋0⦌) φ)
    (X.mapIso (cellPlaceIso (n := n) ⦋1⦌ ⦋0⦌).op).hom_inv_id

end Cells

end FusionFieldTheory.Dualizable
