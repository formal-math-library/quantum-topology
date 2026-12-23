/-
The vector of a moved cut surface at a row of a step, from equations of paths.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.RowReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.MovedVectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.ReadPaths

/-!
# Vectors at the rows of a step from paths

A cell carried to the hub and moved to a row of a step is read at the row along the reading of
its long side.  A cell from the long side to a second arrow and a comparison of that arrow in
the loops give a second vector of the same cell, which is the first as soon as the two moves agree
in the loops; for cells of paths this is an equation of paths.

## Main results

* `FusionFieldTheory.Handles.IsReadAlong.map_eq_of_paths`: **cells of paths, read.**
* `FusionFieldTheory.Handles.Tower.StepRows.read_movedPart_eq`: **the vectors agree.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat
open HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart TensorCat
open FusionFieldTheory.Dualizable (pt isMarked_cells arrFunctor pairPins)
open scoped CategoryTheory.Bicategory

universe w v v₁

noncomputable section

namespace FusionFieldTheory.Handles

/-- **A cell with the class of a path of arrows is the morphism of that path.** -/
theorem eq_map_pathHom {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)}
    {hX : IsCompleteNFoldSegal X} {u : X.Obj} {t₁ t₂ : pt hX u ⟶ pt hX u}
    {a₀ a : (X.homSpace u u).Obj} (e₁ : (arrFunctor hX u u).obj (hoCat.mk a₀) = t₁)
    (e₂ : (arrFunctor hX u u).obj (hoCat.mk a) = t₂)
    (π : Δ[1] ⟶ (X.homSpace u u).obj (op (zeroIndex (n + 1))))
    (p₀ : intervalVertex 0 ≫ π = SSet.const a₀) (p₁ : intervalVertex 1 ≫ π = SSet.const a)
    (η : t₁ ⟶ t₂) (hη : HoPoint.arrow (hZ := (isMarked_cells hX).isPinned.segal 1) η =
      (pathArrow (π ≫ objLevel _ ≫ (pairPins X u u).app (op ⦋0⦌))).map (constMap _)) :
    η = eqToHom e₁.symm ≫ (arrFunctor hX u u).map (pathHom π p₀ p₁) ≫ eqToHom e₂ := by
  subst e₁ e₂
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact HoPoint.arrow_injective (hη.trans (arrow_edgeFunctor_map_pathHom hX π p₀ p₁).symm)

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} {hX : IsCompleteNFoldSegal X} {u : X.Obj}
  {Y : NUpleSimplicialSpace.{0} (n + 1)} {L : (pt hX u ⟶ pt hX u) ⥤ hoCat Y}
  {T : X.homSpace u u ⟶ Y} {N : arrFunctor hX u u ⋙ L ≅ hoCat.map T}
  {γ : Δ[1] ⟶ Y.zeroSlice _⦋1⦌} {i : Fin 2}

/-- **Two cells of paths of arrows, read.** The first followed by a comparison in the loops is the
second followed by a reading along a path of edges when the paths agree in the loops. -/
theorem IsReadAlong.map_eq_of_paths {t t₀ t' : pt hX u ⟶ pt hX u} {z : hoCat Y}
    {κ : L.obj t' ≅ z} (hκ : IsReadAlong N γ i κ) {a₀ a₁ a₂ : (X.homSpace u u).Obj}
    (ht : (arrFunctor hX u u).obj (hoCat.mk a₀) = t)
    (ht₀ : (arrFunctor hX u u).obj (hoCat.mk a₁) = t₀)
    (ht' : (arrFunctor hX u u).obj (hoCat.mk a₂) = t') (η₁ : t ⟶ t₀) (η₂ : t ⟶ t')
    (π₁ π₂ : Δ[1] ⟶ (X.homSpace u u).obj (op (zeroIndex (n + 1))))
    (p₀ : intervalVertex 0 ≫ π₁ = SSet.const a₀) (p₁ : intervalVertex 1 ≫ π₁ = SSet.const a₁)
    (p₀' : intervalVertex 0 ≫ π₂ = SSet.const a₀) (p₁' : intervalVertex 1 ≫ π₂ = SSet.const a₂)
    (h₁ : HoPoint.arrow (hZ := (isMarked_cells hX).isPinned.segal 1) η₁ =
      (pathArrow (π₁ ≫ objLevel _ ≫ (pairPins X u u).app (op ⦋0⦌))).map (constMap _))
    (h₂ : HoPoint.arrow (hZ := (isMarked_cells hX).isPinned.segal 1) η₂ =
      (pathArrow (π₂ ≫ objLevel _ ≫ (pairPins X u u).app (op ⦋0⦌))).map (constMap _))
    {b : Y.Obj} (hz : hoCat.mk b = z)
    (u₀ : intervalVertex 0 ≫ edgeEndPath γ i = SSet.const b)
    (u₁ : intervalVertex 1 ≫ edgeEndPath γ i = SSet.const (objMap T a₂))
    (q₀ : intervalVertex 0 ≫ π₁ ≫ T.app (op (zeroIndex (n + 1))) = SSet.const (objMap T a₀))
    (q₁ : intervalVertex 1 ≫ π₁ ≫ T.app (op (zeroIndex (n + 1))) = SSet.const (objMap T a₁))
    (q₀' : intervalVertex 0 ≫ π₂ ≫ T.app (op (zeroIndex (n + 1))) = SSet.const (objMap T a₀))
    (q₁' : intervalVertex 1 ≫ π₂ ≫ T.app (op (zeroIndex (n + 1))) = SSet.const (objMap T a₂))
    (s : hoCat.mk (objMap T a₁) ⟶ z)
    (hs : pathHom (π₁ ≫ T.app (op (zeroIndex (n + 1)))) q₀ q₁ ≫ s ≫ eqToHom hz.symm ≫
        pathHom (edgeEndPath γ i) u₀ u₁ =
      pathHom (π₂ ≫ T.app (op (zeroIndex (n + 1)))) q₀' q₁') :
    L.map η₁ ≫ eqToHom (congrArg L.obj ht₀.symm) ≫ N.hom.app (hoCat.mk a₁) ≫ s =
      L.map η₂ ≫ κ.hom := by
  rw [eq_map_pathHom ht ht₀ π₁ p₀ p₁ η₁ h₁, eq_map_pathHom ht ht' π₂ p₀' p₁' η₂ h₂]
  exact hκ.comp_eq ht ht₀ ht' hz π₁ π₂ p₀ p₁ p₀' p₁' q₀ q₁ q₀' q₁' u₀ u₁ s hs

/-- **The cell of a path of arrows, read along a path of edges**, is the comparison at the first
arrow followed by any morphism which agrees with the path in the loops. -/
theorem IsReadAlong.eq_map_of_path {t t' : pt hX u ⟶ pt hX u} {z : hoCat Y} {κ : L.obj t' ≅ z}
    (hκ : IsReadAlong N γ i κ) {a₀ a₂ : (X.homSpace u u).Obj}
    (ht : (arrFunctor hX u u).obj (hoCat.mk a₀) = t)
    (ht' : (arrFunctor hX u u).obj (hoCat.mk a₂) = t') (η : t ⟶ t')
    (π : Δ[1] ⟶ (X.homSpace u u).obj (op (zeroIndex (n + 1))))
    (p₀ : intervalVertex 0 ≫ π = SSet.const a₀) (p₁ : intervalVertex 1 ≫ π = SSet.const a₂)
    (hη : HoPoint.arrow (hZ := (isMarked_cells hX).isPinned.segal 1) η =
      (pathArrow (π ≫ objLevel _ ≫ (pairPins X u u).app (op ⦋0⦌))).map (constMap _))
    {b : Y.Obj} (hz : hoCat.mk b = z)
    (u₀ : intervalVertex 0 ≫ edgeEndPath γ i = SSet.const b)
    (u₁ : intervalVertex 1 ≫ edgeEndPath γ i = SSet.const (objMap T a₂))
    (q₀ : intervalVertex 0 ≫ π ≫ T.app (op (zeroIndex (n + 1))) = SSet.const (objMap T a₀))
    (q₁ : intervalVertex 1 ≫ π ≫ T.app (op (zeroIndex (n + 1))) = SSet.const (objMap T a₂))
    (s : hoCat.mk (objMap T a₀) ⟶ z)
    (hs : s ≫ eqToHom hz.symm ≫ pathHom (edgeEndPath γ i) u₀ u₁ =
      pathHom (π ≫ T.app (op (zeroIndex (n + 1)))) q₀ q₁) :
    eqToHom (congrArg L.obj ht.symm) ≫ N.hom.app (hoCat.mk a₀) ≫ s = L.map η ≫ κ.hom := by
  subst ht ht' hz
  rw [eq_map_pathHom rfl rfl π p₀ p₁ η hη]
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hs ⊢
  have key := hκ.map_comp_hom (a₀ := a₀) rfl rfl π p₀ p₁ q₀ q₁ u₀ u₁
  simp only [eqToHom_refl, Category.comp_id] at key
  have := isIso_pathHom (edgeEndPath γ i) u₀ u₁
  refine Eq.trans ?_ key.symm
  exact congrArg (N.hom.app _ ≫ ·) ((IsIso.eq_comp_inv _).2 hs)

end FusionFieldTheory.Handles

namespace FusionFieldTheory.Handles.Tower.StepRows

open CosliceTwo SimplexFamily

variable {X : NUpleSimplicialSpace.{0} 2} {hX : IsCompleteNFoldSegal X}
  {F : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : F ⟶ X.curry _⦋0⦌}
  {c : (Functor.const _).obj Δ[0] ⟶ F} {u : X.Obj}
  {hu : c ≫ l = X.objPoint u ≫ (curryMap (𝟙 X)).app (op ⦋0⦌)}
  {R₀ : ((X.curry _⦋3⦌).obj (op bandIndex)) _⦋0⦌} {a' b' : hoCat (legsHom l l)} {f : a' ⟶ b'}
  (r : StepRows hX hu R₀ f) {o : MarkedBicat (isMarked_cells hX)}
  {k : Type w} [Field k] {C D : FinTensorCat.{w, v, v₁} k} {b Q₂ : FinBimodCat k C D}
  (R : HomReading (r.pts o) (slabCats b Q₂))
  (Λ' : hoCat (legsHom l l) ⥤ (b ⟶ b))
  (ω : R.hom (some 0) (some 3) ≅ legsLoops hX hu ⋙ Λ')
  {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type} {σ : W _⦋0⦌ ⟶ discreteSpace S}
  {h : IsMarked σ} (M : MarkMap h (isMarked_cells hX)) {a d e : MarkedBicat h}
  (ha : M.pseudofunctor.obj a = r.pts o (some 0)) (hd : M.pseudofunctor.obj d = r.pts o (some 3))
  (he : M.pseudofunctor.obj e = r.pts o none) {c₃ : d ⟶ e}
  {c₃' : r.pts o (some 3) ⟶ r.pts o none} (hc₃ : c₃'.edge = (M.arr c₃).edge)
  (u₃ : (R.hom (some 3) none).obj c₃' ≅ 𝟙 b)

/-- **The vectors agree.** See the module's doc. -/
theorem read_movedPart_eq {P : Type} [Preorder P] (G : SimplexFamily W P) {p q : P}
    {G' : SimplexFamily (pinned (X.cells 1)) P}
    (m : CellFamily (isMarked_cells hX) (G.image M.space) G') {x : a ⟶ e}
    {x' : r.pts o (some 0) ⟶ r.pts o none} (hx : x'.edge = (M.arr x).edge) {t t₀ : a ⟶ d}
    {t' : pt hX u ⟶ pt hX u} (hpq : p ≤ q)
    (α : (⟨G.edge hpq⟩ : HoPoint (h.isPinned.segal 1)) ≅ t.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint ((isMarked_cells hX).isPinned.segal 1)) ≅ t'.point)
    (z : x ⟶ t ≫ c₃) (u₀ : 𝟙 b ⟶ (R.hom (some 0) none).obj x') (χ : t ⟶ t₀)
    {z' : hoCat (legsHom l l)} (κ : (legsLoops hX hu).obj t' ≅ z')
    (s : (legsLoops hX hu).obj ((homMap M ha hd).obj t₀) ⟶ z')
    (key : (legsLoops hX hu).map ((homMap M ha hd).map χ) ≫ s =
      (legsLoops hX hu).map (movedLong M ha hd G m hpq α α') ≫ κ.hom)
    {y : b ⟶ b} (εz : Λ'.obj z' ≅ y) :
    ((u₀ ≫ (R.hom (some 0) none).map (G.movedPart M m ha hd he hx hc₃ hpq α α' z) ≫
          (R.legIso (y := some 0) u₃ t').hom) ≫ (ρ_ _).hom) ≫
        (ω.app t' ≪≫ Λ'.mapIso κ ≪≫ εz).hom =
      (u₀ ≫ (R.hom (some 0) none).map
          (eqToHom (MarkedArr.ext' (hx.trans (homMap_obj_edge M ha he x).symm)))) ≫
        (homMap M ha he ⋙ R.hom (some 0) none).map z ≫
          (mappedRead M R ha hd he hc₃ u₃).app t ≫
            (R.hom (some 0) (some 3)).map ((homMap M ha hd).map χ) ≫
              ω.hom.app ((homMap M ha hd).obj t₀) ≫
                Λ'.map s ≫ εz.hom := by
  refine (read_movedPart M R ha hd he hc₃ u₃ G m hx hpq α α' z u₀
    (ω.app t' ≪≫ Λ'.mapIso κ ≪≫ εz).hom).trans
    (congrArg (fun η => _ ≫ _ ≫ _ ≫ η) ?_)
  change (R.hom (some 0) (some 3)).map (movedLong M ha hd G m hpq α α') ≫
    ω.hom.app t' ≫ Λ'.map κ.hom ≫ εz.hom = _
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (ω.hom.naturality (movedLong M ha hd G m hpq α α')))).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (ω.hom.naturality ((homMap M ha hd).map χ)))).symm
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (ω.hom.app _ ≫ ·) ?_)
    (Category.assoc _ _ _).symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ εz.hom) ((Λ'.map_comp _ _).symm.trans
    ((congrArg Λ'.map key.symm).trans (Λ'.map_comp _ _)))).trans (Category.assoc _ _ _))

end FusionFieldTheory.Handles.Tower.StepRows
