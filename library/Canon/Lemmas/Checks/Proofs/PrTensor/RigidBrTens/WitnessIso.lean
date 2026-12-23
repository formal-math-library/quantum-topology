/-
Composition witnesses as identifications in the homotopy bicategory.
-/
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.ExactSpans
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.PinnedTriangles
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.SimplexChain

/-!
# Witnesses of composition as identifications

A witness of composition in a complete space is a triangle of its homotopy bicategory, and so it
identifies its last side with the composite of the other two. The identifications are natural in
the arrows between witnesses, and maps of spaces carry them to the identifications of the images.

* `BraidedDualizability.RigidSpace.IsTriangleCell`: the 2-morphism of a triangle.
* `BraidedDualizability.RigidSpace.witnessIso`: the identification of a witness.
* `BraidedDualizability.IsExactSpan.witnessIso_natural`: its naturality.
* `BraidedDualizability.RigidSpace.arrow_map_witnessIso`: its images.
-/

universe v

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FurtherTheory.FusionLoops.HigherFusion (compSpaceMapTo)

noncomputable section

namespace BraidedDualizability

open Reading

namespace RigidSpace

section Marked

variable {W W' : SimplicialObject (SimplicialObject SSet.{v})} {S S' : Type v}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
  {h' : IsMarked σ'} {a b c : MarkedBicat h} {a' b' c' : MarkedBicat h'}

/-- The ends of a 1-morphism are determined by its edge. -/
theorem ends_eq_of_edge_eq {a a' b b' : MarkedBicat h} {f : MarkedArr h a b}
    {f' : MarkedArr h a' b'} (e : f.edge = f'.edge) : a = a' ∧ b = b' :=
  ⟨congrArg MarkedBicat.mk (f.start_eq.symm.trans
      ((congrArg (fun x => markOf σ (startOf x)) e).trans f'.start_eq)),
    congrArg MarkedBicat.mk (f.end_eq.symm.trans
      ((congrArg (fun x => markOf σ (endOf x)) e).trans f'.end_eq))⟩

/-- The name of the source of the image of a cell does not matter. -/
theorem arrow_mapCell_comp {hW : IsPinned W} {hW' : IsPinned W'} (φ : W ⟶ W')
    {x y : levelPoint W 1} {x' x'' y' z' : levelPoint W' 1} (hx : mapPoint φ x = x')
    (hx' : mapPoint φ x = x'') (hy : mapPoint φ y = y') (α : hW.Cell x y) (β : hW'.Cell y' z') :
    HoPoint.arrow (hW.mapCell hW' φ hx hy α ≫ β) =
      HoPoint.arrow (hW.mapCell hW' φ hx' hy α ≫ β) := by
  subst hx hx'
  rfl

/-- The 2-morphism of a triangle, from its long side to the composite of its short sides. -/
structure IsTriangleCell (ω : levelPoint W 2) {f : a ⟶ b} {g : b ⟶ c} {k : a ⟶ c}
    (φ : k ⟶ f ≫ g) : Prop where
  first : edgeOf W ω 0 1 = MarkedArr.edge f
  second : edgeOf W ω 1 2 = MarkedArr.edge g
  long : MarkedArr.edge k = edgeOf W ω 0 2
  eq : φ = (eqToHom (congrArg HoPoint.mk long) ≫ bracket (f := f) (g := g) (by decide) (by decide)
    (eqToHom (congrArg HoPoint.mk first)) (eqToHom (congrArg HoPoint.mk second)) :
      (MarkedArr.point k : HoPoint (h.isPinned.segal 1)) ⟶ (compArr f g).point)

/-- Maps carry the 2-morphism of a triangle to that of the image of the triangle. -/
theorem IsTriangleCell.map (F : MarkMap h h') {ω : levelPoint W 2} {ω' : levelPoint W' 2}
    (hω : mapPoint F.space ω = ω') {f : a ⟶ b} {g : b ⟶ c} {k : a ⟶ c} {f' : a' ⟶ b'}
    {g' : b' ⟶ c'} {k' : a' ⟶ c'} {φ : k ⟶ f ≫ g} {φ' : k' ⟶ f' ≫ g'} (hφ : IsTriangleCell ω φ)
    (hφ' : IsTriangleCell ω' φ') :
    HoPoint.arrow (p := MarkedArr.point _) (q := MarkedArr.point _)
        (F.pseudofunctor.map₂ φ ≫ (F.pseudofunctor.mapComp f g).hom) =
      HoPoint.arrow (p := MarkedArr.point k') (q := MarkedArr.point _) φ' := by
  obtain ⟨e₁, e₂, e₃, rfl⟩ := hφ
  obtain ⟨e₁', e₂', e₃', rfl⟩ := hφ'
  obtain ⟨k, hk, hk'⟩ := k
  obtain rfl : k = edgeOf W ω 0 2 := e₃
  subst hω
  have ef : (F.arr f).edge = MarkedArr.edge f' := (congrArg (mapPoint F.space) e₁.symm).trans
    ((IsPinned.mapPoint_edgeOf F.space ω 0 1).trans e₁')
  have eg : (F.arr g).edge = MarkedArr.edge g' := (congrArg (mapPoint F.space) e₂.symm).trans
    ((IsPinned.mapPoint_edgeOf F.space ω 1 2).trans e₂')
  rw [eqToHom_refl, Category.id_comp]
  refine (arrow_mapCell_comp F.space rfl (IsPinned.mapPoint_edgeOf F.space ω 0 2) _ _ _).trans
    ((congrArg HoPoint.arrow (F.toArr_bracket _ _ _ _)).trans
      (Eq.trans ?_ (FFT.arrow_eqToHom_comp _ _).symm))
  refine FFT.arrow_bracket_congr (ends_eq_of_edge_eq ef).1 (ends_eq_of_edge_eq ef).2
    (ends_eq_of_edge_eq eg).2 ef eg rfl ?_ ?_
  all_goals
    refine (IsPinned.arrow_mapCell _ _ _ _).trans ?_
    rw [HoPoint.arrow_eqToHom, HoPoint.arrow_eqToHom, HoArrow.map_id_arrow]
    exact congrArg HoArrow.id (IsPinned.mapPoint_edgeOf F.space ω _ _)

end Marked

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)} (hX : IsCompleteNFoldSegal X)
  {x y z : X.Obj} {w w' : (X.compSpace x y z).Obj} {p p' : (X.homSpace x y).Obj}
  {q q' : (X.homSpace y z).Obj} {r r' : (X.homSpace x z).Obj}

/-- A witness of composition identifies its last side with the composite of the others. -/
def witnessIso (w : (X.compSpace x y z).Obj) (e₁ : objMap (X.compFirst x y z) w = p)
    (e₂ : objMap (X.compSecond x y z) w = q) (e₃ : objMap (X.compComposite x y z) w = r) :
    (markedHom hX x z).obj (hoCat.mk r) ≅
      (markedHom hX x y).obj (hoCat.mk p) ≫ (markedHom hX y z).obj (hoCat.mk q) :=
  match p, q, r, e₁, e₂, e₃ with
  | _, _, _, rfl, rfl, rfl => triangleCompIsoApp (witnessPoints hX x y z)
      (witnessPoints_δ_two hX x y z) (witnessPoints_δ_zero hX x y z) (witnessPoints_δ_one hX x y z)
      (hoCat.mk w)

/-- It is natural in the arrows between witnesses. -/
theorem witnessIso_natural {e₁ : objMap (X.compFirst x y z) w = p}
    {e₂ : objMap (X.compSecond x y z) w = q} {e₃ : objMap (X.compComposite x y z) w = r}
    {e₁' : objMap (X.compFirst x y z) w' = p'} {e₂' : objMap (X.compSecond x y z) w' = q'}
    {e₃' : objMap (X.compComposite x y z) w' = r'} (u : ((X.compSpace x y z).homSpace w w').Obj)
    {a : ((X.homSpace x y).homSpace p p').Obj} {b : ((X.homSpace y z).homSpace q q').Obj}
    {c : ((X.homSpace x z).homSpace r r').Obj} (ha : objMap (homSpaceMapOfEq _ e₁ e₁') u = a)
    (hb : objMap (homSpaceMapOfEq _ e₂ e₂') u = b) (hc : objMap (homSpaceMapOfEq _ e₃ e₃') u = c) :
    (markedHom hX x z).map (hoCat.homMk c) ≫ (witnessIso hX w' e₁' e₂' e₃').hom =
      (witnessIso hX w e₁ e₂ e₃).hom ≫ (markedHom hX x y).map (hoCat.homMk a) ▷ _ ≫
        _ ◁ (markedHom hX y z).map (hoCat.homMk b) := by
  subst e₁ e₂ e₃ e₁' e₂' e₃' ha hb hc
  refine Eq.trans (congrArg (fun t => (markedHom hX x z).map t ≫ _)
    (hoCat.map_map_homMk (X.compComposite x y z) u).symm) (Eq.trans
      ((triangleCompIso (witnessPoints hX x y z) (witnessPoints_δ_two hX x y z)
        (witnessPoints_δ_zero hX x y z) (witnessPoints_δ_one hX x y z)).hom.naturality
          (hoCat.homMk u)) ?_)
  exact congrArg₂ (fun s t => _ ≫ (markedHom hX x y).map s ▷ _ ≫ _ ◁ (markedHom hX y z).map t)
    (hoCat.map_map_homMk (X.compFirst x y z) u) (hoCat.map_map_homMk (X.compSecond x y z) u)

/-- The triangles of witnesses commute with maps. -/
theorem witnessPoints_naturality {Y : NUpleSimplicialSpace.{v} (n + 2)}
    (hY : IsCompleteNFoldSegal Y) (φ : X ⟶ Y) (x y z : X.Obj) :
    hoCat.map (compSpaceMap φ x y z) ⋙ witnessPoints hY _ _ _ =
      witnessPoints hX x y z ⋙ HoPoint.map ((Bridge.pinnedMap (cellsMap 1 φ)).app (op ⦋2⦌)) := by
  rw [witnessPoints, witnessPoints, Functor.assoc, ← HoPoint.map_comp, ← pinComp_comp_pinnedMap,
    HoPoint.map_comp, ← Functor.assoc, toPoints_naturality, Functor.assoc]

/-- The identification is the 2-morphism of the triangle of the witness. -/
theorem isTriangleCell_witnessIso (e₁ : objMap (X.compFirst x y z) w = p)
    (e₂ : objMap (X.compSecond x y z) w = q) (e₃ : objMap (X.compComposite x y z) w = r) :
    IsTriangleCell ((witnessPoints hX x y z).obj (hoCat.mk w)).point
      (witnessIso hX w e₁ e₂ e₃).hom := by
  subst e₁ e₂ e₃
  exact ⟨edgeOf_triangle_first _ (witnessPoints_δ_two hX x y z) (hoCat.mk w),
    edgeOf_triangle_second _ (witnessPoints_δ_zero hX x y z) (hoCat.mk w),
    (edgeOf_triangle_long _ (witnessPoints_δ_one hX x y z) (hoCat.mk w)).symm,
    pointFunctor_map_triangleCompIsoApp _ _ _ (witnessPoints_δ_one hX x y z) _⟩

/-- Maps carry it to the identification of the image of the witness. -/
theorem arrow_map_witnessIso {Y : NUpleSimplicialSpace.{v} (n + 2)} (hY : IsCompleteNFoldSegal Y)
    (φ : X ⟶ Y) {x' y' z' : Y.Obj} (hx : objMap φ x = x') (hy : objMap φ y = y')
    (hz : objMap φ z = z') {v : (Y.compSpace x' y' z').Obj}
    (hv : objMap (compSpaceMapTo φ hx hy hz) w = v) (e₁ : objMap (X.compFirst x y z) w = p)
    (e₂ : objMap (X.compSecond x y z) w = q) (e₃ : objMap (X.compComposite x y z) w = r)
    {p' : (Y.homSpace x' y').Obj} {q' : (Y.homSpace y' z').Obj} {r' : (Y.homSpace x' z').Obj}
    (e₁' : objMap (Y.compFirst x' y' z') v = p') (e₂' : objMap (Y.compSecond x' y' z') v = q')
    (e₃' : objMap (Y.compComposite x' y' z') v = r') :
    HoPoint.arrow (p := MarkedArr.point _) (q := MarkedArr.point _)
        ((cellsPseudofunctor hX.1.1 hY.1.1 φ).map₂ (witnessIso hX w e₁ e₂ e₃).hom ≫
          ((cellsPseudofunctor hX.1.1 hY.1.1 φ).mapComp _ _).hom) =
      HoPoint.arrow (p := MarkedArr.point _) (q := MarkedArr.point _)
        (witnessIso hY v e₁' e₂' e₃').hom := by
  subst hx hy hz hv
  exact (isTriangleCell_witnessIso hX e₁ e₂ e₃).map _ (congrArg HoPoint.point (Functor.congr_obj
    (witnessPoints_naturality hX hY φ x y z) (hoCat.mk w)).symm)
      (isTriangleCell_witnessIso hY e₁' e₂' e₃')

end RigidSpace

open RigidSpace

/-- **Witnesses of a family identify its composites**, naturally in its arrows. -/
theorem IsExactSpan.witnessIso_natural {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {x y z : X.Obj} {T : Type*} {S : T → T → Type*}
    {F : T → (X.homSpace x y).Obj × (X.homSpace y z).Obj × (X.homSpace x z).Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → ((X.homSpace x y).homSpace (F τ).1 (F τ').1).Obj ×
      ((X.homSpace y z).homSpace (F τ).2.1 (F τ').2.1).Obj ×
        ((X.homSpace x z).homSpace (F τ).2.2 (F τ').2.2).Obj}
    {t : T → (X.compSpace x y z).Obj}
    (ht : IsExactSpan (X.compFirst x y z) (X.compSecond x y z) (X.compComposite x y z) F Fm t)
    {τ τ' : T} (s : S τ τ') :
    (markedHom hX x z).map (hoCat.homMk (Fm s).2.2) ≫
        (witnessIso hX (t τ') (ht.first τ') (ht.second τ') (ht.third τ')).hom =
      (witnessIso hX (t τ) (ht.first τ) (ht.second τ) (ht.third τ)).hom ≫
        (markedHom hX x y).map (hoCat.homMk (Fm s).1) ▷ _ ≫
          _ ◁ (markedHom hX y z).map (hoCat.homMk (Fm s).2.1) := by
  obtain ⟨u, e₁, e₂, e₃⟩ := ht.arrow s
  exact RigidSpace.witnessIso_natural hX u e₁ e₂ e₃

end BraidedDualizability

end
