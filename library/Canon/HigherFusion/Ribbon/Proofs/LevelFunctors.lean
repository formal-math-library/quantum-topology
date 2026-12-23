import Canon.HigherFusion.Ribbon.Proofs.ArrowModel
import Canon.HigherFusion.Ribbon.Proofs.IsoNerveFunctor

/-!
# Functors out of the homotopy category of a presented Segal space

Let a simplicial space map by a levelwise weak equivalence to a Segal space `Y` with Kan levels.
Its objects meet every isomorphism class of the homotopy category of `Y`, and a family of
isomorphisms at them commuting with the images of its arrows and of its paths extends uniquely to
an isomorphism of functors.

## Main definitions

* `HigherFusion.Ribbon.levelsModel i hi`: the model of the levels `0` and `1` by those of the
  simplicial space.

## Main results

* `HigherFusion.Ribbon.exists_obj_iso`: its objects meet every isomorphism class.
* `HigherFusion.Ribbon.existsUnique_natIso`: isomorphisms extend uniquely.
-/

open CategoryTheory Simplicial Opposite HigherCat SSet
open HigherCat.NUpleSimplicialSpace (objMap curryMap)

noncomputable section

namespace HigherFusion.Ribbon

variable {X : SimplicialObject SSet.{0}} {Y : NUpleSimplicialSpace.{0} (0 + 1)}
  (i : NUpleSimplicialSpace.ofSimplicial.obj X ⟶ Y)

/-- The map of simplicial spaces under a map of multisimplicial spaces. -/
def sliceMap : X ⟶ Y.zeroSlice :=
  Functor.whiskerRight (curryMap i) ((evaluation _ _).obj (op (zeroIndex 0)))

/-- The object of the homotopy category at a vertex of the source. -/
abbrev imageObj (x : (X _⦋0⦌) _⦋0⦌) : hoCat Y :=
  (hoCat.map i).obj (hoCat.mk (X := NUpleSimplicialSpace.ofSimplicial.obj X) x)

/-- The vertex of the image of an object. -/
theorem sliceMap_app_vertex (x : (X _⦋0⦌) _⦋0⦌) :
    ((sliceMap i).app (op ⦋0⦌)).app (op ⦋0⦌) x = Y.objZero (objMap i x) :=
  (congrArg ((i.app _).app _) (NUpleSimplicialSpace.ofSimplicial_objZero X x).symm).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (i.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op) (op ⦋0⦌)) x)

/-- The object at the image of a vertex is the image of its object. -/
theorem imageObj_eq (x : (X _⦋0⦌) _⦋0⦌) :
    hoCat.mk (objAt (((sliceMap i).app (op ⦋0⦌)).app (op ⦋0⦌) x)) = imageObj i x :=
  congrArg hoCat.mk ((congrArg objAt (sliceMap_app_vertex i x)).trans (objAt_objZero _))

/-- Equal arrows between equal objects give morphisms that differ by the equalities. -/
theorem homOfEdge_congr {x y x' y' : Y.Obj} (hx : x = x') (hy : y = y')
    {a a' : (Y.zeroSlice _⦋1⦌) _⦋0⦌} (ha : a = a')
    (hs : edgeSource Y.zeroSlice a = Y.objZero x) (ht : edgeTarget Y.zeroSlice a = Y.objZero y)
    (hs' : edgeSource Y.zeroSlice a' = Y.objZero x')
    (ht' : edgeTarget Y.zeroSlice a' = Y.objZero y') :
    hoCat.homOfEdge a hs ht = eqToHom (congrArg hoCat.mk hx) ≫ hoCat.homOfEdge a' hs' ht' ≫
      eqToHom (congrArg hoCat.mk hy).symm := by
  subst hx hy ha
  simp

/-- The image of the morphism at an arrow is that at the image arrow. -/
theorem map_arrowMor_eq {x y : (X _⦋0⦌) _⦋0⦌} (a : (X _⦋1⦌) _⦋0⦌) (hs : edgeSource X a = x)
    (ht : edgeTarget X a = y)
    (hs' : edgeSource Y.zeroSlice (((sliceMap i).app (op ⦋1⦌)).app (op ⦋0⦌) a) =
      ((sliceMap i).app (op ⦋0⦌)).app (op ⦋0⦌) x)
    (ht' : edgeTarget Y.zeroSlice (((sliceMap i).app (op ⦋1⦌)).app (op ⦋0⦌) a) =
      ((sliceMap i).app (op ⦋0⦌)).app (op ⦋0⦌) y) :
    (hoCat.map i).map (LevelData.arrowMor a hs ht) = eqToHom (imageObj_eq i x).symm ≫
      arrowAt _ hs' ht' ≫ eqToHom (imageObj_eq i y) := by
  obtain ⟨_, _, h⟩ := hoCat.exists_map_homOfEdge_eq i (x := x) (x' := y) a
    (hs.trans (NUpleSimplicialSpace.ofSimplicial_objZero X x).symm)
    (ht.trans (NUpleSimplicialSpace.ofSimplicial_objZero X y).symm)
  exact h.trans (homOfEdge_congr
    ((congrArg objAt (sliceMap_app_vertex i x)).trans (objAt_objZero _)).symm
    ((congrArg objAt (sliceMap_app_vertex i y)).trans (objAt_objZero _)).symm rfl _ _
    (hs'.trans (objZero_objAt _).symm) (ht'.trans (objZero_objAt _).symm))

/-- The image of the morphism at an edge of objects is that at the image edge. -/
theorem map_pathMor_eq {x y : (X _⦋0⦌) _⦋0⦌} (g : Edge x y) :
    (hoCat.map i).map (LevelData.pathMor g) = eqToHom (imageObj_eq i x).symm ≫
      pathAt (g.map ((sliceMap i).app (op ⦋0⦌))) ≫ eqToHom (imageObj_eq i y) := by
  obtain ⟨_, _, h⟩ := FusionFieldTheory.RotationSphere.exists_map_homOfPath_eq
    (X := NUpleSimplicialSpace.ofSimplicial.obj X) (x := x) (y := y) i (edgePath g)
    ((edgePath_zero g).trans
      (congrArg SSet.const (NUpleSimplicialSpace.ofSimplicial_objZero X x).symm))
    ((edgePath_one g).trans
      (congrArg SSet.const (NUpleSimplicialSpace.ofSimplicial_objZero X y).symm))
  exact h.trans (LevelData.homOfPath_congr
    ((congrArg objAt (sliceMap_app_vertex i x)).trans (objAt_objZero _)).symm
    ((congrArg objAt (sliceMap_app_vertex i y)).trans (objAt_objZero _)).symm
    (SSet.yonedaEquiv_symm_comp _ _) _ _
    (edgePath_zero_objAt (g.map ((sliceMap i).app (op ⦋0⦌))))
    (edgePath_one_objAt (g.map ((sliceMap i).app (op ⦋0⦌)))))

variable (hi : ∀ K, HigherCat.IsWeakEquivalence (i.app K))

/-- The levels `0` and `1` of the simplicial space as a model of those of `Y`. -/
def levelsModel : ArrowModel Y where
  A₀ := X _⦋0⦌
  B₀ := X _⦋0⦌
  A₁ := X _⦋1⦌
  src := (sliceMap i).app _
  tgt := (sliceMap i).app _
  arr := (sliceMap i).app _
  s := X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
  t := X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
  arr_s := ((sliceMap i).naturality _).symm
  arr_t := ((sliceMap i).naturality _).symm
  isWeakEquivalence_src := hi _
  isWeakEquivalence_tgt := hi _
  isWeakEquivalence_arr := hi _

variable [∀ K, SSet.KanComplex (Y.obj K)]

attribute [local instance] ArrowModel.kanComplex_objects

include hi in
/-- The objects of the source meet every isomorphism class. -/
theorem exists_obj_iso (c : hoCat Y) : ∃ x, Nonempty (c ≅ imageObj i x) := by
  obtain ⟨x, ⟨w⟩⟩ := exists_iso_objAt (levelsModel i hi).isWeakEquivalence_src c
  exact ⟨x, ⟨w ≪≫ eqToIso (imageObj_eq i x)⟩⟩

/-- A square transported along isomorphisms of its corners. -/
theorem square_transport {E D : Type*} [Category E] [Category D] {F F' : E ⥤ D} {A B P Q : E}
    (u : A ⟶ B) (v : P ⟶ Q) (w : A ≅ P) (w' : B ≅ Q) (h : u = w.hom ≫ v ≫ w'.inv)
    (a : F.obj A ⟶ F'.obj A) (b : F.obj B ⟶ F'.obj B) (p : F.obj P ⟶ F'.obj P)
    (q : F.obj Q ⟶ F'.obj Q) (hp : F.map w.hom ≫ p = a ≫ F'.map w.hom)
    (hq : F.map w'.hom ≫ q = b ≫ F'.map w'.hom) :
    F.map u ≫ b = a ≫ F'.map u ↔ F.map v ≫ q = p ≫ F'.map v := by
  have hq' : F.map w'.inv ≫ b = q ≫ F'.map w'.inv := by
    rw [← cancel_mono (F'.map w'.hom), Category.assoc, ← hq, ← F.map_comp_assoc, Iso.inv_hom_id,
      F.map_id, Category.id_comp, Category.assoc, ← F'.map_comp, Iso.inv_hom_id, F'.map_id,
      Category.comp_id]
  subst h
  simp only [Functor.map_comp, Category.assoc]
  rw [hq', ← reassoc_of% hp, cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono]

/-- A commuting square at the images of edges commutes at every edge between images. -/
theorem square_pathAt {K : SSet.{0}} {f : K ⟶ Y.zeroSlice _⦋0⦌}
    (hf : HigherCat.IsWeakEquivalence f) {D : Type*} [Category D] {F F' : hoCat Y ⥤ D}
    (ψ : ∀ x, F.obj (hoCat.mk (objAt (f.app _ x))) ≅ F'.obj (hoCat.mk (objAt (f.app _ x))))
    (hE : ∀ {x y} (g : Edge x y), F.map (pathAt (g.map f)) ≫ (ψ y).hom =
      (ψ x).hom ≫ F'.map (pathAt (g.map f)))
    {x y : K _⦋0⦌} (p : Edge (f.app _ x) (f.app _ y)) :
    F.map (pathAt p) ≫ (ψ y).hom = (ψ x).hom ≫ F'.map (pathAt p) :=
  edge_iso_induction hf (fun v => hoCat.mk (objAt v)) (fun e => pathAtIso e) pathAt_id pathAt_comp
    (fun x y m => F.map m ≫ (ψ y).hom = (ψ x).hom ≫ F'.map m) (fun x => by simp)
    (fun {x x' x'' m m'} h h' => by
      rw [F.map_comp, F'.map_comp, Category.assoc, h', ← Category.assoc, h, Category.assoc])
    (fun {x x'} m h => by
      rw [← cancel_epi (F.map m.hom), ← F.map_comp_assoc, m.hom_inv_id, F.map_id,
        Category.id_comp, reassoc_of% h, ← F'.map_comp, m.hom_inv_id, F'.map_id, Category.comp_id])
    hE p

/-- Squares at arrows and at edges of a model give a square at every morphism between modelled
objects. -/
theorem ArrowModel.natural_of_squares (M : ArrowModel Y) (hY : IsSegalSpace Y.zeroSlice)
    {D : Type*} [Category D] {F F' : hoCat Y ⥤ D}
    (ψ : ∀ x, F.obj (M.srcObj x) ≅ F'.obj (M.srcObj x))
    (ψ' : ∀ y, F.obj (M.tgtObj y) ≅ F'.obj (M.tgtObj y))
    (hA : ∀ a, F.map (M.arrow a rfl rfl) ≫ (ψ' _).hom = (ψ _).hom ≫ F'.map (M.arrow a rfl rfl))
    (hE : ∀ {x y} (g : Edge x y), F.map (pathAt (g.map M.src)) ≫ (ψ y).hom =
      (ψ x).hom ≫ F'.map (pathAt (g.map M.src)))
    (hE' : ∀ {x y} (g : Edge x y), F.map (pathAt (g.map M.tgt)) ≫ (ψ' y).hom =
      (ψ' x).hom ≫ F'.map (pathAt (g.map M.tgt)))
    {x : M.A₀ _⦋0⦌} {y : M.B₀ _⦋0⦌} (u : M.srcObj x ⟶ M.tgtObj y) :
    F.map u ≫ (ψ' y).hom = (ψ x).hom ≫ F'.map u := by
  obtain ⟨a, p, q, h⟩ := M.exists_factor hY u
  have hp := square_pathAt M.isWeakEquivalence_src ψ hE p
  have hq := square_pathAt M.isWeakEquivalence_tgt ψ' hE' q
  rw [← cancel_epi (F.map (pathAtIso p).hom)]
  change F.map (pathAt p) ≫ _ = F.map (pathAt p) ≫ _
  rw [← Category.assoc, ← F.map_comp, h, F.map_comp, Category.assoc, hq, reassoc_of% (hA a),
    ← F'.map_comp, ← h, F'.map_comp, ← reassoc_of% hp]

include hi in
/-- **Natural isomorphisms at the objects of the source.** A family of isomorphisms at the images
of the objects of the source commuting with the images of its arrows and paths extends to exactly
one natural isomorphism. -/
theorem existsUnique_natIso (hY : IsSegalSpace Y.zeroSlice) {D : Type*} [Category D]
    {F F' : hoCat Y ⥤ D} (φ : ∀ x, F.obj (imageObj i x) ≅ F'.obj (imageObj i x))
    (harr : ∀ {x y} (a : (X _⦋1⦌) _⦋0⦌) (hs : edgeSource X a = x) (ht : edgeTarget X a = y),
      F.map ((hoCat.map i).map (LevelData.arrowMor a hs ht)) ≫ (φ y).hom =
        (φ x).hom ≫ F'.map ((hoCat.map i).map (LevelData.arrowMor a hs ht)))
    (hpath : ∀ {x y} (g : Edge x y),
      F.map ((hoCat.map i).map (LevelData.pathMor g)) ≫ (φ y).hom =
        (φ x).hom ≫ F'.map ((hoCat.map i).map (LevelData.pathMor g))) :
    ∃! Φ : F ≅ F', ∀ x, Φ.app (imageObj i x) = φ x := by
  let M := levelsModel i hi
  let α : ∀ x, imageObj i x ≅ M.srcObj x := fun x => eqToIso (imageObj_eq i x).symm
  let ψ : ∀ x, F.obj (M.srcObj x) ≅ F'.obj (M.srcObj x) := fun x =>
    F.mapIso (α x).symm ≪≫ φ x ≪≫ F'.mapIso (α x)
  have hα : ∀ x, F.map (α x).hom ≫ (ψ x).hom = (φ x).hom ≫ F'.map (α x).hom := fun x => by
    simp [ψ]
  have hA : ∀ a, F.map (M.arrow a rfl rfl) ≫ (ψ _).hom =
      (ψ _).hom ≫ F'.map (M.arrow a rfl rfl) := fun a => by
    refine (square_transport _ _ (α _) (α _) ?_ _ _ _ _ (hα _) (hα _)).1 (harr a rfl rfl)
    exact map_arrowMor_eq i a rfl rfl _ _
  have hE : ∀ {x y} (g : Edge x y), F.map (pathAt (g.map M.src)) ≫ (ψ y).hom =
      (ψ x).hom ≫ F'.map (pathAt (g.map M.src)) := fun {x y} g =>
    (square_transport _ _ (α x) (α y) (map_pathMor_eq i g) _ _ _ _ (hα x) (hα y)).1 (hpath g)
  have hall : ∀ {x y} (u : M.srcObj x ⟶ M.srcObj y),
      F.map u ≫ (ψ y).hom = (ψ x).hom ≫ F'.map u := fun {x y} u =>
    M.natural_of_squares hY ψ ψ hA hE hE u
  choose x w using fun c => exists_iso_objAt M.isWeakEquivalence_src c
  let w : ∀ c, c ≅ M.srcObj (x c) := fun c => (w c).some
  let Φ : F ≅ F' := NatIso.ofComponents
    (fun c => F.mapIso (w c) ≪≫ ψ (x c) ≪≫ F'.mapIso (w c).symm) fun {c d} u => by
      have hw : ∀ c, F.map (w c).hom ≫ (ψ (x c)).hom =
          (F.mapIso (w c) ≪≫ ψ (x c) ≪≫ F'.mapIso (w c).symm).hom ≫ F'.map (w c).hom := fun c => by
        simp
      exact (square_transport u ((w c).inv ≫ u ≫ (w d).hom) (w c) (w d) (by simp) _ _ _ _
        (hw c) (hw d)).2 (hall _)
  have hΦ : ∀ z, Φ.app (imageObj i z) = φ z := fun z => by
    ext
    have k := hall ((α z).inv ≫ (w (imageObj i z)).hom)
    simp only [Functor.map_comp, Category.assoc, ψ, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom] at k
    simp only [Φ, NatIso.ofComponents_hom_app, Iso.app_hom, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom, ψ]
    rw [← cancel_epi (F.map (α z).inv), ← cancel_mono (F'.map (w (imageObj i z)).hom)]
    simp only [Category.assoc, ← F'.map_comp, Iso.inv_hom_id, Category.comp_id,
      Iso.hom_inv_id_assoc] at k ⊢
    exact k
  refine ⟨Φ, hΦ, fun Ψ hΨ => ?_⟩
  ext c
  obtain ⟨z, ⟨v⟩⟩ := exists_obj_iso i hi c
  have h₁ := Ψ.hom.naturality v.hom
  have h₂ := Φ.hom.naturality v.hom
  rw [← Iso.app_hom Ψ, hΨ] at h₁
  rw [← Iso.app_hom Φ, hΦ] at h₂
  exact (cancel_mono (F'.map v.hom)).1 (h₁.symm.trans h₂)

end HigherFusion.Ribbon
