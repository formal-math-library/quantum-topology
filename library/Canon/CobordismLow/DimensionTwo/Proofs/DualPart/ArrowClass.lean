import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths

/-!
# The morphisms of 1-morphisms of the pinned space

The column of edges of the pinned space is a Segal space.  Between two of its points with one
mark there is exactly one morphism which comes from a path, as the points over a mark form a
contractible space; so a 1-morphism of the homotopy bicategory has a morphism between the
constant pins of its ends, the edge moved along these paths.  When the rows are complete it only
depends on the 1-morphism up to isomorphism, and it sends composites to composites.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.markPath`: the morphism of the paths between two pins.
* `CobordismLow.DimensionTwo.DualPart.pinnedClass`: the morphism of a 1-morphism.
* `CobordismLow.DimensionTwo.DualPart.pinnedClass_congr`: isomorphic ones have one morphism.
* `CobordismLow.DimensionTwo.DualPart.pinnedClass_comp`, `pinnedClass_id`
* `CobordismLow.DimensionTwo.DualPart.arrow_pinnedClass_valueArr`: that of an edge with
  constant pins.
* `CobordismLow.DimensionTwo.DualPart.arrow_map_pinnedClass`: naturality in the space.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{0})}

/-- The column of edges of the pinned space. -/
abbrev pinnedColumn (Y : SimplicialObject (SimplicialObject SSet.{0})) :
    SimplicialObject SSet.{0} :=
  pinned Y ⋙ (evaluation _ _).obj (op ⦋0⦌)

variable (h : IsMarked (pinnedMark Y))

/-- A pin as an object of the column of edges. -/
abbrev columnPoint (x : levelPoint (pinned Y) 0) : HoPoint (h.column (op ⦋0⦌)) :=
  ⟨x⟩

include h in
/-- Two morphisms from paths between pins are equal. -/
theorem eq_of_isPath {hZ : IsSegalSpace (pinnedColumn Y)} {p q : HoPoint hZ}
    {f g : p ⟶ q} (hf : HoPoint.IsPath f) (hg : HoPoint.IsPath g) : f = g := by
  obtain ⟨u, us, ut, hu⟩ := hf
  obtain ⟨v, vs, vt, hv⟩ := hg
  have : SSet.KanComplex ((pinned Y _⦋0⦌) _⦋0⦌) := hZ.1 0
  obtain rfl : u = v := arrow_ext_of_discrete
    (constSpaceMap ((pinnedMark Y).app (op ⦋0⦌))) (isSegalSpace_const _)
    (fun _ => h.mark _) (us.trans vs.symm) (ut.trans vt.symm)
  exact HoPoint.arrow_injective (hu.symm.trans hv)

/-- Pins with one mark are joined by a path. -/
theorem exists_markPath (x y : levelPoint (pinned Y) 0)
    (e : markOf (pinnedMark Y) x = markOf (pinnedMark Y) y) :
    ∃ f : columnPoint h x ⟶ columnPoint h y, HoPoint.IsPath f := by
  have := (h.column (op ⦋0⦌)).1 0
  let hK : IsSegalSpace (constSimplicialSpace ((pinnedColumn Y) _⦋0⦌)) := isSegalSpace_const _
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hK) (p := ⟨x⟩) (q := ⟨y⟩)
    (h.π₀_eq_of_mark_eq e)
  obtain ⟨f, -, hf⟩ := HoPoint.exists_isPath (hZ := h.column (op ⦋0⦌))
    (HoPoint.arrow i.hom) (p := columnPoint h x) (q := columnPoint h y) rfl rfl
  exact ⟨f, hf⟩

/-- The morphism of the paths between two pins with one mark. -/
def markPath (x y : levelPoint (pinned Y) 0)
    (e : markOf (pinnedMark Y) x = markOf (pinnedMark Y) y) :
    columnPoint h x ⟶ columnPoint h y :=
  (exists_markPath h x y e).choose

/-- It comes from a path. -/
theorem isPath_markPath (x y : levelPoint (pinned Y) 0)
    (e : markOf (pinnedMark Y) x = markOf (pinnedMark Y) y) :
    HoPoint.IsPath (markPath h x y e) :=
  (exists_markPath h x y e).choose_spec

/-- The paths between pins compose. -/
theorem markPath_comp {x y z : levelPoint (pinned Y) 0}
    (e : markOf (pinnedMark Y) x = markOf (pinnedMark Y) y)
    (e' : markOf (pinnedMark Y) y = markOf (pinnedMark Y) z) :
    markPath h x y e ≫ markPath h y z e' =
      markPath h x z (e.trans e') :=
  eq_of_isPath h ((isPath_markPath h x y e).comp (isPath_markPath h y z e'))
    (isPath_markPath h x z _)

/-- The paths from a pin to itself are trivial. -/
theorem markPath_self (x : levelPoint (pinned Y) 0) : markPath h x x rfl = 𝟙 _ :=
  eq_of_isPath h (isPath_markPath h x x rfl) (HoPoint.isPath_id _)

variable {h} {a b c : MarkedBicat h}

/-- The marks of the ends of the edge of a 1-morphism. -/
theorem markOf_edgeSource_eq (f : a ⟶ b) :
    markOf (pinnedMark Y) (edgeSource (pinnedColumn Y) f.edge) = a.mark ∧
      markOf (pinnedMark Y) (edgeTarget (pinnedColumn Y) f.edge) = b.mark :=
  markAt_self f

/-- The morphism of a 1-morphism, between the constant pins of its ends. -/
def pinnedClass (f : a ⟶ b) :
    columnPoint h (pinPoint a.mark) ⟶ columnPoint h (pinPoint b.mark) :=
  markPath h _ (edgeSource (pinnedColumn Y) f.edge)
      ((markOf_pinPoint _).trans (markOf_edgeSource_eq f).1.symm) ≫
    HoPoint.edgeHom (Z := pinnedColumn Y) f.edge rfl rfl ≫
      markPath h (edgeTarget (pinnedColumn Y) f.edge) _
        ((markOf_edgeSource_eq f).2.trans (markOf_pinPoint _).symm)

/-- The morphism of a 1-morphism, with names for the ends of its edge. -/
theorem pinnedClass_eq (f : a ⟶ b) {x y : levelPoint (pinned Y) 0}
    (hx : edgeSource (pinnedColumn Y) f.edge = x) (hy : edgeTarget (pinnedColumn Y) f.edge = y) :
    pinnedClass f = markPath h _ x
        ((markOf_pinPoint _).trans
          ((markOf_edgeSource_eq f).1.symm.trans (congrArg (markOf _) hx))) ≫
      HoPoint.edgeHom (p := columnPoint h x) (q := columnPoint h y) f.edge
          hx hy ≫
        markPath h y _ ((congrArg (markOf _) hy).symm.trans
          ((markOf_edgeSource_eq f).2.trans (markOf_pinPoint _).symm)) := by
  subst hx hy
  rfl

/-- **Isomorphic 1-morphisms have one morphism** when the rows are complete. -/
theorem pinnedClass_congr (hc : ∀ m, IsCompleteSegalSpace (Y.obj m)) {f g : a ⟶ b} (i : f ≅ g) :
    pinnedClass f = pinnedClass g := by
  let hZ := h.column (op ⦋0⦌)
  have := hZ.1 1
  let φ : MarkedArr.point f ⟶ MarkedArr.point g := i.hom
  have : IsIso φ := ⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩
  obtain ⟨u, us, ut, -⟩ := isPath_of_isIso (isCompleteSegalSpace_pinned_row (Y := Y) hc (op ⦋1⦌)) φ
  let hK : IsSegalSpace (constSimplicialSpace ((pinnedColumn Y) _⦋1⦌)) := isSegalSpace_const _
  obtain ⟨t, -⟩ := HoPoint.exists_arrow_eq (hZ := hK) u (p := ⟨f.edge⟩) (q := ⟨g.edge⟩) us ut
  let s₀ := (pinnedColumn Y).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
  let s₁ := (pinnedColumn Y).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
  let F := HoPoint.map (hZ := hK) (hZ' := hZ) (constSpaceMap s₀ ≫ constMap (pinnedColumn Y))
  let G := HoPoint.map (hZ := hK) (hZ' := hZ) (constSpaceMap s₁ ≫ constMap (pinnedColumn Y))
  have hF : ∀ z : ((pinnedColumn Y) _⦋1⦌) _⦋0⦌,
      edgeSource (pinnedColumn Y) z = (F.obj ⟨z⟩).point := fun z ↦
    (constMap_app_zero_apply (pinnedColumn Y) _).symm
  have hG : ∀ z : ((pinnedColumn Y) _⦋1⦌) _⦋0⦌,
      edgeTarget (pinnedColumn Y) z = (G.obj ⟨z⟩).point := fun z ↦
    (constMap_app_zero_apply (pinnedColumn Y) _).symm
  have hmain := HoPoint.comp_map_comm_of_edgeMap (𝟙 _) s₀ s₁ (Category.id_comp _)
    (Category.id_comp _) t (HoPoint.edgeHom f.edge (hF _) (hG _)) (HoPoint.arrow_edgeHom _ _ _)
    (HoPoint.edgeHom g.edge (hF _) (hG _)) (HoPoint.arrow_edgeHom _ _ _)
  have hpath : ∀ (s : (pinnedColumn Y) _⦋1⦌ ⟶ (pinnedColumn Y) _⦋0⦌),
      HoPoint.IsPath ((HoPoint.map (hZ := hK) (hZ' := hZ)
        (constSpaceMap s ≫ constMap (pinnedColumn Y))).map t) := fun s ↦
    ⟨(HoPoint.arrow t).map (constSpaceMap s),
      (constMap_app_zero_apply (pinnedColumn Y) _).symm,
      (constMap_app_zero_apply (pinnedColumn Y) _).symm, HoArrow.map_map _ _ _⟩
  rw [pinnedClass_eq f (hF _) (hG _), pinnedClass_eq g (hF _) (hG _)]
  refine Eq.trans ?_ (congrArg (· ≫ _) (eq_of_isPath h
    ((isPath_markPath h _ _ ((markOf_pinPoint a.mark).trans
      ((markOf_edgeSource_eq f).1.symm.trans (congrArg (markOf _) (hF _))))).comp (hpath s₀))
    (isPath_markPath h _ _ _)))
  rw [Category.assoc, ← reassoc_of% hmain]
  exact congrArg (fun w ↦ _ ≫ _ ≫ w)
    (eq_of_isPath h (isPath_markPath h _ _ _) ((hpath s₁).comp (isPath_markPath h _ _ _)))

/-- **Composites go to composites.** -/
theorem pinnedClass_comp (hc : ∀ m, IsCompleteSegalSpace (Y.obj m)) (f : a ⟶ b) (g : b ⟶ c) :
    pinnedClass (f ≫ g) = pinnedClass f ≫ pinnedClass g := by
  let t := filler f g
  let f' : a ⟶ b := ⟨edgeOf (pinned Y) t 0 1,
    (markOf_eq_of_cell (h := h) (fillerFirst f g).hom).1.trans f.start_eq,
    (markOf_eq_of_cell (h := h) (fillerFirst f g).hom).2.trans f.end_eq⟩
  let g' : b ⟶ c := ⟨edgeOf (pinned Y) t 1 2,
    (markOf_eq_of_cell (h := h) (fillerSecond f g).hom).1.trans g.start_eq,
    (markOf_eq_of_cell (h := h) (fillerSecond f g).hom).2.trans g.end_eq⟩
  rw [← pinnedClass_congr hc (isoOfCell (f := f') (g := f) (fillerFirst f g)),
    ← pinnedClass_congr hc (isoOfCell (f := g') (g := g) (fillerSecond f g))]
  let v (i : Fin 3) : levelPoint (pinned Y) 0 :=
    levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) t
  have hv : ∀ {i j : Fin 3} (_ : i ≤ j),
      edgeSource (pinnedColumn Y) (edgeOf (pinned Y) t i j) = v i ∧
        edgeTarget (pinnedColumn Y) (edgeOf (pinned Y) t i j) = v j := fun {i j} hij ↦ by
    obtain ⟨e₁, e₂⟩ := IsPinned.levelMap_edge_vertex t hij
    exact ⟨(congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ ↦ levelMap θ (edgeOf (pinned Y) t i j))
        (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) =
          SimplexCategory.δ (1 : Fin 2))).trans e₁,
      (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ ↦ levelMap θ (edgeOf (pinned Y) t i j))
        (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) =
          SimplexCategory.δ (0 : Fin 2))).trans e₂⟩
  have h01 := hv (i := 0) (j := 1) (by decide)
  have h12 := hv (i := 1) (j := 2) (by decide)
  have h02 := hv (i := 0) (j := 2) (by decide)
  rw [pinnedClass_eq (f ≫ g) h02.1 h02.2, pinnedClass_eq f' h01.1 h01.2,
    pinnedClass_eq g' h12.1 h12.2]
  simp only [Category.assoc]
  rw [← Category.assoc (markPath h (v 1) _ _) (markPath h _ (v 1) _),
    markPath_comp, markPath_self, Category.id_comp]
  have hd : ∀ (k i j : Fin 3), SimplexCategory.δ k = SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left →
      ((pinnedColumn Y).δ k).app (op ⦋0⦌) t = edgeOf (pinned Y) t i j := fun k i j e ↦
    congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ ↦ levelMap θ t) e
  rw [← Category.assoc (HoPoint.edgeHom _ h01.1 h01.2), HoPoint.edgeHom_comp (Z := pinnedColumn Y)
    t (hd 2 0 1 (by decide)) (hd 0 1 2 (by decide)) (hd 1 0 2 (by decide))]
  rfl

/-- **Identities go to identities.** -/
theorem pinnedClass_id (a : MarkedBicat h) :
    pinnedClass (𝟙 a) = 𝟙 (columnPoint h (pinPoint a.mark)) := by
  have e : (𝟙 a : a ⟶ a).edge =
      ((pinnedColumn Y).σ 0).app (op ⦋0⦌) (basePoint a) :=
    congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ levelMap θ (basePoint a))
      (Subsingleton.elim _ (SimplexCategory.σ (0 : Fin 1)))
  have hs : edgeSource (pinnedColumn Y) (𝟙 a : a ⟶ a).edge = basePoint a :=
    (congrArg (edgeSource (pinnedColumn Y)) e).trans (mapSpace.edgeSource_σ _ _)
  have ht : edgeTarget (pinnedColumn Y) (𝟙 a : a ⟶ a).edge = basePoint a :=
    (congrArg (edgeTarget (pinnedColumn Y)) e).trans (mapSpace.edgeTarget_σ _ _)
  have hid : HoPoint.edgeHom (p := columnPoint h (basePoint a))
      (q := columnPoint h (basePoint a)) (𝟙 a : a ⟶ a).edge hs ht = 𝟙 _ :=
    HoPoint.arrow_injective ((HoPoint.arrow_edgeHom _ _ _).trans
      ((congrArg HoArrow.ofEdge e).trans
      (HoArrow.id_eq_ofEdge (X := pinnedColumn Y) (basePoint a)).symm))
  rw [pinnedClass_eq _ hs ht, hid, Category.id_comp, markPath_comp, markPath_self]

/-- **The morphism of an edge with constant pins is that of its pinned edge.** -/
theorem arrow_pinnedClass_valueArr (hrows : ∀ m, IsSegalSpace (Y.obj m))
    (hcols : ∀ m, IsSegalSpace (Y ⋙ (evaluation _ _).obj m)) (e : levelPoint Y 1)
    {x y : levelPoint Y 0} (hx : startOf e = x) (hy : endOf e = y) :
    HoPoint.arrow (pinnedClass (valueArr hrows hcols e hx hy)) =
      HoArrow.ofEdge (X := pinnedColumn Y) (pinAt (Y := Y) (n := 1) e) := by
  have h : ∀ (v : Fin 2) (z : levelPoint Y 0) (θ : ⦋0⦌ ⟶ ⦋1⦌),
      θ = SimplexCategory.const ⦋0⦌ ⦋1⦌ v → levelMap θ e = z →
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (pinAt e) = pinPoint z := by
    rintro v z _ rfl rfl
    exact levelMap_const_pinAt e v
  have hs : edgeSource (pinnedColumn Y) (valueArr hrows hcols e hx hy).edge = pinPoint x :=
    h 0 x _ (by decide) hx
  have ht : edgeTarget (pinnedColumn Y) (valueArr hrows hcols e hx hy).edge = pinPoint y :=
    h 1 y _ (by decide) hy
  rw [pinnedClass_eq _ hs ht, markPath_self, markPath_self]
  simp only [Category.id_comp, Category.comp_id]
  exact HoPoint.arrow_edgeHom _ _ _

variable {h' : IsMarked (pinnedMark Y')}

/-- The edge of a 1-morphism moved along any paths to the constant pins has its morphism. -/
theorem arrow_edgeHom_eq_pinnedClass (f : a ⟶ b) {x y p q : levelPoint (pinned Y) 0}
    (hp : p = pinPoint a.mark) (hq : q = pinPoint b.mark)
    (hx : edgeSource (pinnedColumn Y) f.edge = x) (hy : edgeTarget (pinnedColumn Y) f.edge = y)
    {u : columnPoint h p ⟶ columnPoint h x} (hu : HoPoint.IsPath u)
    {w : columnPoint h y ⟶ columnPoint h q} (hw : HoPoint.IsPath w) :
    HoPoint.arrow (u ≫ HoPoint.edgeHom f.edge hx hy ≫ w) = HoPoint.arrow (pinnedClass f) := by
  subst hp hq
  rw [pinnedClass_eq f hx hy, eq_of_isPath h hu (isPath_markPath h _ _ ((markOf_pinPoint _).trans
      ((markOf_edgeSource_eq f).1.symm.trans (congrArg (markOf _) hx)))),
    eq_of_isPath h hw (isPath_markPath h _ _ ((congrArg (markOf _) hy).symm.trans
      ((markOf_edgeSource_eq f).2.trans (markOf_pinPoint _).symm)))]

/-- **Naturality.** A map of spaces carries the morphism of a 1-morphism to that of its image. -/
theorem arrow_map_pinnedClass (φ : Y ⟶ Y') {a' b' : MarkedBicat h'}
    (ha : mapPoint φ a.mark = a'.mark) (hb : mapPoint φ b.mark = b'.mark) (f : a ⟶ b)
    (f' : a' ⟶ b') (hf : mapPoint (pinnedMap φ) f.edge = f'.edge) :
    (HoPoint.arrow (pinnedClass f)).map
        (Functor.whiskerRight (pinnedMap φ) ((evaluation _ _).obj (op ⦋0⦌))) =
      HoPoint.arrow (pinnedClass f') := by
  let ψ := Functor.whiskerRight (pinnedMap φ) ((evaluation _ _).obj (op ⦋0⦌))
  let hZ' := h'.column (op ⦋0⦌)
  let Φ := HoPoint.map (hZ := h.column (op ⦋0⦌)) (hZ' := hZ') ψ
  have hx : edgeSource (pinnedColumn Y') f'.edge =
      (ψ.app (op ⦋0⦌)).app (op ⦋0⦌) (edgeSource (pinnedColumn Y) f.edge) :=
    (congrArg (edgeSource (pinnedColumn Y')) hf.symm).trans (edgeSource_map ψ _)
  have hy : edgeTarget (pinnedColumn Y') f'.edge =
      (ψ.app (op ⦋0⦌)).app (op ⦋0⦌) (edgeTarget (pinnedColumn Y) f.edge) :=
    (congrArg (edgeTarget (pinnedColumn Y')) hf.symm).trans (edgeTarget_map ψ _)
  have he : Φ.map (HoPoint.edgeHom (Z := pinnedColumn Y)
      (p := columnPoint h _) (q := columnPoint h _) f.edge rfl rfl) =
      HoPoint.edgeHom f'.edge hx hy := by
    refine HoPoint.eq_edgeHom_iff.2 ((HoPoint.arrow_map ψ _).trans ?_)
    rw [HoPoint.arrow_edgeHom, HoArrow.map_ofEdge]
    exact congrArg HoArrow.ofEdge hf
  refine (HoPoint.arrow_map (hZ' := hZ') ψ _).symm.trans ?_
  rw [pinnedClass, Functor.map_comp, Functor.map_comp, he]
  exact arrow_edgeHom_eq_pinnedClass f' ((mapPoint_pinnedMap_pinPoint φ _).trans (congrArg _ ha))
    ((mapPoint_pinnedMap_pinPoint φ _).trans (congrArg _ hb)) hx hy
    ((isPath_markPath h _ _ _).map ψ) ((isPath_markPath h _ _ _).map ψ)

end CobordismLow.DimensionTwo.DualPart
