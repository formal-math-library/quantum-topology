import Canon.CobordismGeneral.Values.Proofs.Exchange.Squares
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.ThreeBoxes
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedPaths

/-!
# Squares at a shape of pairs

In a family of bisimplicial Segal spaces a pinned square gives a cell between its two rows.  A
square at a shape of pairs gives, through the composite, the composite of the cells of its two
factors; a factor which is invertible and idle at the source may be taken out.  Conjugate cells
are isomorphic objects of the category of arrows.

## Main definitions and results

* `CobordismGeneral.Exchange.ShapeSquare`, `rowHom`: pinned squares and their rows.
* `CobordismGeneral.Exchange.nonempty_arrowIso_compMap`: the square of a composite.
* `CobordismGeneral.Exchange.CompObj.nonempty_arrowIso_fst`, `nonempty_arrowIso_snd`
* `CobordismGeneral.Exchange.nonempty_arrowIso_of_π₀_mk_eq`
-/

universe w v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart
open scoped Bicategory Prod

noncomputable section

namespace CobordismGeneral.Exchange

variable {K : Type u} [Category.{v} K] {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})}

/-- The pinned squares over `m` consecutive edges at a shape. -/
abbrev ShapeSquare (Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})) (m : ℕ) (k : K) :
    Type w :=
  (((pinned (Y.obj k)) _⦋m⦌) _⦋1⦌) _⦋0⦌

section Factors

variable {C : Type*} [Category C] {C' : Type*} [Category C'] {f f' : C} {g g' o : C'}

/-- A pair with an invertible second arrow is isomorphic to one with an identity there. -/
def arrowIsoSnd (φ : f ⟶ f') (χ : g ⟶ g') [IsIso χ] (r : g ≅ o) :
    Arrow.mk (φ ×ₘ χ) ≅ Arrow.mk (φ ×ₘ 𝟙 o) :=
  Arrow.isoMk (Iso.prod (Iso.refl f) r) (Iso.prod (Iso.refl f') ((asIso χ).symm ≪≫ r))
    (Prod.ext (by simp) (by simp))

/-- A pair with an invertible first arrow is isomorphic to one with an identity there. -/
def arrowIsoFst {c c' e : C} (φ : c ⟶ c') (χ : g ⟶ g') [IsIso φ] (r : c ≅ e) :
    Arrow.mk (φ ×ₘ χ) ≅ Arrow.mk (𝟙 e ×ₘ χ) :=
  Arrow.isoMk (Iso.prod r (Iso.refl g)) (Iso.prod ((asIso φ).symm ≪≫ r) (Iso.refl g'))
    (Prod.ext (by simp) (by simp))

end Factors

variable {hY : IsSegalFamily Y} {k : K} {x y : ShapeBicat hY k}

/-- A row of a pinned square as a 1-morphism between the marks of its columns. -/
def rowHom (T : ShapeSquare Y 1 k) (i : Fin 2) (hx : columnMark (columnAt 0 T) = x.mark)
    (hy : columnMark (columnAt 1 T) = y.mark) : x ⟶ y where
  edge := rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) T
  start_eq := (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark (Y.obj k))
      (levelMap θ (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) T)))
      (by decide : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans
    ((markOf_edgeRow i 0 rfl).trans hx)
  end_eq := (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark (Y.obj k))
      (levelMap θ (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) T)))
      (by decide : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).trans
    ((markOf_edgeRow i 1 rfl).trans hy)

variable (T : ShapeSquare Y 1 k) {f f' : x ⟶ y} (hf : edgeSource _ T = f.edge)
  (hf' : edgeTarget _ T = f'.edge)

/-- A pinned square over one in the component of an idle one is an invertible cell. -/
theorem isIso_squareCell {u : levelPoint (Y.obj k) 1}
    (h : SSet.π₀.mk (imageAt (pinnedι _) T) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) u)) :
    IsIso (squareCell T hf hf') := by
  have := isIso_edgeHom_of_π₀_mk_eq_σ (hY.row k) (hY.column k) T
    (p := f.point) (q := f'.point) hf hf' h
  exact (isoOfCell (@asIso _ _ _ _ _ this)).isIso_hom

/-- A 1-morphism in the component of a degenerate one is an identity. -/
theorem nonempty_iso_id {g : x ⟶ x} {z : levelPoint (pinned (Y.obj k)) 0}
    (h : SSet.π₀.mk g.edge = SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) z)) :
    Nonempty (g ≅ 𝟙 x) :=
  (nonempty_iso_id_of_π₀_mk_eq_σ g z h).map isoOfCell

/-- Squares with wholes in one component give conjugate cells. -/
theorem nonempty_arrowIso_of_π₀_mk_eq {T' : ShapeSquare Y 1 k} {g g' : x ⟶ y}
    (hg : edgeSource _ T' = g.edge) (hg' : edgeTarget _ T' = g'.edge)
    (h : SSet.π₀.mk T = SSet.π₀.mk T') :
    Nonempty (Arrow.mk (squareCell T hf hf') ≅ Arrow.mk (squareCell T' hg hg')) := by
  obtain ⟨a, b, e⟩ := HoPoint.exists_iso_comp_edgeHom
    (hZ := (isMarked_shape hY k).isPinned.segal 1) h (p := f.point) (q := f'.point)
    (p' := g.point) (q' := g'.point) hf hf' hg hg'
  exact ⟨Arrow.isoMk (isoOfCell a) (isoOfCell b) e.symm⟩

variable {k' : K} (g : k ⟶ k') {a b : ShapeBicat hY k'} (hx : (shapeMap hY g).obj x = a)
  (hy : (shapeMap hY g).obj y = b)

include hf in
/-- The source row of an image of a square. -/
theorem edgeSource_imageAt :
    edgeSource _ (imageAt (pinnedMap (Y.map g)) T) = ((imageHom hY g hx hy).obj f).edge :=
  (edgeSource_map _ T).trans ((congrArg _ hf).trans (edge_imageHom hY g hx hy f).symm)

include hf' in
/-- The target row of an image of a square. -/
theorem edgeTarget_imageAt :
    edgeTarget _ (imageAt (pinnedMap (Y.map g)) T) = ((imageHom hY g hx hy).obj f').edge :=
  (edgeTarget_map _ T).trans ((congrArg _ hf').trans (edge_imageHom hY g hx hy f').symm)

/-- The image of the cell of a square is the cell of its image, with the rows named. -/
theorem imageHom_map_squareCell :
    (imageHom hY g hx hy).map (squareCell T hf hf') =
      squareCell _ (edgeSource_imageAt T hf g hx hy) (edgeTarget_imageAt T hf' g hx hy) :=
  (imageHom_map_edgeHom g hx hy T hf hf').choose_spec.choose_spec

variable {A B D : K} {s : ShapePair Y A B D}

/-- **The square of a composite** is the composite of the cells of the factors. -/
theorem nonempty_arrowIso_compMap {a a' : ShapeBicat hY A} {b b' : ShapeBicat hY B}
    {d d' : ShapeBicat hY D} (w : CompObj hY s a b d) (w' : CompObj hY s a' b' d')
    (T : ShapeSquare Y 1 s.shape) {f f' : w.pair ⟶ w'.pair} (hf : edgeSource _ T = f.edge)
    (hf' : edgeTarget _ T = f'.edge) {S : ShapeSquare Y 1 D}
    (hS : S = imageAt (pinnedMap (Y.map s.compMap)) T) {l l' : d ⟶ d'}
    (hl : edgeSource _ S = l.edge) (hl' : edgeTarget _ S = l'.edge) :
    Nonempty (Arrow.mk (squareCell _ hl hl') ≅
      Arrow.mk ((CompObj.comp w w').map ((CompObj.pairFun w w').map (squareCell T hf hf')))) := by
  subst hS
  obtain rfl : l = (imageHom hY s.compMap w.comp_eq w'.comp_eq).obj f :=
    MarkedArr.ext' (hl.symm.trans (edgeSource_imageAt T hf _ _ _))
  obtain rfl : l' = (imageHom hY s.compMap w.comp_eq w'.comp_eq).obj f' :=
    MarkedArr.ext' (hl'.symm.trans (edgeTarget_imageAt T hf' _ _ _))
  rw [← imageHom_map_squareCell T hf hf' s.compMap w.comp_eq w'.comp_eq]
  exact ⟨Arrow.isoMk ((CompObj.pairIso w w').app f).symm ((CompObj.pairIso w w').app f').symm
    ((CompObj.pairIso w w').inv.naturality (squareCell T hf hf')).symm⟩

namespace CompObj

variable {a a' : ShapeBicat hY A} {b b' : ShapeBicat hY B} {d d' : ShapeBicat hY D}

/-- An invertible second factor, idle at the source, may be taken out. -/
theorem nonempty_arrowIso_fst (w : CompObj hY s a b d) (w' : CompObj hY s a' b d')
    {f f' : a ⟶ a'} {g g' : b ⟶ b} (φ : f ⟶ f') (χ : g ⟶ g') [IsIso χ] (r : g ≅ 𝟙 b) :
    Nonempty (Arrow.mk ((comp w w').map ((φ, χ) : (f, g) ⟶ (f', g'))) ≅
      Arrow.mk ((comp w w').map ((φ, 𝟙 (𝟙 b)) : (f, 𝟙 b) ⟶ (f', 𝟙 b)))) :=
  ⟨(comp w w').mapArrow.mapIso (arrowIsoSnd φ χ r)⟩

/-- An invertible first factor, idle at the source, may be taken out. -/
theorem nonempty_arrowIso_snd (w : CompObj hY s a b d) (w' : CompObj hY s a b' d')
    {f f' : a ⟶ a} {g g' : b ⟶ b'} (φ : f ⟶ f') (χ : g ⟶ g') [IsIso φ] (r : f ≅ 𝟙 a) :
    Nonempty (Arrow.mk ((comp w w').map ((φ, χ) : (f, g) ⟶ (f', g'))) ≅
      Arrow.mk ((comp w w').map ((𝟙 (𝟙 a), χ) : (𝟙 a, g) ⟶ (𝟙 a, g')))) :=
  ⟨(comp w w').mapArrow.mapIso (arrowIsoFst φ χ r)⟩

end CompObj

end CobordismGeneral.Exchange
