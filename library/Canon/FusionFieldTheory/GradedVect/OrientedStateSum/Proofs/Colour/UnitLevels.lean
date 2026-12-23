import Canon.CobordismGeneral.Values.Proofs.Forced.CounitSquares
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LiftUniqueness
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.UnitSquare
import Canon.FusionFieldTheory.Proofs.Extension.RowLabel
import Canon.FusionFieldTheory.Proofs.Extension.RowPins
import Canon.Lemmas.Bicategory.WhiskerInverse

/-!
# Units from composite boxes

Over a map of bisimplicial spaces with lifts of cells of given target, which reflects
isomorphisms and in which such lifts are unique, let a triangle have its second short edge the long
one of a triangle with degenerate image, and let a further triangle compose the first short edge
with the first one of that. If the square onto the long edge of the first triangle and one onto
that of the further triangle have one image, carrying a unit, then the first square carries a unit
along a second map as soon as the source of the other is left adjoint to the last short edge there.

## Main results

* `FusionFieldTheory.Colour.exists_adjunction_unit_of_composite`: **the criterion.**
* `FusionFieldTheory.Colour.exists_iso_of_degenerate`: **the comparison in the base.**
* `FusionFieldTheory.Colour.isUnitSquare_of_composite`: **the square carries a unit.**
-/

open CategoryTheory Simplicial Opposite Bicategory HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (bracket_triangleOf)

noncomputable section

namespace FusionFieldTheory.Colour

section Formal

universe w v u w' v' u' w'' v'' u''

/-- An invertible last edge is absorbed by the inverse of its triangle. -/
theorem eq_whiskerRight_comp_of_iso_id {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b}
    {g : b ⟶ a} {p₀ q : a ⟶ a} (u : q ≅ 𝟙 a) (p : p₀ ≅ 𝟙 a) (ψ : p₀ ⟶ f ≫ g) (ζ : g ≅ g ≫ q)
    (hu : ζ.hom ≫ g ◁ u.hom ≫ (ρ_ g).hom = 𝟙 g) :
    p.inv ≫ ψ = (p.symm ≪≫ (ρ_ p₀).symm ≪≫ whiskerLeftIso p₀ u.symm).hom ≫ ψ ▷ q ≫
      (α_ f g q).hom ≫ f ◁ ζ.inv := by
  have hinv : ζ.inv = g ◁ u.hom ≫ (ρ_ g).hom := by
    rw [← cancel_epi ζ.hom, Iso.hom_inv_id, hu]
  simp only [hinv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
  refine congrArg (p.inv ≫ ·) ?_
  calc
    ψ = 𝟙 _ ⊗≫ (p₀ ◁ (u.inv ≫ u.hom) ≫ ψ ▷ 𝟙 a) ⊗≫ 𝟙 _ := by
      rw [u.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ p₀ ◁ u.inv ⊗≫ (ψ ▷ q ≫ (f ≫ g) ◁ u.hom) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by bicategory

variable {B : Type u} [Bicategory.{w, v} B] {B' : Type u'} [Bicategory.{w', v'} B']
  {B'' : Type u''} [Bicategory.{w'', v''} B''] (P : B ⥤ᵖ B') (S : B ⥤ᵖ B'')

/-- **The criterion.** A cell `w` to `f ≫ f₂` over a unit is one along `S`, once it has the image
of the cell built from `φ : v₀ ⟶ f ≫ h` and `h ≫ v ≅ f₂` up to an isomorphism of sources, with
the image of `v` invertible and that of `v₀` along `S` left adjoint to that of `v`. -/
theorem exists_adjunction_unit_of_composite
    (lift : ∀ {x y : B} (f : x ⟶ y) {F : P.obj x ⟶ P.obj y} (θ : F ⟶ P.map f),
      ∃ (f' : x ⟶ y) (φ : f' ⟶ f) (i : P.map f' ≅ F), P.map₂ φ = i.hom ≫ θ)
    (reflect : ∀ {x y : B} {f g : x ⟶ y} (φ : f ⟶ g), IsIso (P.map₂ φ) → IsIso φ)
    (uniq : ∀ {x y : B} {s t f : x ⟶ y} (σ : s ⟶ f) (τ : t ⟶ f) (j : P.map s ≅ P.map t),
      P.map₂ σ = j.hom ≫ P.map₂ τ → ∃ c : s ≅ t, c.hom ≫ τ = σ)
    {a b m : B} {f : a ⟶ b} {f₂ : b ⟶ a} {h : b ⟶ m} {v : m ⟶ a} (i₂ : h ≫ v ≅ f₂) {r : m ⟶ b}
    (adj : r ⊣ h) {v₀ : a ⟶ m} (φ : v₀ ⟶ f ≫ h) (w : 𝟙 a ⟶ f ≫ f₂)
    (i₀ : 𝟙 (P.obj a) ≅ P.map v₀ ≫ P.map v) (k₀ : P.map v ≫ P.map v₀ ≅ 𝟙 (P.obj m))
    (hφ : (P.mapId a).inv ≫ P.map₂ w ≫ (P.mapComp f f₂).hom =
      i₀.hom ≫ (P.map₂ φ ≫ (P.mapComp f h).hom) ▷ P.map v ≫ (α_ _ _ _).hom ≫
        P.map f ◁ ((P.mapComp h v).inv ≫ P.map₂ i₂.hom))
    (A : P.map f ⊣ P.map f₂)
    (hA : (P.mapId a).inv ≫ P.map₂ w ≫ (P.mapComp f f₂).hom = A.unit)
    (A₀ : S.map v₀ ⊣ S.map v) :
    ∃ A' : S.map f ⊣ S.map f₂,
      A'.unit = (S.mapId a).inv ≫ S.map₂ w ≫ (S.mapComp f f₂).hom := by
  let E := Equivalence.mkOfAdjointifyCounit i₀ k₀
  let e : P.map v₀ ⊣ P.map v :=
    { unit := E.unit.hom, counit := E.counit.hom, left_triangle := E.left_triangle_hom,
      right_triangle := E.right_triangle_hom }
  have : IsIso e.unit := E.unit.isIso_hom
  let s : P.map f₂ ≅ P.map h ≫ P.map v := P.map₂Iso i₂.symm ≪≫ P.mapComp h v
  let A₂ := A.ofIsoRight s
  have hA₂ : e.unit ≫ (P.map₂ φ ≫ (P.mapComp f h).hom) ▷ P.map v ≫ (α_ _ _ _).hom = A₂.unit := by
    change i₀.hom ≫ _ = A.unit ≫ P.map f ◁ s.hom
    rw [← hA, hφ]
    simp only [s, Iso.trans_hom, Category.assoc, ← whiskerLeft_comp, PrelaxFunctor.map₂Iso_hom,
      Iso.symm_hom, ← PrelaxFunctor.map₂_comp_assoc]
    simp
  obtain ⟨v₁, φ₁, i, hφ₁, ξ, hξ⟩ := exists_lift_factor P lift reflect adj e A₂
  have hX : P.map₂ φ ≫ (P.mapComp f h).hom = i.inv ≫ P.map₂ φ₁ ≫ (P.mapComp f h).hom :=
    eq_of_whiskerRight_eq k₀ (by
      have := hA₂.trans hφ₁.symm
      rwa [cancel_epi, cancel_mono] at this)
  rw [← Category.assoc, cancel_mono] at hX
  obtain ⟨c, -⟩ := uniq φ φ₁ i.symm hX
  refine exists_adjunction_unit_of_lift P S uniq i₂ adj e A₂ i hφ₁ ξ hξ w ?_
    (A₀.ofIsoLeft (S.map₂Iso c))
  change _ = A.unit ≫ P.map f ◁ s.hom
  rw [← hA]
  simp only [s, Iso.trans_hom, Category.assoc, whiskerLeft_comp, PrelaxFunctor.map₂Iso_hom,
    Iso.symm_hom]

end Formal

section Base

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- **The comparison in the base.** When the second triangle is the first and the third is
degenerate, the unit read on the first is the cell of the second beside the invertible last edge,
followed by the inverse of the third. -/
theorem exists_iso_of_degenerate {a b m : MarkedBicat (isMarked_pinned hrows hcols)}
    {f : a ⟶ b} {g : b ⟶ a} {hh : b ⟶ m} {v : m ⟶ a} {v₀ : a ⟶ m}
    {L T N : levelPoint (pinned Y) 2} {P Q : levelPoint (pinned Y) 1}
    (hT : T = L) (hQ : Q = P) (hN : N = levelMap (SimplexCategory.σ (1 : Fin 2)) g.edge)
    (ef : edgeOf (pinned Y) L 0 1 = f.edge) (eg : edgeOf (pinned Y) L 1 2 = g.edge)
    (ef' : edgeOf (pinned Y) T 0 1 = f.edge) (eh : edgeOf (pinned Y) T 1 2 = hh.edge)
    (eh' : edgeOf (pinned Y) N 0 1 = hh.edge) (ev : edgeOf (pinned Y) N 1 2 = v.edge)
    (eg' : edgeOf (pinned Y) N 0 2 = g.edge) (e₀ : edgeOf (pinned Y) Q 0 1 = v₀.edge)
    (w : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) P 0 1)
      (edgeOf (pinned Y) L 0 2))
    (w' : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) Q 0 1)
      (edgeOf (pinned Y) T 0 2))
    (hw : HoPoint.arrow w = HoPoint.arrow w')
    (φ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) P 0 1) (idArr a).edge)
    [IsIso φ] :
    let η : 𝟙 a ⟶ f ≫ g := (show (idArr a).point ⟶ (compArr f g).point from
      inv φ ≫ w ≫ bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk ef)) (eqToHom (congrArg HoPoint.mk eg)))
    let ψ : v₀ ⟶ f ≫ hh := (show v₀.point ⟶ (compArr f hh).point from
      eqToHom (congrArg HoPoint.mk e₀.symm) ≫ w' ≫
        bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide)
          (eqToHom (congrArg HoPoint.mk ef')) (eqToHom (congrArg HoPoint.mk eh)))
    let ζ : g ⟶ hh ≫ v := (show g.point ⟶ (compArr hh v).point from
      eqToHom (congrArg HoPoint.mk eg'.symm) ≫
        bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide)
          (eqToHom (congrArg HoPoint.mk eh')) (eqToHom (congrArg HoPoint.mk ev)))
    ∃ (j : 𝟙 a ≅ v₀ ≫ v) (_ : v ≫ v₀ ≅ 𝟙 m), ∀ ζ' : g ≅ hh ≫ v, ζ'.hom = ζ →
      η = j.hom ≫ ψ ▷ v ≫ (α_ f hh v).hom ≫ f ◁ ζ'.inv := by
  subst hT hQ
  obtain rfl : a = m := congrArg MarkedBicat.mk (g.end_eq.symm.trans
    ((congrArg (fun e => markOf _ (endOf e)) (eg.symm.trans eh)).trans hh.end_eq))
  obtain rfl : hh = g := MarkedArr.ext' (eh.symm.trans eg)
  intro η ψ ζ
  obtain ⟨u, hu⟩ : ∃ u : v ≅ 𝟙 a, ζ ≫ hh ◁ u.hom ≫ (ρ_ hh).hom = 𝟙 hh := by
    have hmk : markAt (pinnedMark Y) N 1 = a.mark := by
      refine (congrArg (markOf _) (IsPinned.levelMap_edge_vertex N
        (by decide : (1 : Fin 3) ≤ 2)).1).symm.trans ?_
      rw [ev]; exact v.start_eq
    have e₁₁ : edgeOf (pinned Y) N 1 2 = edgeOf (pinned Y) N 1 1 := by
      rw [hN]
      exact (IsPinned.levelMap_levelMap rfl _).trans (Eq.trans
        (congrArg (fun θ : ⦋1⦌ ⟶ ⦋1⦌ => levelMap θ hh.edge) (by decide))
        (IsPinned.levelMap_levelMap rfl _).symm)
    let u : v ≅ 𝟙 a := isoOfCell (eqToIso (congrArg HoPoint.mk (ev.symm.trans e₁₁)) ≪≫
      asIso (unitCell (a := a) N 1 hmk))
    refine ⟨u, ?_⟩
    have eL : triangleOf (pinned Y) N 0 1 2 = triangleOf (pinned Y) N 0 1 1 := by
      rw [hN]
      exact (IsPinned.levelMap_levelMap rfl _).trans (Eq.trans
        (congrArg (fun θ : ⦋2⦌ ⟶ ⦋1⦌ => levelMap θ hh.edge) (by decide))
        (IsPinned.levelMap_levelMap rfl _).symm)
    have e₀₂ : edgeOf (pinned Y) N 0 2 = edgeOf (pinned Y) N 0 1 := eg'.trans eh'.symm
    change (eqToHom _ ≫ bracket _ _ _ _) ≫ horCell (𝟙 hh.point) u.hom ≫
      (rightUnitorIso hh).hom = 𝟙 hh.point
    rw [Category.assoc, ← Category.assoc (bracket _ _ _ _), bracket_horCell, Category.comp_id]
    have hb := bracket_triangleOf hrows hcols (L := N) (L' := N) (i := 0) (j := 1) (l := 1)
      (by decide) le_rfl eL rfl e₁₁ e₀₂ (f := hh) (g := idArr a)
      (eqToHom (congrArg HoPoint.mk eh')) (unitCell N 1 hmk)
    simp only [eqToHom_refl, Category.id_comp] at hb
    have hd : eqToHom (congrArg HoPoint.mk ev) ≫ u.hom =
        eqToHom (congrArg HoPoint.mk e₁₁) ≫ unitCell (a := a) N 1 hmk :=
      eqToHom_trans_assoc (congrArg HoPoint.mk ev) (congrArg HoPoint.mk (ev.symm.trans e₁₁)) _
    rw [hd]
    refine (congrArg (fun t => _ ≫ t ≫ _) hb).trans ?_
    rw [Category.assoc, bracket_rightUnitor, eqToHom_trans, eqToHom_trans, eqToHom_refl]
  let p : v₀ ≅ 𝟙 a := isoOfCell ((eqToIso (congrArg HoPoint.mk e₀)).symm ≪≫ asIso φ)
  let j : 𝟙 a ≅ v₀ ≫ v :=
    p.symm ≪≫ (ρ_ v₀).symm ≪≫ whiskerLeftIso v₀ u.symm
  refine ⟨j, whiskerRightIso u v₀ ≪≫ λ_ v₀ ≪≫ p, fun ζ' hζ' => ?_⟩
  have hη : η = p.inv ≫ ψ := by
    obtain rfl : w = w' := HoPoint.arrow_injective hw
    change inv φ ≫ _ = (inv φ ≫ eqToHom (congrArg HoPoint.mk e₀)) ≫ eqToHom _ ≫ _
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [hη]
  exact eq_whiskerRight_comp_of_iso_id u p ψ ζ' (by rw [hζ']; exact hu)

end Base

section Images

variable {W W' : SimplicialObject (SimplicialObject SSet.{0})} {S S' : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
  {h' : IsMarked σ'} (F : MarkMap h h') {a b c : MarkedBicat h}

/-- The image of a cell and that of its inverse cancel. -/
theorem mapCell_inv_assoc {x y : levelPoint W 1} {x' y' : levelPoint W' 1}
    (hx : mapPoint F.space x = x') (hy : mapPoint F.space y = y') (φ : h.isPinned.Cell x y)
    [IsIso φ] {z : levelPoint W' 1} (t : h'.isPinned.Cell x' z) :
    h.isPinned.mapCell h'.isPinned F.space hx hy φ ≫
      h.isPinned.mapCell h'.isPinned F.space hy hx (inv φ) ≫ t = t :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t)
    ((h.isPinned.mapCell_comp h'.isPinned F.space φ (inv φ)).symm.trans
      ((congrArg _ (IsIso.hom_inv_id φ)).trans (h.isPinned.mapCell_id h'.isPinned F.space)))).trans
        (Category.id_comp t))

/-- The image of a cell onto a composite, read on the image of its triangle. -/
theorem cell_comp_bracket {s : a ⟶ c} {f : a ⟶ b} {g : b ⟶ c} {L : levelPoint W 2}
    {P : levelPoint W 1} (σ₀ : h.isPinned.Cell s.edge (edgeOf W P 0 1))
    (w : h.isPinned.Cell (edgeOf W P 0 1) (edgeOf W L 0 2))
    (α : h.isPinned.Cell (edgeOf W L 0 1) f.edge) (β : h.isPinned.Cell (edgeOf W L 1 2) g.edge) :
    F.cell (f := s) (g := compArr f g)
        (σ₀ ≫ w ≫ bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide) α β) ≫
        F.compCell f g =
      h.isPinned.mapCell h'.isPinned F.space rfl (IsPinned.mapPoint_edgeOf F.space P 0 1) σ₀ ≫
        h.isPinned.mapCell h'.isPinned F.space (IsPinned.mapPoint_edgeOf F.space P 0 1)
          (IsPinned.mapPoint_edgeOf F.space L 0 2) w ≫
        bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide) (F.toArr α) (F.toArr β) := by
  rw [← F.toArr_bracket, ← Category.assoc (h.isPinned.mapCell _ _ _ _ w),
    ← Category.assoc (h.isPinned.mapCell _ _ _ _ σ₀)]
  refine congrArg (· ≫ _) ?_
  exact (h.isPinned.mapCell_comp h'.isPinned F.space
    (hy := IsPinned.mapPoint_edgeOf F.space P 0 1) σ₀ _).trans (congrArg (_ ≫ ·)
      (h.isPinned.mapCell_comp h'.isPinned F.space
        (hy := IsPinned.mapPoint_edgeOf F.space L 0 2) w _))

end Images

section Join

variable {Y Y₁ Y₂ : SimplicialObject (SimplicialObject SSet.{0})} (φ₁ : Y ⟶ Y₁) (φ₂ : Y ⟶ Y₂)
  (hr : ∀ a, IsSegalSpace (Y.obj a)) (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (hr₁ : ∀ a, IsSegalSpace (Y₁.obj a)) (hc₁ : ∀ b, IsSegalSpace (Y₁ ⋙ (evaluation _ _).obj b))
  (hr₂ : ∀ a, IsSegalSpace (Y₂.obj a)) (hc₂ : ∀ b, IsSegalSpace (Y₂ ⋙ (evaluation _ _).obj b))
  (h₁ : IsHomotopyPullback ((Y _⦋1⦌).δ (n := 0) 0) ((φ₁.app (op ⦋1⦌)).app (op ⦋1⦌))
    ((φ₁.app (op ⦋1⦌)).app (op ⦋0⦌)) ((Y₁ _⦋1⦌).δ (n := 0) 0))
  (h₀ : IsHomotopyPullback ((Y _⦋0⦌).δ (n := 0) 0) ((φ₁.app (op ⦋0⦌)).app (op ⦋1⦌))
    ((φ₁.app (op ⦋0⦌)).app (op ⦋0⦌)) ((Y₁ _⦋0⦌).δ (n := 0) 0))
  (hY₁ : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
    ((Y₁ _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))
  (hY₁c : ∀ a, IsCompleteSegalSpace (Y₁.obj a))

/-- A square with columns standing still has a pinned square with constant pins. -/
theorem exists_pinned_square {k : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {x : Fin 2 → levelPoint Y 0}
    (hk : ∀ i, columnAt i k = Extension.degenerateColumn 1 (x i)) :
    ∃ K : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌, imageAt (pinnedι Y) K = k ∧
      (∀ i, columnAt i K = Extension.degenerateColumn 1 (pinPoint (x i))) ∧
      ∀ l : Fin 2, rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) K =
        pinAt (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) k) := by
  obtain ⟨K, hK, hKv⟩ := Extension.exists_pinned_gridFamily k
    (fun i => Extension.degenerateColumn 1 (pinPoint (x i))) fun i => by
      rw [hk]
      exact (rowAt_imageAt _ _ _).symm.trans (congrArg (rowAt _) (mapPoint_pinnedι_pinPoint (x i)))
  refine ⟨K, hK, hKv, fun l => pinned_point_ext ?_ fun v => ?_⟩
  · rw [mapPoint_pinnedι_pinAt, ← hK]
    exact (rowAt_imageAt _ _ K).symm
  · have e : ∀ {W : SimplicialObject (SimplicialObject SSet.{0})}
        (T : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌),
        levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) T) =
          rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) (columnAt v T) :=
      fun T => columnAt_rowAt _ v T
    rw [levelMap_const_pinAt, e, e, hKv, hk, Extension.rowAt_degenerateColumn,
      Extension.rowAt_degenerateColumn, Extension.degenerateColumn_zero,
      Extension.degenerateColumn_zero]

/-- Pinned squares with columns standing still are carried to one with the same image. -/
theorem imageAt_pinnedMap_eq {K K' : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {x x' : Fin 2 → levelPoint Y 0}
    (hK : ∀ i, columnAt i K = Extension.degenerateColumn 1 (pinPoint (x i)))
    (hK' : ∀ i, columnAt i K' = Extension.degenerateColumn 1 (pinPoint (x' i)))
    (hx : ∀ i, mapPoint φ₁ (x i) = mapPoint φ₁ (x' i))
    (h : imageAt φ₁ (imageAt (pinnedι Y) K) = imageAt φ₁ (imageAt (pinnedι Y) K')) :
    imageAt (pinnedMap φ₁) K = imageAt (pinnedMap φ₁) K' := by
  refine Extension.pinned_gridFamily_ext ?_ fun i => ?_
  · have e : ∀ T, imageAt (pinnedι Y₁) (imageAt (pinnedMap φ₁) T) =
        imageAt φ₁ (imageAt (pinnedι Y) T) := fun T =>
      congrArg (fun t => ((t.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) T)
        (pinnedMap_comp_pinnedι φ₁)
    rw [e, e, h]
  · rw [columnAt_imageAt, columnAt_imageAt, hK, hK', ← rowAt_imageAt, ← rowAt_imageAt]
    refine congrArg (rowAt _) ?_
    exact (mapPoint_pinnedMap_pinPoint φ₁ (x i)).trans
      ((congrArg pinPoint (hx i)).trans (mapPoint_pinnedMap_pinPoint φ₁ (x' i)).symm)

include hr hc hr₁ hc₁ h₁ h₀ hY₁ hY₁c in
/-- **The square carries a unit.** The triangle `T` composes the first short edge of `z` with
the first of `N`, whose long edge is the second of `z`; over `φ₁` the triangle `T` is `z`, `N` is
degenerate and the squares `k`, `k'` onto the long edges of `z`, `T` are one unit square. -/
theorem isUnitSquare_of_composite {x₀ x₁ y : levelPoint Y 0} {z T N : levelPoint Y 2}
    {k k' : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} (hz₀ : startOf (edgeOf Y z 0 1) = x₀)
    (hz₁ : endOf (edgeOf Y z 0 1) = x₁) (hz₁' : startOf (edgeOf Y z 1 2) = x₁)
    (hz₂ : endOf (edgeOf Y z 1 2) = x₀)
    (hN₁ : endOf (edgeOf Y N 0 1) = y) (hN₁' : startOf (edgeOf Y N 1 2) = y)
    (hT₁ : edgeOf Y T 0 1 = edgeOf Y z 0 1) (hT₂ : edgeOf Y T 1 2 = edgeOf Y N 0 1)
    (hN₂ : edgeOf Y N 0 2 = edgeOf Y z 1 2)
    (hk : ∀ i, columnAt i k = Extension.degenerateColumn 1 x₀)
    (hk' : ∀ i : Fin 2, columnAt i k' = Extension.degenerateColumn 1 (![x₀, y] i))
    (hk₀ : rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) k =
      levelMap (SimplexCategory.σ (0 : Fin 1)) x₀)
    (hk₁ : rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) k = edgeOf Y z 0 2)
    (hk'₁ : rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) k' = edgeOf Y T 0 2)
    (hT : mapPoint φ₁ T = mapPoint φ₁ z)
    (hN : mapPoint φ₁ N =
      levelMap (SimplexCategory.σ (1 : Fin 2)) (mapPoint φ₁ (edgeOf Y z 1 2)))
    (hkk' : imageAt φ₁ k' = imageAt φ₁ k)
    (hleft : ∀ {a b : MarkedBicat (isMarked_pinned hr hc)} (c : a ⟶ b),
      mapPoint (pinnedι Y) c.edge = edgeOf Y N 0 1 → ∃ l, Nonempty (l ⊣ c))
    (hunit : IsUnitSquare hr₁ hc₁ (imageAt φ₁ k) (mapPoint φ₁ z))
    (hadj : IsAdjointable Y₁ (edgeOf Y₁ (mapPoint φ₁ z) 0 1))
    (hA₀ : ∀ (v₀ : valueObj hr hc x₀ ⟶ valueObj hr hc y)
      (v : valueObj hr hc y ⟶ valueObj hr hc x₀),
      v₀.edge = pinAt (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) k') →
      v.edge = pinAt (edgeOf Y N 1 2) →
      Nonempty ((pinnedMarkMap φ₂ hr hc hr₂ hc₂).pseudofunctor.map v₀ ⊣
        (pinnedMarkMap φ₂ hr hc hr₂ hc₂).pseudofunctor.map v)) :
    IsUnitSquare hr₂ hc₂ (imageAt φ₂ k) (mapPoint φ₂ z) := by
  let h := isMarked_pinned hr hc
  let F₁ := pinnedMarkMap φ₁ hr hc hr₁ hc₁
  let F₂ := pinnedMarkMap φ₂ hr hc hr₂ hc₂
  obtain ⟨K, hKk, hKc, hKr⟩ := exists_pinned_square (x := fun _ => x₀) hk
  obtain ⟨K', hKk', hK'c, hK'r⟩ := exists_pinned_square hk'
  let L := pinAt z
  let P := pinAt (levelMap (SimplexCategory.σ (0 : Fin 1)) x₀)
  let Q := pinAt (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) k')
  have eP : ∀ {n : ℕ} (u : levelPoint Y n) (i j : Fin (n + 1)),
      edgeOf (pinned Y) (pinAt u) i j = pinAt (edgeOf Y u i j) := fun u i j => levelMap_pinAt _ u
  let f : valueObj hr hc x₀ ⟶ valueObj hr hc x₁ := valueArr hr hc (edgeOf Y z 0 1) hz₀ hz₁
  let f₂ : valueObj hr hc x₁ ⟶ valueObj hr hc x₀ := valueArr hr hc (edgeOf Y z 1 2) hz₁' hz₂
  let hh : valueObj hr hc x₁ ⟶ valueObj hr hc y := valueArr hr hc (edgeOf Y N 0 1)
    ((congrArg startOf hT₂.symm).trans ((IsPinned.levelMap_edge_vertex T (by decide)).1.trans
      ((IsPinned.levelMap_edge_vertex T (by decide : (0 : Fin 3) ≤ 1)).2.symm.trans
        ((congrArg endOf hT₁).trans hz₁)))) hN₁
  let v : valueObj hr hc y ⟶ valueObj hr hc x₀ := valueArr hr hc (edgeOf Y N 1 2) hN₁'
    ((IsPinned.levelMap_edge_vertex N (by decide : (1 : Fin 3) ≤ 2)).2.trans
      ((IsPinned.levelMap_edge_vertex N (by decide : (0 : Fin 3) ≤ 2)).2.symm.trans
        ((congrArg endOf hN₂).trans hz₂)))
  have hQe : ∀ i : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
      (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) k') = ![x₀, y] i := fun i =>
    (columnAt_rowAt _ i k').trans ((congrArg (rowAt _) (hk' i)).trans
      ((Extension.rowAt_degenerateColumn _ _).trans (Extension.degenerateColumn_zero _)))
  let v₀ : valueObj hr hc x₀ ⟶ valueObj hr hc y := valueArr hr hc
    (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) k')
    ((congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ => levelMap t _) (by decide : SimplexCategory.δ (1 : Fin 2) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2))).trans (hQe 0))
    ((congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ => levelMap t _) (by decide : SimplexCategory.δ (0 : Fin 2) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2))).trans (hQe 1))
  -- the pins
  have ef : edgeOf (pinned Y) L 0 1 = f.edge := eP z 0 1
  have eg : edgeOf (pinned Y) L 1 2 = f₂.edge := eP z 1 2
  have ef' : edgeOf (pinned Y) (pinAt T) 0 1 = f.edge :=
    (eP T 0 1).trans (congrArg pinAt hT₁)
  have eh : edgeOf (pinned Y) (pinAt T) 1 2 = hh.edge := (eP T 1 2).trans (congrArg pinAt hT₂)
  have eh' : edgeOf (pinned Y) (pinAt N) 0 1 = hh.edge := eP N 0 1
  have ev : edgeOf (pinned Y) (pinAt N) 1 2 = v.edge := eP N 1 2
  have eg' : edgeOf (pinned Y) (pinAt N) 0 2 = f₂.edge :=
    (eP N 0 2).trans (congrArg pinAt hN₂)
  have e₀ : edgeOf (pinned Y) Q 0 1 = v₀.edge := CobordismLow.DimensionTwo.DualPart.edgeOf_self Q
  obtain ⟨φ, _⟩ : ∃ φ : h.isPinned.Cell (edgeOf (pinned Y) P 0 1)
      (idArr (valueObj hr hc x₀)).edge, IsIso φ :=
    ⟨eqToHom (congrArg HoPoint.mk ((CobordismLow.DimensionTwo.DualPart.edgeOf_self P).trans
        ((levelMap_pinAt _ x₀).symm.trans ((congrArg (levelMap _)
          (levelMap_const_self _).symm).trans
          (levelMap_σ_vertex (pinAt x₀) 0))))) ≫
      unitCell (pinAt x₀) 0 ((markAt_pinAt x₀ 0).trans (levelMap_const_self x₀)), inferInstance⟩
  obtain ⟨w, hw⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 1) (HoArrow.ofEdge K)
    (p := ⟨edgeOf (pinned Y) P 0 1⟩) (q := ⟨edgeOf (pinned Y) L 0 2⟩)
    ((hKr 0).trans ((congrArg pinAt hk₀).trans
      (CobordismLow.DimensionTwo.DualPart.edgeOf_self P).symm))
    ((hKr 1).trans ((congrArg pinAt hk₁).trans (eP z 0 2).symm))
  obtain ⟨w', hw'⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 1) (HoArrow.ofEdge K')
    (p := ⟨edgeOf (pinned Y) Q 0 1⟩) (q := ⟨edgeOf (pinned Y) (pinAt T) 0 2⟩)
    ((hK'r 0).trans (CobordismLow.DimensionTwo.DualPart.edgeOf_self Q).symm)
    ((hK'r 1).trans ((congrArg pinAt hk'₁).trans (eP T 0 2).symm))
  -- the cells of the bicategory
  let η : 𝟙 (valueObj hr hc x₀) ⟶ f ≫ f₂ :=
    (show (idArr (valueObj hr hc x₀)).point ⟶ (compArr f f₂).point from
      inv φ ≫ w ≫ bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk ef)) (eqToHom (congrArg HoPoint.mk eg)))
  let ψ : v₀ ⟶ f ≫ hh := (show v₀.point ⟶ (compArr f hh).point from
    eqToHom (congrArg HoPoint.mk e₀.symm) ≫ w' ≫
      bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk ef')) (eqToHom (congrArg HoPoint.mk eh)))
  have := isIso_bracket (hij := (of_decide_eq_true rfl : (0 : Fin 3) ≤ 1))
    (hjk := (of_decide_eq_true rfl : (1 : Fin 3) ≤ 2)) (f := hh) (g := v)
    (eqToHom (congrArg HoPoint.mk eh')) (eqToHom (congrArg HoPoint.mk ev))
  let ζ : f₂ ≅ hh ≫ v := isoOfCell (f := f₂) (g := compArr hh v)
    (eqToIso (congrArg HoPoint.mk eg'.symm) ≪≫ asIso (bracket (i := 0) (j := 1) (k := 2)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (eqToHom (congrArg HoPoint.mk eh'))
      (eqToHom (congrArg HoPoint.mk ev))))
  -- the images in the base
  have hpT : mapPoint F₁.space (pinAt T) = mapPoint F₁.space L :=
    (mapPoint_pinnedMap_pinAt φ₁ T).trans ((congrArg pinAt hT).trans
      (mapPoint_pinnedMap_pinAt φ₁ z).symm)
  have hy : mapPoint φ₁ y = mapPoint φ₁ x₀ := by
    rw [← hN₁, ← hz₂, ← hT₂, ← levelMap_mapPoint, ← levelMap_mapPoint]
    exact congrArg (levelMap _) ((IsPinned.mapPoint_edgeOf φ₁ T 1 2).trans
      ((congrArg (fun t => edgeOf Y₁ t 1 2) hT).trans (IsPinned.mapPoint_edgeOf φ₁ z 1 2).symm))
  have hKK' : imageAt F₁.space K' = imageAt F₁.space K :=
    imageAt_pinnedMap_eq φ₁ hK'c hKc (fun i => by fin_cases i; exacts [rfl, hy])
      (by rw [hKk, hKk']; exact hkk')
  have hpQ : mapPoint F₁.space Q = mapPoint F₁.space P := by
    have e := congrArg (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2))) hKK'
    rw [rowAt_imageAt, rowAt_imageAt, hKr, hK'r, hk₀] at e
    exact e
  have hpN : mapPoint F₁.space (pinAt N) =
      levelMap (SimplexCategory.σ (1 : Fin 2)) (F₁.mapHom f₂).edge := by
    refine (mapPoint_pinnedMap_pinAt φ₁ N).trans ((congrArg pinAt hN).trans
      ((levelMap_pinAt _ _).symm.trans (congrArg (levelMap _) ?_)))
    exact (mapPoint_pinnedMap_pinAt φ₁ _).symm
  let W₁ := h.isPinned.mapCell (isMarked_pinned hr₁ hc₁).isPinned F₁.space
    (IsPinned.mapPoint_edgeOf _ P 0 1) (IsPinned.mapPoint_edgeOf _ L 0 2) w
  let W₁' := h.isPinned.mapCell (isMarked_pinned hr₁ hc₁).isPinned F₁.space
    (IsPinned.mapPoint_edgeOf _ Q 0 1) (IsPinned.mapPoint_edgeOf _ (pinAt T) 0 2) w'
  have hW : HoPoint.arrow W₁ = HoPoint.arrow W₁' := by
    rw [IsPinned.arrow_mapCell, IsPinned.arrow_mapCell, hw, hw', HoArrow.map_ofEdge,
      HoArrow.map_ofEdge]
    exact congrArg HoArrow.ofEdge hKK'.symm
  let φ' := F₁.toArr φ ≫ F₁.idCell (valueObj hr hc x₀)
  have e' : ∀ {n : ℕ} {u : levelPoint (pinned Y) n} {i j : Fin (n + 1)} {a b}
      {c : MarkedArr h a b} (e : edgeOf (pinned Y) u i j = c.edge),
      edgeOf (pinned Y₁) (mapPoint F₁.space u) i j = (F₁.arr c).edge :=
    fun e => (IsPinned.mapPoint_edgeOf F₁.space _ _ _).symm.trans (congrArg (mapPoint F₁.space) e)
  have := F₁.isIso_toArr φ
  obtain ⟨j₀, k₀, hj⟩ := exists_iso_of_degenerate (hrows := hr₁) (hcols := hc₁)
    (f := F₁.mapHom f) (g := F₁.mapHom f₂)
    (hh := F₁.mapHom hh) (v := F₁.mapHom v) (v₀ := F₁.mapHom v₀) hpT hpQ hpN
    (e' ef) (e' eg) (e' ef') (e' eh) (e' eh') (e' ev) (e' eg') (e' e₀) W₁ W₁' hW φ'
  have hmap : ∀ {n i j} {u : levelPoint (pinned Y) n} {a b}
      {c : MarkedArr h a b} (e : edgeOf (pinned Y) u i j = c.edge),
      F₁.toArr (eqToHom (congrArg HoPoint.mk e) : h.isPinned.Cell _ c.edge) =
        eqToHom (congrArg HoPoint.mk (e' e)) :=
    fun e => Extension.mapCell_eqToHom F₁.space _ _ e
  have hη : (F₁.pseudofunctor.mapId _).inv ≫ F₁.pseudofunctor.map₂ η ≫
      (F₁.pseudofunctor.mapComp f f₂).hom = inv φ' ≫ W₁ ≫
        bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide)
          (eqToHom (congrArg HoPoint.mk (e' ef))) (eqToHom (congrArg HoPoint.mk (e' eg))) := by
    change inv (F₁.idCell _) ≫ F₁.cell _ ≫ F₁.compCell f f₂ = _
    rw [cell_comp_bracket F₁, hmap ef, hmap eg, ← cancel_epi φ', IsIso.hom_inv_id_assoc]
    exact (Category.assoc _ _ _).trans ((congrArg (F₁.toArr φ ≫ ·)
      (IsIso.hom_inv_id_assoc (F₁.idCell _) _)).trans (mapCell_inv_assoc F₁ _ _ φ _))
  have hψ : F₁.pseudofunctor.map₂ ψ ≫ (F₁.pseudofunctor.mapComp f hh).hom =
      eqToHom (congrArg HoPoint.mk (e' e₀).symm) ≫ W₁' ≫
        bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide)
          (eqToHom (congrArg HoPoint.mk (e' ef'))) (eqToHom (congrArg HoPoint.mk (e' eh))) := by
    change F₁.cell _ ≫ F₁.compCell f hh = _
    rw [cell_comp_bracket F₁, hmap ef', hmap eh]
    exact congrArg (· ≫ _) (Extension.mapCell_eqToHom F₁.space _ _ e₀.symm)
  let ζ' : F₁.mapHom f₂ ≅ F₁.mapHom hh ≫ F₁.mapHom v :=
    F₁.pseudofunctor.map₂Iso ζ ≪≫ F₁.pseudofunctor.mapComp hh v
  have hζ : ζ'.hom = eqToHom (congrArg HoPoint.mk (e' eg').symm) ≫
      bracket (i := 0) (j := 1) (k := 2) (f := F₁.mapHom hh) (g := F₁.mapHom v) (by decide)
        (by decide) (eqToHom (congrArg HoPoint.mk (e' eh')))
        (eqToHom (congrArg HoPoint.mk (e' ev))) := by
    change F₁.cell (f := f₂) (g := compArr hh v) (eqToHom (congrArg HoPoint.mk eg'.symm) ≫
      bracket (i := 0) (j := 1) (k := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (eqToHom (congrArg HoPoint.mk eh')) (eqToHom (congrArg HoPoint.mk ev))) ≫
          F₁.compCell hh v = _
    rw [← hmap eh', ← hmap ev, ← F₁.toArr_bracket, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    exact (h.isPinned.mapCell_comp (isMarked_pinned hr₁ hc₁).isPinned F₁.space
      (hy := IsPinned.mapPoint_edgeOf _ _ 0 2) _ _).trans
        (congrArg (· ≫ _) (Extension.mapCell_eqToHom F₁.space _ _ eg'.symm))
  have hbase := hj ζ' hζ
  -- the adjunctions
  obtain ⟨A, hA⟩ := IsUnitSquare.exists_adjunction hr₁ hc₁ hY₁ hunit (hY₁c _) (hY₁c _)
    hadj
    (L := mapPoint F₁.space L) (P := mapPoint F₁.space P) (k := imageAt F₁.space K)
    ((mapPoint_pinnedMap φ₁ L).trans (congrArg (mapPoint φ₁) (mapPoint_pinnedι_pinAt z)))
    ((congrArg (fun t => ((t.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) K)
      (pinnedMap_comp_pinnedι φ₁)).trans (congrArg (imageAt φ₁) hKk))
    (w := W₁) (by rw [IsPinned.arrow_mapCell, hw, HoArrow.map_ofEdge])
    (f := F₁.mapHom f) (g := F₁.mapHom f₂) (eqToHom (congrArg HoPoint.mk (e' ef)))
    (eqToHom (congrArg HoPoint.mk (e' eg))) φ'
  obtain ⟨r, ⟨adjr⟩⟩ := hleft hh (mapPoint_pinnedι_pinAt _)
  obtain ⟨A₀⟩ := hA₀ v₀ v rfl rfl
  refine (exists_adjunction_unit_of_composite F₁.pseudofunctor F₂.pseudofunctor
    (fun {x y} f {F} θ => CosliceTwo.exists_cell_lift_of_target φ₁ hr hc hr₁ hc₁ h₁ h₀ f θ)
    (fun {x y f g} φ hφ => CosliceTwo.isIso_of_isIso_pinnedMap φ₁ hr hc hr₁ hc₁ h₁ h₀ φ hφ)
    (fun {x y s t f} σ τ j hj => exists_iso_comp_eq_pinned φ₁ hr hc hr₁ hc₁ h₁ h₀ hY₁c σ τ j hj)
    ζ.symm adjr ψ η j₀ k₀ ?_ A ?_ A₀).elim fun A' hA' => ?_
  · rw [hη]
    rw [hψ]
    exact hbase
  · rw [hη]
    exact ((cancel_epi φ').1 (hA.symm.trans (IsIso.hom_inv_id_assoc φ' _).symm)).symm
  · refine ⟨mapPoint F₂.space L, mapPoint F₂.space P, imageAt F₂.space K,
      h.isPinned.mapCell (isMarked_pinned hr₂ hc₂).isPinned F₂.space
        (IsPinned.mapPoint_edgeOf _ P 0 1) (IsPinned.mapPoint_edgeOf _ L 0 2) w,
      F₂.obj _, F₂.obj _, F₂.mapHom f, F₂.mapHom f₂,
      F₂.toArr (eqToHom (congrArg HoPoint.mk ef)), F₂.toArr (eqToHom (congrArg HoPoint.mk eg)),
      F₂.toArr φ ≫ F₂.idCell _, A',
      (mapPoint_pinnedMap φ₂ L).trans (congrArg (mapPoint φ₂) (mapPoint_pinnedι_pinAt z)),
      (congrArg (fun t => ((t.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) K)
        (pinnedMap_comp_pinnedι φ₂)).trans (congrArg (imageAt φ₂) hKk),
      by rw [IsPinned.arrow_mapCell, hw, HoArrow.map_ofEdge], F₂.isIso_toArr _, F₂.isIso_toArr _,
      (have := F₂.isIso_toArr φ; inferInstance), ?_⟩
    have := F₂.isIso_toArr φ
    rw [hA']
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    change _ = F₂.toArr φ ≫ F₂.idCell _ ≫ inv (F₂.idCell _) ≫ F₂.cell _ ≫ F₂.compCell f f₂
    rw [IsIso.hom_inv_id_assoc, cell_comp_bracket F₂]
    exact (mapCell_inv_assoc F₂ _ _ φ _).symm

end Join

end FusionFieldTheory.Colour
