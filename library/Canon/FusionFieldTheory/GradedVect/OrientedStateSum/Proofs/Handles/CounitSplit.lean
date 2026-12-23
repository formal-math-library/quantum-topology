/-
Cells in the components of squares carrying units and counits split after whiskering.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LabelPairs
import Canon.FusionFieldTheory.Proofs.Extension.FramedCounit
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.RightAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.EdgeClass

/-!
# Cells in the components of unit and counit squares

A cell of pinned edges from `R` to an identity whose image is in the component of a square
carrying a counit is that counit between isomorphisms at some pins over the square, so whiskered by
`R` it is a split epimorphism; dually for units and split monomorphisms.

## Main results

* `FusionFieldTheory.Handles.isSplitEpi_whiskerRight_of_iso_comp_counit`: a conjugate of a counit.
* `FusionFieldTheory.Handles.exists_conj_pinnedSquare`: pins over a square in the component.
* `FusionFieldTheory.Handles.isSplitEpi_whiskerRight_of_counitSquare`,
  `FusionFieldTheory.Handles.isSplitMono_whiskerRight_of_unitSquare`: **the splittings.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Values
open SimplexCategory (const)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

/-- A morphism which is a counit after isomorphisms, whiskered by its source, splits. -/
theorem isSplitEpi_whiskerRight_of_iso_comp_counit {T : Type*} [Bicategory T] {o x : T}
    {f : o ⟶ x} {g : x ⟶ o} (adj : g ⊣ f) {R : o ⟶ o} (γ : R ≅ f ≫ g) :
    IsSplitEpi ((γ.hom ≫ adj.counit) ▷ R) := by
  have := isSplitEpi_counit_whiskerRight adj
  have key : (γ.hom ≫ adj.counit) ▷ R = (γ.hom ▷ R ≫ (f ≫ g) ◁ γ.hom) ≫
      adj.counit ▷ (f ≫ g) ≫ 𝟙 o ◁ γ.inv := by
    rw [Bicategory.comp_whiskerRight, Category.assoc, ← Bicategory.whisker_exchange,
      ← Bicategory.whiskerLeft_comp_assoc, γ.hom_inv_id, Bicategory.whiskerLeft_id,
      Category.id_comp]
  rw [key]
  infer_instance

/-- A morphism which is a unit before isomorphisms, whiskered by its target, splits. -/
theorem isSplitMono_whiskerRight_of_unit_comp_iso {T : Type*} [Bicategory T] {o x : T}
    {f : o ⟶ x} {g : x ⟶ o} (adj : f ⊣ g) {R : o ⟶ o} (γ : f ≫ g ≅ R) :
    IsSplitMono ((adj.unit ≫ γ.hom) ▷ R) := by
  have := isSplitMono_unit_whiskerRight adj
  have key : (adj.unit ≫ γ.hom) ▷ R = 𝟙 o ◁ γ.inv ≫ adj.unit ▷ (f ≫ g) ≫
      ((f ≫ g) ◁ γ.hom ≫ γ.hom ▷ R) := by
    rw [Bicategory.comp_whiskerRight, ← Bicategory.whisker_exchange_assoc adj.unit γ.hom,
      ← Bicategory.whiskerLeft_comp_assoc, γ.inv_hom_id, Bicategory.whiskerLeft_id,
      Category.id_comp]
  rw [key]
  infer_instance

/-- Reading a capped equation through invertible cells. -/
private theorem cell_eq_of_capped {D : Type*} [Category* D] {R I r q z L P P' : D} (φ : I ⟶ R)
    (ι : I ≅ z) (c₀ : I ≅ r) (c₁ : R ≅ q) (k : r ⟶ q) (hφ : φ ≫ c₁.hom = c₀.hom ≫ k)
    (hL : L = q) (hq : P' = r) (K : L ≅ P) (η : z ⟶ P)
    (h : (eqToHom hq ≫ k ≫ eqToHom hL.symm) ≫ K.hom =
      (eqToHom hq ≫ (c₀.symm ≪≫ ι).hom) ≫ η) :
    ι.inv ≫ φ = η ≫ (K.inv ≫ eqToHom hL ≫ c₁.inv) := by
  subst hL hq
  have e : k = c₀.inv ≫ ι.hom ≫ η ≫ K.inv := by
    simpa [← Category.assoc, ← Iso.eq_comp_inv] using h
  rw [(Iso.eq_comp_inv c₁).2 hφ, e]
  simp

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- A cell whose image is in the component of a square is conjugate to the cell of a pinned
square over it. -/
theorem exists_conj_pinnedSquare {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {a : MarkedBicat (isMarked_pinned hrows hcols)} {R I : a ⟶ a} (φ : R ⟶ I)
    (h : SSet.mapπ₀ (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌))
      (HoPoint.arrow (p := R.point) (q := I.point) φ).edgeClass = SSet.π₀.mk U) :
    ∃ (k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌) (_ : imageAt (pinnedι Y) k = U)
      (c₀ : R.point ≅ (⟨edgeSource (pinned Y _⦋1⦌) k⟩ :
        HoPoint ((isMarked_pinned hrows hcols).isPinned.segal 1)))
      (c₁ : I.point ≅ (⟨edgeTarget (pinned Y _⦋1⦌) k⟩ :
        HoPoint ((isMarked_pinned hrows hcols).isPinned.segal 1))),
      (show R.point ⟶ I.point from φ) ≫ c₁.hom = c₀.hom ≫ HoPoint.edgeHom k rfl rfl := by
  let hm := isMarked_pinned hrows hcols
  have := fibration_pinnedι_app hrows (op ⦋1⦌) (op ⦋1⦌)
  have := (hrows (op ⦋1⦌)).kanComplex_obj (op ⦋1⦌)
  obtain ⟨e, s, t, hs, ht, α, β, _, _, he, hφ⟩ :=
    BraidedDualizability.FFT.exists_edge_between_isos
      (hZ := hm.isPinned.segal 1) (p := R.point) (q := I.point) φ
  rw [← he, SSet.mapπ₀_mk] at h
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ h
  obtain ⟨l, hl, hlγ⟩ := Canon.exists_lift_edge
    (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)) e 1 γ.edge γ.src_eq
  obtain ⟨k, hdk⟩ : ∃ k, ((pinned Y _⦋1⦌) _⦋1⦌).δ 0 l = k := ⟨_, rfl⟩
  have hk : imageAt (pinnedι Y) k = U := hdk ▸
    ((SSet.δ_naturality_apply _ 0 l).trans ((congrArg _ hlγ).trans γ.tgt_eq))
  have hek : SSet.π₀.mk e = SSet.π₀.mk k := SSet.π₀.sound (SSet.Edge.mk l hl hdk)
  obtain ⟨u, v, huv⟩ := HoPoint.exists_iso_comp_edgeHom (hZ := hm.isPinned.segal 1) hek
    (p := s) (q := t) (p' := ⟨edgeSource (pinned Y _⦋1⦌) k⟩)
    (q' := ⟨edgeTarget (pinned Y _⦋1⦌) k⟩) hs ht rfl rfl
  refine ⟨k, hk, asIso α ≪≫ u, (asIso β).symm ≪≫ v, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, hφ, Category.assoc,
    Category.assoc, IsIso.hom_inv_id_assoc, huv, ← Category.assoc]

/-- The lower row of a pinned square over a square carrying a counit lies over the long side of
the triangle. -/
theorem mapPoint_row_of_counit {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2}
    (hU : IsCounitSquare hrows hcols U z) (k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hk : imageAt (pinnedι Y) k = U) {r : levelPoint (pinned Y) 1}
    (hr : edgeSource (pinned Y _⦋1⦌) k = r) : mapPoint (pinnedι Y) r = edgeOf Y z 0 2 := by
  obtain ⟨L₀, Q₀, k₀, w₀, a₀, b₀, f₀, g₀, i₀₁, i₁₂, ψ₀, adj₀, hL₀, hk₀, hw₀, -, -, -, -⟩ := hU
  rw [← hr]
  refine (edgeSource_map ((pinnedι Y).app (op ⦋1⦌)) k).symm.trans ?_
  refine (congrArg (edgeSource (Y _⦋1⦌)) (hk.trans hk₀.symm)).trans ?_
  refine (edgeSource_map ((pinnedι Y).app (op ⦋1⦌)) k₀).trans ?_
  refine (congrArg (mapPoint (pinnedι Y)) (congrArg HoArrow.src hw₀).symm).trans ?_
  rw [← hL₀]
  exact IsPinned.mapPoint_edgeOf (pinnedι Y) L₀ 0 2

/-- The upper row of a pinned square over a square carrying a unit lies over the long side of
the triangle. -/
theorem mapPoint_row_of_unit {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2}
    (hU : IsUnitSquare hrows hcols U z) (k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hk : imageAt (pinnedι Y) k = U) {r : levelPoint (pinned Y) 1}
    (hr : edgeTarget (pinned Y _⦋1⦌) k = r) : mapPoint (pinnedι Y) r = edgeOf Y z 0 2 := by
  obtain ⟨L₀, P₀, k₀, w₀, a₀, b₀, f₀, g₀, i₀₁, i₁₂, ψ₀, adj₀, hL₀, hk₀, hw₀, -, -, -, -⟩ := hU
  rw [← hr]
  refine (edgeTarget_map ((pinnedι Y).app (op ⦋1⦌)) k).symm.trans ?_
  refine (congrArg (edgeTarget (Y _⦋1⦌)) (hk.trans hk₀.symm)).trans ?_
  refine (edgeTarget_map ((pinnedι Y).app (op ⦋1⦌)) k₀).trans ?_
  refine (congrArg (mapPoint (pinnedι Y)) (congrArg HoArrow.tgt hw₀).symm).trans ?_
  rw [← hL₀]
  exact IsPinned.mapPoint_edgeOf (pinnedι Y) L₀ 0 2

/-- A pinned edge over the long side of a triangle is the long side of a pinned triangle over
it. -/
theorem exists_triangle_over_edge {z : levelPoint Y 2} (r : levelPoint (pinned Y) 1)
    (hrow : mapPoint (pinnedι Y) r = edgeOf Y z 0 2) :
    ∃ L : levelPoint (pinned Y) 2, mapPoint (pinnedι Y) L = z ∧
      edgeOf (pinned Y) L 0 2 = r := by
  have hi := mapPoint_ends_of_edge (T := z) (by decide) hrow
  obtain ⟨L, hL, hLv⟩ := exists_pinned_point z
    ![startOf r, pinPoint (levelMap (const ⦋0⦌ ⦋2⦌ 1) z), endOf r] fun i ↦ by
      fin_cases i
      exacts [hi.1, mapPoint_pinnedι_pinPoint _, hi.2]
  exact ⟨L, hL, pinned_point_ext
    ((IsPinned.mapPoint_edgeOf (pinnedι Y) L 0 2).trans
      ((congrArg (fun p => edgeOf Y p 0 2) hL).trans hrow.symm))
    (Fin.forall_fin_two.2 ⟨(IsPinned.levelMap_levelMap (by decide) L).trans ((hLv 0).trans
        (congrArg (levelMap · r) (by decide))),
      (IsPinned.levelMap_levelMap (by decide) L).trans ((hLv 2).trans
        (congrArg (levelMap · r) (by decide)))⟩)⟩

/-- Reading a framed equation through invertible cells. -/
private theorem cell_eq_of_framed {D : Type*} [Category* D] {R I r q z L P P' : D} (φ : R ⟶ I)
    (ι : I ≅ z) (c₀ : R ≅ r) (c₁ : I ≅ q) (k : r ⟶ q) (hφ : φ ≫ c₁.hom = c₀.hom ≫ k)
    (hL : L = r) (hq : P' = q) (K : L ⟶ P) (ε : P ⟶ z) (S₀ : L ⟶ L) (hS : S₀ = 𝟙 L)
    (h : K ≫ ε = S₀ ≫ (eqToHom hL ≫ k ≫ eqToHom hq.symm) ≫
      eqToHom hq ≫ (c₁.symm ≪≫ ι).hom) :
    φ ≫ ι.hom = (c₀.hom ≫ eqToHom hL.symm ≫ K) ≫ ε := by
  subst hL hq hS
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc] at h ⊢
  rw [h, ← Category.assoc c₀.hom, ← hφ]
  simp

/-- A cell conjugate to the cell of a pinned square over a square carrying a counit, whiskered by
its source, is a split epimorphism. -/
theorem isSplitEpi_whiskerRight_of_pinnedSquare
    (hY : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))
    (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))
    (hadj : ∀ q : levelPoint Y 1, IsAdjointable Y q)
    {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2} (hU : IsCounitSquare hrows hcols U z)
    {a : MarkedBicat (isMarked_pinned hrows hcols)} {R I : a ⟶ a} (φ : R ⟶ I) (ι : I ≅ 𝟙 a)
    (k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌) (hk : imageAt (pinnedι Y) k = U)
    {r q : HoPoint ((isMarked_pinned hrows hcols).isPinned.segal 1)}
    (hr : edgeSource (pinned Y _⦋1⦌) k = r.point) (hq : edgeTarget (pinned Y _⦋1⦌) k = q.point)
    (c₀ : R.point ≅ r) (c₁ : I.point ≅ q)
    (hφ : (show R.point ⟶ I.point from φ) ≫ c₁.hom = c₀.hom ≫ HoPoint.edgeHom k hr hq) :
    IsSplitEpi ((φ ≫ ι.hom) ▷ R) := by
  let hm := isMarked_pinned hrows hcols
  obtain ⟨L, hL, hL02⟩ := exists_triangle_over_edge r.point (mapPoint_row_of_counit hU k hk hr)
  let w₁ : hm.isPinned.Cell (edgeOf (pinned Y) L 0 2) R.edge :=
    eqToHom (congrArg HoPoint.mk hL02) ≫ c₀.inv
  obtain ⟨m₀, m₂⟩ := markAt_eq_of_cell (h := hm) (by decide) w₁
  let b : MarkedBicat hm := ⟨markAt (pinnedMark Y) L 1⟩
  let g : a ⟶ b := ⟨edgeOf (pinned Y) L 0 1,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).1).trans m₀,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).2⟩
  let f : b ⟶ a := ⟨edgeOf (pinned Y) L 1 2,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).1,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).2).trans m₂⟩
  obtain ⟨r', ⟨adj⟩⟩ := exists_rightAdjoint hrows hcols hc₂ f (hadj _)
  let w : hm.isPinned.Cell (edgeOf (pinned Y) L 0 2) (edgeOf (pinned Y) q.point 0 1) :=
    eqToHom (congrArg HoPoint.mk hL02) ≫ HoPoint.edgeHom (p := r) (q := q) k hr hq ≫
      eqToHom (congrArg HoPoint.mk (CobordismLow.DimensionTwo.DualPart.edgeOf_self q.point).symm)
  have hw : HoPoint.arrow w = HoArrow.ofEdge k :=
    (HoPoint.arrow_eqToHom_comp_comp_eqToHom _ _ _).trans (HoPoint.arrow_edgeHom _ _ _)
  let ι' : I.point ≅ (idArr a).point := ⟨ι.hom, ι.inv, ι.hom_inv_id, ι.inv_hom_id⟩
  let Ψ : q ≅ (idArr a).point := c₁.symm ≪≫ ι'
  let ψ : hm.isPinned.Cell (edgeOf (pinned Y) q.point 0 1) (idArr a).edge :=
    eqToHom (congrArg HoPoint.mk (CobordismLow.DimensionTwo.DualPart.edgeOf_self q.point)) ≫ Ψ.hom
  let A : hm.isPinned.Cell (edgeOf (pinned Y) L 0 1) g.edge := 𝟙 _
  let B : hm.isPinned.Cell (edgeOf (pinned Y) L 1 2) f.edge := 𝟙 _
  have : IsIso A := IsIso.id _
  have : IsIso B := IsIso.id _
  obtain ⟨adj', hadj'⟩ := Extension.exists_adjunction_of_framedCounit hY hU hL hk
    (𝟙 _) (𝟙 _) hw adj A B ψ
  let K := bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) A B
  have : IsIso K := isIso_bracket _ _
  let θ : R ≅ g ≫ f := isoOfCell
    (c₀ ≪≫ eqToIso (congrArg HoPoint.mk hL02).symm ≪≫ asIso K)
  have key : φ ≫ ι.hom = θ.hom ≫ adj'.counit :=
    cell_eq_of_framed (R := R.point) (I := I.point) (z := (idArr a).point) φ ι' c₀ c₁
      (HoPoint.edgeHom k hr hq) hφ (congrArg HoPoint.mk hL02)
      (congrArg HoPoint.mk (CobordismLow.DimensionTwo.DualPart.edgeOf_self q.point)) K adj'.counit
      (paste hm.isPinned (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (𝟙 _) (𝟙 _)) (paste_id hm.isPinned (i := 0) (j := 1) (k := 2)
          (of_decide_eq_true rfl) (of_decide_eq_true rfl)) hadj'
  rw [key]
  exact isSplitEpi_whiskerRight_of_iso_comp_counit adj' θ

/-- A cell conjugate to the cell of a pinned square over a square carrying a unit, whiskered by
its target, is a split monomorphism. -/
theorem isSplitMono_whiskerRight_of_pinnedSquare
    (hY : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))
    (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌)) (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))
    (hadj : ∀ q : levelPoint Y 1, IsAdjointable Y q)
    {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2} (hU : IsUnitSquare hrows hcols U z)
    {a : MarkedBicat (isMarked_pinned hrows hcols)} {R I : a ⟶ a} (φ : I ⟶ R) (ι : 𝟙 a ≅ I)
    (k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌) (hk : imageAt (pinnedι Y) k = U)
    {r q : HoPoint ((isMarked_pinned hrows hcols).isPinned.segal 1)}
    (hr : edgeSource (pinned Y _⦋1⦌) k = r.point) (hq : edgeTarget (pinned Y _⦋1⦌) k = q.point)
    (c₀ : I.point ≅ r) (c₁ : R.point ≅ q)
    (hφ : (show I.point ⟶ R.point from φ) ≫ c₁.hom = c₀.hom ≫ HoPoint.edgeHom k hr hq) :
    IsSplitMono ((ι.hom ≫ φ) ▷ R) := by
  let hm := isMarked_pinned hrows hcols
  obtain ⟨L, hL, hL02⟩ := exists_triangle_over_edge q.point (mapPoint_row_of_unit hU k hk hq)
  let w₁ : hm.isPinned.Cell (edgeOf (pinned Y) L 0 2) R.edge :=
    eqToHom (congrArg HoPoint.mk hL02) ≫ c₁.inv
  obtain ⟨m₀, m₂⟩ := markAt_eq_of_cell (h := hm) (by decide) w₁
  let b : MarkedBicat hm := ⟨markAt (pinnedMark Y) L 1⟩
  let f : a ⟶ b := ⟨edgeOf (pinned Y) L 0 1,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).1).trans m₀,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).2⟩
  let g : b ⟶ a := ⟨edgeOf (pinned Y) L 1 2,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).1,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).2).trans m₂⟩
  let w : hm.isPinned.Cell (edgeOf (pinned Y) r.point 0 1) (edgeOf (pinned Y) L 0 2) :=
    eqToHom (congrArg HoPoint.mk (CobordismLow.DimensionTwo.DualPart.edgeOf_self r.point)) ≫
      HoPoint.edgeHom (p := r) (q := q) k hr hq ≫ eqToHom (congrArg HoPoint.mk hL02.symm)
  have hw : HoPoint.arrow w = HoArrow.ofEdge k :=
    (HoPoint.arrow_eqToHom_comp_comp_eqToHom _ _ _).trans (HoPoint.arrow_edgeHom _ _ _)
  let ι' : I.point ≅ (idArr a).point := ⟨ι.inv, ι.hom, ι.inv_hom_id, ι.hom_inv_id⟩
  let Ψ : r ≅ (idArr a).point := c₀.symm ≪≫ ι'
  let ψ : hm.isPinned.Cell (edgeOf (pinned Y) r.point 0 1) (idArr a).edge :=
    eqToHom (congrArg HoPoint.mk (CobordismLow.DimensionTwo.DualPart.edgeOf_self r.point)) ≫ Ψ.hom
  let A : hm.isPinned.Cell (edgeOf (pinned Y) L 0 1) f.edge := 𝟙 _
  let B : hm.isPinned.Cell (edgeOf (pinned Y) L 1 2) g.edge := 𝟙 _
  have : IsIso A := IsIso.id _
  have : IsIso B := IsIso.id _
  obtain ⟨adj, hadj'⟩ := hU.exists_adjunction hrows hcols hY hc₁ hc₂ (hadj _) hL hk hw A B ψ
  let K := bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) A B
  have : IsIso K := isIso_bracket _ _
  let θ : f ≫ g ≅ R := isoOfCell
    ((asIso K).symm ≪≫ eqToIso (congrArg HoPoint.mk hL02) ≪≫ c₁.symm)
  have key : ι.hom ≫ φ = adj.unit ≫ θ.hom :=
    cell_eq_of_capped (I := I.point) (R := R.point) (z := (idArr a).point) φ ι' c₀ c₁
      (HoPoint.edgeHom k hr hq) hφ (congrArg HoPoint.mk hL02)
      (congrArg HoPoint.mk (CobordismLow.DimensionTwo.DualPart.edgeOf_self r.point)) (asIso K)
      adj.unit hadj'
  rw [key]
  exact isSplitMono_whiskerRight_of_unit_comp_iso adj θ

/-- **A cell in the component of a unit square, whiskered by its target, is a split
monomorphism.** -/
theorem isSplitMono_whiskerRight_of_unitSquare
    (hY : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))
    (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌)) (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))
    (hadj : ∀ q : levelPoint Y 1, IsAdjointable Y q)
    {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2} (hU : IsUnitSquare hrows hcols U z)
    {a : MarkedBicat (isMarked_pinned hrows hcols)} {R I : a ⟶ a} (φ : I ⟶ R) (ι : 𝟙 a ≅ I)
    (h : SSet.mapπ₀ (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌))
      (HoPoint.arrow (p := I.point) (q := R.point) φ).edgeClass = SSet.π₀.mk U) :
    IsSplitMono ((ι.hom ≫ φ) ▷ R) := by
  let hm := isMarked_pinned hrows hcols
  obtain ⟨k, hk, c₀, c₁, hφ⟩ :=
    exists_conj_pinnedSquare (hrows := hrows) (hcols := hcols) (a := a) φ h
  exact isSplitMono_whiskerRight_of_pinnedSquare hY hc₁ hc₂ hadj hU φ ι k hk rfl rfl c₀ c₁ hφ

/-- **A cell in the component of a counit square, whiskered by its source, is a split
epimorphism.** -/
theorem isSplitEpi_whiskerRight_of_counitSquare
    (hY : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))
    (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))
    (hadj : ∀ q : levelPoint Y 1, IsAdjointable Y q)
    {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2} (hU : IsCounitSquare hrows hcols U z)
    {a : MarkedBicat (isMarked_pinned hrows hcols)} {R I : a ⟶ a} (φ : R ⟶ I) (ι : I ≅ 𝟙 a)
    (h : SSet.mapπ₀ (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌))
      (HoPoint.arrow (p := R.point) (q := I.point) φ).edgeClass = SSet.π₀.mk U) :
    IsSplitEpi ((φ ≫ ι.hom) ▷ R) := by
  obtain ⟨k, hk, c₀, c₁, hφ⟩ :=
    exists_conj_pinnedSquare (hrows := hrows) (hcols := hcols) (a := a) φ h
  exact isSplitEpi_whiskerRight_of_pinnedSquare hY hc₂ hadj hU φ ι k hk rfl rfl c₀ c₁ hφ

end FusionFieldTheory.Handles
