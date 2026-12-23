import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Adjunction
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Bicategory
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.Lemmas.CobordismLow.DimensionTwo.Bend

/-!
# A cancelling pair as a zigzag in the homotopy bicategory

Let two pastings be given over three composable edges, the lower one of an invertible cell on the
left and a cell out of an identity on the right, the upper one of a cell into an identity on the
left and an invertible cell on the right, and let their composite be invertible.  The two cells
which remain are, after invertible cells on the edges, a unit and a counit with the triangle
identity on the right adjoint.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_rightZigzag_of_paste`: the calculus in a marked space.
* `CobordismLow.DimensionTwo.DualPart.exists_unit_edge`: pins of idle edges.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory

namespace CobordismLow.DimensionTwo.DualPart

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}
  (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hrows hcols in
/-- Every point has a pin. -/
theorem exists_pinned_vertex (x : levelPoint Y 0) :
    ∃ y : levelPoint (pinned Y) 0, mapPoint (pinnedι Y) y = x := by
  obtain ⟨c, hc⟩ := (isWeakEquivalence_pinnedMark hrows (op ⦋0⦌)).bijective_mapπ₀.2
    (SSet.π₀.mk (X := (discreteSpace (levelPoint Y 0)).obj (op ⦋0⦌)) x)
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have hm : markOf (pinnedMark Y) y = x := by
    have : SSet.KanComplex ((discreteSpace (levelPoint Y 0)).obj (op ⦋0⦌)) := discrete_kanComplex _
    obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hc
    exact γ.src_eq.symm.trans γ.tgt_eq
  have := π₀_mk_app_eq (vertexPower.π (op ⦋0⦌) ((Y _⦋0⦌) _⦋0⦌) (0 : Fin 1))
    (π₀_fst_eq_π₀_snd (f := ((vertexLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌))
      (g := ((markLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌)) y)
  have hπ : SSet.π₀.mk (mapPoint (pinnedι Y) y) = SSet.π₀.mk x := by
    refine Eq.trans ?_ (this.trans (congrArg SSet.π₀.mk (Eq.trans ?_ hm)))
    · exact congrArg SSet.π₀.mk (levelMap_const_self (mapPoint (pinnedι Y) y)).symm
    · refine (ConcreteCategory.congr_hom (congrArg (fun k => k.app (op ⦋0⦌))
        (vertexPower.map_π (a := op ⦋0⦌)
        ((pointsMap (Y _⦋0⦌)).app (op ⦋0⦌)) (0 : Fin 1)))
        ((hoPullback.snd _ _).app (op ⦋0⦌) y)).trans ?_
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
      simp only [pointsMap]
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
      erw [discreteVertexMap_app_zero]
      rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
      rfl
  have := (hrows (op ⦋0⦌)).1 0
  let hK : IsSegalSpace (constSimplicialSpace ((Y _⦋0⦌) _⦋0⦌)) := isSegalSpace_const _
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hK) (p := ⟨mapPoint (pinnedι Y) y⟩)
    (q := ⟨x⟩) hπ
  obtain ⟨t, -, -, -, ht, -⟩ :=
    exists_pinned_transport hrows hcols y (HoPoint.arrow i.hom) rfl
  exact ⟨t, ht⟩

/-- A triangle is the triangle on its three vertices. -/
theorem triangleOf_self {W : SimplicialObject (SimplicialObject SSet.{u})} (T : levelPoint W 2) :
    triangleOf W T 0 1 2 = T := by
  refine Eq.trans (congrArg (fun θ : ⦋2⦌ ⟶ ⦋2⦌ => levelMap θ T)
    (show _ = 𝟙 (⦋2⦌ : SimplexCategory) by decide)) ?_
  show ((W.map (𝟙 _ : ⦋2⦌ ⟶ ⦋2⦌).op).app (op ⦋0⦌)).app (op ⦋0⦌) T = T
  rw [op_id, W.map_id]
  rfl

/-- An edge in the component of an idle one is covered by a pinned edge with an invertible cell to
an identity. -/
theorem exists_unit_edge {x : levelPoint Y 0} {e : levelPoint Y 1}
    (he : SSet.π₀.mk e = SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x)) :
    ∃ (a : MarkedBicat (isMarked_pinned hrows hcols)) (t : levelPoint (pinned Y) 1)
      (φ : (isMarked_pinned hrows hcols).isPinned.Cell t (idArr a).edge),
      IsIso φ ∧ mapPoint (pinnedι Y) t = e ∧
        markOf (pinnedMark Y) (startOf t) = a.mark ∧ markOf (pinnedMark Y) (endOf t) = a.mark := by
  let h := isMarked_pinned hrows hcols
  obtain ⟨y, rfl⟩ := exists_pinned_vertex hrows hcols x
  have := (hrows (op ⦋1⦌)).1 0
  let hK : IsSegalSpace (constSimplicialSpace ((Y _⦋1⦌) _⦋0⦌)) := isSegalSpace_const _
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hK)
    (p := ⟨mapPoint (pinnedι Y) (levelMap (SimplexCategory.σ (0 : Fin 1)) y)⟩) (q := ⟨e⟩)
    ((congrArg SSet.π₀.mk (levelMap_mapPoint (pinnedι Y) _ y).symm).trans he.symm)
  obtain ⟨t, c, -, hc, ht, -⟩ :=
    exists_pinned_transport hrows hcols _ (HoPoint.arrow i.hom) rfl
  let a : MarkedBicat h := ⟨markAt (pinnedMark Y) y 0⟩
  have e₀ : levelMap (SimplexCategory.σ (0 : Fin 1)) y = edgeOf (pinned Y) y 0 0 :=
    (congrArg (levelMap _) (levelMap_const_self y).symm).trans (levelMap_σ_vertex y 0)
  let d : h.isPinned.Cell (levelMap (SimplexCategory.σ (0 : Fin 1)) y) (idArr a).edge :=
    eqToHom (congrArg HoPoint.mk e₀) ≫ unitCell (a := a) y 0 rfl
  obtain ⟨hs, hd⟩ := markOf_eq_of_cell (h := h) (inv c ≫ d)
  exact ⟨a, t, inv c ≫ d, inferInstance, ht, hs.trans (idArr a).start_eq,
    hd.trans (idArr a).end_eq⟩

section Calculus

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b : MarkedBicat h}

/-- The zigzag of two cells read between the edges of a simplex is invertible when the pasting of
the two with invertible cells on the outer edges is. -/
theorem isIso_zigzag_of_paste {L : levelPoint W 3} {P Q : levelPoint W 2}
    (A : h.isPinned.Cell (edgeOf W P 0 1) (edgeOf W L 0 1))
    (η₀ : h.isPinned.Cell (edgeOf W P 1 2) (edgeOf W L 1 3))
    (ε₀ : h.isPinned.Cell (edgeOf W L 0 2) (edgeOf W Q 0 1))
    (B : h.isPinned.Cell (edgeOf W L 2 3) (edgeOf W Q 1 2)) [IsIso A] [IsIso B]
    (φ : h.isPinned.Cell (edgeOf W P 1 2) (idArr a).edge) [IsIso φ]
    (ψ : h.isPinned.Cell (edgeOf W Q 0 1) (idArr b).edge) [IsIso ψ]
    [IsIso (paste h.isPinned (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 3) (by decide)
        (by decide) (by decide) (by decide) A η₀ ≫
      paste h.isPinned (i := 0) (j := 2) (k := 3) (i' := 0) (j' := 1) (k' := 2) (by decide)
        (by decide) (by decide) (by decide) ε₀ B)]
    {f : a ⟶ b} {g₀ g : b ⟶ a} (i₀₁ : h.isPinned.Cell (edgeOf W L 0 1) g₀.edge) [IsIso i₀₁]
    (i₁₂ : h.isPinned.Cell (edgeOf W L 1 2) f.edge) [IsIso i₁₂]
    (i₂₃ : h.isPinned.Cell (edgeOf W L 2 3) g.edge) [IsIso i₂₃]
    {η : 𝟙 a ⟶ f ≫ g} {ε : g₀ ≫ f ⟶ 𝟙 b}
    (hη : φ ≫ η = η₀ ≫
      bracket (i := 1) (j := 2) (k := 3) (f := f) (g := g) (by decide) (by decide) i₁₂ i₂₃)
    (hε : bracket (i := 0) (j := 1) (k := 2) (f := g₀) (g := f) (by decide) (by decide) i₀₁ i₁₂ ≫
      ε = ε₀ ≫ ψ) :
    IsIso (g₀ ◁ η ≫ (Bicategory.associator g₀ f g).inv ≫ Bicategory.whiskerRight ε g) := by
  let c₁₂ : h.isPinned.Cell (edgeOf W L 0 2) (compArr g₀ f).edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := g₀) (g := f) (by decide) (by decide) i₀₁ i₁₂
  let c₂₃ : h.isPinned.Cell (edgeOf W L 1 3) (compArr f g).edge :=
    bracket (i := 1) (j := 2) (k := 3) (f := f) (g := g) (by decide) (by decide) i₁₂ i₂₃
  have : IsIso c₁₂ := isIso_bracket _ _
  let C₁ : h.isPinned.Cell (edgeOf W P 0 2) (edgeOf W L 0 3) :=
    paste h.isPinned (by decide) (by decide) (by decide) (by decide) A η₀
  let C₂ : h.isPinned.Cell (edgeOf W L 0 3) (edgeOf W Q 0 2) :=
    paste h.isPinned (by decide) (by decide) (by decide) (by decide) ε₀ B
  have : IsIso (C₁ ≫ C₂) := ‹_›
  let l : h.isPinned.Cell (edgeOf W P 0 2) (compArr g₀ (idArr a)).edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := g₀) (g := idArr a) (by decide) (by decide)
      (A ≫ i₀₁) φ
  let m : h.isPinned.Cell (edgeOf W Q 0 2) (compArr (idArr b) g).edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := idArr b) (g := g) (by decide) (by decide) ψ
      (inv B ≫ i₂₃)
  have : IsIso l := isIso_bracket _ _
  have : IsIso m := isIso_bracket _ _
  let c₀₁₃ : h.isPinned.Cell (edgeOf W L 0 3) (compArr g₀ (compArr f g)).edge :=
    bracket (i := 0) (j := 1) (k := 3) (f := g₀) (g := compArr f g) (by decide) (by decide)
      i₀₁ c₂₃
  let c₀₂₃ : h.isPinned.Cell (edgeOf W L 0 3) (compArr (compArr g₀ f) g).edge :=
    bracket (i := 0) (j := 2) (k := 3) (f := compArr g₀ f) (g := g) (by decide) (by decide)
      c₁₂ i₂₃
  have hl : l ≫ horCell (𝟙 g₀.point) η = C₁ ≫ c₀₁₃ := by
    rw [bracket_horCell, Category.comp_id, paste_bracket]
    exact congrArg (bracket _ _ _) hη
  have ha : c₀₂₃ ≫ (assocIso g₀ f g).hom = c₀₁₃ := bracket_bracket_associator _ _ _ _ _ _
  have hm : c₀₂₃ ≫ horCell ε (𝟙 g.point) = C₂ ≫ m := by
    rw [bracket_horCell, paste_bracket, IsIso.hom_inv_id_assoc, Category.comp_id]
    exact congrArg (bracket _ _ · _) hε
  let M : (compArr g₀ (idArr a)).point ⟶ (compArr (idArr b) g).point :=
    horCell (𝟙 g₀.point) η ≫ (assocIso g₀ f g).inv ≫ horCell ε (𝟙 g.point)
  have key : l ≫ M = (C₁ ≫ C₂) ≫ m := by
    show l ≫ horCell (𝟙 g₀.point) η ≫ _ = _
    rw [← Category.assoc l, hl, ← ha]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, hm]
  have : IsIso M := by
    have : IsIso (l ≫ M) := by rw [key]; infer_instance
    exact IsIso.of_isIso_comp_left l M
  obtain ⟨N, hN₁, hN₂⟩ := this
  exact ⟨⟨N, hN₁, hN₂⟩⟩

/-- Two pastings over three composable edges, the composite invertible, give a unit and a counit
with the triangle identity on the right adjoint. -/
theorem exists_rightZigzag_of_paste {L : levelPoint W 3} {P Q : levelPoint W 2}
    (hL : markAt σ L 0 = b.mark ∧ markAt σ L 1 = a.mark ∧ markAt σ L 2 = b.mark ∧
      markAt σ L 3 = a.mark)
    (A : h.isPinned.Cell (edgeOf W P 0 1) (edgeOf W L 0 1))
    (η₀ : h.isPinned.Cell (edgeOf W P 1 2) (edgeOf W L 1 3))
    (ε₀ : h.isPinned.Cell (edgeOf W L 0 2) (edgeOf W Q 0 1))
    (B : h.isPinned.Cell (edgeOf W L 2 3) (edgeOf W Q 1 2)) [IsIso A] [IsIso B]
    (φ : h.isPinned.Cell (edgeOf W P 1 2) (idArr a).edge) [IsIso φ]
    (ψ : h.isPinned.Cell (edgeOf W Q 0 1) (idArr b).edge) [IsIso ψ]
    [IsIso (paste h.isPinned (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 3) (by decide)
        (by decide) (by decide) (by decide) A η₀ ≫
      paste h.isPinned (i := 0) (j := 2) (k := 3) (i' := 0) (j' := 1) (k' := 2) (by decide)
        (by decide) (by decide) (by decide) ε₀ B)] :
    ∃ (f : a ⟶ b) (g : b ⟶ a) (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
      (i₀₁ : h.isPinned.Cell (edgeOf W L 0 1) g.edge)
      (i₁₂ : h.isPinned.Cell (edgeOf W L 1 2) f.edge)
      (i₂₃ : h.isPinned.Cell (edgeOf W L 2 3) g.edge), IsIso i₀₁ ∧ IsIso i₁₂ ∧ IsIso i₂₃ ∧
      Bicategory.rightZigzag η ε =
        (Bicategory.rightUnitor g).hom ≫ (Bicategory.leftUnitor g).inv ∧
      η₀ ≫ bracket (i := 1) (j := 2) (k := 3) (f := f) (g := g) (by decide) (by decide) i₁₂ i₂₃ =
        φ ≫ η ∧
      bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) i₀₁ i₁₂ ≫ ε =
        ε₀ ≫ ψ := by
  obtain ⟨m₀, m₁, m₂, m₃⟩ := hL
  let f : a ⟶ b := ⟨edgeOf W L 1 2,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).1).trans m₁,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).2).trans m₂⟩
  let g₀ : b ⟶ a := ⟨edgeOf W L 0 1,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).1).trans m₀,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).2).trans m₁⟩
  let g : b ⟶ a := ⟨edgeOf W L 2 3,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).1).trans m₂,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).2).trans m₃⟩
  let c₁₂ : h.isPinned.Cell (edgeOf W L 0 2) (compArr g₀ f).edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := g₀) (g := f) (by decide) (by decide) (𝟙 _) (𝟙 _)
  let c₂₃ : h.isPinned.Cell (edgeOf W L 1 3) (compArr f g).edge :=
    bracket (i := 1) (j := 2) (k := 3) (f := f) (g := g) (by decide) (by decide) (𝟙 _) (𝟙 _)
  have : IsIso c₁₂ := isIso_bracket _ _
  have : IsIso c₂₃ := isIso_bracket _ _
  let η : h.isPinned.Cell (idArr a).edge (compArr f g).edge := inv φ ≫ η₀ ≫ c₂₃
  let ε : h.isPinned.Cell (compArr g₀ f).edge (idArr b).edge := inv c₁₂ ≫ ε₀ ≫ ψ
  let ηB : 𝟙 a ⟶ f ≫ g := η
  let εB : g₀ ≫ f ⟶ 𝟙 b := ε
  have := isIso_zigzag_of_paste A η₀ ε₀ B φ ψ (f := f) (g₀ := g₀) (g := g) (η := ηB) (ε := εB)
    (𝟙 _) (𝟙 _) (𝟙 _) (IsIso.hom_inv_id_assoc φ _) (IsIso.hom_inv_id_assoc c₁₂ _)
  obtain ⟨u, hu⟩ := Bicategory.exists_rightZigzag_eq ηB εB
  let i₀₁ : h.isPinned.Cell (edgeOf W L 0 1) g.edge := u.hom
  refine ⟨f, g, ηB, Bicategory.whiskerRight u.inv f ≫ εB, i₀₁, 𝟙 _, 𝟙 _,
    ⟨⟨u.inv, u.hom_inv_id, u.inv_hom_id⟩⟩,
    (inferInstance : IsIso (𝟙 (⟨f.edge⟩ : HoPoint (h.isPinned.segal 1)))),
    (inferInstance : IsIso (𝟙 (⟨g.edge⟩ : HoPoint (h.isPinned.segal 1)))), hu,
    (IsIso.hom_inv_id_assoc φ _).symm, ?_⟩
  have e : c₁₂ ≫ horCell i₀₁ (𝟙 f.point) =
      bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) i₀₁ (𝟙 _) := by
    rw [bracket_horCell]
    exact congrArg₂ (bracket _ _) (Category.id_comp _) (Category.id_comp _)
  have e' : Bicategory.whiskerRight u.hom f ≫ Bicategory.whiskerRight u.inv f = 𝟙 _ := by
    rw [← Bicategory.comp_whiskerRight, u.hom_inv_id, Bicategory.id_whiskerRight]
  rw [← e, Category.assoc]
  refine (congrArg (c₁₂ ≫ ·) ?_).trans (IsIso.hom_inv_id_assoc c₁₂ _)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ εB) e').trans (Category.id_comp _))

end Calculus

end CobordismLow.DimensionTwo.DualPart
