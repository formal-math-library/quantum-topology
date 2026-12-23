import Canon.CobordismGeneral.Values.Proofs.Forced.HalfCap
import Canon.CobordismGeneral.Values.Proofs.Forced.MirroredSlabs
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerSlab
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.Forced
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPaths

/-!
# Two configurations force a unit

A cancelling pair gives an invertible zigzag on the side of the second short edge of its corner,
a mirrored one with the same corner an invertible zigzag on the side of the first.  So the
corner carries a unit as soon as its first short edge is adjointable; no scalars are needed.

## Main results

* `CobordismGeneral.Values.hasSurjectiveCap_of_mirroredSlabs`: the mirrored configuration.
* `CobordismGeneral.Values.HasSurjectiveCap.of_path`: surjective caps move along paths.
* `CobordismGeneral.Values.exists_adjunction_of_twoSlabs`, `isUnitSlab_of_twoSlabs`: the forcing.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Values

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- A cell between edges of two pinned simplices, read on the triangle of three vertices. -/
theorem capMap_eqToHom {n m : ℕ} {L : levelPoint (pinned Y) n} {P : levelPoint (pinned Y) m}
    {p q : Fin (m + 1)} {i j l : Fin (n + 1)} (hij : i ≤ j) (hjl : j ≤ l)
    {L' : levelPoint (pinned Y) 2} {P' : levelPoint (pinned Y) 1}
    (eL : triangleOf (pinned Y) L' 0 1 2 = triangleOf (pinned Y) L i j l)
    (eP : edgeOf (pinned Y) P' 0 1 = edgeOf (pinned Y) P p q)
    (e₀₁ : edgeOf (pinned Y) L' 0 1 = edgeOf (pinned Y) L i j)
    (e₁₂ : edgeOf (pinned Y) L' 1 2 = edgeOf (pinned Y) L j l)
    (e₀₂ : edgeOf (pinned Y) L' 0 2 = edgeOf (pinned Y) L i l)
    (w : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) P p q)
      (edgeOf (pinned Y) L i l))
    {a b c : MarkedBicat (isMarked_pinned hrows hcols)} {f : a ⟶ b} {g : b ⟶ c}
    (α : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L i j) f.edge)
    (β : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L j l) g.edge) :
    capMap (eqToHom (congrArg HoPoint.mk eP) ≫ w ≫ eqToHom (congrArg HoPoint.mk e₀₂.symm))
        (eqToHom (congrArg HoPoint.mk e₀₁) ≫ α) g (eqToHom (congrArg HoPoint.mk e₁₂) ≫ β) =
      eqToHom (congrArg HoPoint.mk eP) ≫ w ≫ bracket hij hjl α β := by
  rw [capMap, ← paste_bracket (hij' := hij) (hjk' := hjl),
    paste_eqToHom (isMarked_pinned hrows hcols).isPinned eL e₀₁ e₁₂ e₀₂]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Pinned mirrored slabs with invertible outer boxes and composite long box have invertible outer
faces and paste to an invertible cell. -/
theorem isIso_of_mirroredSlabs {L : levelPoint (pinned Y) 3} {P Q : levelPoint (pinned Y) 2}
    {k l : ((pinned Y _⦋2⦌) _⦋1⦌) _⦋0⦌}
    {W₁ : (isMarked_pinned hrows hcols).isPinned.Cell (triangleOf (pinned Y) P 0 1 2)
      (triangleOf (pinned Y) L 0 2 3)}
    {W₂ : (isMarked_pinned hrows hcols).isPinned.Cell (triangleOf (pinned Y) L 0 1 3)
      (triangleOf (pinned Y) Q 0 1 2)}
    (hW₁ : HoPoint.arrow W₁ = HoArrow.ofEdge k) (hW₂ : HoPoint.arrow W₂ = HoArrow.ofEdge l)
    (hA : ((HoArrow.ofEdge ((((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k)).map
      (Y.δ 0)).IsIso)
    (hB : ((HoArrow.ofEdge ((((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) l)).map
      (Y.δ 2)).IsIso)
    {r : HoArrow (Y _⦋1⦌)}
    (hr : HoArrow.IsComposite
      ((HoArrow.ofEdge ((((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k)).map (Y.δ 1))
      ((HoArrow.ofEdge ((((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) l)).map (Y.δ 1)) r)
    (hri : r.IsIso) :
    let hW := (isMarked_pinned hrows hcols).isPinned
    let η₀ := hW.face _ (IsPinned.levelMap_δ_two P 0 1 2) (IsPinned.levelMap_δ_two L 0 2 3) W₁
    let A := hW.face _ (IsPinned.levelMap_δ_zero P (by decide) (by decide))
      (IsPinned.levelMap_δ_zero L (by decide) (by decide)) W₁
    let B := hW.face _ (IsPinned.levelMap_δ_two L 0 1 3) (IsPinned.levelMap_δ_two Q 0 1 2) W₂
    let ε₀ := hW.face _ (IsPinned.levelMap_δ_zero L (by decide) (by decide))
      (IsPinned.levelMap_δ_zero Q (by decide) (by decide)) W₂
    IsIso A ∧ IsIso B ∧ IsIso (paste hW (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 2) (k' := 3)
        (by decide) (by decide) (by decide) (by decide) η₀ A ≫
      paste hW (i := 0) (j := 1) (k := 3) (i' := 0) (j' := 1) (k' := 2) (by decide)
        (by decide) (by decide) (by decide) B ε₀) := by
  intro hW η₀ A B ε₀
  have hi₁ : pinnedImage W₁ =
      HoArrow.ofEdge ((((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k) :=
    (congrArg (HoArrow.map _) hW₁).trans (HoArrow.map_ofEdge _ k)
  have hi₂ : pinnedImage W₂ =
      HoArrow.ofEdge ((((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) l) :=
    (congrArg (HoArrow.map _) hW₂).trans (HoArrow.map_ofEdge _ l)
  refine ⟨isIso_of_isIso_image hrows hcols A (by
    rw [pinnedImage_face hrows hcols, hi₁]; exact hA),
    isIso_of_isIso_image hrows hcols B (by
      rw [pinnedImage_face hrows hcols, hi₂]; exact hB), ?_⟩
  rw [paste_eq_face _ W₁ rfl rfl, paste_eq_face _ W₂ rfl rfl]
  refine isIso_of_isIso_image hrows hcols _ ?_
  rw [pinnedImage_comp_eq (hrows _) _ _ (by
      rw [pinnedImage_face hrows hcols, pinnedImage, hW₁, HoArrow.map_ofEdge]; rfl) (by
      rw [pinnedImage_face hrows hcols, pinnedImage, hW₂, HoArrow.map_ofEdge]; rfl) hr]
  exact hri

variable (hY : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
  ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))

include hY in
/-- **A mirrored configuration gives a surjective cap.**  When the outer boxes and the composite
long box are invertible and the first edge of the bottom and the last of the top idle, composing
with the first box of the lower slab is surjective. -/
theorem hasSurjectiveCap_of_mirroredSlabs {z : levelPoint Y 3} {U V : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌}
    (hU : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U =
      triangleOf Y z 0 2 3)
    (hV : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) V =
      triangleOf Y z 0 1 3)
    {x₁ x₂ : levelPoint Y 0}
    (hbottom : SSet.π₀.mk (edgeOf Y
        (((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) U) 0 1) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁))
    (htop : SSet.π₀.mk (edgeOf Y
        (((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) V) 1 2) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₂))
    (hA : ((HoArrow.ofEdge U).map (Y.δ 0)).IsIso) (hB : ((HoArrow.ofEdge V).map (Y.δ 2)).IsIso)
    {r : HoArrow (Y _⦋1⦌)}
    (hr : HoArrow.IsComposite ((HoArrow.ofEdge U).map (Y.δ 1)) ((HoArrow.ofEdge V).map (Y.δ 1)) r)
    (hri : r.IsIso) :
    HasSurjectiveCap hrows hcols (((Y.δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U)
      (triangleOf Y z 0 1 2) := by
  obtain ⟨a, b, L, P, Q, k, l, W₁, W₂, φ, ψ, rfl, rfl, rfl, hW₁, hW₂, hφ, hψ, m₀, m₁, m₂, m₃⟩ :=
    exists_pinned_mirroredSlabs hrows hcols hY hU hV hbottom htop
  let h := isMarked_pinned hrows hcols
  let hW := h.isPinned
  let η₀ := hW.face _ (IsPinned.levelMap_δ_two P 0 1 2) (IsPinned.levelMap_δ_two L 0 2 3) W₁
  let A := hW.face _ (IsPinned.levelMap_δ_zero P (by decide) (by decide))
    (IsPinned.levelMap_δ_zero L (by decide) (by decide)) W₁
  let B := hW.face _ (IsPinned.levelMap_δ_two L 0 1 3) (IsPinned.levelMap_δ_two Q 0 1 2) W₂
  let ε₀ := hW.face _ (IsPinned.levelMap_δ_zero L (by decide) (by decide))
    (IsPinned.levelMap_δ_zero Q (by decide) (by decide)) W₂
  obtain ⟨_, _, _⟩ := isIso_of_mirroredSlabs hrows hcols hW₁ hW₂ hA hB hr hri
  let f : a ⟶ b := ⟨edgeOf (pinned Y) L 0 1,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).1).trans m₀,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).2).trans m₁⟩
  let g : b ⟶ a := ⟨edgeOf (pinned Y) L 1 2,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).1).trans m₁,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).2).trans m₂⟩
  let f₁ : a ⟶ b := ⟨edgeOf (pinned Y) L 2 3,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).1).trans m₂,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).2).trans m₃⟩
  let i₀₁ : hW.Cell (edgeOf (pinned Y) L 0 1) f.edge := 𝟙 _
  let i₁₂ : hW.Cell (edgeOf (pinned Y) L 1 2) g.edge := 𝟙 _
  have : IsIso i₀₁ := IsIso.id _
  have : IsIso i₁₂ := IsIso.id _
  let c₁₂ : hW.Cell (edgeOf (pinned Y) L 0 2) (compArr f g).edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide) i₀₁ i₁₂
  let c₂₃ : hW.Cell (edgeOf (pinned Y) L 1 3) (compArr g f₁).edge :=
    bracket (i := 1) (j := 2) (k := 3) (f := g) (g := f₁) (by decide) (by decide) (𝟙 _) (𝟙 _)
  have : IsIso c₂₃ := isIso_bracket _ _
  let η : 𝟙 a ⟶ f ≫ g := (inv φ ≫ η₀ ≫ c₁₂ :)
  let ε : g ≫ f₁ ⟶ 𝟙 b := (inv c₂₃ ≫ ε₀ ≫ ψ :)
  have := isIso_leftZigzag_of_paste η₀ A B ε₀ φ ψ (f := f) (f₁ := f₁) (g := g) (η := η) (ε := ε)
    (𝟙 _) (𝟙 _) (𝟙 _) (IsIso.hom_inv_id_assoc φ _) (IsIso.hom_inv_id_assoc c₂₃ _)
  -- the first box as a square over the triangle on the first three vertices
  let P' : levelPoint (pinned Y) 1 := edgeOf (pinned Y) P 0 1
  let L' : levelPoint (pinned Y) 2 := triangleOf (pinned Y) L 0 1 2
  have eP : edgeOf (pinned Y) P' 0 1 = edgeOf (pinned Y) P 0 1 :=
    IsPinned.levelMap_levelMap (by decide) P
  have e₀₁ : edgeOf (pinned Y) L' 0 1 = edgeOf (pinned Y) L 0 1 :=
    IsPinned.levelMap_levelMap (by decide) L
  have e₁₂ : edgeOf (pinned Y) L' 1 2 = edgeOf (pinned Y) L 1 2 :=
    IsPinned.levelMap_levelMap (by decide) L
  have e₀₂ : edgeOf (pinned Y) L' 0 2 = edgeOf (pinned Y) L 0 2 :=
    IsPinned.levelMap_levelMap (by decide) L
  let α' : hW.Cell (edgeOf (pinned Y) L' 0 1) f.edge :=
    eqToHom (congrArg HoPoint.mk e₀₁) ≫ i₀₁
  let β' : hW.Cell (edgeOf (pinned Y) L' 1 2) g.edge :=
    eqToHom (congrArg HoPoint.mk e₁₂) ≫ i₁₂
  let w : hW.Cell (edgeOf (pinned Y) P' 0 1) (edgeOf (pinned Y) L' 0 2) :=
    eqToHom (congrArg HoPoint.mk eP) ≫ η₀ ≫ eqToHom (congrArg HoPoint.mk e₀₂.symm)
  have hcap : capMap w α' g β' = (eqToHom (congrArg HoPoint.mk eP) ≫ φ) ≫ η := by
    refine (capMap_eqToHom hrows hcols (i := 0) (j := 1) (l := 2) (a := a) (b := b) (c := a)
      (f := f) (g := g) (by decide) (by decide) (triangleOf_self L') eP e₀₁ e₁₂ e₀₂ η₀ i₀₁
      i₁₂).trans ?_
    rw [Category.assoc]
    exact congrArg (eqToHom _ ≫ ·) (IsIso.hom_inv_id_assoc φ _).symm
  refine ⟨L', P', (((pinned Y).δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) k, w, a, b, f, α',
    IsPinned.mapPoint_triangleOf (pinnedι Y) L 0 1 2, ?_, ?_, inferInstance,
    ((congrArg (markOf _) (IsPinned.levelMap_levelMap (by decide) L)).trans m₂), fun g' =>
      surjective_capMap_of_zigzag β' (eqToHom (congrArg HoPoint.mk eP) ≫ φ) hcap ε g'⟩
  · exact congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌) k)
      ((pinnedι Y).naturality (SimplexCategory.δ (2 : Fin 3)).op)
  · rw [HoPoint.arrow_eqToHom_comp_comp_eqToHom, hW.arrow_face, hW₁, HoArrow.map_ofEdge]
    rfl

variable {hrows hcols}

/-- **Surjective caps move along paths.** -/
theorem HasSurjectiveCap.of_path {U U' : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z z' : levelPoint Y 2}
    (hU : HasSurjectiveCap hrows hcols U z)
    (τU : (Δ[1] : SSet.{0}) ⟶ (Y _⦋1⦌) _⦋1⦌) (τz : (Δ[1] : SSet.{0}) ⟶ (Y _⦋2⦌) _⦋0⦌)
    (hτ : τU ≫ (Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      τz ≫ (Y.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌))
    (hU₀ : intervalVertex 0 ≫ τU = SSet.const U) (hU₁ : intervalVertex 1 ≫ τU = SSet.const U')
    (hz₀ : intervalVertex 0 ≫ τz = SSet.const z) (hz₁ : intervalVertex 1 ≫ τz = SSet.const z') :
    HasSurjectiveCap hrows hcols U' z' := by
  obtain ⟨L, P, k, w, a, b, f, α, rfl, rfl, hw, _, hm, hsurj⟩ := hU
  let hW := (isMarked_pinned hrows hcols).isPinned
  obtain ⟨Q, Γ, hQ, hΓ, hQ₀, hΓ₀, hQt⟩ := exists_pinned_paths hrows τU τz hτ hU₀ hz₀
    (congrArg HoArrow.tgt hw).symm
  obtain ⟨k', hQ₁⟩ : ∃ k', intervalVertex 1 ≫ Q = SSet.const k' := ⟨_, eq_const_yonedaEquiv _⟩
  obtain ⟨L', hΓ₁⟩ : ∃ L', intervalVertex 1 ≫ Γ = SSet.const L' := ⟨_, eq_const_yonedaEquiv _⟩
  let P' : levelPoint (pinned Y) 1 := edgeSource (pinned Y _⦋1⦌) k'
  have hT₁ : edgeTarget (pinned Y _⦋1⦌) k' = edgeOf (pinned Y) L' 0 2 := eq_of_const_eq (by
    refine (SSet.const_comp k' ((pinned Y _⦋1⦌).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).symm.trans ((congrArg (· ≫ _) hQ₁.symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hQt).trans ?_)))
    rw [← Category.assoc, hΓ₁, SSet.const_comp]
    exact congrArg SSet.const
      (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => Bridge.levelMap θ L') (by decide)))
  obtain ⟨w', hw'⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 1) (HoArrow.ofEdge k')
    (p := ⟨edgeOf (pinned Y) P' 0 1⟩) (q := ⟨edgeOf (pinned Y) L' 0 2⟩)
    (CobordismLow.DimensionTwo.DualPart.edgeOf_self P').symm hT₁
  obtain ⟨eS, A, B, heS, hA, hB, sq⟩ := exists_cells_of_path (hrows := hrows)
    (hcols := hcols) hQ₀ hQ₁ hΓ₀ hΓ₁ hQt hw hw'
  have := isIso_of_arrow_pathArrow eS _ heS
  have := isIso_of_arrow_pathArrow A _ hA
  have := isIso_of_arrow_pathArrow B _ hB
  refine ⟨L', P', k', w', a, b, f, inv A ≫ α, ?_, ?_, hw', inferInstance, ?_, fun g => ?_⟩
  · exact eq_of_const_eq (by rw [← hz₁, ← hΓ, ← Category.assoc, hΓ₁, SSet.const_comp])
  · exact eq_of_const_eq (by
      rw [← hU₁, ← hQ, ← Category.assoc, hQ₁, SSet.const_comp]
      try rfl)
  · exact (markAt_eq_of_cell (h := isMarked_pinned hrows hcols) (by decide : (1 : Fin 3) ≤ 2)
      (f := ⟨edgeOf (pinned Y) L 1 2,
        congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).1,
        congrArg (markOf _) (IsPinned.levelMap_edge_vertex L (by decide)).2⟩)
      (a := ⟨markAt (pinnedMark Y) L 1⟩) (b := ⟨markAt (pinnedMark Y) L 2⟩) (inv B)).2.trans hm
  · have key : capMap w α g = (fun x => eS ≫ x) ∘ capMap w' (inv A ≫ α) g ∘ (inv B ≫ ·) := by
      funext β
      change w ≫ bracket _ _ α β = eS ≫ w' ≫ bracket _ _ (inv A ≫ α) (inv B ≫ β)
      rw [← Category.assoc eS, ← sq, Category.assoc, paste_bracket, IsIso.hom_inv_id_assoc,
        IsIso.hom_inv_id_assoc]
    intro x
    obtain ⟨β, hβ⟩ := hsurj g (eS ≫ x)
    exact ⟨inv B ≫ β, (cancel_epi eS).1 ((congrFun key β).symm.trans hβ)⟩

variable (hrows hcols)

include hY in
/-- **Forcing by two configurations.**  When the outer boxes and the composite long box are
invertible, the bottom right and the top left edges idle, the first of the two middle edges
adjointable and the last box of the lower slab a surjective cap, the two middle edges are
adjoint, the unit over the lower and the counit over the upper slab. -/
theorem exists_adjunction_of_twoSlabs (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌))
    (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌)) {z : levelPoint Y 3}
    {U V : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌}
    (hU : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U =
      triangleOf Y z 0 1 3)
    (hV : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) V =
      triangleOf Y z 0 2 3)
    {x₁ : levelPoint Y 0}
    (hbottom : SSet.π₀.mk (edgeOf Y
        (((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) U) 1 2) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁))
    {b : MarkedBicat (isMarked_pinned hrows hcols)} {K : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (ψ : (isPinned_pinned hrows hcols).Cell
      (((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K) (idArr b).edge)
    [IsIso ψ]
    (hK : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) K =
      ((Y.δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) V)
    (hA : ((HoArrow.ofEdge U).map (Y.δ 2)).IsIso) (hB : ((HoArrow.ofEdge V).map (Y.δ 0)).IsIso)
    {r : HoArrow (Y _⦋1⦌)}
    (hr : HoArrow.IsComposite ((HoArrow.ofEdge U).map (Y.δ 1)) ((HoArrow.ofEdge V).map (Y.δ 1)) r)
    (hri : r.IsIso) (hadj : IsAdjointable Y (edgeOf Y z 1 2))
    (hcap : HasSurjectiveCap hrows hcols (((Y.δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U)
      (triangleOf Y z 1 2 3)) :
    ∃ (L : levelPoint (pinned Y) 3) (P Q : levelPoint (pinned Y) 2)
      (k l : ((pinned Y _⦋2⦌) _⦋1⦌) _⦋0⦌)
      (W₁ : (isPinned_pinned hrows hcols).Cell (triangleOf (pinned Y) P 0 1 2)
        (triangleOf (pinned Y) L 0 1 3))
      (W₂ : (isPinned_pinned hrows hcols).Cell (triangleOf (pinned Y) L 0 2 3)
        (triangleOf (pinned Y) Q 0 1 2))
      (a : MarkedBicat (isMarked_pinned hrows hcols)) (f : a ⟶ b) (g : b ⟶ a)
      (i₀₁ : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) L 0 1) g.edge)
      (i₁₂ : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) L 1 2) f.edge)
      (i₂₃ : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) L 2 3) g.edge)
      (φ : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) P 1 2) (idArr a).edge)
      (adj : Bicategory.Adjunction f g),
      (mapPoint (pinnedι Y) L = z ∧
        (((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = U ∧
        (((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) l = V ∧
        HoPoint.arrow W₁ = HoArrow.ofEdge k ∧ HoPoint.arrow W₂ = HoArrow.ofEdge l) ∧
      (IsIso i₀₁ ∧ IsIso i₁₂ ∧ IsIso i₂₃ ∧ IsIso φ ∧
        IsIso ((isPinned_pinned hrows hcols).face _
          (IsPinned.levelMap_δ_two P 0 1 2) (IsPinned.levelMap_δ_two L 0 1 3) W₁)) ∧
      (isPinned_pinned hrows hcols).face _
          (IsPinned.levelMap_δ_zero P (by decide) (by decide))
          (IsPinned.levelMap_δ_zero L (by decide) (by decide)) W₁ ≫
        bracket (i := 1) (j := 2) (k := 3) (f := f) (g := g) (by decide) (by decide) i₁₂ i₂₃ =
        φ ≫ adj.unit ∧
      ∃ hK₀ : edgeOf (pinned Y) L 0 2 =
          ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) K,
        bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) i₀₁ i₁₂ ≫
            adj.counit =
          eqToHom (congrArg HoPoint.mk hK₀) ≫
            HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) K rfl rfl ≫ ψ := by
  obtain ⟨a, L, P, Q, k, l, W₁, W₂, φ, hQ, hK₀, rfl, rfl, hl, hW₁, hW₂, hφ, hlK, hL⟩ :=
    exists_pinned_slabs hrows hcols hY hU hV hbottom ψ hK
  subst hl
  let ψ' : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) Q 0 1) (idArr b).edge :=
    eqToHom (congrArg HoPoint.mk hQ) ≫ ψ
  let hW := (isMarked_pinned hrows hcols).isPinned
  let A := hW.face _ (IsPinned.levelMap_δ_two P 0 1 2) (IsPinned.levelMap_δ_two L 0 1 3) W₁
  let η₀ := hW.face _ (IsPinned.levelMap_δ_zero P (by decide) (by decide))
    (IsPinned.levelMap_δ_zero L (by decide) (by decide)) W₁
  let ε₀ := hW.face _ (IsPinned.levelMap_δ_two L 0 2 3) (IsPinned.levelMap_δ_two Q 0 1 2) W₂
  let B := hW.face _ (IsPinned.levelMap_δ_zero L (by decide) (by decide))
    (IsPinned.levelMap_δ_zero Q (by decide) (by decide)) W₂
  have hi₁ : pinnedImage W₁ =
      HoArrow.ofEdge ((((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k) :=
    (congrArg (HoArrow.map _) hW₁).trans (HoArrow.map_ofEdge _ k)
  have hi₂ : pinnedImage W₂ =
      HoArrow.ofEdge ((((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) l) :=
    (congrArg (HoArrow.map _) hW₂).trans (HoArrow.map_ofEdge _ l)
  have hAi : IsIso A := isIso_of_isIso_image hrows hcols A (by
    rw [pinnedImage_face hrows hcols, hi₁]; exact hA)
  have : IsIso B := isIso_of_isIso_image hrows hcols B (by
    rw [pinnedImage_face hrows hcols, hi₂]; exact hB)
  have := isIso_paste_of_slabs hrows hcols hW₁ hW₂ hr hri
  obtain ⟨f, g, η, ε, i₀₁, i₁₂, i₂₃, hh, hi, hj, hzig, hη, hε⟩ :=
    exists_rightZigzag_of_paste hL A η₀ ε₀ B φ ψ'
  have := hi
  have := hj
  -- the last box as a square over the triangle on the last three vertices
  let P' : levelPoint (pinned Y) 1 := edgeOf (pinned Y) P 1 2
  let L' : levelPoint (pinned Y) 2 := triangleOf (pinned Y) L 1 2 3
  have eP : edgeOf (pinned Y) P' 0 1 = edgeOf (pinned Y) P 1 2 :=
    IsPinned.levelMap_levelMap (by decide) P
  have e₀₁ : edgeOf (pinned Y) L' 0 1 = edgeOf (pinned Y) L 1 2 :=
    IsPinned.levelMap_levelMap (by decide) L
  have e₁₂ : edgeOf (pinned Y) L' 1 2 = edgeOf (pinned Y) L 2 3 :=
    IsPinned.levelMap_levelMap (by decide) L
  have e₀₂ : edgeOf (pinned Y) L' 0 2 = edgeOf (pinned Y) L 1 3 :=
    IsPinned.levelMap_levelMap (by decide) L
  let α' : hW.Cell (edgeOf (pinned Y) L' 0 1) f.edge := eqToHom (congrArg HoPoint.mk e₀₁) ≫ i₁₂
  let β' : hW.Cell (edgeOf (pinned Y) L' 1 2) g.edge := eqToHom (congrArg HoPoint.mk e₁₂) ≫ i₂₃
  let φ' : hW.Cell (edgeOf (pinned Y) P' 0 1) (idArr a).edge :=
    eqToHom (congrArg HoPoint.mk eP) ≫ φ
  let w : hW.Cell (edgeOf (pinned Y) P' 0 1) (edgeOf (pinned Y) L' 0 2) :=
    eqToHom (congrArg HoPoint.mk eP) ≫ η₀ ≫ eqToHom (congrArg HoPoint.mk e₀₂.symm)
  have hcapη : capMap w α' g β' = φ' ≫ η := by
    refine (capMap_eqToHom hrows hcols (by decide) (by decide) (triangleOf_self L') eP e₀₁ e₁₂
      e₀₂ η₀ i₁₂ i₂₃).trans ?_
    rw [Category.assoc]
    exact congrArg (eqToHom _ ≫ ·) hη
  have : IsIso (g ◁ η ≫ (Bicategory.associator g f g).inv ≫ Bicategory.whiskerRight ε g) := by
    have e : g ◁ η ≫ (Bicategory.associator g f g).inv ≫ Bicategory.whiskerRight ε g =
        Bicategory.rightZigzag η ε := by
      simp [Bicategory.rightZigzag, bicategoricalComp]
    rw [e, hzig]
    infer_instance
  obtain ⟨adj', hadj'⟩ := exists_adjunction_of_halves hY hcap hc₁ hc₂
    (hadj.congr (congrArg SSet.π₀.mk (IsPinned.levelMap_levelMap (by decide) _).symm))
    (L := L') (P := P') (k := (((pinned Y).δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) k)
    (IsPinned.mapPoint_triangleOf (pinnedι Y) L 1 2 3)
    (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌) k)
      ((pinnedι Y).naturality (SimplexCategory.δ (0 : Fin 3)).op))
    (w := w) (by
      rw [HoPoint.arrow_eqToHom_comp_comp_eqToHom, hW.arrow_face, hW₁, HoArrow.map_ofEdge]
      rfl)
    α' β' φ' (injective_capMap_of_zigzag β' φ' hcapη ε)
  have hunit : adj'.unit = η := (cancel_epi φ').1 (hadj'.symm.trans hcapη)
  have hcounit : adj'.counit = ε := by
    refine Bicategory.counit_eq_of_triangles adj'.left_triangle ?_
    rw [hunit]
    exact hzig
  refine ⟨L, P, Q, k, l, W₁, W₂, a, f, g, i₀₁, i₁₂, i₂₃, φ, adj', ⟨rfl, rfl, rfl, hW₁, hW₂⟩,
    ⟨hh, hi, hj, hφ, hAi⟩, ?_, hK₀, ?_⟩
  · rw [hunit]
    exact hη
  · rw [hcounit, hε, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ ψ) (HoPoint.arrow_injective ?_)
    rw [HoPoint.arrow_comp_eqToHom, HoPoint.arrow_eqToHom_comp, HoPoint.arrow_edgeHom,
      IsPinned.arrow_face, hW₂, HoArrow.map_ofEdge]
    exact congrArg HoArrow.ofEdge hlK

include hY in
/-- Under the hypotheses of forcing by two configurations, the lower slab carries the unit of an
adjunction. -/
theorem isUnitSlab_of_twoSlabs (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌))
    (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌)) {z : levelPoint Y 3}
    {U V : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌}
    (hU : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U =
      triangleOf Y z 0 1 3)
    (hV : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) V =
      triangleOf Y z 0 2 3)
    {x₁ x₂ : levelPoint Y 0}
    (hbottom : SSet.π₀.mk (edgeOf Y
        (((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) U) 1 2) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁))
    (htop : SSet.π₀.mk (edgeOf Y
        (((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) V) 0 1) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₂))
    (hA : ((HoArrow.ofEdge U).map (Y.δ 2)).IsIso) (hB : ((HoArrow.ofEdge V).map (Y.δ 0)).IsIso)
    {r : HoArrow (Y _⦋1⦌)}
    (hr : HoArrow.IsComposite ((HoArrow.ofEdge U).map (Y.δ 1)) ((HoArrow.ofEdge V).map (Y.δ 1)) r)
    (hri : r.IsIso) (hadj : IsAdjointable Y (edgeOf Y z 1 2))
    (hcap : HasSurjectiveCap hrows hcols (((Y.δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U)
      (triangleOf Y z 1 2 3)) :
    IsUnitSlab hrows hcols U z := by
  obtain ⟨b, K, ψ, hψ, hK⟩ := exists_top_square hrows hcols hY
    (U := ((Y.δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) V) ((congrArg SSet.π₀.mk
      ((edgeTarget_map (Y.map (SimplexCategory.δ (2 : Fin 3)).op) V).trans
        ((congrArg (levelMap _) (triangleOf_self _).symm).trans
          (IsPinned.levelMap_δ_two _ 0 1 2)))).trans htop)
  obtain ⟨L, P, -, k, -, W₁, -, a, f, g, -, i₁₂, i₂₃, φ, adj, ⟨hz, hk, -, hW₁, -⟩,
    ⟨-, hi, hj, hφ, hA'⟩, hη, -⟩ :=
    exists_adjunction_of_twoSlabs hrows hcols hY hc₁ hc₂ hU hV hbottom
      ψ hK hA hB hr hri hadj hcap
  exact ⟨L, P, k, W₁, a, b, f, g, i₁₂, i₂₃, φ, adj, hz, hk, hW₁, hi, hj, hφ, hA', hη⟩

end CobordismGeneral.Values

end
