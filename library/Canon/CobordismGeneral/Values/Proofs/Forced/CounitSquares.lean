import Canon.CobordismGeneral.Values.Proofs.Forced.TwoSlabs
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPins
import Canon.Lemmas.CobordismGeneral.Universal.CounitIso

/-!
# Two configurations force a counit

A square from the long edge of a triangle to an idle edge carries a counit when, at some pins, it
is the counit of an adjunction between the two short edges.  In a configuration of a cancelling
pair whose corner is a surjective cap this is so for the upper box, and in the mirrored one as
soon as the corner carries a unit: there the upper box has an invertible zigzag with that unit, so
it is the counit up to an isomorphism of its last edge.

## Main definitions and results

* `CobordismGeneral.Values.IsCounitSquare`: the square carries a counit.
* `CobordismGeneral.Values.isCounitSquare_of_twoSlabs`: the upper box of the configuration.
* `CobordismGeneral.Values.isCounitSquare_of_mirroredSlabs`: that of the mirrored one.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Values

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- The square `U` from the long edge of `z` carries the counit of an adjunction between the two
short edges of `z`. -/
def IsCounitSquare (U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌) (z : levelPoint Y 2) : Prop :=
  ∃ (L : levelPoint (pinned Y) 2) (Q : levelPoint (pinned Y) 1)
    (k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (w : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 0 2)
      (edgeOf (pinned Y) Q 0 1))
    (a b : MarkedBicat (isMarked_pinned hrows hcols)) (f : a ⟶ b) (g : b ⟶ a)
    (i₀₁ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 0 1) g.edge)
    (i₁₂ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 1 2) f.edge)
    (ψ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) Q 0 1) (idArr b).edge)
    (adj : Bicategory.Adjunction f g),
    mapPoint (pinnedι Y) L = z ∧ imageAt (pinnedι Y) k = U ∧
      HoPoint.arrow w = HoArrow.ofEdge k ∧ IsIso i₀₁ ∧ IsIso i₁₂ ∧ IsIso ψ ∧
      bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) i₀₁ i₁₂ ≫
        adj.counit = w ≫ ψ

/-- A bracket on the triangle of three vertices, read on the simplex. -/
theorem bracket_triangleOf {n : ℕ} {L : levelPoint (pinned Y) n} {i j l : Fin (n + 1)}
    (hij : i ≤ j) (hjl : j ≤ l) {L' : levelPoint (pinned Y) 2}
    (eL : triangleOf (pinned Y) L' 0 1 2 = triangleOf (pinned Y) L i j l)
    (e₀₁ : edgeOf (pinned Y) L' 0 1 = edgeOf (pinned Y) L i j)
    (e₁₂ : edgeOf (pinned Y) L' 1 2 = edgeOf (pinned Y) L j l)
    (e₀₂ : edgeOf (pinned Y) L' 0 2 = edgeOf (pinned Y) L i l)
    {a b c : MarkedBicat (isMarked_pinned hrows hcols)} {f : a ⟶ b} {g : b ⟶ c}
    (α : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L i j) f.edge)
    (β : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L j l) g.edge) :
    bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk e₀₁) ≫ α) (eqToHom (congrArg HoPoint.mk e₁₂) ≫ β) =
      eqToHom (congrArg HoPoint.mk e₀₂) ≫ bracket hij hjl α β := by
  rw [← paste_bracket (hij' := hij) (hjk' := hjl),
    paste_eqToHom (isMarked_pinned hrows hcols).isPinned eL e₀₁ e₁₂ e₀₂]

variable (hY : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
  ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))

include hY in
/-- **The upper box of a configuration carries a counit**, under the hypotheses of forcing by two
configurations. -/
theorem isCounitSquare_of_twoSlabs (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌))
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
    IsCounitSquare hrows hcols (((Y.δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) V)
      (triangleOf Y z 0 1 2) := by
  obtain ⟨b, K, ψ, hψ, hK⟩ := exists_top_square hrows hcols hY
    (U := ((Y.δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) V) ((congrArg SSet.π₀.mk
      ((edgeTarget_map (Y.map (SimplexCategory.δ (2 : Fin 3)).op) V).trans
        ((congrArg (levelMap _) (triangleOf_self _).symm).trans
          (IsPinned.levelMap_δ_two _ 0 1 2)))).trans htop)
  obtain ⟨L, -, -, -, -, -, -, a, f, g, i₀₁, i₁₂, -, -, adj, ⟨hz, -⟩, ⟨hh, hi, -⟩, -, hK₀, hε⟩ :=
    exists_adjunction_of_twoSlabs hrows hcols hY hc₁ hc₂ hU hV hbottom
      ψ hK hA hB hr hri hadj hcap
  let Q : levelPoint (pinned Y) 1 :=
    ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K
  let L' : levelPoint (pinned Y) 2 := triangleOf (pinned Y) L 0 1 2
  have eQ : edgeOf (pinned Y) Q 0 1 = Q := edgeOf_self Q
  have e₀₁ : edgeOf (pinned Y) L' 0 1 = edgeOf (pinned Y) L 0 1 :=
    IsPinned.levelMap_levelMap (by decide) L
  have e₁₂ : edgeOf (pinned Y) L' 1 2 = edgeOf (pinned Y) L 1 2 :=
    IsPinned.levelMap_levelMap (by decide) L
  have e₀₂ : edgeOf (pinned Y) L' 0 2 = edgeOf (pinned Y) L 0 2 :=
    IsPinned.levelMap_levelMap (by decide) L
  let w : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L' 0 2)
      (edgeOf (pinned Y) Q 0 1) :=
    eqToHom (congrArg HoPoint.mk (e₀₂.trans hK₀)) ≫
      HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) K rfl rfl ≫ eqToHom (congrArg HoPoint.mk eQ.symm)
  refine ⟨L', Q, K, w, a, b, f, g, eqToHom (congrArg HoPoint.mk e₀₁) ≫ i₀₁,
    eqToHom (congrArg HoPoint.mk e₁₂) ≫ i₁₂, eqToHom (congrArg HoPoint.mk eQ) ≫ ψ, adj,
    (IsPinned.mapPoint_triangleOf (pinnedι Y) L 0 1 2).trans
      (congrArg (fun t => triangleOf Y t 0 1 2) hz), hK, ?_, inferInstance, inferInstance,
    inferInstance, ?_⟩
  · rw [HoPoint.arrow_eqToHom_comp_comp_eqToHom, HoPoint.arrow_edgeHom]
  · rw [bracket_triangleOf hrows hcols (i := 0) (j := 1) (l := 2) (by decide) (by decide)
      (triangleOf_self L') e₀₁ e₁₂ e₀₂, Category.assoc, hε]
    simp only [w, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The last box of pinned mirrored slabs is a counit square when on the triangle of the last
three vertices it is the counit of an adjunction. -/
theorem isCounitSquare_of_last_box {L : levelPoint (pinned Y) 3} {Q : levelPoint (pinned Y) 2}
    {l : ((pinned Y _⦋2⦌) _⦋1⦌) _⦋0⦌}
    {W₂ : (isMarked_pinned hrows hcols).isPinned.Cell (triangleOf (pinned Y) L 0 1 3)
      (triangleOf (pinned Y) Q 0 1 2)} (hW₂ : HoPoint.arrow W₂ = HoArrow.ofEdge l)
    {a b : MarkedBicat (isMarked_pinned hrows hcols)} {f : a ⟶ b} {g : b ⟶ a}
    (i₁₂ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 1 2) g.edge)
    (i₂₃ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 2 3) f.edge)
    [IsIso i₁₂] [IsIso i₂₃]
    (ψ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) Q 1 2) (idArr b).edge)
    [IsIso ψ] (adj : Bicategory.Adjunction f g)
    (h : bracket (i := 1) (j := 2) (k := 3) (f := g) (g := f) (by decide) (by decide) i₁₂ i₂₃ ≫
        adj.counit = (isMarked_pinned hrows hcols).isPinned.face _
          (IsPinned.levelMap_δ_zero L (by decide) (by decide))
          (IsPinned.levelMap_δ_zero Q (by decide) (by decide)) W₂ ≫ ψ) :
    IsCounitSquare hrows hcols (((Y.δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌)
        ((((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) l))
      (triangleOf Y (mapPoint (pinnedι Y) L) 1 2 3) := by
  let hW := (isMarked_pinned hrows hcols).isPinned
  let ε₀ := hW.face _ (IsPinned.levelMap_δ_zero L (by decide) (by decide))
    (IsPinned.levelMap_δ_zero Q (by decide) (by decide)) W₂
  let Q' : levelPoint (pinned Y) 1 := edgeOf (pinned Y) Q 1 2
  let R : levelPoint (pinned Y) 2 := triangleOf (pinned Y) L 1 2 3
  have eQ : edgeOf (pinned Y) Q' 0 1 = edgeOf (pinned Y) Q 1 2 :=
    IsPinned.levelMap_levelMap (by decide) Q
  have d₀₁ : edgeOf (pinned Y) R 0 1 = edgeOf (pinned Y) L 1 2 :=
    IsPinned.levelMap_levelMap (by decide) L
  have d₁₂ : edgeOf (pinned Y) R 1 2 = edgeOf (pinned Y) L 2 3 :=
    IsPinned.levelMap_levelMap (by decide) L
  have d₀₂ : edgeOf (pinned Y) R 0 2 = edgeOf (pinned Y) L 1 3 :=
    IsPinned.levelMap_levelMap (by decide) L
  refine ⟨R, Q', (((pinned Y).δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) l,
    eqToHom (congrArg HoPoint.mk d₀₂) ≫ ε₀ ≫ eqToHom (congrArg HoPoint.mk eQ.symm), a, b, f, g,
    eqToHom (congrArg HoPoint.mk d₀₁) ≫ i₁₂, eqToHom (congrArg HoPoint.mk d₁₂) ≫ i₂₃,
    eqToHom (congrArg HoPoint.mk eQ) ≫ ψ, adj,
    IsPinned.mapPoint_triangleOf (pinnedι Y) L 1 2 3, ?_, ?_, inferInstance, inferInstance,
    inferInstance, ?_⟩
  · exact congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌) l)
      ((pinnedι Y).naturality (SimplexCategory.δ (0 : Fin 3)).op)
  · rw [HoPoint.arrow_eqToHom_comp_comp_eqToHom, hW.arrow_face, hW₂, HoArrow.map_ofEdge]
    rfl
  · rw [bracket_triangleOf hrows hcols (i := 1) (j := 2) (l := 3) (by decide) (by decide)
      (triangleOf_self R) d₀₁ d₁₂ d₀₂]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg (eqToHom _ ≫ ·) h

include hY in
/-- A unit on the first box of pinned mirrored slabs is the unit of an adjunction between the two
sides of the triangle on the first three vertices. -/
theorem exists_adjunction_of_first_box (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌))
    (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌)) {L : levelPoint (pinned Y) 3}
    {P : levelPoint (pinned Y) 2} {k : ((pinned Y _⦋2⦌) _⦋1⦌) _⦋0⦌}
    {W₁ : (isMarked_pinned hrows hcols).isPinned.Cell (triangleOf (pinned Y) P 0 1 2)
      (triangleOf (pinned Y) L 0 2 3)} (hW₁ : HoPoint.arrow W₁ = HoArrow.ofEdge k)
    (hadj : IsAdjointable Y (edgeOf Y (mapPoint (pinnedι Y) L) 0 1))
    (hunit : IsUnitSquare hrows hcols (((Y.δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌)
        ((((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k))
      (triangleOf Y (mapPoint (pinnedι Y) L) 0 1 2))
    {a b : MarkedBicat (isMarked_pinned hrows hcols)} {f : a ⟶ b} {g : b ⟶ a}
    (i₀₁ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 0 1) f.edge)
    (i₁₂ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 1 2) g.edge)
    [IsIso i₀₁] [IsIso i₁₂]
    (φ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) P 0 1) (idArr a).edge)
    [IsIso φ] :
    ∃ adj : Bicategory.Adjunction f g,
      (isMarked_pinned hrows hcols).isPinned.face _ (IsPinned.levelMap_δ_two P 0 1 2)
          (IsPinned.levelMap_δ_two L 0 2 3) W₁ ≫
        bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide) i₀₁ i₁₂ =
      φ ≫ adj.unit := by
  let hW := (isMarked_pinned hrows hcols).isPinned
  let η₀ := hW.face _ (IsPinned.levelMap_δ_two P 0 1 2) (IsPinned.levelMap_δ_two L 0 2 3) W₁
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
  let w : hW.Cell (edgeOf (pinned Y) P' 0 1) (edgeOf (pinned Y) L' 0 2) :=
    eqToHom (congrArg HoPoint.mk eP) ≫ η₀ ≫ eqToHom (congrArg HoPoint.mk e₀₂.symm)
  let α' : hW.Cell (edgeOf (pinned Y) L' 0 1) f.edge :=
    eqToHom (congrArg HoPoint.mk e₀₁) ≫ i₀₁
  let β' : hW.Cell (edgeOf (pinned Y) L' 1 2) g.edge :=
    eqToHom (congrArg HoPoint.mk e₁₂) ≫ i₁₂
  obtain ⟨adj, hadj'⟩ := hunit.exists_adjunction hrows hcols hY hc₁ hc₂
    (hadj.congr (congrArg SSet.π₀.mk (IsPinned.levelMap_levelMap (by decide) _).symm))
    (L := L') (P := P') (k := (((pinned Y).δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) k)
    (IsPinned.mapPoint_triangleOf (pinnedι Y) L 0 1 2)
    (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌) k)
      ((pinnedι Y).naturality (SimplexCategory.δ (2 : Fin 3)).op))
    (w := w) (by
      rw [HoPoint.arrow_eqToHom_comp_comp_eqToHom, hW.arrow_face, hW₁, HoArrow.map_ofEdge]
      rfl)
    α' β' (eqToHom (congrArg HoPoint.mk eP) ≫ φ)
  rw [capMap_eqToHom hrows hcols (i := 0) (j := 1) (l := 2) (a := a) (b := b) (c := a)
      (f := f) (g := g) (by decide) (by decide) (triangleOf_self L') eP e₀₁ e₁₂ e₀₂ η₀ i₀₁
      i₁₂, Category.assoc] at hadj'
  exact ⟨adj, (cancel_epi _).1 hadj'⟩

include hY in
/-- **The upper box of a mirrored configuration carries a counit**, when the outer boxes and the
composite long box are invertible, the first edge of the bottom and the last of the top idle, the
first edge adjointable and the corner carries a unit. -/
theorem isCounitSquare_of_mirroredSlabs (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌))
    (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌)) {z : levelPoint Y 3}
    {U V : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌}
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
    (hri : r.IsIso) (hadj : IsAdjointable Y (edgeOf Y z 0 1))
    (hunit : IsUnitSquare hrows hcols (((Y.δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U)
      (triangleOf Y z 0 1 2)) :
    IsCounitSquare hrows hcols (((Y.δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) V)
      (triangleOf Y z 1 2 3) := by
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
  let i₂₃ : hW.Cell (edgeOf (pinned Y) L 2 3) f₁.edge := 𝟙 _
  have : IsIso i₀₁ := IsIso.id _
  have : IsIso i₁₂ := IsIso.id _
  have : IsIso i₂₃ := IsIso.id _
  obtain ⟨adj, hη⟩ := exists_adjunction_of_first_box hrows hcols hY hc₁ hc₂ hW₁ hadj hunit
    i₀₁ i₁₂ φ
  let c₂₃ : hW.Cell (edgeOf (pinned Y) L 1 3) (compArr g f₁).edge :=
    bracket (i := 1) (j := 2) (k := 3) (f := g) (g := f₁) (by decide) (by decide) i₁₂ i₂₃
  have : IsIso c₂₃ := isIso_bracket _ _
  let ε : g ≫ f₁ ⟶ 𝟙 b := (inv c₂₃ ≫ ε₀ ≫ ψ :)
  have := isIso_leftZigzag_of_paste η₀ A B ε₀ φ ψ (f := f) (f₁ := f₁) (g := g) (η := adj.unit)
    (ε := ε) i₀₁ i₁₂ i₂₃ hη.symm (IsIso.hom_inv_id_assoc c₂₃ _)
  obtain ⟨θ, hθ, hθε⟩ := Universal.exists_whiskerLeft_comp_counit_eq adj ε
  let θ₀ : f₁.point ⟶ f.point := θ
  have : IsIso θ₀ := by
    obtain ⟨N, hN₁, hN₂⟩ := hθ
    exact ⟨⟨N, hN₁, hN₂⟩⟩
  refine isCounitSquare_of_last_box hrows hcols hW₂ i₁₂ (i₂₃ ≫ θ₀) ψ adj ?_
  have h₁ : bracket (i := 1) (j := 2) (k := 3) (by decide) (by decide) i₁₂ (i₂₃ ≫ θ₀) =
      c₂₃ ≫ horCell (𝟙 g.point) θ₀ := by
    rw [bracket_horCell, Category.comp_id]
  have h₂ : horCell (𝟙 g.point) θ₀ ≫ adj.counit = inv c₂₃ ≫ ε₀ ≫ ψ := hθε
  rw [h₁, Category.assoc, h₂, IsIso.hom_inv_id_assoc]

end CobordismGeneral.Values

end
