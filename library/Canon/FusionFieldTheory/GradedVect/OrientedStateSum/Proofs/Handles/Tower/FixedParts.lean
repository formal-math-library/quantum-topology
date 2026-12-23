/-
The part of a surface on one edge, moved along a fixed path of values, sees only that edge.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.FixedRows
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereCut

/-!
# Parts moved along fixed paths

Two families of surfaces with one face at an edge have one cell there, and paths of values to a
common family which agree on the edge give one cell of the edge.  So the part of a surface on an
edge, moved along its path, sees only the face and the values on that edge.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.surfaceHomAt_fixedHomAt_comap`: **restrictions.**
* `FusionFieldTheory.CosliceTwo.SquareValues.surfaceHomAt_fixedHomAt_congr`: **parts see only
  their edge.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex IsBelow)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (V : SquareValues F Y) {N : ℕ}
  {hW : IsMarked (pinnedMark (stepSpace Y))} {R : RectangleMaps Y Δ[1] ⦋N⦌}
  {μ : (⦋0⦌ ⟶ ⦋N⦌) → levelPoint (stepSpace Y) 0} (hR : R.HasVertices μ)
  {R₁ : RectangleMaps Y Δ[1] ⦋1⦌} {μ₁ : (⦋0⦌ ⟶ ⦋1⦌) → levelPoint (stepSpace Y) 0}
  (hR₁ : R₁.HasVertices μ₁) {D D' : RectangleData F ⦋N⦌} {D₁ D₁' : RectangleData F ⦋1⦌}

/-- **The part on an edge, moved along a fixed path, is that of the restriction to the edge.** -/
theorem surfaceHomAt_fixedHomAt_comap
    (h₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 0 ≫ R.map f g h =
        SSet.const (V.rectValue D (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (h₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 1 ≫ R.map f g h =
        SSet.const (V.rectValue D' (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (k₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋1⦌) (g : b' ⟶ ⦋1⦌) (h : IsBelow f g),
      intervalVertex 0 ≫ R₁.map f g h =
        SSet.const (V.rectValue D₁ (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (k₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋1⦌) (g : b' ⟶ ⦋1⦌) (h : IsBelow f g),
      intervalVertex 1 ≫ R₁.map f g h =
        SSet.const (V.rectValue D₁' (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    {i j : Fin (N + 1)} (hij : i ≤ j)
    (hD : D.comap (SimplexCategory.mkOfLe i j hij) = D₁)
    (hD' : D'.comap (SimplexCategory.mkOfLe i j hij) = D₁')
    (e : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋1⦌) (g : b' ⟶ ⦋1⦌) (h : IsBelow f g),
      R.map (f ≫ SimplexCategory.mkOfLe i j hij) (g ≫ SimplexCategory.mkOfLe i j hij)
          (h.postcomp _) = R₁.map f g h)
    (hμ : ∀ l : ⦋0⦌ ⟶ ⦋1⦌, μ (l ≫ SimplexCategory.mkOfLe i j hij) = μ₁ l)
    {a b o : MarkedBicat hW} {fi : a ⟶ o} {fj : b ⟶ o} (ha : V.circleObj D i = a)
    (hb : V.circleObj D j = b) (ha' : V.circleObj D' i = a) (hb' : V.circleObj D' j = b)
    (ho : V.lastObj D = o) (hi : fi.edge = (V.circleArr (hW := hW) D i i le_rfl).edge)
    (hj : fj.edge = (V.circleArr (hW := hW) D j j le_rfl).edge)
    (hc : V.circleObj D₁ 0 = a) (hd : V.circleObj D₁ 1 = b) (hc' : V.circleObj D₁' 0 = a)
    (hd' : V.circleObj D₁' 1 = b) (ho' : V.lastObj D₁ = o)
    (hi' : fi.edge = (V.circleArr (hW := hW) D₁ 0 0 le_rfl).edge)
    (hj' : fj.edge = (V.circleArr (hW := hW) D₁ 1 1 le_rfl).edge) :
    ∃ h : V.sideHomAt D₁' 0 1 (by decide) hc' hd' = V.sideHomAt D' i j hij ha' hb',
      (V.surfaceHomAt D₁ 0 1 (by decide) hc hd ho' hi' hj' ≫
          V.fixedHomAt hR₁ k₀ k₁ 0 1 (by decide) hc hd hc' hd' ▷ fj) ≫
          eqToHom (congrArg (· ≫ fj) h) =
        V.surfaceHomAt D i j hij ha hb ho hi hj ≫
          V.fixedHomAt hR h₀ h₁ i j hij ha hb ha' hb' ▷ fj := by
  subst hD hD'
  obtain ⟨eD, hcell⟩ := V.exists_surfaceHomAt_comap D (SimplexCategory.mkOfLe i j hij) 0 1
    (by decide) hc hd ho' hi' hj' ha hb ho hi hj
  have h : V.sideHomAt (D'.comap (SimplexCategory.mkOfLe i j hij)) 0 1 (by decide) hc' hd' =
      V.sideHomAt D' i j hij ha' hb' :=
    MarkedArr.ext' (V.edge_sideArr_comap (hW := hW) D' _ 1 0 1 (by decide) le_rfl)
  refine ⟨h, ?_⟩
  have he : ∀ {x y : MarkedBicat hW} {f g : x ⟶ y} (h : f = g),
      (eqToHom h : f ⟶ g) = (eqToHom (congrArg MarkedArr.point h) : f.point ⟶ g.point) := by
    rintro x y f g rfl
    rfl
  have hrow : V.fixedRow hR₁ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
      (SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide))
        (isBelow_vertexLe (mkOfLe_le (by decide) le_rfl)) =
      V.fixedRow hR (SimplexCategory.const ⦋0⦌ ⦋N⦌ j) (SimplexCategory.mkOfLe i j hij)
        (isBelow_vertexLe (mkOfLe_le hij le_rfl)) := by
    refine (V.fixedRow_comap hR _ hR₁ e hμ _ _ _).symm.trans (V.fixedRow_congr hR ?_ ?_ _ _)
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))
  have hfix : V.fixedHomAt hR₁ k₀ k₁ 0 1 (by decide) hc hd hc' hd' ≫ eqToHom h =
      eqToHom eD ≫ V.fixedHomAt hR h₀ h₁ i j hij ha hb ha' hb' := by
    rw [he eD, he h]
    unfold fixedHomAt fixedSideCell
    exact (HoPoint.eqToHom_comp_pathCell hrow _ _ _ _ _ _).symm
  have gen : ∀ {x : a ⟶ o} {s t u v : a ⟶ b} (σ : x ⟶ s ≫ fj) (α : s ⟶ t) (p : t = u) (q : s = v)
      (β : v ⟶ u), α ≫ eqToHom p = eqToHom q ≫ β →
      (σ ≫ α ▷ fj) ≫ eqToHom (congrArg (· ≫ fj) p) =
        (σ ≫ eqToHom (congrArg (· ≫ fj) q)) ≫ β ▷ fj := by
    intro x s t u v σ α p q β hβ
    subst p q
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hβ ⊢
    rw [hβ]
  exact (gen _ _ h eD _ hfix).trans (congrArg (· ≫ _) hcell)

/-- **The part on an edge, moved along a fixed path, sees only that edge.** -/
theorem surfaceHomAt_fixedHomAt_congr {C : RectangleData F ⦋N⦌} {R' : RectangleMaps Y Δ[1] ⦋N⦌}
    {μ' : (⦋0⦌ ⟶ ⦋N⦌) → levelPoint (stepSpace Y) 0} (hR' : R'.HasVertices μ')
    (h₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 0 ≫ R.map f g h =
        SSet.const (V.rectValue D (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (h₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 1 ≫ R.map f g h =
        SSet.const (V.rectValue D' (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (k₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 0 ≫ R'.map f g h =
        SSet.const (V.rectValue C (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (k₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 1 ≫ R'.map f g h =
        SSet.const (V.rectValue D' (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    {i j : Fin (N + 1)} (hij : i ≤ j)
    (hD : D.comap (SimplexCategory.mkOfLe i j hij) = C.comap (SimplexCategory.mkOfLe i j hij))
    (e : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋1⦌) (g : b' ⟶ ⦋1⦌) (h : IsBelow f g),
      R.map (f ≫ SimplexCategory.mkOfLe i j hij) (g ≫ SimplexCategory.mkOfLe i j hij)
          (h.postcomp _) =
        R'.map (f ≫ SimplexCategory.mkOfLe i j hij) (g ≫ SimplexCategory.mkOfLe i j hij)
          (h.postcomp _))
    (hμ : ∀ l : ⦋0⦌ ⟶ ⦋1⦌, μ (l ≫ SimplexCategory.mkOfLe i j hij) =
      μ' (l ≫ SimplexCategory.mkOfLe i j hij))
    {a b o : MarkedBicat hW} {fi : a ⟶ o} {fj : b ⟶ o} (ha : V.circleObj D i = a)
    (hb : V.circleObj D j = b) (ha₁ : V.circleObj D' i = a) (hb₁ : V.circleObj D' j = b)
    (ho : V.lastObj D = o) (hi : fi.edge = (V.circleArr (hW := hW) D i i le_rfl).edge)
    (hj : fj.edge = (V.circleArr (hW := hW) D j j le_rfl).edge) (hc : V.circleObj C i = a)
    (hd : V.circleObj C j = b) (ho' : V.lastObj C = o)
    (hi' : fi.edge = (V.circleArr (hW := hW) C i i le_rfl).edge)
    (hj' : fj.edge = (V.circleArr (hW := hW) C j j le_rfl).edge) :
    V.surfaceHomAt D i j hij ha hb ho hi hj ≫
        V.fixedHomAt hR h₀ h₁ i j hij ha hb ha₁ hb₁ ▷ fj =
      V.surfaceHomAt C i j hij hc hd ho' hi' hj' ≫
        V.fixedHomAt hR' k₀ k₁ i j hij hc hd ha₁ hb₁ ▷ fj := by
  let φ := SimplexCategory.mkOfLe i j hij
  let R₁ := R.comap φ
  obtain ⟨h, hcell⟩ := V.surfaceHomAt_fixedHomAt_comap hR (hR.comap φ) h₀ h₁
    (R₁ := R₁) (D₁ := D.comap φ) (D₁' := D'.comap φ)
    (fun f g h => h₀ _ _ (h.postcomp φ)) (fun f g h => h₁ _ _ (h.postcomp φ)) hij rfl rfl
    (fun _ _ _ => rfl) (fun _ => rfl) ha hb ha₁ hb₁ ho hi hj
    ((V.circleObj_comap D φ 0).trans ha) ((V.circleObj_comap D φ 1).trans hb)
    ((V.circleObj_comap D' φ 0).trans ha₁) ((V.circleObj_comap D' φ 1).trans hb₁)
    ((V.lastObj_comap D φ).trans ho) (hi.trans (V.edge_circleArr_comap D φ 0 0 le_rfl).symm)
    (hj.trans (V.edge_circleArr_comap D φ 1 1 le_rfl).symm)
  obtain ⟨h', hcell'⟩ := V.surfaceHomAt_fixedHomAt_comap hR' (hR.comap φ) k₀ k₁
    (R₁ := R₁) (D₁ := D.comap φ) (D₁' := D'.comap φ)
    (fun f g h => h₀ _ _ (h.postcomp φ)) (fun f g h => h₁ _ _ (h.postcomp φ)) hij hD.symm rfl
    (fun f g h => (e f g h).symm) (fun l => (hμ l).symm) hc hd ha₁ hb₁ ho' hi' hj'
    ((V.circleObj_comap D φ 0).trans ha) ((V.circleObj_comap D φ 1).trans hb)
    ((V.circleObj_comap D' φ 0).trans ha₁) ((V.circleObj_comap D' φ 1).trans hb₁)
    ((V.lastObj_comap D φ).trans ho) (hi.trans (V.edge_circleArr_comap D φ 0 0 le_rfl).symm)
    (hj.trans (V.edge_circleArr_comap D φ 1 1 le_rfl).symm)
  exact hcell.symm.trans hcell'

end FusionFieldTheory.CosliceTwo.SquareValues
