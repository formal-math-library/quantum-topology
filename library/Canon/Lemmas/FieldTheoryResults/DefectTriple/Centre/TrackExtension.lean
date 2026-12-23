/-
Extension along coCartesian tracks from a part into which they reach back.
-/
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.Descent.EdgeModels
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.TransportInvertible

/-!
# Extension along tracks

Let a homotopy of `W` run from a map through a part `W₀` to the identity and keep `W₀`.  A map
on `W₀` that is coCartesian along the tracks extends to `W` by pushing forward along them, and
the extension sends an edge to a coCartesian edge as soon as the given map does so at the start
of the edge (Lurie, *Higher topos theory*, 4.3.2.15, for a reflective part).

## Main results

* `FieldTheoryResults.DefectTriple.exists_extension_along_tracks`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.LocalizationExistence (pairEdge homMk_square)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {D : Type u} [Category.{0} D] {V W W₀ : SSet.{u}} {q : V ⟶ nerve D}

/-- **Extension along tracks.** -/
theorem exists_extension_along_tracks (hq : IsCoCartesianFibration q) (u : W ⟶ nerve D)
    (i : W₀ ⟶ W) [Mono i] (r : W ⟶ W₀) (H : W ⊗ Δ[1] ⟶ W) (H₀ : W₀ ⊗ Δ[1] ⟶ W₀)
    (h₀ : ι₀ ≫ H = r ≫ i) (h₁ : ι₁ ≫ H = 𝟙 W) (hH : H₀ ≫ i = i ▷ Δ[1] ≫ H)
    (g : W₀ ⟶ V) (hg : g ≫ q = i ≫ u)
    (hgc : ∀ k : W₀ _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H₀ ≫ g))) :
    ∃ a : W ⟶ V, a ≫ q = u ∧ i ≫ a = g ∧
      ∀ w : W _⦋1⦌, IsCoCartesianEdge q ((r ≫ g).app _ w) → IsCoCartesianEdge q (a.app _ w) := by
  have := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hr : ι₀ ≫ H₀ = i ≫ r := by
    rw [← cancel_mono i, Category.assoc, hH, ι₀_comp_assoc, h₀, Category.assoc]
  have hr₁ : ι₁ ≫ H₀ = 𝟙 W₀ := by
    rw [← cancel_mono i, Category.assoc, hH, ι₁_comp_assoc, h₁, Category.comp_id,
      Category.id_comp]
  obtain ⟨G, hGq, hGi, hG₀, hGc⟩ := hq.exists_coCartesian_homotopy_of_mono i (r ≫ g) (H ≫ u)
    (H₀ ≫ g) (by rw [← Category.assoc, h₀, Category.assoc, Category.assoc, hg])
    (by rw [Category.assoc, hg, ← Category.assoc, hH, Category.assoc])
    (by rw [← Category.assoc, hr, Category.assoc]) hgc
  refine ⟨ι₁ ≫ G, ?_, ?_, fun w hw => ?_⟩
  · rw [Category.assoc, hGq, ← Category.assoc, h₁, Category.id_comp]
  · rw [← ι₁_comp_assoc, hGi, ← Category.assoc, hr₁, Category.id_comp]
  · let e := Edge.mk' w
    let a : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
        (stdSimplex.obj₀Equiv.symm 1) :=
      Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
        (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)
    let F₀ := (pairEdge e (Edge.id (stdSimplex.obj₀Equiv.symm 0))).map G
    let F₁ := (pairEdge (Edge.id (W.δ 0 w)) a).map G
    let F₂ := (pairEdge (Edge.id (W.δ 1 w)) a).map G
    let F₃ := (pairEdge e (Edge.id (stdSimplex.obj₀Equiv.symm 1))).map G
    have hend : ∀ j : Fin 2,
        G.app (op ⦋1⦌) (w, (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm j)) =
        (lift (𝟙 W) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ G).app (op ⦋1⦌) w := fun j =>
      congrArg (fun a => G.app (op ⦋1⦌) (w, a)) (const_app_one (A := W) _ w).symm
    have hc : ∀ v, IsCoCartesianEdge q ((pairEdge (Edge.id v) a).map G).edge := fun v =>
      (congrArg (IsCoCartesianEdge q) (component_eq_app_σ G v)).mp (hGc v)
    have h₀' : IsCoCartesianEdge q F₀.edge :=
      (congrArg (IsCoCartesianEdge q) ((hend 0).trans
        (congrArg (fun φ => φ.app (op ⦋1⦌) w) hG₀))).mpr hw
    obtain ⟨g', hg'⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk F₀.toTruncated ≫ HomotopyCategory.homMk F₁.toTruncated)
    have h₃ : IsCoCartesianEdge q F₃.edge :=
      isCoCartesianEdge_of_comp_left hq.1 (e := F₂) (r := F₃) (k := g')
        ((homMk_square G e a).symm.trans hg'.symm) (hc _)
        (IsCoCartesianEdge.comp_of_homMk_eq hq.1 hg'.symm h₀' (hc _))
    exact (congrArg (IsCoCartesianEdge q) (hend 1)).mp h₃

end FieldTheoryResults.DefectTriple

end
