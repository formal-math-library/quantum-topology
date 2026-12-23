/-
The Duskin nerve is a quasicategory.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Horn
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.HornTwo
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# The Duskin nerve is a quasicategory

* `ComparisonTheorems.TCPresentation.quasicategory_duskinNerve`: inner horns of the Duskin nerve of a
  bicategory have fillers.  So every map from it to the nerve of a category is an inner fibration.
-/

open CategoryTheory Simplicial SSet Bicategory Opposite Published2.DuskinNerve stdSimplex

universe u v w w'

namespace ComparisonTheorems.TCPresentation

variable {B : Type v} [Bicategory.{w, w'} B]

/-- A map to the Duskin nerve extends if its diagram does. -/
theorem exists_hom_of_exists_extension {K L : SSet.{max v w w'}} (i : K ⟶ L)
    (σ : K ⟶ duskinNerve B) (h : ∃ D : Diagram L B, D.comap i = Diagram.homEquiv.symm σ) :
    ∃ τ : L ⟶ duskinNerve B, i ≫ τ = σ := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D.toHom, ?_⟩
  rw [← toHom_comap, hD]
  exact Diagram.homEquiv.apply_symm_apply σ

section Two

variable {q : Fin 3}

/-- An edge of a horn of dimension two that misses a vertex other than that of the horn. -/
def hornEdge₂ {i j : Fin 3} (h : i ≤ j) (hq : ∃ a, a ≠ q ∧ a ≠ i ∧ a ≠ j) :
    Edge (hornPt.{u} (q := q) i) (hornPt j) :=
  .mk (⟨(stdEdge h).edge, (mem_horn_iff_notMem_range _ _).2 (by
    obtain ⟨a, ha, hi, hj⟩ := hq
    refine ⟨a, ha, ?_⟩
    rintro ⟨b, hb⟩
    fin_cases b
    · exact hi hb.symm
    · exact hj hb.symm)⟩ : (Horn₂.{u} q) _⦋1⦌) (Subtype.ext (stdEdge h).src_eq)
    (Subtype.ext (stdEdge h).tgt_eq)

/-- There is at most one edge between two vertices of a horn of dimension two. -/
theorem hornEdge₂_ext {i j : Fin 3} (e e' : Edge (hornPt.{u} (q := q) i) (hornPt j)) : e = e' :=
  Edge.ext (Subtype.ext ((stdEdge_edge (e.map (Λ[2, q]).ι)).symm.trans
    (stdEdge_edge (e'.map (Λ[2, q]).ι))))

/-- The edges of a horn of dimension two miss a vertex other than that of the horn. -/
theorem exists_ne_of_edge {i j : Fin 3} (e : Edge (hornPt.{u} (q := q) i) (hornPt j)) :
    ∃ a, a ≠ q ∧ a ≠ i ∧ a ≠ j := by
  obtain ⟨a, ha, h⟩ := (mem_horn_iff_notMem_range _ _).1 e.edge.2
  have he := stdEdge_edge (e.map (Λ[2, q]).ι)
  refine ⟨a, ha, fun hi => h ⟨0, ?_⟩, fun hj => h ⟨1, ?_⟩⟩
  · exact (congrArg (fun s : Δ[2] _⦋1⦌ => s 0) he).symm.trans hi.symm
  · exact (congrArg (fun s : Δ[2] _⦋1⦌ => s 1) he).symm.trans hj.symm

/-- The inner vertex of a triangle. -/
theorem eq_one_of_inner : ∀ {i : Fin 3}, 0 < i → i < 2 → i = 1 := by decide

/-- A diagram on an inner horn of dimension two extends. -/
theorem exists_extension_innerHorn_two (V : Diagram (Horn₂.{u} 1) B) :
    ∃ D : Diagram (Δ[2] : SSet.{u}) B, D.comap (Λ[2, 1]).ι = V :=
  ⟨_, comap_two V (Iso.refl (V.map (hornEdge₂ (by decide) ⟨2, by decide⟩) ≫
    V.map (hornEdge₂ (by decide) ⟨0, by decide⟩)))
    (fun e => congrArg V.map (hornEdge₂_ext e _)) (fun e => congrArg V.map (hornEdge₂_ext e _))
    fun e => by
      obtain ⟨a, h₁, h₀, h₂⟩ := exists_ne_of_edge e
      omega⟩

end Two

/-- The Duskin nerve of a bicategory is a quasicategory. -/
instance quasicategory_duskinNerve : Quasicategory (duskinNerve B) where
  hornFilling' n i σ h₀ hn := by
    suffices h : ∃ D : Diagram (Δ[n + 2] : SSet.{max v w w'}) B,
        D.comap (Λ[n + 2, i]).ι = Diagram.homEquiv.symm σ by
      obtain ⟨τ, hτ⟩ := exists_hom_of_exists_extension _ σ h
      exact ⟨τ, hτ.symm⟩
    match n with
    | 0 =>
      obtain rfl := eq_one_of_inner h₀ hn
      exact exists_extension_innerHorn_two _
    | 1 => exact exists_extension_innerHorn_three _ h₀ hn
    | 2 => exact exists_extension_innerHorn_four h₀ hn _
    | n + 3 => exact exists_extension_horn_of_five_le (by omega) i _

end ComparisonTheorems.TCPresentation
