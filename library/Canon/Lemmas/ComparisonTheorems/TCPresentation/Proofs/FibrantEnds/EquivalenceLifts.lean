import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.Starts
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.CoreFibre
import Canon.Lemmas.InfinityCat.CoCartesianOfComposite
import Canon.Lemmas.InfinityCat.CoreHomotopy

/-!
# Lifts of equivalences along an inner fibration

Equivalences lift along an inner fibration of infinity-categories if they lift after maps which
are trivial fibrations of the cores.

## Main results

* `ComparisonTheorems.TCPresentation.liftsEquivalences_of_start`
-/

universe w v u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (fst snd lift)
open Checks.MoritaMapping
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace ComparisonTheorems.TCPresentation

/-- Equivalences with the same ends are homotopic if they agree after a map. -/
def DeterminesEquivalences {B B' : SSet.{u}} (t : B ⟶ B') : Prop :=
  ∀ e e' : B _⦋1⦌, IsEquivalenceEdge_o (Edge.mk' e) → IsEquivalenceEdge_o (Edge.mk' e') →
    B.δ 1 e = B.δ 1 e' → B.δ 0 e = B.δ 0 e' → t.app _ e = t.app _ e' →
      ∃ τ : B _⦋2⦌, B.δ 2 τ = e ∧ B.δ 0 τ = B.σ 0 (B.δ 0 e) ∧ B.δ 1 τ = e'

/-- An equivalence is an edge of the core. -/
theorem mem_core_of_isEquivalenceEdge {X : SSet.{u}} [Quasicategory X] {e : X _⦋1⦌}
    (he : IsEquivalenceEdge_o (Edge.mk' e)) : e ∈ (core X).obj (op ⦋1⦌) :=
  range_le_core_of_stdSimplex_one (yonedaEquiv.symm e) ((congrArg X.IsInvertibleEdge
    (Equiv.apply_symm_apply _ e).symm).mp ((isInvertibleEdge_iff_edge (Edge.mk' e)).1
      ((isInvertibleEdge_iff_isEquivalenceEdge _).2 he))) _ ⟨_, yonedaEquiv_symm_app_id e⟩

/-- A map that is a trivial fibration of the cores determines equivalences up to homotopy. -/
theorem determinesEquivalences_of_rlp {B B' : SSet.{u}} [Quasicategory B] {t : B ⟶ B'}
    (ht : (MorphismProperty.monomorphisms SSet.{u}).rlp (coreMap t)) :
    DeterminesEquivalences t := by
  intro e e' he he' h₁ h₀ h
  let x : (core B : SSet.{u}) _⦋0⦌ := ⟨B.δ 1 e, vertex_mem_core _ _⟩
  let y : (core B : SSet.{u}) _⦋0⦌ := ⟨B.δ 0 e, vertex_mem_core _ _⟩
  let a : Edge x y := Edge.mk ⟨e, mem_core_of_isEquivalenceEdge he⟩ rfl rfl
  let a' : Edge x y := Edge.mk ⟨e', mem_core_of_isEquivalenceEdge he'⟩ (Subtype.ext h₁.symm)
    (Subtype.ext h₀.symm)
  have ha : a.map (coreMap t) = a'.map (coreMap t) := Edge.ext (Subtype.ext h)
  obtain ⟨τ⟩ := exists_compStruct_of_rlp ht (e₀₁ := a) (e₁₂ := Edge.id y) (e₀₂ := a') (by
    rw [← ha, Edge.map_id]
    exact Edge.CompStruct.compId _)
  exact ⟨τ.simplex.1, congrArg Subtype.val τ.d₂, congrArg Subtype.val τ.d₀,
    congrArg Subtype.val τ.d₁⟩

/-- Equivalences lift along an inner fibration if they do after maps that are trivial fibrations of
the cores. -/
theorem liftsEquivalences_of_start {S S' B B' : SSet.{u}} [Quasicategory S] [Quasicategory S']
    [Quasicategory B] {F : S ⟶ B} [InnerFibration F] {F' : S' ⟶ B'} {s : S ⟶ S'} {t : B ⟶ B'}
    (w : s ≫ F' = F ≫ t) (hs : (MorphismProperty.monomorphisms SSet.{u}).rlp (coreMap s))
    (ht : DeterminesEquivalences t) (hF : LiftsEquivalences F')
    (hv : ∀ (b : B _⦋0⦌) (x' : S' _⦋0⦌), F'.app _ x' = t.app _ b →
      ∃ x : S _⦋0⦌, s.app _ x = x' ∧ F.app _ x = b) : LiftsEquivalences F := by
  have hw : ∀ {m} (x : S.obj m), F'.app m (s.app m x) = t.app m (F.app m x) := fun {m} x =>
    congrArg (fun g : S ⟶ B' => g.app m x) w
  intro x e hx he
  obtain ⟨y, hy₁, hy, hy'⟩ := hF (s.app _ x) (t.app _ e)
    ((δ_naturality_apply t _ _).symm.trans ((congrArg _ hx).trans (hw x).symm))
    (isEquivalenceEdge_mk'_app he t)
  obtain ⟨x', hx', hx''⟩ := hv (B.δ 0 e) (S'.δ 0 y) (by
    rw [δ_naturality_apply, hy, δ_naturality_apply])
  let a : (core S : SSet.{u}) _⦋0⦌ := ⟨x, vertex_mem_core _ _⟩
  let a' : (core S : SSet.{u}) _⦋0⦌ := ⟨x', vertex_mem_core _ _⟩
  obtain ⟨g, hg⟩ := exists_edge_of_rlp hs (x := a) (y := a')
    (Edge.mk ⟨y, mem_core_of_isEquivalenceEdge hy'⟩ (Subtype.ext hy₁) (Subtype.ext hx'.symm))
  have hg₁ : S.δ 1 g.edge.1 = x := congrArg Subtype.val g.src_eq
  have hg₀ : S.δ 0 g.edge.1 = x' := congrArg Subtype.val g.tgt_eq
  have hge : IsEquivalenceEdge_o (Edge.mk' g.edge.1) :=
    (isInvertibleEdge_iff_isEquivalenceEdge _).1 ((isInvertibleEdge_iff_edge _).2
      (isInvertibleEdge_app_core (𝟙 S) g.edge))
  have hFx' : B.δ 0 (F.app _ g.edge.1) = B.δ 0 e := by
    rw [← δ_naturality_apply, hg₀, hx'']
  obtain ⟨τ, h₂, h₀, h₁⟩ := ht (F.app _ g.edge.1) e (isEquivalenceEdge_mk'_app hge F) he
    (by rw [← δ_naturality_apply, hg₁, hx]) hFx'
    ((hw _).symm.trans ((congrArg (F'.app _) (congrArg Subtype.val hg)).trans hy))
  let z : Fin 3 → S _⦋1⦌ := ![S.σ 0 x', S.σ 0 x', g.edge.1]
  obtain ⟨σ, hσ, hστ⟩ := exists_simplex_of_innerFibration F (m := 0) 1 (by simp)
    (by simp [Fin.lt_def]) z (fun i j hij hi hj => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hj
      · exact hg₀.trans (S.δ_comp_σ_succ_apply (i := 0) x').symm
      · exact absurd rfl hi
      · exact absurd rfl hi) τ fun j hj => by
      fin_cases j
      · exact h₀.trans ((congrArg (B.σ 0) (hFx'.trans hx''.symm)).trans
          (σ_naturality_apply F _ _).symm)
      · exact absurd rfl hj
      · exact h₂
  have hσ₂ : S.δ 2 σ = g.edge.1 := hσ 2 (by decide)
  have hσ₀ : S.δ 0 σ = S.σ 0 x' := hσ 0 (by decide)
  refine ⟨S.δ 1 σ, ?_, ?_, ?_⟩
  · rw [← hg₁, ← hσ₂]
    exact (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl σ).symm
  · rw [δ_naturality_apply, hστ, h₁]
  · refine (Canon.isEquivalenceEdge_triangle σ ?_).1 ?_
    · rw [hσ₀]
      exact isEquivalenceEdge_σ _
    · rw [hσ₂]
      exact hge

end ComparisonTheorems.TCPresentation
