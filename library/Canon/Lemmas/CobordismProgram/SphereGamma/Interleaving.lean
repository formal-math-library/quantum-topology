import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# Ladders of simplicial sets that are interleaved up to homotopy

A map of sequences of Kan complexes induces a weak homotopy equivalence of colimits when it has,
from each stage, a map to the next stage of the source which is an inverse up to homotopies that
the map carries into each other. This is how a stable inverse, defined only after one suspension,
gives an equivalence of infinite loop spaces.

The map of colimits is factored as an anodyne extension followed by a Kan fibration, and a lifting
problem of the fibration against a boundary is moved, by covering homotopies, first into the
source and then one stage up, where the inverse solves it.

## Main results

* `CobordismProgram.SphereGamma.kanComplex_pt`: a colimit of a sequence of Kan complexes is Kan.
* `CobordismProgram.SphereGamma.isWeakEquivalence_of_interleaving`: the criterion.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra HigherCat

open scoped SSet.modelCategoryQuillen

universe u

namespace CobordismProgram.SphereGamma

section

variable {A : ℕ ⥤ SSet.{u}}

/-- A map from a finite simplicial set to a colimit of a sequence factors through a stage. -/
theorem exists_stage {c : Cocone A} (hc : IsColimit c) {K : SSet.{u}} [K.Finite] (x : K ⟶ c.pt) :
    ∃ (n : ℕ) (y : K ⟶ A.obj n), y ≫ c.ι.app n = x := by
  have := Cardinal.fact_isRegular_aleph0.{u}
  have : IsCardinalFiltered ℕ Cardinal.aleph0.{u} := by
    rw [isCardinalFiltered_aleph0_iff]; infer_instance
  exact IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{u} hc x

/-- Two maps from a finite simplicial set to a stage of a sequence which agree in the colimit
agree at a later stage. -/
theorem exists_stage_eq {c : Cocone A} (hc : IsColimit c) {K : SSet.{u}} [K.Finite] {n : ℕ}
    (x y : K ⟶ A.obj n) (h : x ≫ c.ι.app n = y ≫ c.ι.app n) :
    ∃ (m : ℕ) (hm : n ≤ m), x ≫ A.map (homOfLE hm) = y ≫ A.map (homOfLE hm) := by
  have := Cardinal.fact_isRegular_aleph0.{u}
  have : IsCardinalFiltered ℕ Cardinal.aleph0.{u} := by
    rw [isCardinalFiltered_aleph0_iff]; infer_instance
  obtain ⟨m, a, b, hab⟩ := IsCardinalPresentable.exists_eq_of_isColimit Cardinal.aleph0.{u} hc x y h
  exact ⟨m, leOfHom a, by rwa [Subsingleton.elim b a] at hab⟩

/-- A colimit of a sequence of Kan complexes is a Kan complex. -/
theorem kanComplex_pt {c : Cocone A} (hc : IsColimit c) [∀ n, SSet.KanComplex (A.obj n)] :
    SSet.KanComplex c.pt := by
  refine (HomotopicalAlgebra.isFibrant_iff _).2 ⟨?_⟩
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro _ _ _ hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {σ₀ _} _ => ?_⟩
  obtain ⟨m, σ, rfl⟩ := exists_stage hc σ₀
  obtain ⟨τ, hτ⟩ := SSet.KanComplex.hornFilling σ
  exact ⟨⟨{
    l := τ ≫ c.ι.app m
    fac_left := by rw [reassoc_of% hτ]
    fac_right := terminalIsTerminal.hom_ext _ _ }⟩⟩

end

variable {A B : ℕ ⥤ SSet.{0}}
variable (f : A ⟶ B) {cA : Cocone A} {cB : Cocone B}

/-- A map of sequences of Kan complexes induces a weak homotopy equivalence of the colimits when
for every stage `n` there are a map `s : B n ⟶ A (n + 1)` and homotopies from the transition maps
to `f ≫ s` and to `s ≫ f` which `f` carries into each other. -/
theorem isWeakEquivalence_of_interleaving (hA : IsColimit cA) (hB : IsColimit cB)
    [∀ n, SSet.KanComplex (A.obj n)] [∀ n, SSet.KanComplex (B.obj n)] (g : cA.pt ⟶ cB.pt)
    (hg : ∀ n, cA.ι.app n ≫ g = f.app n ≫ cB.ι.app n)
    (s : ∀ n, B.obj n ⟶ A.obj (n + 1))
    (H : ∀ n, A.obj n ⊗ Δ[1] ⟶ A.obj (n + 1)) (M : ∀ n, B.obj n ⊗ Δ[1] ⟶ B.obj (n + 1))
    (hH₀ : ∀ n, SSet.ι₀ ≫ H n = A.map (homOfLE n.le_succ))
    (hH₁ : ∀ n, SSet.ι₁ ≫ H n = f.app n ≫ s n)
    (hM₀ : ∀ n, SSet.ι₀ ≫ M n = B.map (homOfLE n.le_succ))
    (hM₁ : ∀ n, SSet.ι₁ ≫ M n = s n ≫ f.app (n + 1))
    (hcomp : ∀ n, f.app n ▷ Δ[1] ≫ M n = H n ≫ f.app (n + 1)) :
    IsWeakEquivalence g := by
  have := kanComplex_pt hA
  have := kanComplex_pt hB
  obtain ⟨Z, i, p, fac, hi, hp⟩ := exists_anodyne_fibration g
  have := kanComplex_of_fibration p
  have hiw := IsWeakEquivalence.of_anodyneExtensions hi
  -- a retraction of the anodyne extension, with a homotopy from the identity
  obtain ⟨r, hr, hr'⟩ := hiw.exists_homotopyInverse
  obtain ⟨D⟩ := nonempty_homotopy_of_mk_eq hr'.symm
  rw [← fac]
  refine hiw.comp (isWeakEquivalence_of_rlp_monomorphisms ?_)
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨l⟩
  refine ⟨fun {σ τ} w => ?_⟩
  -- move the boundary into the source
  obtain ⟨T, -, hT, hT₀⟩ := exists_lift_cylinder_of_mono ∂Δ[l].ι
    (p := terminal.from cB.pt) (terminal.from _) (σ ▷ Δ[1] ≫ D.h ≫ p) 0 τ
    (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _)
    (w.w.symm.trans (Eq.symm (by
      change SSet.ι₀ ≫ _ = _
      rw [SSet.ι₀_comp_assoc, reassoc_of% D.h₀])))
  have hτ₁ : ∂Δ[l].ι ≫ SSet.ι₁ ≫ T = σ ≫ r ≫ g := by
    rw [← SSet.ι₁_comp_assoc, hT, SSet.ι₁_comp_assoc, reassoc_of% D.h₁, fac]
  obtain ⟨a, σ', hσ'⟩ := exists_stage hA (σ ≫ r)
  obtain ⟨b, τ', hτ'⟩ := exists_stage hB (SSet.ι₁ ≫ T)
  let σ₁ := σ' ≫ A.map (homOfLE (le_max_left a b))
  let τ₁ := τ' ≫ B.map (homOfLE (le_max_right a b))
  obtain ⟨n, hn, heq⟩ := exists_stage_eq hB (σ₁ ≫ f.app _) (∂Δ[l].ι ≫ τ₁) (by
    simp only [σ₁, τ₁, Category.assoc, cB.w, ← hg]
    rw [hτ', hτ₁, reassoc_of% (cA.w (homOfLE (le_max_left a b))), reassoc_of% hσ'])
  let σ₂ := σ₁ ≫ A.map (homOfLE hn)
  let τ₂ := τ₁ ≫ B.map (homOfLE hn)
  have hσ₂ : σ₂ ≫ cA.ι.app n = σ ≫ r := by simp [σ₂, σ₁, cA.w, hσ']
  have hτ₂ : τ₂ ≫ cB.ι.app n = SSet.ι₁ ≫ T := by simp [τ₂, τ₁, cB.w, hτ']
  have h₂ : σ₂ ≫ f.app n = ∂Δ[l].ι ≫ τ₂ := by
    simpa [σ₂, τ₂, f.naturality] using heq
  -- one stage up the inverse solves the problem; the homotopies are undone by covering
  obtain ⟨G₁, hG₁, hG₁', -⟩ := exists_lift_cylinder_of_mono ∂Δ[l].ι (p := p)
    (τ₂ ▷ _ ≫ M n ≫ cB.ι.app (n + 1)) (σ₂ ▷ _ ≫ H n ≫ cA.ι.app (n + 1) ≫ i) 1
    (τ₂ ≫ s n ≫ cA.ι.app (n + 1) ≫ i)
    (by
      rw [← comp_whiskerRight_assoc ∂Δ[l].ι τ₂, ← h₂, comp_whiskerRight_assoc σ₂,
        reassoc_of% hcomp n]
      simp only [Category.assoc, fac, hg])
    (by
      change _ = SSet.ι₁ ≫ _
      rw [SSet.ι₁_comp_assoc, reassoc_of% hM₁ n]
      simp only [Category.assoc, fac, hg])
    (by
      change _ = SSet.ι₁ ≫ _
      rw [SSet.ι₁_comp_assoc, reassoc_of% hH₁ n, reassoc_of% h₂])
  have hL₁ : ∂Δ[l].ι ≫ SSet.ι₀ ≫ G₁ = σ ≫ r ≫ i := by
    rw [← SSet.ι₀_comp_assoc, hG₁', SSet.ι₀_comp_assoc, reassoc_of% hH₀ n,
      reassoc_of% (cA.w (homOfLE n.le_succ)), reassoc_of% hσ₂]
  have hL₁' : (SSet.ι₀ ≫ G₁) ≫ p = SSet.ι₁ ≫ T := by
    rw [Category.assoc, hG₁, SSet.ι₀_comp_assoc, reassoc_of% hM₀ n, cB.w, hτ₂]
  obtain ⟨G₂, hG₂, hG₂', -⟩ := exists_lift_cylinder_of_mono ∂Δ[l].ι (p := p)
    T (σ ▷ _ ≫ D.h) 1 (SSet.ι₀ ≫ G₁) (by rw [hT, Category.assoc]) hL₁'
    (by
      change _ = SSet.ι₁ ≫ _
      rw [hL₁, SSet.ι₁_comp_assoc, D.h₁])
  refine CommSq.HasLift.mk' ⟨SSet.ι₀ ≫ G₂, ?_, ?_⟩
  · rw [← SSet.ι₀_comp_assoc, hG₂', SSet.ι₀_comp_assoc, D.h₀, Category.comp_id]
  · rw [Category.assoc, hG₂]
    exact hT₀

end CobordismProgram.SphereGamma
