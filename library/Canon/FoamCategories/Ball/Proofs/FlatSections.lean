/-
Khovanov–Rozansky homology of a linked ball as flat sections over charts.
-/
import Canon.FoamCategories.Ball.Proofs
import Canon.Lemmas.FloerLinks.Ball.Comparison
import Canon.Lemmas.FloerLinks.Ball.GenericChart

/-!
# Flat sections over charts in general position

The homology of a link in a 3-ball is made of the flat sections over the charts of the ball in which
the link has a regular projection.  For the complement of a point in the boundary of a linked ball
these are the flat sections over all charts, whatever the point left out.

## Main definitions and results

* `FoamCat.genericCharts X p`: the charts off `p` in which the link has a regular projection.
* `FoamCat.flatSections N k A`: the flat sections over a set of charts.
* `FoamCat.existsUnique_extend_flatSections`: flat sections over the charts in general position
  extend uniquely to all charts.
-/

open FloerLinks.Ball Set
open scoped Manifold

noncomputable section

namespace FoamCat

variable {X : BallLink}

/-- The charts off the point `p` in which the link has a regular vertical projection: the space
`M(B, L)` of the 3-ball `B` that is the boundary less `p`. -/
def genericCharts (X : BallLink) (p : X.space) : Set (LinkChart X) :=
  {c | c.point = p ∧ ∃ P : Diagram.PlaneDiagram X.numComponents, P.IsProjectionOf c.link}

/-- The flat sections over a set of charts: the families of classes of the links seen that the
isotopies of the link along paths of charts carry into one another. -/
def flatSections (N : ℕ) (k : Type) [CommRing k] (A : Set (LinkChart X)) :
    Submodule k (∀ c : A, LinkKhR N k c.1.link) where
  carrier := {s | ∀ (c c' : A) (g : LinkKhR N k c.1.link →ₗ[k] LinkKhR N k c'.1.link),
    IsComparison c.1 c'.1 g → g (s c) = s c'}
  add_mem' hs ht c c' g hg := by
    rw [Pi.add_apply, map_add, hs c c' g hg, ht c c' g hg]
    rfl
  zero_mem' _ _ g _ := map_zero g
  smul_mem' a s hs c c' g hg := by
    rw [Pi.smul_apply, map_smul, hs c c' g hg]
    rfl

/-- Comparisons along paths are those of isomorphisms with one space. -/
theorem exists_equiv_forall_isComparison_iff {N : ℕ} (hN : 2 ≤ N) (k : Type) [Field k] [CharZero k]
    (X : BallLink) : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V)
      (Ψ : ∀ c : LinkChart X, V ≃ₗ[k] LinkKhR N k c.link),
      ∀ (c c' : LinkChart X) (g : LinkKhR N k c.link →ₗ[k] LinkKhR N k c'.link),
        IsComparison c c' g ↔ g = (Ψ c').toLinearMap.comp (Ψ c).symm.toLinearMap := by
  obtain ⟨-, -, ⟨d, hd⟩, F, Ψ, -, -, hΨ, -⟩ := exists_functor_ballCat_proved hN k
  refine ⟨_, _, _, Ψ X, fun c c' g => ⟨?_, ?_⟩⟩
  · rintro ⟨q, χ, φ, S, hχ, hφ, hS, hg⟩
    obtain ⟨f, hf⟩ := ((hd _ _ c.link c'.link).2.2 S).1
    exact ((hf g).1 hg).trans ((hf _).1 ((((hΨ X c c').2 q χ hχ).2 φ hφ).2 S hS)).symm
  · rintro rfl
    obtain ⟨q, χ, hχ⟩ := (hΨ X c c').1
    obtain ⟨⟨φ, hφ⟩, h⟩ := (hΨ X c c').2 q χ hχ
    obtain ⟨⟨S, hS⟩, h⟩ := h φ hφ
    exact ⟨q, χ, φ, S, hχ, hφ, hS, h S hS⟩

/-- **Flat sections over charts in general position.**  Let `p` be a boundary point of a linked ball
off its link.  There are charts off `p` in which the link has a regular projection, every flat
section over them is the restriction of exactly one flat section over all charts, and evaluation of
these at any chart is a bijection onto the homology of the link seen. -/
theorem existsUnique_extend_flatSections {N : ℕ} (hN : 2 ≤ N) (k : Type) [Field k] [CharZero k]
    {p : X.space} (hp : p ∈ (𝓡∂ 4).boundary X.space) (hoff : p ∉ X.link.carrier) :
    (genericCharts X p).Nonempty ∧
      (∀ s ∈ flatSections N k (genericCharts X p), ∃! t : ∀ c : LinkChart X, LinkKhR N k c.link,
        (fun c : (univ : Set (LinkChart X)) => t c) ∈ flatSections N k univ ∧
          ∀ c : genericCharts X p, t c = s c) ∧
      ∀ c : LinkChart X, Function.Bijective
        fun t : flatSections N k (univ : Set (LinkChart X)) => t.1 ⟨c, trivial⟩ := by
  obtain ⟨V, _, _, Ψ, hΨ⟩ := exists_equiv_forall_isComparison_iff hN k X
  have hmem : ∀ (A : Set (LinkChart X)) (s : ∀ c : A, LinkKhR N k c.1.link),
      s ∈ flatSections N k A ↔ ∀ c c' : A, Ψ c' ((Ψ c).symm (s c)) = s c' := fun A s =>
    ⟨fun h c c' => h c c' _ ((hΨ _ _ _).2 rfl), fun h c c' g hg => by
      rw [(hΨ _ _ g).1 hg]
      exact h c c'⟩
  obtain ⟨c₀, P, h₀, hP⟩ := exists_linkChart_isProjectionOf hp hoff
  have hc₀ : c₀ ∈ genericCharts X p := ⟨h₀, P, hP⟩
  refine ⟨⟨c₀, hc₀⟩, fun s hs => ⟨fun c => Ψ c ((Ψ c₀).symm (s ⟨c₀, hc₀⟩)), ⟨?_, fun c => ?_⟩,
    fun t ht => funext fun c => ?_⟩, fun c => ⟨fun t t' h => ?_, fun x => ?_⟩⟩
  · exact (hmem _ _).2 fun c c' => by simp
  · exact (hmem _ _).1 hs ⟨c₀, hc₀⟩ c
  · rw [← ht.2 ⟨c₀, hc₀⟩]
    exact ((hmem _ _).1 ht.1 ⟨c₀, trivial⟩ ⟨c, trivial⟩).symm
  · refine Subtype.ext (funext fun c' => ?_)
    rw [← (hmem _ _).1 t.2 ⟨c, trivial⟩ c', ← (hmem _ _).1 t'.2 ⟨c, trivial⟩ c']
    exact congrArg (fun y => Ψ c' ((Ψ c).symm y)) h
  · exact ⟨⟨fun c' => Ψ c' ((Ψ c).symm x), (hmem _ _).2 fun c c' => by simp⟩, by simp⟩

end FoamCat

end
