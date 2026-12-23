import Canon.Lemmas.Checks.CobordismProgram.Morphisms

/-!
# The morphisms of the cobordism category are the families of manifolds with collars

Galatius, Madsen, Tillmann and Weiss let a family of morphisms consist of two functions `a₀ ≤ a₁`
of the parameter, equal on an open set, and of a family of manifolds between them with collars
outside.  Over an extended simplex each such family belongs to exactly one morphism of the cobordism
category of the library, and every morphism to a family.  The families with `a₀ < a₁` belong to the
bordisms.

## Main results

* `Checks.existsUnique_cobHom_iff`
* `Checks.existsUnique_bordism_iff`
-/

open CobordismProgram CobordismProgram.LongManifold HigherBord

namespace Checks

variable {X F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace F E)] {d l : ℕ} {A B : CobObj F E d l}

/-- **The morphisms are the source's families of manifolds with collars**: the numbers of `A` are at
most those of `B` and equal on an open set of parameters, and `G` is a family of manifolds with
collars of width `ε`, if and only if `G` has these collars and is the family of exactly one
morphism. -/
theorem existsUnique_cobHom_iff {ε : ExtSimplex l → ℝ} (hε : Continuous ε) (hpos : ∀ s, 0 < ε s)
    {G : Set (GraphInf F E 1 l)} :
    ((∀ s, A.time s ≤ B.time s) ∧ IsOpen {s | A.time s = B.time s} ∧ IsCollaredFamily A B ε G) ↔
      ∃! f : CobHom A B, G = longGraph f ∩ {z | z.1.1.2 ∈ wideSlab A B ε} ∧
        IsCollaredFamily A B ε G := by
  constructor
  · rintro ⟨hle, hopen, hG⟩
    obtain ⟨f, hf, huniq⟩ := existsUnique_hom hle hopen hε hpos hG
    exact ⟨f, ⟨hf, hG⟩, fun f' h => huniq f' h.1⟩
  · rintro ⟨f, ⟨-, hG⟩, -⟩
    obtain ⟨hle, hopen, -⟩ := exists_isCollaredFamily f
    exact ⟨hle, hopen, hG⟩

/-- **The bordisms are the families of manifolds with collars between increasing numbers**: the
numbers of `A` are below those of `B`, and `G` is a family of manifolds with collars of width `ε`,
if and only if `G` has these collars and is the family of exactly one bordism. -/
theorem existsUnique_bordism_iff {ε : ExtSimplex l → ℝ} (hε : Continuous ε) (hpos : ∀ s, 0 < ε s)
    {G : Set (GraphInf F E 1 l)} :
    ((∀ s, A.time s < B.time s) ∧ IsCollaredFamily A B ε G) ↔
      ∃! W : Bordism A B, G = longGraph (.bordism W : A ⟶ B) ∩ {z | z.1.1.2 ∈ wideSlab A B ε} ∧
        IsCollaredFamily A B ε G := by
  constructor
  · rintro ⟨hlt, hG⟩
    have hopen : IsOpen {s | A.time s = B.time s} := by simp [(hlt _).ne]
    obtain ⟨f, hf, huniq⟩ := existsUnique_hom (fun s => (hlt s).le) hopen hε hpos hG
    obtain ⟨W, rfl⟩ := CobHom.exists_bordism_of_time_ne f fun h =>
      (hlt (ExtSimplex.vertex 0)).ne (congrFun h _)
    exact ⟨W, ⟨hf, hG⟩, fun W' h => CobHom.bordism.inj (huniq (.bordism W') h.1)⟩
  · rintro ⟨W, ⟨-, hG⟩, -⟩
    exact ⟨W.time_lt, hG⟩

end Checks
