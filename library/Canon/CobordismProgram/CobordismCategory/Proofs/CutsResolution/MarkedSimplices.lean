import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplex
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.SmallSimplices

/-!
# Simplices with chains of marks

Let the simplices of a simplicial set be pulled back along affine maps of topological simplices,
as the smooth families over extended simplices are, and let marks from a semilattice be valid on
some of them: the valid simplices of a mark form a subcomplex closed under these pullbacks and
the marks valid on one simplex are closed under meets.  If near each parameter of each simplex
some mark is valid, then forgetting the marks is a weak equivalence from the simplices with chains
of valid marks to all simplices.

With the regular values of the height of a long manifold as marks, this says that the long
manifolds with ordered cuts model all long manifolds.

## Main definitions

* `CobordismProgram.markedSimplices F`: the simplices with chains of marks valid on them.
* `CobordismProgram.forgetMarks F`: forgetting the marks.

## Main results

* `CobordismProgram.isWeakEquivalence_forgetMarks`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set
open CartesianMonoidalCategory (snd)
open Canon (TopologicalSimplex)

universe u

namespace CobordismProgram

variable {Z : SSet.{0}} {M : Type} [SemilatticeInf M] (F : M → Z.Subcomplex)

/-- The valid simplices at a vertex of the nerve of the marks. -/
abbrev markAtVertex : (nerve M) _⦋0⦌ → Z.Subcomplex := fun t ↦ F (t.obj 0)

/-- The simplices with chains of marks all valid on them: in degree `n` an `n`-simplex together
with `n + 1` ordered marks. -/
abbrev markedSimplices : SSet.{0} :=
  (SSet.mappingSimplex (markAtVertex F) : SSet.{0})

/-- Forgetting the marks. -/
noncomputable def forgetMarks : markedSimplices F ⟶ Z :=
  (SSet.mappingSimplex (markAtVertex F)).ι ≫ snd _ _

/-- The marks valid on a simplex form an ordered set with a contractible nerve. -/
theorem isWeakEquivalence_terminalFrom_indexPart {n : ℕ} (σ : Z _⦋n⦌) {a₀ : M}
    (h₀ : σ ∈ (F a₀).obj (op ⦋n⦌))
    (hinf : ∀ a b, σ ∈ (F a).obj (op ⦋n⦌) → σ ∈ (F b).obj (op ⦋n⦌) →
      σ ∈ (F (a ⊓ b)).obj (op ⦋n⦌)) :
    Canon.IsWeakEquivalence
      (terminal.from (SSet.indexPart (markAtVertex F) σ : SSet.{0})) := by
  let Q : ObjectProperty M := fun a ↦ σ ∈ (F a).obj (op ⦋n⦌)
  have hc : Canon.IsWeakEquivalence (terminal.from (nerve Q.FullSubcategory)) :=
    Canon.isWeakEquivalence_terminalFrom_nerve_of_subsingleton
      (fun a ↦ ⟨a.1 ⊓ a₀, hinf _ _ a.2 h₀⟩) ⟨a₀, h₀⟩
      (fun X Y ↦ ⟨fun f g ↦ ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩)
      (fun a ↦ ⟨ObjectProperty.homMk (homOfLE inf_le_left)⟩)
      (fun a ↦ ⟨ObjectProperty.homMk (homOfLE inf_le_right)⟩)
      fun {a b} f ↦ ⟨ObjectProperty.homMk (homOfLE (inf_le_inf_right a₀ f.hom.le))⟩
  let v : (SSet.indexPart (markAtVertex F) σ : SSet.{0}) ⟶ nerve Q.FullSubcategory :=
    { app := fun L ↦ ↾fun c ↦ Q.lift c.1 c.2
      naturality := fun _ _ _ ↦ rfl }
  have : IsIso v := ⟨⟨{ app := fun L ↦ ↾fun c ↦ ⟨c ⋙ Q.ι, fun i ↦ (c.obj i).property⟩
                        naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
  have := (Canon.IsWeakEquivalence.of_isIso v).comp hc
  rwa [terminal.comp_from] at this

/-- **Simplices with chains of marks model all simplices** when the marks valid on a simplex are
closed under meets and near each parameter of each simplex some mark is valid. -/
theorem isWeakEquivalence_forgetMarks (P : Canon.AffinePullback Z)
    (hF : ∀ a {m n : ℕ} (x : Fin (m + 1) → TopologicalSimplex n) (σ : Z _⦋n⦌),
      σ ∈ (F a).obj (op ⦋n⦌) → P.pull x σ ∈ (F a).obj (op ⦋m⦌))
    (hinf : ∀ {n : ℕ} (σ : Z _⦋n⦌) a b, σ ∈ (F a).obj (op ⦋n⦌) → σ ∈ (F b).obj (op ⦋n⦌) →
      σ ∈ (F (a ⊓ b)).obj (op ⦋n⦌))
    (hcover : ∀ {n : ℕ} (σ : Z _⦋n⦌) (z : TopologicalSimplex n),
      ∃ (a : M) (O : Set (TopologicalSimplex n)), IsOpen O ∧ z ∈ O ∧
        ∀ {m : ℕ} (x : Fin (m + 1) → TopologicalSimplex n),
          range (TopologicalSimplex.affinePoint x) ⊆ O → P.pull x σ ∈ (F a).obj (op ⦋m⦌)) :
    Canon.IsWeakEquivalence (forgetMarks F) := by
  let A : Z.Subcomplex :=
    { obj := fun L ↦ {σ | ∃ a, σ ∈ (F a).obj L}
      map := fun φ σ ⟨a, ha⟩ ↦ ⟨a, (F a).map φ ha⟩ }
  have hA : ∀ t, markAtVertex F t ≤ A := fun t L σ hσ ↦ ⟨_, hσ⟩
  have h₁ : Canon.IsWeakEquivalence (SSet.mappingSimplex.toUnion (markAtVertex F) A hA) :=
    SSet.mappingSimplex.isWeakEquivalence_toUnion _ A hA fun {n} σ ⟨_, h₀⟩ ↦
      isWeakEquivalence_terminalFrom_indexPart F σ h₀ (hinf σ)
  have h₂ : Canon.IsWeakEquivalence A.ι := by
    refine P.isWeakEquivalence_of_local (fun x σ ⟨a, ha⟩ ↦ ⟨a, hF a x σ ha⟩) fun n σ ↦ ?_
    choose a O hO hz hsmall using hcover σ
    obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hO
      fun z _ ↦ mem_iUnion.2 ⟨z, hz z⟩
    refine ⟨δ, hδ, fun m x hx ↦ ?_⟩
    obtain ⟨i, hi⟩ := hball (x 0) trivial
    refine ⟨a i, hsmall i x ?_⟩
    rintro _ ⟨z, rfl⟩
    refine hi ?_
    rw [Metric.mem_ball, Subtype.dist_eq]
    exact (convex_ball (x 0).1 δ).sum_mem (fun k _ ↦ z.2.1 k) z.2.2 fun k _ ↦
      Metric.mem_ball.2 (hx k 0)
  have e : SSet.mappingSimplex.toUnion (markAtVertex F) A hA ≫ A.ι = forgetMarks F := by
    rw [SSet.mappingSimplex.toUnion]
    exact Subfunctor.lift_ι _ _
  exact e ▸ h₁.comp h₂

end CobordismProgram
