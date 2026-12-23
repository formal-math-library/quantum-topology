import Canon.Bordism.Higher.Postcompose
import Canon.CobordismProgram.DomainWall
import Canon.CobordismSingularities.Test.Proofs.LinearMove

/-!
# Linear motions of bordisms with a domain wall

A family of linear injections of `ℝ^∞`, smooth in the parameters on every finite number of
coordinates, moves the points and vectors of structured bordisms; when it keeps the first
coordinate it moves bordisms with a domain wall.

## Main definitions

* `CobordismSingularities.Walls.IsSeqMotion f`: a family of linear injections.
* `CobordismSingularities.Walls.motionWall`: a moved tuple with a domain wall.

## Main results

* `CobordismSingularities.Walls.exists_motionTuple`: moved tuples are tuples.
-/

open CategoryTheory Simplicial Opposite Bundle Set Function HigherBord CobordismProgram
  CobordismProgram.Fold
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Walls

open Test

variable {r n d l l' m : ℕ} {k : Fin d → ℕ}

/-- The family `f` moves every `ℝ^r` into some `ℝ^R` by linear injections, smooth and bounded in
the parameter. -/
def IsSeqMotion (f : ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ) : Prop :=
  ∀ r : ℕ, ∃ (R : ℕ) (A : (Fin (l + 1) → ℝ) → (Fin r → ℝ) →L[ℝ] Fin R → ℝ) (B : ℝ),
    ContDiff ℝ ∞ A ∧ (∀ s, Injective (A s)) ∧ (∀ s, ‖A s‖ ≤ B) ∧
      ∀ (s : ExtSimplex l) (v : Fin r → ℝ), f s (extendZero r v) = extendZero R (A s.1 v)

section Tuples

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **A tuple of disjoint structured bordisms moved by a family of linear injections.** -/
theorem exists_motionTuple {f : ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ} (hf : IsSeqMotion f)
    (q : StableStrTuple F E n d m k l) :
    ∃ q' : StableStrTuple F E n d m k l, q'.1.1 = q.1.1 ∧
      ∀ β, q'.1.2 β = seqMove f '' q.1.2 β := by
  obtain ⟨⟨r, hσ⟩, hdisj⟩ := q.2
  choose σ hI hG using hσ
  obtain ⟨R, A, B, hA, hinj, hB, hfA⟩ := hf r
  choose τ hτI hτG using fun β => exists_strSimplex_linearMove hA hinj hB hfA (σ β)
  refine ⟨⟨(q.1.1, fun β => seqMove f '' q.1.2 β), ⟨R, fun β => ⟨τ β, (hτI β).trans (hI β),
    (hτG β).trans (by rw [hG β])⟩⟩, fun β β' hne => ?_⟩, rfl, fun _ => rfl⟩
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨z', hz', rfl⟩, heq⟩
  obtain ⟨x, -, hx⟩ : z.1.1 ∈ Total.toInf '' (σ β).M := by
    rw [← (σ β).image_graphInf]
    exact ⟨z, (hG β).symm ▸ hz, rfl⟩
  obtain ⟨x', -, hx'⟩ : z'.1.1 ∈ Total.toInf '' (σ β').M := by
    rw [← (σ β').image_graphInf]
    exact ⟨z', (hG β').symm ▸ hz', rfl⟩
  refine Set.disjoint_left.1 (hdisj hne) ⟨z, hz, rfl⟩ ⟨z', hz', ?_⟩
  have h2 : z'.1.1.2 = z.1.1.2 := (congrArg (fun y : TotalInf d l => y.2) heq :)
  have h1 : f z'.1.1.2.2 z'.1.1.1 = f z.1.1.2.2 z.1.1.1 :=
    (congrArg (fun y : TotalInf d l => y.1) heq :)
  rw [h2, ← hx, ← hx'] at h1
  show z'.1.1 = z.1.1
  refine Prod.ext ?_ h2
  rw [← hx, ← hx']
  change f x.toInf.2.2 (extendZero r x'.1) = f x.toInf.2.2 (extendZero r x.1) at h1
  rw [hfA, hfA] at h1
  exact congrArg (extendZero r) (hinj _ (extendZero_injective R h1))

end Tuples

/-! ### Motions that keep the first coordinate -/

/-- A transverse graph stays transverse under a motion that keeps the hyperplane. -/
theorem isTransverse_seqMove {f : ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ}
    (hf0 : ∀ s v, f s v 0 = v 0 ∨ f s v 0 = -(v 0)) {I : ∀ i : Fin d, IntSimplex (k i) l}
    {G : Set (FrGraph n d l)} (h : GraphInf.IsTransverse I G) :
    GraphInf.IsTransverse I (seqMove f '' G) := by
  have hzero : ∀ s (v : ℕ → ℝ), f s v 0 = 0 ↔ v 0 = 0 := fun s v =>
    (hf0 s v).elim (fun e => by rw [e]) fun e => by rw [e, neg_eq_zero]
  have hpt : ∀ u u' : FrGraph n d l, u'.1.1 = u.1.1 →
      (seqMove f u').1.1 = (seqMove f u).1.1 := fun u u' h => by
    simp only [seqMove, h]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ h0
    obtain ⟨u', hu', hp, hv⟩ := h.1 u hu ((hzero _ _).1 h0)
    exact ⟨_, ⟨u', hu', rfl⟩, hpt u u' hp, fun e => hv ((hzero _ _).1 e)⟩
  · rintro i j _ ⟨u, hu, rfl⟩ h0 h1 h2
    obtain ⟨u', hu', hp, hv, hz⟩ := h.2 i j u hu ((hzero _ _).1 h0) h1 h2
    exact ⟨_, ⟨u', hu', rfl⟩, hpt u u' hp, fun e => hv ((hzero _ _).1 e), hz⟩

/-- A tuple with a domain wall moved by a motion that keeps the first coordinate. -/
def motionWall {f : ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ} (hf : IsSeqMotion f)
    (hf0 : ∀ s v, f s v 0 = v 0) (p : StableWallTuple n d m k l) : StableWallTuple n d m k l :=
  ⟨⟨(p.1.1.1, fun β => seqMove f '' p.1.1.2 β), by
      obtain ⟨q', hI, hG⟩ := exists_motionTuple hf p.1
      rw [← hI, ← funext hG]
      exact q'.2⟩,
    fun β => ⟨isTransverse_seqMove (fun s v => Or.inl (hf0 s v)) (p.2 β).1, by
      rintro _ ⟨u, hu, rfl⟩ h0
      exact ((p.2 β).2 u hu ((hf0 _ _).symm.trans h0)).trans
        (congrArg SignType.sign (hf0 _ _).symm)⟩⟩

end CobordismSingularities.Walls
