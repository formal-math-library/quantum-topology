/-
Moves and free stabilisations of diagrams with numbered pairs of basepoints.
-/
import Canon.Lemmas.FloerAnalysis.BP.FreeStabilisation
import Canon.Lemmas.FloerAnalysis.LINK.MoveChain
import Canon.Lemmas.FloerAnalysis.Stab.StabilisationAt
import Mathlib.Logic.Relation

/-!
# Moves of diagrams with numbered pairs of basepoints

The moves of pointed diagrams keep the numbers of the pairs of basepoints.  A free stabilisation
at the further point of a pair splits the pair: the old number keeps the old basepoint with the
new further point next to it, and the last number is the pair in the new lower circle.  A chain of
these steps changes the numbering only at its end, and the component of every pair is known.

## Main definitions

* `FloerAnalysis.Link.LinkPointed.Matches`: a map matches the numbered pairs.
* `FloerAnalysis.Link.LinkPointed.IsMove`: moves which keep the numbers.
* `FloerAnalysis.Link.LinkPointed.IsFreeStep`: free stabilisations at a further point.
* `FloerAnalysis.Link.IsLinkStep`, `FloerAnalysis.Link.LeadsTo`: steps and chains.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

namespace LinkPointed

variable {k : ℕ}

/-- The map `f` matches the numbered pairs of `P` with those of `Q`. -/
def Matches (P Q : LinkPointed k) (f : P.D.Surface → Q.D.Surface) : Prop :=
  ∀ i, f (P.w i) = Q.w i ∧ f (P.z i) = Q.z i

/-- An orientation preserving diffeomorphism of diagrams matches the numbered pairs. -/
def AreDiffeomorphic (P Q : LinkPointed k) : Prop :=
  ∃ e : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.D.Surface,
    P.D.IsPointedDiffeomorphism Q.D e ∧ P.Matches Q e

/-- The two families move by isotopies off the numbered pairs. -/
def IsIsotopic (P Q : LinkPointed k) : Prop :=
  ∃ e : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface, P.Matches Q e ∧
    IsSmoothCircleIsotopy (range Q.D.w ∪ range Q.z) (fun i => e ∘ P.D.lower i) Q.D.lower ∧
    IsSmoothCircleIsotopy (range Q.D.w ∪ range Q.z) (fun i => e ∘ P.D.upper i) Q.D.upper

/-- One family changes by a handleslide off the numbered pairs, the other stays. -/
def IsHandleslide (P Q : LinkPointed k) : Prop :=
  ∃ e : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface, P.Matches Q e ∧
    ((range (fun i => range (e ∘ P.D.lower i)) = range (range ∘ Q.D.lower) ∧
        IsSmoothHandleslide (range Q.D.w ∪ range Q.z) (fun i => e ∘ P.D.upper i) Q.D.upper) ∨
      (range (fun i => range (e ∘ P.D.upper i)) = range (range ∘ Q.D.upper) ∧
        IsSmoothHandleslide (range Q.D.w ∪ range Q.z) (fun i => e ∘ P.D.lower i) Q.D.lower))

/-- The diagram `Q` is a stabilisation of `P` which keeps the numbers of the pairs. -/
def IsStabilisation (P Q : LinkPointed k) : Prop :=
  ∃ (p : P.D.Surface) (a b : Fin Q.D.d) (c : Q.D.Surface)
    (f : OpenPartialHomeomorph P.D.Surface Q.D.Surface),
    p ∉ (⋃ i, range (P.D.lower i)) ∪ (⋃ j, range (P.D.upper j)) ∪ range P.D.w ∪ range P.z ∧
    range (Q.D.lower a) ∩ range (Q.D.upper b) = {c} ∧
    f.source = {p}ᶜ ∧ f.target = (range (Q.D.lower a) ∪ range (Q.D.upper b))ᶜ ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target ∧
    IsOrientationPreservingOn f f.source ∧
    range (range ∘ Q.D.lower) =
      insert (range (Q.D.lower a)) (range fun i => range (f ∘ P.D.lower i)) ∧
    range (range ∘ Q.D.upper) =
      insert (range (Q.D.upper b)) (range fun i => range (f ∘ P.D.upper i)) ∧
    P.Matches Q f

/-- A move which keeps the numbers of the pairs. -/
def IsMove (P Q : LinkPointed k) : Prop :=
  P.AreDiffeomorphic Q ∨ P.IsIsotopic Q ∨ P.IsHandleslide Q ∨ P.IsStabilisation Q ∨
    Q.IsStabilisation P

/-- `Q` is the free stabilisation of `P` in a small disc `ψ` at the further point of the pair `i`,
up to a diffeomorphism: the pair `i` gets the further point `ψ 1`, and the last pair is
`ψ 0`, `ψ (-1)`. -/
def IsFreeStep (P : LinkPointed k) (i : Fin k) (Q : LinkPointed (k + 1)) : Prop :=
  ∃ (ψ : ℂ → P.D.Surface) (O : Set ℂ) (h : BP.IsFreeDisc P.D (range P.z) (P.z i) ψ O)
    (e : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.D.Surface),
    h.stabilised.IsPointedDiffeomorphism Q.D e ∧
      (∀ j, e (P.w j) = Q.w j.castSucc) ∧ e (ψ 0) = Q.w (Fin.last k) ∧
      (∀ j, j ≠ i → e (P.z j) = Q.z j.castSucc) ∧ e (ψ 1) = Q.z i.castSucc ∧
      e (ψ (-1)) = Q.z (Fin.last k)

variable {P Q : LinkPointed k}

/-- A matching map carries the basepoints to the basepoints. -/
theorem Matches.image_range_w {f : P.D.Surface → Q.D.Surface} (h : P.Matches Q f) :
    f '' range P.D.w = range Q.D.w := by
  rw [← P.range_w, ← Q.range_w, ← range_comp]
  exact congrArg range (funext fun i => (h i).1)

/-- A matching map carries the further points to the further points. -/
theorem Matches.image_range_z {f : P.D.Surface → Q.D.Surface} (h : P.Matches Q f) :
    f '' range P.z = range Q.z := by
  rw [← range_comp]
  exact congrArg range (funext fun i => (h i).2)

/-- A move which keeps the numbers is a move of pointed diagrams. -/
theorem IsMove.isMove (h : P.IsMove Q) : P.D.IsMove (range P.z) Q.D (range Q.z) := by
  rcases h with ⟨e, he, hm⟩ | ⟨e, hm, hl, hu⟩ | ⟨e, hm, hs⟩ | h | h
  · exact .inl ⟨e, he, hm.image_range_z⟩
  · exact .inr (.inl ⟨e, hm.image_range_w, hm.image_range_z, hl, hu⟩)
  · exact .inr (.inr (.inl ⟨e, hm.image_range_w, hm.image_range_z, hs⟩))
  · obtain ⟨p, a, b, c, f, h1, h2, h3, h4, h5, h6, h7, h8, h9, hm⟩ := h
    exact .inr (.inr (.inr (.inl ⟨p, a, b, c, f, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      hm.image_range_w, hm.image_range_z⟩)))
  · obtain ⟨p, a, b, c, f, h1, h2, h3, h4, h5, h6, h7, h8, h9, hm⟩ := h
    exact .inr (.inr (.inr (.inr ⟨p, a, b, c, f, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      hm.image_range_w, hm.image_range_z⟩)))

end LinkPointed

/-- Numbered diagrams together with the components of their pairs. -/
abbrev OnComponents (r : ℕ) : Type 1 := Σ k, LinkPointed k × (Fin k → Fin r)

/-- A move, or a free stabilisation whose new pair is on the component of the split one. -/
inductive IsLinkStep {r : ℕ} : OnComponents r → OnComponents r → Prop
  /-- A move keeps the components. -/
  | move {k : ℕ} {P Q : LinkPointed k} {comp : Fin k → Fin r} :
      P.IsMove Q → IsLinkStep ⟨k, P, comp⟩ ⟨k, Q, comp⟩
  /-- The new pair is on the component of the pair that is split. -/
  | free {k : ℕ} {P : LinkPointed k} {i : Fin k} {Q : LinkPointed (k + 1)}
      {comp : Fin k → Fin r} :
      P.IsFreeStep i Q → IsLinkStep ⟨k, P, comp⟩ ⟨k + 1, Q, Fin.snoc comp (comp i)⟩

/-- A chain of moves and free stabilisations. -/
abbrev LeadsTo {r : ℕ} : OnComponents r → OnComponents r → Prop :=
  Relation.ReflTransGen IsLinkStep

end FloerAnalysis.Link

end
