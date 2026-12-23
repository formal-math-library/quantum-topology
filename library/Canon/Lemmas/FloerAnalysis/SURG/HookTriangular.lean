/-
A triangular chain map from a class of a labelled complex onto a hook of a full knot complex.
-/
import Canon.Lemmas.FloerAnalysis.ALG.LevelPieces
import Canon.Lemmas.FloerAnalysis.ALG.Staircase
import Canon.Lemmas.FloerAnalysis.HS.Triangular

/-!
# A class of a large surgery and a hook

The hook of `s` of a full knot complex on the generators `G` has exactly one basis element over
each generator `g`, the one with `i = min 0 (s - A g)`.  Let the class `l` of a labelled complex
correspond to `G` by a bijection `e`, and let `Ψ` be a chain map from the class to the hook whose
entries at the corresponding basis elements are one and whose other entries follow a relation
without cycles.  Then `Ψ` is an isomorphism of complexes, so the class has the homology of the
hook.

## Main results

* `FloerAnalysis.Surgery.nonempty_classHomology_equiv_hook`: the isomorphism of homology.
* `FloerAnalysis.Surgery.finrank_classHomology_eq_regionRank`: the dimensions agree.
-/

namespace FloerAnalysis.Surgery

open HeegaardFloer KnotFloer Finsupp Module

variable {G X L : Type*} [Finite G] {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)}
  {A : G → ℤ} {s : ℤ} {lab : X → L} {l : L} {δ : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
  (e : {x : X // lab x ∈ ({l} : Set L)} ≃ G)
  (Ψ : ({x : X // lab x ∈ ({l} : Set L)} →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2))
  (hook : ∀ x q, Ψ (single x 1) q ≠ 0 → max q.2 (q.2 + A q.1 - s) = 0)
  (diag : ∀ x, Ψ (single x 1) (e x, min 0 (s - A (e x))) = 1)
  {R : {x : X // lab x ∈ ({l} : Set L)} → {x : X // lab x ∈ ({l} : Set L)} → Prop}
  (offDiag : ∀ x y, x ≠ y → Ψ (single x 1) (e y, min 0 (s - A (e y))) ≠ 0 → R x y)
  (acyclic : ∀ x, ¬ Relation.TransGen R x x)
  (chain : ∀ x q, max q.2 (q.2 + A q.1 - s) = 0 →
    D (Ψ (single x 1)) q = Ψ (levelComponent lab lab {l} δ (single x 1)) q)

include hook diag offDiag acyclic chain in
/-- **A triangular chain map onto a hook is an isomorphism**: the class has the homology of the
hook. -/
theorem nonempty_classHomology_equiv_hook :
    Nonempty (differentialHomology (levelComponent lab lab {l} δ) ≃ₗ[ZMod 2]
      differentialHomology (projection D {q : G × ℤ | max q.2 (q.2 + A q.1 - s) = 0}
        {q : G × ℤ | max q.2 (q.2 + A q.1 - s) = 0})) := by
  classical
  have : Finite {x : X // lab x ∈ ({l} : Set L)} := Finite.of_equiv G e.symm
  let H : Set (G × ℤ) := {q | max q.2 (q.2 + A q.1 - s) = 0}
  let pos : G ≃ H :=
    { toFun := fun g => ⟨(g, min 0 (s - A g)), by
        show max (min 0 (s - A g)) (min 0 (s - A g) + A g - s) = 0
        omega⟩
      invFun := fun q => (q : G × ℤ).1
      left_inv := fun g => rfl
      right_inv := fun q => Subtype.ext (Prod.ext rfl (by
        have h : max (q : G × ℤ).2 ((q : G × ℤ).2 + A (q : G × ℤ).1 - s) = 0 := q.2
        show min 0 (s - A (q : G × ℤ).1) = (q : G × ℤ).2
        omega)) }
  let Φ : ({x : X // lab x ∈ ({l} : Set L)} →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2) :=
    lsubtypeDomain H ∘ₗ Ψ
  have hbij : Function.Bijective Φ := HS.bijective_of_acyclic (e.trans pos) Φ diag fun x h =>
    acyclic x (Relation.TransGen.mono (fun a b hab => offDiag a b hab.1 hab.2) _ _ h)
  have hval : ∀ x, mapDomain Subtype.val (Φ (single x 1)) = Ψ (single x 1) := fun x => by
    refine Finsupp.ext fun q => ?_
    by_cases hq : q ∈ H
    · exact mapDomain_apply Subtype.val_injective _ ⟨q, hq⟩
    · rw [mapDomain_of_notMem_range _ _ (fun ⟨y, hy⟩ => hq (hy ▸ y.2))]
      by_contra hne
      exact hq (hook x q (Ne.symm hne))
  refine ⟨homologyEquivOfEquiv (LinearEquiv.ofBijective Φ hbij)
    (Counts.ext_entries fun x q => ?_)⟩
  show Φ (levelComponent lab lab {l} δ (single x 1)) q =
    D (mapDomain Subtype.val (Φ (single x 1))) q
  rw [hval x, chain x q q.2]
  rfl

include hook diag offDiag acyclic chain in
/-- The class has as many dimensions of homology as the hook. -/
theorem finrank_classHomology_eq_regionRank :
    finrank (ZMod 2) (differentialHomology (levelComponent lab lab {l} δ)) =
      regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} :=
  (nonempty_classHomology_equiv_hook e Ψ hook diag offDiag acyclic chain).elim fun f =>
    f.finrank_eq

end FloerAnalysis.Surgery
