/-
Pairs of bordisms from a bordism with an open and closed division of its points.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Simplices
import Canon.Lemmas.Bordism.Higher.LabelPart
import Canon.Lemmas.HigherCat.GammaMonoid

/-!
# Bordisms divided into pairs

A continuous two-valued map on the points of a structured bordism divides it into the two parts
of its values.  They form a pair whose fold is the bordism.  The division commutes with colours
and with the structure maps, as it only looks at the points.

## Main results

* `HigherBord.StrSimplex.exists_sidePart`: the part of a value.
* `HigherBord.StableStrTuple.exists_split`: **the pair of the two parts.**
-/

open CategoryTheory Opposite Bundle FusionFieldTheory HigherCat

noncomputable section

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {r n d l : ℕ} {k : Fin d → ℕ}

/-- The part of a structured simplex where a continuous map of its points to a discrete space has
a given value. -/
theorem StrSimplex.exists_sidePart (σ : StrSimplex F E r n d k l) {J : Type} [TopologicalSpace J]
    [DiscreteTopology J] (c : TotalInf d l → J)
    (hc : ContinuousOn c (GraphInf.support F E σ.graphInf)) (b : J) :
    ∃ τ : StrSimplex F E r n d k l,
      τ.I = σ.I ∧ τ.graphInf = σ.graphInf ∩ {z | c z.1.1 = b} := by
  obtain ⟨σ', hI', hG'⟩ := σ.exists_colour c hc
  obtain ⟨ρ, hρI, hρG⟩ := σ'.exists_labelPart (U := ColourBase.snd ⁻¹' {b})
    ((isClopen_discrete {b}).preimage ColourBase.snd.continuous)
  obtain ⟨τ, hτI, hτG⟩ := ρ.exists_forgetColour
  refine ⟨τ, hτI.trans (hρI.trans hI'), ?_⟩
  rw [hτG, hρG, hG']
  ext z
  constructor
  · rintro ⟨_, ⟨⟨w, hw, rfl⟩, hb⟩, rfl⟩
    exact ⟨hw, hb⟩
  · rintro ⟨hz, hb⟩
    exact ⟨_, ⟨⟨z, hz, rfl⟩, hb⟩, rfl⟩

namespace StableStrTuple

/-- **A divided bordism is the fold of the pair of its parts.** -/
theorem exists_split (p : StableStrTuple F E n d 1 k l) (c : TotalInf d l → Bool)
    (hc : ContinuousOn c (GraphInf.support F E (p.1.2 0))) :
    ∃ q : StableStrTuple F E n d 2 k l, q.1.1 = p.1.1 ∧
      q.1.2 0 = p.1.2 0 ∩ {z | c z.1.1 = true} ∧ q.1.2 1 = p.1.2 0 ∩ {z | c z.1.1 = false} ∧
      q.gamma SegalGamma.fold.hom.toFun = p := by
  let G : Fin 2 → Set (GraphInf F E d l) :=
    ![p.1.2 0 ∩ {z | c z.1.1 = true}, p.1.2 0 ∩ {z | c z.1.1 = false}]
  obtain ⟨⟨r, hr⟩, -⟩ := p.2
  obtain ⟨σ, hI, hG⟩ := hr 0
  have hpart : ∀ β, ∃ τ : StrSimplex F E r n d k l, τ.I = p.1.1 ∧ τ.graphInf = G β := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · obtain ⟨τ, hτI, hτG⟩ := σ.exists_sidePart c (hG ▸ hc) true
      exact ⟨τ, hτI.trans hI, hτG.trans (hG ▸ rfl)⟩
    · obtain ⟨τ, hτI, hτG⟩ := σ.exists_sidePart c (hG ▸ hc) false
      exact ⟨τ, hτI.trans hI, hτG.trans (hG ▸ rfl)⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun β => GraphInf.support F E (G β)) := by
    intro β β' h
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz'⟩
    have he : c z'.1.1 = c z.1.1 := congrArg c hzz'
    fin_cases β <;> fin_cases β' <;> first
      | exact h rfl
      | exact Bool.noConfusion (hz'.2.symm.trans (he.trans hz.2))
  refine ⟨⟨(p.1.1, G), ⟨r, hpart⟩, hdisj⟩, rfl, rfl, rfl, ?_⟩
  refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
  obtain rfl : j = 0 := Subsingleton.elim j 0
  ext z
  cases h : c z.1.1 <;>
    simp [StableStrTuple.gamma, SegalGamma.fold, Fin.exists_fin_two, G, h]

end StableStrTuple

end HigherBord
