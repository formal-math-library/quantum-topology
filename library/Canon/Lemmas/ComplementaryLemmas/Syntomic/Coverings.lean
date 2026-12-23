import Canon.Lemmas.ComplementaryLemmas.Syntomic.Morphism
import Canon.Lemmas.ComplementaryLemmas.Syntomic.Sheafification
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Coverings of the small syntomic-étale site

A sieve covers an object of the small syntomic-étale site if and only if each point lies in the
image of a syntomic-étale member of the sieve.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace ComplementaryLemmas.Syntomic

variable {X : Scheme.{u}} {p : ℕ}

/-- **The covering sieves** of the small syntomic-étale site. -/
theorem mem_synEtTopology_iff {U : X.SynEt p} {S : Sieve U} : S ∈ X.synEtTopology p U ↔
    ∀ u : U.left, ∃ (V : X.SynEt p) (g : V ⟶ U), S g ∧ SyntomicEtale p g.left ∧
      u ∈ Set.range g.left := by
  refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · induction hS with
    | of U R hR =>
      intro u
      obtain ⟨ι, V, g, rfl⟩ := R.exists_eq_ofArrows
      rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows,
        Scheme.ofArrows_mem_precoverage_iff] at hR
      obtain ⟨i, hi⟩ := hR.1 u
      exact ⟨V i, g i, Sieve.le_generate _ _ _ ⟨i⟩, hR.2 i, hi⟩
    | top U =>
      exact fun u ↦ ⟨U, 𝟙 U, trivial, syntomicEtale_of_isOpenImmersion (𝟙 U.left) p, u, rfl⟩
    | pullback U S _ W f ih =>
      intro w
      obtain ⟨V, g, hg, hgp, v, hv⟩ := ih (f.left w)
      have hb : SyntomicEtale p (pullback.snd g.left f.left) :=
        syntomicEtale_of_isPullback (IsPullback.of_hasPullback g.left f.left) p
      have hW : SyntomicEtale p W.hom := W.prop
      let P : X.SynEt p := MorphismProperty.Over.mk ⊤ (pullback.snd g.left f.left ≫ W.hom)
        (syntomicEtale_comp _ _ p)
      let b : P ⟶ W := MorphismProperty.Over.homMk (pullback.snd g.left f.left) rfl trivial
      let a : P ⟶ V := MorphismProperty.Over.homMk (pullback.fst g.left f.left) (by
        have hg := MorphismProperty.Over.w g
        have hf := MorphismProperty.Over.w f
        change pullback.fst g.left f.left ≫ V.hom = pullback.snd g.left f.left ≫ W.hom
        rw [← hg, ← hf, pullback.condition_assoc]) trivial
      have hab : b ≫ f = a ≫ g := MorphismProperty.Over.Hom.ext pullback.condition.symm
      obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback v w hv
      refine ⟨P, b, ?_, hb, z, hz⟩
      change S (b ≫ f)
      rw [hab]
      exact S.downward_closed hg a
    | transitive U S T _ _ ih₁ ih₂ =>
      intro u
      obtain ⟨V, g, hg, hgp, v, rfl⟩ := ih₁ u
      obtain ⟨W, h, hh, hhp, w, rfl⟩ := ih₂ hg v
      refine ⟨W, h ≫ g, hh, ?_, w, ?_⟩
      · exact syntomicEtale_comp h.left g.left p
      · rfl
  · choose V g hg hgp hu using hS
    refine (X.synEtTopology p).superset_covering (S := Sieve.ofArrows V g) ?_ ?_
    · rw [Sieve.ofArrows, Sieve.generate_le_iff]
      rintro _ _ ⟨u⟩
      exact hg u
    · refine Precoverage.generate_mem_toGrothendieck (C := X.SynEt p)
        (J := (Scheme.precoverage (syntomicEtale p)).comap
          (MorphismProperty.Over.forget _ ⊤ X ⋙ Over.forget X)) (R := Presieve.ofArrows V g) ?_
      rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows, Scheme.ofArrows_mem_precoverage_iff]
      exact ⟨fun u ↦ ⟨u, hu u⟩, hgp⟩

end ComplementaryLemmas.Syntomic
