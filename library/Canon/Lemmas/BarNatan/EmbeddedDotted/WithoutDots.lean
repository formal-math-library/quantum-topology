/-
Embedded cobordisms without dots among the embedded dotted cobordisms.
-/
import Canon.BarNatan.DottedKob
import Canon.Lemmas.BarNatan.EmbeddedDotted.Functor

/-!
# Embedded cobordisms without dots

The category of dotted cobordisms extends that of cobordisms.  For surfaces in the cylinder over the
disc the extension is the inclusion of the surfaces without dots; this file shows that it becomes
the functor `BarNatan.Cob3.toDotl` when the embedding is forgotten.

## Main results

* `BarNatan.EmbeddedCob3Dotl.ForgetsEmbedding.exists_toDotl`: a surface without dots

## See more

* D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Section 11.2
-/

open CategoryTheory Set ComparisonTheorems.WehrliEmbedded

namespace ComparisonTheorems.WehrliEmbedded

open BarNatan

variable {k : ℕ} {X Y : Smoothing k} {p : Fin k → ℂ} {γ : X.Loop → Set ℂ} {γ' : Y.Loop → Set ℂ}
  {S : Set (ℂ × ℝ)} {C : DottedCobordism X Y}

/-- The record of a surface without dots has no dots. -/
theorem Records.ofCobordism_toCobordism (h : Records p γ γ' S ∅ C) :
    DottedCobordism.ofCobordism C.toCobordism = C := by
  refine DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun x => ?_) ?_
  · obtain ⟨K, -, hK, -⟩ := h.1 x
    have := hK.2
    rw [empty_inter, encard_empty] at this
    exact_mod_cast this
  · have key : ∀ c ∈ C.closed, (c.1, 0) = c := by
      rintro ⟨g, d⟩ hc
      have h1 := h.2 g d
      have h2 : (C.closed.count (g, d) : ℕ∞) ≠ 0 := by
        exact_mod_cast (Multiset.count_pos.2 hc).ne'
      rw [h1, encard_ne_zero] at h2
      obtain ⟨K, -, -, hK⟩ := h2
      have := hK.2
      rw [empty_inter, encard_empty] at this
      exact congrArg (Prod.mk g) (by exact_mod_cast this)
    exact (Multiset.map_map _ _ _).trans ((Multiset.map_congr rfl key).trans (Multiset.map_id _))

end ComparisonTheorems.WehrliEmbedded

namespace BarNatan.EmbeddedCob3Dotl

variable {R : Type} [CommRing R] {k : ℕ} {p : Fin k → ℂ}

/-- **Cobordisms as dotted cobordisms.**  A functor that forgets how dotted cobordisms are embedded
in the cylinder takes a surface without dots to the value of `BarNatan.Cob3.toDotl` at the abstract
surface: the cobordism with the same boundary, the same components and the same genera. -/
theorem ForgetsEmbedding.exists_toDotl {F : EmbeddedCob3Dotl R (range p) ⥤ Cob3Dotl R k}
    (hF : ForgetsEmbedding p F) : ∃ γ : ∀ O, (Cob3Dotl.smoothing R (F.obj O)).Loop → Set ℂ,
      (∀ O, RecordsCurve p O.curve.1 (Cob3Dotl.smoothing R (F.obj O)) (γ O)) ∧
      ∀ (O O' : EmbeddedCob3Dotl R (range p))
        (S : DecoratedCobordism (range p) O.curve.1 O'.curve.1), S.dots = ∅ →
        ∃ C, Records p (γ O) (γ O') S.surface ∅ (.ofCobordism C) ∧
          F.map (homMk S) = (Cob3.toDotl R k).map (Cob3.homMk C) := by
  obtain ⟨γ, hγ, h⟩ := hF
  refine ⟨γ, hγ, fun O O' S hS => ?_⟩
  obtain ⟨C, hC, hF⟩ := h O O' S
  rw [hS] at hC
  have hC' := hC.ofCobordism_toCobordism
  exact ⟨C.toCobordism, hC'.symm ▸ hC, hF.trans (congrArg (Cob3Dotl.homMk R) hC'.symm)⟩

end BarNatan.EmbeddedCob3Dotl
