import Canon.CobordismSingularities.Structured.Bord
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres

/-!
# Operations on smooth families

A smooth family over a set of parameters is a map smooth along fibres over the set as a space, so
smooth families can be composed, added, scaled by functions of the parameter and pulled back
along continuous maps of the parameters.

## Main results

* `CobordismSingularities.isSmoothFamily_iff_subtype`
* `CobordismSingularities.IsSmoothFamily.comp`, `IsSmoothFamily.comp_param`
-/

open Set Canon.Bordism
open scoped ContDiff

namespace CobordismSingularities

variable {A A' : Type} [TopologicalSpace A] [TopologicalSpace A'] {r r' r'' : ℕ} {U : Set A}
  {Ψ Φ : A → (Fin r → ℝ) → (Fin r' → ℝ)}

/-- A smooth family over a set of parameters is a map smooth along fibres over it. -/
theorem isSmoothFamily_iff_subtype : IsSmoothFamily U Ψ ↔
    IsSmoothAlongFibres (fun q : (Fin r → ℝ) × U ↦ Ψ q.2 q.1) univ := by
  constructor
  · refine fun h ↦ ⟨fun q _ ↦ (h.1 _ q.2.2).contDiffAt, fun i ↦ ?_⟩
    exact (h.2 i).comp ((continuous_subtype_val.comp continuous_snd).prodMk
      continuous_fst).continuousOn fun q _ ↦ ⟨q.2.2, mem_univ _⟩
  · refine fun h ↦ ⟨fun a ha ↦ contDiff_iff_contDiffAt.2 fun x ↦ h.1 (x, ⟨a, ha⟩) (mem_univ _),
      fun i ↦ ?_⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuousOn_univ.1 (h.2 i)).comp
      ((continuous_snd.comp continuous_subtype_val).prodMk
        (((continuous_fst.comp continuous_subtype_val :
          Continuous fun p : ↥(U ×ˢ (univ : Set (Fin r → ℝ))) ↦ p.1.1)).subtype_mk
          fun p ↦ p.2.1))

namespace IsSmoothFamily

/-- A smooth family is one over fewer parameters. -/
theorem mono {V : Set A} (h : IsSmoothFamily U Ψ) (hV : V ⊆ U) : IsSmoothFamily V Ψ :=
  ⟨fun a ha ↦ h.1 a (hV ha), fun i ↦ (h.2 i).mono (prod_mono hV Subset.rfl)⟩

/-- A smooth map is a constant smooth family. -/
theorem of_contDiff {f : (Fin r → ℝ) → (Fin r' → ℝ)} (hf : ContDiff ℝ ∞ f) :
    IsSmoothFamily U fun _ ↦ f :=
  ⟨fun _ _ ↦ hf, fun _ ↦ ((hf.continuous_iteratedFDeriv (mod_cast le_top)).comp
    continuous_snd).continuousOn⟩

/-- A smooth family pulled back along a continuous map of parameters. -/
theorem comp_param {V : Set A'} {g : A' → A} (h : IsSmoothFamily U Ψ) (hg : ContinuousOn g V)
    (hmap : MapsTo g V U) : IsSmoothFamily V fun a ↦ Ψ (g a) :=
  ⟨fun _ ha ↦ h.1 _ (hmap ha), fun i ↦ (h.2 i).comp
    ((hg.comp continuousOn_fst fun _ hp ↦ hp.1).prodMk continuousOn_snd)
    fun _ hp ↦ ⟨hmap hp.1, mem_univ _⟩⟩

/-- Smooth families compose. -/
theorem comp {Θ : A → (Fin r' → ℝ) → (Fin r'' → ℝ)} (hΘ : IsSmoothFamily U Θ)
    (h : IsSmoothFamily U Ψ) : IsSmoothFamily U fun a e ↦ Θ a (Ψ a e) :=
  isSmoothFamily_iff_subtype.2 <| (isSmoothFamily_iff_subtype.1 hΘ).comp
    (isSmoothFamily_iff_subtype.1 h) isOpen_univ isOpen_univ (mapsTo_univ _ _)

/-- Smooth families add. -/
theorem add (h : IsSmoothFamily U Ψ) (h' : IsSmoothFamily U Φ) :
    IsSmoothFamily U fun a e ↦ Ψ a e + Φ a e :=
  isSmoothFamily_iff_subtype.2 <|
    (isSmoothFamily_iff_subtype.1 h).add (isSmoothFamily_iff_subtype.1 h')

/-- A smooth family followed by a linear map. -/
theorem comp_left (h : IsSmoothFamily U Ψ) (L : (Fin r' → ℝ) →L[ℝ] (Fin r'' → ℝ)) :
    IsSmoothFamily U fun a e ↦ L (Ψ a e) :=
  isSmoothFamily_iff_subtype.2 ((isSmoothFamily_iff_subtype.1 h).comp_left L)

/-- A smooth family times a continuous function of the parameter. -/
theorem smul (h : IsSmoothFamily U Ψ) {c : A → ℝ} (hc : ContinuousOn c U) :
    IsSmoothFamily U fun a e ↦ c a • Ψ a e := by
  have hc' : Continuous fun a : U ↦ c a := continuousOn_iff_continuous_domRestrict.1 hc
  exact isSmoothFamily_iff_subtype.2 <|
    (IsSmoothAlongFibres.of_contDiff_param (g := fun x : (Fin r' → ℝ) × ℝ ↦ x.2 • x.1)
      (contDiff_snd.smul contDiff_fst) hc' univ).comp
      (isSmoothFamily_iff_subtype.1 h) isOpen_univ isOpen_univ (mapsTo_univ _ _)

end IsSmoothFamily

end CobordismSingularities
