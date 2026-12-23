/-
Open parts of complexes one shift higher.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenPart
import Canon.Lemmas.FurtherTheory.PointDefects.Raise

/-!
# Open parts of raised complexes

Raising all indices and the shift of a complex by one keeps its realisation, its oriented charts and
its open parts.

## Main definition and result

* `DefectTQFT.StratifiedComplex.raiseSpace`
* `DefectTQFT.StratifiedComplex.isOpenPart_raise_iff`
-/

open OrientedStratified FurtherTheory.PointDefects

universe u v

namespace DefectTQFT.StratifiedComplex

variable {n c d : ℕ} {L : Fin (n + 2) → Type u}
  {P : StratifiedComplex (fun i : Fin (n + 1) => L i.succ) c} {C : ∀ j, Set (Fin j → ℝ)}

variable (P) in
/-- The realisation of a complex and of the raised one. -/
def raiseSpace : P.Space ≃ₜ (raise P).Space :=
  Homeomorph.setCongr (points_eq_of_faces faces_raise).symm

theorem IsOriented.raise {k : ℕ} {C : Set (Fin k → ℝ)} {Z : Type*} [TopologicalSpace Z]
    {f : Z → P.Space} {e : OpenPartialHomeomorph Z (SignedModel C)} (he : P.IsOriented f e) :
    (raise P).IsOriented (raiseSpace P ∘ f) e := fun {_} hs hT z hz hzs =>
  he hs (isTop_raise.1 hT) z hz ((support_eq_of_faces faces_raise _).symm.trans hzs)

/-- An open part of a complex is one of the raised complex. -/
theorem IsOpenPart.raise {X : Type v} [TopologicalSpace X] {S : Stratification C d X}
    {l : X → Σ i : Fin (n + 1), L i.succ} {f : X → P.Space} (h : P.IsOpenPart S l f) :
    (raise P).IsOpenPart S (Decorated.raise ∘ l) (raiseSpace P ∘ f) where
  isOpenEmbedding := (raiseSpace P).isOpenEmbedding.comp h.isOpenEmbedding
  labelAt_eq x := by
    have h1 := h.labelAt_eq x
    rw [labelAt] at h1 ⊢
    rw [support_eq_of_faces faces_raise]
    exact congrArg (Option.map raiseLabel) h1
  mem_stratum x := (h.mem_stratum x).imp fun j hj => ⟨congrArg Nat.succ hj.1, hj.2⟩
  isOriented he := (h.isOriented he).raise
  isOriented_stratum he := (h.isOriented_stratum he).raise

/-- The open parts of a raised complex are those of the complex. -/
theorem isOpenPart_raise_iff {X : Type v} [TopologicalSpace X] {S : Stratification C d X}
    {l : X → Σ i : Fin (n + 1), L i.succ} {f : X → P.Space} :
    (raise P).IsOpenPart S (Decorated.raise ∘ l) (raiseSpace P ∘ f) ↔ P.IsOpenPart S l f := by
  refine ⟨fun h => ?_, IsOpenPart.raise⟩
  have ho {k : ℕ} {C : Set (Fin k → ℝ)} {Z : Type v} [TopologicalSpace Z]
      {g : Z → P.Space} {e : OpenPartialHomeomorph Z (SignedModel C)}
      (he : (raise P).IsOriented (raiseSpace P ∘ g) e) : P.IsOriented g e :=
    fun {_} hs hT z hz hzs => he hs (isTop_raise.2 hT) z hz
      ((support_eq_of_faces faces_raise _).trans hzs)
  refine ⟨.of_comp _ (raiseSpace P).isOpenEmbedding h.isOpenEmbedding, fun x => ?_,
    fun x => (h.mem_stratum x).imp fun j hj => ⟨Nat.succ_injective hj.1, hj.2⟩,
    fun he => ho (h.isOriented he), fun he => ho (h.isOriented_stratum he)⟩
  have h1 := h.labelAt_eq x
  rw [labelAt, support_eq_of_faces faces_raise] at h1
  exact Option.map_injective raiseLabel_injective h1

end DefectTQFT.StratifiedComplex
