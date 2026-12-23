import Canon.CobordismGeneral.Generation.Proofs.Slots.CentredStep
import Canon.CobordismLow.DimensionTwo.Proofs.Small.Gamma
import Canon.CobordismLow.DimensionTwo.Proofs.Small.SiteParts

/-!
# Steps cut out by a form with one centre

At a step the allowed parts satisfy a condition at their points and satisfy the old condition at
all of them or have the new form. The families which are one allowed part have one new point in
each member, as soon as the form passes to the whole family, has one centre in each member,
continuously in the parameter, with data there which are not old, and the old condition holds off
the centres.

## Main definitions

* `CobordismGeneral.Generation.IsCentre σ e s`: a point of a member at which it does not submerse
  onto the last time.

## Main results

* `CobordismGeneral.Generation.mem_singleSub_siteParts_iff`: membership read on the whole family.
* `CobordismGeneral.Generation.isCentredStep_singleSub`: the criterion.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismGeneral.Generation

open CobordismLow
open Opens (fieldBord)

variable {n m : ℕ} {D : FieldType (n + 1)} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}

/-- A point of the member at a parameter at which it does not submerse onto the last time. -/
def IsCentre (σ : StructuredFamily (fieldStructure D) m k a) (e : Ambient (n + 1))
    (s : Canon.TopologicalSimplex a.len) : Prop :=
  (e, s) ∈ σ.family.total ∧
    ¬ SurjectsOntoTimesFrom (verticalTangent σ.family.total (e, s)) (Fin.last n)

/-- A centre lies between the intervals in every direction. -/
theorem IsCentre.isBetween {σ : StructuredFamily (fieldStructure D) m k a} {e : Ambient (n + 1)}
    {s : Canon.TopologicalSimplex a.len} (h : IsCentre σ e s) (i : Fin (n + 1)) :
    Sites.IsBetween (σ.family.intervals i) (e.2 i) s :=
  Sites.isBetween_of_not_surjects (p := (e, s)) h.1 (Fin.le_last i) h.2

variable {P P₀ : Tower.PointProperty D} {F : Tower.PartProperty D}
  (hG : Tower.IsPartProperty (Tower.siteParts P P₀ F))

/-- A family is one allowed part exactly when its points have the new condition and all of them
the old one or the whole family the form. -/
theorem mem_singleSub_siteParts_iff
    (hres : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure D) m k a) (W : Set (Point (n + 1) a.len)),
        σ.family.total ⊆ W → F σ W → F σ univ)
    {d : Local.Index (n + 1)} {L : SimplexCategoryᵒᵖ} {σ : ((fieldBord D).obj d).obj L} :
    (Tower.singleSub hG).Mem σ ↔
      Tower.siteParts P P₀ F (σ : StructuredFamily (fieldStructure D) _ _ _) univ := by
  refine Tower.mem_singleSub_iff hG fun W _ hW h ↦ ?_
  refine ⟨fun p _ ↦ (h ⟨p.1, p.2⟩).1 p (hW p.2), ?_⟩
  rcases (StructuredFamily.family
      (σ : StructuredFamily (fieldStructure D) _ _ _)).total.eq_empty_or_nonempty
    with he | hne
  · exact Or.inl fun p _ ↦ (eq_empty_iff_forall_notMem.1 he p.1 p.2).elim
  · exact (h hne).2.imp (fun h' p _ ↦ h' p (hW p.2)) fun h' ↦ hres _ W hW h'

/-- **The criterion for a step with one new point in each member**: the old condition holds off
the centres, and a family with the new form has one centre in each member, continuously, with data
which are not old. -/
theorem isCentredStep_singleSub (hP₀ : Tower.IsPointProperty P₀)
    (hle : Tower.pointSub hP₀ ≤ Tower.singleSub hG)
    (hcrit : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure D) m k a) (p : σ.family.total),
        ¬ P₀ σ p → IsCentre σ p.1.1 p.1.2)
    (hres : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure D) m k a) (W : Set (Point (n + 1) a.len)),
        σ.family.total ⊆ W → F σ W → F σ univ)
    (hcentre : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure D) m k a), F σ univ → ∀ e s, IsCentre σ e s →
        ∃ c : Canon.TopologicalSimplex a.len → Bordism.Ambient (n + 1), Continuous c ∧
          ∀ q : Point (n + 1) a.len, IsCentre σ q.1 q.2 ↔ q.1 = c q.2)
    (hnew : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure D) m k a), F σ univ →
        ∀ p : σ.family.total, IsCentre σ p.1.1 p.1.2 → P σ p → ¬ P₀ σ p) :
    IsCentredStep hP₀ (Tower.singleSub hG) where
  le := hle
  isBetweenAll {d L z p} _ hp := by
    obtain ⟨hmem, hne⟩ := hp
    exact ⟨hmem, fun i ↦ (hcrit _ ⟨p, hmem⟩ hne).isBetween i⟩
  exists_centre {d L z p} hz hp := by
    obtain ⟨hmem, hne⟩ := hp
    obtain ⟨hP, hor⟩ := (mem_singleSub_siteParts_iff hG hres).1 hz
    have hF := hor.resolve_left fun h ↦ hne (h ⟨p, hmem⟩ trivial)
    obtain ⟨c, hc, hiff⟩ := hcentre _ hF p.1 p.2 (hcrit _ ⟨p, hmem⟩ hne)
    refine ⟨c, hc, fun q ↦ (Iff.intro ?_ ?_).trans (hiff q)⟩
    · exact fun ⟨hq, hq'⟩ ↦ hcrit _ ⟨q, hq⟩ hq'
    · exact fun hq ↦ ⟨hq.1, hnew _ hF ⟨q, hq.1⟩ hq (hP ⟨q, hq.1⟩ trivial)⟩

end CobordismGeneral.Generation
