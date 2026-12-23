import Canon.CobordismSingularities.Proofs.Excision.AllowedClasses

/-!
# The linkage of the band of the top level

In the band of the top level, where the top radial is at most one, a configuration is a product
of a collar factor with a link.  The linkage of the band joins points at one time with equal
squared top radial within this width and equal coordinates of the top stratum: all copies of one
point of the collar factor, and the point of the top stratum below them.  It is closed, and
features which are functions of the adapted coordinates respect it.

## Main definitions

* `CobordismSingularities.Excision.bandLinkage D k`: the linkage.

## Main results

* `CobordismSingularities.Excision.isClosed_bandLinkage`.
* `CobordismSingularities.Excision.adapted_eq_of_bandLinked`, `respectsLinkage_bandLinkage`.
-/

open Set Canon Canon.Bordism
open CobordismSingularities.Generic (InLevel adapted)
open scoped Simplicial

noncomputable section

namespace CobordismSingularities.Excision

variable {n k : ℕ}

/-- Points at one time in the band of the top level over one point of its collar factor. -/
def bandLinkage (D : FieldType n) (k : ℕ) : Linkage D :=
  {w | w.1.1.2 = w.2.1.2 ∧ coordPart n w.1.1.1 0 ^ 2 = coordPart n w.2.1.1 0 ^ 2 ∧
    coordPart n w.1.1.1 0 ^ 2 ≤ 1 ∧
      ∀ p, InLevel (k + 1) (k + 1) p → coordPart n w.1.1.1 p = coordPart n w.2.1.1 p}

/-- The linkage of the band is closed. -/
theorem isClosed_bandLinkage (D : FieldType n) (k : ℕ) : IsClosed (bandLinkage D k) := by
  have h₁ : ∀ p, Continuous fun w : (Ambient n × D.Value) × (Ambient n × D.Value) ↦
      coordPart n w.1.1.1 p := fun p ↦
    (continuous_apply _).comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
  have h₂ : ∀ p, Continuous fun w : (Ambient n × D.Value) × (Ambient n × D.Value) ↦
      coordPart n w.2.1.1 p := fun p ↦
    (continuous_apply _).comp (continuous_fst.comp (continuous_fst.comp continuous_snd))
  refine (isClosed_eq (continuous_snd.comp (continuous_fst.comp continuous_fst))
    (continuous_snd.comp (continuous_fst.comp continuous_snd))).inter ((isClosed_eq
      ((h₁ 0).pow 2) ((h₂ 0).pow 2)).inter ((isClosed_le ((h₁ 0).pow 2) continuous_const).inter ?_))
  have hI := isClosed_iInter fun p : {p // InLevel (k + 1) (k + 1) p} ↦
    isClosed_eq (h₁ p.1) (h₂ p.1)
  refine (congrArg IsClosed (Set.ext fun _ ↦ ?_)).mp hI
  simp only [mem_iInter, Subtype.forall]
  rfl

/-- Linked points of the band have equal adapted coordinates, the band being within the wide
width of the top level. -/
theorem adapted_eq_of_bandLinked {D : FieldType n} {d e : ℕ → ℝ} (he : 1 ≤ e (k + 1))
    {w : (Ambient n × D.Value) × (Ambient n × D.Value)} (h : w ∈ bandLinkage D k) :
    adapted (k + 1) d e (squareCoord n (k + 1) w.1.1.1) =
      adapted (k + 1) d e (squareCoord n (k + 1) w.2.1.1) := by
  obtain ⟨-, h0, hle, hbody⟩ := h
  have hsq : ∀ y : ℕ → ℝ, squareCoord n (k + 1) y 0 = coordPart n y 0 ^ 2 :=
    fun _ ↦ if_pos k.succ_pos
  refine Generic.adapted_eq_of_collar (i := k + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    (one_pos.trans_le he) (fun p hp ↦ ?_) ?_ ?_ ?_
  · have hpk : ¬ p < k + 1 := by rcases hp with ⟨h, h'⟩ | ⟨h, -⟩ <;> omega
    simpa [squareCoord, hpk] using hbody p hp
  all_goals simp only [Nat.sub_self, hsq]
  · exact hle.trans he
  · exact h0 ▸ hle.trans he
  · rw [h0]

/-- **Features respect the band.** A feature of a member which is decided by the time and the
adapted coordinates takes one value at linked points. -/
theorem respectsLinkage_bandLinkage {D : FieldType n} {m : ℕ} {K : Fin n → ℕ} {E : Type*}
    {y : StructuredFamily (fieldStructure D) m K ⦋0⦌} {φ : Ambient n → E} {d e : ℕ → ℝ}
    (he : 1 ≤ e (k + 1))
    (hφ : ∀ u ∈ halfMember y, ∀ u' ∈ halfMember y, u.2 = u'.2 →
      adapted (k + 1) d e (squareCoord n (k + 1) u.1) =
        adapted (k + 1) d e (squareCoord n (k + 1) u'.1) → φ u = φ u') :
    RespectsLinkage (bandLinkage D k) y φ :=
  fun u u' hu hu' ht h ↦ hφ u hu u' hu' ht (adapted_eq_of_bandLinked he h)

/-- A linkage joined with another is respected when both are. -/
theorem RespectsLinkage.union {D : FieldType n} {m : ℕ} {K : Fin n → ℕ} {E : Type*}
    {R R' : Linkage D} {y : StructuredFamily (fieldStructure D) m K ⦋0⦌} {φ : Ambient n → E}
    (h : RespectsLinkage R y φ) (h' : RespectsLinkage R' y φ) :
    RespectsLinkage (R ∪ R') y φ :=
  fun u u' hu hu' ht hR ↦ hR.elim (h u u' hu hu' ht) (h' u u' hu hu' ht)

end CobordismSingularities.Excision
