/-
The linear part of the phase of a charge, on all surgery presentations.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianLiftRelations
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.Unique

/-!
# The linear part of the phase

The phase of a field is one number on all presentations.  Its difference at a class and at the
opposite class is `∑ i, a i / 2 * (k i - 1)` modulo one, so this sum depends on the field and on
the class alone.
-/

open Matrix
open scoped Manifold ContDiff

noncomputable section

namespace ConjectureProofs.GPPV

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]

/-- The sum `∑ i, a i / 2 * (k i - 1)` modulo one. -/
def chargeSum {n : ℕ} (k : Fin n → ℤ) (a : Fin n → ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ) :=
  QuotientAddGroup.mk (∑ i, a i / 2 * ((k i : ℂ) - 1))

/-- Two complex numbers that differ by an integer have one class modulo one. -/
theorem mk_eq_mk_of_eq_add {x y : ℂ} (m : ℤ) (h : x = y + m) :
    (QuotientAddGroup.mk x : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = QuotientAddGroup.mk y :=
  QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-m, by rw [h]; simp⟩)

/-- The quadratic function at two opposite lifts differs by the linear sum of the charge. -/
theorem mk_surgeryQuadratic_sub {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.IsSymm)
    (k : Fin n → ℤ) {a : Fin n → ℂ} (ha : ∀ i, ∃ l : ℤ, ∑ j, (B i j : ℂ) * a j = 2 * l) :
    (QuotientAddGroup.mk (Canon.surgeryQuadratic B (Canon.chernVectorOfCharge B k) a -
        Canon.surgeryQuadratic B (Canon.chernVectorOfCharge B k) fun i => -a i) :
      ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = chargeSum k a := by
  choose l hl using ha
  refine mk_eq_mk_of_eq_add (-∑ i, l i) ?_
  have hd : ∑ i, ∑ j, -a i / 2 * (B i j : ℂ) * (-a j / 2) =
      ∑ i, ∑ j, a i / 2 * (B i j : ℂ) * (a j / 2) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hs : ∑ i, -a i / 2 * (Canon.chernVectorOfCharge B k i : ℂ) =
      -∑ i, a i / 2 * (Canon.chernVectorOfCharge B k i : ℂ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hrow : ∑ i, a i / 2 * (∑ j, (B i j : ℂ)) = ∑ i, (l i : ℂ) := by
    calc ∑ i, a i / 2 * (∑ j, (B i j : ℂ))
        = ∑ i, ∑ j, a i / 2 * (B i j : ℂ) := by simp only [Finset.mul_sum]
      _ = ∑ j, ∑ i, a i / 2 * (B i j : ℂ) := Finset.sum_comm
      _ = ∑ j, (l j : ℂ) := Finset.sum_congr rfl fun j _ => by
          have h2 : ∑ i, a i / 2 * (B i j : ℂ) = (∑ i, (B j i : ℂ) * a i) / 2 := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ => by rw [hB.apply j i]; ring
          rw [h2, hl]; ring
  have hlin : ∑ i, a i / 2 * (Canon.chernVectorOfCharge B k i : ℂ) =
      -(∑ i, a i / 2 * ((k i : ℂ) - 1)) + ∑ i, a i / 2 * (∑ j, (B i j : ℂ)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Canon.chernVectorOfCharge]
    push_cast
    ring
  simp only [Canon.surgeryQuadratic]
  rw [hd, hs, hlin, hrow]
  push_cast
  ring

/-- **The linear sum does not depend on the presentation.** -/
theorem chargeSum_eq {o : Canon.ManifoldOrientation (𝓡 3) M}
    {v : Canon.NonsingularVectorField 3 M} {F F' : Canon.SpatialFramedLink}
    {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : Canon.SphereThree → M}
    {σ : Fin F.numComponents → ℝ × ℂ → M} {k : Fin F.numComponents → ℤ}
    {τ' : Fin F'.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ' : Canon.SphereThree → M}
    {σ' : Fin F'.numComponents → ℝ × ℂ → M} {k' : Fin F'.numComponents → ℤ}
    (hF : F.toLink.HasTubeFramings τ F.framingNumber)
    (hk : F.toLink.HasCharge o τ ψ σ v k)
    (hF' : F'.toLink.HasTubeFramings τ' F'.framingNumber)
    (hk' : F'.toLink.HasCharge o τ' ψ' σ' v k')
    {c : Canon.singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {a : Fin F.numComponents → ℂ} {a' : Fin F'.numComponents → ℂ}
    (ha : F.IsMeridianLift ψ c a) (ha' : F'.IsMeridianLift ψ' c a') :
    chargeSum k a = chargeSum k' a' := by
  have hneg : ∀ {G : Canon.SpatialFramedLink} {χ : Canon.SphereThree → M}
      {b : Fin G.numComponents → ℂ}, G.IsMeridianLift χ c b →
      G.IsMeridianLift χ (-c) fun i => -b i := fun {G χ b} hb i γ γ' hγ hγ' => by
    show _ = -c _
    rw [← hb i γ γ' hγ hγ']
    rfl
  have hq : (QuotientAddGroup.mk
        (Canon.surgeryQuadratic F.linkingMatrix (Canon.chernVectorOfCharge F.linkingMatrix k) a) :
          ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) =
      QuotientAddGroup.mk (Canon.surgeryQuadratic F'.linkingMatrix
        (Canon.chernVectorOfCharge F'.linkingMatrix k') a') :=
    Canon.SpatialFramedLink.IsSpincPhase.unique ⟨hF, hk, a, ha, rfl⟩ ⟨hF', hk', a', ha', rfl⟩
  have hq' : (QuotientAddGroup.mk (Canon.surgeryQuadratic F.linkingMatrix
        (Canon.chernVectorOfCharge F.linkingMatrix k) fun i => -a i) :
          ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) =
      QuotientAddGroup.mk (Canon.surgeryQuadratic F'.linkingMatrix
        (Canon.chernVectorOfCharge F'.linkingMatrix k') fun i => -a' i) :=
    Canon.SpatialFramedLink.IsSpincPhase.unique ⟨hF, hk, _, hneg ha, rfl⟩
      ⟨hF', hk', _, hneg ha', rfl⟩
  rw [← mk_surgeryQuadratic_sub (Canon.SpatialFramedLink.isSymm_linkingMatrix F) k
      fun i => ha.exists_linkingMatrix_sum_eq hF hk.1 i,
    ← mk_surgeryQuadratic_sub (Canon.SpatialFramedLink.isSymm_linkingMatrix F') k'
      fun i => ha'.exists_linkingMatrix_sum_eq hF' hk'.1 i,
    QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, hq, hq']

end ConjectureProofs.GPPV
