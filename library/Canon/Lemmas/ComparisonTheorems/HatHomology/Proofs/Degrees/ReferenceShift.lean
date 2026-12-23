/-
Lemmas only: the homology modulo two of a diagram of a knot is that of a reference diagram.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Degrees.ModTwoGroups
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.Dual
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.TubeGrading
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.BigradedRanks

/-!
# The homology modulo two up to a shift

Let all generators of a diagram be joined by classes of disks.  Another diagram with gradings, whose
partner it is, has the same homology modulo two up to one shift of the gradings, unless its
homology vanishes.

## Main results

* `ComparisonTheorems.HatHomology.GradedPart.exists_shift`: the gradings of a joined diagram.
* `ComparisonTheorems.HatHomology.exists_shift_of_hasPartners`: the shift.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FarFloer.Signs
open FarFloer.Based (Systems NearlySymmetricData)
open FurtherNotions.KnotFloer FurtherNotions.LinkKnotFloer
open Finsupp (single supportedHomology)

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- A level does not depend on a shift of the levels. -/
theorem levelPart_add_right {k G : Type*} [CommRing k] (A : G → ℤ) (c : ℤ)
    (f : (G →₀ k) →ₗ[k] (G →₀ k)) :
    levelPart (fun x => A x + c) (fun x => A x + c) f = levelPart A A f := by
  simp only [levelPart, add_left_inj]

variable {P : PointedDiagram} {q : P.Surface} {M₀ A₀ : P.Generator → ℤ}

/-- **The gradings of a joined diagram** are unique up to a shift, and its only other part is
empty. -/
theorem GradedPart.exists_shift (h : IsBigraded P {q} M₀ A₀)
    (N : GradedPart (toBasedDiagram P) {q}) (hN : N.gens.Nonempty) :
    N.gens = univ ∧ ∃ c : ℤ × ℤ, ∀ x, N.maslov x = M₀ x + c.1 ∧ N.alexander x = A₀ x + c.2 := by
  obtain ⟨y, hy⟩ := hN
  have hN : N.gens = univ := eq_univ_of_forall fun x => (h.joined y x).elim fun φ =>
    N.mem_of_class φ hy
  refine ⟨hN, (N.maslov y - M₀ y, N.alexander y - A₀ y), fun x => ?_⟩
  obtain ⟨φ⟩ := h.joined x y
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex φ
  obtain ⟨h₁, h₂⟩ := h.eq_sub x y φ μ f hμ hf
  obtain ⟨h₃, h₄⟩ := N.sub_eq (x := x) (y := y) (hN.ge (mem_univ x)) hμ hf
  rw [finsum_mem_singleton] at h₂
  rw [Finset.sum_singleton] at h₄
  constructor
  · linarith
  · linarith

variable {D : PointedDiagram} {z : D.Surface} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {o : Systems (toBasedData A)}
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {N : GradedPart (toBasedDiagram D) {z}}

/-- The homology of an endomorphism on no basis vectors is zero. -/
theorem subsingleton_supportedHomology_of_eq_empty {α k : Type*} [CommRing k]
    (d : (α →₀ k) →ₗ[k] (α →₀ k)) {S : Set α} (hS : S = ∅) (T : Set α) :
    Subsingleton (supportedHomology d S T) := by
  subst hS
  have : Subsingleton ↥(LinearMap.ker d ⊓ Finsupp.supported k k (∅ : Set α)) := by
    rw [Finsupp.supported_empty, inf_bot_eq]
    infer_instance
  infer_instance

/-- The rank, in a pair of gradings, of the homology modulo two of the associated graded complex of
a graded part. -/
def GradedPart.rank (N : GradedPart (toBasedDiagram D) {z})
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (b : ℤ × ℤ) : ℕ :=
  Module.finrank (ZMod 2) (supportedHomology
    (levelPart N.alexander N.alexander (D.hatDifferential J))
    (N.gens ∩ {x | (N.maslov x, N.alexander x) = b})
    (N.gens ∩ {x | (N.maslov x, N.alexander x) = b + (1, 0)}))

/-- For all generators these are the ranks of the diagram. -/
theorem GradedPart.rank_eq_levelRank (hN : N.gens = univ) (b : ℤ × ℤ) :
    N.rank J b = levelRank (D.hatDifferential J) N.maslov N.alexander b := by
  rw [rank, hN, univ_inter, univ_inter, levelRank]

/-- The homology modulo two of a graded part, or of its associated graded complex, is not zero. -/
def GradedPart.IsNonzero (N : GradedPart (toBasedDiagram D) {z})
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop :=
  (∃ m, Nontrivial (supportedHomology (D.hatDifferential J) (N.gens ∩ {x | N.maslov x = m})
    (N.gens ∩ {x | N.maslov x = m + 1}))) ∨ ∃ b, N.rank J b ≠ 0

/-- **The shift over the integers.**  Let all generators of a filtered diagram be joined, and let it
have partners for another filtered diagram.  At a regular path of the latter a graded part whose
homology modulo two is not zero has the groups of the former at generic paths, for some system of
orientations and up to one shift of the gradings. -/
theorem exists_haveSameGroups_of_hasPartners (h₀ : IsBigraded P {q} M₀ A₀)
    (hP : BP.IsFiltered ⟨P, {q}⟩) (hD : BP.IsFiltered ⟨D, {z}⟩)
    (h : HasPartners ⟨toBasedDiagram P, {q}⟩ ⟨toBasedDiagram D, {z}⟩) (𝒟 : AnalyticData P)
    (o : Systems (toBasedData A)) (hp : 2 < p) (hp' : p ≠ ⊤) : ∃ o₀ : Systems (toBasedData 𝒟),
    ∀ J, A.IsPath J → (toBasedDiagram D).IsHatRegular p J →
    ∀ N : GradedPart (toBasedDiagram D) {z}, N.IsNonzero J →
    ∃ N₀ : GradedPart (toBasedDiagram P) {q}, N₀.gens = univ ∧
      (∃ c : ℤ × ℤ, ∀ x, N₀.maslov x = M₀ x + c.1 ∧ N₀.alexander x = A₀ x + c.2) ∧
      (toBasedData 𝒟).HoldsForGenericPath fun J₀ =>
        N.HaveSameGroups (A := toBasedData A) o J N₀ (A' := toBasedData 𝒟) o₀ J₀ := by
  have hz := BP.notMem_circleSet_of_vanishesOnPeriodic hD.2 (Finset.mem_singleton_self z)
  have hq := BP.notMem_circleSet_of_vanishesOnPeriodic hP.2 (Finset.mem_singleton_self q)
  obtain ⟨o₀, ho₀⟩ := h (toBasedData 𝒟) (toBasedData A) o
  refine ⟨o₀, fun J hJ hr N hne => ?_⟩
  obtain ⟨N₀, hN₀⟩ := ho₀ N
  have hreg := fun {E : PointedDiagram} (B : AnalyticData E) =>
    NearlySymmetricData.HoldsForGenericPath.and_isPath
      ((toBasedData B).holdsForGenericPath_isHatRegular (p := p) hp hp')
  obtain ⟨J', hJ'₀, hr', hJ'⟩ := (toBasedData A).exists_of_holdsForGenericPath hN₀ (hreg A)
  have hall : (toBasedData 𝒟).HoldsForGenericPath fun J₀ =>
      N.HaveSameGroups (A := toBasedData A) o J N₀ (A' := toBasedData 𝒟) o₀ J₀ :=
    NearlySymmetricData.HoldsForGenericPath.mono hJ'₀ fun J₀ hsame U hU m =>
      ⟨(N.haveSameGroups_of_isHatRegular (fun _ h => Finset.mem_singleton.1 h ▸ hz) hD.1 hp hp' o hJ
        hJ' hr hr' U hU m).some.trans (hsame U hU m).some⟩
  have hgens : N₀.gens.Nonempty := by
    by_contra hN
    rw [not_nonempty_iff_eq_empty] at hN
    obtain ⟨J₀, hsame, hr₀, hJ₀⟩ := (toBasedData 𝒟).exists_of_holdsForGenericPath hall (hreg 𝒟)
    obtain ⟨e₁, e₂⟩ := GradedPart.nonempty_equiv_modTwo hD.1 hp hp' o hJ hr
      (fun _ h => Finset.mem_singleton.1 h ▸ hz) hP.1 hJ₀ hr₀
      (fun _ h => Finset.mem_singleton.1 h ▸ hq) hsame
    obtain ⟨m, hm⟩ | ⟨b, hb⟩ := hne
    · have := subsingleton_supportedHomology_of_eq_empty (P.hatDifferential J₀)
        (S := N₀.gens ∩ {x | N₀.maslov x = m}) (by rw [hN, empty_inter])
        (N₀.gens ∩ {x | N₀.maslov x = m + 1})
      exact not_subsingleton _ (e₁ m).some.toEquiv.subsingleton
    · have := subsingleton_supportedHomology_of_eq_empty
        (levelPart N₀.alexander N₀.alexander (P.hatDifferential J₀))
        (S := N₀.gens ∩ {x | (N₀.maslov x, N₀.alexander x) = b}) (by rw [hN, empty_inter])
        (N₀.gens ∩ {x | (N₀.maslov x, N₀.alexander x) = b + (1, 0)})
      exact hb ((e₂ b).some.finrank_eq.trans Module.finrank_zero_of_subsingleton)
  obtain ⟨hu, hc⟩ := N₀.exists_shift h₀ hgens
  exact ⟨N₀, hu, hc, hall⟩

/-- **The shift.**  Let all generators of a filtered diagram be joined, and let it have partners for
another filtered diagram.  At a regular path of the latter the homology modulo two of a graded part,
if it is not zero, is that of the former at generic paths, up to one shift of the gradings. -/
theorem exists_shift_of_hasPartners (h₀ : IsBigraded P {q} M₀ A₀) (hP : BP.IsFiltered ⟨P, {q}⟩)
    (hD : BP.IsFiltered ⟨D, {z}⟩)
    (h : HasPartners ⟨toBasedDiagram P, {q}⟩ ⟨toBasedDiagram D, {z}⟩) (𝒟 : AnalyticData P)
    (o : Systems (toBasedData A)) (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J)
    (hr : (toBasedDiagram D).IsHatRegular p J) (hne : N.IsNonzero J) :
    (toBasedData 𝒟).HoldsForGenericPath fun J₀ => ∃ c : ℤ × ℤ,
      (∀ m, Nonempty (supportedHomology (P.hatDifferential J₀) {x | M₀ x = m} {x | M₀ x = m + 1}
          ≃ₗ[ZMod 2] supportedHomology (D.hatDifferential J) (N.gens ∩ {x | N.maslov x = m + c.1})
            (N.gens ∩ {x | N.maslov x = m + c.1 + 1}))) ∧
      ∀ b, N.rank J (b + c) = levelRank (P.hatDifferential J₀) M₀ A₀ b := by
  have hz := BP.notMem_circleSet_of_vanishesOnPeriodic hD.2 (Finset.mem_singleton_self z)
  have hq := BP.notMem_circleSet_of_vanishesOnPeriodic hP.2 (Finset.mem_singleton_self q)
  obtain ⟨o₀, ho₀⟩ := exists_haveSameGroups_of_hasPartners h₀ hP hD h 𝒟 o hp hp'
  obtain ⟨N₀, hgens, ⟨c, hc⟩, hall⟩ := ho₀ J hJ hr N hne
  refine NearlySymmetricData.HoldsForGenericPath.mono
    (hall.and (NearlySymmetricData.HoldsForGenericPath.and_isPath
      ((toBasedData 𝒟).holdsForGenericPath_isHatRegular (p := p) hp hp')))
    fun J₀ ⟨hsame, hr₀, hJ₀⟩ => ?_
  obtain ⟨e₁, e₂⟩ := GradedPart.nonempty_equiv_modTwo hD.1 hp hp' o hJ hr
    (fun _ h => Finset.mem_singleton.1 h ▸ hz) hP.1 hJ₀ hr₀
    (fun _ h => Finset.mem_singleton.1 h ▸ hq) hsame
  have hM : ∀ m k : ℤ, k = m + c.1 → N₀.gens ∩ {x | N₀.maslov x = k} = {x | M₀ x = m} :=
    fun m k hk => Set.ext fun x => by
      rw [hgens, univ_inter, mem_ofPred_eq, mem_ofPred_eq, (hc x).1, hk, add_left_inj]
  have hMA : ∀ b k : ℤ × ℤ, k = b + c →
      N₀.gens ∩ {x | (N₀.maslov x, N₀.alexander x) = k} = {x | (M₀ x, A₀ x) = b} := fun b k hk =>
    Set.ext fun x => by
      rw [hgens, univ_inter, mem_ofPred_eq, mem_ofPred_eq, (hc x).1, (hc x).2, hk]
      exact add_left_inj (b := (M₀ x, A₀ x)) c
  have hA : N₀.alexander = fun x => A₀ x + c.2 := funext fun x => (hc x).2
  refine ⟨c, fun m => ?_, fun b => ?_⟩
  · have e := e₁ (m + c.1)
    rw [hM m _ rfl, hM (m + 1) _ (add_right_comm m c.1 1)] at e
    exact ⟨e.some.symm⟩
  · have e := e₂ (b + c)
    rw [hMA b _ rfl, hMA (b + (1, 0)) _ (add_right_comm b c (1, 0)), hA, levelPart_add_right] at e
    exact e.some.finrank_eq

end ComparisonTheorems.HatHomology

end
