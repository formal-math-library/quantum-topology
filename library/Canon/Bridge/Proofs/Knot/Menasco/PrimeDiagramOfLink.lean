/-
A reduced alternating diagram of a prime link is prime.
-/
import Canon.Bridge.Proofs.Diagram.ConnectSumLink
import Canon.Diagram.Prime
import Canon.Diagram.Reduced
import Canon.Knot.Alternating
import Canon.Knot.PrimeLink
import Canon.Lemmas.Diagram.ArcPairCut
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.ConnectSumCounts
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.Reduced
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.KhovanovRozansky.LinkHomologyDiagrams
import Canon.Tait.Proofs

/-!
# A reduced alternating diagram of a prime link is prime

A connected code that is not prime is a connected sum of two codes with crossings.  The regions of
a summand stay connected in the sum, so a nugatory crossing of a summand is nugatory in the sum;
hence the summands of a reduced alternating code are reduced and alternating, and by Tait's
theorem a summand with one component is no diagram of the unknot.

## Main results

* `Diagram.PD.isReduced_of_connectSum`: the summands of a reduced connected sum are reduced;
* `Diagram.PD.IsDiagramOf.not_unorientedEquivalent_trivialLink`: a reduced alternating code with
  a crossing is no diagram of the trivial knot;
* `Diagram.PD.IsDiagramOf.isPrime_of_link_isPrime`: a connected reduced alternating diagram of a
  prime link is prime.
-/

open scoped Manifold

namespace Diagram

namespace PD

variable {A B : PD} {a : A.Dart} {b : B.Dart}

/-- In a connected sum the regions of the second summand are followed up to the end of the cut
arc at which they leave it. -/
theorem sameCycle_connectSum_sumInr_of_end {e : B.Dart} (he : e = b ∨ e = B.edge b) :
    ∀ (k : ℕ) (y : B.Dart), (B.nextCorner ^ k) y = e →
      (A.connectSum a B b).nextCorner.SameCycle (sumInr a b y) (sumInr a b e) := by
  intro k
  induction k with
  | zero => intro y hy; rw [pow_zero, Equiv.Perm.one_apply] at hy; exact hy ▸ .refl _ _
  | succ k ih =>
    intro y hy
    by_cases hye : y = e
    · exact hye ▸ .refl _ _
    have hcyc : B.nextCorner.SameCycle y e := ⟨(k + 1 : ℕ), by rwa [zpow_natCast]⟩
    have hne : y ≠ B.edge e := fun h =>
      B.not_sameCycle_nextCorner_edge e (h ▸ hcyc).symm
    have h1 : y ≠ b := by
      rcases he with rfl | rfl
      · exact hye
      · rwa [B.edge_edge] at hne
    have h2 : y ≠ B.edge b := by
      rcases he with rfl | rfl
      · exact hne
      · exact hye
    rw [pow_succ, Equiv.Perm.mul_apply] at hy
    refine Equiv.Perm.SameCycle.trans ⟨1, ?_⟩ (ih _ hy)
    rw [zpow_one]
    exact (congrArg (A.connectSum a B b).rot (connectSum_edge_sumInr_of_ne h1 h2)).trans
      (rot_sumInr _)

/-- In a connected sum the regions of the first summand are followed up to the end of the cut
arc at which they leave it. -/
theorem sameCycle_connectSum_sumInl_of_end {e : A.Dart} (he : e = a ∨ e = A.edge a) :
    ∀ (k : ℕ) (y : A.Dart), (A.nextCorner ^ k) y = e →
      (A.connectSum a B b).nextCorner.SameCycle (sumInl a b y) (sumInl a b e) := by
  intro k
  induction k with
  | zero => intro y hy; rw [pow_zero, Equiv.Perm.one_apply] at hy; exact hy ▸ .refl _ _
  | succ k ih =>
    intro y hy
    by_cases hye : y = e
    · exact hye ▸ .refl _ _
    have hcyc : A.nextCorner.SameCycle y e := ⟨(k + 1 : ℕ), by rwa [zpow_natCast]⟩
    have hne : y ≠ A.edge e := fun h =>
      A.not_sameCycle_nextCorner_edge e (h ▸ hcyc).symm
    have h1 : y ≠ a := by
      rcases he with rfl | rfl
      · exact hye
      · rwa [A.edge_edge] at hne
    have h2 : y ≠ A.edge a := by
      rcases he with rfl | rfl
      · exact hne
      · exact hye
    rw [pow_succ, Equiv.Perm.mul_apply] at hy
    refine Equiv.Perm.SameCycle.trans ⟨1, ?_⟩ (ih _ hy)
    rw [zpow_one]
    exact (congrArg (A.connectSum a B b).rot (connectSum_edge_sumInl_of_ne h1 h2)).trans
      (rot_sumInl _)

/-- One step along a region of the first summand stays in one region of a connected sum. -/
theorem sameCycle_connectSum_sumInl_step (d : A.Dart) :
    (A.connectSum a B b).nextCorner.SameCycle (sumInl a b d) (sumInl a b (A.nextCorner d)) := by
  set Q := A.connectSum a B b
  by_cases hda : d = a
  · subst hda
    obtain ⟨k, hk⟩ := (show B.nextCorner.SameCycle (B.nextCorner b) b from
      Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)).exists_nat_pow_eq
    refine (show Q.nextCorner.SameCycle _ (sumInr d b (B.nextCorner b)) from ⟨1, ?_⟩).trans
      ((sameCycle_connectSum_sumInr_of_end (Or.inl rfl) k _ hk).trans ⟨1, ?_⟩)
    · rw [zpow_one]
      exact (congrArg Q.rot connectSum_edge_sumInl_self).trans (rot_sumInr _)
    · rw [zpow_one]
      exact (congrArg Q.rot connectSum_edge_sumInr_self).trans (rot_sumInl _)
  by_cases hde : d = A.edge a
  · subst hde
    obtain ⟨k, hk⟩ := (show B.nextCorner.SameCycle (B.nextCorner (B.edge b)) (B.edge b) from
      Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)).exists_nat_pow_eq
    refine (show Q.nextCorner.SameCycle _ (sumInr a b (B.nextCorner (B.edge b))) from ⟨1, ?_⟩).trans
      ((sameCycle_connectSum_sumInr_of_end (Or.inr rfl) k _ hk).trans ⟨1, ?_⟩)
    · rw [zpow_one]
      exact ((congrArg Q.rot connectSum_edge_sumInl_edge).trans (rot_sumInr _)).trans
        (congrArg (fun x => sumInr a b (B.rot x)) (B.edge_edge b).symm)
    · rw [zpow_one]
      exact ((congrArg Q.rot connectSum_edge_sumInr_edge).trans (rot_sumInl _)).trans
        (congrArg (fun x => sumInl a b (A.rot x)) (A.edge_edge a).symm)
  exact ⟨1, by
    rw [zpow_one]
    exact (congrArg Q.rot (connectSum_edge_sumInl_of_ne hda hde)).trans (rot_sumInl _)⟩

/-- One step along a region of the second summand stays in one region of a connected sum. -/
theorem sameCycle_connectSum_sumInr_step (d : B.Dart) :
    (A.connectSum a B b).nextCorner.SameCycle (sumInr a b d) (sumInr a b (B.nextCorner d)) := by
  set Q := A.connectSum a B b
  by_cases hdb : d = b
  · subst hdb
    obtain ⟨k, hk⟩ := (show A.nextCorner.SameCycle (A.nextCorner a) a from
      Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)).exists_nat_pow_eq
    refine (show Q.nextCorner.SameCycle _ (sumInl a d (A.nextCorner a)) from ⟨1, ?_⟩).trans
      ((sameCycle_connectSum_sumInl_of_end (Or.inl rfl) k _ hk).trans ⟨1, ?_⟩)
    · rw [zpow_one]
      exact (congrArg Q.rot connectSum_edge_sumInr_self).trans (rot_sumInl _)
    · rw [zpow_one]
      exact (congrArg Q.rot connectSum_edge_sumInl_self).trans (rot_sumInr _)
  by_cases hde : d = B.edge b
  · subst hde
    obtain ⟨k, hk⟩ := (show A.nextCorner.SameCycle (A.nextCorner (A.edge a)) (A.edge a) from
      Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)).exists_nat_pow_eq
    refine (show Q.nextCorner.SameCycle _ (sumInl a b (A.nextCorner (A.edge a))) from ⟨1, ?_⟩).trans
      ((sameCycle_connectSum_sumInl_of_end (Or.inr rfl) k _ hk).trans ⟨1, ?_⟩)
    · rw [zpow_one]
      exact ((congrArg Q.rot connectSum_edge_sumInr_edge).trans (rot_sumInl _)).trans
        (congrArg (fun x => sumInl a b (A.rot x)) (A.edge_edge a).symm)
    · rw [zpow_one]
      exact ((congrArg Q.rot connectSum_edge_sumInl_edge).trans (rot_sumInr _)).trans
        (congrArg (fun x => sumInr a b (B.rot x)) (B.edge_edge b).symm)
  exact ⟨1, by
    rw [zpow_one]
    exact (congrArg Q.rot (connectSum_edge_sumInr_of_ne hdb hde)).trans (rot_sumInr _)⟩

/-- A map that sends neighbours along the regions of one code into one region of another sends
regions into regions. -/
theorem sameCycle_map_of_step {D D' : PD} (f : D.Dart → D'.Dart)
    (hf : ∀ d, D'.nextCorner.SameCycle (f d) (f (D.nextCorner d))) {x y : D.Dart}
    (h : D.nextCorner.SameCycle x y) : D'.nextCorner.SameCycle (f x) (f y) := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  induction k with
  | zero => exact .refl _ _
  | succ k ih =>
    refine (ih ⟨k, by rw [zpow_natCast]⟩).trans ?_
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hf _

/-- The summands of a reduced connected sum of codes are reduced. -/
theorem isReduced_of_connectSum (h : (A.connectSum a B b).IsReduced) :
    A.IsReduced ∧ B.IsReduced :=
  ⟨fun c ⟨i, j, hij, hs⟩ => h (Fin.castAdd B.numCrossings c) ⟨i, j, hij,
      sameCycle_map_of_step (sumInl a b) sameCycle_connectSum_sumInl_step hs⟩,
    fun c ⟨i, j, hij, hs⟩ => h (Fin.natAdd A.numCrossings c) ⟨i, j, hij,
      sameCycle_map_of_step (sumInr a b) sameCycle_connectSum_sumInr_step hs⟩⟩

/-- A code isomorphic to a reduced code is reduced. -/
theorem Iso.isReduced {D D' : PD} (h : D.Iso D') (hr : D'.IsReduced) : D.IsReduced := by
  obtain ⟨e, r, hi⟩ := (iso_iff _ _).1 h
  rintro c ⟨i, j, hij, hs⟩
  have hmap := sameCycle_map_of_step (D' := D') hi.dartEquiv (fun d => ⟨1, by
    rw [zpow_one]
    exact (congrArg D'.rot (hi.edge_dartEquiv d)).trans (hi.rot_dartEquiv _)⟩) hs
  rw [hi.dartEquiv_apply, hi.dartEquiv_apply] at hmap
  exact hr (e c) ⟨_, _, fun h' => hij (add_right_cancel h'), hmap⟩

namespace IsDiagramOf

variable {D : PD} {o : D.Orientation}

/-- A reduced alternating code with a crossing is no diagram of the trivial knot. -/
theorem not_unorientedEquivalent_trivialLink
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hD : D.IsDiagramOf o K)
    (hc : D.IsConnected) (hr : D.IsReduced) (ha : D.IsAlternating) (hx : 0 < D.numCrossings) :
    ¬K.UnorientedEquivalent (Knot.trivialLink 1) := by
  rintro ⟨σ, ε, hiso⟩
  obtain ⟨o', ho'⟩ : ∃ o' : D.Orientation,
      D.IsDiagramOf o' ((K.reindex σ).reorient ε) := by
    obtain ⟨o', ho'⟩ := o.exists_reverse
    cases hε : ε 0
    · refine ⟨o, ?_⟩
      convert hD.reindex σ
      ext i t
      rw [Subsingleton.elim i 0]
      simp [Knot.Link.reorient, Knot.Link.flip, hε]
    · refine ⟨o', ?_⟩
      have he : ε = fun _ => true := funext fun i => by rw [Subsingleton.elim i 0, hε]
      rw [he]
      exact (hD.reindex σ).reverse ho'
  obtain ⟨D₀, o₀, hD₀, h0⟩ := KhovanovRozansky.exists_isDiagramOf_unknot
  have hiso' := hiso.trans Knot.trivialLink_one_isotopic_unknot
  have hnr : ¬D.IsReducible := fun h =>
    (isReducible_iff_not_isReduced hD.isPlanar hc).1 h hr
  have := Tait.numCrossings_le_of_isDiagramOf_proved _ _ hiso' D D₀ o' o₀ ho' hD₀ ha hnr
  omega

/-- **A connected reduced alternating diagram of a prime link is prime.** -/
theorem isPrime_of_link_isPrime {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsDiagramOf o L) (hc : D.IsConnected) (hr : D.IsReduced) (ha : D.IsAlternating)
    (hp : L.toSphere.IsPrime) : D.IsPrime := by
  by_contra hnp
  obtain ⟨A, B, a, b, hA, hB, hA0, hB0, hi⟩ := exists_iso_connectSum_of_not_isPrime hc hnp
  obtain ⟨haA, haB⟩ := (hi.isAlternating_iff.2 ha).of_connectSum
  obtain ⟨hrA, hrB⟩ := isReduced_of_connectSum (hi.isReduced hr)
  obtain ⟨n₁, n₂, oA, oB, l₁, l₂, L', hlA, hlB, hsum, hL⟩ :=
    exists_isConnectedSum_of_iso_connectSum hA hi hD
  rcases hp.2 n₁ n₂ l₁ l₂ L' (Knot.Link.unorientedEquivalent_toSphere_iff.2 hL) hsum with
    ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact hlA.not_unorientedEquivalent_trivialLink hA hrA haA hA0 h
  · exact hlB.not_unorientedEquivalent_trivialLink hB hrB haB hB0 h

end IsDiagramOf

end PD

end Diagram
