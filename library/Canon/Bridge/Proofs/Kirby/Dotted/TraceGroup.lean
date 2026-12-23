/-
The fundamental group of a hollowed trace: the hollow ball's, with the attaching circles killed.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.ClosingGroup
import Canon.Lemmas.FundamentalGroup.HandleUnion
import Canon.Lemmas.Kirby.DottedBasic

/-!
# The fundamental group of a hollowed trace

For continuous, jointly injective attaching maps in the hollow ball, the hollowed trace is the
hollow ball with handles of index two: a homomorphism from the fundamental group of the hollow
ball extends to it exactly when it kills the attaching circles, and then in one way.

## Main results

* `Kirby.Trace.isHandleUnion_hollow`: the hollowed trace as a union with handles.
* `Kirby.Trace.natCard_hom_hollow`: the homomorphisms from its fundamental group, counted.
-/

open Set Metric Topology
open scoped Manifold

noncomputable section

namespace Kirby.Trace

variable {m : ℕ}
  (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  (S : Set ℂ) (ε : ℝ)

/-- The hollow ball in the hollowed trace. -/
def hollowIncl : C(hollowBall S ε, hollow t S ε) :=
  ⟨fun p => ⟨ball t ⟨p.1, mem_closedBall_zero_iff.2 p.2.1⟩,
      fun q hq => by rw [ball_injective t hq]; exact p.2⟩,
    ((continuous_ball t).comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩

variable {t S ε}
  (ht : ∀ i p, ((t i p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 4)) ∈ hollowBall S ε)

include ht in
/-- The handles lie in the hollowed trace. -/
theorem handle_mem_hollow (j : Fin m) (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    handle t j q ∈ hollow t S ε := by
  rw [hollow_eq_image t S ε ht]
  exact ⟨_, Or.inr ⟨(j, q), rfl⟩, rfl⟩

/-- A handle in the hollowed trace. -/
def hollowHandle (j : Fin m) : C(closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1, hollow t S ε) :=
  ⟨fun q => ⟨handle t j q, handle_mem_hollow ht j q⟩, (continuous_handle t j).subtype_mk _⟩

include ht

/-- **The hollowed trace is the hollow ball with handles of index two.** -/
theorem isHandleUnion_hollow (htc : ∀ i, Continuous (t i))
    (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q) {att : Fin m → C(Circle, hollowBall S ε)}
    (hatt : ∀ j (a : Circle), (att j a : EuclideanSpace ℝ (Fin 4)) = t j (a, ⟨0, by simp⟩)) :
    FundamentalGroup.IsHandleUnion (hollowIncl t S ε) (hollowHandle ht) att := by
  have := t2Space t htc
  have hhinj : ∀ j k q q', handle t j q = handle t k q' → j = k ∧ q = q' := fun j k q q' hq => by
    rcases (handle_eq_handle_iff t).1 hq with hq | ⟨h1, h2, h3⟩
    · exact hq
    · rw [attach_of_norm_eq_one t (q := (j, q)) h1, attach_of_norm_eq_one t (q := (k, q')) h2] at h3
      obtain ⟨rfl, h4⟩ := hinj _ _ _ _ (Subtype.ext (Subtype.mk.inj h3))
      obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h4
      exact ⟨rfl, Prod.ext (Subtype.ext (Subtype.mk.inj h5)) h6⟩
  refine ⟨?_, fun j => ?_, fun x => ?_, fun j q => ⟨?_, fun hq => ?_⟩,
    fun j k q q' hq => (hhinj j k q q' (congrArg Subtype.val hq)).1, fun j a q hq1 hq2 => ?_⟩
  · have := isCompact_iff_compactSpace.1 ((isCompact_closedBall _ 1).of_isClosed_subset
      (isClosed_hollowBall S ε) fun p hp => mem_closedBall_zero_iff.2 hp.1)
    exact (hollowIncl t S ε).continuous.isClosedEmbedding fun p q hpq =>
      Subtype.ext (Subtype.mk.inj (ball_injective t (congrArg Subtype.val hpq)))
  · exact (hollowHandle ht j).continuous.isClosedEmbedding fun q q' hq =>
      (hhinj j j q q' (congrArg Subtype.val hq)).2
  · obtain ⟨p, hp⟩ | ⟨j, q, hq⟩ := exists_ball_or_handle t x.1
    · exact Or.inl ⟨⟨p.1, x.2 p hp⟩, Subtype.ext hp⟩
    · exact Or.inr ⟨j, q, Subtype.ext hq⟩
  · rintro ⟨p, hp⟩
    exact ((ball_eq_handle_iff t).1 (congrArg Subtype.val hp)).1
  · refine ⟨⟨_, ht j (⟨q.1.1, mem_sphere_zero_iff_norm.2 hq⟩, q.2)⟩, Subtype.ext ?_⟩
    exact (ball_tube t j _ q.2).trans (congrArg (handle t j) (Prod.ext (Subtype.ext rfl) rfl))
  · refine Subtype.ext ((congrArg (ball t) (Subtype.ext (hatt j a))).trans
      ((ball_tube t j a _).trans (congrArg (handle t j) ?_)))
    exact Prod.ext (Subtype.ext hq1.symm) (Subtype.ext hq2.symm)

/-- **The homomorphisms from the group of the hollowed trace** are those from the group of the
hollow ball that kill the attaching circles. -/
theorem natCard_hom_hollow [PathConnectedSpace (hollowBall S ε)] (htc : ∀ i, Continuous (t i))
    (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q) {att : Fin m → C(Circle, hollowBall S ε)}
    (hatt : ∀ j (a : Circle), (att j a : EuclideanSpace ℝ (Fin 4)) = t j (a, ⟨0, by simp⟩))
    (G : Type*) [Group G] (b : hollowBall S ε) :
    Nat.card (FundamentalGroup (hollow t S ε) (hollowIncl t S ε b) →* G) =
      Nat.card {f : FundamentalGroup (hollowBall S ε) b →* G //
        ∀ j, FundamentalGroup.KillsLoop f (att j)} := by
  have hu := isHandleUnion_hollow ht htc hinj hatt
  refine Nat.card_eq_of_bijective (fun φ => ⟨φ.comp (FundamentalGroup.map (hollowIncl t S ε) b),
    fun j => (hu.killsLoop_comp φ j).comp_map (hollowIncl t S ε)⟩) ⟨fun φ φ' h => ?_, fun f => ?_⟩
  · exact hu.monoidHom_ext (congrArg Subtype.val h)
  · obtain ⟨φ, hφ⟩ := hu.exists_monoidHom f.1 f.2
    exact ⟨φ, Subtype.ext hφ⟩

end Kirby.Trace

end
