/-
Variables of tagged arcs are positive Laurent polynomials in an initial cluster.
-/
import Canon.Cluster.SemifieldSeed.PositiveLaurent
import Canon.Lemmas.Cluster.Farey.LaurentLength
import Canon.Lemmas.Cluster.Farey.TaggedSeedRule
import Canon.Lemmas.Cluster.Farey.TaggedStart

/-!
# Positivity for the seeds of a lifted triangulation

The normalised value of a positive Laurent expression is a positive Laurent polynomial in the
values of the darts, the coefficient of a sum being a quotient in the semifield.  Every seed
reachable from a seed of a lifted triangulation is a seed of tagged arcs, whose variables are
normalised lengths.

## Main results

* `Cluster.Farey.clusterVariables_subset_positiveLaurent`: positivity for a seed of a lifted
  triangulation.
-/

open Set Function FareySet FareySet.IdealTriangulation MarkedSurface ClusterAlgebra

namespace Cluster.Farey

namespace Chart

variable {D L P F : Type*} [Field L] {H : Chart D L} [CoefficientSemifield P] [Field F]
  (E : H.Evaluation P F)

/-- A subsemiring with the coefficients and the normalised values of the darts and their inverses
has those of all positive Laurent expressions. -/
theorem IsLaurentPos.normalized_mem {R : Subsemiring F} (hc : ∀ a, E.coeff a ∈ R)
    (hx : ∀ d, E.normalized (H.x d) ∈ R ∧ (E.normalized (H.x d))⁻¹ ∈ R) {z : L}
    (hz : H.IsLaurentPos z) : E.normalized z ∈ R := by
  induction hz with
  | x d => exact (hx d).1
  | x_inv d =>
    have h : E.normalized (H.x d) * E.normalized (H.x d)⁻¹ = 1 := by
      rw [← E.normalized_mul (H.x_mem d) (H.pos.inv_mem (H.x_mem d)),
        mul_inv_cancel₀ (H.x_ne_zero d), E.normalized_mono H.mono.one_mem]
    rw [← inv_eq_of_mul_eq_one_right h]
    exact (hx d).2
  | mono hm => rw [E.normalized_mono hm]; exact R.one_mem
  | @add a b ha hb iha ihb =>
    have h : E.normalized (a + b) =
        E.coeff (E.toP a / (E.toP a + E.toP b)) * E.normalized a +
          E.coeff (E.toP b / (E.toP a + E.toP b)) * E.normalized b := by
      simp only [Evaluation.normalized, E.toF_add ha.mem_pos hb.mem_pos,
        E.toP_add ha.mem_pos hb.mem_pos, map_div]
      have := E.coeff_ne_zero (E.toP a)
      have := E.coeff_ne_zero (E.toP b)
      field_simp
    rw [h]
    exact R.add_mem (R.mul_mem (hc _) iha) (R.mul_mem (hc _) ihb)
  | mul ha hb iha ihb =>
    rw [E.normalized_mul ha.mem_pos hb.mem_pos]
    exact R.mul_mem iha ihb

end Chart

variable {S X C G ι κ : Type*} [TopologicalSpace S] [TopologicalSpace X] [Group G]
  [CircularOrder C] [MulAction G C] [IsFareyAction G C] [MulAction G X] [SimplyConnectedSpace X]
  {p : X → S} {cusp : C → Filter X} {T : FareySet.IdealTriangulation G p cusp ι}
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]

/-- **Positivity for a seed of a lifted triangulation**: every reachable cluster variable is a
positive Laurent polynomial in its cluster. -/
theorem clusterVariables_subset_positiveLaurent (hι : T.HasEnoughEdges) {Y : κ → ArcOrbit C G}
    (hinj : Injective Y) (hY : (T.arcSystem hι).IsTriangulation (range Y))
    {A : SemifieldSeed P F κ} (hB : IsArcMatrix ι p cusp Y A.B) :
    A.clusterVariables ⊆ (A.positiveLaurent : Set F) := by
  obtain ⟨V, e, D, _, H, π, M, E, -, -, -, hco, hR, hseed, -, -, hrot, hx⟩ :=
    exists_start hι hinj hY hB
  have hA : ∀ {z : F}, z ∈ Submonoid.closure (range A.x) →
      z ∈ A.positiveLaurent ∧ z⁻¹ ∈ A.positiveLaurent := fun {z} hz => by
    induction hz using Submonoid.closure_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact ⟨Subsemiring.subset_closure (.inl (.inr ⟨i, rfl⟩)),
        Subsemiring.subset_closure (.inr ⟨i, rfl⟩)⟩
    | one => simp [A.positiveLaurent.one_mem]
    | mul a b _ _ ha hb =>
      rw [mul_inv]
      exact ⟨A.positiveLaurent.mul_mem ha.1 hb.1, A.positiveLaurent.mul_mem ha.2 hb.2⟩
  have hvar : ∀ α : (T.arcSystem hι).Tagged, M.taggedVar E α ∈ A.positiveLaurent := fun α => by
    obtain ⟨s, hi, hs, ha⟩ := α.arc.exists_mk
    rw [CuspModel.taggedVar, M.arcVar_eq E α.notched (congrArg Subtype.val ha)]
    clear hi ha
    induction s using Sym2.ind with
    | _ u v =>
      rw [CuspModel.pairVar_mk]
      refine (H.isLaurentPos_length hrot M.base (M.apart ?_)).normalized_mem E
        (fun a => ?_) fun d => hA (hx d)
      · simpa using hs.1
      · rw [hco]
        exact Subsemiring.subset_closure (.inl (.inl ⟨a, rfl⟩))
  intro z hz
  simp only [SemifieldSeed.clusterVariables, mem_iUnion, mem_range] at hz
  obtain ⟨U, hU, i, rfl⟩ := hz
  suffices key : ∃ lab : κ → (T.arcSystem hι).Tagged, M.IsTaggedSeed E lab U by
    obtain ⟨lab, h⟩ := key
    rw [h.cluster_eq]
    exact hvar _
  clear i
  induction (hU : A.Reachable U) with
  | refl => exact ⟨_, hseed⟩
  | tail _ hstep ih =>
    obtain ⟨k, rfl⟩ := hstep
    obtain ⟨lab, h⟩ := ih
    obtain ⟨γ, ⟨hne, hmax⟩, -⟩ :=
      (T.hasFlips_arcSystem hι).existsUnique_taggedFlip h.isLabelling.1 h.isLabelling.2 k
    exact ⟨_, h.mutate hR hco hne hmax⟩

end Cluster.Farey
