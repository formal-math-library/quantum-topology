import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Frames

/-!
# Members are determined by their graphs

A submanifold of `ℝ^N` with a `θ`-structure is determined by its points in `ℝ^∞` with their tangent
planes and structures, which do not change when a last coordinate is added.  A long manifold
straight beyond its outer cuts is determined by the part between them.

## Main results

* `CobordismProgram.Topological.memberGraph_stabilise`
* `CobordismProgram.Topological.eq_of_cutGraph_eq`
-/

open Set CobordismProgram.Submanifolds CobordismProgram.CutsResolution
open CobordismProgram.Stages CobordismProgram.Theta TopCat

noncomputable section

namespace CobordismProgram.Topological

variable {d N p : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

variable {μ μ' : Member (kind θ N)}

/-- Where a member is admissible, its graph determines it. -/
theorem eq_some_of_memberGraph_subset {e e' : EuclideanSpace ℝ (Fin N)} {y : (kind θ N).Value}
    (h : ∀ z, (finiteCoordinates N e, z) ∈ memberGraph θ μ →
      (finiteCoordinates N e', z) ∈ memberGraph θ μ') (hy : μ e = some y)
    (ha : (kind θ N).IsAdmissible (tangentSpan (carrier μ) e) y) : μ' e' = some y := by
  obtain ⟨e'', y', hy', he, h₁, -, h₃⟩ :=
    h (valueFrame ha) ⟨e, y, hy, rfl, rfl, rfl, fun _ ↦ rfl⟩
  obtain rfl := finiteCoordinates_injective N he
  exact hy'.trans (congrArg some (Prod.ext h₁.symm (funext fun m ↦
    finiteCoordinates_injective N (DFunLike.coe_injective (h₃ m).symm))))

/-- The coordinates in `ℝ^∞` do not change when a last coordinate is added. -/
theorem finiteCoordinates_inclSucc (e : EuclideanSpace ℝ (Fin N)) :
    finiteCoordinates (N + 1) (inclSucc N e) = finiteCoordinates N e := by
  refine Finsupp.ext fun i ↦ ?_
  rw [finiteCoordinates_apply, finiteCoordinates_apply]
  rcases lt_trichotomy i N with h | rfl | h
  · rw [dif_pos h, dif_pos (h.trans (Nat.lt_succ_self N))]
    exact inclSucc_castSucc e ⟨i, h⟩
  · rw [dif_neg (lt_irrefl i), dif_pos (Nat.lt_succ_self i)]
    exact inclSucc_last e
  · rw [dif_neg h.not_gt, dif_neg (by omega)]

/-- Adding a last coordinate does not change the graph. -/
theorem memberGraph_stabilise (μ : Member (kind θ N)) :
    memberGraph θ (stabilise θ N μ) = memberGraph θ μ := by
  have hT : ∀ e, (tangentSpan (carrier (stabilise θ N μ)) (inclSucc N e)).map
      (finiteCoordinates (N + 1)) = (tangentSpan (carrier μ) e).map (finiteCoordinates N) := by
    intro e
    rw [stabilise, carrier_pushMember projSucc_inclSucc, tangentSpan_image projSucc_inclSucc,
      ← Submodule.map_comp]
    exact congrArg (Submodule.map · _) (LinearMap.ext finiteCoordinates_inclSucc)
  have hy : ∀ e, stabilise θ N μ (inclSucc N e) = (μ e).map (stabValue θ N) :=
    pushMember_apply_incl projSucc_inclSucc μ
  ext z
  constructor
  · rintro ⟨e', y', hy', he, h₁, h₂, h₃⟩
    have he' : e' ∈ carrier (stabilise θ N μ) := by
      show (stabilise θ N μ e').isSome = true
      rw [hy']
      rfl
    rw [stabilise, carrier_pushMember projSucc_inclSucc] at he'
    obtain ⟨e, -, rfl⟩ := he'
    obtain ⟨y, hye, rfl⟩ := Option.map_eq_some_iff.1 ((hy e).symm.trans hy')
    exact ⟨e, y, hye, he.trans (finiteCoordinates_inclSucc e), h₁, h₂.trans (hT e), fun m ↦
      (h₃ m).trans (congrArg _ (finiteCoordinates_inclSucc (y.2 m)))⟩
  · rintro ⟨e, y, hye, he, h₁, h₂, h₃⟩
    exact ⟨inclSucc N e, stabValue θ N y, (hy e).trans (congrArg _ hye),
      he.trans (finiteCoordinates_inclSucc e).symm, h₁, h₂.trans (hT e).symm, fun m ↦
        (h₃ m).trans (congrArg _ (finiteCoordinates_inclSucc (y.2 m)).symm)⟩

variable {x x' : (Fin (p + 1) → ℝ) × Member (kind θ (N + 1))}

/-- Adding a last coordinate does not change the part between the outer cuts. -/
theorem cutGraph_stabilise (x : (Fin (p + 1) → ℝ) × Member (kind θ (N + 1))) :
    cutGraph θ (x.1, stabilise θ (N + 1) x.2) = cutGraph θ x := by
  rw [cutGraph, memberGraph_stabilise]
  rfl

/-- The part between the outer cuts gives the values of a straight member. -/
theorem IsStraight.eq_some_of_cutGraph_eq (hs : IsStraight x) (hs' : IsStraight x')
    (hm : Monotone x.1) (hx : ∀ e (h : e ∈ carrier x.2),
      (kind θ (N + 1)).IsAdmissible (tangentSpan (carrier x.2) e) ((x.2 e).get h))
    (h : cutGraph θ x = cutGraph θ x') {e : EuclideanSpace ℝ (Fin (N + 1))}
    {y : (kind θ (N + 1)).Value} (hy : x.2 e = some y) : x'.2 e = some y := by
  have h₁ : x.1 = x'.1 := (Prod.ext_iff.1 h).1
  obtain ⟨c, hc₁, hc₂, hc, hc'⟩ : ∃ c, x.1 0 ≤ e 0 + c ∧ e 0 + c ≤ x.1 (Fin.last p) ∧
      x.2 (e + EuclideanSpace.single 0 c) = x.2 e ∧
        x'.2 (e + EuclideanSpace.single 0 c) = x'.2 e := by
    rcases le_total (e 0) (x.1 0) with h₀ | h₀
    · have hc : e 0 + (x.1 0 - e 0) = x.1 0 := by ring
      exact ⟨x.1 0 - e 0, hc.ge, hc.le.trans (hm (Fin.zero_le _)), hs e _ (.inl ⟨h₀, hc.le⟩),
        hs' e _ (.inl ⟨h₁ ▸ h₀, h₁ ▸ hc.le⟩)⟩
    rcases le_total (x.1 (Fin.last p)) (e 0) with h₂ | h₂
    · have hc : e 0 + (x.1 (Fin.last p) - e 0) = x.1 (Fin.last p) := by ring
      exact ⟨x.1 (Fin.last p) - e 0, (hm (Fin.zero_le _)).trans hc.ge, hc.le,
        hs e _ (.inr ⟨h₂, hc.ge⟩), hs' e _ (.inr ⟨h₁ ▸ h₂, h₁ ▸ hc.ge⟩)⟩
    · have h0 : e + EuclideanSpace.single 0 (0 : ℝ) = e := by
        ext i
        by_cases hi : i = 0 <;> simp [hi]
      exact ⟨0, by simpa using h₀, by simpa using h₂, congrArg x.2 h0, congrArg x'.2 h0⟩
  rw [← hc']
  rw [← hc] at hy
  have hmem : e + EuclideanSpace.single 0 c ∈ carrier x.2 := by
    show (x.2 _).isSome = true
    rw [hy]
    rfl
  have ht : GMTW.time (finiteCoordinates (N + 1) (e + EuclideanSpace.single 0 c)) = e 0 + c := by
    rw [GMTW.time, finiteCoordinates_apply, dif_pos (Nat.succ_pos N)]
    simp
  refine eq_some_of_memberGraph_subset (fun z hz ↦ ?_) hy
    (Option.some_injective _ ((Option.some_get hmem).trans hy) ▸ hx _ hmem)
  have : (finiteCoordinates (N + 1) (e + EuclideanSpace.single 0 c), z) ∈ (cutGraph θ x).2 :=
    ⟨hz, by rw [mem_ofPred_eq, ht]; exact ⟨hc₁, hc₂⟩⟩
  rw [h] at this
  exact this.1

/-- **The part between the outer cuts determines a member that is straight beyond them.** -/
theorem eq_of_cutGraph_eq (hs : IsStraight x) (hs' : IsStraight x') (hm : Monotone x.1)
    (hx : ∀ e (h : e ∈ carrier x.2),
      (kind θ (N + 1)).IsAdmissible (tangentSpan (carrier x.2) e) ((x.2 e).get h))
    (hx' : ∀ e (h : e ∈ carrier x'.2),
      (kind θ (N + 1)).IsAdmissible (tangentSpan (carrier x'.2) e) ((x'.2 e).get h))
    (h : cutGraph θ x = cutGraph θ x') : x = x' := by
  have h₁ : x.1 = x'.1 := (Prod.ext_iff.1 h).1
  refine Prod.ext h₁ (funext fun e ↦ ?_)
  rcases he : x.2 e with _ | y
  · rcases he' : x'.2 e with _ | y
    · rfl
    · exact he.symm.trans (hs'.eq_some_of_cutGraph_eq hs (h₁ ▸ hm) hx' h.symm he')
  · exact (hs.eq_some_of_cutGraph_eq hs' hm hx h he).symm

end CobordismProgram.Topological
