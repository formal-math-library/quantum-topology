/-
A one-handle between two components of a link gives the diagram a belted tube.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.BeltedTube
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Exchanged
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.FreeStabilised
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.ArcPlaced

/-!
# One handle, one belted tube

A placed diagram of a link gets a belted tube when two components of the link are joined through a
one-handle.  The reversed link has the basepoints as further points, so one of them may be replaced
by two in a free stabilisation.  The tube starts at its centre.

## Main results

* `ComparisonTheorems.HatHomology.exists_isBelted`.
-/

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

open Canon FloerAnalysis FloerAnalysis.Link FloerAnalysis.BP FurtherNotions.KnotFloer

variable {M N : Canon.ClosedOrientedManifold 3} {k l : ℕ}
  {i : N.carrier → M.carrier} {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N.carrier}
  {b : Bool → EuclideanSpace ℝ (Fin 3) → M.carrier} {a : Bool → Fin (l + 1)}
  {L : Knot.Link (𝓡 3) M.carrier (l + 1)} {L' : Knot.Link (𝓡 3) N.carrier l}

/-- **A handle puts a belted tube on a diagram.** -/
theorem exists_isBelted [ConnectedSpace M.carrier] [ConnectedSpace N.carrier]
    (h : IsLinkNeck i G b a L L')
    (hor : ∀ x ∉ G '' ({0} ×ˢ univ), (Manifold.Orientation.ofOther N.orientation).PreservesAt
      (Manifold.Orientation.ofOther M.orientation) i x)
    {P : LinkPointed k} {comp : Fin k → Fin (l + 1)} {U : Set M.carrier}
    {e : P.D.Surface → M.carrier} (hP : P.IsPlacedFor L comp U e) {m : Bool → Fin k}
    (hm : ∀ j, comp (m j) = a j) :
    ∃ (Q : LinkPointed k) (f : OpenPartialHomeomorph P.D.Surface Q.D.Surface)
      (ψ : ℂ → P.D.Surface) (q : Fin (l + 1) → Fin l) (V : Set N.carrier)
      (e' : Q.D.Surface → N.carrier), IsBelted P Q (m true) (m false) f ψ ∧ Surjective q ∧
        q (a true) = q (a false) ∧ Q.IsPlacedFor L' (q ∘ comp) V e' := by
  have hmm : m true ≠ m false := fun e =>
    Bool.noConfusion (h.injective_component ((hm _).symm.trans ((congrArg comp e).trans (hm _))))
  have hwC (j : Fin k) : P.w j ∉ (⋃ i, range (P.D.lower i)) ∪ ⋃ j, range (P.D.upper j) := by
    obtain ⟨j', hj'⟩ := P.range_w.le (mem_range_self j)
    exact hj' ▸ P.D.w_notMem j'
  obtain ⟨W, hW, hfree⟩ := (isPlacedFor_exchange hP).exists_freeStabilised_mapDiffeo (m false)
  obtain ⟨ψ, O, hψ, hψW⟩ := IsFreeDisc.exists_within (exchange hP).D (finite_range (exchange hP).z)
    (hwC (m false)) (by rintro ⟨j, hj⟩; exact hP.w_ne_z _ _ hj.symm) hW
  obtain ⟨Φ, hΦ, -, hQ⟩ := hfree ψ O hψ hψW
  have hΦ' : IsOrientationPreserving M.orientation M.orientation Φ.symm :=
    (Manifold.Orientation.preserves_ofOther_iff _ _ _).1
      ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2 hΦ).diffeomorph_symm
  have hback : (L.reverse.mapDiffeo Φ).mapDiffeo Φ.symm = L.reverse := Knot.Link.ext fun c t =>
    Φ.symm_apply_apply (L.reverse c t)
  have hR := L.reverse_reverse ▸ isPlacedFor_exchange (hback ▸ hQ.mapDiffeo Φ.symm hΦ')
  -- the tube
  set g : Fin k → Fin (k + 1) := update Fin.castSucc (m true) (Fin.last k)
  have hgi : g (m true) = Fin.last k := update_self _ _ _
  have hgj {j : Fin k} (hj : j ≠ m true) : g j = j.castSucc := update_of_ne hj _ _
  have hg : Injective g := fun x y hxy => by
    by_cases hx : x = m true <;> by_cases hy : y = m true
    · rw [hx, hy]
    · rw [hx, hgi, hgj hy] at hxy
      exact absurd hxy.symm (Fin.castSucc_ne_last y)
    · rw [hy, hgi, hgj hx] at hxy
      exact absurd hxy (Fin.castSucc_ne_last x)
    · rw [hgj hx, hgj hy] at hxy
      exact Fin.castSucc_injective k hxy
  obtain ⟨Q, q, V, e', f, d, ν, hf, hdw, hdz, hd, hlo, hup, hQw, hQz, hq, hqa, hQ'⟩ :=
    exists_isPlacedFor_isTube h hor hR (m := fun j => bif j then (m true).castSucc else Fin.last k)
      (Bool.forall_bool.2 ⟨by simp [hm], by simp [hm]⟩) hg fun j => by
        by_cases hj : j = m true
        · rw [hj, hgi]
          exact (Fin.castSucc_ne_last _).symm
        · rw [hgj hj]
          exact (Fin.castSucc_injective k).ne hj
  replace hdw : d true 0 = P.w (m true) := by
    simpa [hmm] using hdw
  replace hdz : d false 0 = P.w (m false) := by
    simpa [hψ.centre] using hdz
  -- a small disc at the second end
  obtain ⟨ρ, hρ, hρψ⟩ : ∃ ρ ∈ Ioc (0 : ℝ) 1,
      ∀ v ∈ ball (0 : ℂ) 1, d false (ρ * v) ∈ ψ '' ball 0 (1 / 2) := by
    have hopen : ψ '' ball 0 (1 / 2) ∈ 𝓝 (d false 0) := by
      refine (hψ.isDisc.isOpen_image isOpen_ball ((ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num))).trans hψ.subset)).mem_nhds ?_
      exact hdz ▸ ⟨0, by simp, hψ.centre⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (((hf.contMDiffOn_disc false).contMDiffAt
      (ball_mem_nhds 0 one_pos)).continuousAt.preimage_mem_nhds hopen)
    refine ⟨min (δ / 2) 1, ⟨lt_min (half_pos hδ) one_pos, min_le_right _ _⟩, fun v hv => hball ?_⟩
    have h0 : 0 ≤ min (δ / 2) 1 := (lt_min (half_pos hδ) one_pos).le
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_mul, Complex.norm_of_nonneg h0]
    nlinarith [min_le_left (δ / 2) 1, norm_nonneg v]
  have hball {v : ℂ} (hv : v ∈ ball (0 : ℂ) 1) : (ρ : ℂ) * v ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_mul, Complex.norm_of_nonneg hρ.1.le]
    nlinarith [norm_nonneg v, hρ.1, hρ.2]
  have hcons {n : ℕ} (c : Circle → P.D.Surface) (γ : Fin n → Circle → P.D.Surface) :
      (range fun i => range (f ∘ (Fin.cons c γ : Fin (n + 1) → Circle → P.D.Surface) i)) =
        insert (range (f ∘ c)) (range fun i => range (f ∘ γ i)) := by
    rw [← Fin.range_cons]
    exact congrArg range (funext (Fin.cases rfl fun _ => rfl))
  refine ⟨Q, f, ψ, q, V, e', ⟨hmm, ⟨_, _, hf.scale hρ, ?_, ?_, ?_, ?_⟩, ⟨O, hψ.isDisc, hψ.subset⟩,
    hψ.centre, ?_, hlo.trans (hcons _ _), hup.trans (hcons _ _), ?_, ?_⟩, hq, hqa, ?_⟩
  · rw [mul_zero, hdw]
  · rw [mul_zero, hdz]
  · rintro _ ⟨v, hv, rfl⟩
    exact hρψ v hv
  · rw [disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ hx
    refine disjoint_left.1 (hd true) (mem_image_of_mem (d true) (hball hv)) ?_
    beta_reduce at hx
    generalize d true (ρ * v) = x at hx ⊢
    rw [hdw]
    rcases hx with ((hx | hx) | ⟨⟨j, rfl⟩, hj⟩) | ⟨j, rfl⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact .inl (.inl (mem_iUnion.2 ⟨j.succ, hj⟩))
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact .inl (.inr (mem_iUnion.2 ⟨j.succ, hj⟩))
    · refine .inr ⟨?_, hj⟩
      by_cases hjm : j = m false
      · exact .inr ⟨Fin.last k, by simp [hψ.centre, hjm]⟩
      · exact .inl ⟨j.castSucc, by simp [hjm]⟩
    · exact .inr ⟨.inr ⟨j.castSucc, by simp⟩, (hP.w_ne_z _ _).symm⟩
  · refine hψ.avoids.mono_right ?_
    rintro x ((hx | hx) | hx)
    exacts [.inl (.inl hx), .inr hx, .inl (.inr hx)]
  · rw [hQw]
    funext j
    by_cases hj : j = m true
    · simp [hj, hgi, hmm]
    · by_cases hj' : j = m false
      · simp [hj', hgj hmm.symm]
      · simp [hgj hj, hj, hj']
  · rw [hQz]
    funext j
    by_cases hj : j = m true
    · simp [hj, hgi]
    · have h1 : Equiv.swap (m true).castSucc (Fin.last k) j.castSucc = j.castSucc :=
        Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective k).ne hj) (Fin.castSucc_ne_last j)
      simp [hgj hj, h1]
  · convert hQ' using 1
    funext j
    by_cases hj : j = m true
    · simp [hj, hgi, hm, hqa]
    · simp [hgj hj]

end ComparisonTheorems.HatHomology
