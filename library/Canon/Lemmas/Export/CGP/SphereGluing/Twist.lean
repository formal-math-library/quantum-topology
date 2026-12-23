/-
The surgery on the great circle with framing `±1`, and framings under full twists.
-/
import Canon.Lemmas.Kirby.TwistLinking
import Canon.Lemmas.Knot.BorromeanSplitUnion
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Manifold3.UnknotTwistSurgery

/-!
# The blow-down circle

* `Export.SphereGluing.isSurgeryMap_circleTwist`: for `ε = ±1` the full twists `-ε` exhibit the
  3-sphere as the surgery on the great circle framed `ε`.
* `Export.SphereGluing.sphereLinkingNumber_corePair_twistTube`: the framing of a twisted tube.
-/

open scoped Manifold ContDiff
open Metric Knot Knot.SphereTube Manifold3 Manifold3.UnknotSurgery

noncomputable section

namespace Export.SphereGluing

/-- A point of the standard tube twisted `ε` times, off the core, is sent by `-ε` full twists to
the point of the standard tube with the coordinates of the new solid torus. -/
theorem fullTwistSphere_tube {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (i : Fin 1) (t u θ : ℝ) :
    Kirby.fullTwistSphere (-ε) (tube ε i (θ + (ε : ℝ) * t,
        Complex.exp ((u : ℂ) + ((-t : ℝ) : ℂ) * Complex.I))) =
      tubeMap 0 ((ε : ℝ) * t, Complex.exp ((u : ℂ) + ((((ε : ℝ) * θ) : ℝ) : ℂ) * Complex.I)) := by
  have hεε : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hm := (tube ε).mem_complement i (θ + (ε : ℝ) * t)
    (Complex.exp_ne_zero ((u : ℂ) + ((-t : ℝ) : ℂ) * Complex.I))
  rw [Kirby.fullTwistSphere_eq_twistMap (-ε) ⟨_, hm⟩]
  have h : twistMap (- -ε) ⟨_, hm⟩ = twistMap ε ⟨_, hm⟩ := by rw [neg_neg]
  rw [h]
  refine twistMap_eq_tubeMap ε _ ((ε : ℝ) * t) u ((ε : ℝ) * θ) ?_
  change (tube ε) i _ = tubeMap 0 _
  rw [show tube ε = (tube 0).twist fun _ => ε from tube_eq_twist ε, Tube.twist_apply_exp]
  change tubeMap 0 _ = tubeMap 0 _
  have hb : -t + (ε : ℝ) * (θ + (ε : ℝ) * t) = (ε : ℝ) * θ := by linear_combination t * hεε
  rw [hb, show (ε : ℝ) * (ε * θ) + ε * t = θ + ε * t by linear_combination θ * hεε]

/-- **The 3-sphere is surgery on the great circle framed `±1`**, by full twists about it. -/
theorem isSurgeryMap_circleTwist {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    IsSurgeryMap (Manifold.sphereOrientation 3) (tube ε) 0 1 (Manifold.sphereOrientation 3)
      (Kirby.fullTwistSphere (-ε)) := by
  have hεε : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hfun : (fun y : greatCircle.complement => Kirby.fullTwistSphere (-ε) y) = twistMap ε :=
    funext fun y => by rw [Kirby.fullTwistSphere_eq_twistMap, neg_neg]
  have hneg : ε ≠ 1 → ε = -1 := fun h => hε.resolve_left h
  let h : Fin 1 → ℝ × ℂ → S3 := fun i p => if ε = 1 then tube 0 i p else (tube 0).rev i p
  have h1 : ∀ i, (ε = 1 ∧ h i = tube 0 i) ∨ (ε = -1 ∧ h i = (tube 0).rev i) := fun i => by
    by_cases e : ε = 1
    · exact Or.inl ⟨e, funext fun p => if_pos e⟩
    · exact Or.inr ⟨hneg e, funext fun p => if_neg e⟩
  refine ⟨inferInstance, fun i => preserves_sphereOrientation ε i, h, fun _ => -1, fun _ => ε,
    ?_, ?_, ⟨(Manifold.sphereOrientation 3).restrictOpens _,
      Manifold.Orientation.restrictOpens_preserves _ _, ?_⟩, fun i => ?_, fun i => ?_, ?_,
    fun i => by simp, ?_, ?_, ?_⟩
  · rw [hfun]
    exact isOpenEmbedding_twistMap ε
  · rw [hfun]
    exact contMDiff_twistMap ε
  · rw [hfun]
    exact twistMap_preserves ε _
  · rcases h1 i with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact (tube 0).contMDiff_self i
    · exact (tube 0).rev.contMDiff_self i
  · rcases h1 i with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact preserves_sphereOrientation 0 i
    · exact Knot.Tube.rev_preserves (preserves_sphereOrientation 0 i)
  · rw [hfun]
    refine Set.eq_univ_of_forall fun x => ?_
    have hx := Set.mem_univ x
    rw [← range_twistMap_union_range_tubeMap ε] at hx
    rcases hx with hx | ⟨p, hp⟩
    · exact Or.inl hx
    · refine Or.inr ?_
      rcases h1 0 with ⟨-, e⟩ | ⟨-, e⟩
      · exact Set.mem_iUnion.2 ⟨0, p, by rw [e]; exact hp⟩
      · refine Set.mem_iUnion.2 ⟨0, (-p.1, starRingEnd ℂ p.2), ?_⟩
        rw [e]
        change tubeMap 0 (- -p.1, starRingEnd ℂ (starRingEnd ℂ p.2)) = x
        rwa [neg_neg, Complex.conj_conj]
  · intro i y t u θ hy
    have hy' : (y : S3) = tube ε i (θ + (ε : ℝ) * t,
        Complex.exp ((u : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := by
      rw [hy]
      simp
    rw [hy', fullTwistSphere_tube hε]
    rcases h1 i with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e]
    · simp only [Int.cast_one, one_mul]
      rfl
    · rw [Knot.Tube.rev_apply, ← Complex.exp_conj]
      change tubeMap 0 _ = tubeMap 0 _
      simp
  · intro i j t t' w w' e
    rcases h1 i with ⟨he, ei⟩ | ⟨he, ei⟩ <;> rcases h1 j with ⟨he', ej⟩ | ⟨he', ej⟩ <;>
      rw [ei, ej] at e
    · exact (tube 0).injective e
    · omega
    · omega
    · exact (tube 0).rev.injective e
  · rintro i t ⟨y, hy⟩
    have hy' : twistMap ε y = h i (t, 0) := (congrFun hfun y).symm.trans hy
    have hm := twistMap_mem_complement ε y
    rw [hy', Link.mem_complement] at hm
    rcases h1 i with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hm
    · exact hm i t ((tube 0).core i t).symm
    · refine hm i (-t) ?_
      rw [Knot.Tube.rev_apply, map_zero]
      exact ((tube 0).core i (-t)).symm

variable {n n' : ℕ} {M : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The curve at a fixed disc coordinate of a solid torus, as a knot. -/
def tubeCurveAt (T : Tube M) (a : Fin n) (w : ℂ) :
    Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 where
  isManifold := M.isManifold
  t2Space := M.t2Space
  toFun _ t := T a (t, w)
  contMDiff' _ := Tube.contMDiff_comp_curve (T.contMDiff a) contDiff_id contDiff_const
  periodic' _ t := T.periodic a t _
  mfderiv_ne_zero' _ t :=
    Tube.mfderiv_comp_ne_zero (T.contMDiff a) (hasDerivAt_id t) (hasDerivAt_const t w)
      (Or.inl one_ne_zero) (T.mfderiv_injective a _)
  injective' _ _ _ _ h := ⟨Subsingleton.elim _ _, (T.injective h).2.2⟩

/-- The parallel of another component links a component as its core does. -/
theorem sphereLinkingNumber_component_parallel (T : Tube M) {a k : Fin n} (ha : a ≠ k)
    (P : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) (hP0 : ∀ t, P 0 t = M k t)
    (hP1 : ∀ t, P 1 t = T a (t, 1)) :
    P.sphereLinkingNumber 0 1 = M.sphereLinkingNumber k a := by
  let ek : Fin 1 ↪ Fin n := ⟨fun _ => k, fun _ _ _ => Subsingleton.elim _ _⟩
  have hd : ∀ (w : ℂ) (i j : Fin 1) (s t : ℝ),
      M.sublink ek i s ≠ tubeCurveAt T a w j t := fun w i j s t h =>
    ha (T.injective (((T.core k s).trans h : T k (s, 0) = T a (t, w)))).1.symm
  let F : ℝ → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 := fun u =>
    (M.sublink ek).union (tubeCurveAt T a (u : ℂ)) (hd _)
  have hiso : (F 0).IsotopicB (F 1) := ⟨F, fun i => by
    refine Fin.addCases (m := 1) (n := 1) (fun i => ?_) (fun j => ?_) i
    · have : (fun p : ℝ × ℝ => F p.1 (Fin.castAdd 1 i) p.2) = fun p => M k p.2 :=
        funext fun p => Link.union_castAdd _ _ _ i p.2
      rw [this]
      exact (M.contMDiff k).comp contMDiff_snd
    · have : (fun p : ℝ × ℝ => F p.1 (Fin.natAdd 1 j) p.2) = fun p => T a (p.2, (p.1 : ℂ)) :=
        funext fun p => Link.union_natAdd _ _ _ j p.2
      rw [this]
      exact (T.contMDiff a).comp
        (contMDiff_snd.prodMk (Complex.ofRealCLM.contMDiff.comp contMDiff_fst)), rfl, rfl⟩
  have e1 : F 1 = P := Link.ext fun i t => by
    refine Fin.addCases (m := 1) (n := 1) (fun i => ?_) (fun j => ?_) i
    · obtain rfl := Subsingleton.elim i 0
      exact (Link.union_castAdd _ _ _ (0 : Fin 1) t).trans (hP0 t).symm
    · obtain rfl := Subsingleton.elim j 0
      refine (Link.union_natAdd _ _ _ (0 : Fin 1) t).trans ?_
      exact (congrArg (fun w => T a (t, w)) Complex.ofReal_one).trans (hP1 t).symm
  let f : Fin 2 ↪ Fin n := ⟨![k, a], fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩
  have e0 : F 0 = M.sublink f := Link.ext fun i t => by
    refine Fin.addCases (m := 1) (n := 1) (fun i => ?_) (fun j => ?_) i
    · obtain rfl := Subsingleton.elim i 0
      exact Link.union_castAdd _ _ _ (0 : Fin 1) t
    · obtain rfl := Subsingleton.elim j 0
      refine (Link.union_natAdd _ _ _ (0 : Fin 1) t).trans ?_
      show T a (t, ((0 : ℝ) : ℂ)) = M a t
      rw [Complex.ofReal_zero, T.core]
  have := hiso.sphereLinkingNumber_eq 0 1
  rw [e0, e1, Link.sphereLinkingNumber_sublink] at this
  exact this.symm

set_option maxHeartbeats 1000000 in
/-- **The framing of a twisted tube.** Full twists about a component that is the great circle
change the linking number of another component with its parallel by the number of twists times
the square of its linking number with the circle. -/
theorem sphereLinkingNumber_corePair_twistTube (T : Tube M) {k : Fin n}
    (hk : ∀ t, (M k t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'} {ι : Fin n' → Fin n}
    (hι : ∀ i, ι i ≠ k) {m : ℤ} (T' : Tube L')
    (hT' : ∀ i p, T' i p = Kirby.fullTwistSphere m (T (ι i) p)) (i : Fin n') :
    (T'.corePair i).sphereLinkingNumber 0 1 = (T.corePair (ι i)).sphereLinkingNumber 0 1 +
      m * M.sphereLinkingNumber (ι i) k ^ 2 := by
  let ek : Fin 1 ↪ Fin n := ⟨fun _ => k, fun _ _ _ => Subsingleton.elim _ _⟩
  have hd : ∀ (j : Fin 2) (l : Fin 1) s t, T.corePair (ι i) j s ≠ M.sublink ek l t :=
    fun j l s t h => hι i (T.injective ((h.trans (T.core k t).symm :
      T (ι i) (s, ((j : ℕ) : ℂ)) = T k (t, 0)))).1
  let N := (T.corePair (ι i)).union (M.sublink ek) hd
  have hN : ∀ j : Fin 2, ∀ t, N (Fin.castAdd 1 j) t = T.corePair (ι i) j t := fun j t =>
    Link.union_castAdd _ _ _ j t
  have hNk : ∀ t, N (Fin.natAdd 2 0) t = M k t := fun t => Link.union_natAdd _ _ _ 0 t
  have h := Kirby.sphereLinkingNumber_fullTwist (M := N) (k := Fin.natAdd 2 0)
    (fun t => by rw [hNk]; exact hk t) (L' := T'.corePair i)
    (ι := Fin.castAdd 1) (fun j => by simp [Fin.ext_iff]; omega)
    (Fin.castAdd_injective 2 1) (m := m) (fun j t => by
      rw [hN]
      show (T' i (t, ((j : ℕ) : ℂ)) : EuclideanSpace ℝ (Fin 4)) = _
      rw [hT', Kirby.coe_fullTwistSphere]
      rfl) (i := 0) (j := 1) (by decide)
  let c : Fin 2 ↪ Fin (2 + 1) := ⟨Fin.castAdd 1, Fin.castAdd_injective 2 1⟩
  have e01 : N.sphereLinkingNumber (Fin.castAdd 1 0) (Fin.castAdd 1 1) =
      (T.corePair (ι i)).sphereLinkingNumber 0 1 := by
    have e : N.sublink c = T.corePair (ι i) := Link.ext fun j t => hN j t
    rw [← e, Link.sphereLinkingNumber_sublink]
    rfl
  have hak : ι i ≠ k := hι i
  let f : Fin 2 ↪ Fin n := ⟨![ι i, k], fun a b h => by
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  let g₀ : Fin 2 ↪ Fin (2 + 1) := ⟨![Fin.castAdd 1 0, Fin.natAdd 2 0], by decide⟩
  have e0k : N.sphereLinkingNumber (Fin.castAdd 1 0) (Fin.natAdd 2 0) =
      M.sphereLinkingNumber (ι i) k := by
    have e : N.sublink g₀ = M.sublink f := Link.ext fun j t => by
      fin_cases j
      · show N (Fin.castAdd 1 0) t = M (ι i) t
        rw [hN, Tube.corePair_zero]
      · exact hNk t
    have := congrArg (fun l => Link.sphereLinkingNumber l 0 1) e
    simp only [Link.sphereLinkingNumber_sublink] at this
    exact this
  let g₁ : Fin 2 ↪ Fin (2 + 1) := ⟨![Fin.natAdd 2 0, Fin.castAdd 1 1], by decide⟩
  have ek1 : N.sphereLinkingNumber (Fin.natAdd 2 0) (Fin.castAdd 1 1) =
      M.sphereLinkingNumber k (ι i) := by
    rw [show (Fin.natAdd 2 (0 : Fin 1)) = g₁ 0 from rfl,
      show (Fin.castAdd 1 (1 : Fin 2)) = g₁ 1 from rfl, ← Link.sphereLinkingNumber_sublink]
    refine sphereLinkingNumber_component_parallel T hak _ (fun t => hNk t) fun t => ?_
    show N (Fin.castAdd 1 1) t = _
    rw [hN]
    show T (ι i) (t, (((1 : Fin 2) : ℕ) : ℂ)) = _
    simp
  rw [e01, e0k, ek1, Link.sphereLinkingNumber_symm M k (ι i)] at h
  rw [h]
  ring

end Export.SphereGluing
