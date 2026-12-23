/-
The boundary of the hollowed trace is surgery on the whole link, the dots read as framings zero.
-/
import Canon.Bridge.Proofs.Kirby.DotTorus
import Canon.Lemmas.Kirby.DottedBasic
import Canon.Lemmas.Kirby.TraceBoundary
import Canon.Lemmas.Knot.SphereFramingLinking

/-!
# The boundary of a handlebody with dots

Let `T` be a tube of a framed link whose solid tori at the components with a dot are
`{‖w - c i‖ ≤ ε}`.  The boundary of the trace of the other components, hollowed out at the flat
discs, is the boundary of the trace of all components, for a tube whose parallels have the
framings as linking numbers: on a component with a dot the solid torus `‖w - c i‖ = ε` in the ball
takes the place of the part `D² × ∂D²` of a handle.

## Main results

* `Kirby.Trace.exists_tube_homeomorph_hollowBoundary`
-/

open scoped Manifold ContDiff
open Set Metric Topology

noncomputable section

namespace Kirby.Trace

variable {n m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {d : Set (Fin n)} {T : Knot.Tube L.toLink} {c : Fin n → ℂ} {ε : ℝ} {f : Fin m ↪ Fin n}

/-- The homeomorphism, from coordinates on the solid tori of the dots which fit the tube. -/
private theorem nonempty_homeomorph_hollowBoundary (hε : 0 < ε)
    (hlt : ∀ a ∈ c '' d, ‖a‖ + ε < 1)
    (hsep : ∀ a ∈ c '' d, ∀ b ∈ c '' d, a ≠ b → 2 * ε < ‖a - b‖) (hf : range f = dᶜ)
    (hdot : ∀ i ∈ d, T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ‖secondCoord x - c i‖ ≤ ε})
    (hcd : ∀ i ∈ d, ∀ i' ∈ d, c i = c i' → i = i') {T' : Knot.Tube L.toLink}
    (hT'u : ∀ i ∉ d, T' i = T i)
    (hcl : ∀ i ∈ d, T' i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ‖secondCoord x - c i‖ ≤ ε})
    (σ : d → closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle)
    (hσp : ∀ (i : d) (u v : Circle),
      overDisc (((σ i (SolidTorusExtension.circleToDisc u, v)).1 : ℂ),
          c i + ε * ((σ i (SolidTorusExtension.circleToDisc u, v)).2 : ℂ)) =
        (T' i (Complex.arg (u : ℂ), (v : ℂ)) : EuclideanSpace ℝ (Fin 4)))
    (hσr : ∀ (i : d) x, ‖((σ i x).1 : ℂ)‖ = 1 → ‖(x.1 : ℂ)‖ = 1) :
    Nonempty (surgeredSphere (attachingMap T') ≃ₜ
      hollowBoundary (fun j => attachingMap T (f j)) (c '' d) ε) := by
  classical
  have hinv : ∀ i ∉ d, ∃ j, f j = i := fun i hi =>
    mem_range.1 (hf.symm ▸ (hi : i ∈ dᶜ))
  choose J hJ using hinv
  have hfd : ∀ j, f j ∉ d := fun j => hf.subset (mem_range_self j)
  set t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun j => attachingMap T (f j) with ht
  have htc : ∀ j, Continuous (t j) := fun j => continuous_attachingMap T (f j)
  have htinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q := fun i j p q h => by
    obtain ⟨h1, h2⟩ := attachingMap_injective T _ _ p q h
    exact ⟨f.injective h1, h2⟩
  have hthb : ∀ j p, ((t j p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) ∈ hollowBall (c '' d) ε := fun j p =>
    attachingMap_mem_hollowBall T hdot (hfd j) p
  -- the point of the ball of the solid torus of a dot
  have hw : ∀ (i : d) (q : closedBall (0 : ℂ) 1 × Circle), ‖c i + ε * (q.2 : ℂ)‖ < 1 := fun i q =>
    norm_add_mul_lt_one hε.le (hlt _ ⟨i, i.2, rfl⟩) q.2.norm_coe.le
  let P : (i : d) → closedBall (0 : ℂ) 1 × Circle → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun i q => ⟨overDisc ((q.1 : ℂ), c i + ε * (q.2 : ℂ)), mem_closedBall_zero_iff.2
      (norm_overDisc_le_one (mem_closedBall_zero_iff.1 q.1.2) (hw i q).le)⟩
  have hPw : ∀ i q, secondCoord (P i q : EuclideanSpace ℝ (Fin 4)) = c i + ε * (q.2 : ℂ) :=
    fun _ _ => rfl
  have hPn : ∀ i q, ‖secondCoord (P i q : EuclideanSpace ℝ (Fin 4)) - c i‖ = ε := fun i q => by
    rw [hPw, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hε.le]
  have hsep' : ∀ (i : d) i', i' ∈ d → i' ≠ (i : Fin n) → ∀ p : EuclideanSpace ℝ (Fin 4),
      ‖secondCoord p - c i‖ ≤ ε → ε < ‖secondCoord p - c i'‖ := fun i i' hi' hne p hp => by
    have := hsep _ ⟨i, i.2, rfl⟩ _ ⟨i', hi', rfl⟩ fun h => hne (hcd _ i.2 _ hi' h).symm
    have := norm_sub_le_norm_sub_add_norm_sub (c i) (secondCoord p) (c i')
    rw [norm_sub_rev (c i) (secondCoord p)] at this
    linarith
  have hPh : ∀ i q, (P i q : EuclideanSpace ℝ (Fin 4)) ∈ hollowBall (c '' d) ε := fun i q => by
    refine ⟨mem_closedBall_zero_iff.1 (P i q).2, ?_⟩
    rintro _ ⟨i', hi', rfl⟩
    by_cases h : i' = (i : Fin n)
    · exact h ▸ (hPn i q).ge
    · exact (hsep' i i' hi' h _ (hPn i q).le).le
  have hopen : ∀ i ∈ d, T' i '' (univ ×ˢ Metric.ball (0 : ℂ) 1) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ‖secondCoord x - c i‖ < ε} := fun i hi =>
    T'.image_ball_eq_of_dot hε (hlt _ ⟨i, hi, rfl⟩) (hcl i hi)
  have hext : ∀ x : ↥(exterior (attachingMap T')),
      (x.1 : EuclideanSpace ℝ (Fin 4)) ∈ hollowBall (c '' d) ε ∧ x.1 ∈ exterior t := fun x => by
    have hx : x.1 ∈ T'.exterior := (exterior_attachingMap T') ▸ x.2
    refine ⟨⟨(mem_sphere_zero_iff_norm.1 x.1.2).le, ?_⟩, fun j a b hb hab => ?_⟩
    · rintro _ ⟨i, hi, rfl⟩
      by_contra h
      exact hx (mem_iUnion.2 ⟨i, (hopen i hi).symm.subset (show _ < ε from not_le.1 h)⟩)
    · refine x.2 (f j) a b hb ?_
      rw [← hab, ht]
      show T' (f j) _ = T (f j) _
      rw [hT'u _ (hfd j)]
  obtain ⟨G, hGi, hGd, hGu⟩ : ∃ G : ↥(exterior (attachingMap T')) ⊕
      Fin n × closedBall (0 : ℂ) 1 × Circle → ↥(hollowBoundary t (c '' d) ε),
      (∀ x, (G (Sum.inl x) : Trace t) = Trace.ball t ⟨x.1, sphere_subset_closedBall x.1.2⟩) ∧
      (∀ (i : d) q, (G (Sum.inr ((i : Fin n), q)) : Trace t) = Trace.ball t (P i (σ i q))) ∧
      ∀ (i : Fin n) (h : i ∉ d) q, (G (Sum.inr (i, q)) : Trace t) =
        handle t (J i h) (q.1, ⟨q.2, mem_closedBall_zero_iff.2 q.2.norm_coe.le⟩) := by
    refine ⟨Sum.elim
      (fun x => ⟨Trace.ball t ⟨x.1, sphere_subset_closedBall x.1.2⟩,
        fun p hp => by rw [ball_injective t hp]; exact (hext x).1,
        Or.inl (Or.inl ⟨x.1, (hext x).2, rfl⟩)⟩)
      (fun q => if h : q.1 ∈ d then
          ⟨Trace.ball t (P ⟨q.1, h⟩ (σ ⟨q.1, h⟩ q.2)),
            fun p hp => by rw [ball_injective t hp]; exact hPh _ _,
            Or.inr ⟨_, ⟨c q.1, ⟨q.1, h, rfl⟩, hPn ⟨q.1, h⟩ _⟩, rfl⟩⟩
        else
          ⟨handle t (J q.1 h) (q.2.1, ⟨q.2.2, mem_closedBall_zero_iff.2 q.2.2.norm_coe.le⟩),
            (hollow_eq_image t (c '' d) ε hthb).symm.subset
              ⟨Sum.inr (J q.1 h, _), Or.inr (mem_range_self _), rfl⟩,
            Or.inl (Or.inr (mem_iUnion.2 ⟨_, _, q.2.2.norm_coe, rfl⟩))⟩),
      fun _ => rfl, fun i q => congrArg Subtype.val (dif_pos i.2),
      fun i h q => congrArg Subtype.val (dif_neg h)⟩
  have hPc : ∀ i, Continuous (P i) := fun i => (continuous_overDisc.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_const.add
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))).subtype_mk _
  have hGc : Continuous G := by
    refine continuous_sum_dom.2 ⟨continuous_induced_rng.2 (((continuous_ball t).comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).congr
        fun x => (hGi x).symm), continuous_prod_of_discrete_left.2 fun i => ?_⟩
    rw [continuous_induced_rng]
    by_cases h : i ∈ d
    · exact ((continuous_ball t).comp ((hPc ⟨i, h⟩).comp (σ ⟨i, h⟩).continuous)).congr
        fun q => (hGd ⟨i, h⟩ q).symm
    · exact ((continuous_handle t (J i h)).comp (continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _))).congr
          fun q => (hGu i h q).symm
  have hbd : ∀ (i : d) (a b : Circle),
      (P i (σ i (SolidTorusExtension.circleToDisc a, b)) : EuclideanSpace ℝ (Fin 4)) =
        (attachingMap T' i (a, ⟨b, mem_closedBall_zero_iff.2 b.norm_coe.le⟩) :
          EuclideanSpace ℝ (Fin 4)) := fun i a b => hσp i a b
  have : T2Space (Trace t) := t2Space t htc
  refine ⟨boundaryHomeomorph (attachingMap T') (continuous_attachingMap T')
    (isClosed_exterior_attachingMap T') (attachingMap_injective T') G hGc ?_ ?_ ?_ ?_ ?_⟩
  · rintro ⟨z, hz, hz'⟩
    have key : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (x : EuclideanSpace ℝ (Fin 4)) ∈ hollowBall (c '' d) ε → x ∈ exterior t →
          x ∈ exterior (attachingMap T') := fun x hx hxe i a b hb hab => by
      by_cases h : i ∈ d
      · refine absurd ((hopen i h).subset ⟨_, ⟨trivial, mem_ball_zero_iff.2 hb⟩, hab⟩)
          (not_lt.2 (hx.2 _ ⟨i, h, rfl⟩))
      · refine hxe (J i h) a b hb ?_
        rw [← hab, ht]
        show T (f (J i h)) _ = T' i _
        rw [hJ, hT'u i h]
    rcases hz' with (⟨x, hxe, rfl⟩ | hz') | ⟨p, ⟨_, ⟨i, hi, rfl⟩, hp⟩, rfl⟩
    · exact ⟨Sum.inl ⟨x, key x (hz ⟨x.1, sphere_subset_closedBall x.2⟩ rfl) hxe⟩,
          Subtype.ext (hGi _)⟩
    · obtain ⟨j, ⟨a, b⟩, hb, rfl⟩ := mem_iUnion.1 hz'
      refine ⟨Sum.inr (f j, a, ⟨b, mem_sphere_zero_iff_norm.2 hb⟩), Subtype.ext ?_⟩
      rw [hGu _ (hfd j), show J (f j) (hfd j) = j from f.injective (hJ _ _)]
    · obtain ⟨ζ, hζ, hζp⟩ := exists_overDisc_eq (mem_closedBall_zero_iff.1 p.2)
      let b : Circle := ⟨(secondCoord (p : EuclideanSpace ℝ (Fin 4)) - c i) / ε,
        mem_sphere_zero_iff_norm.2 (by rw [norm_div, hp, Complex.norm_real,
          Real.norm_of_nonneg hε.le, div_self hε.ne'])⟩
      refine ⟨Sum.inr (i, (σ ⟨i, hi⟩).symm (⟨ζ, mem_closedBall_zero_iff.2 hζ⟩, b)),
        Subtype.ext ?_⟩
      rw [hGd ⟨i, hi⟩, Homeomorph.apply_symm_apply]
      refine congrArg (Trace.ball t) (Subtype.ext ?_)
      show overDisc (ζ, c i + ε * ((secondCoord (p : EuclideanSpace ℝ (Fin 4)) - c i) / ε)) = _
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hε.ne'), add_sub_cancel, hζp]
  · intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (p : EuclideanSpace ℝ (Fin 4)))
        (ball_injective t ((hGi x).symm.trans ((congrArg Subtype.val h).trans (hGi y))))))
  · intro i a b hx
    apply Subtype.ext
    by_cases h : i ∈ d
    · exact (hGi _).trans (Eq.trans (congrArg (Trace.ball t) (Subtype.ext (hbd ⟨i, h⟩ a b).symm))
        (hGd ⟨i, h⟩ _).symm)
    · refine (hGi _).trans (Eq.trans ?_ (hGu i h _).symm)
      refine Eq.trans (congrArg (Trace.ball t) (Subtype.ext ?_)) (ball_tube t (J i h) a
        ⟨b, mem_closedBall_zero_iff.2 b.norm_coe.le⟩)
      show ((T' i _ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        (T (f (J i h)) _ : EuclideanSpace ℝ (Fin 4))
      rw [hJ, hT'u i h]
  · intro x i a b h
    have h' := (hGi x).symm.trans (congrArg Subtype.val h)
    by_cases hi : i ∈ d
    · rw [hGd ⟨i, hi⟩] at h'
      have hp : (x.1 : EuclideanSpace ℝ (Fin 4)) = P ⟨i, hi⟩ (σ ⟨i, hi⟩ (a, b)) :=
        congrArg Subtype.val (ball_injective t h')
      have h1 : ‖((σ ⟨i, hi⟩ (a, b)).1 : ℂ)‖ = 1 :=
        (norm_overDisc_eq_one_iff (hw ⟨i, hi⟩ _)).1 (hp ▸ mem_sphere_zero_iff_norm.1 x.1.2)
      have h2 := hσr ⟨i, hi⟩ (a, b) h1
      exact ⟨h2, Subtype.ext (hp.trans (hbd ⟨i, hi⟩ ⟨a, mem_sphere_zero_iff_norm.2 h2⟩ b))⟩
    · rw [hGu i hi] at h'
      obtain ⟨ha, hx'⟩ := (ball_eq_handle_iff_exists t).1 h'
      refine ⟨ha, Subtype.ext (hx'.trans ?_)⟩
      show ((T (f (J i hi)) _ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = (T' i _ : EuclideanSpace ℝ (Fin 4))
      rw [hJ, hT'u i hi]
  · rintro ⟨i, p⟩ ⟨i', p'⟩ h
    have h' := congrArg Subtype.val h
    have hne : ∀ (i : d) q j r, Trace.ball t (P i q) ≠ handle t j r := fun i q j r e => by
      obtain ⟨ha, hx'⟩ := (ball_eq_handle_iff_exists t).1 e
      have hmem : t j (⟨r.1, mem_sphere_zero_iff_norm.2 ha⟩, r.2) ∈
          T i '' (univ ×ˢ closedBall (0 : ℂ) 1) := by
        rw [hdot i i.2]
        show ‖secondCoord (t j _ : EuclideanSpace ℝ (Fin 4)) - c i‖ ≤ ε
        rw [← hx']
        exact (hPn i q).le
      obtain ⟨q', -, hq'⟩ := hmem
      exact hfd j ((T.injective hq').1 ▸ i.2)
    by_cases hi : i ∈ d <;> by_cases hi' : i' ∈ d
    · rw [hGd ⟨i, hi⟩, hGd ⟨i', hi'⟩] at h'
      have hp : (P ⟨i, hi⟩ (σ ⟨i, hi⟩ p) : EuclideanSpace ℝ (Fin 4)) =
          P ⟨i', hi'⟩ (σ ⟨i', hi'⟩ p') := congrArg Subtype.val (ball_injective t h')
      obtain rfl : i = i' := by
        by_contra hne'
        have h1 := hsep' ⟨i, hi⟩ i' hi' (Ne.symm hne') _ (hPn _ (σ ⟨i, hi⟩ p)).le
        rw [hp, hPn ⟨i', hi'⟩] at h1
        exact lt_irrefl _ h1
      have h1 := overDisc_injOn (hw ⟨i, hi⟩ _) hp
      have h2 : σ ⟨i, hi⟩ p = σ ⟨i, hi⟩ p' := Prod.ext (Subtype.ext (congrArg Prod.fst h1))
        (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne')
          (add_left_cancel (congrArg Prod.snd h1))))
      rw [(σ ⟨i, hi⟩).injective h2]
    · rw [hGd ⟨i, hi⟩, hGu i' hi'] at h'
      exact absurd h' (hne _ _ _ _)
    · rw [hGu i hi, hGd ⟨i', hi'⟩] at h'
      exact absurd h'.symm (hne _ _ _ _)
    · rw [hGu i hi, hGu i' hi'] at h'
      obtain ⟨h1, h2⟩ := handle_injective t htinj h'
      have h3 : i = i' := by rw [← hJ i hi, h1, hJ]
      refine Prod.ext h3 (Prod.ext (congrArg
        (fun r : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 => r.1) h2) (Circle.ext ?_))
      exact congrArg (fun r : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 => (r.2 : ℂ)) h2


/-- **The boundary of the hollowed trace is the boundary of the trace of the whole link**, for a
tube whose parallels have the framings as linking numbers. -/
theorem exists_tube_homeomorph_hollowBoundary (hcfg : IsDotConfiguration (c '' d) ε)
    (hf : range f = dᶜ)
    (hdot : ∀ i ∈ d, L.framing i = 0 ∧ T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ‖secondCoord x - c i‖ ≤ ε})
    (hlk : ∀ i ∉ d, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) :
    ∃ T' : Knot.Tube L.toLink,
      (∀ i, (T'.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
      Nonempty (surgeredSphere (attachingMap T') ≃ₜ
        hollowBoundary (fun j => attachingMap T (f j)) (c '' d) ε) := by
  classical
  obtain ⟨-, hε, hlt, hsep⟩ := hcfg
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  choose a ha using T.exists_hasFraming
  set k : Fin n → ℤ := fun i => if i ∈ d then -a i else 0
  set T' := T.twist k
  have hT'u : ∀ i ∉ d, T' i = T i := fun i hi =>
    funext fun ⟨t, w⟩ => by simp [T', Knot.Tube.twist_apply, k, hi]
  have hT'0 : ∀ i ∈ d, T'.HasFraming i 0 := fun i hi => by
    have h := (T.hasFraming_twist_iff k i (a i)).2 (ha i)
    rwa [show a i + k i = 0 by simp [k, hi]] at h
  have hT'lk : ∀ i, (T'.corePair i).sphereLinkingNumber 0 1 = L.framing i := fun i => by
    by_cases hi : i ∈ d
    · obtain ⟨δ, -, -, -, hδ⟩ := T'.exists_sign_frameDet_sphereLinkingNumber i
      rw [(hδ (T'.parallelLoop i) (T'.meridianLoop i) (fun _ => rfl) (fun _ => rfl) 0).1
        (hT'0 i hi), mul_zero, (hdot i hi).1]
    · rw [← hlk i hi]
      rw [show T'.corePair i = T.corePair i from
        Knot.Link.ext fun j s => congrFun (hT'u i hi) _]
  have hcd : ∀ i ∈ d, ∀ i' ∈ d, c i = c i' → i = i' := fun i hi i' hi' h => by
    obtain ⟨q, -, hq⟩ := (hdot i hi).2.trans (h ▸ (hdot i' hi').2.symm) |>.subset
      ⟨(0, 0), ⟨trivial, mem_closedBall_self zero_le_one⟩, rfl⟩
    exact (T.injective hq).1.symm
  have hcl : ∀ i ∈ d, T' i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ‖secondCoord x - c i‖ ≤ ε} := fun i hi => by
    rw [T.twist_image k i (fun w w' h hw => by rw [mem_closedBall_zero_iff] at hw ⊢; rwa [← h])]
    exact (hdot i hi).2
  -- the coordinates on the solid tori of the dots
  have hσ : ∀ i : d, ∃ σ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      (∀ u v : Circle, overDisc (((σ (SolidTorusExtension.circleToDisc u, v)).1 : ℂ),
          c i + ε * ((σ (SolidTorusExtension.circleToDisc u, v)).2 : ℂ)) =
        (T' i (Complex.arg (u : ℂ), (v : ℂ)) : EuclideanSpace ℝ (Fin 4))) ∧
      ∀ x, ‖((σ x).1 : ℂ)‖ = 1 → ‖(x.1 : ℂ)‖ = 1 := fun i =>
    T'.exists_homeomorph_flatDot hε (hlt _ ⟨i, i.2, rfl⟩) (hcl i i.2) (hT'0 i i.2)
  choose σ hσp hσr using hσ
  exact ⟨T', hT'lk, nonempty_homeomorph_hollowBoundary hε hlt hsep hf (fun i hi => (hdot i hi).2)
    hcd hT'u hcl σ hσp hσr⟩

end Kirby.Trace
