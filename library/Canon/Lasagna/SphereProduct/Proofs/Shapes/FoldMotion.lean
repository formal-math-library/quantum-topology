/-
Folds move along with the parallels.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.FlippedBorn
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Folds
import Canon.Lasagna.SphereProduct.Proofs.Shapes.SweptFields
import Canon.Lemmas.Lasagna.Twist.Proofs.Shells.Cut

/-!
# Folds and motions

A fold may be made before a motion of the parallels, over the arc as it is then, or after it, over
the arc that has moved along: both orders give one map.

## Main results

* `Lasagna.Theory.IsMotionMap.totalMap_eq`: diagrams with the points of a motion have its map.
* `Lasagna.Theory.totalMap_fold_comm`: folds commute with motions.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}

namespace Shape

/-- The points of curves of pairs. -/
theorem mem_carrier_ofCurves {κ : Type} {comp : κ → Fin m} {curve : κ → ℝ → ℝ × ℂ} {y : E4} :
    y ∈ carrier T (ofCurves comp curve) ↔ ∃ α, ∃ u ∈ Icc (0 : ℝ) 1, ∃ t : ℝ,
      y = shellMap T (comp α) ((curve α u).1, t, (curve α u).2) := by
  constructor
  · rintro ⟨_, _, _, ⟨α, u, hu, c, -, e⟩, t, rfl⟩
    cases e
    exact ⟨α, u, hu, t, rfl⟩
  · rintro ⟨α, u, hu, t, rfl⟩
    exact ⟨_, _, _, ⟨α, u, hu, 1, one_pos, rfl⟩, t, rfl⟩

section Motion

variable {σ : Type} {cmp : σ → Fin m} {dir : σ → ℝ} {P : σ → ℝ → ℂ} {x y : ℝ} {φ : ℝ → ℝ} {r : ℝ}

/-- **The curves of a motion have straight ends.** -/
theorem hasStraightEnds_motionCurve (h : IsMotion cmp dir P) (hr : r < 1)
    (hφ : IsSchedule r φ x y) : HasStraightEnds r (motionCurve P dir r φ) := by
  obtain ⟨η, hη, -, lo, hi, -⟩ := exists_rest h hr one_pos le_rfl one_pos hφ
  have hpos : 0 < η * (1 - r) := mul_pos hη.1 (by linarith)
  obtain ⟨p0, p1, n0, n1⟩ := motionRadius_ends r
  refine ⟨η, hη, η * (1 - r) / 2, by linarith, fun a => ⟨?_, ?_, fun u hu => ?_,
    fun u hu => congrArg (P a) ((lo a u hu).trans (lo a 0 ⟨le_rfl, hη.1.le⟩).symm),
    fun u hu => congrArg (P a) ((hi a u hu).trans (hi a 1 ⟨by linarith [hη.1], le_rfl⟩).symm)⟩⟩
  · rcases mul_self_eq_one_iff.1 (h.dir_sq a) with e | e <;> simp [motionCurve, e, p0, n0]
  · rcases mul_self_eq_one_iff.1 (h.dir_sq a) with e | e <;> simp [motionCurve, e, p1, n1]
  · rcases mul_self_eq_one_iff.1 (h.dir_sq a) with e | e <;>
      simp only [motionCurve, motionRadius, e] <;> constructor <;> nlinarith [hu.1, hu.2]

/-- The curves of a motion are smooth. -/
theorem contDiff_motionCurve (h : IsMotion cmp dir P) (hφ : ContDiff ℝ ∞ φ) (a : σ) :
    ContDiff ℝ ∞ (motionCurve P dir r φ a) := by
  have hm : ContDiff ℝ ∞ (motionRadius r (dir a)) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  exact hm.prodMk ((h.contDiff a).comp (hφ.comp hm))

/-- The curves of a motion do not meet. -/
theorem motionCurve_injective (h : IsMotion cmp dir P) (hr : r < 1) (hφ : ∀ ρ, φ ρ ∈ Icc (0 : ℝ) 1)
    (a b : σ) {u v : ℝ} (hc : cmp a = cmp b)
    (e : motionCurve P dir r φ a u = motionCurve P dir r φ b v) : a = b ∧ u = v := by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  simp only [motionCurve] at e1 e2
  rw [e1] at e2
  obtain rfl := h.injective a b _ (hφ _) hc e2
  refine ⟨rfl, ?_⟩
  simp only [motionRadius, add_right_inj] at e1
  have hne : dir a * (1 - r) ≠ 0 := mul_ne_zero
    (fun e0 => by simpa [e0] using h.dir_sq a) (by linarith)
  linarith [mul_left_cancel₀ hne e1]

end Motion

end Shape

open Shape

variable {σ : Type} {cmp : σ → Fin m} {dir : σ → ℝ} {x y : ℝ} {φ ψ : ℝ → ℝ} {r : ℝ}
  {K K' : SphereLink} {R : Type} [CommRing R] {N : ℕ}

/-- **Diagrams with the points of a motion have its map**, if the algebra ignores the framings of
links. -/
theorem Theory.IsMotionMap.totalMap_eq {A : Theory.{0} R N}
    (hI : ∀ K : SphereLink, A.IgnoresFraming K) [Fintype σ] {P : σ → ℝ → ℂ}
    (h : IsMotion cmp dir P) (hr : r ∈ Ioo (0 : ℝ) 1) (hφ : IsSchedule r φ x y)
    (hK : IsPlaced T K cmp (fun a => P a x) dir) (hK' : IsPlaced T K' cmp (fun a => P a y) dir)
    {e : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space K' d} (he : A.IsMotionMap cmp dir P T x y e)
    (D : Diagram (fun _ : Unit => K) K')
    (hb : ∀ q ∈ closedBall (0 : E4) 1, (D.ball ()).toFun q = r • q)
    (hD : D.surface.carrier = carrier T (motionShape cmp dir P r φ)) : A.totalMap D = e := by
  obtain ⟨D₀, hb₀, hD₀⟩ := exists_motionDiagram h hr hφ hK hK'
  rw [← he r hr φ hφ D₀ hb₀ hD₀]
  exact A.totalMap_eq_of_straightCurves hI hr (contDiff_motionCurve h hφ.contDiff)
    (fun a u hu => motionRadius_mem hr.2.le (h.dir_sq a) hu)
    (fun a b u _ v _ => motionCurve_injective h hr.2 hφ.mem a b)
    (hasStraightEnds_motionCurve h hr.2 hφ) D₀ D (fun q _ => hb₀ q) hb hD₀.carrier_eq hD

/-- Two surfaces agree at the points whose norms lie in `J`, bases and framings included. -/
def Surface.AgreesAt (J : Set ℝ) (S S' : Surface (𝓡 4) E4) : Prop :=
  {x | x ∈ S.carrier ∧ ‖x‖ ∈ J} = {x | x ∈ S'.carrier ∧ ‖x‖ ∈ J} ∧
    {q | q ∈ S.frames ∧ ‖q.1.proj‖ ∈ J} = {q | q ∈ S'.frames ∧ ‖q.1.proj‖ ∈ J} ∧
    {v | v ∈ S.normal ∧ ‖v.proj‖ ∈ J} = {v | v ∈ S'.normal ∧ ‖v.proj‖ ∈ J}

/-- Surfaces agree where their shapes do. -/
theorem Surface.HasShape.agreesAt {S S' : Surface (𝓡 4) E4} {s s' : Shape m} (h : S.HasShape T s)
    (h' : S'.HasShape T s') {J : Set ℝ}
    (hs : ∀ i p v, |p.1| ∈ J → ((i, p, v) ∈ s ↔ (i, p, v) ∈ s')) : S.AgreesAt J S' := by
  have hn : ∀ i (p : ℝ × ℂ) t, ‖shellMap T i (p.1, t, p.2)‖ = |p.1| := fun i p t => by
    rw [shellMap, norm_smul, BraidShell.norm_chart, mul_one, Real.norm_eq_abs]
  rw [Surface.AgreesAt, h.carrier_eq, h.frames_eq, h.normal_eq, h'.carrier_eq, h'.frames_eq,
    h'.normal_eq]
  refine ⟨Set.ext fun x => and_congr_left fun hx => ?_,
    Set.ext fun q => and_congr_left fun hq => ?_, Set.ext fun v => and_congr_left fun hv => ?_⟩
  · constructor <;> rintro ⟨i, p, v, hp, t, rfl⟩ <;> rw [hn] at hx
    · exact ⟨i, p, v, (hs i p v hx).1 hp, t, rfl⟩
    · exact ⟨i, p, v, (hs i p v hx).2 hp, t, rfl⟩
  · constructor <;> rintro ⟨i, p, v, hp, t, a, b, c, e, hd, rfl⟩ <;> rw [shellVector, hn] at hq
    · exact ⟨i, p, v, (hs i p v hq).1 hp, t, a, b, c, e, hd, rfl⟩
    · exact ⟨i, p, v, (hs i p v hq).2 hp, t, a, b, c, e, hd, rfl⟩
  · constructor <;> rintro ⟨i, p, w, hp, t, rfl⟩ <;> rw [shellVector, hn] at hv
    · exact ⟨i, p, w, (hs i p w hv).1 hp, t, rfl⟩
    · exact ⟨i, p, w, (hs i p w hv).2 hp, t, rfl⟩

section Cut

variable {M K'' : SphereLink} {ρ : ℝ}

/-- Diagrams with one ball and equal data have equal maps. -/
private theorem totalMap_congr (A : Theory.{0} R N) (D D' : Diagram (fun _ : Unit => K) K')
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = (D'.ball ()).toFun p)
    (hc : D.surface.carrier = D'.surface.carrier) (hf : D.surface.frames = D'.surface.frames)
    (hn : D.surface.normal = D'.surface.normal) : A.totalMap D' = A.totalMap D :=
  A.totalMap_eq_of_carried D D' (Diffeomorph.refl _ _ ∞)
    (Manifold.Orientation.preserves_diffeomorph_refl _) (by simp [Diffeomorph.coe_refl])
    (fun _ _ => rfl) hb (by simpa [Diffeomorph.coe_refl] using hc)
    (by simpa [tangentMap_id, Prod.map, Diffeomorph.coe_refl] using hf)
    (by simpa [tangentMap_id, Diffeomorph.coe_refl] using hn)

/-- **Diagrams that agree inside a centred sphere** differ by their parts outside. -/
theorem Theory.exists_common_inside (A : Theory.{0} R N) (D : Diagram (fun _ : Unit => K) K')
    (F : Diagram (fun _ : Unit => K) K'') (hr : 0 < r) (hrρ : r < ρ) (hρ : ρ < 1)
    (hb : ∀ q, (D.ball ()).toFun q = r • q) (hb' : ∀ q, (F.ball ()).toFun q = r • q)
    (hM : D.surface.Crosses (Ball.affine 0 ρ (hr.trans hrρ)) M)
    (hM' : F.surface.Crosses (Ball.affine 0 ρ (hr.trans hrρ)) M)
    (h : D.surface.AgreesAt (Iic ρ) F.surface) :
    ∃ (g : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space M d) (D₂ : Diagram (fun _ : Unit => M) K')
      (F₂ : Diagram (fun _ : Unit => M) K''),
      A.totalMap D = A.totalMap D₂ ∘ₗ g ∧ A.totalMap F = A.totalMap F₂ ∘ₗ g ∧
      (∀ q, (D₂.ball ()).toFun q = ρ • q) ∧ (∀ q, (F₂.ball ()).toFun q = ρ • q) ∧
      D₂.surface.carrier = {x | x ∈ D.surface.carrier ∧ ρ ≤ ‖x‖} ∧
      F₂.surface.carrier = {x | x ∈ F.surface.carrier ∧ ρ ≤ ‖x‖} := by
  have hρ0 : ρ ≠ 0 := (hr.trans hrρ).ne'
  have hinj := Diagram.injective_tangentMap_smul hρ0
  obtain ⟨D₁, D₂, e, b₁, b₂, c₁, f₁, n₁, c₂, -⟩ := D.exists_cut A hr hrρ hρ (fun q _ => hb q) hM
  obtain ⟨F₁, F₂, e', b₁', b₂', c₁', f₁', n₁', c₂', -⟩ :=
    F.exists_cut A hr hrρ hρ (fun q _ => hb' q) hM'
  refine ⟨A.totalMap D₁, D₂, F₂, e, ?_, b₂, b₂', c₂, c₂'⟩
  rw [e', totalMap_congr A D₁ F₁ (fun p hp => (b₁ p hp).trans (b₁' p hp).symm)
    ((smul_right_injective E4 hρ0).image_injective (c₁.trans (h.1.trans c₁'.symm)))
    ((hinj.prodMap hinj).image_injective (f₁.trans (h.2.1.trans f₁'.symm)))
    (hinj.image_injective (n₁.trans (h.2.2.trans n₁'.symm)))]

/-- **Diagrams that agree outside a centred sphere** differ by their parts inside. -/
theorem Theory.exists_common_outside (A : Theory.{0} R N) (D : Diagram (fun _ : Unit => K) K')
    (F : Diagram (fun _ : Unit => K'') K') (hr : 0 < r) (hrρ : r < ρ) (hρ : ρ < 1)
    (hb : ∀ q, (D.ball ()).toFun q = r • q) (hb' : ∀ q, (F.ball ()).toFun q = r • q)
    (hM : D.surface.Crosses (Ball.affine 0 ρ (hr.trans hrρ)) M)
    (hM' : F.surface.Crosses (Ball.affine 0 ρ (hr.trans hrρ)) M)
    (h : D.surface.AgreesAt (Ici ρ) F.surface) :
    ∃ (g : (⨁ d, A.space M d) →ₗ[R] ⨁ d, A.space K' d) (D₁ : Diagram (fun _ : Unit => K) M)
      (F₁ : Diagram (fun _ : Unit => K'') M),
      A.totalMap D = g ∘ₗ A.totalMap D₁ ∧ A.totalMap F = g ∘ₗ A.totalMap F₁ ∧
      (∀ q ∈ closedBall (0 : E4) 1, (D₁.ball ()).toFun q = (r / ρ) • q) ∧
      (∀ q ∈ closedBall (0 : E4) 1, (F₁.ball ()).toFun q = (r / ρ) • q) ∧
      (fun x : E4 => ρ • x) '' D₁.surface.carrier = {x | x ∈ D.surface.carrier ∧ ‖x‖ ≤ ρ} ∧
      (fun x : E4 => ρ • x) '' F₁.surface.carrier = {x | x ∈ F.surface.carrier ∧ ‖x‖ ≤ ρ} := by
  obtain ⟨D₁, D₂, e, b₁, b₂, c₁, f₁, n₁, c₂, f₂, n₂⟩ :=
    D.exists_cut A hr hrρ hρ (fun q _ => hb q) hM
  obtain ⟨F₁, F₂, e', b₁', b₂', c₁', f₁', n₁', c₂', f₂', n₂'⟩ :=
    F.exists_cut A hr hrρ hρ (fun q _ => hb' q) hM'
  refine ⟨A.totalMap D₂, D₁, F₁, e, ?_, b₁, b₁', c₁, c₁'⟩
  rw [e', totalMap_congr A D₂ F₂ (fun p _ => (b₂ p).trans (b₂' p).symm)
    (c₂.trans (h.1.trans c₂'.symm)) (f₂.trans (h.2.1.trans f₂'.symm))
    (n₂.trans (h.2.2.trans n₂'.symm))]

end Cut

namespace Shape

variable {W : σ → ℝ → ℂ} {i : Fin m} {Γ : ℝ → ℝ → ℂ}

/-- **Near both spheres a fold is made of parallels**: its annuli have reached the ends of the
arc. -/
theorem exists_foldPlace_eq (hd : ∀ a, dir a * dir a = 1) {α : σ ⊕ Bool} {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (h : foldLevel dir α u ≤ 9 / 16 ∨ 7 / 8 ≤ foldLevel dir α u) :
    ∃ a, pairComp cmp i α = pairComp cmp i a ∧ (∀ s, foldPlace W Γ α s u = pairPath W Γ a s) ∧
      0 < pairDir dir a * deriv (foldLevel dir α) u := by
  rcases α with a | b
  · refine ⟨.inl a, rfl, fun _ => rfl, ?_⟩
    have e : deriv (foldLevel dir (.inl a)) u = dir a * (1 - 1 / 2) :=
      (hasDerivAt_motionRadius _ _ _).deriv
    rw [e]
    show 0 < dir a * _
    rw [← mul_assoc, hd]
    norm_num
  · have hs : Real.sin (Real.pi * u) ≤ 1 / 2 := by
      have h0 := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu.1)
        (mul_le_of_le_one_right Real.pi_pos.le hu.2)
      have h1 := Real.sin_le_one (Real.pi * u)
      have e : foldLevel dir (.inr b) u = foldRadius b u := rfl
      rw [e, foldRadius_eq] at h
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at h <;>
        rcases h with h | h <;> linarith
    have hd' : deriv (foldLevel dir (.inr b)) u = _ := (hasDerivAt_foldRadius b u).deriv
    have hu' : u ≤ 1 / 4 ∨ 3 / 4 ≤ u := by
      by_contra! h'
      have := two_mul_le_sin (η := min u (1 - u)) (le_min hu.1 (by linarith [hu.2])) (u := u)
        ⟨min_le_left _ _, by linarith [min_le_right u (1 - u)]⟩
      have : 1 / 4 < min u (1 - u) := lt_min h'.1 (by linarith [h'.2])
      linarith
    rcases hu' with hu' | hu'
    · have hc : 0 < Real.cos (Real.pi * u) := Real.cos_pos_of_mem_Ioo
        ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos]⟩
      refine ⟨.inr (!b), rfl, fun s => ?_, ?_⟩
      · simp only [foldPlace, pairPath, Sum.elim_inr, foldTime_of_le b (u := u) (by linarith)]
        cases b <;> rfl
      · rw [hd']
        cases b <;> simp [pairDir] <;> positivity
    · have hc : Real.cos (Real.pi * u) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hu.2])
      refine ⟨.inr b, rfl, fun s => ?_, ?_⟩
      · simp only [foldPlace, pairPath, Sum.elim_inr, foldTime_of_ge b (u := u) (by linarith)]
      · rw [hd']
        have := mul_neg_of_pos_of_neg Real.pi_pos hc
        cases b <;> simp [pairDir] <;> linarith

/-- Every parallel and every end of the arc is met at every radius near the spheres. -/
theorem exists_foldLevel_eq (hd : ∀ a, dir a * dir a = 1) (a : σ ⊕ Bool) {ρ : ℝ}
    (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1) (h : ρ ≤ 9 / 16 ∨ 7 / 8 ≤ ρ) :
    ∃ α, ∃ u ∈ Icc (0 : ℝ) 1, pairComp cmp i α = pairComp cmp i a ∧ foldLevel dir α u = ρ ∧
      ∀ s, foldPlace W Γ α s u = pairPath W Γ a s := by
  rcases a with a | b'
  · have hd' : dir a * (dir a * (2 * ρ - 3 / 2)) = 2 * ρ - 3 / 2 := by rw [← mul_assoc, hd, one_mul]
    refine ⟨.inl a, 1 / 2 + dir a * (2 * ρ - 3 / 2), ?_, rfl, ?_, fun _ => rfl⟩
    · rcases mul_self_eq_one_iff.1 (hd a) with e | e <;> rw [e] <;> constructor <;>
        linarith [hρ.1, hρ.2]
    · show motionRadius (1 / 2) (dir a) _ = ρ
      simp only [motionRadius]
      linarith
  · obtain ⟨b, z, hz, hzρ⟩ : ∃ b : Bool, ∃ z ∈ Icc (0 : ℝ) (1 / 2),
        (if b then 1 else 1 / 2) + (if b then -(1 / 4) else 1 / 8) * z = ρ := by
      rcases h with h | h
      · exact ⟨false, 8 * (ρ - 1 / 2), ⟨by linarith [hρ.1], by linarith⟩, by simp⟩
      · exact ⟨true, 4 * (1 - ρ), ⟨by linarith [hρ.2], by linarith⟩, by simp⟩
    set u := Real.arcsin z / Real.pi with hu
    have hpu : Real.pi * u = Real.arcsin z := by rw [hu]; field_simp
    have hs : Real.sin (Real.pi * u) = z := by
      rw [hpu, Real.sin_arcsin (by linarith [hz.1]) (by linarith [hz.2])]
    have hu0 : 0 ≤ u := div_nonneg (Real.arcsin_nonneg.2 hz.1) Real.pi_pos.le
    have hu2 : u ≤ 1 / 2 := by
      have := Real.arcsin_le_pi_div_two z
      rw [← hpu] at this
      nlinarith [Real.pi_pos]
    have hu4 : u ≤ 1 / 4 := by
      have := two_mul_le_sin hu0 (u := u) ⟨le_rfl, by linarith⟩
      linarith [hz.2]
    have hl : foldRadius b u = ρ ∧ foldRadius b (1 - u) = ρ := by
      rw [foldRadius_eq, foldRadius_eq, mul_sub, mul_one, Real.sin_pi_sub, hs]
      exact ⟨hzρ, hzρ⟩
    by_cases hb : b' = b
    · subst hb
      refine ⟨.inr b', 1 - u, ⟨by linarith, by linarith⟩, rfl, hl.2, fun s => ?_⟩
      simp only [foldPlace, pairPath, Sum.elim_inr, foldTime_of_ge b' (u := 1 - u) (by linarith)]
    · refine ⟨.inr b, u, ⟨hu0, by linarith⟩, rfl, hl.1, fun s => ?_⟩
      simp only [foldPlace, pairPath, Sum.elim_inr, foldTime_of_le b (u := u) (by linarith)]
      cases b <;> cases b' <;> simp at hb ⊢

/-- The points of a fold near the spheres are those of the moving parallels. -/
theorem mem_carrier_fold (hd : ∀ a, dir a * dir a = 1) {z : E4}
    (hz : ‖z‖ ≤ 9 / 16 ∨ 7 / 8 ≤ ‖z‖) :
    z ∈ carrier T (ofCurves (pairComp cmp i) (foldCurve W dir Γ φ)) ↔ ∃ a, ∃ ρ ∈ Icc (1 / 2 : ℝ) 1,
      ∃ t : ℝ, z = ρ • (T (pairComp cmp i a) (t, pairPath W Γ a (φ ρ)) : E4) := by
  have hn : ∀ j (q : ℝ × ℝ × ℂ), 0 ≤ q.1 → ‖shellMap T j q‖ = q.1 := fun j q hq => by
    rw [shellMap, norm_smul, BraidShell.norm_chart, mul_one, Real.norm_of_nonneg hq]
  rw [mem_carrier_ofCurves]
  constructor
  · rintro ⟨α, u, hu, t, rfl⟩
    have hl := foldLevel_mem_Icc hd α hu
    rw [hn _ _ (by show (0 : ℝ) ≤ foldLevel dir α u; linarith [hl.1])] at hz
    obtain ⟨a, hc, hp, -⟩ := exists_foldPlace_eq (cmp := cmp) (W := W) (Γ := Γ) (i := i) hd hu hz
    exact ⟨a, foldLevel dir α u, hl, t, by rw [← hp, ← hc]; rfl⟩
  · rintro ⟨a, ρ, hρ, t, rfl⟩
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [hρ.1])] at hz
    obtain ⟨α, u, hu, hc, hl, hp⟩ := exists_foldLevel_eq (cmp := cmp) (W := W) (Γ := Γ) (i := i)
      hd a hρ hz
    exact ⟨α, u, hu, t, by simp only [foldCurve, hp, hc, hl]; rfl⟩

/-- Near the spheres a fold crosses the centred spheres along the moving parallels. -/
theorem crosses_fold [Fintype σ] (h : IsBornMotion cmp dir W i Γ 0) (hφ : ContDiff ℝ ∞ φ) {ρ : ℝ}
    (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1) (hρ' : ρ ≤ 9 / 16 ∨ 7 / 8 ≤ ρ) {S : Surface (𝓡 4) E4}
    (hS : S.HasShape T (ofCurves (pairComp cmp i) (foldCurve W dir Γ φ)))
    (hK : IsPlaced T K (pairComp cmp i) (fun a => pairPath W Γ a (φ ρ)) (pairDir dir))
    {b : Ball (Manifold.Orientation.euclidean 4)} (hb : ∀ q, b.toFun q = ρ • q) :
    S.Crosses b K := by
  have hd := h.motion.dir_sq
  refine hK.crosses hS (fun α u hu => ?_) (by linarith [hρ.1]) hb (fun α u hu e => ?_) fun a => ?_
  · show 0 < foldLevel dir α u
    linarith [(foldLevel_mem_Icc hd α hu).1]
  · obtain rfl : foldLevel dir α u = ρ := e
    obtain ⟨a, hc, hp, hpos⟩ :=
      exists_foldPlace_eq (cmp := cmp) (W := W) (Γ := Γ) (i := i) hd hu hρ'
    refine ⟨a, hc, by rw [← hp]; rfl, ?_⟩
    rwa [deriv_foldCurve_fst h hφ]
  · obtain ⟨α, u, hu, hc, hl, hp⟩ := exists_foldLevel_eq (cmp := cmp) (W := W) (Γ := Γ) (i := i)
      hd a hρ hρ'
    exact ⟨α, u, hu, hc, by simp only [foldCurve, hp, hl]⟩

/-- Folds along schedules that agree near some radii agree there. -/
private theorem mem_foldShape (hd : ∀ a, dir a * dir a = 1) {J : Set ℝ}
    (hJ : ∀ ρ ∈ J, φ =ᶠ[𝓝 ρ] ψ) {j : Fin m} {p v : ℝ × ℂ} (hp : |p.1| ∈ J)
    (h : (j, p, v) ∈ ofCurves (pairComp cmp i) (foldCurve W dir Γ φ)) :
    (j, p, v) ∈ ofCurves (pairComp cmp i) (foldCurve W dir Γ ψ) := by
  obtain ⟨α, u, hu, c, hc, e⟩ := h
  cases e
  have hl : |(foldCurve W dir Γ φ α u).1| = foldLevel dir α u :=
    abs_of_nonneg (le_trans (by norm_num) (foldLevel_mem_Icc hd α hu).1)
  rw [hl] at hp
  have ev : foldCurve W dir Γ φ α =ᶠ[𝓝 u] foldCurve W dir Γ ψ α := by
    filter_upwards [(contDiff_foldLevel dir α).continuous.continuousAt.eventually (hJ _ hp)]
      with v hv
    simp only [foldCurve, hv]
  exact ⟨α, u, hu, c, hc, by rw [ev.deriv_eq, ev.eq_of_nhds]⟩

/-- The points of a fold near the unit sphere. -/
private theorem carrier_fold_outer (hd : ∀ a, dir a * dir a = 1)
    (hm : IsMotion (pairComp cmp i) (pairDir dir) (pairPath W Γ)) (hφ : ContDiff ℝ ∞ φ) :
    {z | z ∈ carrier T (ofCurves (pairComp cmp i) (foldCurve W dir Γ φ)) ∧ 7 / 8 ≤ ‖z‖} =
      carrier T (motionShape (pairComp cmp i) (pairDir dir) (pairPath W Γ) (7 / 8) φ) := by
  ext z
  rw [mem_carrier_motionShape hm (by norm_num) hφ]
  constructor
  · rintro ⟨hz, hn⟩
    obtain ⟨a, ρ, hρ, t, rfl⟩ := (mem_carrier_fold hd (.inr hn)).1 hz
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [hρ.1])] at hn
    exact ⟨a, ρ, ⟨hn, hρ.2⟩, t, rfl⟩
  · rintro ⟨a, ρ, hρ, t, rfl⟩
    have hn : 7 / 8 ≤ ‖ρ • (T (pairComp cmp i a) (t, pairPath W Γ a (φ ρ)) : E4)‖ := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [hρ.1])]
      exact hρ.1
    exact ⟨(mem_carrier_fold hd (.inr hn)).2 ⟨a, ρ, ⟨by linarith [hρ.1], hρ.2⟩, t, rfl⟩, hn⟩

/-- The points of a fold near the inner sphere. -/
private theorem carrier_fold_inner (hd : ∀ a, dir a * dir a = 1)
    (hm : IsMotion (pairComp cmp i) (pairDir dir) (pairPath W Γ)) (hφ : ContDiff ℝ ∞ φ) :
    (fun z : E4 => (9 / 16 : ℝ) • z) ''
        carrier T (motionShape (pairComp cmp i) (pairDir dir) (pairPath W Γ) (8 / 9) φ) =
      {z | z ∈ carrier T (ofCurves (pairComp cmp i) (foldCurve W dir Γ fun ρ => φ (16 / 9 * ρ))) ∧
        ‖z‖ ≤ 9 / 16} := by
  ext z
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, ρ, hρ, t, rfl⟩ := (mem_carrier_motionShape hm (by norm_num) hφ).1 hz
    have hn : ‖(9 / 16 * ρ) • (T (pairComp cmp i a) (t, pairPath W Γ a (φ ρ)) : E4)‖ ≤ 9 / 16 := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [hρ.1])]
      linarith [hρ.2]
    simp only [smul_smul]
    refine ⟨(mem_carrier_fold hd (.inl hn)).2
      ⟨a, 9 / 16 * ρ, ⟨by linarith [hρ.1], by linarith [hρ.2]⟩, t, ?_⟩, hn⟩
    rw [← mul_assoc]
    norm_num
  · rintro ⟨hz, hn⟩
    obtain ⟨a, ρ, hρ, t, rfl⟩ := (mem_carrier_fold hd (.inl hn)).1 hz
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [hρ.1])] at hn
    refine ⟨(16 / 9 * ρ) • (T (pairComp cmp i a) (t, pairPath W Γ a (φ (16 / 9 * ρ))) : E4),
      (mem_carrier_motionShape hm (by norm_num) hφ).2 ⟨a, 16 / 9 * ρ,
        ⟨by linarith [hρ.1], by linarith⟩, t, rfl⟩, ?_⟩
    simp only [smul_smul, ← mul_assoc]
    norm_num

/-- A schedule over fewer radii is one over more. -/
theorem IsSchedule.mono {r r' : ℝ} (h : IsSchedule r φ x y) (hr : r' ≤ r) : IsSchedule r' φ x y :=
  ⟨h.contDiff, h.mem, h.exists_margin.imp fun _ ⟨hδ, lo, hi⟩ => ⟨hδ, fun ρ hρ => lo ρ (by linarith),
    hi⟩⟩

end Shape

variable {W : σ → ℝ → ℂ} {i : Fin m} {Γ : ℝ → ℝ → ℂ}

/-- Diagrams with the points of a fold have its map. -/
theorem Theory.totalMap_eq_of_foldPoints {A : Theory.{0} R N}
    (hI : ∀ K : SphereLink, A.IgnoresFraming K) [Finite σ] (h : IsBornMotion cmp dir W i Γ 0)
    (hφ : IsSchedule (1 / 2) φ x y) (D D' : Diagram (fun _ : Unit => K) K')
    (hb : ∀ x ∈ closedBall (0 : E4) 1, (D.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hb' : ∀ x ∈ closedBall (0 : E4) 1, (D'.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hD : D.surface.carrier = carrier T (ofCurves (pairComp cmp i) (foldCurve W dir Γ φ)))
    (hD' : D'.surface.carrier = carrier T (ofCurves (pairComp cmp i) (foldCurve W dir Γ φ))) :
    A.totalMap D' = A.totalMap D :=
  A.totalMap_eq_of_straightCurves hI (by norm_num) (contDiff_foldCurve h hφ.contDiff)
    (fun α _ hu => foldLevel_mem_Icc h.motion.dir_sq α hu) (foldCurve_injective h hφ.mem)
    (hasStraightEnds_foldCurve h.motion.dir_sq hφ) D D' hb hb' hD hD'

/-- **Folds commute with motions**: the fold over the arc before the motion, followed by the
motion, is the motion followed by the fold over the arc after it. -/
theorem Theory.totalMap_fold_comm {A : Theory.{0} R N}
    (hI : ∀ K : SphereLink, A.IgnoresFraming K) [Fintype σ] (h : IsBornMotion cmp dir W i Γ 0)
    (hre₀ : (deriv (Γ 0) (1 / 2)).re ≠ 0) (hre₁ : (deriv (Γ 1) (1 / 2)).re ≠ 0)
    (hK : IsPlaced T K (pairComp cmp i) (fun a => pairPath W Γ a 0) (pairDir dir))
    (hK' : IsPlaced T K' (pairComp cmp i) (fun a => pairPath W Γ a 1) (pairDir dir))
    {e : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space K' d}
    (he : A.IsMotionMap (pairComp cmp i) (pairDir dir) (pairPath W Γ) T 0 1 e)
    (E : Diagram (fun _ : Unit => K) K) (E' : Diagram (fun _ : Unit => K') K')
    (hb : ∀ x ∈ closedBall (0 : E4) 1, (E.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hb' : ∀ x ∈ closedBall (0 : E4) 1, (E'.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hE : E.surface.carrier =
      carrier T (ofCurves (pairComp cmp i) (foldCurve W dir Γ fun _ => 0)))
    (hE' : E'.surface.carrier =
      carrier T (ofCurves (pairComp cmp i) (foldCurve W dir Γ fun _ => 1))) :
    e ∘ₗ A.totalMap E = A.totalMap E' ∘ₗ e := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hm : IsMotion (pairComp cmp i) (pairDir dir) (pairPath W Γ) := by
    simpa using h.isMotion_pairPath h0
  obtain ⟨F, hbF, hF⟩ := exists_foldDiagram h (isSchedule_const h0) (fun _ => hre₀) hK hK
  obtain ⟨F', hbF', hF'⟩ := exists_foldDiagram h (isSchedule_const h1) (fun _ => hre₁) hK' hK'
  rw [A.totalMap_eq_of_foldPoints hI h (isSchedule_const h0) F E (fun q _ => hbF q) hb
      hF.carrier_eq hE,
    A.totalMap_eq_of_foldPoints hI h (isSchedule_const h1) F' E' (fun q _ => hbF' q) hb'
      hF'.carrier_eq hE']
  have hd := h.motion.dir_sq
  obtain ⟨φ, hφ, -⟩ := exists_isSchedule (r := 7 / 8) (by norm_num) h0 h1
  obtain ⟨χ, hχ, -⟩ := exists_isSchedule (r := 8 / 9) (by norm_num) h0 h1
  obtain ⟨δ, hδ, lo, hi⟩ := hφ.exists_margin
  obtain ⟨δ', hδ', lo', hi'⟩ := hχ.exists_margin
  set ψ : ℝ → ℝ := fun ρ => χ (16 / 9 * ρ) with hψdef
  have hψ : IsSchedule (1 / 2) ψ 0 1 :=
    ⟨hχ.contDiff.comp (contDiff_const.mul contDiff_id), fun _ => hχ.mem _, 9 / 16 * δ',
      by positivity, fun ρ hρ => lo' _ (by linarith), fun ρ hρ => hi' _ (by linarith)⟩
  have hφ' : IsSchedule (1 / 2) φ 0 1 := hφ.mono (by norm_num)
  have eφ : ∀ ρ ≤ 7 / 8, φ ρ = 0 := fun ρ hρ => lo ρ (by linarith)
  have eψ : ∀ ρ, 9 / 16 ≤ ρ → ψ ρ = 1 := fun ρ hρ => hi' _ (by linarith)
  obtain ⟨D, hbD, hD⟩ := exists_foldDiagram h hφ'
    (fun b => by rw [eφ _ (by cases b <;> norm_num)]; exact hre₀) hK hK'
  obtain ⟨D', hbD', hD'⟩ := exists_foldDiagram h hψ
    (fun b => by rw [eψ _ (by cases b <;> norm_num)]; exact hre₁) hK hK'
  have key := A.totalMap_eq_of_foldSchedules (A.ignoresSweptFields_of_ignoresFraming hI T) h hφ' hψ
    D D' hbD hbD' hD hD'
  have hball : ∀ {ρ : ℝ} (hρ : 0 < ρ) q, (Ball.affine 0 ρ hρ).toFun q = ρ • q := fun hρ q => by
    simp [Ball.affine]
  have inside : A.totalMap D = e ∘ₗ A.totalMap F := by
    have hK₀ : IsPlaced T K (pairComp cmp i) (fun a => pairPath W Γ a (φ (7 / 8)))
        (pairDir dir) := by
      rwa [eφ _ le_rfl]
    obtain ⟨g, D₂, F₂, e₁, e₂, b₁, b₂, c₁, c₂⟩ := A.exists_common_inside D F (r := 1 / 2)
      (ρ := 7 / 8) (by norm_num) (by norm_num) (by norm_num) hbD hbF
      (crosses_fold h hφ.contDiff (by norm_num) (.inr le_rfl) hD hK₀ (hball _))
      (crosses_fold h contDiff_const (by norm_num) (.inr le_rfl) hF hK (hball _))
      (hD.agreesAt hF fun j p v hp => by
        have hJ : ∀ ρ ∈ Iic (7 / 8 : ℝ), φ =ᶠ[𝓝 ρ] fun _ => 0 := fun ρ hρ => by
          filter_upwards [Iic_mem_nhds (show ρ < 7 / 8 + δ by linarith [mem_Iic.1 hρ])] with v hv
            using lo v hv
        exact ⟨mem_foldShape hd hJ hp, mem_foldShape hd (fun ρ hρ => (hJ ρ hρ).symm) hp⟩)
    rw [hD.carrier_eq, carrier_fold_outer hd hm hφ.contDiff] at c₁
    rw [hF.carrier_eq, carrier_fold_outer hd hm contDiff_const] at c₂
    rw [e₁, e₂, he.totalMap_eq hI hm (by norm_num) hφ hK hK' D₂ (fun q _ => b₁ q) c₁,
      (A.isMotionMap_id hm h0 hK).totalMap_eq hI hm (by norm_num) (isSchedule_const h0) hK hK F₂
        (fun q _ => b₂ q) c₂, LinearMap.id_comp]
  have outside : A.totalMap D' = A.totalMap F' ∘ₗ e := by
    have hK₁ : IsPlaced T K' (pairComp cmp i) (fun a => pairPath W Γ a (ψ (9 / 16)))
        (pairDir dir) := by
      rwa [eψ _ le_rfl]
    obtain ⟨g, D₁, F₁, e₁, e₂, b₁, b₂, c₁, c₂⟩ := A.exists_common_outside D' F' (r := 1 / 2)
      (ρ := 9 / 16) (by norm_num) (by norm_num) (by norm_num) hbD' hbF'
      (crosses_fold h hψ.contDiff (by norm_num) (.inl le_rfl) hD' hK₁ (hball _))
      (crosses_fold h contDiff_const (by norm_num) (.inl le_rfl) hF' hK' (hball _))
      (hD'.agreesAt hF' fun j p v hp => by
        have hJ : ∀ ρ ∈ Ici (9 / 16 : ℝ), ψ =ᶠ[𝓝 ρ] fun _ => 1 := fun ρ hρ => by
          filter_upwards [Ici_mem_nhds (show 9 / 16 * (1 - δ') < ρ by linarith [mem_Ici.1 hρ])]
            with v hv using hi' _ (by linarith [mem_Ici.1 hv])
        exact ⟨mem_foldShape hd hJ hp, mem_foldShape hd (fun ρ hρ => (hJ ρ hρ).symm) hp⟩)
    have hinj := (smul_right_injective E4 (show (9 / 16 : ℝ) ≠ 0 by norm_num)).image_injective
    rw [hD'.carrier_eq, ← carrier_fold_inner hd hm hχ.contDiff] at c₁
    rw [hF'.carrier_eq, ← carrier_fold_inner hd hm (φ := fun _ => 1) contDiff_const] at c₂
    have hr : (1 / 2 : ℝ) / (9 / 16) = 8 / 9 := by norm_num
    rw [hr] at b₁ b₂
    rw [e₁, e₂, he.totalMap_eq hI hm (by norm_num) hχ hK hK' D₁ b₁ (hinj c₁),
      (A.isMotionMap_id hm h1 hK').totalMap_eq hI hm (by norm_num) (isSchedule_const h1) hK' hK' F₁
        b₂ (hinj c₂), LinearMap.comp_id]
  rw [← inside, ← outside, key]

end Lasagna

end
