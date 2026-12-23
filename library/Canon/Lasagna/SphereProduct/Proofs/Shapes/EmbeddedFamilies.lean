/-
Cobordisms swept by embedded curves that move, for algebras that do not see the framings.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Carried
import Canon.Lasagna.SphereProduct.Proofs.Shapes.CurveFamilies
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear

/-!
# Embedded families of curves

A diagram is swept by curves up to its framing if its points and positive bases are those of their
shape.  When the map of such a diagram does not depend on the framing, curves that move embedded,
with the vector `I` allowed to become tangent, keep the map: near every time the motion extends to
diffeomorphisms of the shell, which carry the diagrams of one time to diagrams of the other.

## Main definitions and results

* `Lasagna.Surface.IsSweptBy T S s`: the points and the positive bases are those of the shape.
* `Lasagna.Theory.IgnoresSweptFields A T`: the maps of such diagrams ignore the framing.
* `Lasagna.Theory.totalMap_eq_of_embeddedFamily`: the maps agree.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m}

/-- The surface is **swept by the shape up to its framing**. -/
structure Surface.IsSweptBy (T : Knot.Tube L) (S : Surface (𝓡 4) E4) (s : Shape m) : Prop where
  /-- The points. -/
  carrier_eq : S.carrier = Shape.carrier T s
  /-- The positive bases. -/
  frames_eq : S.frames = Shape.frames T s

/-- A swept surface is swept up to its framing. -/
theorem Surface.HasShape.isSweptBy {T : Knot.Tube L} {S : Surface (𝓡 4) E4} {s : Shape m}
    (h : S.HasShape T s) : S.IsSweptBy T s :=
  ⟨h.carrier_eq, h.frames_eq⟩

/-- The curves have **straight ends**: at both ends of the parameter they reach the radius `r` or
`1`, and outside a middle interval, whose radii keep off both by a margin, the place in the disc
stands still. -/
def Shape.HasStraightEnds {κ : Type} (r : ℝ) (curve : κ → ℝ → ℝ × ℂ) : Prop :=
  ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∃ δ > (0 : ℝ), ∀ α,
    ((curve α 0).1 = r ∨ (curve α 0).1 = 1) ∧ ((curve α 1).1 = r ∨ (curve α 1).1 = 1) ∧
    (∀ u ∈ Icc η (1 - η), (curve α u).1 ∈ Ioo (r + δ) (1 - δ)) ∧
    (∀ u ∈ Icc 0 η, (curve α u).2 = (curve α 0).2) ∧
    ∀ u ∈ Icc (1 - η) 1, (curve α u).2 = (curve α 1).2

variable {R : Type} [CommRing R] {N : ℕ}

/-- The algebra **ignores the framings of swept diagrams**: two diagrams with one centred ball,
swept up to their framings by the same embedded curves of the shell with straight ends, have one
map. -/
def Theory.IgnoresSweptFields (A : Theory.{0} R N) (T : Knot.Tube L) : Prop :=
  ∀ {K K' : SphereLink} {κ : Type} [Finite κ] (comp : κ → Fin m) (curve : κ → ℝ → ℝ × ℂ) (r : ℝ),
    r ∈ Ioo (0 : ℝ) 1 → (∀ α, ContDiff ℝ ∞ (curve α)) →
    (∀ α, ∀ u ∈ Icc (0 : ℝ) 1, (curve α u).1 ∈ Icc r 1 ∧ deriv (curve α) u ≠ 0) →
    (∀ α β, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, comp α = comp β →
      curve α u = curve β v → α = β ∧ u = v) →
    Shape.HasStraightEnds r curve →
    ∀ D D' : Diagram (fun _ : Unit => K) K',
      (∀ x ∈ closedBall (0 : E4) 1, (D.ball ()).toFun x = r • x) →
      (∀ x ∈ closedBall (0 : E4) 1, (D'.ball ()).toFun x = r • x) →
      D.surface.IsSweptBy T (Shape.ofCurves comp curve) →
      D'.surface.IsSweptBy T (Shape.ofCurves comp curve) → A.totalMap D' = A.totalMap D

variable {T : Knot.Tube L}

/-- A family of the pairs supported in the shell carries the diagrams swept by a shape to those
swept by the moved one, with the same map, and back. -/
theorem Theory.exists_sweptBy_map (A : Theory.{0} R N) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {Φ : Fin m → ℝ → ℝ × ℂ → ℝ × ℂ}
    (hΦ : ∀ i, Manifold.IsSupportedFamily (Ioo r 1 ×ˢ univ) (Φ i)) {S : Shape m}
    (hpos : ∀ i p v, (i, p, v) ∈ S → 0 < p.1) {K K' : SphereLink}
    (D : Diagram (fun _ : Unit => K) K')
    (hb : ∀ x ∈ closedBall (0 : E4) 1, (D.ball ()).toFun x = r • x) :
    (D.surface.IsSweptBy T S → ∃ D' : Diagram (fun _ : Unit => K) K',
      (∀ x ∈ closedBall (0 : E4) 1, (D'.ball ()).toFun x = r • x) ∧
        D'.surface.IsSweptBy T (Shape.map (fun i => Φ i 1) S) ∧ A.totalMap D' = A.totalMap D) ∧
    (D.surface.IsSweptBy T (Shape.map (fun i => Φ i 1) S) →
      ∃ D' : Diagram (fun _ : Unit => K) K', (∀ x ∈ closedBall (0 : E4) 1, (D'.ball ()).toFun x = r • x) ∧
        D'.surface.IsSweptBy T S ∧ A.totalMap D' = A.totalMap D) := by
  have hopen : IsOpen (Ioo r 1 ×ˢ (univ : Set ℂ)) := isOpen_Ioo.prod isOpen_univ
  obtain ⟨Θ, hΘ, hΘeq⟩ := exists_shellLift (fun _ => hopen)
    (fun _ p hp => hr.1.trans hp.1.1) hΦ T
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  let f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 :=
    { toFun := Θ 1
      invFun := Θ' 1
      left_inv := fun x => (hinv 1 x).1
      right_inv := fun x => (hinv 1 x).2
      contMDiff_toFun := (hΘ.contDiff 1).contMDiff
      contMDiff_invFun := (hΘ'.contDiff 1).contMDiff }
  set G := {x | ∃ i, ∃ p ∈ Ioo r 1 ×ˢ (univ : Set ℂ), ∃ t,
    x = shellMap T i (p.1, t, p.2)} with hG
  have hnorm : ∀ x ∈ G, r < ‖x‖ ∧ ‖x‖ < 1 := by
    rintro x ⟨i, p, hp, t, rfl⟩
    rw [shellMap, norm_smul, BraidShell.norm_chart, mul_one, Real.norm_eq_abs,
      abs_of_pos (hr.1.trans hp.1.1)]
    exact hp.1
  have hL : Shape.Lifts T (Θ 1) (fun i => Φ i 1) S := fun i p v hS =>
    ⟨((hΦ i).contDiff 1).differentiable (by simp) p, fun t =>
      ⟨(hΘ.contDiff 1).differentiable (by simp) _, by
        filter_upwards [continuous_fst.continuousAt.eventually_mem
          (show Ioi (0 : ℝ) ∈ 𝓝 (p.1, t, p.2).1 from isOpen_Ioi.mem_nhds (hpos i p v hS))] with q hq
        exact hΘeq 1 i (q.1, q.2.2) q.2.1 hq⟩⟩
  have hpres : ∀ {Ψ : ℝ → E4 → E4}, Manifold.IsSupportedFamily G Ψ →
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) (Ψ 1) := by
    intro Ψ hΨ x
    let B : E4 ≃L[ℝ] E4 := (LinearEquiv.ofBijective (fderiv ℝ (Ψ 1) x : E4 →ₗ[ℝ] E4)
      (hΨ.bijective_fderiv 1 x)).toContinuousLinearEquiv
    obtain ⟨C, hC, hCo⟩ :=
      Manifold.Orientation.euclidean_preserves_of_det_pos B (hΨ.det_fderiv_pos 1 x) x
    refine ⟨C, fun v => (hC v).trans ?_, hCo⟩
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, B.fderiv]
    rfl
  have hcl : ∀ x, ‖x‖ ≤ r ∨ 1 ≤ ‖x‖ → x ∉ G := fun x hx hxG => by
    rcases hx with hx | hx <;> linarith [(hnorm x hxG).1, (hnorm x hxG).2]
  have hball : ∀ g : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4, (∀ x ∉ G, g x = x) →
      g '' closedBall 0 1 = closedBall 0 1 ∧ (∀ p ∈ sphere (0 : E4) 1, g p = p) ∧
        ∀ p ∈ closedBall (0 : E4) 1, g (r • p) = r • p := by
    intro g hg
    refine ⟨Subset.antisymm ?_ fun y hy => ?_, fun p hp => hg p (hcl p (.inr ?_)),
      fun p hp => hg _ (hcl _ (.inl ?_))⟩
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hxG : g x ∈ G
      · exact mem_closedBall_zero_iff.2 (hnorm _ hxG).2.le
      · rwa [g.injective (hg (g x) hxG)]
    · by_cases hyG : g.symm y ∈ G
      · exact ⟨g.symm y, mem_closedBall_zero_iff.2 (hnorm _ hyG).2.le, g.apply_symm_apply y⟩
      · refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
        rwa [show g.symm y = y from (hg _ hyG).symm.trans (g.apply_symm_apply y)]
    · exact (mem_sphere_zero_iff_norm.1 hp).ge
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
      exact mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 hp)
  have hfid : ∀ x ∉ G, f x = x := fun x hx => hΘ.eq_of_notMem 1 hx
  have hgid : ∀ x ∉ G, f.symm x = x := fun x hx => hΘ'.eq_of_notMem 1 hx
  have push : ∀ g : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4, (∀ x ∉ G, g x = x) →
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) g →
      ∃ D' : Diagram (fun _ : Unit => K) K',
        (∀ x ∈ closedBall (0 : E4) 1, (D'.ball ()).toFun x = r • x) ∧
        D'.surface.carrier = g '' D.surface.carrier ∧
        D'.surface.frames =
          Prod.map (tangentMap (𝓡 4) (𝓡 4) g) (tangentMap (𝓡 4) (𝓡 4) g) '' D.surface.frames ∧
        A.totalMap D' = A.totalMap D := by
    intro g hg hgp
    obtain ⟨h1, h2, h3⟩ := hball g hg
    obtain ⟨D', hD'b, hD'S⟩ := D.exists_carried g hgp h1 h2
    have e : ∀ x ∈ closedBall (0 : E4) 1, (D'.ball ()).toFun x = r • x := fun x hx => by
      rw [hD'b]
      exact (congrArg g (hb x hx)).trans (h3 x hx)
    refine ⟨D', e, by rw [hD'S]; rfl, by rw [hD'S]; rfl,
      A.totalMap_eq_of_carried D D' g hgp h1 h2 (fun p hp => ?_) (by rw [hD'S]; rfl)
        (by rw [hD'S]; rfl) (by rw [hD'S]; rfl)⟩
    rw [e p hp, hb p hp, h3 p hp]
  constructor
  · intro hD
    obtain ⟨D', e, hc, hf, hA⟩ := push f hfid (hpres hΘ)
    refine ⟨D', e, ⟨?_, ?_⟩, hA⟩
    · rw [hc, hD.carrier_eq]
      exact Shape.image_carrier hL
    · rw [hf, hD.frames_eq]
      exact Shape.image_frames hL
  · intro hD
    obtain ⟨D', e, hc, hf, hA⟩ := push f.symm hgid (hpres hΘ')
    refine ⟨D', e, ⟨?_, ?_⟩, hA⟩
    · rw [hc, hD.carrier_eq, ← Shape.image_carrier hL, image_image]
      exact (image_congr fun x _ => f.symm_apply_apply x).trans (image_id' _)
    · rw [hf, hD.frames_eq, ← Shape.image_frames hL, image_image]
      refine (image_congr fun q _ => ?_).trans (image_id' _)
      exact Prod.ext (tangentMap_symm_tangentMap f q.1)
        (tangentMap_symm_tangentMap f q.2)

variable {κ : Type} [Finite κ] {comp : κ → Fin m} {r η : ℝ} {c : κ → ℝ → ℝ → ℝ × ℂ}

/-- **Moving embedded curves keep the map**, where swept diagrams ignore their framings. -/
theorem Theory.totalMap_eq_of_embeddedFamily (A : Theory.{0} R N)
    (hF : A.IgnoresSweptFields T) (hr : r ∈ Ioo (0 : ℝ) 1)
    (h : Shape.IsEmbeddedFamily comp r η c) (hend : Shape.HasStraightEnds r fun α => c α 1)
    {K K' : SphereLink}
    (D D' : Diagram (fun _ : Unit => K) K')
    (hb : ∀ x ∈ closedBall (0 : E4) 1, (D.ball ()).toFun x = r • x)
    (hb' : ∀ x ∈ closedBall (0 : E4) 1, (D'.ball ()).toFun x = r • x)
    (hD : D.surface.IsSweptBy T (Shape.ofCurves comp fun α => c α 0))
    (hD' : D'.surface.IsSweptBy T (Shape.ofCurves comp fun α => c α 1)) :
    A.totalMap D' = A.totalMap D := by
  let P : Icc (0 : ℝ) 1 → Prop := fun s => ∃ E : Diagram (fun _ : Unit => K) K',
    (∀ x ∈ closedBall (0 : E4) 1, (E.ball ()).toFun x = r • x) ∧
      E.surface.IsSweptBy T (Shape.ofCurves comp fun α => c α s.1) ∧ A.totalMap E = A.totalMap D
  have hloc : IsLocallyConstant P := (IsLocallyConstant.iff_eventually_eq P).2 fun s₀ => by
    choose G C hG hG0 hC hCO hGC hGc using h.exists_displacement hr.2 s₀.2
    obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun i =>
      Manifold.eventually_nnnorm_fderiv_le (hG i) (hG0 i) (hC i) (hGC i) (η := 1 / 2) (by norm_num))
    filter_upwards [ball_mem_nhds s₀ hδ] with s hs
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hs
    set σ : ℝ → ℝ := fun t => Real.smoothTransition t * (s.1 - s₀.1)
    have hσ : ∀ t, dist (σ t) 0 < δ := fun t => by
      rw [Real.dist_0_eq_abs, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one t)).trans_lt hs
    let Φ : Fin m → ℝ → ℝ × ℂ → ℝ × ℂ := fun i t x => x + G i (σ t) x
    have hΦ : ∀ i, Manifold.IsSupportedFamily (Ioo r 1 ×ˢ univ) (Φ i) := fun i =>
      Manifold.isSupportedFamily_add
        ((hG i).comp ((((Real.smoothTransition.contDiff.mul contDiff_const).comp
          contDiff_fst)).prodMk contDiff_snd))
        (fun x => by simp [σ, Real.smoothTransition.zero, hG0 i]) (hC i) (hCO i)
        (fun t x hx => hGC i _ x hx) fun t => hsmall (hσ t) i
    have hd : ∀ t α, Differentiable ℝ (c α t) := fun t α =>
      ((h.contDiff α).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have hmap : Shape.map (fun i => Φ i 1) (Shape.ofCurves comp fun α => c α s₀.1) =
        Shape.ofCurves comp fun α => c α s.1 := by
      refine Shape.map_ofCurves (fun i => ((hΦ i).contDiff 1).differentiable (by simp)) (hd _) (hd _)
        fun α u hu => ?_
      show c α s₀.1 u + G (comp α) (σ 1) (c α s₀.1 u) = _
      rw [hGc (comp α) α rfl (σ 1) u hu]
      simp [σ, Real.smoothTransition.one]
    have hpos : ∀ i p v, (i, p, v) ∈ (Shape.ofCurves comp fun α => c α s₀.1) → 0 < p.1 := by
      rintro i p v ⟨α, u, hu, a, -, e⟩
      obtain ⟨-, rfl, -⟩ := by simpa using e
      exact hr.1.trans_le (h.mem_Icc α _ s₀.2 u hu).1
    refine propext ⟨?_, ?_⟩
    · rintro ⟨E, hE, hES, hEA⟩
      rw [← hmap] at hES
      obtain ⟨E', hE', hE'S, hA⟩ := (A.exists_sweptBy_map hr hΦ hpos E hE).2 hES
      exact ⟨E', hE', hE'S, hA.trans hEA⟩
    · rintro ⟨E, hE, hES, hEA⟩
      obtain ⟨E', hE', hE'S, hA⟩ := (A.exists_sweptBy_map hr hΦ hpos E hE).1 hES
      exact ⟨E', hE', hmap ▸ hE'S, hA.trans hEA⟩
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨E, hE, hES, hEA⟩ :=
    (hloc.apply_eq_of_preconnectedSpace ⟨1, h1⟩ ⟨0, by simp⟩).mpr ⟨D, hb, hD, rfl⟩
  rw [← hEA]
  exact hF comp (fun α => c α 1) r hr
    (fun α => (h.contDiff α).comp (contDiff_const.prodMk contDiff_id))
    (fun α u hu => ⟨h.mem_Icc α 1 h1 u hu, h.deriv_ne_zero α 1 h1 u hu⟩)
    (fun α β u hu v hv => h.injective 1 h1 α β u hu v hv) hend E D' hE hb' hES hD'

end Lasagna

end
