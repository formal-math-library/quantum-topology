import Canon.Lemmas.CobordismLow.Arcs
import Canon.Lemmas.CobordismLow.Profiles
import Canon.Lemmas.CobordismLow.Transfer.PlaneMapGlue

/-!
# Existence of transfers along relabellings

Outside a box of the plane a framed 2-bordism is the product on one of its ends or on one of its
two objects, so relabellings of the ends say where its points go there. The points inside pass
through fresh coordinates of `ℓ²`, and the framing is pushed forward: every framed 2-bordism has a
transfer along every pair of relabellings over the same bijections.

## Main results

* `CobordismLow.FramedTwoBordism.exists_isTransfer`: transfers exist.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

namespace FramedSurface

variable {S S' T T' : FramedSurface} {f f' : SurfaceSpace → SurfaceSpace}

/-- Framed maps which are equal on an open part where their sources agree give targets which agree
where the points come from that part. -/
theorem agreeOn_of_eqOn_isFramedMap {U A : Set SurfaceSpace} (hU : IsOpen U)
    (hS : AgreeOn U S S') (hf : IsFramedMap f S T) (hf' : IsFramedMap f' S' T')
    (he : EqOn f f' (S.carrier ∩ U))
    (hT : ∀ q ∈ A, q ∈ T.carrier → ∃ p ∈ S.carrier, p ∈ U ∧ f p = q)
    (hT' : ∀ q ∈ A, q ∈ T'.carrier → ∃ p ∈ S'.carrier, p ∈ U ∧ f' p = q) :
    AgreeOn A T T' := by
  have hkey : ∀ p ∈ S.carrier, p ∈ U →
      f p ∈ T'.carrier ∧ T.frame (f p) = T'.frame (f p) := fun p hp hpU ↦ by
    have hset : S.carrier =ᶠ[𝓝 p] S'.carrier :=
      eventuallyEq_set.2 (hS.eventually_mem_iff hU hpU)
    have hev : f =ᶠ[𝓝[S.carrier] p] f' := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hpU)] with q hq hqU
      exact he ⟨hq, hqU⟩
    have hp' := (hS p hpU).1.1 hp
    refine ⟨he ⟨hp, hpU⟩ ▸ hf'.mapsTo hp', funext fun i ↦ ?_⟩
    rw [← hf.fderivWithin_frame hp, hev.fderivWithin_eq (he ⟨hp, hpU⟩),
      fderivWithin_congr_set hset, (hS p hpU).2, hf'.fderivWithin_frame hp', he ⟨hp, hpU⟩]
  have hsub : ∀ q ∈ A, q ∈ T'.carrier → q ∈ T.carrier := fun q hq h ↦ by
    obtain ⟨p, hp, hpU, rfl⟩ := hT' q hq h
    have hp' := (hS p hpU).1.2 hp
    exact he ⟨hp', hpU⟩ ▸ hf.mapsTo hp'
  intro q hq
  by_cases hm : q ∈ T.carrier
  · obtain ⟨p, hp, hpU, rfl⟩ := hT q hq hm
    exact ⟨iff_of_true hm (hkey p hp hpU).1, (hkey p hp hpU).2⟩
  · exact ⟨iff_of_false hm (mt (hsub q hq) hm),
      by rw [T.frame_eq_zero _ hm, T'.frame_eq_zero _ (mt (hsub q hq) hm)]⟩

/-- Positions which near a point agree with those of a framed embedding over the plane move no
tangent vector without height and time to zero. -/
theorem eq_zero_of_fderivWithin_position_of_agreeOn {P Q : SurfaceSpace → Ambient}
    {U : Set SurfaceSpace} (hU : IsOpen U) (hS : AgreeOn U S S')
    (hQ : IsFramedMap (overPlane Q) S' T') (he : EqOn P Q (S.carrier ∩ U)) {p v : SurfaceSpace}
    (hp : p ∈ S.carrier) (hpU : p ∈ U)
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier p)) (hv0 : heightTime v = 0)
    (hd : fderivWithin ℝ P S.carrier p v = 0) : v = 0 := by
  have hev : P =ᶠ[𝓝[S.carrier] p] Q := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hpU)] with q hq hqU
    exact he ⟨hq, hqU⟩
  rw [hev.fderivWithin_eq (he ⟨hp, hpU⟩),
    fderivWithin_congr_set (eventuallyEq_set.2 (hS.eventually_mem_iff hU hpU))] at hd
  exact eq_zero_of_fderivWithin_position hQ ((hS p hpU).1.1 hp)
    (hS.tangentConeAt_eq hU hpU ▸ hv) hv0 hd

end FramedSurface

variable {X X' Y Y' : FramedPoints} {e : X.Bijection X'} {e' : Y.Bijection Y'}
  {M N : FramedBordism X Y} {M' N' : FramedBordism X' Y'}

namespace FramedBordism.Relabelling

/-- A relabelling is injective on the surface. -/
theorem injOn_toFun (r : Relabelling e e' M M') :
    InjOn (overPlane fun q ↦ r.pos q.2) M.toSurface.carrier :=
  r.left_inv.injOn

end FramedBordism.Relabelling

namespace FramedTwoBordism

open scoped Classical in
/-- Positions given by two relabellings far below and far above and by two bijections at early and
late times. -/
def outerPos (R δ : ℝ) (r : FramedBordism.Relabelling e e' M M')
    (r' : FramedBordism.Relabelling e e' N N') (q : SurfaceSpace) : Ambient :=
  if q.1 < -R then r.pos q.2 else if R < q.1 then r'.pos q.2
    else if q.2.1 < δ then e.toFun q.2.2 else e'.toFun q.2.2

/-- The points outside the box `[-R, R] × [δ, R]` of heights and times. -/
def outside (R δ : ℝ) : Set SurfaceSpace :=
  belowHeight (-R) ∪ aboveHeight R ∪ (beforeTime δ ∪ afterTime R)

/-- Cut-off functions for the outer part: `α` lives in a box, `a` outside a smaller box, where the
cut-off `χ` is one, and `χ` is zero about the smallest box. -/
theorem exists_cutoffs {δ : ℝ} (R : ℝ) (hδ : 0 < δ) :
    ∃ (α a : ℝ × ℝ → ℝ) (χ : SurfaceSpace → ℝ), ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ a ∧
      ContDiff ℝ ∞ χ ∧ (∀ z, a z = 1 ∨ α z = 1) ∧
      (∀ q, a (heightTime q) ≠ 0 → q ∈ outside R δ ∧ χ =ᶠ[𝓝 q] fun _ ↦ (1 : ℝ)) ∧
      (∀ q, q ∉ outside R δ → χ =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ)) ∧
      ∀ q ∈ outside (R + 3) (δ / 6), α (heightTime q) = 0 ∧ a (heightTime q) = 1 := by
  obtain ⟨k, hk, hk1, hkl, hkr, -⟩ :=
    exists_bump (show -R - 2 < -R - 1 by linarith) (show R + 1 < R + 2 by linarith)
  obtain ⟨l, hl, hl1, hll, hlr, -⟩ :=
    exists_bump (show δ / 3 < 2 * δ / 3 by linarith) (show R + 1 < R + 2 by linarith)
  obtain ⟨k', hk', hk'1, hk'l, hk'r, -⟩ :=
    exists_bump (show -R - 3 < -R - 2 by linarith) (show R + 2 < R + 3 by linarith)
  obtain ⟨l', hl', hl'1, hl'l, hl'r, -⟩ :=
    exists_bump (show δ / 6 < δ / 3 by linarith) (show R + 2 < R + 3 by linarith)
  obtain ⟨k₀, hk₀, hk₀1, hk₀l, hk₀r, -⟩ :=
    exists_bump (show -R - 2 / 3 < -R - 1 / 3 by linarith) (show R + 1 / 3 < R + 2 / 3 by linarith)
  obtain ⟨l₀, hl₀, hl₀1, hl₀l, hl₀r, -⟩ :=
    exists_bump (show 2 * δ / 3 < 5 * δ / 6 by linarith)
      (show R + 1 / 3 < R + 2 / 3 by linarith)
  refine ⟨fun z ↦ k' z.1 * l' z.2, fun z ↦ 1 - k z.1 * l z.2,
    fun q ↦ 1 - k₀ q.1 * l₀ q.2.1, (hk'.comp contDiff_fst).mul (hl'.comp contDiff_snd),
    contDiff_const.sub ((hk.comp contDiff_fst).mul (hl.comp contDiff_snd)),
    contDiff_const.sub ((hk₀.comp contDiff_fst).mul (hl₀.comp (contDiff_fst.comp contDiff_snd))),
    fun z ↦ ?_, fun q h ↦ ?_, fun q h ↦ ?_, ?_⟩
  · rcases le_or_gt (-R - 2) z.1 with h1 | h1
    · rcases le_or_gt z.1 (R + 2) with h2 | h2
      · rcases le_or_gt (δ / 3) z.2 with h3 | h3
        · rcases le_or_gt z.2 (R + 2) with h4 | h4
          · exact Or.inr (by simp [hk'1 _ ⟨h1, h2⟩, hl'1 _ ⟨h3, h4⟩])
          · exact Or.inl (by simp [hlr _ h4.le])
        · exact Or.inl (by simp [hll _ h3.le])
      · exact Or.inl (by simp [hkr _ h2.le])
    · exact Or.inl (by simp [hkl _ h1.le])
  · have hq : q.1 < -R - 1 ∨ R + 1 < q.1 ∨ q.2.1 < 2 * δ / 3 ∨ R + 1 < q.2.1 := by
      by_contra hh
      simp only [not_or, not_lt] at hh
      exact h (by simp [heightTime, hk1 _ ⟨hh.1, hh.2.1⟩, hl1 _ ⟨hh.2.2.1, hh.2.2.2⟩])
    rcases hq with h | h | h | h
    · refine ⟨Or.inl (Or.inl (show q.1 < -R by linarith)), ?_⟩
      filter_upwards [(isOpen_belowHeight (-R - 1)).mem_nhds h] with y (hy : y.1 < -R - 1)
      simp [hk₀l y.1 (by linarith)]
    · refine ⟨Or.inl (Or.inr (show R < q.1 by linarith)), ?_⟩
      filter_upwards [(isOpen_aboveHeight (R + 1)).mem_nhds h] with y (hy : R + 1 < y.1)
      simp [hk₀r y.1 (by linarith)]
    · refine ⟨Or.inr (Or.inl (show q.2.1 < δ by linarith)), ?_⟩
      filter_upwards [(isOpen_beforeTime (2 * δ / 3)).mem_nhds h] with y (hy : y.2.1 < 2 * δ / 3)
      simp [hl₀l y.2.1 hy.le]
    · refine ⟨Or.inr (Or.inr (show R < q.2.1 by linarith)), ?_⟩
      filter_upwards [(isOpen_afterTime (R + 1)).mem_nhds h] with y (hy : R + 1 < y.2.1)
      simp [hl₀r y.2.1 (by linarith)]
  · simp only [outside, mem_union, not_or] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    filter_upwards [(isOpen_aboveHeight (-R - 1 / 3)).mem_nhds
      (show -R - 1 / 3 < q.1 by linarith [show -R ≤ q.1 from not_lt.1 h1]),
      (isOpen_belowHeight (R + 1 / 3)).mem_nhds
      (show q.1 < R + 1 / 3 by linarith [show q.1 ≤ R from not_lt.1 h2]),
      (isOpen_afterTime (5 * δ / 6)).mem_nhds
      (show 5 * δ / 6 < q.2.1 by linarith [show δ ≤ q.2.1 from not_lt.1 h3]),
      (isOpen_beforeTime (R + 1 / 3)).mem_nhds
      (show q.2.1 < R + 1 / 3 by linarith [show q.2.1 ≤ R from not_lt.1 h4])]
      with y (y1 : -R - 1 / 3 < y.1) (y2 : y.1 < R + 1 / 3) (y3 : 5 * δ / 6 < y.2.1)
        (y4 : y.2.1 < R + 1 / 3)
    simp [hk₀1 _ ⟨y1.le, y2.le⟩, hl₀1 _ ⟨y3.le, y4.le⟩]
  · rintro q (((h : q.1 < -(R + 3)) | (h : R + 3 < q.1)) |
      ((h : q.2.1 < δ / 6) | (h : R + 3 < q.2.1)))
    · simp [heightTime, hk'l q.1 (by linarith), hkl q.1 (by linarith)]
    · simp [heightTime, hk'r q.1 (by linarith), hkr q.1 (by linarith)]
    · simp [heightTime, hl'l q.2.1 h.le, hll q.2.1 (by linarith)]
    · simp [heightTime, hl'r q.2.1 (by linarith), hlr q.2.1 (by linarith)]

variable {r : FramedBordism.Relabelling e e' M M'} {r' : FramedBordism.Relabelling e e' N N'}
  {S : FramedSurface} {R δ δ₁ δ₂ : ℝ}

/-- Far below, the outer positions are those of the relabelling of the source. -/
theorem eqOn_outerPos_below :
    EqOn (outerPos R δ r r') (fun q ↦ r.pos q.2) (S.carrier ∩ belowHeight (-R)) :=
  fun _ hq ↦ if_pos hq.2

/-- Far above, the outer positions are those of the relabelling of the target. -/
theorem eqOn_outerPos_above (hR : 0 ≤ R) :
    EqOn (outerPos R δ r r') (fun q ↦ r'.pos q.2) (S.carrier ∩ aboveHeight R) := fun q hq ↦ by
  have h : R < q.1 := hq.2
  simp [outerPos, h, show ¬q.1 < -R by linarith]

/-- Early, the outer positions are those of the bijection of the sources. -/
theorem eqOn_outerPos_before (hA : AgreeOn (belowHeight (-R)) S M.toSurface)
    (hB : AgreeOn (aboveHeight R) S N.toSurface)
    (hr : ∀ q ∈ M.toSurface.carrier, q.2.1 < δ₁ → r.pos q.2 = e.toFun q.2.2)
    (hr' : ∀ q ∈ N.toSurface.carrier, q.2.1 < δ₂ → r'.pos q.2 = e.toFun q.2.2)
    (h₁ : δ ≤ δ₁) (h₂ : δ ≤ δ₂) :
    EqOn (outerPos R δ r r') (fun q ↦ e.toFun q.2.2) (S.carrier ∩ beforeTime δ) := fun q hq ↦ by
  have h : q.2.1 < δ := hq.2
  simp only [outerPos, h, if_true]
  split_ifs with h1 h2
  · exact hr q ((hA q h1).1.1 hq.1) (h.trans_le h₁)
  · exact hr' q ((hB q h2).1.1 hq.1) (h.trans_le h₂)
  · rfl

/-- Late, the outer positions are those of the bijection of the targets. -/
theorem eqOn_outerPos_after (hA : AgreeOn (belowHeight (-R)) S M.toSurface)
    (hB : AgreeOn (aboveHeight R) S N.toSurface)
    (hr : ∀ q ∈ M.toSurface.carrier, R < q.2.1 → r.pos q.2 = e'.toFun q.2.2)
    (hr' : ∀ q ∈ N.toSurface.carrier, R < q.2.1 → r'.pos q.2 = e'.toFun q.2.2) (hR : δ ≤ R) :
    EqOn (outerPos R δ r r') (fun q ↦ e'.toFun q.2.2) (S.carrier ∩ afterTime R) := fun q hq ↦ by
  have h : R < q.2.1 := hq.2
  simp only [outerPos, show ¬q.2.1 < δ by linarith, if_false]
  split_ifs with h1 h2
  · exact hr q ((hA q h1).1.1 hq.1) h
  · exact hr' q ((hB q h2).1.1 hq.1) h
  · rfl

/-- Positions which near every point of `W` are those of an injective framed map over the plane
become, cut off by a function equal to one near the points over `a ≠ 0` and to zero about the
points outside `W`, smooth positions which there move no tangent vector to zero and are
injective. -/
theorem contDiffOn_and_injOn_smul {W : Set SurfaceSpace} {a : ℝ × ℝ → ℝ} {χ : SurfaceSpace → ℝ}
    {Q : SurfaceSpace → Ambient} (hχ : ContDiff ℝ ∞ χ)
    (h1 : ∀ q, a (heightTime q) ≠ 0 → q ∈ W ∧ χ =ᶠ[𝓝 q] fun _ ↦ (1 : ℝ))
    (h0 : ∀ q, q ∉ W → χ =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ))
    (hmodel : ∀ p ∈ W, ∃ (U : Set SurfaceSpace) (S' T' : FramedSurface)
      (P : SurfaceSpace → Ambient), IsOpen U ∧ p ∈ U ∧ AgreeOn U S S' ∧
        IsFramedMap (overPlane P) S' T' ∧ InjOn (overPlane P) S'.carrier ∧
        EqOn Q P (S.carrier ∩ U) ∧
        ∀ x y, heightTime x = heightTime y → x ∈ U → y ∈ U) :
    ContDiffOn ℝ ∞ (fun q ↦ χ q • Q q) S.carrier ∧
      InjOn (overPlane fun q ↦ χ q • Q q) {p | p ∈ S.carrier ∧ a (heightTime p) ≠ 0} ∧
      ∀ p ∈ S.carrier, a (heightTime p) ≠ 0 →
        ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier p), heightTime v = 0 →
          fderivWithin ℝ (fun q ↦ χ q • Q q) S.carrier p v = 0 → v = 0 := by
  have hQ : ∀ q, a (heightTime q) ≠ 0 → (fun q ↦ χ q • Q q) =ᶠ[𝓝 q] Q := fun q h ↦
    (h1 q h).2.mono fun y hy ↦ by simp [hy]
  refine ⟨fun p hp ↦ ?_, ?_, fun p hp hpa v hv hv0 hd ↦ ?_⟩
  · by_cases hpW : p ∈ W
    · obtain ⟨U, S', T', P, hU, hpU, hS', hP, -, he, -⟩ := hmodel p hpW
      have hev : Q =ᶠ[𝓝[S.carrier] p] P := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hpU)] with q hq hqU
        exact he ⟨hq, hqU⟩
      exact hχ.contDiffWithinAt.smul
        (((contDiffOn_of_overPlane hP.contDiffOn p ((hS' p hpU).1.1 hp)).congr_set
          (eventuallyEq_set.2 (hS'.eventually_mem_iff hU hpU)).symm).congr_of_eventuallyEq_of_mem
            hev hp)
    · exact (contDiffWithinAt_const (c := (0 : Ambient))).congr_of_eventuallyEq_of_mem
        (eventually_nhdsWithin_of_eventually_nhds
          ((h0 p hpW).mono fun y hy ↦ by simp [hy])) hp
  · rintro p ⟨hp, hpa⟩ q ⟨hq, hqa⟩ heq
    obtain ⟨U, S', T', P, -, hpU, hS', -, hinj, he, hfib⟩ := hmodel p (h1 p hpa).1
    have hqU : q ∈ U := hfib p q (congrArg heightTime heq :) hpU
    refine hinj ((hS' p hpU).1.1 hp) ((hS' q hqU).1.1 hq) ?_
    have ep : χ p • Q p = Q p := (hQ p hpa).self_of_nhds
    have eq : χ q • Q q = Q q := (hQ q hqa).self_of_nhds
    simp only [overPlane, ep, eq] at heq
    rw [he ⟨hp, hpU⟩, he ⟨hq, hqU⟩] at heq
    exact heq
  · obtain ⟨U, S', T', P, hU, hpU, hS', hP, -, he, -⟩ := hmodel p (h1 p hpa).1
    rw [(hQ p hpa).filter_mono nhdsWithin_le_nhds |>.fderivWithin_eq
      (hQ p hpa).self_of_nhds] at hd
    exact eq_zero_of_fderivWithin_position_of_agreeOn hU hS' hP he hp hpU hv hv0 hd

/-- The image of a surface by a framed map over the plane agrees, over a part of the plane, with
the target of a surjective framed map over the plane which agrees with it there. -/
theorem agreeOn_of_overPlane {U : Set SurfaceSpace} {S S' T T' : FramedSurface}
    {P Q : SurfaceSpace → Ambient} (hU : IsOpen U)
    (hfib : ∀ x y, heightTime x = heightTime y → x ∈ U → y ∈ U) (hS : AgreeOn U S S')
    (hP : IsFramedMap (overPlane P) S T) (hT : T.carrier = overPlane P '' S.carrier)
    (hQ : IsFramedMap (overPlane Q) S' T') (he : EqOn P Q (S.carrier ∩ U))
    (hQT : ∀ q ∈ T'.carrier, ∃ p ∈ S'.carrier, overPlane Q p = q) : AgreeOn U T T' := by
  refine agreeOn_of_eqOn_isFramedMap hU hS hP hQ (fun q hq ↦ overPlane_congr (he hq))
    (fun q hq hqT ↦ ?_) fun q hq hqT ↦ ?_
  · rw [hT] at hqT
    obtain ⟨p, hp, rfl⟩ := hqT
    exact ⟨p, hp, hfib (overPlane P p) p rfl hq, rfl⟩
  · obtain ⟨p, hp, rfl⟩ := hQT q hqT
    exact ⟨p, hp, hfib (overPlane Q p) p rfl hq, rfl⟩

/-- Outside a large enough box a framed 2-bordism is a product and two relabellings of its ends
are the bijections of the objects at early and late times. -/
theorem exists_product_box (r : FramedBordism.Relabelling e e' M M')
    (r' : FramedBordism.Relabelling e e' N N') (S : FramedTwoBordism M N) :
    ∃ R δ : ℝ, 1 ≤ R ∧ 0 < δ ∧
      AgreeOn (belowHeight (-R)) S.toSurface M.toSurface ∧
      AgreeOn (aboveHeight R) S.toSurface N.toSurface ∧
      AgreeOn (beforeTime δ) S.toSurface X.sheet ∧ AgreeOn (afterTime R) S.toSurface Y.sheet ∧
      EqOn (outerPos R δ r r') (fun q ↦ e.toFun q.2.2) (S.toSurface.carrier ∩ beforeTime δ) ∧
      EqOn (outerPos R δ r r') (fun q ↦ e'.toFun q.2.2) (S.toSurface.carrier ∩ afterTime R) := by
  obtain ⟨a₀, hbot⟩ := S.exists_bottom
  obtain ⟨b₀, htop⟩ := S.exists_top
  obtain ⟨δ₀, hδ₀, hleft⟩ := S.exists_left
  obtain ⟨R₀, hright⟩ := S.exists_right
  obtain ⟨δ₁, hδ₁, hr⟩ := r.exists_collar
  obtain ⟨δ₂, hδ₂, hr'⟩ := r'.exists_collar
  obtain ⟨δ, hδ, hd₀, hd₁, hd₂, hd1⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ 1 :=
    ⟨min (min δ₀ δ₁) (min δ₂ 1), lt_min (lt_min hδ₀ hδ₁) (lt_min hδ₂ one_pos),
      by simp, by simp, by simp, by simp⟩
  obtain ⟨R, hR1, hRa, hRb, hR0, hRM, hRN⟩ : ∃ R : ℝ, 1 ≤ R ∧ -a₀ ≤ R ∧ b₀ ≤ R ∧ R₀ ≤ R ∧
      M.length ≤ R ∧ N.length ≤ R :=
    ⟨max (max (max 1 (-a₀)) (max b₀ R₀)) (max M.length N.length),
      by simp, by simp, by simp, by simp, by simp, by simp⟩
  have hA : AgreeOn (belowHeight (-R)) S.toSurface M.toSurface :=
    hbot.mono fun q (hq : q.1 < -R) ↦ show q.1 < a₀ by linarith
  have hB : AgreeOn (aboveHeight R) S.toSurface N.toSurface :=
    htop.mono fun q (hq : R < q.1) ↦ show b₀ < q.1 by linarith
  have hC : AgreeOn (beforeTime δ) S.toSurface X.sheet :=
    hleft.mono fun q (hq : q.2.1 < δ) ↦ show q.2.1 < δ₀ by linarith
  have hD : AgreeOn (afterTime R) S.toSurface Y.sheet :=
    hright.mono fun q (hq : R < q.2.1) ↦ show R₀ < q.2.1 by linarith
  exact ⟨R, δ, hR1, hδ, hA, hB, hC, hD,
    eqOn_outerPos_before hA hB (fun q hq ↦ (hr q hq).1) (fun q hq ↦ (hr' q hq).1) hd₁ hd₂,
    eqOn_outerPos_after (r := r) (r' := r') hA hB
      (fun q hq h ↦ (hr q hq).2 (by linarith)) (fun q hq h ↦ (hr' q hq).2 (by linarith))
      (hd1.trans hR1)⟩

/-- Every framed 2-bordism has a transfer along relabellings of its two ends over the same
bijections. -/
theorem exists_isTransfer (r : FramedBordism.Relabelling e e' M M')
    (r' : FramedBordism.Relabelling e e' N N') (S : FramedTwoBordism M N) :
    ∃ T, IsTransfer r r' S T := by
  obtain ⟨R, δ, hR1, hδ, hA, hB, hC, hD, oC, oD⟩ := exists_product_box r r' S
  have oA := eqOn_outerPos_below (S := S.toSurface) (R := R) (δ := δ) (r := r) (r' := r')
  have oB := eqOn_outerPos_above (S := S.toSurface) (δ := δ) (r := r) (r' := r')
    (zero_le_one.trans hR1)
  obtain ⟨α, a, χ, hα, ha, hχ, h11, ha0, hχ0, hbig⟩ := exists_cutoffs R hδ
  obtain ⟨hsmooth, hi₁, hv₁⟩ := contDiffOn_and_injOn_smul (S := S.toSurface)
    (W := outside R δ) (Q := outerPos R δ r r') hχ ha0 hχ0 (by
      rintro p ((h | h) | (h | h))
      · exact ⟨_, _, _, _, isOpen_belowHeight _, h, hA, r.isFramedMap, r.injOn_toFun, oA,
          fun x y he (hx : x.1 < -R) ↦ show y.1 < -R from (congrArg Prod.fst he :) ▸ hx⟩
      · exact ⟨_, _, _, _, isOpen_aboveHeight _, h, hB, r'.isFramedMap, r'.injOn_toFun, oB,
          fun x y he (hx : R < x.1) ↦ show R < y.1 from (congrArg Prod.fst he :) ▸ hx⟩
      · exact ⟨_, _, _, _, isOpen_beforeTime _, h, hC, e.isFramedMap, e.injOn_sheet, oC,
          fun x y he (hx : x.2.1 < δ) ↦ show y.2.1 < δ from
            (show x.2.1 = y.2.1 from congrArg Prod.snd he) ▸ hx⟩
      · exact ⟨_, _, _, _, isOpen_afterTime _, h, hD, e'.isFramedMap, e'.injOn_sheet, oD,
          fun x y he (hx : R < x.2.1) ↦ show R < y.2.1 from
            (show x.2.1 = y.2.1 from congrArg Prod.snd he) ▸ hx⟩)
  obtain ⟨T₀, g, hT, hf, hg, hgf, hgπ, hTc⟩ := exists_sweep_of_injOn hα ha S.isCompact_inter
    (P₀ := fun q ↦ q.2.2) (T₀ := S.toSurface) (isFramedMap_id _) (fun _ _ _ _ h ↦ h) hsmooth
    hi₁ hv₁ fun p _ ↦ Or.inr ((h11 (heightTime p)).imp_right Or.inl)
  set P := sweepPosition α a (fun q ↦ q.2.2) fun q ↦ χ q • outerPos R δ r r' q with hP
  -- outside the larger box the surface is moved by the given rules
  have hout : ∀ q ∈ outside (R + 3) (δ / 6), P q = outerPos R δ r r' q := fun q h ↦ by
    obtain ⟨hα0, ha1⟩ := hbig q h
    simp [hP, sweepPosition, hα0, ha1, (ha0 q (by simp [ha1])).2.self_of_nhds]
  have pA : EqOn P (fun q ↦ r.pos q.2) (S.toSurface.carrier ∩ belowHeight (-(R + 3))) :=
    fun q hq ↦ (hout q (Or.inl (Or.inl hq.2))).trans
      (oA ⟨hq.1, show q.1 < -R by linarith [show q.1 < -(R + 3) from hq.2]⟩)
  have pB : EqOn P (fun q ↦ r'.pos q.2) (S.toSurface.carrier ∩ aboveHeight (R + 3)) :=
    fun q hq ↦ (hout q (Or.inl (Or.inr hq.2))).trans
      (oB ⟨hq.1, show R < q.1 by linarith [show R + 3 < q.1 from hq.2]⟩)
  have pC : EqOn P (fun q ↦ e.toFun q.2.2) (S.toSurface.carrier ∩ beforeTime (δ / 6)) :=
    fun q hq ↦ (hout q (Or.inr (Or.inl hq.2))).trans
      (oC ⟨hq.1, show q.2.1 < δ by linarith [show q.2.1 < δ / 6 from hq.2]⟩)
  have pD : EqOn P (fun q ↦ e'.toFun q.2.2) (S.toSurface.carrier ∩ afterTime (R + 3)) :=
    fun q hq ↦ (hout q (Or.inr (Or.inr hq.2))).trans
      (oD ⟨hq.1, show R < q.2.1 by linarith [show R + 3 < q.2.1 from hq.2]⟩)
  let T : FramedTwoBordism M' N' :=
    { toSurface := T₀
      isCompact_inter := hTc
      exists_bottom := ⟨-(R + 3), agreeOn_of_overPlane (isOpen_belowHeight _)
        (fun x y he (hx : x.1 < -(R + 3)) ↦ show y.1 < _ from (congrArg Prod.fst he :) ▸ hx)
        (hA.mono fun q (hq : q.1 < -(R + 3)) ↦ show q.1 < -R by linarith) hf hT r.isFramedMap pA
        fun q hq ↦ ⟨_, r.isFramedMap_inv.mapsTo hq, r.right_inv hq⟩⟩
      exists_top := ⟨R + 3, agreeOn_of_overPlane (isOpen_aboveHeight _)
        (fun x y he (hx : R + 3 < x.1) ↦ show _ < y.1 from (congrArg Prod.fst he :) ▸ hx)
        (hB.mono fun q (hq : R + 3 < q.1) ↦ show R < q.1 by linarith) hf hT r'.isFramedMap pB
        fun q hq ↦ ⟨_, r'.isFramedMap_inv.mapsTo hq, r'.right_inv hq⟩⟩
      exists_left := ⟨δ / 6, by linarith, agreeOn_of_overPlane (isOpen_beforeTime _)
        (fun x y he (hx : x.2.1 < δ / 6) ↦ show y.2.1 < δ / 6 from
          (show x.2.1 = y.2.1 from congrArg Prod.snd he) ▸ hx)
        (hC.mono fun q (hq : q.2.1 < δ / 6) ↦ show q.2.1 < δ by linarith) hf hT e.isFramedMap pC
        fun q hq ↦ ⟨(q.1, (q.2.1, e.symm.toFun q.2.2)), e.symm.mapsTo_toFun hq,
          by simp only [overPlane]; rw [e.toFun_symm_toFun hq]⟩⟩
      exists_right := ⟨R + 3, agreeOn_of_overPlane (isOpen_afterTime _)
        (fun x y he (hx : R + 3 < x.2.1) ↦ show R + 3 < y.2.1 from
          (show x.2.1 = y.2.1 from congrArg Prod.snd he) ▸ hx)
        (hD.mono fun q (hq : R + 3 < q.2.1) ↦ show R < q.2.1 by linarith) hf hT e'.isFramedMap pD
        fun q hq ↦ ⟨(q.1, (q.2.1, e'.symm.toFun q.2.2)), e'.symm.mapsTo_toFun hq,
          by simp only [overPlane]; rw [e'.toFun_symm_toFun hq]⟩⟩ }
  have hgpos : EqOn (overPlane fun q ↦ (g q).2.2) g T₀.carrier := fun q hq ↦
    Prod.ext (congrArg Prod.fst (hgπ q hq).symm :)
      (Prod.ext (congrArg Prod.snd (hgπ q hq).symm :) rfl)
  exact ⟨T, ⟨P, fun q ↦ (g q).2.2, hf, hg.congr hgpos,
    fun q hq ↦ (hgpos (hf.mapsTo hq)).trans (hgf.1 hq), fun q hq ↦ by
      rw [hgpos hq]
      exact hgf.2 hq⟩, R + 3, δ / 6, by linarith, fun q hq ↦
    ⟨fun h ↦ pC ⟨hq, h⟩, fun h ↦ pD ⟨hq, h⟩, fun h ↦ pA ⟨hq, h⟩, fun h ↦ pB ⟨hq, h⟩⟩⟩

end FramedTwoBordism

end CobordismLow
