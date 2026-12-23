/-
Signed curves over the unit interval which are normalised Moore bordisms.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.Normalised
import Canon.Bridge.Proofs.Bord2.Geometry.SignedFrames
import Canon.Other.Proofs.Lemmas.TQFT.Extended.EmbeddedManifold
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Curves which are normalised Moore bordisms

A signed curve in `ℝ × ℓ²` which is the cylinder on `X` before `3 / 4`, the cylinder on `Y` after
some time below `1`, and compact over `[0, 1]`, is the normalisation of a Moore bordism from `X`
to `Y`.  Together with this: agreement of glued signed submanifolds with their pieces, and
preservation of orientations into agreeing signed submanifolds.

## Main results

* `Bridge.Bord2.exists_normalise_eq`.
* `Canon.SignedSubmanifold.glue_agreeOn_left`, `glue_agreeOn_right`, `preservesAt_of_agreeOn`.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Canon.SignedSubmanifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ε : Type*} [InvolutiveNeg ε]
  {d : ℕ} {M N : SignedSubmanifold ε d V} {U U' : Set V}

/-- On the first open set a glued submanifold is the first piece. -/
theorem glue_agreeOn_left (hU : IsOpen U) (hU' : IsOpen U') (h : AgreeOn (U ∩ U') M N) :
    AgreeOn U (glue M N hU hU' h) M := fun q hq => by
  refine ⟨⟨fun h' => ?_, fun h' => Or.inl ⟨h', hq⟩⟩, fun v a => ⟨fun h' => ?_, fun h' =>
    Or.inl ⟨hq, h'⟩⟩⟩
  · exact h'.elim And.left fun h'' => (h q ⟨hq, h''.2⟩).1.2 h''.1
  · exact h'.elim And.right fun h'' => ((h q ⟨hq, h''.1⟩).2 v a).2 h''.2

/-- On the second open set a glued submanifold is the second piece. -/
theorem glue_agreeOn_right (hU : IsOpen U) (hU' : IsOpen U') (h : AgreeOn (U ∩ U') M N) :
    AgreeOn U' (glue M N hU hU' h) N := fun q hq => by
  refine ⟨⟨fun h' => ?_, fun h' => Or.inr ⟨h', hq⟩⟩, fun v a => ⟨fun h' => ?_, fun h' =>
    Or.inr ⟨hq, h'⟩⟩⟩
  · exact h'.elim (fun h'' => (h q ⟨h''.2, hq⟩).1.1 h''.1) And.left
  · exact h'.elim (fun h'' => ((h q ⟨h''.1, hq⟩).2 v a).1 h''.2) And.right

/-- A map into two agreeing signed submanifolds preserves orientations into both or neither. -/
theorem preservesAt_of_agreeOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {o : Manifold.Orientation I X} {P P' : SignedSubmanifold ℤˣ d V} {U : Set V} {g : X → P.Space}
    {g' : X → P'.Space} {x : X} (hdim : finrank ℝ E = d) (hag : AgreeOn U P P')
    (hx : P.incl (g x) ∈ U) (he : P.incl ∘ g =ᶠ[𝓝 x] P'.incl ∘ g')
    (hgs : MDifferentiableAt I (𝓡 d) g x) (hgs' : MDifferentiableAt I (𝓡 d) g' x)
    (hg : o.PreservesAt (Manifold.Orientation.ofOther P.orientation) g x) :
    o.PreservesAt (Manifold.Orientation.ofOther P'.orientation) g' x := by
  rw [Manifold.Orientation.preservesAt_iff_other] at hg ⊢
  exact preservesOrientationAt_of_hasSign (o := o.toOther) hdim he hgs hgs' hg
    fun w a hw => ((hag _ hx).2 w a).1 hw

end Canon.SignedSubmanifold

namespace Bridge.Bord2

open Canon

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε}

/-- A signed curve which is cylindrical before `3 / 4` and at late times before `1` is a
normalised Moore bordism. -/
theorem exists_normalise_eq (S : SignedSubmanifold ε 1 (ℝ × BordismAmbient)) {b : ℝ} (hb : b < 1)
    (hX : SignedSubmanifold.AgreeOn (Iio (3 / 4) ×ˢ univ) S X.toSubmanifold.cylinder)
    (hY : SignedSubmanifold.AgreeOn (Ioi b ×ˢ univ) S Y.toSubmanifold.cylinder)
    (hS : IsCompact (S.carrier ∩ Icc 0 1 ×ˢ univ)) :
    ∃ M : MooreBordism X Y, (normalise M).toSubmanifold = S := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, max b 0 < Real.sigmoid s :=
    (Real.tendsto_sigmoid_atTop.eventually (eventually_gt_nhds (max_lt hb one_pos))).exists
  set L := max s 0 + 1
  obtain ⟨E, hE⟩ := exists_isNormaliser (L + 1)
  have hL : 0 ≤ L := by positivity
  have hsig : Real.sigmoid 1 < 3 / 4 := by
    rw [Real.sigmoid_def, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have h3 : (1 : ℝ) / 3 < Real.exp (-1) := by
      nlinarith [Real.exp_pos (-1), Real.exp_one_lt_three]
    linarith
  set e := (hE.lineMap BordismAmbient).symm
  have hcyl : ∀ Z : SignedSubmanifold ε 0 BordismAmbient,
      Z.cylinder.transport e hE.contDiff_lineMap_symm hE.contDiff_lineMap = Z.cylinder := fun Z =>
    (Z.cylinder_transport hE.homeo.symm (Homeomorph.refl _) (fun t => by
      rw [Homeomorph.symm_symm]; exact hE.deriv_pos t) contDiff_id contDiff_id _ _).trans
        (congrArg SignedSubmanifold.cylinder (Z.transport_refl _ _))
  refine ⟨⟨L, S.transport e hE.contDiff_lineMap_symm hE.contDiff_lineMap, hL, ?_, 1, one_pos,
    ?_, ?_⟩, ?_⟩
  · have he : (S.transport e hE.contDiff_lineMap_symm hE.contDiff_lineMap).carrier ∩
        Icc 0 L ×ˢ univ = e '' ((S.carrier ∩ Icc 0 1 ×ˢ univ) ∩
          Icc (E 0) (E L) ×ˢ univ) := by
      rw [Homeomorph.image_eq_preimage_symm]
      ext q
      simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, and_true]
      have h1 : (e.symm q).1 = E q.1 := rfl
      have hiff : E q.1 ∈ Icc (E 0) (E L) ↔ q.1 ∈ Icc 0 L :=
        and_congr hE.strictMono.le_iff_le hE.strictMono.le_iff_le
      rw [h1, hiff]
      refine ⟨fun h => ⟨⟨(SignedSubmanifold.mem_transport _ _ _ _ _).1 h.1, ?_⟩, h.2⟩,
        fun h => ⟨(SignedSubmanifold.mem_transport _ _ _ _ _).2 h.1.1, h.2⟩⟩
      have h0 := hE.eq_sigmoid 0 ⟨by linarith, by linarith⟩
      have hLe := hE.eq_sigmoid L ⟨by linarith, by linarith⟩
      exact ⟨(h0 ▸ Real.sigmoid_pos _).le.trans (hE.strictMono.monotone h.2.1),
        (hE.strictMono.monotone h.2.2).trans (hLe ▸ (Real.sigmoid_lt_one _).le)⟩
    rw [he]
    exact (hS.inter_right (isClosed_Icc.prod isClosed_univ)).image e.continuous
  · have h := hX.transport e hE.contDiff_lineMap_symm hE.contDiff_lineMap
    rw [hcyl] at h
    refine h.mono fun q hq => ⟨?_, trivial⟩
    show E q.1 < 3 / 4
    exact (hE.strictMono hq.1).trans_le
      ((hE.eq_sigmoid 1 ⟨by linarith, by linarith⟩).le.trans hsig.le)
  · have h := hY.transport e hE.contDiff_lineMap_symm hE.contDiff_lineMap
    rw [hcyl] at h
    refine h.mono fun q hq => ⟨?_, trivial⟩
    show b < E q.1
    refine lt_trans ?_ (hE.strictMono hq.1)
    rw [hE.eq_sigmoid _ ⟨by linarith, by linarith⟩]
    exact ((le_max_left b 0).trans_lt hs).trans_le
      (Real.sigmoid_monotone (by simp [L]))
  · refine (normalise_eq _ hE le_rfl).trans ?_
    have hid : ContDiff ℝ ∞ (e.trans (hE.lineMap BordismAmbient)) := by
      rw [show e.trans (hE.lineMap BordismAmbient) = Homeomorph.refl _ from
        Homeomorph.symm_trans_self _]
      exact contDiff_id
    have hid' : ContDiff ℝ ∞ (e.trans (hE.lineMap BordismAmbient)).symm := by
      rw [show e.trans (hE.lineMap BordismAmbient) = Homeomorph.refl _ from
        Homeomorph.symm_trans_self _]
      exact contDiff_id
    refine (SignedSubmanifold.transport_transport e hE.contDiff_lineMap_symm hE.contDiff_lineMap
      (hE.lineMap BordismAmbient) hE.contDiff_lineMap hE.contDiff_lineMap_symm hid hid' S).trans ?_
    refine Eq.trans ?_ (S.transport_refl contDiff_id contDiff_id)
    exact SignedSubmanifold.eq_of_agreeOn_univ (SignedSubmanifold.agreeOn_transport_congr _ _ _ _ _
      _ _ isOpen_univ fun q _ => congrArg (fun f : ℝ × BordismAmbient ≃ₜ ℝ × BordismAmbient =>
        f.symm q) (Homeomorph.symm_trans_self _))

end Bridge.Bord2
