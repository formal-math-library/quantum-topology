import Canon.CobordismLow.Framed.CellUnion
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.CurveFramingIso
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ExactMatch
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetBordism
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Sweep
import Canon.Lemmas.CobordismLow.Pushforward

/-!
# Connected framed curves are isomorphic up to their framing

Diffeomorphisms of framed curves fixing collars give isomorphisms of framed 1-bordisms. So a
connected framed 1-bordism is isomorphic to a reframing, with positive change of frame, of any other
one with the same ends: the framing of the latter is carried back along an exact diffeomorphism of
the curves.

## Main results

* `CobordismLow.FramedBordism.exists_iso_reframed`: the framing of a connected 1-bordism moved to
  the curve of another with the same ends.
-/

open Set Filter Topology CategoryTheory
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

namespace FramedBordism

variable {X Y : FramedPoints} {M N : FramedBordism X Y}

/-- An exact diffeomorphism gives an isomorphism. -/
theorem nonempty_iso_of_isExactDiffeo {φ ψ : ℝ × Ambient → ℝ × Ambient}
    (h : IsExactDiffeo M N φ ψ) : Nonempty (M ≅ N) := by
  obtain ⟨S, T, ⟨U, hU, hU'⟩, V, hV, hV'⟩ := h.exists_inverse
  exact nonempty_iso_of_inverse hU hU' hV hV'

/-- A signed map of the oriented curves, crossed with the line of heights, has a positive change
of frame against the framing it carries over. -/
theorem det2_changeMatrix_pos_of_isSignedMap {ψ : ℝ × Ambient → ℝ × Ambient}
    (hψ : Canon.SignedSubmanifold.IsSignedMap ψ N.oriented.toSubmanifold M.oriented.toSubmanifold)
    {P : FramedSurface} (hF : IsFramedMap (Prod.map id ψ) N.toSurface P) {q : SurfaceSpace}
    (hq : q ∈ N.toSurface.carrier) :
    0 < det2 (changeMatrix M.toSurface P (Prod.map id ψ q)) := by
  have hs := hψ.cylinder
  rw [N.cylinder_oriented, M.cylinder_oriented] at hs
  obtain ⟨hmem, A, hA, hv, ha⟩ := hs.2.2 _ _ _ (hasSign_frame (S := N.toSurface) hq)
  have he : P.frame (Prod.map id ψ q) =
      recombine (fun i j ↦ A i j) (M.toSurface.frame (Prod.map id ψ q)) := by
    rw [show P.frame (Prod.map id ψ q) =
      fderivWithin ℝ (Prod.map id ψ) N.toSurface.carrier q ∘ N.toSurface.frame q from
      funext fun i ↦ (hF.fderivWithin_frame hq i).symm]
    exact hv
  rw [changeMatrix_eq hmem he.symm]
  have hpos : 0 < A.det := by
    by_contra hle
    rw [detSign_of_neg (lt_of_le_of_ne (not_lt.1 hle) hA)] at ha
    exact absurd ha (by decide)
  rwa [Matrix.det_fin_two] at hpos

/-- Mutually inverse smooth maps of two curves of one length which fix the points near and beyond
both ends carry the framing of the second back to the curve of the first. -/
theorem exists_pullback_of_maps {φ ψ : ℝ × Ambient → ℝ × Ambient} (hL : M.length = N.length)
    (hφ : MapsTo φ M.curve N.curve) (hψ : MapsTo ψ N.curve M.curve)
    (hφs : ContDiffOn ℝ ∞ φ M.curve) (hψs : ContDiffOn ℝ ∞ ψ N.curve)
    (hψφ : LeftInvOn ψ φ M.curve) (hφψ : LeftInvOn φ ψ N.curve) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hfix : ∀ p ∈ M.curve, p.1 < δ₀ ∨ M.length - δ₀ < p.1 → φ p = p) :
    ∃ M' : FramedBordism X Y, M'.length = M.length ∧
      M'.toSurface.carrier = M.toSurface.carrier ∧
      IsFramedMap (Prod.map id ψ) N.toSurface M'.toSurface ∧ IsExactDiffeo M' N φ ψ := by
  set F : SurfaceSpace → SurfaceSpace := Prod.map id ψ with hFdef
  set G : SurfaceSpace → SurfaceSpace := Prod.map id φ with hGdef
  have hFs : MapsTo F N.toSurface.carrier M.toSurface.carrier ∧
      ContDiffOn ℝ ∞ F N.toSurface.carrier :=
    ⟨fun q hq ↦ (M.mem_curve_iff _).1 (hψ ((N.mem_curve_iff q).2 hq)),
      contDiff_fst.contDiffOn.prodMk
        (hψs.comp contDiff_snd.contDiffOn fun q hq ↦ (N.mem_curve_iff q).2 hq)⟩
  have hGs : MapsTo G M.toSurface.carrier N.toSurface.carrier ∧
      ContDiffOn ℝ ∞ G M.toSurface.carrier :=
    ⟨fun q hq ↦ (N.mem_curve_iff _).1 (hφ ((M.mem_curve_iff q).2 hq)),
      contDiff_fst.contDiffOn.prodMk
        (hφs.comp contDiff_snd.contDiffOn fun q hq ↦ (M.mem_curve_iff q).2 hq)⟩
  have hinv : InvOn G F N.toSurface.carrier M.toSurface.carrier :=
    ⟨fun q hq ↦ Prod.ext rfl (hφψ ((N.mem_curve_iff q).2 hq)),
      fun q hq ↦ Prod.ext rfl (hψφ ((M.mem_curve_iff q).2 hq))⟩
  set P := N.toSurface.pushforward M.toSurface.isSubmanifold hFs.1 hGs.1 hinv hFs.2 hGs.2
  have hF : IsFramedMap F N.toSurface P := by
    refine ⟨hFs.1, hFs.2, fun p hp i ↦ ?_⟩
    rw [show P.frame (F p) = N.toSurface.pushFrame F G (F p) from if_pos (hFs.1 hp)]
    simp only [pushFrame, hinv.1 hp]
  have honto : ∀ q ∈ P.carrier, ∃ p ∈ N.toSurface.carrier, F p = q := fun q hq ↦
    ⟨G q, hGs.1 hq, hinv.2 hq⟩
  have hPinv : P.IsHeightInvariant := fun a ↦ by
    have h := hF.translate a 0
    rw [N.isHeightInvariant a] at h
    have he : EqOn F (fun q ↦ F (q - (a, ((0 : ℝ), (0 : Ambient)))) + (a, ((0 : ℝ), (0 : Ambient))))
        N.toSurface.carrier := fun q _ ↦ by
      refine Prod.ext (sub_add_cancel q.1 a).symm ?_
      change ψ q.2 = ψ (q.2 - ((0 : ℝ), (0 : Ambient))) + ((0 : ℝ), (0 : Ambient))
      rw [show ((0 : ℝ), (0 : Ambient)) = 0 from rfl, sub_zero, add_zero]
    refine eq_of_isFramedMap (h.congr he) hF (fun q hq ↦ ?_) fun q hq ↦ honto q hq
    exact honto q ((Set.ext_iff.1 (congrArg carrier (M.isHeightInvariant a)) q).1 hq)
  obtain ⟨δ₁, hδ₁, hXM, hYM⟩ := M.exists_collar
  obtain ⟨δ₂, hδ₂, hXN, hYN⟩ := N.exists_collar
  set δ := min δ₀ (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  have hd0 : δ ≤ δ₀ := min_le_left _ _
  have hd1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hiff : ∀ q : SurfaceSpace, q.2.1 < δ ∨ M.length - δ < q.2.1 →
      (q ∈ M.toSurface.carrier ↔ q ∈ N.toSurface.carrier) := fun q hq ↦ by
    rcases hq with h | h
    · exact (hXM q (h.trans_le hd1)).1.trans (hXN q (h.trans_le hd2)).1.symm
    · exact (hYM q (show M.length - δ₁ < q.2.1 by linarith)).1.trans
        (hYN q (show N.length - δ₂ < q.2.1 by linarith)).1.symm
  have hidG : ∀ q ∈ M.toSurface.carrier, q.2.1 < δ ∨ M.length - δ < q.2.1 → G q = q :=
    fun q hq hqt ↦ Prod.ext rfl (hfix q.2 ((M.mem_curve_iff q).2 hq)
      (hqt.imp (fun h ↦ h.trans_le hd0) fun h ↦ (by linarith : M.length - δ₀ < q.2.1)))
  have hidF : ∀ q ∈ N.toSurface.carrier, q.2.1 < δ ∨ M.length - δ < q.2.1 → F q = q :=
    fun q hq hqt ↦ by
      conv_lhs => rw [← hidG q ((hiff q hqt).2 hq) hqt]
      exact hinv.2 ((hiff q hqt).2 hq)
  have hag : AgreeOn {q : SurfaceSpace | q.2.1 < δ ∨ M.length - δ < q.2.1} N.toSurface P := by
    refine agreeOn_of_isFramedMap (isFramedMap_id _) hF
      (fun q hq hqN ↦ ⟨q, hqN, rfl, ?_⟩) fun q hq hqP ↦
        ⟨q, (hiff q hq).1 hqP, hidF q ((hiff q hq).1 hqP) hq, ?_⟩
    all_goals
      have ho : IsOpen {p : SurfaceSpace | p.2.1 < δ ∨ M.length - δ < p.2.1} :=
        (isOpen_Iio.preimage (continuous_fst.comp continuous_snd)).union
          (isOpen_Ioi.preimage (continuous_fst.comp continuous_snd))
      filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds hq), self_mem_nhdsWithin] with p hp hpN
      exact (hidF p hpN hp).symm
  let M' : FramedBordism X Y :=
    { length := M.length
      toSurface := P
      length_nonneg := M.length_nonneg
      isHeightInvariant := hPinv
      isCompact_slab := M.isCompact_slab
      exists_collar := by
        refine ⟨δ, hδ, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
        · have ht : q.2.1 < δ := hq
          obtain ⟨h1, h2⟩ := hag q (Or.inl ht)
          obtain ⟨h3, h4⟩ := hXN q (ht.trans_le hd2)
          exact ⟨h1.symm.trans h3, h2.symm.trans h4⟩
        · have ht : M.length - δ < q.2.1 := hq
          obtain ⟨h1, h2⟩ := hag q (Or.inr ht)
          obtain ⟨h3, h4⟩ := hYN q (show N.length - δ₂ < q.2.1 by linarith)
          exact ⟨h1.symm.trans h3, h2.symm.trans h4⟩ }
  exact ⟨M', rfl, rfl, hF, hF.inverse hGs.1 hGs.2 hinv.1 hinv.2, hF, hψφ, hφψ,
    δ, hδ, M.length - δ, fun p hp hpt ↦ hfix p hp
      (hpt.imp (fun h ↦ h.trans_le hd0) fun h ↦ show M.length - δ₀ < p.1 by linarith)⟩

/-- Connected framed 1-bordisms of one positive length: the framing of the second is carried back
to the curve of the first by a map of the curves, with positive change of frame. -/
theorem exists_pullback_map (hL : M.length = N.length) (hL0 : 0 < M.length)
    (hM : IsPreconnected M.curve) (hN : IsPreconnected N.curve)
    (hne : M.curve.Nonempty) (hne' : N.curve.Nonempty) :
    ∃ (M' : FramedBordism X Y) (φ ψ : ℝ × Ambient → ℝ × Ambient),
      M'.toSurface.carrier = M.toSurface.carrier ∧
      (∀ q ∈ M.toSurface.carrier, 0 < det2 (changeMatrix M.toSurface M'.toSurface q)) ∧
      IsFramedMap (Prod.map id ψ) N.toSurface M'.toSurface ∧ IsExactDiffeo M' N φ ψ := by
  obtain ⟨φ, ψ, hφ, hψ, hψφ, hφψ, δ₀, hδ₀, hfix⟩ :=
    exists_exact_signedMaps (M := M.oriented) (N := N.oriented)
      (fun a b ↦ by
        rcases Int.units_eq_one_or a with rfl | rfl <;>
          rcases Int.units_eq_one_or b with rfl | rfl <;> simp)
      hL hL0 hM hN hne hne'
  obtain ⟨M', -, hc, hF, hd⟩ := exists_pullback_of_maps hL hφ.1 hψ.1 hφ.2.1 hψ.2.1 hψφ hφψ hδ₀ hfix
  refine ⟨M', φ, ψ, hc, fun q hq ↦ ?_, hF, hd⟩
  have e : Prod.map id ψ (Prod.map id φ q) = q :=
    Prod.ext rfl (hψφ ((M.mem_curve_iff q).2 hq))
  rw [← e]
  exact det2_changeMatrix_pos_of_isSignedMap hψ hF
    ((N.mem_curve_iff _).1 (hφ.1 ((M.mem_curve_iff q).2 hq)))

/-- Connected framed 1-bordisms of one positive length: the framing of the second is carried back
to the curve of the first, with positive change of frame, without changing its class. -/
theorem exists_pullback (hL : M.length = N.length) (hL0 : 0 < M.length)
    (hM : IsPreconnected M.curve) (hN : IsPreconnected N.curve)
    (hne : M.curve.Nonempty) (hne' : N.curve.Nonempty) :
    ∃ M' : FramedBordism X Y, M'.toSurface.carrier = M.toSurface.carrier ∧
      (∀ q ∈ M.toSurface.carrier, 0 < det2 (changeMatrix M.toSurface M'.toSurface q)) ∧
        Nonempty (M' ≅ N) :=
  let ⟨M', _, _, hc, hdet, _, hd⟩ := exists_pullback_map hL hL0 hM hN hne hne'
  ⟨M', hc, hdet, nonempty_iso_of_isExactDiffeo hd⟩

/-- A connected framed 1-bordism is isomorphic to a reframing, with positive change of frame, of
any other with the same ends, once lengthened. -/
theorem exists_iso_reframed (hM : IsPreconnected M.curve) (hN : IsPreconnected N.curve)
    (hne : M.curve.Nonempty) (hne' : N.curve.Nonempty) :
    ∃ M₀ M' : FramedBordism X Y, M₀.toSurface = M.toSurface ∧
      M'.toSurface.carrier = M₀.toSurface.carrier ∧
      (∀ q ∈ M₀.toSurface.carrier, 0 < det2 (changeMatrix M₀.toSurface M'.toSurface q)) ∧
      Nonempty (M₀ ≅ M) ∧ Nonempty (M' ≅ N) := by
  have hlM : M.length ≤ max M.length N.length + 1 := by
    linarith [le_max_left M.length N.length]
  have hlN : N.length ≤ max M.length N.length + 1 := by
    linarith [le_max_right M.length N.length]
  set M₀ := M.withLength _ hlM
  set N₀ := N.withLength _ hlN
  obtain ⟨M', hc, hd, ⟨e⟩⟩ := exists_pullback (M := M₀) (N := N₀) rfl
    (show (0 : ℝ) < max M.length N.length + 1 by
      linarith [M.length_nonneg, le_max_left M.length N.length])
    hM hN hne hne'
  exact ⟨M₀, M', rfl, hc, hd, ⟨FramedTwoCell.shapeIso _ _ rfl⟩,
    ⟨e ≪≫ FramedTwoCell.shapeIso _ _ rfl⟩⟩

end FramedBordism

end CobordismLow
