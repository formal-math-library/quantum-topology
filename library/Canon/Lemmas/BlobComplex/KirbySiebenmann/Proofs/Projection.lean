/-
No piecewise-linear projection of space to the plane has a punctured homology sphere of Rokhlin
invariant one as its fibre.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Detection.BentSignature
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Detection.ClosedLevel
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Detection.GenericLevels
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Detection.HomologySphere
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Detection.HomologySphereProduct
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Proofs.NoFilling
import Canon.Lemmas.BlobComplex.KirbySiebenmann.SmoothLevels

/-!
# Fibres of piecewise-linear projections

Let `p : ℝ³ × ℝ² → ℝ²` be a piecewise-linear map at bounded distance from the projection, and equal
to it outside a tube. Over a strip let it be a product with fibre a homology sphere less a point.
Then the Rokhlin invariant of the homology sphere is zero: the hypersurface over a line of the strip
is closed up to the product of the homology sphere and the line, and bent back far away. It then
bounds the homology sphere, with signature zero, and has smooth hypersurfaces next to it.

## Main results

* `KirbySiebenmann.false_of_projection`.
-/

open Set Topology AlgebraicTopology Filter
open scoped Manifold ContDiff

namespace KirbySiebenmann

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {m : M}
  {p : (Fin 3 → ℝ) × ℝ × ℝ → ℝ × ℝ}

/-- A piecewise-linear projection that is standard far out and far below. -/
theorem false_of_standard (hM : Manifold3.IsRokhlinInvariantMod2 o 1) {b c C N K : ℝ}
    (hp : Continuous p) (hout : ∀ z s, K ≤ ‖z‖ ∨ s.2 ≤ -K → p (z, s) = s)
    (hC : ∀ z s, ‖p (z, s) - s‖ ≤ C) (hK : 0 < K) (hb : C < b + K) (hc : C < c + N)
    (h1 : ∀ x, (p x).2 = b → ∃ v, IsStraightAt (fun y => (p y).2) x v 1)
    (h2 : ∀ x, (p x).2 = b → x.2.1 = c → IsStraightPairAt (fun y => (p y).2) (fun y => y.2.1) x)
    (h3 : ∀ x, p x = (-N, b) → IsStraightPairAt (fun y => (p y).2) (fun y => (p y).1) x)
    (Φ : {y : M // y ≠ m} × ℝ ≃ₜ {x // (p x).2 = b}) (hΦ : ∀ y t, p (Φ (y, t)).1 = (t, b)) :
    False := by
  obtain ⟨-, iT, iC, -, -, -⟩ := hM.1
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  have hb' : -K < b := by linarith
  obtain ⟨e, he⟩ := exists_homeomorph_prod hp hout hC hK hb Φ hΦ
  obtain ⟨e₀⟩ := nonempty_end_homeomorph hp hC hc e he
  obtain ⟨g, q, hg, hq, hcpt, hr, hr', e', he'⟩ := exists_smooth_levels (g := bend p b K c)
    (q := fun x => -N - (p x).1) ((continuous_inside hp).max (by fun_prop)) (by fun_prop)
    (isCompact_bend hp hC) (fun x hx _ => by
      obtain ⟨v, hv⟩ := exists_isStraightAt_bend hp hout hK hb' h1 h2 hx
      exact ⟨v, by simpa [IsStraightAt] using hv⟩) fun x hx hx' => by
      obtain ⟨h4, h5⟩ := bend_eventuallyEq hp hx (fst_lt_of_fst_eq hC hc (by linarith))
      obtain ⟨v, w, h6, h7, h8, h9⟩ := isStraightPairAt_end hp hout hK hb' h3 h4 (by linarith)
      refine ⟨v, -w, ?_⟩
      filter_upwards [(h6.congr h5).add (h7.congr h5).neg_right,
        (h8.const_sub (-N)).add (h9.const_sub (-N)).neg_right] with y h10 h11
      exact ⟨by simpa using h10, by simpa using h11⟩
  let r : {x // g x = 0 ∧ q x = 0} ≃ₜ {x : {x // g x = 0 ∧ q x ≤ 0} // q x.1 = 0} :=
    { toFun := fun x => ⟨⟨x, x.2.1, x.2.2.le⟩, x.2.2⟩
      invFun := fun x => ⟨x.1, x.1.2.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine false_of_isRokhlinInvariantMod2_one hM (by simp) hg hq hcpt hr hr'
    ((r.trans (e'.subtype fun x => (he' x).symm).symm).trans e₀)
    fun W _ _ _ _ _ _ oW f hf hfb hfs => ?_
  have hF : IsOpenEmbedding fun w => e'.symm (f w) := e'.symm.isOpenEmbedding.comp hf
  have hFb (w) : -N - (p (e'.symm (f w)).1).1 = 0 ↔ (𝓡∂ 4).IsBoundaryPoint w := by
    rw [← he', e'.apply_symm_apply, hfb]
  refine isSignature_zero_of_bend oW hp hout hC hK hb' hc h2 hF hFb (cocyclesOn_one_le hM.1
    (((Homeomorph.setCongr (Set.ext fun w => (hFb w).symm)).trans
      (hF.isEmbedding.homeomorphOfSubsetRange (s := {x | -N - (p x.1).1 = 0}) fun x hx => ?_)).trans
        e₀)) (cocyclesOn_two_le hM.1 e)
  obtain ⟨w, hw⟩ := hfs (e' x) ((he' x).2 hx)
  exact ⟨w, by simp only [hw, e'.symm_apply_apply]⟩

/-- **Fibres of piecewise-linear projections.** Let a piecewise-linear map `p : ℝ³ × ℝ² → ℝ²` be at
bounded distance from the projection, and equal to it outside a tube. If over a strip it is a
product whose fibre is a homology sphere less a point, then the Rokhlin invariant of the homology
sphere is not one. -/
theorem false_of_projection (hM : Manifold3.IsRokhlinInvariantMod2 o 1) (m : M) (hp : Continuous p)
    (hPL : ∀ x, PL.IsAffineSelectionAt id p x)
    {R : ℝ} (hout : ∀ z s, R ≤ ‖z‖ → p (z, s) = s) {C : ℝ} (hC : ∀ z s, ‖p (z, s) - s‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε)
    (Φ : {y : M // y ≠ m} × {s : ℝ × ℝ // |s.2| < ε} ≃ₜ {x // |(p x).2| < ε})
    (hΦ : ∀ y s, p (Φ (y, s)).1 = s.1) : False := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  obtain ⟨b, c, N, hb, hc, h1, h2, h3⟩ := exists_levels hp hPL C hε
  obtain ⟨K, hK, hRK, hCK⟩ : ∃ K, 0 < K ∧ R ≤ K ∧ 2 * C + ε < K :=
    ⟨max R (2 * C + ε) + 1, by positivity, by linarith [le_max_left R (2 * C + ε)],
      by linarith [le_max_right R (2 * C + ε)]⟩
  obtain ⟨p', hp', hout', hC', hpp'⟩ := exists_standard_below hp hout hC hRK
  -- near the level nothing has changed
  have hlow {f : (Fin 3 → ℝ) × ℝ × ℝ → ℝ × ℝ} (hf : ∀ z s, ‖f (z, s) - s‖ ≤ C) {x}
      (hx : (f x).2 = b) : C - K < x.2.2 := by
    have h4 := (norm_prod_le_iff.1 (hf x.1 x.2)).2
    simp only [Real.norm_eq_abs, Prod.snd_sub, abs_le] at h4
    linarith [h4.2, (abs_lt.1 hb).1]
  have hev {x} (hx : (p' x).2 = b) : p' =ᶠ[𝓝 x] p := by
    have h4 : ContinuousAt (fun y : (Fin 3 → ℝ) × ℝ × ℝ => y.2.2) x := by fun_prop
    exact (h4.eventually_mem (Ioi_mem_nhds (hlow hC' hx))).mono fun y hy => hpp' y (le_of_lt hy)
  have hpb (x) : (p x).2 = b ↔ (p' x).2 = b :=
    ⟨fun h => by rw [hpp' x (hlow hC h).le, h], fun h => by rw [← hpp' x (hlow hC' h).le, h]⟩
  have hΦb (y : {y : M // y ≠ m}) (t : ℝ) : p (Φ (y, ⟨(t, b), hb⟩)).1 = (t, b) := hΦ _ _
  have hpε (x) (h : (p' x).2 = b) : |(p x).2| < ε := by rwa [(hpb x).2 h]
  let Φ' : {y : M // y ≠ m} × ℝ ≃ₜ {x // (p' x).2 = b} :=
    { toFun := fun y => ⟨(Φ (y.1, ⟨(y.2, b), hb⟩)).1, (hpb _).1 (by rw [hΦb])⟩
      invFun := fun x => ((Φ.symm ⟨x.1, hpε x.1 x.2⟩).1, (p x.1).1)
      left_inv := fun y => Prod.ext (by simp) (congrArg Prod.fst (hΦb y.1 y.2))
      right_inv := fun x => Subtype.ext <| by
        have h4 := hΦ (Φ.symm ⟨x.1, hpε x.1 x.2⟩).1 (Φ.symm ⟨x.1, hpε x.1 x.2⟩).2
        rw [Prod.mk.eta, Φ.apply_symm_apply] at h4
        have h5 : (⟨((p x.1).1, b), hb⟩ : {s : ℝ × ℝ // |s.2| < ε}) =
            (Φ.symm ⟨x.1, hpε x.1 x.2⟩).2 :=
          Subtype.ext ((Prod.ext rfl ((hpb _).2 x.2).symm : ((p x.1).1, b) = p x.1).trans h4)
        show (Φ ((Φ.symm ⟨x.1, _⟩).1, ⟨((p x.1).1, b), _⟩)).1 = x.1
        rw [h5, Prod.mk.eta, Φ.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine false_of_standard hM hp' hout' hC' hK (by linarith [(abs_lt.1 hb).1]) hc (fun x hx => ?_)
    (fun x hx hx' => ?_) (fun x hx => ?_) Φ' fun y t => ?_
  · obtain ⟨v, hv⟩ := h1 x ((hpb x).2 hx)
    exact ⟨v, hv.congr ((hev hx).mono fun y hy => congrArg Prod.snd hy)⟩
  · exact (h2 x ((hpb x).2 hx) hx').congr ((hev hx).mono fun y hy => congrArg Prod.snd hy) .rfl
  · have h4 := hev (x := x) (by rw [hx])
    exact (h3 x (h4.self_of_nhds ▸ hx)).congr (h4.mono fun y hy => congrArg Prod.snd hy)
      (h4.mono fun y hy => congrArg Prod.fst hy)
  · have h4 : (p (Φ (y, ⟨(t, b), hb⟩)).1).2 = b := by rw [hΦb]
    exact (hpp' _ (hlow hC h4).le).trans (hΦb y t)

end KirbySiebenmann
