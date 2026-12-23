/-
A field along pieces of bands which meet only where they run along one another.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.FieldPieces
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.PositiveSection

/-!
# One field along many pieces

Let pieces of bands be separated in the sense that two of their parameters with one point are
parameters at which they run along one another with the orientation of their planes kept, and let
compact stretches of other pieces run along them in this sense.  Then one smooth field of an
oriented three-manifold is a field along all the pieces at the points of the stretches, with
velocity, width and field in positive order, and it is a given one on a closed set where that one
is in this order.  A field along a piece is one along every immersed piece in its surface, and
depends on the values along the middle line alone.

## Main results

* `GilmerMasbaum.exists_fieldAlong_pieces`: the field.
* `Canon.Skein.BoxAlgebra.IsFieldAlong.congr`, `Canon.Skein.BoxAlgebra.isFieldAlong_of_flat`.
-/

noncomputable section

open Set Filter Module Bundle
open scoped Manifold ContDiff Topology

open Canon.Skein.BoxAlgebra (pieceVel pieceWidth IsFieldAlong pieceVel_pieceWidth_of_eventuallyEq
  contMDiffAt_pieceVel_pieceWidth)

namespace Canon.Skein.BoxAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {r : ℝ × ℝ → M} {σ : ℝ} {W W' : M → E}

/-- A field along a piece may be changed off its middle line. -/
theorem IsFieldAlong.congr (h : IsFieldAlong I r σ W)
    (he : ∀ᶠ s in 𝓝 σ, W' (r (s, 0)) = W (r (s, 0))) : IsFieldAlong I r σ W' := by
  refine ⟨h.piece_smooth, h.smooth.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [he] with s hs
    rw [hs]
  · rw [he.self_of_nhds]
    exact h.independent

/-- A smooth field, independent of the two derivatives of a parametrised surface at a point, is a
field along every immersed piece in the surface through the point. -/
theorem isFieldAlong_of_flat {Γ : ℝ × ℝ → M} {g : ℝ × ℝ → ℝ × ℝ}
    (hr : r =ᶠ[𝓝 ((σ, 0) : ℝ × ℝ)] fun q => Γ (g q))
    (hg : ContDiffAt ℝ ∞ g (σ, 0))
    (hgi : LinearIndependent ℝ ![fderiv ℝ g (σ, 0) (1, 0), fderiv ℝ g (σ, 0) (0, 1)])
    (hΓ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ Γ (g (σ, 0)))
    (hW : ContMDiff I I.tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle I M))
    (hli : LinearIndependent ℝ (M := E) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I Γ (g (σ, 0)) ((1 : ℝ), (0 : ℝ)),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I Γ (g (σ, 0)) ((0 : ℝ), (1 : ℝ)), W (Γ (g (σ, 0)))]) :
    IsFieldAlong I r σ W := by
  have hgm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g (σ, 0) := hg.contMDiffAt
  have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ r (σ, 0) :=
    (hΓ.comp _ hgm).congr_of_eventuallyEq hr
  refine ⟨hsm, ?_, ?_⟩
  · exact (hW _).comp σ (hsm.comp σ (f := fun s : ℝ => ((s, 0) : ℝ × ℝ))
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ, D = fderiv ℝ g (σ, 0) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ × ℝ →L[ℝ] E, L = mfderiv 𝓘(ℝ, ℝ × ℝ) I Γ (g (σ, 0)) := ⟨_, rfl⟩
  have key : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) I r (σ, 0) v : E) = L (D v) := fun v => by
    rw [hr.mfderiv_eq, show (fun q => Γ (g q)) = Γ ∘ g from rfl,
      mfderiv_comp _ (hΓ.mdifferentiableAt (by simp)) (hgm.mdifferentiableAt (by simp)), hD, hL,
      mfderiv_eq_fderiv]
    rfl
  have hr0 : W (r (σ, 0)) = W (Γ (g (σ, 0))) := by rw [hr.self_of_nhds]
  rw [show pieceVel I r σ = L (D (1, 0)) from key _,
    show pieceWidth I r σ = L (D (0, 1)) from key _, hr0]
  have hLw : ∀ w : ℝ × ℝ, L w = w.1 • L (1, 0) + w.2 • L (0, 1) := fun w => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [← hD] at hgi
  replace hli : LinearIndependent ℝ ![L (1, 0), L (0, 1), (W (Γ (g (σ, 0))) : E)] := by
    subst hL
    exact hli
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  rw [hLw (D (1, 0)), hLw (D (0, 1))] at hc
  have h0 := hli ![c 0 * (D (1, 0)).1 + c 1 * (D (0, 1)).1,
    c 0 * (D (1, 0)).2 + c 1 * (D (0, 1)).2, c 2] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← hc]
      module)
  obtain ⟨e0, e1⟩ := LinearIndependent.pair_iff.1 hgi (c 0) (c 1)
    (Prod.ext (by simpa using h0 0) (by simpa using h0 1))
  intro i
  fin_cases i
  exacts [e0, e1, by simpa using h0 2]

end Canon.Skein.BoxAlgebra

namespace GilmerMasbaum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A change of the first two vectors of positive determinant keeps a triple positive. -/
theorem isPositiveFrame_frameTriple_pair (h3 : finrank ℝ E = 3)
    {o : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {a b c : E}
    (h : Canon.IsPositiveFrame o (Canon.frameTriple h3 a b c)) {p q r s : ℝ}
    (hd : 0 < p * s - q * r) :
    Canon.IsPositiveFrame o (Canon.frameTriple h3 (p • a + q • b) (r • a + s • b) c) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  induction o using Module.Ray.ind with | h f hf =>
  rw [Canon.isPositiveFrame_rayOfNeZero] at h ⊢
  let e := finBasisOfFinrankEq ℝ E h3
  let g : E [⋀^Fin 3]→ₗ[ℝ] ℝ := f.domDomCongr (finCongr h3)
  show 0 < g ![p • a + q • b, r • a + s • b, c]
  change 0 < g ![a, b, c] at h
  rw [g.eq_smul_basis_det e, AlternatingMap.smul_apply, smul_eq_mul] at h ⊢
  have hdet : e.det ![p • a + q • b, r • a + s • b, c] = (p * s - q * r) * e.det ![a, b, c] := by
    simp only [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hdet, ← mul_left_comm]
  exact mul_pos hd h

variable [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **One field along pieces which meet only where they run along one another.** -/
theorem exists_fieldAlong_pieces [SigmaCompactSpace M] (h3 : finrank ℝ E = 3)
    (o : Canon.ManifoldOrientation I M) {Y ι : Type*} [Finite ι] {r₀ : Y → ℝ × ℝ → M}
    {D : Y → Set ℝ}
    (hr₀ : ∀ y, ∀ σ ∈ D y, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (r₀ y) (σ, 0) ∧
      LinearIndependent ℝ ![pieceVel I (r₀ y) σ, pieceWidth I (r₀ y) σ])
    (huniq : ∀ y y', ∀ σ ∈ D y, ∀ σ' ∈ D y', r₀ y (σ, 0) = r₀ y' (σ', 0) → ∃ v w : ℝ,
      0 < v * w ∧ r₀ y =ᶠ[𝓝 ((σ, 0) : ℝ × ℝ)] fun p => r₀ y' (σ' + v * (p.1 - σ), w * p.2))
    {r : ι → ℝ × ℝ → M} {K : ι → Set ℝ} (hK : ∀ q, IsCompact (K q))
    (hfac : ∀ q, ∀ s ∈ K q, ∃ y σ, ∃ v w : ℝ, σ ∈ D y ∧ 0 < v * w ∧
      r q =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun p => r₀ y (σ + v * (p.1 - s), w * p.2))
    {K₀ U₀ : Set M} (hK₀ : IsClosed K₀) (hU₀ : IsOpen U₀) (hKU : K₀ ⊆ U₀) {Z : M → E}
    (hZ : ContMDiffOn I I.tangent ∞ (fun y => (⟨y, Z y⟩ : TangentBundle I M)) U₀)
    (hZpos : ∀ y, ∀ σ ∈ D y, r₀ y (σ, 0) ∈ K₀ → Canon.IsPositiveFrame (o.orient (r₀ y (σ, 0)))
      (Canon.frameTriple h3 (pieceVel I (r₀ y) σ) (pieceWidth I (r₀ y) σ) (Z (r₀ y (σ, 0))))) :
    ∃ W : M → E, ContMDiff I I.tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle I M)) ∧
      (∀ x ∈ K₀, W x = Z x) ∧ ∀ y, ∀ σ ∈ D y,
        (∃ q, ∃ s ∈ K q, r q (s, 0) = r₀ y (σ, 0)) → IsFieldAlong I (r₀ y) σ W := by
  -- the condition of a piece at a parameter on a vector
  let Pos : ℝ × (ℝ × ℝ → M) → E → Prop := fun p c =>
    Canon.IsPositiveFrame (o.orient (p.2 (p.1, 0)))
      (Canon.frameTriple h3 (pieceVel I p.2 p.1) (pieceWidth I p.2 p.1) c)
  have scale : ∀ {f g : ℝ × ℝ → M} {s σ v w : ℝ}, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g (σ, 0) →
      0 < v * w → (f =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun p => g (σ + v * (p.1 - s), w * p.2)) →
      f (s, 0) = g (σ, 0) ∧ ∀ c, Pos (s, f) c ↔ Pos (σ, g) c := by
    intro f g s σ v w hg hvw he
    obtain ⟨e1, e2⟩ := pieceVel_pieceWidth_of_eventuallyEq (hg.mdifferentiableAt (by simp)) he
    have e0 : f (s, 0) = g (σ, 0) := by simpa using he.self_of_nhds
    refine ⟨e0, fun c => ?_⟩
    simp only [Pos, e1, e2, e0]
    have hv : v ≠ 0 := fun h => by simp [h] at hvw
    have hw : w ≠ 0 := fun h => by simp [h] at hvw
    constructor <;> intro h
    · have := isPositiveFrame_frameTriple_pair h3 h (p := v⁻¹) (q := 0) (r := 0) (s := w⁻¹)
        (by rw [← mul_inv, zero_mul, sub_zero]; exact inv_pos.2 hvw)
      simpa [smul_smul, inv_mul_cancel₀ hv, inv_mul_cancel₀ hw] using this
    · simpa using isPositiveFrame_frameTriple_pair h3 h (p := v) (q := 0) (r := 0) (s := w)
        (by simpa using hvw)
  have same : ∀ {y y' σ σ' c}, σ ∈ D y → σ' ∈ D y' → r₀ y (σ, 0) = r₀ y' (σ', 0) →
      Pos (σ', r₀ y') c → Pos (σ, r₀ y) c := by
    intro y y' σ σ' c hσ hσ' he h
    obtain ⟨v, w, hvw, hev⟩ := huniq y y' σ hσ σ' hσ' he
    exact ((scale (hr₀ y' σ' hσ').1 hvw hev).2 c).2 h
  have hsm : ∀ q, ∀ s ∈ K q, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (r q) (s, 0) := by
    intro q s hs
    obtain ⟨y, σ, v, w, hσ, -, hev⟩ := hfac q s hs
    exact ((hr₀ y σ hσ).1.comp_of_eq (show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      ((σ + v * (p.1 - s), w * p.2) : ℝ × ℝ) by fun_prop).contMDiff.contMDiffAt
        (by simp)).congr_of_eventuallyEq hev
  obtain ⟨W, hW, hWK, hWp⟩ := exists_positiveSection h3 o hK
    (γ := fun q s => r q (s, 0)) (A := fun q => pieceVel I (r q))
    (B := fun q => pieceWidth I (r q))
    (fun q s hs =>
      (contMDiffAt_pieceVel_pieceWidth (hsm q s hs)).1.continuousAt.continuousWithinAt)
    (fun q s hs =>
      (contMDiffAt_pieceVel_pieceWidth (hsm q s hs)).2.continuousAt.continuousWithinAt)
    hK₀ hU₀ hKU hZ
    (fun q s hs hq => by
      obtain ⟨y, σ, v, w, hσ, hvw, hev⟩ := hfac q s hs
      obtain ⟨e0, hiff⟩ := scale (hr₀ y σ hσ).1 hvw hev
      refine (hiff _).2 ?_
      rw [e0] at hq
      show Canon.IsPositiveFrame _ (Canon.frameTriple h3 _ _ (Z (r q (s, 0))))
      rw [e0]
      exact hZpos y σ hσ hq)
    (fun x _ => by
      by_cases hx : ∃ q, ∃ s ∈ K q, r q (s, 0) = x
      · obtain ⟨q, s, hs, rfl⟩ := hx
        obtain ⟨y, σ, v, w, hσ, hvw, hev⟩ := hfac q s hs
        obtain ⟨e0, -⟩ := scale (hr₀ y σ hσ).1 hvw hev
        obtain ⟨C, hC⟩ := Canon.exists_cross h3 (o.orient (r₀ y (σ, 0)))
        refine ⟨C (pieceVel I (r₀ y) σ) (pieceWidth I (r₀ y) σ), fun q' s' hs' he => ?_⟩
        obtain ⟨y', σ', v', w', hσ', hvw', hev'⟩ := hfac q' s' hs'
        obtain ⟨e0', hiff'⟩ := scale (hr₀ y' σ' hσ').1 hvw' hev'
        rw [← he]
        exact (hiff' _).2 (same hσ' hσ (e0'.symm.trans (he.trans e0))
          (hC _ _ (hr₀ y σ hσ).2))
      · exact ⟨0, fun q s hs he => absurd ⟨q, s, hs, he⟩ hx⟩)
  refine ⟨W, hW, hWK, fun y σ hσ hex => ?_⟩
  obtain ⟨q, s, hs, he⟩ := hex
  obtain ⟨y', σ', v', w', hσ', hvw', hev'⟩ := hfac q s hs
  obtain ⟨e0', hiff'⟩ := scale (hr₀ y' σ' hσ').1 hvw' hev'
  have hp := same hσ hσ' (he.symm.trans e0') ((hiff' _).1 (hWp q s hs))
  simp only [Pos] at hp
  rw [he] at hp
  exact ⟨(hr₀ y σ hσ).1, (hW _).comp σ ((hr₀ y σ hσ).1.comp σ
    (f := fun s : ℝ => ((s, 0) : ℝ × ℝ)) (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt),
    _root_.Skein.OtherBridge.linearIndependent_of_isPositiveFrame h3 hp⟩

end GilmerMasbaum

end
