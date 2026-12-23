import Canon.Lemmas.Tangle.Higher.Moving

/-!
# Moving a family of bordisms by fibrewise maps of the ambient coordinates

A smooth map `φ : ℝ^r × ℝ^d × ℝ^(l+1) → ℝ^r` whose derivative along `ℝ^r` is everywhere onto
gives the map `(v, t, s) ↦ (φ (v, t, s), t, s)`, which changes no box or simplex coordinate. The
preimage of a family of bordisms under it is again a family with the same intervals, as soon as
it is bounded.

## Main definitions

* `HigherBord.PBordSimplex.fibrePreimage`: the preimage of a family under such a map.
-/

open scoped ContDiff

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The map of `ℝ^r × ℝ^d × |Δ^l|_e` given by a map `φ` to `ℝ^r` and keeping the other
coordinates. -/
def Total.fibreMap (φ : Ambient r d l → Fin r → ℝ) (x : Total r d l) : Total r d l :=
  (φ x.toAmbient, x.2)

/-- The map given by a continuous `φ` is continuous. -/
theorem Total.continuous_fibreMap {φ : Ambient r d l → Fin r → ℝ} (hφ : Continuous φ) :
    Continuous (Total.fibreMap φ) :=
  (hφ.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))).prodMk continuous_snd

/-- The image in the ambient space of a preimage under a map that changes only the coordinates
in `ℝ^r` is the preimage of the image. -/
theorem Total.image_preimage_fibreMap (φ : Ambient r d l → Fin r → ℝ) (M : Set (Total r d l)) :
    Total.toAmbient '' (Total.fibreMap φ ⁻¹' M) =
      (fun e : Ambient r d l => (φ e, e.2)) ⁻¹' (Total.toAmbient '' M) := by
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Total.fibreMap φ x, hx, rfl⟩
  · rintro ⟨y, hy, hye⟩
    have h1 : y.1 = φ e := congrArg Prod.fst hye
    have h2 : y.2.1 = e.2.1 := congrArg (fun z : Ambient r d l => z.2.1) hye
    have h3 : y.2.2.1 = e.2.2 := congrArg (fun z : Ambient r d l => z.2.2) hye
    have he : Total.toAmbient ((e.1, y.2) : Total r d l) = e := Prod.ext rfl (Prod.ext h2 h3)
    refine ⟨(e.1, y.2), ?_, he⟩
    show (φ (Total.toAmbient (e.1, y.2)), y.2) ∈ M
    rw [he, ← h1]
    exact hy

/-- When the derivative of `φ` along `ℝ^r` is onto, the derivative of the map given by `φ` lifts
every vector without changing its box and simplex coordinates. -/
theorem exists_fderiv_fibreMap_eq {φ : Ambient r d l → Fin r → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {x : Ambient r d l} (hs : ∀ u, ∃ v, fderiv ℝ φ x (v, 0) = u) (e : Ambient r d l) :
    ∃ e', fderiv ℝ (fun z : Ambient r d l => (φ z, z.2)) x e' = e ∧ e'.2 = e.2 := by
  obtain ⟨v, hv⟩ := hs (e.1 - fderiv ℝ φ x (0, e.2))
  have h : HasFDerivAt (fun z : Ambient r d l => (φ z, z.2))
      ((fderiv ℝ φ x).prod
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))) x :=
    (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd
  refine ⟨(v, e.2), ?_, rfl⟩
  rw [h.fderiv]
  refine Prod.ext ?_ rfl
  have hsplit : ((v, e.2) : Ambient r d l) = (v, 0) + (0, e.2) := by simp
  show fderiv ℝ φ x (v, e.2) = e.1
  rw [hsplit, map_add, hv, sub_add_cancel]

/-- The derivative of the map given by `φ` keeps the box and simplex coordinates. -/
theorem snd_fderiv_fibreMap {φ : Ambient r d l → Fin r → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x e : Ambient r d l) :
    (fderiv ℝ (fun z : Ambient r d l => (φ z, z.2)) x e).2 = e.2 := by
  rw [((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv]
  rfl

/-- The preimage of a family of bordisms under a map that changes only the coordinates in `ℝ^r`,
submersively along `ℝ^r`: a family with the same intervals, if it is bounded. -/
def PBordSimplex.fibrePreimage (σ : PBordSimplex r n d k l) (φ : Ambient r d l → Fin r → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hs : ∀ x u, ∃ v, fderiv ℝ φ x (v, 0) = u)
    (hb : Bornology.IsBounded (Prod.fst '' (Total.fibreMap φ ⁻¹' σ.M))) :
    PBordSimplex r n d k l where
  I := σ.I
  M := Total.fibreMap φ ⁻¹' σ.M
  subset_box x hx := σ.subset_box (Total.fibreMap φ x) hx
  isBounded := hb
  isClosed x hx hbox := σ.isClosed _
    ((Total.continuous_fibreMap hφ.continuous).closure_preimage_subset σ.M hx) hbox
  proper K hK hKc := isCompact_inter_preimage_of_isBounded hb (fun x hx hbox => σ.isClosed _
    ((Total.continuous_fibreMap hφ.continuous).closure_preimage_subset σ.M hx) hbox) hK hKc
  submersion x hx := by
    rw [Total.image_preimage_fibreMap]
    refine IsSubmersiveOnAt.preimage_of_lift (hφ.prodMk contDiff_snd) (fun e => ?_)
      (fun e => congrArg Prod.snd (snd_fderiv_fibreMap hφ x.toAmbient e)) (σ.submersion _ hx)
    obtain ⟨e', he', h2⟩ := exists_fderiv_fibreMap_eq hφ (hs x.toAmbient) e
    exact ⟨e', he', congrArg Prod.snd h2⟩
  cut_submersive i j x hx h1 h2 := by
    rw [Total.image_preimage_fibreMap]
    refine IsSubmersiveOnAt.preimage_of_lift (hφ.prodMk contDiff_snd) (fun e => ?_)
      (fun e => congrArg
        (fun v : (Fin d → ℝ) × (Fin (l + 1) → ℝ) =>
          ((fun j : {j : Fin d // i ≤ j} => v.1 j.1), v.2))
        (snd_fderiv_fibreMap hφ x.toAmbient e))
      (σ.cut_submersive i j _ hx h1 h2)
    obtain ⟨e', he', h2⟩ := exists_fderiv_fibreMap_eq hφ (hs x.toAmbient) e
    refine ⟨e', he', ?_⟩
    show ((fun j => e'.2.1 j.1, e'.2.2) : ({j : Fin d // i ≤ j} → ℝ) × (Fin (l + 1) → ℝ)) =
      (fun j => e.2.1 j.1, e.2.2)
    rw [h2]

end HigherBord
