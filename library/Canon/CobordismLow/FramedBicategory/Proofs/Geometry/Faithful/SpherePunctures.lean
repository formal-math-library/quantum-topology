import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarModel

/-!
# A sphere with marked germs as the punctured plane

A closed connected surface of genus zero with finitely many germs of discs at distinct points is
the plane with the points `0, …, n - 1` of the axis as punctures and the point at infinity, by a
chart which keeps a given orientation and in which the germs are polar coordinates about the
punctures and about infinity, in any given arrangement.

## Main results

* `CobordismLow.exists_orientedPlaneChart`: a plane chart of the sphere less a point;
* `CobordismLow.exists_diffeomorph_germs`: matching germs of discs by a diffeomorphism;
* `CobordismLow.exists_puncturesChart`: the chart.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace CobordismLow

open Canon Canon.AxisPunctures

/-- The identification of the plane of complex numbers with the Euclidean plane. -/
abbrev planeIso : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

/-- A connected closed surface of genus zero less a point is a plane by a chart which keeps a
given orientation and has the inversion as a disc at the point. -/
theorem exists_orientedPlaneChart {Y : ClosedOrientedManifold 2}
    (hY : IsSurfaceOfType 0 0 Y.carrier)
    (p : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    ∃ ψ₀ d : EuclideanSpace ℝ (Fin 2) → Y.carrier,
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ψ₀ ∧ Injective ψ₀ ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d ∧ range ψ₀ = {d 0}ᶜ ∧
      (∀ v, v ≠ 0 → ψ₀ ((‖v‖ ^ 2)⁻¹ • v) = d v) ∧
      ∀ v, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) Y.orientation ψ₀ v := by
  obtain ⟨ψ₁, d₁, hψ₁, hψ₁i, hd₁, hψ₁r, hψd₁⟩ := hY.exists_planeChart_inversion
  -- turn the chart over, so that it keeps the orientation
  obtain ⟨R, hR⟩ : ∃ R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) Y.orientation (ψ₁ ∘ R) 0 := by
    rcases preservesOrientationAt_or_comp Y.orientation (hψ₁ 0) p polarReflection
      det_polarReflection with h | h
    · exact ⟨LinearIsometryEquiv.refl ℝ _, h⟩
    · exact ⟨polarReflection, h⟩
  set ψ₀ := ψ₁ ∘ R with hψ₀def
  set d := d₁ ∘ R with hddef
  have hψ₀ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ ψ₀ := fun v =>
    (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v).comp (g := ψ₁) (hg := hψ₁ _)
  have hψ₀i : Injective ψ₀ := hψ₁i.comp R.injective
  have hd₀ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d := fun v =>
    (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v).comp (g := d₁) (hg := hd₁ _)
  have hψ₀r : range ψ₀ = {d 0}ᶜ := by
    rw [hψ₀def, hddef, R.surjective.range_comp, comp_apply, map_zero, hψ₁r]
  have hψd : ∀ v, v ≠ 0 → ψ₀ ((‖v‖ ^ 2)⁻¹ • v) = d v := fun v hv => by
    simp only [hψ₀def, hddef, comp_apply, map_smul]
    rw [← hψd₁ (R v) ((map_ne_zero_iff R R.injective).2 hv), R.norm_map]
  have hψ₀o : ∀ v, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) Y.orientation
      ψ₀ v := fun v =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun w _ => (hψ₀ w).contMDiffAt.of_le (by simp))
      (fun w _ => bijective_differential (hψ₀ w) (by simp)) (mem_univ 0) hR (mem_univ v)
  exact ⟨ψ₀, d, hψ₀, hψ₀i, hd₀, hψ₀r, hψd, hψ₀o⟩

/-- Two finite families of germs of discs at distinct points of a connected closed oriented surface
correspond by a diffeomorphism which keeps the orientation, up to the sense in which each runs. -/
theorem exists_diffeomorph_germs {Y : ClosedOrientedManifold 2} [ConnectedSpace Y.carrier]
    (p : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    {κ : Type} [Finite κ] {c c' : κ → EuclideanSpace ℝ (Fin 2) → Y.carrier}
    (hcl : ∀ l, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (c l) 0)
    (hc' : ∀ l, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (c' l) 0)
    (hcinj : Injective fun l => c l 0) (hinj : Injective fun l => c' l 0) :
    ∃ (G : Y.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ Y.carrier) (σ : κ → ℤˣ) (ρ : ℝ),
      IsOrientationPreserving Y.orientation Y.orientation G ∧ (∀ l, G (c l 0) = c' l 0) ∧
      0 < ρ ∧ ∀ l r t, 0 < r → r < ρ →
        G (c l (turnPolar (((σ l : ℤ) : ℝ) * t, r))) = c' l (turnPolar (t, r)) := by
  classical
  have hT : ∀ (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      {f : EuclideanSpace ℝ (Fin 2) → Y.carrier}, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f 0 →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (f ∘ T) 0 := fun T f hf =>
    (T.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0).comp (g := f)
      (hg := (map_zero T).symm ▸ hf)
  let Q : Bool → EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := fun a =>
    bif a then polarReflection else LinearIsometryEquiv.refl ℝ _
  let sg : Bool → ℤˣ := fun a => bif a then -1 else 1
  have hQ : ∀ a t r, Q a (turnPolar (t, r)) = turnPolar (((sg a : ℤ) : ℝ) * t, r) := fun a t r => by
    cases a <;> simp [Q, sg, polarReflection_turnPolar]
  have hor : ∀ (f : EuclideanSpace ℝ (Fin 2) → Y.carrier),
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f 0 →
      ∃ a, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) Y.orientation
        (f ∘ Q a) 0 := fun f hf =>
    (preservesOrientationAt_or_comp Y.orientation hf p polarReflection det_polarReflection).elim
      (fun h => ⟨false, by simpa [Q] using h⟩) fun h => ⟨true, by simpa [Q] using h⟩
  choose a ha using fun l => hor _ (hcl l)
  choose a' ha' using fun l => hor _ (hc' l)
  obtain ⟨γ, hγ, hgerm⟩ := exists_isCompactlyIsotopicToId_germs le_rfl
    (fun l => hT (Q (a l)) (hcl l)) (fun l => hT (Q (a' l)) (hc' l))
    ha ha' (fun l l' h => hcinj (by simpa using h)) (fun l l' h => hinj (by simpa using h))
  obtain ⟨G, hG⟩ := hγ.isIsotopicToIdIn_univ.exists_diffeomorph
  have hcentre : ∀ l, γ (c l 0) = c' l 0 := fun l => by
    simpa using (hgerm l).self_of_nhds
  have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      ∀ l, γ (c l (Q (a l) v)) = c' l (Q (a' l) v) := eventually_all.2 hgerm
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨G, fun l => sg (xor (a l) (a' l)), ρ, ?_, fun l => by rw [hG]; exact hcentre l, hρ,
    fun l r t hr hr' => ?_⟩
  · rw [hG]
    exact hγ.isOrientationPreserving
  · set v := turnPolar (((sg (a' l) : ℤ) : ℝ) * t, r)
    have hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
      rwa [mem_ball_zero_iff, norm_turnPolar, abs_of_pos hr]
    have h1 := hball v hv l
    rw [hQ, hQ] at h1
    set σ := xor (a l) (a' l) with hσ
    have e1 : ((sg (a l) : ℤ) : ℝ) * (((sg (a' l) : ℤ) : ℝ) * t) = ((sg σ : ℤ) : ℝ) * t := by
      rw [hσ]; cases a l <;> cases a' l <;> simp [sg]
    have e2 : ((sg (a' l) : ℤ) : ℝ) * (((sg (a' l) : ℤ) : ℝ) * t) = t := by
      cases a' l <;> simp [sg]
    rw [e1, e2] at h1
    rw [hG]
    exact h1

/-- On a connected closed surface of genus zero, germs at distinct points, indexed by the
punctures and infinity, are polar coordinates in one plane chart, which keeps the orientation. -/
theorem exists_puncturesChart {Y : ClosedOrientedManifold 2} [ConnectedSpace Y.carrier]
    (hY : IsSurfaceOfType 0 0 Y.carrier)
    (p : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    {n : ℕ} {c' : Option (Fin n) → EuclideanSpace ℝ (Fin 2) → Y.carrier}
    (hc' : ∀ l, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (c' l) 0)
    (hinj : Injective fun l => c' l 0) :
    ∃ (φ : ℂ → Y.carrier) (σ : Option (Fin n) → ℤˣ) (ρ : ℝ),
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ ∧ Injective φ ∧
      φ '' complement n = (range fun l => c' l 0)ᶜ ∧
      (∀ v, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) Y.orientation
        (φ ∘ planeIso.symm) v) ∧
      0 < ρ ∧ ρ * (n + 4) ≤ 1 ∧
      ∀ l r t, 0 < r → r < ρ →
        φ (endPoint l r ((σ l : ℤ) * t)) = c' l (turnPolar (t, r)) := by
  obtain ⟨ψ₀, d, hψ₀, hψ₀i, hd₀, hψ₀r, hψd, hψ₀o⟩ := exists_orientedPlaneChart hY p
  set L := planeIso with hL
  -- the germs at the ends of the plane
  let c : Option (Fin n) → EuclideanSpace ℝ (Fin 2) → Y.carrier := fun l =>
    match l with
    | some j => fun v => ψ₀ (L ((j : ℕ) : ℂ) + v)
    | none => d
  have hcl : ∀ l, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (c l) 0 := fun l => by
    cases l with
    | none => exact hd₀ 0
    | some j =>
      let A : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
        { toEquiv := Equiv.addLeft (L ((j : ℕ) : ℂ))
          contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
          contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
      exact (A.isLocalDiffeomorph 0).comp (g := ψ₀) (hg := hψ₀ _)
  have hne : ∀ a, ψ₀ a ≠ d 0 := fun a => hψ₀r.le (mem_range_self a)
  have hcinj : Injective fun l => c l 0 := fun l l' h => by
    cases l <;> cases l' <;> simp [c] at h ⊢
    · exact hne _ h.symm
    · exact hne _ h
    · exact Fin.ext (Nat.cast_injective (R := ℂ) (L.injective (hψ₀i h)))
  obtain ⟨G, σ, ρ, hGo, hcentre, hρ, hgerm⟩ := exists_diffeomorph_germs p hcl hc' hcinj hinj
  let φ : ℂ → Y.carrier := fun z => G (ψ₀ (L z))
  have hφ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ := fun z =>
    ((L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph z).comp (g := ψ₀)
      (hg := hψ₀ _)).comp (g := G) (hg := G.isLocalDiffeomorph _)
  have hφi : Injective φ := G.injective.comp (hψ₀i.comp L.injective)
  have himage : φ '' complement n = (range fun l => c' l 0)ᶜ := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨z, hz, rfl⟩ ⟨l, hl⟩
      have h1 : c l 0 = ψ₀ (L z) := G.injective ((hcentre l).trans hl)
      cases l with
      | none => exact hne _ h1.symm
      | some j => exact hz j (L.injective (hψ₀i (by simpa [c] using h1.symm)))
    · obtain ⟨w, rfl⟩ := G.surjective y
      have hw : w ≠ d 0 := fun h => hy ⟨none, ((hcentre none).symm.trans (congrArg G h.symm))⟩
      obtain ⟨v, rfl⟩ := hψ₀r.ge hw
      refine ⟨L.symm v, fun j hj => hy ⟨some j, ?_⟩, by simp [φ]⟩
      change c' (some j) 0 = G (ψ₀ v)
      rw [← hcentre, ← L.apply_symm_apply v, hj]
      simp [c]
  refine ⟨φ, σ, min ρ ((n + 4 : ℝ)⁻¹), hφ, hφi, himage, fun v => ?_,
    lt_min hρ (by positivity), ?_, fun l r t hr hrρ => ?_⟩
  · rw [show φ ∘ L.symm = G ∘ ψ₀ from funext fun w => by simp [φ]]
    have : IsManifold (𝓡 2) 1 Y.carrier := IsManifold.of_le (n := ∞) (by simp)
    exact PreservesOrientationAt.comp (g := G) (hGo (ψ₀ v)) (hψ₀o v)
      (G.mdifferentiable (by simp) _) ((hψ₀ v).mdifferentiableAt (by simp))
  · have h : (0 : ℝ) < n + 4 := by positivity
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) h.le).trans_eq (inv_mul_cancel₀ h.ne')
  · have h2 : ψ₀ (L (endPoint l r (((σ l : ℤ) : ℝ) * t))) =
        c l (turnPolar (((σ l : ℤ) : ℝ) * t, r)) := by
      cases l with
      | some j => exact congrArg ψ₀ (map_add L _ _)
      | none =>
        change ψ₀ _ = d _
        rw [← hψd _ fun h => by simpa [norm_turnPolar, hr.ne'] using congrArg norm h,
          norm_turnPolar, abs_of_pos hr]
        refine congrArg ψ₀ ?_
        simp only [endPoint, turnPolar, L, planeIso, ← map_smul, Complex.real_smul]
        congr 1
        push_cast
        field_simp
    show G (ψ₀ (L _)) = _
    rw [h2, hgerm l r t hr (hrρ.trans_le (min_le_left _ _))]

end CobordismLow

end
