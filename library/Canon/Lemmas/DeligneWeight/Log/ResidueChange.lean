/-
Residues of logarithmic forms in two crossing charts.
-/
import Canon.Lemmas.DeligneWeight.Log.CrossingChange
import Canon.Lemmas.DeligneWeight.Log.LogMap
import Canon.Lemmas.DeligneWeight.Log.Residue

/-!
# Residues do not depend on the coordinates

The residue of a logarithmic form on an intersection of branches is compatible with holomorphic
changes of coordinates that take the branches to branches.

## Main results

* `FurtherNotions.DeligneWeight.IsResidueAt.pullback`
-/

open Topology Filter Set

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d m k n : ℕ} {T T' : Finset (Fin d)}

/-- The coefficients of the pull-back of a logarithmic form. -/
theorem IsLogCoeffAt.pullback {m : ℤ} {g : (Fin d → ℂ) → Fin d → ℂ} {x : Fin d → ℂ}
    {A : (Fin d → ℂ) → (Fin d → ℂ) →L[ℂ] Fin d → ℂ}
    {ω : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ}
    {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ} (h : IsLogCoeffAt T' m ω f (g x))
    (hA : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ g z ∧ DifferentiableAt ℂ A z ∧
      (∀ v, anchor T' (g z) (A z v) = fderiv ℂ g z (anchor T z v)) ∧
        ((∀ i ∈ T, z i ≠ 0) → ∀ i ∈ T', g z i ≠ 0)) :
    IsLogCoeffAt T m (fun z => (ω (g z)).compContinuousLinearMap (fderiv ℝ g z))
      (fun z => (f (g z)).compContinuousLinearMap (A z)) x := by
  refine (hA.and (hA.self_of_nhds.1.continuousAt.eventually h)).mono
    fun z ⟨⟨hg, hAd, hgA, h0⟩, hz⟩ => ⟨(hz.1.comp z
      hg).continuousAlternatingMapCompContinuousLinearMap hAd, fun h v => ?_,
        fun v S hS h => hz.2.2 _ S hS fun j hj =>
          (hgA (v j)).trans ((congrArg _ (h j hj)).trans (map_zero _))⟩
  refine Eq.trans ?_ (hz.2.1 (h0 h) fun j => A z (v j))
  simp only [hgA]
  rw [(hg.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

variable {J J' : Fin m ↪ Fin d}

/-- The vector fields of the other hyperplanes in the coordinates of an intersection. -/
theorem restrictCoord_anchor (z v : Fin d → ℂ) :
    restrictCoord J (anchor T z v) =
      anchor (otherIndex T J) (restrictCoord J z) (restrictCoord J v) := by
  funext i
  show anchor T z v (otherEquiv J i) = anchor _ _ _ i
  rw [anchor_apply, anchor_apply]
  simp [otherIndex]
  rfl

variable {G : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)} {u₀ : Fin (d - m) → ℂ}

/-- The change of coordinates on the intersection of the hyperplanes. -/
def restrictChange (J J' : Fin m ↪ Fin d) (g : (Fin d → ℂ) → Fin d → ℂ) (u : Fin (d - m) → ℂ) :
    Fin (d - m) → ℂ :=
  restrictCoord J' (g (extendCoord J u))

/-- **The residue of a logarithmic form does not depend on the coordinates**: it is compatible with
changes of coordinates that take the hyperplanes `T` to the hyperplanes `T'` and the family `J` to
the family `J'`. -/
theorem IsResidueAt.pullback (hG : DifferentiableOn ℂ G G.source)
    (hG' : DifferentiableOn ℂ G.symm G.target) (hu : extendCoord J u₀ ∈ G.source)
    (hJ : ∀ i, J i ∈ T) (hJ' : ∀ i, J' i ∈ T')
    (hT : ∀ᶠ z in 𝓝 (extendCoord J u₀), (∀ i ∈ T, z i ≠ 0) → ∀ i ∈ T', G z i ≠ 0)
    (hJJ' : ∀ᶠ z in 𝓝 (extendCoord J u₀), ∀ i, z (J i) = 0 ↔ G z (J' i) = 0)
    {ω : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (m + k)]→L[ℝ] ℂ}
    {a : (Fin (d - m) → ℂ) → (Fin (d - m) → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    (h : IsResidueAt T' J' ω a (restrictChange J J' G u₀)) :
    IsResidueAt T J (fun z => (ω (G z)).compContinuousLinearMap (fderiv ℝ G z))
      (fun u => (a (restrictChange J J' G u)).compContinuousLinearMap
        (fderiv ℝ (restrictChange J J' G) u)) u₀ := by
  obtain ⟨f, hf, ha⟩ := h
  obtain ⟨A, hA⟩ := isLogMapAt (T := T) (T' := T') (g := G) (x := extendCoord J u₀)
    ((G.open_source.eventually_mem hu).mono fun z hz =>
      hG.differentiableAt (G.open_source.mem_nhds hz)) hT
  have hext : ∀ᶠ u in 𝓝 u₀, extendCoord J' (restrictChange J J' G u) = G (extendCoord J u) :=
    ((extendCoord J).continuous.continuousAt.eventually hJJ').mono fun u hu =>
      extendCoord_restrictCoord J' fun i => (hu i).1 (extendCoord_apply_column J u i)
  rw [hext.self_of_nhds] at hf
  refine ⟨_, hf.pullback hA, ?_⟩
  have hψ : ∀ᶠ u in 𝓝 u₀, HasFDerivAt (restrictChange J J' G)
      ((restrictCoord J').comp ((fderiv ℂ G (extendCoord J u)).comp (extendCoord J))) u :=
    ((extendCoord J).continuous.continuousAt.eventually (G.open_source.eventually_mem hu)).mono
      fun u hu => (restrictCoord J').hasFDerivAt.comp u
        ((hG.differentiableAt (G.open_source.mem_nhds hu)).hasFDerivAt.comp u
          (extendCoord J).hasFDerivAt)
  have hAJ : ∀ᶠ u in 𝓝 u₀, ∀ i, A (extendCoord J u) (Pi.single (J i) 1) = Pi.single (J' i) 1 := by
    filter_upwards [(extendCoord J).continuous.continuousAt.eventually
      ((G.open_source.eventually_mem hu).and (hA.eventually_nhds.and hJJ'.eventually_nhds))]
      with u ⟨h1, h2, h3⟩ i
    exact logMap_single hG hG' h1 (h2.mono fun z hz => ⟨hz.2.1.continuousAt, hz.2.2.1⟩) (hJ i)
      (hJ' i) (extendCoord_apply_column J u i) (h3.mono fun z hz => hz i)
  filter_upwards [hψ, hAJ, hext, hψ.self_of_nhds.continuousAt.eventually ha,
    (extendCoord J).continuous.continuousAt.eventually hA] with u h1 h2 h3 h4 h5 v
  have hw : ∀ j, fderiv ℝ (restrictChange J J' G) u (anchor (otherIndex T J) u (v j)) =
      anchor (otherIndex T' J') (restrictChange J J' G u)
        (restrictCoord J' (A (extendCoord J u) (extendCoord J (v j)))) := fun j => by
    rw [(h1.restrictScalars ℝ).fderiv]
    show restrictCoord J' (fderiv ℂ G (extendCoord J u)
      (extendCoord J (anchor (otherIndex T J) u (v j)))) = _
    rw [extendCoord_anchor, ← h5.2.2.1, restrictCoord_anchor]
    rfl
  have h6 := h4 fun j => restrictCoord J' (A (extendCoord J u) (extendCoord J (v j)))
  have h7 := DFunLike.congr_fun (insertFirst_comp_extendCoord J' (f (G (extendCoord J u))))
    fun j => A (extendCoord J u) (extendCoord J (v j))
  rw [residueCoeff_apply, h3] at h6
  refine (congrArg (a (restrictChange J J' G u)) (funext hw)).trans (h6.trans ?_)
  refine congrArg ((-1) ^ (m * k) * ·) (h7.trans (congrArg (f (G (extendCoord J u))) ?_))
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [h2]

end FurtherNotions.DeligneWeight
