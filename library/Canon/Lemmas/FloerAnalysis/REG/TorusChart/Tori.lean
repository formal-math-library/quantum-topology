/-
Coordinates straightening the tori of a Heegaard diagram in the symmetric product, in which nearly
symmetric almost complex structures are uniformly transverse to them.
-/
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Coordinates
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.ProductCoordinates
import Canon.Lemmas.HeegaardFloer.CurveFamily

/-!
# Straightening the tori

Near a point of the torus of a family of circles there are coordinates in which the torus is
`ℝ^d`, and near a common point of two transverse tori coordinates in which they are `ℝ^d` and
`iℝ^d`.  Where a nearly symmetric path tames the product form, `ℝ^d` is totally real for it,
uniformly near the centre.  At a common point one constant form vanishing on both subspaces
tames every such path at the centre, and a given one near it.

## Main results

* `FloerAnalysis.TorusChart.exists_torusStraightening`: coordinates at a point of one torus.
* `FloerAnalysis.TorusChart.exists_generatorCoordinates`: coordinates at a common point of two
  tori, with a form that tames every nearly symmetric path at the centre.
* `FloerAnalysis.TorusChart.exists_generatorStraightening`: the same coordinates for one path.
-/

open Filter Topology Set
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TorusChart

/-- The imaginary parts of the coordinates of a vector. -/
def coordIm (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun k =>
    Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k)

/-- The real parts of the coordinates of a vector. -/
def coordRe (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun k =>
    Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k)

/-- A vector has no imaginary part exactly when its coordinates are real. -/
theorem coordIm_eq_zero_iff {d : ℕ} {v : Fin d → ℂ} : coordIm d v = 0 ↔ ∀ k, (v k).im = 0 := by
  simp [coordIm, funext_iff]

/-- A vector has no real part exactly when its coordinates are imaginary. -/
theorem coordRe_eq_zero_iff {d : ℕ} {v : Fin d → ℂ} : coordRe d v = 0 ↔ ∀ k, (v k).re = 0 := by
  simp [coordRe, funext_iff]

section Structure

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- Bookkeeping: `G` changes coordinates `z` near `0` into coordinates of the chart at `x`, the set
`T` is `P z = 0` in them, and `v ↦ (P v, P (A v))` is uniformly injective for the coefficients `A`
of the path `J` in them. -/
structure IsStraightening (J : ℝ → ∀ p : X, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p)
    (x : X) (T : Set X) (P : E →L[ℝ] W) (G : OpenPartialHomeomorph E E) : Prop where
  mem : (0 : E) ∈ G.source
  apply_zero : G 0 = extChartAt 𝓘(ℝ, E) x x
  target_subset : G.target ⊆ (extChartAt 𝓘(ℝ, E) x).target
  contDiffOn : ContDiffOn ℝ ∞ G G.source
  contDiffOn_symm : ContDiffOn ℝ ∞ G.symm G.target
  mem_iff : ∀ z ∈ G.source, (extChartAt 𝓘(ℝ, E) x).symm (G z) ∈ T ↔ P z = 0
  injective_bound : ∃ c : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ G.source, ∀ v : E,
    ‖v‖ ≤ c * (‖P v‖ +
      ‖P (changeCoords (HeegaardFloer.PathCoefficients.coefficients J x) G (s, z) v)‖)

variable [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ℝ → ∀ p : X, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p} {x : X}
  {G : OpenPartialHomeomorph E E}

/-- The coefficients of a smooth almost complex path in straightened coordinates are smooth and
square to `-1`. -/
theorem contDiffOn_and_sq_changeCoords_coefficients [FiniteDimensional ℝ E]
    (hJ : HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) J)
    (hGt : G.target ⊆ (extChartAt 𝓘(ℝ, E) x).target)
    (hG : ContDiffOn ℝ ∞ G G.source) (hG' : ContDiffOn ℝ ∞ G.symm G.target) :
    ContDiffOn ℝ ∞ (changeCoords (HeegaardFloer.PathCoefficients.coefficients J x) G)
        (Icc (0 : ℝ) 1 ×ˢ G.source) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ G.source, ∀ v,
        changeCoords (HeegaardFloer.PathCoefficients.coefficients J x) G (s, z)
          (changeCoords (HeegaardFloer.PathCoefficients.coefficients J x) G (s, z) v) = -v :=
  ⟨contDiffOn_changeCoords (HeegaardFloer.PathCoefficients.contDiffOn_coefficients hJ.2 x) hGt
      hG hG',
    fun s hs _ hz => changeCoords_sq hG hG' hz fun v =>
      coefficients_sq (hJ.1 s hs) (hGt (G.map_source hz)) v⟩

/-- Where a form vanishing on the kernel of `P` is positive on `(v, A v)` at the centre, it is
bounded below by a multiple of `‖v‖²` and `v ↦ (P v, P (A v))` is uniformly injective nearby. -/
theorem eventually_taming_and_injective [FiniteDimensional ℝ E]
    (hJ : HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) J) (h0 : (0 : E) ∈ G.source)
    (hGt : G.target ⊆ (extChartAt 𝓘(ℝ, E) x).target)
    (hG : ContDiffOn ℝ ∞ G G.source) (hG' : ContDiffOn ℝ ∞ G.symm G.target)
    {P : E →L[ℝ] W} (w : E →L[ℝ] E →L[ℝ] ℝ) (hw : ∀ v v', P v = 0 → P v' = 0 → w v v' = 0)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : E, v ≠ 0 →
      0 < w v (changeCoords (HeegaardFloer.PathCoefficients.coefficients J x) G (s, 0) v)) :
    ∃ κ > 0, ∃ c : ℝ, ∀ᶠ z in 𝓝 (0 : E), ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : E,
      κ * ‖v‖ ^ 2 ≤ w v (changeCoords (HeegaardFloer.PathCoefficients.coefficients J x) G (s, z) v) ∧
      ‖v‖ ≤ c * (‖P v‖ +
        ‖P (changeCoords (HeegaardFloer.PathCoefficients.coefficients J x) G (s, z) v)‖) := by
  set A := changeCoords (HeegaardFloer.PathCoefficients.coefficients J x) G with hA
  have hAs : ContDiffOn ℝ ∞ A (Icc (0 : ℝ) 1 ×ˢ G.source) :=
    (contDiffOn_and_sq_changeCoords_coefficients hJ hGt hG hG').1
  have hAc : ContinuousOn (fun p : (ℝ × E) × E => A p.1 p.2)
      ((Icc (0 : ℝ) 1 ×ˢ G.source) ×ˢ univ) :=
    (hAs.continuousOn.comp continuous_fst.continuousOn fun p hp => hp.1).clm_apply
      continuous_snd.continuousOn
  have hwc : Continuous fun p : E × E => w p.1 p.2 := (w.continuous.comp continuous_fst).clm_apply
    continuous_snd
  obtain ⟨κ, hκ, h1⟩ := exists_pos_lower_bound isCompact_Icc G.open_source h0
    (q := fun p v => w v (A p v)) (m := 2) two_ne_zero
    (hwc.comp_continuousOn (continuous_snd.continuousOn.prodMk hAc))
    (fun p v t _ => by simp [map_smul, pow_two, mul_assoc]) hpos
  obtain ⟨c, hc, h2⟩ := exists_pos_lower_bound isCompact_Icc G.open_source h0
    (q := fun p v => ‖P v‖ + ‖P (A p v)‖) (m := 1) one_ne_zero
    (((P.continuous.comp continuous_snd).norm.continuousOn).add
      (P.continuous.comp_continuousOn hAc).norm)
    (fun p v t ht => by simp [map_smul, norm_smul, abs_of_nonneg ht, mul_add])
    (fun s hs v hv => by
      by_contra hle
      have h := not_lt.1 hle
      have h3 : ‖P v‖ = 0 := le_antisymm (by linarith [norm_nonneg (P (A (s, 0) v))]) (norm_nonneg _)
      have h4 : ‖P (A (s, 0) v)‖ = 0 :=
        le_antisymm (by linarith [norm_nonneg (P v)]) (norm_nonneg _)
      exact (hpos s hs v hv).ne' (hw _ _ (norm_eq_zero.1 h3) (norm_eq_zero.1 h4)))
  refine ⟨κ, hκ, c⁻¹, ?_⟩
  filter_upwards [h1, h2] with z hz1 hz2 s hs v
  refine ⟨hz1.2 s hs v, ?_⟩
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  simpa using hz2.2 s hs v

end Structure

section Tori

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- At a tuple of distinct points outside `V` the product form, read in product coordinates, tames
every nearly symmetric path, and it vanishes on pairs of vectors whose entries lie on common real
lines. -/
theorem exists_productForm
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {p : Fin d → S} (hpV : SymmetricProductSpace.mk p ∉ V) {L : Fin d → OpenPartialHomeomorph ℂ ℂ}
    (h0 : ∀ k, (0 : ℂ) ∈ (L k).source) (hs : ∀ k, ContDiffOn ℝ ∞ (L k) (L k).source)
    (hs' : ∀ k, ContDiffOn ℝ ∞ (L k).symm (L k).target)
    {G : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)} (hG0 : (0 : Fin d → ℂ) ∈ G.source)
    (hGe : G 0 = extChartAt 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace.mk p : SymmetricProductSpace S d) (SymmetricProductSpace.mk p))
    (hG : ContDiffOn ℝ ∞ G G.source) (hG' : ContDiffOn ℝ ∞ G.symm G.target)
    (hder : ∀ v : Fin d → ℂ, fderiv ℝ G 0 v =
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p
        fun k => fderiv ℝ (L k) 0 (v k)) :
    ∃ form : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ, (∀ v, form v v = 0) ∧
      (∀ v v', (∀ k, ∃ (u : ℂ) (r r' : ℝ), v k = r • u ∧ v' k = r' • u) → form v v' = 0) ∧
      ∀ (J : ℝ → ∀ x : SymmetricProductSpace S d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
        HeegaardFloer.IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : Fin d → ℂ, v ≠ 0 → 0 < form v (changeCoords
          (HeegaardFloer.PathCoefficients.coefficients J (SymmetricProductSpace.mk p))
          G (s, 0) v) := by
  set B : Fin d → ℂ →L[ℝ] ℂ := fun k => fderiv ℝ (L k) 0 with hB
  set pr : Fin d → (Fin d → ℂ) →L[ℝ] ℂ := fun k =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k with hpr
  set gi : Fin d → ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fun k => g.inner (p k) with hgi
  set form : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ := ∑ k, (gi k).bilinearComp
    ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp ((B k).comp (pr k))) ((B k).comp (pr k)) with hω
  have hω' : ∀ v w, form v w = ∑ k, gi k (Complex.I * B k (v k)) (B k (w k)) := fun v w => by
    simp [hω, hpr, sum_apply]
  have hskew : ∀ k a, gi k (Complex.I * a) a = 0 := fun k a => by
    have h1 := hg (p k) (Complex.I * a) a
    rw [show Complex.I * (Complex.I * a) = -a by rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]] at h1
    have h2 : -(gi k a (Complex.I * a)) = gi k (Complex.I * a) a := by
      have h4 : gi k (-a) (Complex.I * a) = gi k (Complex.I * a) a := h1
      rwa [map_neg, neg_apply] at h4
    have h3 : gi k a (Complex.I * a) = gi k (Complex.I * a) a :=
      g.symm (p k) a (Complex.I * a)
    linarith
  refine ⟨form, fun v => (hω' v v).trans (Finset.sum_eq_zero fun k _ => hskew k _), ?_, ?_⟩
  · intro v v' h
    rw [hω']
    refine Finset.sum_eq_zero fun k _ => ?_
    obtain ⟨u, r, r', hv, hv'⟩ := h k
    rw [hv, hv', map_smul, map_smul, mul_smul_comm, map_smul, map_smul, smul_apply, hskew]
    simp
  · intro J hJ r hr v hv
    set A := changeCoords (HeegaardFloer.PathCoefficients.coefficients J
      (SymmetricProductSpace.mk p : SymmetricProductSpace S d)) G with hA
    have hDA : fderiv ℝ G 0 (A (r, 0) v) = J r (SymmetricProductSpace.mk p) (fderiv ℝ G 0 v) := by
      simp only [hA, changeCoords, ContinuousLinearMap.comp_apply]
      rw [fderiv_apply_fderiv_symm hG hG' hG0, hGe,
        HeegaardFloer.PathCoefficients.coefficients_self]
      rfl
    have hB0 : (fun k => B k (v k)) ≠ 0 := by
      intro h
      refine hv (funext fun k => ?_)
      have h1 := fderiv_symm_apply_fderiv (hs k) (hs' k) (h0 k) (v k)
      rw [show fderiv ℝ (L k) 0 (v k) = 0 from congrFun h k, map_zero] at h1
      exact h1.symm
    rw [hω']
    refine hJ.2.2 r hr p hpV (fun k => B k (v k)) (fun k => B k (A (r, 0) v k)) hB0 ?_
    rw [← hder, ← hder]
    exact hDA

variable {a b : Fin d → Circle → S}

/-- **Straightening one torus.**  Near a point of the torus of a family of smooth circles, outside
`V`, there are coordinates in which the torus is `ℝ^d` and this subspace is uniformly totally real
for a nearly symmetric path. -/
theorem exists_torusStraightening (ha : HeegaardFloer.CurveFamily.IsCurveFamily a)
    (hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    (hJ : HeegaardFloer.IsNearlySymmetricPathFor
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) V g J)
    {x : SymmetricProductSpace S d} (hx : x ∈ HeegaardFloer.torus (range ∘ a)) (hxV : x ∉ V) :
    ∃ G : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ),
      IsStraightening J x (HeegaardFloer.torus (range ∘ a)) (coordIm d) G := by
  obtain ⟨p, hp, rfl⟩ := hx
  choose s hps using hp
  have hinj : Function.Injective p := fun i j hij => by
    by_contra hne
    exact Set.disjoint_left.1 (ha.disjoint hne) ⟨s i, hps i⟩ ⟨s j, (hps j).trans hij.symm⟩
  choose L hL0 hLp hLt hLs hLs' hLmem using fun k =>
    exists_circleStraightening (hsm k) (ha.continuous k) (ha.injective k) (s := s k)
      (ha.velocity_ne_zero k (s k))
  simp only [hps] at hLp hLt hLmem
  set O : Fin d → Set S := fun k => (⋃ j ∈ ({k}ᶜ : Set (Fin d)), range (a j))ᶜ with hO
  have hOo : ∀ k, IsOpen (O k) := fun k => ((Set.toFinite _).isClosed_biUnion fun j _ =>
    ((isCompact_range (ha.continuous j)).isClosed)).isOpen_compl
  have hpO : ∀ k, p k ∈ O k := fun k h => by
    obtain ⟨j, hj, hmem⟩ := mem_iUnion₂.1 h
    exact Set.disjoint_left.1 (ha.disjoint (fun e : j = k => hj e)) hmem ⟨s k, hps k⟩
  obtain ⟨G, hG0, hGe, hGt, hGs, hGs', hGO, hGsymm, hder⟩ :=
    exists_productCoordinates hinj hL0 hLp hLs hLs' hOo hpO
  obtain ⟨form, hω1, hω2, hω3⟩ := exists_productForm hg hxV hL0 hLs hLs' hG0 hGe hGs hGs' hder
  obtain ⟨κ, -, c, hev⟩ :=
    eventually_taming_and_injective hJ.1 hG0 hGt hGs hGs' (P := coordIm d) form
    (fun v v' hv hv' => hω2 v v' fun k => ⟨1, (v k).re, (v' k).re,
      Complex.ext (by simp) (by simp [coordIm_eq_zero_iff.1 hv k]),
      Complex.ext (by simp) (by simp [coordIm_eq_zero_iff.1 hv' k])⟩) (hω3 J hJ)
  obtain ⟨N, hN, hNo, hN0⟩ := eventually_nhds_iff.1 hev
  refine ⟨G.restrOpen N hNo, ⟨hG0, hN0⟩, hGe, fun y hy => hGt hy.1, hGs.mono fun z hz => hz.1,
    hGs'.mono fun z hz => hz.1, fun z hz => ?_, c, fun t ht z hz v => (hN z hz.2 t ht v).2⟩
  show (extChartAt 𝓘(ℝ, Fin d → ℂ) _).symm (G z) ∈ _ ↔ _
  rw [hGsymm z hz.1, mk_mem_torus_iff (c := range ∘ a) (Equiv.refl _) fun k j hjk h =>
    (hGO z hz.1 k).2 (mem_iUnion₂.2 ⟨j, hjk, h⟩), coordIm_eq_zero_iff]
  exact forall_congr' fun k => hLmem k (z k) (hGO z hz.1 k).1

/-- **Coordinates at a generator.**  Near a common point of the tori of two crossing families of
smooth circles, outside `V`, there are coordinates in which they are `ℝ^d` and `iℝ^d`, and a
constant form vanishing on both that at the centre tames every nearly symmetric path. -/
theorem exists_generatorCoordinates (ha : HeegaardFloer.CurveFamily.IsCurveFamily a)
    (hb : HeegaardFloer.CurveFamily.IsCurveFamily b)
    (hsa : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hsb : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hab : HeegaardFloer.CurveFamily.Crosses a b)
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {x : SymmetricProductSpace S d} (hxa : x ∈ HeegaardFloer.torus (range ∘ a))
    (hxb : x ∈ HeegaardFloer.torus (range ∘ b)) (hxV : x ∉ V) :
    ∃ (G : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ))
      (form : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ),
      (0 : Fin d → ℂ) ∈ G.source ∧ G 0 = extChartAt 𝓘(ℝ, Fin d → ℂ) x x ∧
      G.target ⊆ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).target ∧
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
      (∀ z ∈ G.source, (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm (G z) ∈
        HeegaardFloer.torus (range ∘ a) ↔ coordIm d z = 0) ∧
      (∀ z ∈ G.source, (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm (G z) ∈
        HeegaardFloer.torus (range ∘ b) ↔ coordRe d z = 0) ∧
      (∀ v, form v v = 0) ∧ (∀ v v', coordIm d v = 0 → coordIm d v' = 0 → form v v' = 0) ∧
      (∀ v v', coordRe d v = 0 → coordRe d v' = 0 → form v v' = 0) ∧
      ∀ (J : ℝ → ∀ y : SymmetricProductSpace S d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) y),
        HeegaardFloer.IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : Fin d → ℂ, v ≠ 0 → 0 < form v
          (changeCoords (HeegaardFloer.PathCoefficients.coefficients J x) G (s, 0) v) := by
  obtain ⟨p, hp, rfl⟩ := hxa
  obtain ⟨p', hp', he⟩ := hxb
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p p').1 he.symm
  have hpb : ∀ k, p k ∈ range (b (σ.symm k)) := fun k => by simpa using hp' (σ.symm k)
  choose s hps using hp
  choose t hpt using hpb
  have hinj : Function.Injective p := fun i j hij => by
    by_contra hne
    exact Set.disjoint_left.1 (ha.disjoint hne) ⟨s i, hps i⟩ ⟨s j, (hps j).trans hij.symm⟩
  choose L hL0 hLp hLt hLs hLs' hLa hLb using fun k =>
    exists_crossingStraightening (hsa k) (hsb (σ.symm k)) (ha.continuous k) (hb.continuous _)
      (ha.injective k) (hb.injective _) (s := s k) (t := t k) ((hpt k).trans (hps k).symm)
      (hab k (σ.symm k) (s k) (t k) ((hps k).trans (hpt k).symm))
  simp only [hps] at hLp hLt hLa hLb
  set O : Fin d → Set S := fun k => (⋃ j ∈ ({k}ᶜ : Set (Fin d)), range (a j))ᶜ ∩
    (⋃ j ∈ ({σ.symm k}ᶜ : Set (Fin d)), range (b j))ᶜ with hO
  have hOo : ∀ k, IsOpen (O k) := fun k => (((Set.toFinite _).isClosed_biUnion fun j _ =>
    (isCompact_range (ha.continuous j)).isClosed)).isOpen_compl.inter
    (((Set.toFinite _).isClosed_biUnion fun j _ =>
      (isCompact_range (hb.continuous j)).isClosed)).isOpen_compl
  have hpO : ∀ k, p k ∈ O k := fun k => ⟨fun h => by
    obtain ⟨j, hj, hmem⟩ := mem_iUnion₂.1 h
    exact Set.disjoint_left.1 (ha.disjoint (fun e : j = k => hj e)) hmem ⟨s k, hps k⟩, fun h => by
    obtain ⟨j, hj, hmem⟩ := mem_iUnion₂.1 h
    exact Set.disjoint_left.1 (hb.disjoint (fun e : j = σ.symm k => hj e)) hmem ⟨t k, hpt k⟩⟩
  obtain ⟨G, hG0, hGe, hGt, hGs, hGs', hGO, hGsymm, hder⟩ :=
    exists_productCoordinates hinj hL0 hLp hLs hLs' hOo hpO
  obtain ⟨form, hω1, hω2, hω3⟩ := exists_productForm hg hxV hL0 hLs hLs' hG0 hGe hGs hGs' hder
  have hωa : ∀ v v', coordIm d v = 0 → coordIm d v' = 0 → form v v' = 0 := fun v v' hv hv' =>
    hω2 v v' fun k => ⟨1, (v k).re, (v' k).re,
      Complex.ext (by simp) (by simp [coordIm_eq_zero_iff.1 hv k]),
      Complex.ext (by simp) (by simp [coordIm_eq_zero_iff.1 hv' k])⟩
  have hωb : ∀ v v', coordRe d v = 0 → coordRe d v' = 0 → form v v' = 0 := fun v v' hv hv' =>
    hω2 v v' fun k => ⟨Complex.I, (v k).im, (v' k).im,
      Complex.ext (by simp [coordRe_eq_zero_iff.1 hv k]) (by simp),
      Complex.ext (by simp [coordRe_eq_zero_iff.1 hv' k]) (by simp)⟩
  refine ⟨G, form, hG0, hGe, hGt, hGs, hGs', fun z hz => ?_, fun z hz => ?_, hω1, hωa, hωb, hω3⟩
  · rw [hGsymm z hz, mk_mem_torus_iff (c := range ∘ a) (Equiv.refl _) fun k j hjk h =>
      (hGO z hz k).2.1 (mem_iUnion₂.2 ⟨j, hjk, h⟩), coordIm_eq_zero_iff]
    exact forall_congr' fun k => hLa k (z k) (hGO z hz k).1
  · rw [hGsymm z hz, mk_mem_torus_iff (c := range ∘ b) σ.symm fun k j hjk h =>
      (hGO z hz k).2.2 (mem_iUnion₂.2 ⟨j, hjk, h⟩), coordRe_eq_zero_iff]
    exact forall_congr' fun k => hLb k (z k) (hGO z hz k).1

/-- **Straightening both tori at a generator.**  Near a common point of the tori of two crossing
families of smooth circles, outside `V`, there are coordinates in which they are `ℝ^d` and
`iℝ^d`, and a constant form vanishing on both that tames a nearly symmetric path there. -/
theorem exists_generatorStraightening (ha : HeegaardFloer.CurveFamily.IsCurveFamily a)
    (hb : HeegaardFloer.CurveFamily.IsCurveFamily b)
    (hsa : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hsb : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hab : HeegaardFloer.CurveFamily.Crosses a b)
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    (hJ : HeegaardFloer.IsNearlySymmetricPathFor
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) V g J)
    {x : SymmetricProductSpace S d} (hxa : x ∈ HeegaardFloer.torus (range ∘ a))
    (hxb : x ∈ HeegaardFloer.torus (range ∘ b)) (hxV : x ∉ V) :
    ∃ (G : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ))
      (form : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) (κ : ℝ),
      IsStraightening J x (HeegaardFloer.torus (range ∘ a)) (coordIm d) G ∧
      IsStraightening J x (HeegaardFloer.torus (range ∘ b)) (coordRe d) G ∧
      (∀ v, form v v = 0) ∧ (∀ v v', coordIm d v = 0 → coordIm d v' = 0 → form v v' = 0) ∧
      (∀ v v', coordRe d v = 0 → coordRe d v' = 0 → form v v' = 0) ∧ 0 < κ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ G.source, ∀ v, κ * ‖v‖ ^ 2 ≤
        form v (changeCoords (HeegaardFloer.PathCoefficients.coefficients J x) G (s, z) v) := by
  obtain ⟨G, form, hG0, hGe, hGt, hGs, hGs', hGa, hGb, hω1, hωa, hωb, hω3⟩ :=
    exists_generatorCoordinates ha hb hsa hsb hab hg hxa hxb hxV
  obtain ⟨κ, hκ, c, hev⟩ :=
    eventually_taming_and_injective hJ.1 hG0 hGt hGs hGs' (P := coordIm d) form hωa (hω3 J hJ)
  obtain ⟨κ', -, c', hev'⟩ :=
    eventually_taming_and_injective hJ.1 hG0 hGt hGs hGs' (P := coordRe d) form hωb (hω3 J hJ)
  obtain ⟨N, hN, hNo, hN0⟩ := eventually_nhds_iff.1 (hev.and hev')
  refine ⟨G.restrOpen N hNo, form, κ,
    ⟨⟨hG0, hN0⟩, hGe, fun y hy => hGt hy.1, hGs.mono fun z hz => hz.1,
      hGs'.mono fun z hz => hz.1, fun z hz => hGa z hz.1,
      c, fun r hr z hz v => ((hN z hz.2).1 r hr v).2⟩,
    ⟨⟨hG0, hN0⟩, hGe, fun y hy => hGt hy.1, hGs.mono fun z hz => hz.1,
      hGs'.mono fun z hz => hz.1, fun z hz => hGb z hz.1,
      c', fun r hr z hz v => ((hN z hz.2).2 r hr v).2⟩,
    hω1, hωa, hωb, hκ, fun r hr z hz v => ((hN z hz.2).1 r hr v).1⟩

end Tori

end FloerAnalysis.TorusChart
