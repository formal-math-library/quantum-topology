/-
A solution of the equation of holomorphic strips in straightened coordinates: edges and ends.
-/
import Canon.Lemmas.FloerAnalysis.REG.EdgeRegularity
import Canon.Lemmas.FloerAnalysis.REG.EndBounds
import Canon.Lemmas.FloerAnalysis.REG.EndDecay
import Canon.Lemmas.FloerAnalysis.REG.PlaneCalculus
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Tori

/-!
# Solutions at an edge and at an end

For a map `f` of the plane into a manifold, read in coordinates `z` in which the chart at `x₀` is
`G z`, the equation `∂f/∂s + K ∂f/∂t = 0` at a point becomes the equation for the coefficients of
the endomorphism field `K` there; the structures may thus depend on both variables.  At a point of
an edge, where the boundary set is the kernel of `P` in the coordinates and totally real, `f` is
smooth up to the edge.  At an end, where the structures form a path tamed by a form that vanishes
on both conditions, `f` converges exponentially with all derivatives.

## Main definitions

* `FloerAnalysis.MapChart.mapCoords`: the map in the coordinates.
* `FloerAnalysis.MapChart.coordsSource`: where the coordinates are defined.

## Main results

* `FloerAnalysis.MapChart.coords_equation`: the equation in the coordinates.
* `FloerAnalysis.MapChart.contDiffOn_changeCoords_family`: the coefficients of a smooth family.
* `FloerAnalysis.MapChart.contMDiffWithinAt_edge`: smoothness at a point of an edge.
* `FloerAnalysis.MapChart.convergesExponentially_end`: convergence at an end.
-/

open Complex Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

namespace MapChart

open HeegaardFloer.PathCoefficients (coefficients)
open TorusChart (changeCoords fderiv_symm_comp_apply_eq IsStraightening
  contDiffOn_and_sq_changeCoords_coefficients)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The map `f` read in the coordinates `z` in which the chart at `x₀` is `G z`. -/
def mapCoords (f : ℝ × ℝ → X) (x₀ : X) (G : OpenPartialHomeomorph E E) (p : ℝ × ℝ) : E :=
  G.symm (extChartAt 𝓘(ℝ, E) x₀ (f p))

/-- The domain of the coordinates in the manifold. -/
def coordsSource (x₀ : X) (G : OpenPartialHomeomorph E E) : Set X :=
  (extChartAt 𝓘(ℝ, E) x₀).source ∩ extChartAt 𝓘(ℝ, E) x₀ ⁻¹' G.target

variable {f : ℝ × ℝ → X} {x₀ : X} {G : OpenPartialHomeomorph E E}

/-- The domain of the coordinates is open. -/
theorem isOpen_coordsSource : IsOpen (coordsSource x₀ G) := by
  rw [coordsSource, extChartAt_source]
  exact (continuousOn_extChartAt x₀).mono (by rw [extChartAt_source]) |>.isOpen_inter_preimage
    (chartAt E x₀).open_source G.open_target

/-- The centre lies in the domain of coordinates centred there. -/
theorem mem_coordsSource_self (h0 : (0 : E) ∈ G.source) (hG0 : G 0 = extChartAt 𝓘(ℝ, E) x₀ x₀) :
    x₀ ∈ coordsSource x₀ G :=
  ⟨mem_extChartAt_source _, by rw [mem_preimage, ← hG0]; exact G.map_source h0⟩

/-- Where the coordinates are defined they lie in the source of `G` and give back the chart. -/
theorem mapCoords_mem_and_eq {p : ℝ × ℝ} (hp : f p ∈ coordsSource x₀ G) :
    mapCoords f x₀ G p ∈ G.source ∧ G (mapCoords f x₀ G p) = extChartAt 𝓘(ℝ, E) x₀ (f p) :=
  ⟨G.map_target hp.2, G.right_inv hp.2⟩

/-- A point of a set that is the kernel of `P` in the coordinates is sent into that kernel. -/
theorem apply_mapCoords_eq_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {T : Set X}
    {P : E →L[ℝ] W} (hT : ∀ z ∈ G.source, (extChartAt 𝓘(ℝ, E) x₀).symm (G z) ∈ T ↔ P z = 0)
    {p : ℝ × ℝ} (hp : f p ∈ coordsSource x₀ G) (hfT : f p ∈ T) : P (mapCoords f x₀ G p) = 0 :=
  (hT _ (mapCoords_mem_and_eq hp).1).1
    (by rwa [(mapCoords_mem_and_eq hp).2, (extChartAt 𝓘(ℝ, E) x₀).left_inv hp.1])

/-- The coordinates of a continuous map are continuous where they are defined. -/
theorem continuousOn_mapCoords {S : Set (ℝ × ℝ)} (hf : ContinuousOn f S)
    (hmaps : MapsTo f S (coordsSource x₀ G)) : ContinuousOn (mapCoords f x₀ G) S :=
  G.continuousOn_symm.comp
    ((continuousOn_extChartAt x₀).comp hf fun _ hp => (hmaps hp).1) fun _ hp => (hmaps hp).2

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The coordinates of a smooth map are smooth. -/
theorem contDiffAt_mapCoords (hG' : ContDiffOn ℝ ∞ G.symm G.target) {p : ℝ × ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ f p) (hp : f p ∈ coordsSource x₀ G) :
    ContDiffAt ℝ ∞ (mapCoords f x₀ G) p :=
  (hG'.contDiffAt (G.open_target.mem_nhds hp.2)).comp p
    (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt'
      (by rw [← extChartAt_source 𝓘(ℝ, E)]; exact hp.1)).comp p hf))

/-- Smoothness of the coordinates gives smoothness of the map. -/
theorem contMDiffWithinAt_of_mapCoords {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hG : ContDiffOn ℝ ∞ G G.source) (hGt : G.target ⊆ (extChartAt 𝓘(ℝ, E) x₀).target)
    (hf : ∀ᶠ q in 𝓝[S] p, f q ∈ coordsSource x₀ G) (hp : f p ∈ coordsSource x₀ G)
    (h : ContDiffWithinAt ℝ ∞ (mapCoords f x₀ G) S p) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ f S p := by
  have hmem := (mapCoords_mem_and_eq hp).1
  have h1 : ContDiffWithinAt ℝ ∞ (fun q => G (mapCoords f x₀ G q)) S p :=
    (hG.contDiffAt (G.open_source.mem_nhds hmem)).comp_contDiffWithinAt p h
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x₀).symm
      (G (mapCoords f x₀ G p)) :=
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds (hGt (G.map_source hmem)))
  refine (h2.comp_contMDiffWithinAt p h1.contMDiffWithinAt).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hf] with q hq
    simp only [Function.comp_apply, (mapCoords_mem_and_eq hq).2,
      (extChartAt 𝓘(ℝ, E) x₀).left_inv hq.1]
  · simp only [Function.comp_apply, (mapCoords_mem_and_eq hp).2,
      (extChartAt 𝓘(ℝ, E) x₀).left_inv hp.1]

/-- The derivative of the chart at `x₀` intertwines a family of endomorphisms with its
coefficients. -/
theorem coefficients_apply_mfderiv
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (x₀ : X) (s : ℝ)
    {q : X} (hq : q ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (v : TangentSpace 𝓘(ℝ, E) q) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) q (J s q v) =
      coefficients J x₀ (s, extChartAt 𝓘(ℝ, E) x₀ q)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) q v) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set e := extChartAt 𝓘(ℝ, E) x₀ with he
  have hy : e q ∈ e.target := e.map_source hq
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, E)) hy
  rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h
  have hmove : ∀ (q' : X) (_ : q' = q) (w : E),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e q' (J s q' w) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e q (J s q w) := by
    rintro q' rfl w
    rfl
  have hinv : ∀ (q' : X) (_ : q' = q),
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e q)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e q') =
        ContinuousLinearMap.id ℝ E →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e q) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e q v) = v := by
    rintro q' rfl h'
    exact DFunLike.congr_fun h' v
  have hv := hinv _ (e.left_inv hq) h
  exact (congrArg (fun w : E => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e q (J s q w)) hv.symm).trans
    (hmove _ (e.left_inv hq) _).symm

/-- **The equation in the coordinates.**  Where `∂f/∂s + K ∂f/∂t = 0` at a point, for a field `K`
of endomorphisms, the coordinates satisfy this equation for the coefficients of `K`. -/
theorem coords_equation (hG : ContDiffOn ℝ ∞ G G.source) (hG' : ContDiffOn ℝ ∞ G.symm G.target)
    {K : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {p : ℝ × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p)
    (heq : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p (1, 0) +
      K (f p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p (0, 1)) = 0)
    (hp : f p ∈ coordsSource x₀ G) :
    dirDeriv (1, 0) (mapCoords f x₀ G) p +
      changeCoords (coefficients (fun _ => K) x₀) G (0, mapCoords f x₀ G p)
        (dirDeriv (0, 1) (mapCoords f x₀ G) p) = 0 := by
  set e := extChartAt 𝓘(ℝ, E) x₀ with he
  have hed : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e (f p) :=
    mdifferentiableAt_extChartAt (by rw [← extChartAt_source 𝓘(ℝ, E)]; exact hp.1)
  have hfd : DifferentiableAt ℝ (e ∘ f) p := mdifferentiableAt_iff_differentiableAt.1 (hed.comp p hf)
  have hder : ∀ a : ℝ × ℝ, fderiv ℝ (e ∘ f) p a =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (f p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p a) := fun a => by
    rw [← mfderiv_eq_fderiv, mfderiv_comp p hed hf]
    rfl
  have heq' : fderiv ℝ (e ∘ f) p (1, 0) +
      coefficients (fun _ => K) x₀ (0, (e ∘ f) p) (fderiv ℝ (e ∘ f) p (0, 1)) = 0 := by
    have h := congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (f p)) heq
    rw [map_add, map_zero, coefficients_apply_mfderiv (fun _ => K) x₀ 0 hp.1] at h
    rw [hder, hder]
    exact h
  have key := fderiv_symm_comp_apply_eq (A := coefficients (fun _ => K) x₀) hG hG' hfd hp.2 0
    (1, 0) (0, 1)
  rw [heq', map_zero] at key
  exact key

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A family of fields with smooth coefficients has smooth coefficients in changed coordinates. -/
theorem contDiffOn_changeCoords_family {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : Z → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {D : Set Z}
    (hK : ContDiffOn ℝ ∞ (fun a : Z × E => coefficients (fun _ => K a.1) x₀ (0, a.2))
      (D ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    (hGt : G.target ⊆ (extChartAt 𝓘(ℝ, E) x₀).target)
    (hG : ContDiffOn ℝ ∞ G G.source) (hG' : ContDiffOn ℝ ∞ G.symm G.target) :
    ContDiffOn ℝ ∞ (fun a : Z × E => changeCoords (coefficients (fun _ => K a.1) x₀) G (0, a.2))
      (D ×ˢ G.source) := by
  have hy : ContDiffOn ℝ ∞ (fun a : Z × E => G a.2) (D ×ˢ G.source) :=
    hG.comp contDiffOn_snd fun a ha => ha.2
  exact ((hG'.fderiv_of_isOpen G.open_target (by simp)).comp hy
      fun a ha => G.map_source ha.2).clm_comp
    ((hK.comp (contDiffOn_fst.prodMk hy)
      fun a ha => ⟨ha.1, hGt (G.map_source ha.2)⟩).clm_comp
    ((hG.fderiv_of_isOpen G.open_source (by simp)).comp contDiffOn_snd fun a ha => ha.2))

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The equation is carried by `(s, t) ↦ (c + ε s, t₀ + τ t)` to the equation for `ε τ A`. -/
theorem equation_comp_affine {g : ℝ × ℝ → E} {A : (ℝ × ℝ) × E → E →L[ℝ] E} {c t₀ ε τ : ℝ}
    (hτ : τ * τ = 1) {z : ℝ × ℝ} (hd : DifferentiableAt ℝ g (c + ε * z.1, t₀ + τ * z.2))
    (h : dirDeriv (1, 0) g (c + ε * z.1, t₀ + τ * z.2) +
      A ((c + ε * z.1, t₀ + τ * z.2), g (c + ε * z.1, t₀ + τ * z.2))
        (dirDeriv (0, 1) g (c + ε * z.1, t₀ + τ * z.2)) = 0) :
    dirDeriv (1, 0) (fun y : ℝ × ℝ => g (c + ε * y.1, t₀ + τ * y.2)) z +
      (ε * τ) • A ((c + ε * z.1, t₀ + τ * z.2), g (c + ε * z.1, t₀ + τ * z.2))
        (dirDeriv (0, 1) (fun y : ℝ × ℝ => g (c + ε * y.1, t₀ + τ * y.2)) z) = 0 := by
  set w : ℝ × ℝ := (c + ε * z.1, t₀ + τ * z.2) with hw
  have hL : HasFDerivAt (fun y : ℝ × ℝ => (c + ε * y.1, t₀ + τ * y.2))
      ((ε • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (τ • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    ((hasFDerivAt_fst.const_mul ε).const_add c).prodMk
      ((hasFDerivAt_snd.const_mul τ).const_add t₀)
  have hg : HasFDerivAt (fun y : ℝ × ℝ => g (c + ε * y.1, t₀ + τ * y.2))
      ((fderiv ℝ g w).comp
        ((ε • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (τ • ContinuousLinearMap.snd ℝ ℝ ℝ))) z :=
    HasFDerivAt.comp (g := g) z hd.hasFDerivAt hL
  have h1 : dirDeriv (1, 0) (fun y : ℝ × ℝ => g (c + ε * y.1, t₀ + τ * y.2)) z =
      ε • dirDeriv (1, 0) g w := by
    simp only [dirDeriv, hg.fderiv, ContinuousLinearMap.comp_apply]
    rw [← map_smul]
    simp
  have h2 : dirDeriv (0, 1) (fun y : ℝ × ℝ => g (c + ε * y.1, t₀ + τ * y.2)) z =
      τ • dirDeriv (0, 1) g w := by
    simp only [dirDeriv, hg.fderiv, ContinuousLinearMap.comp_apply]
    rw [← map_smul]
    simp
  rw [h1, h2, map_smul, smul_smul, mul_assoc, hτ, mul_one, ← smul_add, h, smul_zero]

variable [FiniteDimensional ℝ E] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Smoothness at a point of an edge.**  On a neighbourhood `D` of a point of the line `s = c` of
the closed strip let `f` be continuous, be smooth inside, send the line into `T` and satisfy
`∂f/∂s + K ∂f/∂t = 0` for a field `K z` of almost complex structures that depends smoothly on the
point `z` of the strip; let the field at the point be a value of a path for which `T` is straightened
at `x₀`.  Then `f` is smooth up to the edge there. -/
theorem contMDiffWithinAt_edge [FiniteDimensional ℝ W] {T : Set X} {P : E →L[ℝ] W}
    {L : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hstr : IsStraightening L x₀ T P G)
    {K : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {c ε : ℝ} (hcε : c = 0 ∧ ε = 1 ∨ c = 1 ∧ ε = -1) {t₀ : ℝ} {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hL : L s₀ = K (c, t₀)) {D : Set (ℝ × ℝ)}
    (hD : D ∈ 𝓝 (c, t₀))
    (hK : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ D, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      K z x (K z x v) = -v)
    (hKd : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ) × E => coefficients (fun _ => K a.1) x₀ (0, a.2))
      ((Icc (0 : ℝ) 1 ×ˢ univ ∩ D) ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ univ ∩ D))
    (hfs : ∀ p ∈ D, p.1 ∈ Ioo (0 : ℝ) 1 → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ f p)
    (hedge : ∀ t, (c, t) ∈ D → f (c, t) ∈ T)
    (hfeq : ∀ p ∈ D, p.1 ∈ Ioo (0 : ℝ) 1 → mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p (1, 0) +
      K p (f p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p (0, 1)) = 0)
    (hmem : f (c, t₀) ∈ coordsSource x₀ G) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ f (Icc (0 : ℝ) 1 ×ˢ univ) (c, t₀) := by
  obtain ⟨hG, hG', hGt⟩ := And.intro hstr.contDiffOn (And.intro hstr.contDiffOn_symm
    hstr.target_subset)
  set A : (ℝ × ℝ) × E → E →L[ℝ] E := fun x =>
    changeCoords (coefficients (fun _ => K x.1) x₀) G (0, x.2) with hAdef
  have hA : ContDiffOn ℝ ∞ A ((Icc (0 : ℝ) 1 ×ˢ univ ∩ D) ×ˢ G.source) :=
    contDiffOn_changeCoords_family hKd hGt hG hG'
  have hsq : ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ univ ∩ D) ×ˢ G.source, ∀ v, A x (A x v) = -v :=
    fun x hx v => TorusChart.changeCoords_sq hG hG' hx.2
      (fun v => TorusChart.coefficients_sq (hK x.1 hx.1) (hGt (G.map_source hx.2)) v) v
  have hinj : ∀ v, P v = 0 → P (A ((c, t₀), mapCoords f x₀ G (c, t₀)) v) = 0 → v = 0 := by
    intro v h1 h2
    obtain ⟨b, hb⟩ := hstr.injective_bound
    have h3 : P (changeCoords (coefficients L x₀) G (s₀, mapCoords f x₀ G (c, t₀)) v) = 0 := by
      rw [show changeCoords (coefficients L x₀) G (s₀, mapCoords f x₀ G (c, t₀)) =
        changeCoords (coefficients (fun _ => L s₀) x₀) G (0, mapCoords f x₀ G (c, t₀)) from rfl, hL]
      exact h2
    exact norm_le_zero_iff.1
      (by simpa [h1, h3] using hb s₀ hs₀ _ (mapCoords_mem_and_eq hmem).1 v)
  have heq : ∀ p ∈ D, p.1 ∈ Ioo (0 : ℝ) 1 → f p ∈ coordsSource x₀ G →
      dirDeriv (1, 0) (mapCoords f x₀ G) p +
        A (p, mapCoords f x₀ G p) (dirDeriv (0, 1) (mapCoords f x₀ G) p) = 0 := fun p hp hI hpD =>
    coords_equation hG hG' ((hfs p hp hI).mdifferentiableAt (by simp)) (hfeq p hp hI) hpD
  have hT := hstr.mem_iff
  obtain ⟨hε, hεabs, haff⟩ : ε * ε = 1 ∧ ε ≠ 0 ∧ ∀ x : ℝ,
      (x ∈ Icc (0 : ℝ) 1 → c + ε * x ∈ Icc (0 : ℝ) 1) ∧
      (x ∈ Ioo (0 : ℝ) 1 → c + ε * x ∈ Ioo (0 : ℝ) 1) := by
    rcases hcε with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by norm_num, by norm_num, fun x => ⟨fun h => by simpa using h,
        fun h => by simpa using h⟩⟩
    · exact ⟨by norm_num, by norm_num, fun x => ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩⟩
  have hcI : c ∈ Icc (0 : ℝ) 1 := by
    rcases hcε with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set aff : ℝ × ℝ → ℝ × ℝ := fun z => (c + ε * z.1, t₀ + 1 * z.2) with haffdef
  have hp₀ : (c, t₀) ∈ S := ⟨hcI, trivial⟩
  have hev : ∀ᶠ q in 𝓝[S] (c, t₀), q ∈ D ∧ f q ∈ coordsSource x₀ G := by
    refine eventually_and.2 ⟨nhdsWithin_le_nhds hD, ?_⟩
    rw [← nhdsWithin_inter_of_mem (show D ∈ 𝓝[S] (c, t₀) from nhdsWithin_le_nhds hD), inter_comm]
    exact hf (c, t₀) ⟨hp₀, mem_of_mem_nhds hD⟩ (isOpen_coordsSource.mem_nhds hmem)
  obtain ⟨N, hN, hNsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  have hcont : Continuous aff := by fun_prop
  have h00 : aff (0, 0) = (c, t₀) := by simp [haffdef]
  obtain ⟨a, ha, ha1, hsub, hsubC⟩ : ∃ a > 0, a ≤ 1 ∧ MapsTo aff (closedRect a a) (S ∩ D) ∧
      MapsTo (f ∘ aff) (closedRect a a) (coordsSource x₀ G) := by
    obtain ⟨η, hη, hηN⟩ := Metric.mem_nhds_iff.1
      (hcont.continuousAt.preimage_mem_nhds (h00.symm ▸ hN))
    have hmain : ∀ z ∈ closedRect (min (η / 2) 1) (min (η / 2) 1),
        aff z ∈ S ∧ aff z ∈ D ∧ f (aff z) ∈ coordsSource x₀ G := by
      intro z hz
      have hzS : aff z ∈ S :=
        ⟨(haff z.1).1 ⟨hz.1.1, hz.1.2.trans (min_le_right _ _)⟩, trivial⟩
      refine ⟨hzS, hNsub ⟨hηN ?_, hzS⟩⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
        sub_zero, abs_lt, abs_lt]
      have := min_le_left (η / 2) 1
      exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
        ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
    exact ⟨min (η / 2) 1, lt_min (half_pos hη) one_pos, min_le_right _ _,
      fun z hz => ⟨(hmain z hz).1, (hmain z hz).2.1⟩, fun z hz => (hmain z hz).2.2⟩
  have hopen : ∀ z ∈ openRect a a, (aff z).1 ∈ Ioo (0 : ℝ) 1 ∧ aff z ∈ D ∧
      f (aff z) ∈ coordsSource x₀ G := fun z hz =>
    ⟨(haff z.1).2 ⟨hz.1.1, hz.1.2.trans_le ha1⟩, (hsub (openRect_subset_closedRect hz)).2,
      hsubC (openRect_subset_closedRect hz)⟩
  set g : ℝ × ℝ → E := fun z => mapCoords f x₀ G (aff z) with hg
  set A' : (ℝ × ℝ) × E → E →L[ℝ] E := fun x => ε • A (aff x.1, x.2) with hA'
  have hAd : ContDiffOn ℝ ∞ A' (closedRect a a ×ˢ G.source) :=
    (hA.comp (((show ContDiff ℝ ∞ aff by fun_prop).comp contDiff_fst).contDiffOn.prodMk
      contDiffOn_snd) fun x hx => ⟨hsub hx.1, hx.2⟩).const_smul ε
  have hAsq' : ∀ x ∈ closedRect a a ×ˢ G.source, ∀ v, A' x (A' x v) = -v := fun x hx v => by
    simp only [hA', smul_apply, map_smul, smul_smul, hε, one_smul]
    exact hsq (aff x.1, x.2) ⟨hsub hx.1, hx.2⟩ v
  have hgc : ContinuousOn g (closedRect a a) :=
    (continuousOn_mapCoords (hf.mono inter_subset_left) fun p hp => hp.2).comp hcont.continuousOn
      fun z hz => (⟨hsub hz, hsubC hz⟩ : aff z ∈ (S ∩ D) ∩ f ⁻¹' coordsSource x₀ G)
  have hgm : MapsTo g (closedRect a a) G.source := fun z hz => (mapCoords_mem_and_eq (hsubC hz)).1
  have hgd : ∀ z ∈ openRect a a, ContDiffAt ℝ ∞ (mapCoords f x₀ G) (aff z) := fun z hz =>
    contDiffAt_mapCoords hG' (hfs _ (hopen z hz).2.1 (hopen z hz).1) (hopen z hz).2.2
  have hgs : ContDiffOn ℝ ∞ g (openRect a a) := fun z hz =>
    ((hgd z hz).comp z (show ContDiffAt ℝ ∞ aff z by fun_prop)).contDiffWithinAt
  have hgeq : ∀ z ∈ openRect a a, dirDeriv (1, 0) g z + A' (z, g z) (dirDeriv (0, 1) g z) = 0 := by
    intro z hz
    have h := equation_comp_affine (A := A) (c := c) (t₀ := t₀) (ε := ε) (τ := 1) (one_mul 1)
      (z := z) ((hgd z hz).differentiableAt (by simp))
      (heq _ (hopen z hz).2.1 (hopen z hz).1 (hopen z hz).2.2)
    rw [mul_one] at h
    exact h
  have hgb : ∀ t ∈ Icc (-a) a, P (g (0, t)) = 0 := by
    intro t ht
    have hz : ((0 : ℝ), t) ∈ closedRect a a := ⟨⟨le_rfl, ha.le⟩, ht⟩
    refine apply_mapCoords_eq_zero hT (hsubC hz) ?_
    have h := hedge (t₀ + 1 * t)
    simp only [haffdef, mul_zero, add_zero] at h hsub ⊢
    exact h (by simpa using (hsub hz).2)
  have hinj' : ∀ v, P v = 0 → P (A' ((0, 0), g (0, 0)) v) = 0 → v = 0 := fun v h1 h2 => by
    refine hinj v h1 ?_
    simpa [hA', hg, haffdef, hεabs] using h2
  obtain ⟨r, hr, hreg⟩ := exists_contDiffOn_closedRect G.open_source ha ha hAd
    (contDiffOn_const (c := (0 : E))) hAsq' hinj' hgc hgm hgs hgeq hgb
  refine contMDiffWithinAt_of_mapCoords hG hGt (hev.mono fun q hq => hq.2) hmem ?_
  set inv : ℝ × ℝ → ℝ × ℝ := fun y => (ε * (y.1 - c), y.2 - t₀) with hinv
  have hinvmem : inv ⁻¹' closedRect r r ∈ 𝓝[S] (c, t₀) := by
    refine mem_of_superset (inter_mem_nhdsWithin S (Metric.ball_mem_nhds (c, t₀) hr))
      fun y hy => ?_
    obtain ⟨hy1, hy2⟩ := hy
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt,
      abs_lt] at hy2
    refine ⟨?_, by simp only [hinv]; constructor <;> linarith [hy2.2.1, hy2.2.2]⟩
    simp only [hinv]
    rcases hcε with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      constructor <;> linarith [hy1.1.1, hy1.1.2, hy2.1.1, hy2.1.2]
  have hinv0 : inv (c, t₀) = (0, 0) := by simp [hinv]
  have h1 : ContDiffWithinAt ℝ ∞ (g ∘ inv) S (c, t₀) := by
    refine ContDiffWithinAt.comp_of_preimage_mem_nhdsWithin (t := closedRect r r) (c, t₀)
      (hinv0.symm ▸ hreg (0, 0) ⟨⟨le_rfl, hr.le⟩, ⟨by linarith, hr.le⟩⟩)
      (show ContDiffWithinAt ℝ ∞ inv S (c, t₀) by fun_prop) hinvmem
  have hid : ∀ y : ℝ × ℝ, g (inv y) = mapCoords f x₀ G y := fun y => by
    simp only [hg, haffdef, hinv, ← mul_assoc, hε, one_mul, add_sub_cancel]
  exact h1.congr (fun y _ => (hid y).symm) (hid _).symm

/-- **Convergence at an end.**  The end `t → +∞` of `(s, t) ↦ f (s, τ t)`, `τ = ±1`, for a map `f`
that is continuous up to the edges there, tends to `x₀`, sends the edges into two sets straightened
at `x₀` and satisfies the equation of a path tamed by a form vanishing on both conditions. -/
theorem convergesExponentially_end [FiniteDimensional ℝ W]
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, E) J) {T₀ T₁ : Set X} {P₀ P₁ : E →L[ℝ] W}
    (hs₀ : IsStraightening J x₀ T₀ P₀ G) (hs₁ : IsStraightening J x₀ T₁ P₁ G)
    (hd : Disjoint P₀.ker P₁.ker) {Ω : E →L[ℝ] E →L[ℝ] ℝ} (hΩ : ∀ v w, Ω v w = -Ω w v)
    (hΩ₀ : ∀ v w, P₀ v = 0 → P₀ w = 0 → Ω v w = 0)
    (hΩ₁ : ∀ v w, P₁ v = 0 → P₁ w = 0 → Ω v w = 0) {k : ℝ} (hk : 0 < k)
    (htame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ G.source, ∀ v,
      k * ‖v‖ ^ 2 ≤ Ω v (changeCoords (coefficients J x₀) G (s, z) v))
    {τ : ℝ} (hτ : τ * τ = 1) {R₀ : ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f (p.1, τ * p.2)) (halfStrip R₀))
    (hfs : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R₀, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ f (p.1, τ * p.2))
    (hedge₀ : ∀ t, R₀ ≤ t → f (0, τ * t) ∈ T₀) (hedge₁ : ∀ t, R₀ ≤ t → f (1, τ * t) ∈ T₁)
    (hfeq : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R₀,
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f (p.1, τ * p.2) (1, 0) +
        J p.1 (f (p.1, τ * p.2)) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f (p.1, τ * p.2) (0, 1)) = 0)
    (hend : ∀ U ∈ 𝓝 x₀, ∃ R, MapsTo (fun p => f (p.1, τ * p.2)) (halfStrip R) U) :
    ConvergesExponentially 𝓘(ℝ, E) (fun p => f (p.1, τ * p.2)) x₀ := by
  obtain ⟨hG, hG', hGt⟩ := And.intro hs₀.contDiffOn (And.intro hs₀.contDiffOn_symm
    hs₀.target_subset)
  obtain ⟨h0, hG0⟩ := And.intro hs₀.mem hs₀.apply_zero
  have heq : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R₀, f (p.1, τ * p.2) ∈ coordsSource x₀ G →
      dirDeriv (1, 0) (mapCoords f x₀ G) (p.1, τ * p.2) +
        changeCoords (coefficients J x₀) G (p.1, mapCoords f x₀ G (p.1, τ * p.2))
          (dirDeriv (0, 1) (mapCoords f x₀ G) (p.1, τ * p.2)) = 0 := fun p hp hpD =>
    coords_equation hG hG' (K := J p.1) ((hfs p hp).mdifferentiableAt (by simp)) (hfeq p hp) hpD
  -- small neighbourhoods of the point in the coordinates
  have hU : ∀ η > 0, ∃ R, 0 ≤ R ∧ R₀ ≤ R ∧ ∀ p ∈ halfStrip R,
      f (p.1, τ * p.2) ∈ coordsSource x₀ G ∧
      mapCoords f x₀ G (p.1, τ * p.2) ∈ Metric.ball 0 η := by
    intro η hη
    have hnhds : (extChartAt 𝓘(ℝ, E) x₀).source ∩ extChartAt 𝓘(ℝ, E) x₀ ⁻¹'
        (G.target ∩ G.symm ⁻¹' Metric.ball 0 η) ∈ 𝓝 x₀ := by
      refine inter_mem (extChartAt_source_mem_nhds x₀)
        ((continuousAt_extChartAt x₀).preimage_mem_nhds ?_)
      refine (G.isOpen_inter_preimage_symm Metric.isOpen_ball).mem_nhds ⟨hG0 ▸ G.map_source h0, ?_⟩
      rw [mem_preimage, ← hG0, G.left_inv h0]
      exact Metric.mem_ball_self hη
    obtain ⟨R, hR⟩ := hend _ hnhds
    refine ⟨max R (max R₀ 0), le_max_of_le_right (le_max_right _ _),
      le_max_of_le_right (le_max_left _ _), fun p hp => ?_⟩
    have h := hR (show p ∈ halfStrip R from ⟨hp.1, le_trans (le_max_left R _) hp.2⟩)
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (G.open_source.mem_nhds h0)
  obtain ⟨R, hR0, hRR₀, hR⟩ := hU r hr
  set aff : ℝ × ℝ → ℝ × ℝ := fun p => (0 + 1 * p.1, 0 + τ * p.2) with haffdef
  have haffp : ∀ p : ℝ × ℝ, aff p = (p.1, τ * p.2) := fun p => by simp [haffdef]
  set g : ℝ × ℝ → E := fun p => mapCoords f x₀ G (aff p) with hg
  have hgp : ∀ p, g p = mapCoords f x₀ G (p.1, τ * p.2) := fun p => by rw [hg]; simp only [haffp]
  have hgc : ContinuousOn g (halfStrip R) := by
    refine (continuousOn_mapCoords (f := fun p => f (p.1, τ * p.2)) (x₀ := x₀) (G := G)
      (hf.mono (prod_mono Subset.rfl (Ici_subset_Ici.2 hRR₀))) fun p hp => (hR p hp).1).congr
      fun p _ => hgp p
  have hgm : MapsTo g (halfStrip R) G.source := fun p hp => by
    rw [hgp]; exact (mapCoords_mem_and_eq (hR p hp).1).1
  set A : ℝ × E → E →L[ℝ] E := fun p => τ • changeCoords (coefficients J x₀) G p with hA
  obtain ⟨hAs, hAsq⟩ := contDiffOn_and_sq_changeCoords_coefficients hJ hGt hG hG'
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioi R ⊆ halfStrip R :=
    prod_mono Ioo_subset_Icc_self Ioi_subset_Ici_self
  have hsub₀ : Ioo (0 : ℝ) 1 ×ˢ Ioi R ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioi R₀ :=
    prod_mono Subset.rfl (Ioi_subset_Ioi hRR₀)
  have hgd : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R, ContDiffAt ℝ ∞ (mapCoords f x₀ G) (aff p) :=
    fun p hp => by
      rw [haffp]; exact contDiffAt_mapCoords hG' (hfs p (hsub₀ hp)) (hR p (hsub hp)).1
  have hgeq : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R,
      dirDeriv (1, 0) g p + A (p.1, g p) (dirDeriv (0, 1) g p) = 0 := by
    intro p hp
    have h := equation_comp_affine
      (A := fun x : (ℝ × ℝ) × E => changeCoords (coefficients J x₀) G (x.1.1, x.2))
      (c := 0) (t₀ := 0) (ε := 1) (τ := τ) hτ (z := p) ((hgd p hp).differentiableAt (by simp))
      (by simpa using heq p (hsub₀ hp) (hR p (hsub hp)).1)
    rw [one_mul] at h
    simpa [hA, hg, haffdef] using h
  have hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ G.source, ∀ v, A (s, z) (A (s, z) v) = -v := by
    intro s hs z hz v
    simp only [hA, smul_apply, map_smul, smul_smul, hτ, one_smul]
    exact hAsq s hs z hz v
  have hτ0 : τ ≠ 0 := left_ne_zero_of_mul_eq_one hτ
  have hinj : ∀ {T : Set X} {P : E →L[ℝ] W}, IsStraightening J x₀ T P G →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, P v = 0 → P (A (s, 0) v) = 0 → v = 0 := by
    intro T P hS s hs v h1 h2
    obtain ⟨b, hb⟩ := hS.injective_bound
    have h3 : P (changeCoords (coefficients J x₀) G (s, 0) v) = 0 := by simpa [hA, hτ0] using h2
    exact norm_le_zero_iff.1 (by simpa [h1, h3] using hb s hs 0 h0 v)
  have hb₀ : ∀ t, R ≤ t → P₀ (g (0, t)) = 0 := fun t ht => by
    rw [hgp]
    exact apply_mapCoords_eq_zero hs₀.mem_iff (hR (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht⟩).1
      (hedge₀ t (hRR₀.trans ht))
  have hb₁ : ∀ t, R ≤ t → P₁ (g (1, t)) = 0 := fun t ht => by
    rw [hgp]
    exact apply_mapCoords_eq_zero hs₁.mem_iff (hR (1, t) ⟨⟨zero_le_one, le_rfl⟩, ht⟩).1
      (hedge₁ t (hRR₀.trans ht))
  have hend' : IsEndSolution P₀ G.source A R g :=
    { isOpen_range := G.open_source
      zero_mem := h0
      contDiffOn_coeff := hAs.const_smul τ
      sq_apply := fun x hx => hsq x.1 hx.1 x.2 hx.2
      injective := hinj hs₀
      continuousOn := hgc
      contDiffOn := fun p hp =>
        ((hgd p hp).comp p (show ContDiffAt ℝ ∞ aff p by fun_prop)).contDiffWithinAt
      equation := hgeq
      boundary := hb₀
      tendsto := fun η hη => by
        obtain ⟨R₁, -, -, hR₁⟩ := hU η hη
        exact ⟨R₁, fun p hp => by rw [hgp]; exact (mem_ball_zero_iff.1 (hR₁ p hp).2).le⟩ }
  obtain ⟨R', hRR', hbd⟩ := hend'.exists_hasBoundedDerivs (hinj hs₁) hb₁
  have hsubR : halfStrip R' ⊆ halfStrip R := prod_mono Subset.rfl (Ici_subset_Ici.2 hRR')
  have hsubI : Ioo (0 : ℝ) 1 ×ˢ Ioi R' ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioi R :=
    prod_mono Subset.rfl (Ioi_subset_Ioi hRR')
  refine convergesExponentially_of_hasBoundedDerivs (g := g) (A := A) (R := R') hG hG0 hrs
    (L₀ := P₀.ker) (L₁ := P₁.ker) hd (Ω := τ • Ω)
    (fun v w => ?_) (fun v hv w hw => ?_) (fun v hv w hw => ?_) hk (hR0.trans hRR') ?_ ?_ ?_ hbd
    (fun t ht => hb₀ t (hRR'.trans ht)) (fun t ht => hb₁ t (hRR'.trans ht))
    (fun p hp => hgeq p (hsubI hp))
    (fun p hp => hsq _ (Ioo_subset_Icc_self hp.1) _ (hgm (hsub (hsubI hp)))) fun p hp v => ?_
  · simp [hΩ v w]
  · simp [hΩ₀ v w hv hw]
  · simp [hΩ₁ v w hv hw]
  · exact fun p hp => (hR p (hsubR hp)).1.1
  · intro p hp
    rw [hgp, (mapCoords_mem_and_eq (hR p (hsubR hp)).1).2]
  · intro p hp
    rw [hgp]
    exact Metric.ball_subset_closedBall (hR p (hsubR hp)).2
  · simpa [hA, ← mul_assoc, hτ] using
      htame _ (Ioo_subset_Icc_self hp.1) _ (hgm (hsub (hsubI hp))) v

end MapChart

end FloerAnalysis
