/-
The multiplicity of a class of Whitney disks as a winding, and its constancy on the regions.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Canon.Lemmas.FloerAnalysis.CLS.Juxtaposition
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.TRI.PencilWinding

/-!
# The multiplicity of a class as a function of the point

The multiplicity of a class at a point off the curves is the winding of a section of the lines
of the divisor of the point along any representative.  The pencil of the divisors of the points
near a point shows that it is locally constant off the curves, and so constant on the connected
components of their complement.

## Main results

* `FloerAnalysis.CLS.hasClassMultiplicity_iff_exists_hasWinding`,
  `FloerAnalysis.CLS.hasClassMultiplicity_iff_hasWindingAt`: multiplicity and winding.
* `FloerAnalysis.CLS.eventually_hasClassMultiplicity`: local constancy.
* `FloerAnalysis.CLS.hasClassMultiplicity_of_mem_connectedComponentIn`: constancy on components.
-/

open Set Filter Metric
open HeegaardFloer HeegaardFloer.DivisorLift HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.CLS

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {a b : Fin d → Set S} {x y : SymmetricProductSpace S d}

/-- The multiplicity of the class of a Whitney disk at a point off the curves is `n` exactly when
a section of the lines of the divisor of the point along the disk winds `n` times. -/
theorem hasClassMultiplicity_iff_exists_hasWinding {w : S} (hwa : ∀ k, w ∉ a k)
    (hwb : ∀ k, w ∉ b k) {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus a) (torus b) x y u) {n : ℤ} :
    HasClassMultiplicity SymmetricProductSpace.mk a b w
        (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus a) (torus b) x y) n ↔
      ∃ G : ℂ → Fin (d + 1) → ℂ, ContinuousOn G (closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, SymmetricProductSpace.mk p = diskExtension u z →
          ∃ c : ℂ, c ≠ 0 ∧ G z = c • coordVec w p) ∧
        HasWinding (fun z => G z 0) n := by
  have forward : ∀ {m : ℤ}, HasClassMultiplicity SymmetricProductSpace.mk a b w
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus a) (torus b) x y) m →
      ∃ G : ℂ → Fin (d + 1) → ℂ, ContinuousOn G (closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, SymmetricProductSpace.mk p = diskExtension u z →
          ∃ c : ℂ, c ≠ 0 ∧ G z = c • coordVec w p) ∧
        HasWinding (fun z => G z 0) m := by
    rintro m ⟨v, hv, he, hm⟩
    exact ClassMultiplicity.exists_section_hasWinding SymmetricProductSpace.isQuotientMap_mk
      SymmetricProductSpace.mk_eq_mk_iff hwa hwb ((WhitneyClass.mk_eq_mk_iff ⟨v, hv⟩ ⟨u, hu⟩).1 he) hm
  refine ⟨forward, ?_⟩
  rintro ⟨G, hG, hGl, hn⟩
  obtain ⟨m, hm⟩ := exists_hasClassMultiplicity hwa hwb
    (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus a) (torus b) x y)
  obtain ⟨G', hG', hGl', hm'⟩ := forward hm
  rwa [hasWinding_section_unique SymmetricProductSpace.mk_surjective hG hG' hGl hGl' hn hm']

/-- The multiplicity of the class of a disk at a point off the curves is its winding there. -/
theorem hasClassMultiplicity_iff_hasWindingAt {w : S} (hwa : ∀ k, w ∉ a k)
    (hwb : ∀ k, w ∉ b k) {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus a) (torus b) x y u) {n : ℤ} :
    HasClassMultiplicity SymmetricProductSpace.mk a b w
        (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus a) (torus b) x y) n ↔ HasWindingAt w u n :=
  hasClassMultiplicity_iff_exists_hasWinding hwa hwb hu

omit [RiemannSurface S] [Nonempty S] in
/-- The point of a parameter of the pencil at `p` depends continuously on it. -/
theorem continuous_pencilPoint (p : S) : Continuous (pencilPoint p) := by
  have h : Continuous fun κ : ℂ => chartAt ℂ p p + pencilCoord p κ := by
    have hne : ∀ κ : ℂ, 1 + ‖κ‖ ≠ 0 := fun κ => by positivity
    have hq : Continuous fun κ : ℂ => radius p / (1 + ‖κ‖) :=
      continuous_const.div (by fun_prop) hne
    exact continuous_const.add (continuous_id.mul (Complex.continuous_ofReal.comp hq))
  exact (chartAt ℂ p).continuousOn_symm.comp_continuous h (pencilCoord_add_mem p)

omit [RiemannSurface S] [Nonempty S] in
/-- Every point near `p` is the point of a small parameter of the pencil at `p`. -/
theorem eventually_exists_pencilPoint (p : S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 p, ∃ κ : ℂ, ‖κ‖ < ε ∧ pencilPoint p κ = s := by
  have hc : ContinuousAt (pointPair p) p :=
    (continuousOn_pointPair p).continuousAt
      ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))
  have hr : ((radius p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (radius_pos p).ne'
  have hne : ∀ᶠ s in 𝓝 p, (pointPair p s).2 ≠ 0 :=
    (continuous_snd.continuousAt.comp hc).eventually_ne (by simpa [pointPair_self] using hr)
  have hq : ContinuousAt (fun s => (pointPair p s).1 / (pointPair p s).2) p :=
    (continuous_fst.continuousAt.comp hc).div (continuous_snd.continuousAt.comp hc)
      (by simpa [pointPair_self] using hr)
  have hsmall : ∀ᶠ s in 𝓝 p, ‖(pointPair p s).1 / (pointPair p s).2‖ < ε :=
    hq.norm.eventually_lt continuousAt_const (by simpa [pointPair_self] using hε)
  filter_upwards [hne, hsmall] with s hs hlt
  refine ⟨_, hlt, ((pencilForm_eq_zero_iff p _).1 ?_).symm⟩
  rw [pencilForm]
  field_simp
  ring

/-- The multiplicity of a class is locally constant off two families of closed curves. -/
theorem eventually_hasClassMultiplicity (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    {p : S} (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    {φ : WhitneyClass (torus a) (torus b) x y} {n : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a b p φ n) :
    ∀ᶠ s in 𝓝 p, HasClassMultiplicity SymmetricProductSpace.mk a b s φ n := by
  obtain ⟨u, hu, rfl, hun⟩ := hn
  set U := (⋃ k, a k ∪ b k)ᶜ with hU
  have hUo : IsOpen U := (isClosed_iUnion_of_finite fun k => (ha k).union (hb k)).isOpen_compl
  have hp0 : pencilPoint p 0 = p :=
    ((pencilForm_eq_zero_iff p 0).1 (by simp [pencilForm, pointPair_self])).symm
  have hpU : pencilPoint p 0 ∈ U := by
    rw [hp0]
    simp [hU, hpa, hpb]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((continuous_pencilPoint p).continuousAt.eventually_mem (hUo.mem_nhds hpU))
  filter_upwards [eventually_exists_pencilPoint p hε] with s ⟨κ, hκ, hκs⟩
  subst hκs
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, pencilPoint p (t * κ) ∈ U := fun t ht => hball (by
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg κ) ht.2).trans_lt hκ)
  have hκU : ∀ k, pencilPoint p κ ∉ a k ∧ pencilPoint p κ ∉ b k := fun k => by
    have := hmem 1 (right_mem_Icc.2 zero_le_one)
    simp only [Complex.ofReal_one, one_mul, hU, mem_compl_iff, mem_iUnion, mem_union, not_exists,
      not_or] at this
    exact this k
  obtain ⟨m, v, hv, he, hm⟩ := exists_hasClassMultiplicity (fun k => (hκU k).1)
    (fun k => (hκU k).2) (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus a) (torus b) x y)
  obtain ⟨G, hG, hGl, hwind⟩ := ClassMultiplicity.exists_section_hasWinding
    SymmetricProductSpace.isQuotientMap_mk SymmetricProductSpace.mk_eq_mk_iff hpa hpb
    ((WhitneyClass.mk_eq_mk_iff ⟨u, hu⟩ ⟨v, hv⟩).1 he.symm) hun
  -- the forms of the segment of parameters have no zero along the boundary
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 →
      pencilEval ((t : ℂ) * κ) (G z) ≠ 0 := by
    intro t ht z hz h0
    have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    obtain ⟨P, hP⟩ := SymmetricProductSpace.mk_surjective (diskExtension v z)
    obtain ⟨c, hc, hGz⟩ := hGl z hzb P hP
    rw [hGz, pencilEval_smul_coordVec, mul_eq_zero, or_iff_right hc,
      Finset.prod_eq_zero_iff] at h0
    obtain ⟨k, -, hk⟩ := h0
    rw [pencilForm_eq_zero_iff] at hk
    have hoff : ∀ c : Fin d → Set S, (∀ j, pencilPoint p (t * κ) ∉ c j) →
        diskExtension v z ∈ torus c → False := by
      rintro c hc ⟨P', hP', hq'⟩
      obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff P' P).1 (hq'.trans hP.symm)
      exact hc (σ k) (hk ▸ hP' (σ k))
    have hU' := hmem t ht
    simp only [hU, mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or] at hU'
    rcases le_total 0 z.re with hre | hre
    · refine hoff a (fun j => (hU' j).1) ?_
      rw [diskExtension, dif_pos hzb]
      exact hv.2.2.1 _ hz hre
    · refine hoff b (fun j => (hU' j).2) ?_
      rw [diskExtension, dif_pos hzb]
      exact hv.2.2.2 _ hz hre
  have h0 : HasWinding (fun z => pencilEval (((0 : ℝ) : ℂ) * κ) (G z)) n := by
    refine hwind.congr fun z hz => ?_
    obtain ⟨P, hP⟩ := SymmetricProductSpace.mk_surjective (diskExtension v z)
    obtain ⟨c, -, hGz⟩ := hGl z (mem_closedBall_zero_iff.2 hz.le) P hP
    rw [hGz, Complex.ofReal_zero, zero_mul, pencilEval_smul_coordVec, Pi.smul_apply, smul_eq_mul,
      coordVec, tupleVec_zero]
    simp [pencilForm]
  have hcont : ContinuousOn (fun a : ℝ × ℂ => pencilEval ((a.1 : ℂ) * κ) (G a.2))
      (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) := by
    have hGs : ContinuousOn (fun a : ℝ × ℂ => G a.2) (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) :=
      hG.comp continuous_snd.continuousOn fun a ha => sphere_subset_closedBall ha.2
    refine continuousOn_finsetSum _ fun i _ => ContinuousOn.mul ?_
      ((continuous_apply i).comp_continuousOn hGs)
    exact ((Polynomial.continuous _).comp (by fun_prop)).continuousOn
  have h1 := MultiplicityUnique.hasWinding_of_homotopy
    (F := fun t z => pencilEval ((t : ℂ) * κ) (G z)) hcont hne h0
  have hmn : n = m := by
    refine h1.unique ?_
    simpa using hasWinding_pencilEval SymmetricProductSpace.isQuotientMap_mk
      SymmetricProductSpace.mk_eq_mk_iff hG hGl hm
  exact ⟨v, hv, he, hmn ▸ hm⟩

/-- The multiplicity of a class is constant on every component of the complement of two families
of closed curves. -/
theorem hasClassMultiplicity_of_mem_connectedComponentIn (ha : ∀ k, IsClosed (a k))
    (hb : ∀ k, IsClosed (b k)) {p s : S} (hp : p ∉ ⋃ k, a k ∪ b k)
    (hs : s ∈ connectedComponentIn (⋃ k, a k ∪ b k)ᶜ p)
    {φ : WhitneyClass (torus a) (torus b) x y} {n : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a b p φ n) :
    HasClassMultiplicity SymmetricProductSpace.mk a b s φ n := by
  set U := (⋃ k, a k ∪ b k)ᶜ with hU
  have hUo : IsOpen U := (isClosed_iUnion_of_finite fun k => (ha k).union (hb k)).isOpen_compl
  have hoff : ∀ z ∈ U, (∀ k, z ∉ a k) ∧ ∀ k, z ∉ b k := by
    intro z hz
    simp only [hU, mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or] at hz
    exact ⟨fun k => (hz k).1, fun k => (hz k).2⟩
  set P := fun z => HasClassMultiplicity SymmetricProductSpace.mk a b z φ n
  have h1 : IsOpen {z ∈ U | P z} := isOpen_iff_mem_nhds.2 fun z hz => by
    filter_upwards [hUo.mem_nhds hz.1,
      eventually_hasClassMultiplicity ha hb (hoff z hz.1).1 (hoff z hz.1).2 hz.2] with y hy hy'
      using ⟨hy, hy'⟩
  have h2 : IsOpen {z ∈ U | ¬ P z} := isOpen_iff_mem_nhds.2 fun z hz => by
    obtain ⟨m, hm⟩ := exists_hasClassMultiplicity (hoff z hz.1).1 (hoff z hz.1).2 φ
    filter_upwards [hUo.mem_nhds hz.1,
      eventually_hasClassMultiplicity ha hb (hoff z hz.1).1 (hoff z hz.1).2 hm] with y hy hy'
    refine ⟨hy, fun h => hz.2 ?_⟩
    have := DiagramClasses.hasClassMultiplicity_unique (hoff y hy).1 (hoff y hy).2 h hy'
    subst this
    exact hm
  have hsub : connectedComponentIn U p ⊆ {z ∈ U | P z} := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union h1 h2
      (disjoint_left.2 fun z hz hz' => hz'.2 hz.2) (fun z hz => ?_)
      ⟨p, mem_connectedComponentIn hp, hp, hn⟩
    by_cases h : P z
    · exact Or.inl ⟨connectedComponentIn_subset _ _ hz, h⟩
    · exact Or.inr ⟨connectedComponentIn_subset _ _ hz, h⟩
  exact (hsub hs).2

end FloerAnalysis.CLS
