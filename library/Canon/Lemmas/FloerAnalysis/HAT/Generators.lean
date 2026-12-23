/-
Two crossing families of closed curves give finitely many generators.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.SymmetricProduct.Basic

/-!
# The generators of a diagram are finite in number

At a common point of two closed curves with independent velocities the pairs of parameters with
equal images are isolated, by the derivative of the difference of the curves in a chart.  So two
families of compact curves that cross in this sense have finitely many common points, and their
tori in the symmetric product meet in finitely many points.

## Main results

* `FloerAnalysis.finite_crossings`: finitely many pairs of parameters with equal images.
* `FloerAnalysis.finite_curves_inter`: finitely many points common to the two families.
* `FloerAnalysis.finite_generators`: finitely many points of `T_α ∩ T_β`.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ComplexConjugate

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S}

/-- Crossing parameters are isolated among the pairs of parameters with equal images. -/
theorem eventually_ne_of_crosses (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {i j : Fin d} {s t : Circle} (h : a i s = b j t) :
    ∀ᶠ z : Circle × Circle in 𝓝 (s, t), z ≠ (s, t) → a i z.1 ≠ b j z.2 := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
  set p := a i (Circle.exp θ) with hp
  have hA := hasDerivAt_velocity (ha.contMDiff i) θ
  have hB : HasDerivAt (fun u : ℝ => chartAt ℂ p (b j (Circle.exp u)))
      (velocity (b j) (Circle.exp φ)) φ := by
    rw [h]
    exact hasDerivAt_velocity (hb.contMDiff j) φ
  set A := velocity (a i) (Circle.exp θ)
  set B := velocity (b j) (Circle.exp φ)
  set L : ℝ × ℝ →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight A - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight B
    with hL
  have hF : HasFDerivAt
      (fun z : ℝ × ℝ => chartAt ℂ p (a i (Circle.exp z.1)) - chartAt ℂ p (b j (Circle.exp z.2)))
      L (θ, φ) := by
    have h₁ := hA.hasFDerivAt.comp (f := Prod.fst) (θ, φ) (hasFDerivAt_fst (𝕜 := ℝ))
    have h₂ := hB.hasFDerivAt.comp (f := Prod.snd) (θ, φ) (hasFDerivAt_snd (𝕜 := ℝ))
    refine (h₁.sub h₂).congr_fderiv ?_
    ext <;> simp [hL]
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ huv
    have huv' : (u : ℂ) * A = (v : ℂ) * B := by
      simpa [hL, sub_eq_zero, Complex.real_smul] using huv
    have hne := hab i j _ _ h
    have him : ∀ z : ℂ, (conj z * z).im = 0 := fun z => by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im]
    have h₁ : (u * (conj A * B).im : ℝ) = 0 := by
      have := congrArg (fun z : ℂ => (conj z * B).im) huv'
      simp only [map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul, him,
        mul_zero] at this
      exact this
    have h₂ : (v * (conj A * B).im : ℝ) = 0 := by
      have := congrArg (fun z : ℂ => (conj A * z).im) huv'.symm
      rw [mul_left_comm, mul_left_comm (conj A)] at this
      simpa [Complex.im_ofReal_mul, him] using this
    exact Prod.ext ((mul_eq_zero.1 h₁).resolve_right hne) ((mul_eq_zero.1 h₂).resolve_right hne)
  obtain ⟨C, -, hC⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  have hev := hF.eventually_ne (c := (0 : ℂ)) ⟨C, hC⟩
  rw [eventually_nhdsWithin_iff] at hev
  have hmap : (𝓝 (θ, φ)).map (Prod.map Circle.exp Circle.exp) =
      𝓝 (Circle.exp θ, Circle.exp φ) := by
    have ho : IsOpenMap Circle.exp := Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
    exact (ho.prodMap ho).map_nhds_eq
      ((Circle.exp.continuous.prodMap Circle.exp.continuous).continuousAt)
  rw [← hmap, eventually_map]
  filter_upwards [hev] with z hz hne heq
  refine hz (fun hz' => hne (by rw [mem_singleton_iff.1 hz']; rfl)) ?_
  rw [sub_eq_zero]
  exact congrArg (chartAt ℂ p) heq

/-- Two crossing curves have finitely many pairs of parameters with equal images. -/
theorem finite_crossings (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (i j : Fin d) : {z : Circle × Circle | a i z.1 = b j z.2}.Finite := by
  have hc : IsCompact {z : Circle × Circle | a i z.1 = b j z.2} :=
    (isClosed_eq ((ha.continuous i).comp continuous_fst)
      ((hb.continuous j).comp continuous_snd)).isCompact
  obtain ⟨T, -, hT⟩ := hc.elim_nhds_subcover
    (fun w => {z | z ≠ w → a i z.1 ≠ b j z.2}) fun w hw => eventually_ne_of_crosses ha hb hab hw
  refine T.finite_toSet.subset fun z hz => ?_
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hT hz)
  by_contra hzT
  exact hzw (fun h => hzT (h ▸ hw)) hz

/-- Two crossing families of closed curves have finitely many common points. -/
theorem finite_curves_inter (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b) :
    ((⋃ i, range (a i)) ∩ ⋃ j, range (b j)).Finite := by
  refine (finite_iUnion fun ij : Fin d × Fin d =>
    (finite_crossings ha hb hab ij.1 ij.2).image fun z => a ij.1 z.1).subset ?_
  rintro _ ⟨hxa, hxb⟩
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hxa
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 hxb
  exact mem_iUnion.2 ⟨(i, j), (s, t), ht.symm, rfl⟩

/-- The tori of two crossing families of closed curves meet in finitely many points. -/
theorem finite_generators [Nonempty S] (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) :
    (torus (fun k => range (a k)) ∩ torus fun k => range (b k)).Finite := by
  refine ((Finite.pi' fun _ : Fin d => finite_curves_inter ha hb hab).image
    SymmetricProductSpace.mk).subset ?_
  rintro _ ⟨⟨p, hp, rfl⟩, p', hp', he⟩
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p p').1 he.symm
  refine ⟨p, fun k => ⟨mem_iUnion.2 ⟨k, hp k⟩, mem_iUnion.2 ⟨σ.symm k, ?_⟩⟩, rfl⟩
  simpa using hp' (σ.symm k)

end FloerAnalysis
