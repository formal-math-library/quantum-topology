/-
The chart of the zone of a stabilised symmetric product: old points, one point of a coordinate
disc and one point of the torus.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.TorusTangent
import Canon.Lemmas.FloerAnalysis.Stab.SplitPath
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram
import Canon.Lemmas.FloerAnalysis.Stab.SplitTorus
import Canon.Lemmas.FloerAnalysis.Stab.TransportedMetric

/-!
# The chart of the zone

Let `f` carry an open piece of `S` onto one of `S'`, `W` be an open set off its image, `φ` a
coordinate of `S`, `U` an open set off the domain of `φ`, and `τ` carry an open piece of the torus
into `S'`.  A tuple of points of `U`, a value `ζ` of the coordinate and a point `y` of the torus
give the tuple of their images in `S'`; this is a biholomorphism onto an open set.

## Main definitions and results

* `FloerAnalysis.Stab.zoneChart`: the chart; `FloerAnalysis.Stab.mem_zoneChart_source`: its
  domain; `FloerAnalysis.Stab.points_zoneChart`: its values.
* `FloerAnalysis.Stab.contMDiffOn_zoneChart`, `FloerAnalysis.Stab.contMDiffOn_zoneChart_symm`.
* `FloerAnalysis.Stab.zoneDeriv_apply`, `FloerAnalysis.Stab.mkDeriv_zoneChart`: its derivative.
-/

open Topology Set SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

/-- The model of `Sym^d × (ℂ × torus)`. -/
abbrev zoneModel (d : ℕ) :
    ModelWithCorners ℝ ((Fin d → ℂ) × (ℂ × ℂ)) (ModelProd (Fin d → ℂ) (ModelProd ℂ ℂ)) :=
  (𝓘(ℝ, Fin d → ℂ)).prod ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] [Nonempty S] [Nonempty S']
  {d : ℕ} (f : OpenPartialHomeomorph S S') {W : Set S'} (hW : IsOpen W)
  (hd : Disjoint f.target W) (φ : OpenPartialHomeomorph S ℂ) {U : Set S} (hU : IsOpen U)
  (hUφ : Disjoint (OpenPartialHomeomorph.ofSet U hU).target φ.source)
  (τ : OpenPartialHomeomorph AngleTorus S')

/-- The two coordinates of the zone as points of the surfaces. -/
def zoneCoordinates : OpenPartialHomeomorph (SymmetricProductSpace S d × (ℂ × AngleTorus))
    ((SymmetricProductSpace S d × S) × S') :=
  ((OpenPartialHomeomorph.refl (SymmetricProductSpace S d)).prod (φ.symm.prod τ)).transHomeomorph
    (Homeomorph.prodAssoc (SymmetricProductSpace S d) S S').symm

/-- **The chart of the zone**: old points, a value of the coordinate and a point of the torus give
the tuple of their images. -/
def zoneChart : OpenPartialHomeomorph (SymmetricProductSpace S d × (ℂ × AngleTorus))
    (SymmetricProductSpace S' (d + 1 + 1)) :=
  ((zoneCoordinates φ τ).trans
      ((splitChart (d := d) (OpenPartialHomeomorph.ofSet U hU) φ.open_source hUφ).prod
        (OpenPartialHomeomorph.refl S'))).trans (splitChart (d := d + 1) f hW hd)

/-- The value of the chart. -/
theorem zoneChart_apply (q : SymmetricProductSpace S d × (ℂ × AngleTorus)) :
    zoneChart f hW hd φ hU hUφ τ q = splitChart f hW hd
      (splitChart (OpenPartialHomeomorph.ofSet U hU) φ.open_source hUφ (q.1, φ.symm q.2.1),
        τ q.2.2) :=
  rfl

/-- The points of a value of the chart. -/
theorem points_zoneChart (q : SymmetricProductSpace S d × (ℂ × AngleTorus)) :
    points (zoneChart f hW hd φ hU hUφ τ q) =
      τ q.2.2 ::ₘ f (φ.symm q.2.1) ::ₘ (points q.1).map f := by
  rw [zoneChart_apply, coe_splitChart, points_gluePoint, coe_splitChart, points_gluePoint]
  simp [OpenPartialHomeomorph.ofSet_apply]

/-- The domain of the chart. -/
theorem mem_zoneChart_source {q : SymmetricProductSpace S d × (ℂ × AngleTorus)} :
    q ∈ (zoneChart f hW hd φ hU hUφ τ).source ↔
      (∀ a ∈ points q.1, a ∈ U ∧ a ∈ f.source) ∧ q.2.1 ∈ φ.target ∧
        φ.symm q.2.1 ∈ f.source ∧ q.2.2 ∈ τ.source ∧ τ q.2.2 ∈ W := by
  set z := splitChart (d := d) (OpenPartialHomeomorph.ofSet U hU) φ.open_source hUφ
    (q.1, φ.symm q.2.1) with hz
  have hpts : points z = φ.symm q.2.1 ::ₘ points q.1 := by
    rw [hz, coe_splitChart, points_gluePoint]
    simp [OpenPartialHomeomorph.ofSet_apply]
  have h : q ∈ (zoneChart f hW hd φ hU hUφ τ).source ↔
      ((q.2.1 ∈ φ.target ∧ q.2.2 ∈ τ.source) ∧
        (q.1, φ.symm q.2.1) ∈
          (splitChart (d := d) (OpenPartialHomeomorph.ofSet U hU) φ.open_source hUφ).source) ∧
        (z, τ q.2.2) ∈ (splitChart (d := d + 1) f hW hd).source := by
    simp [zoneChart, zoneCoordinates, z, Homeomorph.prodAssoc]
  rw [h, mem_splitChart_source, mem_splitChart_source, hpts]
  simp only [OpenPartialHomeomorph.ofSet_source, Multiset.forall_mem_cons]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, -⟩, ⟨h4, h5⟩, h6⟩
    exact ⟨fun a ha => ⟨h3 a ha, h5 a ha⟩, h1, h4, h2, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨h2, h4⟩, fun a ha => (h1 a ha).1, φ.map_target h2⟩,
      ⟨h3, fun a ha => (h1 a ha).2⟩, h5⟩

variable [ChartedSpace ℂ S] [RiemannSurface S] [ChartedSpace ℂ S'] [RiemannSurface S']
  (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source) (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)
  (hφ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω φ φ.source) (hφ' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω φ.symm φ.target)
  (hτ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω τ τ.source) (hτ' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω τ.symm τ.target)

omit [Nonempty S] [RiemannSurface S] in
/-- The identity of an open set is holomorphic. -/
theorem contMDiffOn_ofSet : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (OpenPartialHomeomorph.ofSet U hU)
      (OpenPartialHomeomorph.ofSet U hU).source ∧
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (OpenPartialHomeomorph.ofSet U hU).symm
      (OpenPartialHomeomorph.ofSet U hU).target :=
  ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn⟩

omit [RiemannSurface S'] [Nonempty S'] in
include hφ' hτ in
/-- The coordinates are smooth. -/
theorem contMDiffOn_zoneCoordinates :
    ContMDiffOn (zoneModel d) (((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ)) ∞
      (fun q : SymmetricProductSpace S d × (ℂ × AngleTorus) =>
        ((q.1, φ.symm q.2.1), τ q.2.2))
      {q | q.2.1 ∈ φ.target ∧ q.2.2 ∈ τ.source} :=
  (contMDiff_fst.contMDiffOn.prodMk ((contMDiffOn_real hφ').comp
    (contMDiff_fst.comp contMDiff_snd).contMDiffOn fun _ hq => hq.1)).prodMk
    ((contMDiffOn_real hτ).comp (contMDiff_snd.comp contMDiff_snd).contMDiffOn fun _ hq => hq.2)

include hf hf' hφ' hτ in
/-- The chart is smooth. -/
theorem contMDiffOn_zoneChart :
    ContMDiffOn (zoneModel d) 𝓘(ℝ, Fin (d + 1 + 1) → ℂ) ∞
      (zoneChart (d := d) f hW hd φ hU hUφ τ) (zoneChart (d := d) f hW hd φ hU hUφ τ).source := by
  set Z₁ := splitChart (d := d) (OpenPartialHomeomorph.ofSet U hU) φ.open_source hUφ
  have hmem := fun q (hq : q ∈ (zoneChart (d := d) f hW hd φ hU hUφ τ).source) =>
    (mem_zoneChart_source f hW hd φ hU hUφ τ).1 hq
  have h0 : ContMDiffOn (zoneModel d) (((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ)) ∞
      (fun q : SymmetricProductSpace S d × (ℂ × AngleTorus) => ((q.1, φ.symm q.2.1), τ q.2.2))
      (zoneChart (d := d) f hW hd φ hU hUφ τ).source :=
    (contMDiffOn_zoneCoordinates φ τ hφ' hτ).mono fun q hq => ⟨(hmem q hq).2.1, (hmem q hq).2.2.2.1⟩
  have h1 := ((contMDiffOn_splitChart _ φ.open_source hUφ (contMDiffOn_ofSet hU).1
    (contMDiffOn_ofSet hU).2).prodMap (contMDiffOn_id (I := 𝓘(ℝ, ℂ)) (M := S') (s := univ))).comp
    h0 fun q hq => ⟨(mem_splitChart_source _ φ.open_source hUφ).2
      ⟨fun a ha => ((hmem q hq).1 a ha).1, φ.map_target (hmem q hq).2.1⟩, mem_univ _⟩
  exact ((contMDiffOn_splitChart f hW hd hf hf').comp h1 fun q hq => hq.2).congr fun q _ => rfl

include hf hf' hφ hτ' in
/-- The inverse of the chart is smooth. -/
theorem contMDiffOn_zoneChart_symm :
    ContMDiffOn 𝓘(ℝ, Fin (d + 1 + 1) → ℂ) (zoneModel d) ∞
      (zoneChart (d := d) f hW hd φ hU hUφ τ).symm
      (zoneChart (d := d) f hW hd φ hU hUφ τ).target := by
  set Z := zoneChart (d := d) f hW hd φ hU hUφ τ
  have hmem : ∀ z ∈ Z.target, z ∈ (splitChart (d := d + 1) f hW hd).target ∧
      ((splitChart (d := d + 1) f hW hd).symm z).1 ∈
        (splitChart (d := d) (OpenPartialHomeomorph.ofSet U hU) φ.open_source hUφ).target ∧
      ((splitChart (d := d) (OpenPartialHomeomorph.ofSet U hU) φ.open_source hUφ).symm
        ((splitChart (d := d + 1) f hW hd).symm z).1).2 ∈ φ.source ∧
      ((splitChart (d := d + 1) f hW hd).symm z).2 ∈ τ.target := by
    intro z hz
    simp only [Z, zoneChart, zoneCoordinates] at hz
    simp at hz
    exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2⟩
  have h1 : ContMDiffOn 𝓘(ℝ, Fin (d + 1 + 1) → ℂ) ((𝓘(ℝ, Fin (d + 1) → ℂ)).prod 𝓘(ℝ, ℂ)) ∞
      (splitChart (d := d + 1) f hW hd).symm Z.target :=
    (contMDiffOn_splitChart_symm f hW hd hf hf').mono fun z hz => (hmem z hz).1
  have h2 := (contMDiffOn_splitChart_symm _ φ.open_source hUφ (contMDiffOn_ofSet hU).1
    (contMDiffOn_ofSet hU).2).comp (contMDiff_fst.comp_contMDiffOn h1) fun z hz => (hmem z hz).2.1
  exact ((contMDiff_fst.comp_contMDiffOn h2).prodMk
    (((contMDiffOn_real hφ).comp (contMDiff_snd.comp_contMDiffOn h2)
      fun z hz => (hmem z hz).2.2.1).prodMk
      ((contMDiffOn_real hτ').comp (contMDiff_snd.comp_contMDiffOn h1)
        fun z hz => (hmem z hz).2.2.2))).congr fun z _ => rfl

/-- The derivative of the chart, between the model spaces. -/
abbrev zoneDeriv (q : SymmetricProductSpace S d × (ℂ × AngleTorus)) :
    ((Fin d → ℂ) × (ℂ × ℂ)) →L[ℝ] (Fin (d + 1 + 1) → ℂ) :=
  mfderiv (zoneModel d) 𝓘(ℝ, Fin (d + 1 + 1) → ℂ) (zoneChart (d := d) f hW hd φ hU hUφ τ) q

include hf hf' hφ' hτ in
/-- **The derivative of the chart**: those of the two splittings after those of the
coordinates. -/
theorem zoneDeriv_apply {q : SymmetricProductSpace S d × (ℂ × AngleTorus)}
    (hq : q ∈ (zoneChart f hW hd φ hU hUφ τ).source) (v : Fin d → ℂ) (a b : ℂ) :
    zoneDeriv f hW hd φ hU hUφ τ q (v, (a, b)) =
      splitDeriv f hW hd
        (splitChart (OpenPartialHomeomorph.ofSet U hU) φ.open_source hUφ (q.1, φ.symm q.2.1),
          τ q.2.2)
        (splitDeriv (OpenPartialHomeomorph.ofSet U hU) φ.open_source hUφ (q.1, φ.symm q.2.1)
          (v, planeDeriv φ.symm q.2.1 a), planeDeriv τ q.2.2 b) := by
  obtain ⟨hUf, hζ, hfζ, hy, hyW⟩ := (mem_zoneChart_source f hW hd φ hU hUφ τ).1 hq
  let Z₁ := splitChart (d := d) (OpenPartialHomeomorph.ofSet U hU) φ.open_source hUφ
  let IP := (𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)
  have hp : (q.1, φ.symm q.2.1) ∈ Z₁.source := (mem_splitChart_source _ φ.open_source hUφ).2
    ⟨fun x hx => (hUf x hx).1, φ.map_target hζ⟩
  have dφ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm q.2.1 (planeDeriv φ.symm q.2.1) :=
    (((contMDiffOn_real hφ').mdifferentiableOn (by simp)).mdifferentiableAt
      (φ.open_target.mem_nhds hζ)).hasMFDerivAt
  have dτ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) τ q.2.2 (planeDeriv τ q.2.2) :=
    (((contMDiffOn_real hτ).mdifferentiableOn (by simp)).mdifferentiableAt
      (τ.open_source.mem_nhds hy)).hasMFDerivAt
  have dW : HasMFDerivAt (zoneModel d) ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
      (fun r : SymmetricProductSpace S d × (ℂ × AngleTorus) => r.2) q
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (ℂ × ℂ)) := hasMFDerivAt_snd q
  have d2 := HasMFDerivAt.comp q (dφ.comp q.2 (hasMFDerivAt_fst q.2)) dW
  have d3 := HasMFDerivAt.comp q (dτ.comp q.2 (hasMFDerivAt_snd q.2)) dW
  have d4 := (hasMFDerivAt_fst q).prodMk d2
  have hZ₁ : HasMFDerivAt IP 𝓘(ℝ, Fin (d + 1) → ℂ) Z₁ (q.1, φ.symm q.2.1)
      (splitDeriv (OpenPartialHomeomorph.ofSet U hU) φ.open_source hUφ (q.1, φ.symm q.2.1)) :=
    (((contMDiffOn_splitChart _ φ.open_source hUφ (contMDiffOn_ofSet hU).1
      (contMDiffOn_ofSet hU).2).mdifferentiableOn (by simp)).mdifferentiableAt
      (Z₁.open_source.mem_nhds hp)).hasMFDerivAt
  have d5 := (HasMFDerivAt.comp q hZ₁ d4).prodMk d3
  have hp2 : ((Z₁ (q.1, φ.symm q.2.1), τ q.2.2) :
      SymmetricProductSpace S (d + 1) × S') ∈ (splitChart f hW hd).source := hq.2
  have hZ₂ := (((contMDiffOn_splitChart f hW hd hf hf').mdifferentiableOn
    (by simp)).mdifferentiableAt ((splitChart f hW hd).open_source.mem_nhds hp2)).hasMFDerivAt
  have h := (HasMFDerivAt.comp q hZ₂ d5).mfderiv
  exact ContinuousLinearMap.ext_iff.1 h ((v, (a, b)) : (Fin d → ℂ) × (ℂ × ℂ))

include hf hf' hφ' hτ in
/-- The derivative of the chart commutes with `i`. -/
theorem zoneDeriv_smul_I {q : SymmetricProductSpace S d × (ℂ × AngleTorus)}
    (hq : q ∈ (zoneChart f hW hd φ hU hUφ τ).source) (u : (Fin d → ℂ) × (ℂ × ℂ)) :
    zoneDeriv f hW hd φ hU hUφ τ q (Complex.I • u) =
      Complex.I • zoneDeriv f hW hd φ hU hUφ τ q u := by
  obtain ⟨v, a, b⟩ := u
  obtain ⟨hUf, hζ, hfζ, hy, hyW⟩ := (mem_zoneChart_source f hW hd φ hU hUφ τ).1 hq
  have hp : (q.1, φ.symm q.2.1) ∈
      (splitChart (OpenPartialHomeomorph.ofSet U hU) φ.open_source hUφ).source :=
    (mem_splitChart_source _ φ.open_source hUφ).2
      ⟨fun x hx => (hUf x hx).1, φ.map_target hζ⟩
  have hφI : planeDeriv φ.symm q.2.1 (Complex.I * a) =
      Complex.I * planeDeriv φ.symm q.2.1 a := mfderiv_mul_I φ.symm hφ' hζ a
  have hτI : planeDeriv τ q.2.2 (Complex.I * b) = Complex.I * planeDeriv τ q.2.2 b :=
    mfderiv_mul_I τ hτ hy b
  show zoneDeriv f hW hd φ hU hUφ τ q (Complex.I • v, (Complex.I * a, Complex.I * b)) = _
  rw [zoneDeriv_apply f hW hd φ hU hUφ τ hf hf' hφ' hτ hq,
    zoneDeriv_apply f hW hd φ hU hUφ τ hf hf' hφ' hτ hq, hφI, hτI]
  have h1 := mfderiv_splitChart_smul_I _ φ.open_source hUφ (contMDiffOn_ofSet hU).1
    (contMDiffOn_ofSet hU).2 hp v (planeDeriv φ.symm q.2.1 a)
  refine Eq.trans ?_ (mfderiv_splitChart_smul_I f hW hd hf hf' hq.2 _ _)
  exact congrArg _ (Prod.ext h1 rfl)

include hf hf' hφ' hτ in
/-- At an ordered tuple the derivative of the chart is that of the quotient map. -/
theorem mkDeriv_zoneChart {r : Fin d → S} {ζ : ℂ} {y : AngleTorus}
    (hq : (SymmetricProductSpace.mk r, (ζ, y)) ∈ (zoneChart f hW hd φ hU hUφ τ).source)
    (v : Fin d → ℂ) (a b : ℂ) :
    mkDeriv (Fin.cons (τ y) (fun k => f ((Fin.cons (φ.symm ζ) r : Fin (d + 1) → S) k)))
        (Fin.cons (planeDeriv τ y b) (fun k =>
          planeDeriv f ((Fin.cons (φ.symm ζ) r : Fin (d + 1) → S) k)
            ((Fin.cons (planeDeriv φ.symm ζ a) v : Fin (d + 1) → ℂ) k))) =
      zoneDeriv f hW hd φ hU hUφ τ (SymmetricProductSpace.mk r, (ζ, y))
        (mkDeriv r v, (a, b)) := by
  obtain ⟨hUf, hζ, hfζ, hy, hyW⟩ := (mem_zoneChart_source f hW hd φ hU hUφ τ).1 hq
  have hp : (SymmetricProductSpace.mk r, φ.symm ζ) ∈
      (splitChart (OpenPartialHomeomorph.ofSet U hU) φ.open_source hUφ).source :=
    (mem_splitChart_source _ φ.open_source hUφ).2
      ⟨fun x hx => (hUf x hx).1, φ.map_target hζ⟩
  have hval : splitChart (OpenPartialHomeomorph.ofSet U hU) φ.open_source hUφ
      (SymmetricProductSpace.mk r, φ.symm ζ) =
      SymmetricProductSpace.mk (Fin.cons (φ.symm ζ) r : Fin (d + 1) → S) := by
    rw [coe_splitChart, gluePoint_mk]
    rfl
  have h1 := mkDeriv_cons _ φ.open_source hUφ (contMDiffOn_ofSet hU).1 (contMDiffOn_ofSet hU).2
    hp v (planeDeriv φ.symm ζ a)
  have hid : ∀ (x : S) (w : ℂ), (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (OpenPartialHomeomorph.ofSet U hU) x w) = w := fun x w =>
    ContinuousLinearMap.ext_iff.1 (mfderiv_id (I := 𝓘(ℝ, ℂ)) (x := x)) w
  simp only [hid, OpenPartialHomeomorph.ofSet_apply, id] at h1
  have hp2 : ((SymmetricProductSpace.mk (Fin.cons (φ.symm ζ) r : Fin (d + 1) → S), τ y) :
      SymmetricProductSpace S (d + 1) × S') ∈ (splitChart f hW hd).source := by
    have := hq.2
    rwa [← hval]
  rw [zoneDeriv_apply f hW hd φ hU hUφ τ hf hf' hφ' hτ hq]
  refine (mkDeriv_cons f hW hd hf hf' hp2 _ (planeDeriv τ y b)).trans ?_
  rw [h1, hval]

end FloerAnalysis.Stab
