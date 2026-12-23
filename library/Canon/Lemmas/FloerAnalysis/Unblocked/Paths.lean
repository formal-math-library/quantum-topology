/-
Paths of nearly symmetric structures matched by a biholomorphism of open pieces of two surfaces.
-/
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection
import Canon.Lemmas.Sutured.CappedDiagram.Paths

/-!
# Matched paths of structures on two surfaces

A biholomorphism `e` of an open piece of one surface with an open piece of another may match data
for nearly symmetric structures: both open sets contain the tuples with a point off a compact part
of the piece, they correspond, and the metrics agree on this part.  Conjugation by the derivative of
the map of tuples then takes the nearly symmetric paths of the one data to those of the other, and
the inverse map takes them back.  So generic properties of the two kinds of paths can be had
together.

## Main definitions and results

* `FloerAnalysis.Stab.IsMatched`: the matched data.
* `FloerAnalysis.Stab.IsMatched.isNearlySymmetricPathFor`: the carried path.
* `FloerAnalysis.Stab.IsMatched.holdsForGenericPath`: generic properties.
-/

noncomputable section

open Set Filter Topology Function SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.Stab

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {d : ℕ}

/-- A path of structures on the tuples of the first surface carried to the second, and continued by
`i`. -/
def carriedPath [Nonempty S] [Nonempty S'] (e : OpenPartialHomeomorph S S')
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d) :=
  pushPath (mapPoints d e) (complexStructurePath _) J

/-- The open sets `V`, `V'` of tuples and the metrics `g`, `g'` of two surfaces are *matched* by the
biholomorphism `e` of open pieces: the open sets contain the tuples with a point off a compact
part of the piece and correspond on the others, and the metrics agree on this part. -/
structure IsMatched (e : OpenPartialHomeomorph S S') (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (V' : Set (SymmetricProductSpace S' d))
    (g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p) :
    Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target
  isOpen : IsOpen V
  isOpen' : IsOpen V'
  mem_iff : ∀ x ∈ (mapPoints d e).source, mapPoints d e x ∈ V' ↔ x ∈ V
  exists_core : ∃ K ⊆ e.source, IsCompact K ∧
    (∀ x : SymmetricProductSpace S d, (∃ a ∈ points x, a ∉ K) → x ∈ V) ∧
    (∀ y : SymmetricProductSpace S' d, (∃ a ∈ points y, a ∉ e '' K) → y ∈ V') ∧
    ∀ x ∈ K, ∀ v w : ℂ, g'.inner (e x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x v)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x w) = g.inner x v w

namespace IsMatched

variable {e : OpenPartialHomeomorph S S'} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {V' : Set (SymmetricProductSpace S' d)}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}

/-- The inverse matches the data backwards. -/
theorem symm (h : IsMatched e V g V' g') : IsMatched e.symm V' g' V g := by
  obtain ⟨K, hKe, hK, hV, hV', hg⟩ := h.exists_core
  have himage : e.symm '' (e '' K) = K := by
    rw [image_image]
    exact (image_congr fun x hx => e.left_inv (hKe hx)).trans (image_id' K)
  have hmd : e.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
    ⟨(contMDiffOn_real h.contMDiffOn).mdifferentiableOn (by simp),
      (contMDiffOn_real h.contMDiffOn_symm).mdifferentiableOn (by simp)⟩
  refine ⟨h.contMDiffOn_symm, h.contMDiffOn, h.isOpen', h.isOpen, fun y hy => ?_, e '' K,
    image_subset_iff.2 fun x hx => e.map_source (hKe hx), hK.image_of_continuousOn
      (e.continuousOn.mono hKe), hV', by rwa [himage], ?_⟩
  · have hy' : y ∈ (mapPoints d e).target := hy
    have h1 := h.mem_iff _ ((mapPoints d e).map_target hy')
    rw [(mapPoints d e).right_inv hy'] at h1
    exact h1.symm
  · rintro _ ⟨x, hx, rfl⟩ v w
    have hinv : ∀ u : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (e x) u) : ℂ) = u := fun u => by
      have h1 := ContinuousLinearMap.ext_iff.1 (hmd.comp_symm_deriv (e.map_source (hKe hx))) u
      rw [e.left_inv (hKe hx)] at h1
      exact h1
    have h2 := hg x hx (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (e x) v)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (e x) w)
    rw [e.left_inv (hKe hx)]
    exact h2.symm.trans (congrArg₂ (fun a b : ℂ => g'.inner (e x) a b) (hinv v) (hinv w))

variable [Nonempty S] [Nonempty S']

/-- The map of tuples is biholomorphic, over the reals and over the complex numbers. -/
theorem mdifferentiable_mapPoints (h : IsMatched e V g V' g') :
    (mapPoints d e).MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∧
      MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (mapPoints d e) (mapPoints d e).source :=
  ⟨⟨(contMDiffOn_mapPoints_real h.contMDiffOn h.contMDiffOn_symm).mdifferentiableOn (by simp),
      (contMDiffOn_mapPoints_symm_real h.contMDiffOn h.contMDiffOn_symm).mdifferentiableOn
        (by simp)⟩,
    (contMDiffOn_mapPoints h.contMDiffOn h.contMDiffOn_symm).mdifferentiableOn (by simp)⟩

/-- The carried path of a path that is `i` on `V` is `i` on `V'`. -/
theorem carriedPath_of_mem (h : IsMatched e V g V' g')
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {s : ℝ}
    (hJ : ∀ x ∈ V, ∀ v : Fin d → ℂ, J s x v = Complex.I • v) {y : SymmetricProductSpace S' d}
    (hy : y ∈ V') (v : Fin d → ℂ) : carriedPath e J s y v = Complex.I • v := by
  refine pushPath_apply_of_eq_I h.mdifferentiable_mapPoints.2 h.mdifferentiable_mapPoints.1
    (fun ht => hJ _ ?_) v
  refine (h.mem_iff _ ((mapPoints d e).map_target ht)).1 ?_
  rwa [(mapPoints d e).right_inv ht]

/-- **The carried path is nearly symmetric for the matched data.** -/
theorem isNearlySymmetricPathFor (h : IsMatched e V g V' g')
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' (carriedPath e J) := by
  obtain ⟨K, hKe, hK, hVK, hVK', hgg⟩ := h.exists_core
  have he := h.contMDiffOn
  have hes := h.contMDiffOn_symm
  have hV' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ V', ∀ v : Fin d → ℂ,
      carriedPath e J s y v = Complex.I • v := fun s hs y hy v =>
    h.carriedPath_of_mem (hJ.2.1 s hs) hy v
  refine ⟨isAlmostComplexPath_pushPath (contMDiffOn_mapPoints_real he hes)
    (contMDiffOn_mapPoints_symm_real he hes) ComplexStructurePath.isAlmostComplexPath_smul_I
    (isOpen_setOf_exists_notMem (hK.image_of_continuousOn (e.continuousOn.mono hKe)))
    (fun y => or_iff_not_imp_right.2 fun hy a ha => ?_) hJ.1 (fun s hs y hy =>
      ContinuousLinearMap.ext fun v => hV' s hs y (hVK' y hy) v), hV',
      fun s hs p hp v w hv hw => ?_⟩
  · obtain ⟨b, hb, rfl⟩ : a ∈ e '' K := not_not.1 fun h' => hy ⟨a, ha, h'⟩
    exact e.map_source (hKe hb)
  have hall : ∀ k, p k ∈ e '' K := fun k => not_not.1 fun hk =>
    hp (hVK' _ ⟨_, mem_points_mk.2 ⟨k, rfl⟩, hk⟩)
  choose r hrK hrp using hall
  have hrs : ∀ k, r k ∈ e.source := fun k => hKe (hrK k)
  obtain rfl : p = e ∘ r := funext fun k => (hrp k).symm
  have hmem : SymmetricProductSpace.mk r ∈ (mapPoints d e).source := fun a ha => by
    obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
    exact hrs k
  have hx : mapPoints d e (SymmetricProductSpace.mk r) = SymmetricProductSpace.mk (e ∘ r) :=
    map_mk e r
  have hrV : SymmetricProductSpace.mk r ∉ V := fun h' => hp (hx ▸ (h.mem_iff _ hmem).2 h')
  choose a ha using fun k => (bijective_mfderiv e he hes (hrs k)).2 (v k)
  choose b hb using fun k => (bijective_mfderiv e he hes (hrs k)).2 (w k)
  obtain rfl : (fun k => (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (r k) (a k))) = v := funext ha
  obtain rfl : (fun k => (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (r k) (b k))) = w := funext hb
  have ha0 : (fun k => (show ℂ from a k)) ≠ (0 : Fin d → ℂ) := fun h' => hv <| funext fun k => by
    show (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (r k) (a k)) = 0
    rw [show a k = 0 from congrFun h' k]
    exact map_zero _
  have hw' : mkDeriv r b = J s (SymmetricProductSpace.mk r) (mkDeriv r a) := by
    refine (h.mdifferentiable_mapPoints.1.mfderiv_injective hmem) ?_
    refine (mkDeriv_map he hes hrs b).symm.trans (hw.trans ?_)
    refine Eq.trans ?_ (mfderiv_apply_pushPath (c := complexStructurePath _)
      h.mdifferentiable_mapPoints.1 s hmem (mkDeriv r a)).symm
    rw [hx]
    exact congrArg _ (mkDeriv_map he hes hrs a)
  refine lt_of_lt_of_eq (hJ.2.2 s hs r hrV a b ha0 hw') (Finset.sum_congr rfl fun k _ => ?_)
  exact (hgg (r k) (hrK k) (Complex.I * (show ℂ from a k)) (b k)).symm.trans
    (congrArg (fun z : ℂ => g'.inner (e (r k)) z
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (r k) (b k))) (mfderiv_mul_I e he (hrs k) (a k)))

/-- Carried back, a carried path is the path on `[0, 1]`. -/
theorem carriedPath_symm (h : IsMatched e V g V' g')
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) :
    EqOn (carriedPath e.symm (carriedPath e J)) J (Icc 0 1) := fun s hs => by
  obtain ⟨K, hKe, -, hVK, -⟩ := h.exists_core
  funext x
  by_cases hx : x ∈ (mapPoints d e).source
  · exact pushPath_symm_pushPath h.mdifferentiable_mapPoints.1 _ s hx
  · have hxV : x ∈ V := hVK x (by
      by_contra h'
      push Not at h'
      exact hx fun a ha => hKe (h' a ha))
    exact ContinuousLinearMap.ext fun v => (h.symm.carriedPath_of_mem
      (fun y hy w => h.carriedPath_of_mem (hJ.2.1 s hs) hy w) hxV v).trans
        (hJ.2.1 s hs x hxV v).symm

/-- The carried path depends continuously on the path. -/
theorem continuous_carriedPath (h : IsMatched e V g V' g')
    {Z : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (hZ : ∀ J ∈ Z, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) :
    Continuous fun F : Z => carriedPath e F.1 := by
  refine continuous_iff_continuousAt.2 fun J => ?_
  obtain ⟨K, hKe, hK, -, hVK', -⟩ := h.exists_core
  refine tendsto_pushPath (contMDiffOn_mapPoints_real h.contMDiffOn h.contMDiffOn_symm)
    (contMDiffOn_mapPoints_symm_real h.contMDiffOn h.contMDiffOn_symm) h.isOpen'
    (fun y => or_iff_not_imp_right.2 fun hy a ha => ?_)
    (Eventually.of_forall fun (F : Z) => (hZ _ F.2).1) (hZ _ J.2).1
    (Eventually.of_forall fun (F : Z) s hs y hy => ContinuousLinearMap.ext fun v =>
      h.carriedPath_of_mem ((hZ _ F.2).2.1 s hs) hy v)
    (fun s hs y hy => ContinuousLinearMap.ext fun v =>
      h.carriedPath_of_mem ((hZ _ J.2).2.1 s hs) hy v)
    continuous_subtype_val.continuousAt
  obtain ⟨b, hb, rfl⟩ : a ∈ e '' K := not_not.1 fun h' => hy (hVK' y ⟨a, ha, h'⟩)
  exact e.map_source (hKe hb)

/-- **Generic properties are carried back**: what holds for a generic path of the second data holds
for the carried path of a generic path of the first. -/
theorem holdsForGenericPath (h : IsMatched e V g V' g') {a b : Fin d → Set S} {B : Set S}
    {a' b' : Fin d → Set S'} {B' : Set S'} {hV : ∃ J, IsNearlySymmetric a b B V g J}
    {hV' : ∃ J, IsNearlySymmetric a' b' B' V' g' J}
    {Q : (ℝ → ∀ x : SymmetricProductSpace S' d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (hQ : HoldsForGenericPath hV' Q) : HoldsForGenericPath hV fun J => Q (carriedPath e J) := by
  have hA := HeegaardFloer.HoldsForGenericPath.nearlySymmetricPaths_eq_setOf hV
  have hA' := HeegaardFloer.HoldsForGenericPath.nearlySymmetricPaths_eq_setOf hV'
  set A := nearlySymmetricPaths SymmetricProductSpace.mk V g {F | IsNearlySymmetric a b B V g F}
  set A' := nearlySymmetricPaths SymmetricProductSpace.mk V' g'
    {F | IsNearlySymmetric a' b' B' V' g' F}
  have hAm : ∀ J ∈ A, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J :=
    fun J hJ => hA.subset hJ
  have hAm' : ∀ J ∈ A', IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J :=
    fun J hJ => hA'.subset hJ
  obtain ⟨G, hGδ, hGd, hG⟩ := hQ
  let f : A → A' := fun J => ⟨carriedPath e J.1,
    hA'.superset (h.isNearlySymmetricPathFor (hAm _ J.2))⟩
  let k : A' → A := fun J => ⟨carriedPath e.symm J.1,
    hA.superset (h.symm.isNearlySymmetricPathFor (hAm' _ J.2))⟩
  have hf : Continuous f := continuous_induced_rng.2 (h.continuous_carriedPath hAm)
  have hk : Continuous k := continuous_induced_rng.2 (h.symm.continuous_carriedPath hAm')
  refine ⟨f ⁻¹' G, hGδ.preimage hf, dense_preimage_of_inverse hk (fun J => ?_) (fun J => ?_) hGδ
    hGd, fun J hJ => hG _ hJ⟩
  · exact (subtype_inseparable_iff _ _).2
      (nhds_eq_of_eqOn_Icc (h.symm.carriedPath_symm (hAm' _ J.2)))
  · exact (subtype_inseparable_iff _ _).2 (nhds_eq_of_eqOn_Icc (h.carriedPath_symm (hAm _ J.2)))

end IsMatched

end FloerAnalysis.Stab
