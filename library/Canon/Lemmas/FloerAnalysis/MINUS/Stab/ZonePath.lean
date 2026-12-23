/-
The path of structures of a stabilised symmetric product changed on the zone.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.ChartChange
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.ConjugateI
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.ZoneChart

/-!
# The path changed on the zone

Let `Z` be the chart of the zone and `N` a field of endomorphisms of the plane times the plane on
its domain.  The path that is `i × (1 + N)⁻¹ i (1 + N)` on the image of `Z` and `J` elsewhere is
nearly symmetric when the image lies in the open set of `J`, `N` is small against the sizes of
the metric and commutes with `i` off a compact set of tuples of distinct points.  Where `1 + N` is
the derivative of a map of the plane times the torus, that map carries the path to `i`.

## Main definitions and results

* `FloerAnalysis.Stab.zonePath`: the path; `FloerAnalysis.Stab.zonePath_eq`: where it is `J`.
* `FloerAnalysis.Stab.isNearlySymmetricPathFor_zonePath`: it is nearly symmetric, for the smaller
  open set; `FloerAnalysis.Stab.isNearlySymmetricData_sdiff_zone`: which is a datum.
* `FloerAnalysis.Stab.zonePath_intertwines`: the exact intertwiner.
-/

open Topology Set SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] [Nonempty S] [Nonempty S']
  {d : ℕ} (f : OpenPartialHomeomorph S S') {W : Set S'} (hW : IsOpen W)
  (hd : Disjoint f.target W) (φ : OpenPartialHomeomorph S ℂ) {U : Set S} (hU : IsOpen U)
  (hUφ : Disjoint (OpenPartialHomeomorph.ofSet U hU).target φ.source)
  (τ : OpenPartialHomeomorph AngleTorus S')

/-- The endomorphism of the model space at a point of the zone: `i` on the old tuple and the
conjugate of `i` on the pair. -/
abbrev zoneField (N : SymmetricProductSpace S d × (ℂ × AngleTorus) → (ℂ × ℂ →L[ℝ] ℂ × ℂ))
    (q : SymmetricProductSpace S d × (ℂ × AngleTorus)) :
    ((Fin d → ℂ) × (ℂ × ℂ)) →L[ℝ] (Fin d → ℂ) × (ℂ × ℂ) :=
  (Scaling.mulI (Fin d → ℂ)).prodMap (conjI (N q))

variable [ChartedSpace ℂ S] [RiemannSurface S] [ChartedSpace ℂ S'] [RiemannSurface S']

/-- **The path changed on the zone.** -/
def zonePath
    (J : ℝ → ∀ x : SymmetricProductSpace S' (d + 1 + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1 + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1 + 1) → ℂ) x)
    (N : SymmetricProductSpace S d × (ℂ × AngleTorus) → (ℂ × ℂ →L[ℝ] ℂ × ℂ)) :
    ℝ → ∀ x : SymmetricProductSpace S' (d + 1 + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1 + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1 + 1) → ℂ) x :=
  chartChange (zoneModel d) (zoneChart f hW hd φ hU hUφ τ) (zoneField N) J

/-- The map that a map of the plane times the torus gives on the image of the chart. -/
def zoneMap (Γ : ℂ × AngleTorus → ℂ × AngleTorus)
    (w : SymmetricProductSpace S' (d + 1 + 1)) : SymmetricProductSpace S' (d + 1 + 1) :=
  zoneChart (d := d) f hW hd φ hU hUφ τ
    (((zoneChart (d := d) f hW hd φ hU hUφ τ).symm w).1,
      Γ ((zoneChart (d := d) f hW hd φ hU hUφ τ).symm w).2)

omit [Nonempty S] [RiemannSurface S] in
/-- The field is smooth where `N` is smooth and small. -/
theorem contMDiffOn_zoneField [RiemannSurface S] [Nonempty S]
    {N : SymmetricProductSpace S d × (ℂ × AngleTorus) → (ℂ × ℂ →L[ℝ] ℂ × ℂ)}
    {s : Set (SymmetricProductSpace S d × (ℂ × AngleTorus))}
    (hN : ContMDiffOn (zoneModel d) 𝓘(ℝ, ℂ × ℂ →L[ℝ] ℂ × ℂ) ∞ N s)
    (hb : ∀ q ∈ s, ‖N q‖ ≤ 1 / 2) :
    ContMDiffOn (zoneModel d).tangent (zoneModel d).tangent ∞
      (fun w : TangentBundle (zoneModel d) (SymmetricProductSpace S d × (ℂ × AngleTorus)) =>
        (⟨w.1, zoneField N w.1 w.2⟩ :
          TangentBundle (zoneModel d) (SymmetricProductSpace S d × (ℂ × AngleTorus))))
      (Bundle.TotalSpace.proj ⁻¹' s) := by
  set T := TangentBundle (zoneModel d) (SymmetricProductSpace S d × (ℂ × AngleTorus))
  let e₁ := equivTangentBundleProd 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)
    ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ)) (ℂ × AngleTorus)
  let e₂ := equivTangentBundleProd 𝓘(ℝ, ℂ) ℂ 𝓘(ℝ, ℂ) AngleTorus
  have hE₁ : ContMDiff (zoneModel d).tangent
      (𝓘(ℝ, Fin d → ℂ).tangent.prod ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ)).tangent) ∞ e₁ :=
    contMDiff_equivTangentBundleProd
  have hP : ContMDiff (zoneModel d).tangent
      ((𝓘(ℝ, ℂ)).tangent.prod (𝓘(ℝ, ℂ)).tangent) ∞ (fun w : T => e₂ (e₁ w).2) :=
    contMDiff_equivTangentBundleProd.comp (contMDiff_snd.comp hE₁)
  have hv : ContMDiff (zoneModel d).tangent 𝓘(ℝ, ℂ × ℂ) ∞
      (fun w : T => (((e₂ (e₁ w).2).1.2 : ℂ), ((e₂ (e₁ w).2).2.2 : ℂ))) :=
    ((contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ)).comp
      (contMDiff_fst.comp hP)).prodMk_space (contMDiff_torusFibre.comp (contMDiff_snd.comp hP))
  have hq : ContMDiff (zoneModel d).tangent (zoneModel d) ∞ (fun w : T => w.1) :=
    Bundle.contMDiff_proj (TangentSpace (zoneModel d))
  have hc : ContMDiffOn (zoneModel d).tangent 𝓘(ℝ, ℂ × ℂ →L[ℝ] ℂ × ℂ) ∞
      (fun w : T => conjI (N w.1)) (Bundle.TotalSpace.proj ⁻¹' s) := fun w hw =>
    ContMDiffAt.comp_contMDiffWithinAt w (g := conjI (E := ℂ × ℂ)) (f := fun w : T => N w.1)
      (contDiffAt_conjI (isUnit_one_add_of_norm_le (hb _ hw))).contMDiffAt
      ((hN.comp hq.contMDiffOn fun _ h => h) w hw)
  have hu := hc.clm_apply hv.contMDiffOn
  have hfst : ContMDiff (zoneModel d).tangent 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun w : T => (⟨(e₁ w).1.1, Scaling.mulI (Fin d → ℂ) (e₁ w).1.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) :=
    ComplexStructurePath.contMDiff_tangent_smul_I.comp
      (contMDiff_fst.comp hE₁)
  have hmk : ContMDiff ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ).tangent ∞
      (fun a : ℂ × ℂ => (⟨a.1, a.2⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) := fun a =>
    Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_fst, contMDiffAt_snd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun b => by simp)⟩
  have hz : ContMDiffOn (zoneModel d).tangent 𝓘(ℝ, ℂ).tangent ∞
      (fun w : T => (⟨w.1.2.1,
        ((conjI (N w.1)) (((e₂ (e₁ w).2).1.2 : ℂ), ((e₂ (e₁ w).2).2.2 : ℂ))).1⟩ :
          TangentBundle 𝓘(ℝ, ℂ) ℂ)) (Bundle.TotalSpace.proj ⁻¹' s) :=
    hmk.comp_contMDiffOn
      ((contMDiff_fst.comp (contMDiff_snd.comp hq)).contMDiffOn.prodMk
        (contDiff_fst.contMDiff.comp_contMDiffOn hu))
  have hy : ContMDiffOn (zoneModel d).tangent 𝓘(ℝ, ℂ).tangent ∞
      (fun w : T => (⟨w.1.2.2,
        ((conjI (N w.1)) (((e₂ (e₁ w).2).1.2 : ℂ), ((e₂ (e₁ w).2).2.2 : ℂ))).2⟩ :
          TangentBundle 𝓘(ℝ, ℂ) AngleTorus)) (Bundle.TotalSpace.proj ⁻¹' s) :=
    contMDiff_torusVector.comp_contMDiffOn
      ((contMDiff_snd.comp (contMDiff_snd.comp hq)).contMDiffOn.prodMk
        (contDiff_snd.contMDiff.comp_contMDiffOn hu))
  exact (contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn (hfst.contMDiffOn.prodMk
    (contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn (hz.prodMk hy)))).congr fun w _ => rfl

variable (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source) (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)
  (hφ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω φ φ.source) (hφ' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω φ.symm φ.target)
  (hτ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω τ τ.source) (hτ' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω τ.symm τ.target)
  {J : ℝ → ∀ x : SymmetricProductSpace S' (d + 1 + 1),
    TangentSpace 𝓘(ℝ, Fin (d + 1 + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1 + 1) → ℂ) x}
  {N : SymmetricProductSpace S d × (ℂ × AngleTorus) → (ℂ × ℂ →L[ℝ] ℂ × ℂ)}

include hf hf' hφ hφ' hτ hτ' in
/-- On the image of the chart the path is the image of the field. -/
theorem zonePath_apply (s : ℝ) {q : SymmetricProductSpace S d × (ℂ × AngleTorus)}
    (hq : q ∈ (zoneChart f hW hd φ hU hUφ τ).source) (v : Fin d → ℂ) (c : ℂ × ℂ) :
    zonePath f hW hd φ hU hUφ τ J N s (zoneChart f hW hd φ hU hUφ τ q)
        (zoneDeriv f hW hd φ hU hUφ τ q (v, c)) =
      zoneDeriv f hW hd φ hU hUφ τ q (Complex.I • v, conjI (N q) c) :=
  chartChange_apply (contMDiffOn_zoneChart f hW hd φ hU hUφ τ hf hf' hφ' hτ)
    (contMDiffOn_zoneChart_symm f hW hd φ hU hUφ τ hf hf' hφ hτ') s hq (v, c)

variable {V : Set (SymmetricProductSpace S' (d + 1 + 1))}
  {K : Set (SymmetricProductSpace S d × (ℂ × AngleTorus))}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
  (hZV : MapsTo (zoneChart (d := d) f hW hd φ hU hUφ τ)
    (zoneChart (d := d) f hW hd φ hU hUφ τ).source V)
  (hb : ∀ q ∈ (zoneChart (d := d) f hW hd φ hU hUφ τ).source, ‖N q‖ ≤ 1 / 2)
  (hcomm : ∀ q ∈ (zoneChart (d := d) f hW hd φ hU hUφ τ).source, q ∉ K →
    Scaling.mulI (ℂ × ℂ) * N q = N q * Scaling.mulI (ℂ × ℂ))

include hf hf' hφ' hτ hJ hZV hb hcomm in
/-- Off the compact set the field is the structure of the path. -/
theorem zoneDeriv_zoneField {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {q : SymmetricProductSpace S d × (ℂ × AngleTorus)}
    (hq : q ∈ (zoneChart f hW hd φ hU hUφ τ).source) (hqK : q ∉ K)
    (u : (Fin d → ℂ) × (ℂ × ℂ)) :
    zoneDeriv f hW hd φ hU hUφ τ q (zoneField N q u) =
      J s (zoneChart f hW hd φ hU hUφ τ q) (zoneDeriv f hW hd φ hU hUφ τ q u) := by
  have h : zoneField N q u = Complex.I • u := by
    show (Complex.I • u.1, conjI (N q) u.2) = _
    rw [conjI_of_commute (isUnit_one_add_of_norm_le (hb q hq)) (hcomm q hq hqK)]
    rfl
  rw [h, zoneDeriv_smul_I f hW hd φ hU hUφ τ hf hf' hφ' hτ hq]
  exact (hJ.2.1 s hs _ (hZV hq) _).symm

include hf hf' hφ hφ' hτ hτ' hJ hZV hb hcomm in
/-- **Off the image of the compact set the path is unchanged.** -/
theorem zonePath_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {x : SymmetricProductSpace S' (d + 1 + 1)} (hx : x ∉ zoneChart f hW hd φ hU hUφ τ '' K)
    (v : Fin (d + 1 + 1) → ℂ) : zonePath f hW hd φ hU hUφ τ J N s x v = J s x v :=
  chartChange_eq (contMDiffOn_zoneChart f hW hd φ hU hUφ τ hf hf' hφ' hτ)
    (contMDiffOn_zoneChart_symm f hW hd φ hU hUφ τ hf hf' hφ hτ')
    (fun q hq he u => zoneDeriv_zoneField f hW hd φ hU hUφ τ hf hf' hφ' hτ hJ hZV hb hcomm hs hq
      (fun hk => hx ⟨q, hk, he⟩) u) v

variable (hK : IsCompact K) (hKZ : K ⊆ (zoneChart (d := d) f hW hd φ hU hUφ τ).source)
  (hnd : ∀ q ∈ K, (points q.1).Nodup)

omit [ChartedSpace ℂ S] [RiemannSurface S] [ChartedSpace ℂ S'] [RiemannSurface S'] in
include hKZ hnd in
/-- The tuples of the compact set have distinct points. -/
theorem nodup_points_zoneChart {q : SymmetricProductSpace S d × (ℂ × AngleTorus)} (hq : q ∈ K) :
    (points (zoneChart f hW hd φ hU hUφ τ q)).Nodup := by
  obtain ⟨hUf, hζ, hfζ, hy, hyW⟩ := (mem_zoneChart_source f hW hd φ hU hUφ τ).1 (hKZ hq)
  rw [points_zoneChart]
  simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_map, not_or, not_exists, not_and]
  refine ⟨⟨fun h => ?_, fun a ha h => ?_⟩, fun a ha h => ?_,
    (hnd q hq).map_on fun a ha b hb h => f.injOn (hUf a ha).2 (hUf b hb).2 h⟩
  · exact Set.disjoint_left.1 hd (f.map_source hfζ) (h ▸ hyW)
  · exact Set.disjoint_left.1 hd (f.map_source (hUf a ha).2) (h.symm ▸ hyW)
  · exact Set.disjoint_left.1 hUφ (hUf a ha).1
      (f.injOn (hUf a ha).2 hfζ h ▸ φ.map_target hζ)

omit [ChartedSpace ℂ S] [RiemannSurface S] in
include hK hKZ hnd in
/-- **The smaller open set is a datum for nearly symmetric structures.** -/
theorem isNearlySymmetricData_sdiff_zone {B : Set S'}
    {T : Set (SymmetricProductSpace S' (d + 1 + 1))}
    (h : IsNearlySymmetricData SymmetricProductSpace.mk B T V g)
    (hB : ∀ q ∈ K, ∀ a ∈ points (zoneChart f hW hd φ hU hUφ τ q), a ∉ B) :
    IsNearlySymmetricData SymmetricProductSpace.mk B T
      (V \ zoneChart f hW hd φ hU hUφ τ '' K) g := by
  obtain ⟨ho, hdiag, hdiv, hT, hg⟩ := h
  refine ⟨ho.sdiff (hK.image_of_continuousOn ((zoneChart f hW hd φ hU hUφ τ).continuousOn.mono
    hKZ)).isClosed, ?_, ?_, hT.mono_left sdiff_subset, hg⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨hdiag ⟨p, hp, rfl⟩, ?_⟩
    rintro ⟨q, hq, he⟩
    have := nodup_points_zoneChart f hW hd φ hU hUφ τ hKZ hnd hq
    rw [he, nodup_points_mk] at this
    exact hp this
  · rintro _ ⟨p, ⟨k, hk⟩, rfl⟩
    refine ⟨hdiv ⟨p, ⟨k, hk⟩, rfl⟩, ?_⟩
    rintro ⟨q, hq, he⟩
    exact hB q hq _ (he ▸ mem_points_mk.2 ⟨k, rfl⟩) hk

variable (hN : ContMDiffOn (zoneModel d) 𝓘(ℝ, ℂ × ℂ →L[ℝ] ℂ × ℂ) ∞ N
    (zoneChart (d := d) f hW hd φ hU hUφ τ).source)
  (hg : ∀ (p : S') (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
  {m M : ℝ} (hm : 0 < m)
  (hsize : ∀ q ∈ K, g.inner (f (φ.symm q.2.1))
      (planeDeriv f (φ.symm q.2.1) (planeDeriv φ.symm q.2.1 1))
      (planeDeriv f (φ.symm q.2.1) (planeDeriv φ.symm q.2.1 1)) ∈ Icc m M ∧
    g.inner (τ q.2.2) (planeDeriv τ q.2.2 1) (planeDeriv τ q.2.2 1) ∈ Icc m M ∧
    8 * M * ‖N q‖ < m)

include hf hf' hφ hφ' hτ hτ' hJ hZV hb hcomm hK hKZ hnd hN hg hm hsize in
/-- **The path changed on the zone is nearly symmetric** for the smaller open set. -/
theorem isNearlySymmetricPathFor_zonePath :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk (V \ zoneChart f hW hd φ hU hUφ τ '' K) g
      (zonePath f hW hd φ hU hUφ τ J N) := by
  set Z := zoneChart (d := d) f hW hd φ hU hUφ τ
  have hZ := contMDiffOn_zoneChart (d := d) f hW hd φ hU hUφ τ hf hf' hφ' hτ
  have hZ' := contMDiffOn_zoneChart_symm (d := d) f hW hd φ hU hUφ τ hf hf' hφ hτ'
  refine ⟨isAlmostComplexPath_chartChange hZ hZ' (contMDiffOn_zoneField hN hb)
      (fun q hq u => ?_) hJ.1 hK hKZ
      fun s hs q hq hqK u => zoneDeriv_zoneField f hW hd φ hU hUφ τ hf hf' hφ' hτ hJ hZV hb hcomm
        hs hq hqK u,
    fun s hs x hx v => (zonePath_eq f hW hd φ hU hUφ τ hf hf' hφ hφ' hτ hτ' hJ hZV hb hcomm hs
      hx.2 v).trans (hJ.2.1 s hs x hx.1 v),
    fun s hs p hp v w hv hw => ?_⟩
  · show ((Complex.I • (Complex.I • u.1), conjI (N q) (conjI (N q) u.2)) :
      (Fin d → ℂ) × (ℂ × ℂ)) = -u
    refine Prod.ext ?_ (ContinuousLinearMap.ext_iff.1
      (conjI_mul_self (isUnit_one_add_of_norm_le (hb q hq))) u.2)
    show Complex.I • (Complex.I • u.1) = -u.1
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  by_cases hpK : SymmetricProductSpace.mk p ∈ Z '' K
  swap
  · refine hJ.2.2 s hs p (fun h => hp ⟨h, hpK⟩) v w hv (hw.trans ?_)
    exact zonePath_eq f hW hd φ hU hUφ τ hf hf' hφ hφ' hτ hτ' hJ hZV hb hcomm hs hpK _
  obtain ⟨⟨x, ζ, y⟩, hqK, hqe⟩ := hpK
  obtain ⟨r, rfl⟩ := mk_surjective x
  have hsrc := hKZ hqK
  obtain ⟨hUf, hζ, hfζ, hy, hyW⟩ := (mem_zoneChart_source f hW hd φ hU hUφ τ).1 hsrc
  have hrinj : Function.Injective r := nodup_points_mk.1 (hnd _ hqK)
  set r₁ : Fin (d + 1) → S := Fin.cons (φ.symm ζ) r with hr₁
  set p' : Fin (d + 1 + 1) → S' := Fin.cons (τ y) (fun k => f (r₁ k)) with hp'
  have hpp : SymmetricProductSpace.mk p' =
      (SymmetricProductSpace.mk p : SymmetricProductSpace S' (d + 1 + 1)) := by
    rw [← hqe]
    show _ = gluePoint f (gluePoint (OpenPartialHomeomorph.ofSet U hU)
      (SymmetricProductSpace.mk r, φ.symm ζ), τ y)
    rw [gluePoint_mk, gluePoint_mk]
    rfl
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff p' p).1 hpp
  have hr₁f : ∀ k, r₁ k ∈ f.source :=
    Fin.cases hfζ fun k => (hUf _ (mem_points_mk.2 ⟨k, rfl⟩)).2
  have hDf := fun k => bijective_mfderiv f hf hf' (hr₁f k)
  have hDφ := bijective_mfderiv φ.symm hφ' hφ (x := ζ) hζ
  have hDτ := bijective_mfderiv τ hτ hτ' hy
  let L : (Fin d → ℂ) → ℂ → ℂ → (Fin (d + 1 + 1) → ℂ) := fun v₀ a b =>
    Fin.cons (planeDeriv τ y b) fun k => planeDeriv f (r₁ k)
      ((Fin.cons (planeDeriv φ.symm ζ a) v₀ : Fin (d + 1) → ℂ) k)
  have hdec : ∀ z : Fin (d + 1 + 1) → ℂ, ∃ v₀ a b, z = L v₀ a b ∘ σ := by
    intro z
    obtain ⟨b, hb'⟩ := hDτ.2 (z (σ.symm 0))
    choose c hc using fun k : Fin (d + 1) => (hDf k).2 (z (σ.symm k.succ))
    obtain ⟨a, ha⟩ := hDφ.2 (c 0)
    refine ⟨fun k => c k.succ, a, b, funext fun i => ?_⟩
    obtain ⟨i, rfl⟩ := σ.symm.surjective i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Function.comp_apply, Equiv.apply_symm_apply, L, Fin.cons_zero]
      exact hb'.symm
    · simp only [Function.comp_apply, Equiv.apply_symm_apply, L, Fin.cons_succ]
      refine (hc k).symm.trans (congrArg _ ?_)
      refine Fin.cases ?_ (fun j => ?_) k
      · exact ha.symm
      · exact (Fin.cons_succ (α := fun _ => ℂ) (planeDeriv φ.symm ζ a) (fun k => c k.succ) j).symm
  obtain ⟨v₀, a, b, rfl⟩ := hdec v
  obtain ⟨v₁, a', b', rfl⟩ := hdec w
  set c := conjI (N (SymmetricProductSpace.mk r, (ζ, y))) (a, b)
  have hw' : mkDeriv p' (L v₁ a' b') =
      zonePath f hW hd φ hU hUφ τ J N s (Z (SymmetricProductSpace.mk r, (ζ, y)))
        (mkDeriv p' (L v₀ a b)) := by
    rw [← mkDeriv_comp_perm σ p', ← mkDeriv_comp_perm σ p', hqe]
    exact hw
  have hmk : ∀ v₀ a b, mkDeriv p' (L v₀ a b) =
      zoneDeriv f hW hd φ hU hUφ τ (SymmetricProductSpace.mk r, (ζ, y))
        (mkDeriv r v₀, (a, b)) := fun v₀ a b =>
    mkDeriv_zoneChart f hW hd φ hU hUφ τ hf hf' hφ' hτ hsrc v₀ a b
  rw [hmk, hmk, zonePath_apply f hW hd φ hU hUφ τ hf hf' hφ hφ' hτ hτ' s hsrc,
    ← mkDeriv_smul_I] at hw'
  obtain ⟨hv₁, hc⟩ := Prod.mk.inj (((chartDeriv_inverse hZ hZ' hsrc).1 _).symm.trans
    ((congrArg _ hw').trans ((chartDeriv_inverse hZ hZ' hsrc).1 _)))
  obtain rfl : v₁ = Complex.I • v₀ := (bijective_mkDeriv hrinj).1 hv₁
  have hsum : (∑ k, g.inner ((p' ∘ σ) k) (Complex.I * (L v₀ a b ∘ σ) k : ℂ)
      ((L (Complex.I • v₀) a' b' ∘ σ) k) : ℝ) =
      g.inner (τ y) (Complex.I * planeDeriv τ y b : ℂ) (planeDeriv τ y b') +
        (g.inner (f (φ.symm ζ)) (Complex.I * planeDeriv f (φ.symm ζ) (planeDeriv φ.symm ζ a) : ℂ)
          (planeDeriv f (φ.symm ζ) (planeDeriv φ.symm ζ a')) +
        ∑ k, g.inner (f (r k)) (planeDeriv f (r k) (v₀ k)) (planeDeriv f (r k) (v₀ k))) := by
    refine (factorArea_comp_perm g σ p' (L v₀ a b) (L (Complex.I • v₀) a' b')).trans ?_
    rw [factorArea, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [p', L, r₁, Fin.cons_zero, Fin.cons_succ]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_))
    rw [show planeDeriv f (r k) ((Complex.I • v₀) k) = Complex.I * planeDeriv f (r k) (v₀ k) from
      mfderiv_mul_I f hf (hr₁f k.succ) _]
    exact hg _ _ _
  refine lt_of_lt_of_eq ?_ hsum.symm
  have hnn : ∀ k, 0 ≤ g.inner (f (r k)) (planeDeriv f (r k) (v₀ k))
      (planeDeriv f (r k) (v₀ k)) := fun k => by
    by_cases h0 : planeDeriv f (r k) (v₀ k) = 0
    · rw [h0]
      exact le_of_eq (map_zero (g.inner (f (r k)) (0 : ℂ))).symm
    · exact (g.pos _ _ h0).le
  have hca : c.1 = a' ∧ c.2 = b' := ⟨(congrArg Prod.fst hc).symm, (congrArg Prod.snd hc).symm⟩
  let G : S' → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := fun x => g.inner x
  by_cases hab : ((a, b) : ℂ × ℂ) = 0
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := Prod.mk_eq_zero.1 hab
    have hc0 : c = 0 := by
      show conjI (N (SymmetricProductSpace.mk r, (ζ, y))) (0, 0) = 0
      rw [Prod.mk_zero_zero, map_zero]
    obtain ⟨k₀, hk₀⟩ : ∃ k, v₀ k ≠ 0 := by
      by_contra h
      push Not at h
      refine hv (funext fun i => ?_)
      obtain ⟨i, rfl⟩ := σ.symm.surjective i
      refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun j => ?_) k) i <;> simp [L, h]
    have hb0 : b' = 0 := by rw [← hca.2, hc0]; rfl
    have ha0 : a' = 0 := by rw [← hca.1, hc0]; rfl
    rw [hb0, ha0]
    have hpos : 0 < g.inner (f (r k₀)) (planeDeriv f (r k₀) (v₀ k₀))
        (planeDeriv f (r k₀) (v₀ k₀)) :=
      g.pos _ _ fun h => hk₀ ((hDf k₀.succ).1 (h.trans (map_zero _).symm))
    have hz : ∀ (z : S') (v : ℂ), G z v 0 = 0 := fun z v => map_zero _
    simp only [map_zero]
    refine lt_of_lt_of_le (Finset.sum_pos' (fun k _ => hnn k) ⟨k₀, Finset.mem_univ _, hpos⟩) ?_
    refine le_of_eq ?_
    show _ = G (τ y) _ 0 + (G (f (φ.symm ζ)) _ 0 + _)
    rw [hz, hz, zero_add, zero_add]
  · let D₁ : ℂ →L[ℝ] ℂ := (planeDeriv f (φ.symm ζ)).comp (planeDeriv φ.symm ζ)
    let D₂ : ℂ →L[ℝ] ℂ := planeDeriv τ y
    let B₁ := (G (f (φ.symm ζ))).bilinearComp D₁ D₁
    let B₂ := (G (τ y)).bilinearComp D₂ D₂
    have hI₁ : ∀ z : ℂ, D₁ (Complex.I * z) = Complex.I * D₁ z := fun z => by
      show planeDeriv f _ (planeDeriv φ.symm ζ (Complex.I * z)) = _
      rw [show planeDeriv φ.symm ζ (Complex.I * z) = Complex.I * planeDeriv φ.symm ζ z from
        mfderiv_mul_I φ.symm hφ' hζ z]
      exact mfderiv_mul_I f hf hfζ _
    have hI₂ : ∀ z : ℂ, D₂ (Complex.I * z) = Complex.I * D₂ z :=
      fun z => mfderiv_mul_I τ hτ hy z
    obtain ⟨h₁, h₂, hMN⟩ := hsize _ hqK
    have hpos := conjI_pos (B₁ := B₁) (B₂ := B₂) (fun v w => g.symm _ _ _) (fun v w => g.symm _ _ _)
      (fun v w => (congrArg₂ (fun x x' => G (f (φ.symm ζ)) x x') (hI₁ v) (hI₁ w)).trans (hg _ _ _))
      (fun v w => (congrArg₂ (fun x x' => G (τ y) x x') (hI₂ v) (hI₂ w)).trans (hg _ _ _))
      h₁ h₂ hm (hb _ hsrc) hMN hab
    have hsumnn := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hnn k
    have e₁ : B₁ (Complex.I * a) c.1 = g.inner (f (φ.symm ζ))
        (Complex.I * planeDeriv f (φ.symm ζ) (planeDeriv φ.symm ζ a) : ℂ)
        (planeDeriv f (φ.symm ζ) (planeDeriv φ.symm ζ a')) := by
      rw [hca.1]
      exact congrArg (fun x => G (f (φ.symm ζ)) x (D₁ a')) (hI₁ a)
    have e₂ : B₂ (Complex.I * b) c.2 =
        g.inner (τ y) (Complex.I * planeDeriv τ y b : ℂ) (planeDeriv τ y b') := by
      rw [hca.2]
      exact congrArg (fun x => G (τ y) x (D₂ b')) (hI₂ b)
    linarith

include hf hf' hφ hφ' hτ hτ' hJ hZV in
/-- **The exact intertwiner**: where `1 + N` is the derivative of `Γ` the map of the image that
`Γ` gives carries the path to `J`, which is `i` there. -/
theorem zonePath_intertwines {Γ : ℂ × AngleTorus → ℂ × AngleTorus}
    {q : SymmetricProductSpace S d × (ℂ × AngleTorus)}
    (hq : q ∈ (zoneChart f hW hd φ hU hUφ τ).source)
    (hΓq : (q.1, Γ q.2) ∈ (zoneChart f hW hd φ hU hUφ τ).source)
    (hΓ : HasMFDerivAt ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ)) ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ)) Γ q.2
      (show ℂ × ℂ →L[ℝ] ℂ × ℂ from 1 + N q))
    (hu : IsUnit (1 + N q)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (v : Fin (d + 1 + 1) → ℂ) :
    mfderiv 𝓘(ℝ, Fin (d + 1 + 1) → ℂ) 𝓘(ℝ, Fin (d + 1 + 1) → ℂ)
        (zoneMap f hW hd φ hU hUφ τ Γ) (zoneChart f hW hd φ hU hUφ τ q)
        (zonePath f hW hd φ hU hUφ τ J N s (zoneChart f hW hd φ hU hUφ τ q) v) =
      J s (zoneMap f hW hd φ hU hUφ τ Γ (zoneChart f hW hd φ hU hUφ τ q))
        (mfderiv 𝓘(ℝ, Fin (d + 1 + 1) → ℂ) 𝓘(ℝ, Fin (d + 1 + 1) → ℂ)
          (zoneMap f hW hd φ hU hUφ τ Γ) (zoneChart f hW hd φ hU hUφ τ q) v) := by
  set Z := zoneChart (d := d) f hW hd φ hU hUφ τ
  have hZ := contMDiffOn_zoneChart (d := d) f hW hd φ hU hUφ τ hf hf' hφ' hτ
  have hZ' := contMDiffOn_zoneChart_symm (d := d) f hW hd φ hU hUφ τ hf hf' hφ hτ'
  have hval : zoneMap f hW hd φ hU hUφ τ Γ (Z q) = Z (q.1, Γ q.2) := by
    show Z ((Z.symm (Z q)).1, Γ (Z.symm (Z q)).2) = _
    rw [Z.left_inv hq]
  set G : SymmetricProductSpace S d × (ℂ × AngleTorus) →
      SymmetricProductSpace S d × (ℂ × AngleTorus) := fun r => (r.1, Γ r.2)
  have hd₁ : HasMFDerivAt (zoneModel d) (zoneModel d) G q
      ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (ℂ × ℂ)).prod
        ((1 + N q).comp (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (ℂ × ℂ)))) :=
    (hasMFDerivAt_fst q).prodMk (HasMFDerivAt.comp q hΓ (hasMFDerivAt_snd q))
  have hd₂ : HasMFDerivAt (zoneModel d) 𝓘(ℝ, Fin (d + 1 + 1) → ℂ) Z (q.1, Γ q.2)
      (zoneDeriv f hW hd φ hU hUφ τ (q.1, Γ q.2)) :=
    ((hZ.mdifferentiableOn (by simp)).mdifferentiableAt
      (Z.open_source.mem_nhds hΓq)).hasMFDerivAt
  have hd₃ : HasMFDerivAt 𝓘(ℝ, Fin (d + 1 + 1) → ℂ) (zoneModel d) Z.symm (Z q)
      (chartDerivInv (zoneModel d) (Fin (d + 1 + 1) → ℂ) Z.symm (Z q)) :=
    ((hZ'.mdifferentiableOn (by simp)).mdifferentiableAt
      (Z.open_target.mem_nhds (Z.map_source hq))).hasMFDerivAt
  have hd₁' : HasMFDerivAt (zoneModel d) (zoneModel d) G (Z.symm (Z q))
      ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (ℂ × ℂ)).prod
        ((1 + N q).comp (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (ℂ × ℂ)))) := by
    rw [Z.left_inv hq]; exact hd₁
  have hd₂' : HasMFDerivAt (zoneModel d) 𝓘(ℝ, Fin (d + 1 + 1) → ℂ) Z (G (Z.symm (Z q)))
      (zoneDeriv f hW hd φ hU hUφ τ (q.1, Γ q.2)) := by
    rw [Z.left_inv hq]; exact hd₂
  have h := (HasMFDerivAt.comp (Z q) (HasMFDerivAt.comp (Z.symm (Z q)) hd₂' hd₁') hd₃).mfderiv
  have hF : ∀ u : (Fin d → ℂ) × (ℂ × ℂ),
      mfderiv 𝓘(ℝ, Fin (d + 1 + 1) → ℂ) 𝓘(ℝ, Fin (d + 1 + 1) → ℂ)
        (zoneMap f hW hd φ hU hUφ τ Γ) (Z q) (zoneDeriv f hW hd φ hU hUφ τ q u) =
      zoneDeriv f hW hd φ hU hUφ τ (q.1, Γ q.2) (u.1, (1 + N q) u.2) := fun u =>
    (ContinuousLinearMap.ext_iff.1 h _).trans (by
      show zoneDeriv f hW hd φ hU hUφ τ (q.1, Γ q.2) ((chartDerivInv (zoneModel d)
        (Fin (d + 1 + 1) → ℂ) Z.symm (Z q) 
          (chartDeriv (zoneModel d) (Fin (d + 1 + 1) → ℂ) Z q u)).1,
        (1 + N q) (chartDerivInv (zoneModel d) (Fin (d + 1 + 1) → ℂ) Z.symm (Z q)
          (chartDeriv (zoneModel d) (Fin (d + 1 + 1) → ℂ) Z q u)).2) = _
      rw [(chartDeriv_inverse hZ hZ' hq).1 u])
  obtain ⟨u, rfl⟩ : ∃ u, zoneDeriv f hW hd φ hU hUφ τ q u = v :=
    ⟨_, (chartDeriv_inverse hZ hZ' hq).2 v⟩
  obtain ⟨u₁, u₂⟩ := u
  rw [zonePath_apply f hW hd φ hU hUφ τ hf hf' hφ hφ' hτ hτ' s hq, hF, hF, hval]
  refine Eq.trans ?_ (hJ.2.1 s hs _ (hZV hΓq) _).symm
  rw [← zoneDeriv_smul_I f hW hd φ hU hUφ τ hf hf' hφ' hτ hΓq]
  exact congrArg _ (Prod.ext rfl (ContinuousLinearMap.ext_iff.1 (one_add_mul_conjI hu) u₂))

end FloerAnalysis.Stab
