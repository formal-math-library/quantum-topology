import Canon.Geometry.Manifold.Corners
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CornerChartAgreement

section Transition

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

/-- The source of the transition map `φ' ∘ φ⁻¹` is `V = φ(U ∩ U')`, the set on which the printed
definition takes it. -/
theorem transition_source (φ φ' : OpenPartialHomeomorph X (EuclideanQuadrant m)) :
    (φ.symm.trans φ').source = φ '' (φ.source ∩ φ'.source) := by
  rw [OpenPartialHomeomorph.trans_source'', OpenPartialHomeomorph.symm_symm,
    OpenPartialHomeomorph.symm_target]

/-- The inverse of the transition map `φ' ∘ φ⁻¹` is the transition map `φ ∘ φ'⁻¹`. -/
theorem transition_symm (φ φ' : OpenPartialHomeomorph X (EuclideanQuadrant m)) :
    (φ.symm.trans φ').symm = φ'.symm.trans φ := by
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]

/-- Compatibility of charts is symmetric: `φ` is compatible with `φ'` exactly when `φ'` is
compatible with `φ`. -/
theorem cornerCompatible_comm (φ φ' : OpenPartialHomeomorph X (EuclideanQuadrant m)) :
    φ.CornerCompatible φ' ↔ φ'.CornerCompatible φ := by
  unfold OpenPartialHomeomorph.CornerCompatible
  exact and_comm

/-- Two charts are compatible exactly when the transition map `φ' ∘ φ⁻¹` is a bijection from its
source onto the source of `φ ∘ φ'⁻¹`, with inverse `φ ∘ φ'⁻¹` there, and both maps are smooth in
the sense of `EuclideanQuadrant.SmoothOnSubset` on their sources. -/
theorem cornerCompatible_iff_bijOn (φ φ' : OpenPartialHomeomorph X (EuclideanQuadrant m)) :
    φ.CornerCompatible φ' ↔
      BijOn (φ.symm.trans φ') (φ.symm.trans φ').source (φ'.symm.trans φ).source ∧
      InvOn (φ'.symm.trans φ) (φ.symm.trans φ') (φ.symm.trans φ').source
        (φ'.symm.trans φ).source ∧
      EuclideanQuadrant.SmoothOnSubset (φ.symm.trans φ').source (φ.symm.trans φ') ∧
      EuclideanQuadrant.SmoothOnSubset (φ'.symm.trans φ).source (φ'.symm.trans φ) := by
  have hB : BijOn (φ.symm.trans φ') (φ.symm.trans φ').source (φ'.symm.trans φ).source :=
    (φ.symm.trans φ').bijOn
  have hI : InvOn (φ'.symm.trans φ) (φ.symm.trans φ') (φ.symm.trans φ').source
      (φ'.symm.trans φ).source :=
    (φ.symm.trans φ').invOn
  exact ⟨fun h => ⟨hB, hI, h⟩, fun h => h.2.2⟩

/-- The printed notion of a smooth map on a subset `S` of `ℝ^m_+`: the map extends to a map
`F : ℝ^m → ℝ^m` that is smooth on some open set `W` containing `S`. The map is given on `S`
only.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.1.1,
unnumbered. -/
def PrintedSmooth {m : ℕ} (S : Set (EuclideanQuadrant m)) (f : S → EuclideanQuadrant m) : Prop :=
  ∃ W : Set (EuclideanSpace ℝ (Fin m)), IsOpen W ∧ Subtype.val '' S ⊆ W ∧
    ∃ F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m),
      ContDiffOn ℝ ∞ F W ∧ ∀ y : S, F y.1.1 = (f y).1

/-- A map given on a subset `S` of `ℝ^m_+` is smooth in the printed sense exactly when a map on
`ℝ^m_+` that agrees with it on `S` is `EuclideanQuadrant.SmoothOnSubset` on `S`. -/
theorem printedSmooth_iff_smoothOnSubset {S : Set (EuclideanQuadrant m)}
    {f : S → EuclideanQuadrant m} {f' : EuclideanQuadrant m → EuclideanQuadrant m}
    (hf : ∀ y : S, f y = f' y) :
    PrintedSmooth S f ↔ EuclideanQuadrant.SmoothOnSubset S f' := by
  constructor
  · rintro ⟨W, hW, hSW, F, hF, hFf⟩
    exact ⟨W, F, hW, hSW, hF, fun y hy =>
      (hFf ⟨y, hy⟩).trans (congrArg Subtype.val (hf ⟨y, hy⟩))⟩
  · rintro ⟨W, F, hW, hSW, hF, hFf⟩
    exact ⟨W, hW, hSW, F, hF, fun y => (hFf y.1 y.2).trans (congrArg Subtype.val (hf y)).symm⟩

/-- The printed notion of compatible charts: the transition map `φ' ∘ φ⁻¹` on the image under
`φ` of the overlap of the two sources is smooth with smooth inverse. The composite is a
bijection `e` from `V` onto its image whose underlying map is `φ' ∘ φ⁻¹`, and `e` and its
inverse are smooth in the printed sense (`PrintedSmooth`).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.1.1,
unnumbered. -/
def PrintedCompatible (φ φ' : OpenPartialHomeomorph X (EuclideanQuadrant m)) : Prop :=
  ∃ e : φ '' (φ.source ∩ φ'.source) ≃ (φ' ∘ φ.symm) '' (φ '' (φ.source ∩ φ'.source)),
    (∀ y, (e y).1 = φ' (φ.symm y.1)) ∧
    PrintedSmooth (φ '' (φ.source ∩ φ'.source)) (fun y => (e y).1) ∧
    PrintedSmooth ((φ' ∘ φ.symm) '' (φ '' (φ.source ∩ φ'.source))) (fun z => (e.symm z).1)

/-- The module's compatibility of charts is the printed one: `φ` and `φ'` are
`OpenPartialHomeomorph.CornerCompatible` exactly when `φ' ∘ φ⁻¹ : φ(U ∩ U') → ℝ^m_+` is a
diffeomorphism onto its image in the printed sense. -/
theorem cornerCompatible_iff_printedCompatible
    (φ φ' : OpenPartialHomeomorph X (EuclideanQuadrant m)) :
    φ.CornerCompatible φ' ↔ PrintedCompatible φ φ' := by
  have hV : (φ.symm.trans φ').source = φ '' (φ.source ∩ φ'.source) := transition_source φ φ'
  have hTV : (φ' ∘ φ.symm) '' (φ '' (φ.source ∩ φ'.source)) = (φ'.symm.trans φ).source := by
    rw [← hV]
    exact (φ.symm.trans φ').image_source_eq_target
  have hinv : ∀ e : φ '' (φ.source ∩ φ'.source) ≃ (φ' ∘ φ.symm) '' (φ '' (φ.source ∩ φ'.source)),
      (∀ y, (e y).1 = φ' (φ.symm y.1)) → ∀ z, (e.symm z).1 = (φ'.symm.trans φ) z.1 := by
    intro e he z
    have h1 : (e (e.symm z)).1 = z.1 := by rw [e.apply_symm_apply]
    rw [he] at h1
    have hs : (e.symm z).1 ∈ (φ.symm.trans φ').source := by
      rw [hV]
      exact (e.symm z).2
    calc (e.symm z).1 = (φ.symm.trans φ').symm ((φ.symm.trans φ') (e.symm z).1) :=
          ((φ.symm.trans φ').left_inv hs).symm
      _ = (φ'.symm.trans φ) z.1 := by rw [← h1]; rfl
  constructor
  · rintro ⟨h1, h2⟩
    have hinj : InjOn (φ' ∘ φ.symm) (φ '' (φ.source ∩ φ'.source)) := by
      rw [← hV]
      exact (φ.symm.trans φ').injOn
    refine ⟨BijOn.equiv _ hinj.bijOn_image, fun y => rfl, ?_, ?_⟩
    · refine (printedSmooth_iff_smoothOnSubset (f' := φ.symm.trans φ') (fun y => rfl)).2 ?_
      rw [← hV]
      exact h1
    · refine (printedSmooth_iff_smoothOnSubset (f' := φ'.symm.trans φ)
        (hinv _ (fun y => rfl))).2 ?_
      rw [hTV]
      exact h2
  · rintro ⟨e, he, h1, h2⟩
    have h1' := (printedSmooth_iff_smoothOnSubset (f' := φ.symm.trans φ') he).1 h1
    have h2' := (printedSmooth_iff_smoothOnSubset (f' := φ'.symm.trans φ) (hinv e he)).1 h2
    rw [← hV] at h1'
    rw [hTV] at h2'
    exact ⟨h1', h2'⟩

end Transition

section Index

variable {m : ℕ}

/-- The directions at a point `p` of `ℝ^m` that keep every vanishing coordinate of `p` at zero:
the vectors `v` with `v i = 0` whenever `p i = 0`. -/
def freeDirections (p : EuclideanSpace ℝ (Fin m)) : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  LinearMap.ker (LinearMap.pi fun j : {i : Fin m // p i = 0} => EuclideanSpace.projₗ (𝕜 := ℝ) j.1)

/-- Membership in `freeDirections p`: the coordinates of `v` vanish where those of `p` do. -/
theorem mem_freeDirections {p v : EuclideanSpace ℝ (Fin m)} :
    v ∈ freeDirections p ↔ ∀ i, p i = 0 → v i = 0 := by
  simp [freeDirections, funext_iff]

/-- The dimension of `freeDirections p` is `m` less the number of vanishing coordinates of `p`. -/
theorem finrank_freeDirections_add (p : EuclideanSpace ℝ (Fin m)) :
    Module.finrank ℝ (freeDirections p) + (Finset.univ.filter fun i : Fin m => p i = 0).card =
      m := by
  have hsurj : Function.Surjective
      (LinearMap.pi fun j : {i : Fin m // p i = 0} => EuclideanSpace.projₗ (𝕜 := ℝ) j.1) := by
    intro w
    refine ⟨WithLp.toLp 2 fun i => if h : p i = 0 then w ⟨i, h⟩ else 0, ?_⟩
    funext j
    simp [j.2]
  have h := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.pi fun j : {i : Fin m // p i = 0} => EuclideanSpace.projₗ (𝕜 := ℝ) j.1)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    finrank_euclideanSpace_fin, Fintype.card_subtype] at h
  rw [add_comm]
  exact h

/-- Let `f` be smooth in the sense of `EuclideanQuadrant.SmoothOnSubset` on an open subset `s` of
`ℝ^m_+`, mapping `s` into a set `t` on which `g` is smooth, and let `g` undo `f` on `s`. Then
at each `y ∈ s` the point `f y` has at most as many vanishing coordinates as `y`. -/
theorem card_zero_coords_le {s t : Set (EuclideanQuadrant m)} (hs : IsOpen s)
    {f g : EuclideanQuadrant m → EuclideanQuadrant m}
    (hf : EuclideanQuadrant.SmoothOnSubset s f) (hg : EuclideanQuadrant.SmoothOnSubset t g)
    (hst : MapsTo f s t) (hgf : ∀ z ∈ s, g (f z) = z) {y : EuclideanQuadrant m} (hy : y ∈ s) :
    (Finset.univ.filter fun i : Fin m => (f y).1 i = 0).card ≤
      (Finset.univ.filter fun i : Fin m => y.1 i = 0).card := by
  obtain ⟨W, F, hW, hsW, hF, hFf⟩ := hf
  obtain ⟨W', G, hW', htW', hG, hGg⟩ := hg
  obtain ⟨O, hO, hOs⟩ := isOpen_induced_iff.1 hs
  have hFp : F y.1 = (f y).1 := hFf y hy
  have hline : ∀ v ∈ freeDirections y.1, ∀ᶠ τ : ℝ in 𝓝 0,
      ∃ hz : ∀ i, 0 ≤ (y.1 + τ • v) i, (⟨y.1 + τ • v, hz⟩ : EuclideanQuadrant m) ∈ s := by
    intro v hv
    have hc : Continuous fun τ : ℝ => y.1 + τ • v := by fun_prop
    have hO' : ∀ᶠ τ : ℝ in 𝓝 0, y.1 + τ • v ∈ O := by
      have hyO : y.1 + (0 : ℝ) • v ∈ O := by
        rw [zero_smul, add_zero]
        have hy' : y ∈ Subtype.val ⁻¹' O := hOs ▸ hy
        exact hy'
      exact hc.continuousAt.preimage_mem_nhds (hO.mem_nhds hyO)
    have hpos : ∀ᶠ τ : ℝ in 𝓝 0, ∀ i, 0 ≤ (y.1 + τ • v) i := by
      rw [eventually_all]
      intro i
      by_cases hi : y.1 i = 0
      · exact Eventually.of_forall fun τ => by
          simp [hi, (mem_freeDirections.1 hv) i hi]
      · have h0 : 0 < y.1 i + (0 : ℝ) * v i := by
          simpa using lt_of_le_of_ne (y.2 i) (Ne.symm hi)
        have hci : Continuous fun τ : ℝ => y.1 i + τ * v i := by fun_prop
        exact ((hci.tendsto 0).eventually (lt_mem_nhds h0)).mono fun τ hτ => by
          simpa using hτ.le
    filter_upwards [hO', hpos] with τ h1 h2
    refine ⟨h2, ?_⟩
    rw [← hOs]
    exact h1
  have hpW : y.1 ∈ W := hsW ⟨y, hy, rfl⟩
  have hFd : HasFDerivAt F (fderiv ℝ F y.1) y.1 :=
    ((hF.contDiffAt (hW.mem_nhds hpW)).differentiableAt (by simp)).hasFDerivAt
  have hqW : (f y).1 ∈ W' := htW' ⟨f y, hst hy, rfl⟩
  have hGd : HasFDerivAt G (fderiv ℝ G (f y).1) (f y).1 :=
    ((hG.contDiffAt (hW'.mem_nhds hqW)).differentiableAt (by simp)).hasFDerivAt
  have hlineD : ∀ v, HasDerivAt (fun τ : ℝ => y.1 + τ • v) v 0 := by
    intro v
    simpa using HasDerivAt.const_add y.1 (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) v)
  have hmaps : ∀ v ∈ freeDirections y.1, fderiv ℝ F y.1 v ∈ freeDirections (f y).1 := by
    intro v hv
    rw [mem_freeDirections]
    intro i hi
    have hD : HasDerivAt (fun τ : ℝ => F (y.1 + τ • v) i) (fderiv ℝ F y.1 v i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hFd.comp_hasDerivAt_of_eq 0 (hlineD v) (by simp))
    have hmin : IsLocalMin (fun τ : ℝ => F (y.1 + τ • v) i) 0 := by
      unfold IsLocalMin IsMinFilter
      filter_upwards [hline v hv] with τ hτ
      obtain ⟨hz, hzs⟩ := hτ
      have e1 : F (y.1 + τ • v) = (f ⟨y.1 + τ • v, hz⟩).1 := hFf _ hzs
      show F (y.1 + (0 : ℝ) • v) i ≤ F (y.1 + τ • v) i
      rw [zero_smul, add_zero, hFp, hi, e1]
      exact (f _).2 i
    exact hmin.hasDerivAt_eq_zero hD
  have hinvD : ∀ v ∈ freeDirections y.1, fderiv ℝ G (f y).1 (fderiv ℝ F y.1 v) = v := by
    intro v hv
    have h1 : HasDerivAt (G ∘ F ∘ fun τ : ℝ => y.1 + τ • v)
        (fderiv ℝ G (f y).1 (fderiv ℝ F y.1 v)) 0 :=
      hGd.comp_hasDerivAt_of_eq 0 (hFd.comp_hasDerivAt_of_eq 0 (hlineD v) (by simp))
        (by simp [hFp])
    have h2 : (G ∘ F ∘ fun τ : ℝ => y.1 + τ • v) =ᶠ[𝓝 0] fun τ => y.1 + τ • v := by
      filter_upwards [hline v hv] with τ hτ
      obtain ⟨hz, hzs⟩ := hτ
      have e1 : F (y.1 + τ • v) = (f ⟨y.1 + τ • v, hz⟩).1 := hFf _ hzs
      have e2 : G (f ⟨y.1 + τ • v, hz⟩).1 = (g (f ⟨y.1 + τ • v, hz⟩)).1 := hGg _ (hst hzs)
      show G (F (y.1 + τ • v)) = y.1 + τ • v
      rw [e1, e2, hgf _ hzs]
    exact (h1.congr_of_eventuallyEq h2.symm).unique (hlineD v)
  have hinj : Function.Injective ((fderiv ℝ F y.1).toLinearMap.restrict hmaps) := by
    intro a b hab
    apply Subtype.ext
    have h := congrArg (fun w : freeDirections (f y).1 => fderiv ℝ G (f y).1 w.1) hab
    change fderiv ℝ G (f y).1 (fderiv ℝ F y.1 a.1) = fderiv ℝ G (f y).1 (fderiv ℝ F y.1 b.1) at h
    rwa [hinvD _ a.2, hinvD _ b.2] at h
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have e1 := finrank_freeDirections_add y.1
  have e2 := finrank_freeDirections_add (f y).1
  omega

variable {X : Type*} [TopologicalSpace X]

/-- Compatible charts at a common point have the same index there: if `φ` and `φ'` are
`OpenPartialHomeomorph.CornerCompatible` and `x` lies in both sources, then
`φ.cornerIndex x = φ'.cornerIndex x`. This is the printed remark that the index of a point does
not depend on the choice of chart.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.1.1,
unnumbered. -/
theorem cornerIndex_eq {φ φ' : OpenPartialHomeomorph X (EuclideanQuadrant m)}
    (h : φ.CornerCompatible φ') {x : X} (hx : x ∈ φ.source) (hx' : x ∈ φ'.source) :
    φ.cornerIndex x = φ'.cornerIndex x := by
  have key : ∀ ψ ψ' : OpenPartialHomeomorph X (EuclideanQuadrant m), ψ.CornerCompatible ψ' →
      x ∈ ψ.source → x ∈ ψ'.source → ψ'.cornerIndex x ≤ ψ.cornerIndex x := by
    intro ψ ψ' hc hs hs'
    have hy : ψ x ∈ (ψ.symm.trans ψ').source := by
      rw [transition_source]
      exact mem_image_of_mem _ ⟨hs, hs'⟩
    have hle := card_zero_coords_le (ψ.symm.trans ψ').open_source hc.1 hc.2
      (ψ.symm.trans ψ').mapsTo (fun z hz => (ψ.symm.trans ψ').left_inv hz) hy
    have hxx : (ψ.symm.trans ψ') (ψ x) = ψ' x := by
      show ψ' (ψ.symm (ψ x)) = ψ' x
      rw [ψ.left_inv hs]
    rw [hxx] at hle
    exact hle
  exact le_antisymm (key φ' φ ((cornerCompatible_comm φ φ').1 h) hx' hx) (key φ φ' h hx hx')

end Index

end CornerChartAgreement
