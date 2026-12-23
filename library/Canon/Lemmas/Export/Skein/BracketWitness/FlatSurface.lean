import Canon.Export.Skein.StateBracket
import Canon.Lemmas.Export.Skein.BracketWitness.Values
import Canon.Lemmas.Export.Skein.FlatLift
import Canon.Lemmas.Skein.Fibred.Section
import Canon.Lemmas.Skein.Fibred.ShadowUnique

/-!
# Flat lifts of curves of a surface, as diagrams

Over an oriented surface `F` without boundary a system of disjoint circles is lifted to bands in
the level `1/2` of `F × ℝ`.  The diagram of this link is the system itself, without crossings, the
half-twist number is `0`, and no circle is one-sided.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Export.BracketWitness

open Skein Skein.Fibred Skein.SurfaceDiagram Diagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A band of the surface read in a smooth plane chart has an invertible differential. -/
theorem injective_fderiv_chart_band {n : ℕ} {b : Fin n → ℝ × ℝ → F}
    (hb : IsBandFamily (𝓡∂ 2) b) {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : IsSmoothChart (𝓡 2) e) {i : Fin n} {x : ℝ × ℝ} (ht : |x.2| ≤ 1)
    (hx : b i x ∈ e.source) :
    ContDiffAt ℝ ∞ (fun z => e (b i z)) x ∧
      Function.Injective (fderiv ℝ (fun z => e (b i z)) x) := by
  have he' : ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ e (b i x) :=
    (he.1 _ hx).contMDiffAt (e.open_source.mem_nhds hx)
  have hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun z => e (b i z)) x :=
    he'.comp x (hb.1 i).contMDiffAt
  refine ⟨contMDiffAt_iff_contDiffAt.1 hf, fun u v huv => ?_⟩
  have hs : ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ e.symm (e (b i x)) :=
    (he.2 _ (e.map_source hx)).contMDiffAt (e.open_target.mem_nhds (e.map_source hx))
  have heq : (e.symm ∘ fun z => e (b i z)) =ᶠ[𝓝 x] b i :=
    ((hb.1 i).continuous.continuousAt.eventually (e.open_source.mem_nhds hx)).mono
      fun z hz => e.left_inv hz
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 2) (I'' := 𝓡∂ 2) x
    (g := e.symm) (f := fun z => e (b i z))
    (hs.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [heq.mfderiv_eq, mfderiv_eq_fderiv (f := fun z => e (b i z))] at hcomp
  refine hb.2.2.1 i x.1 x.2 ht ?_
  show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (b i) x u = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (b i) x v
  rw [hcomp]
  exact congrArg (mfderiv (𝓡 2) (𝓡∂ 2) e.symm (e (b i x))) huv

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocities along and across a band, read in a chart, have nonzero determinant. -/
theorem planeDet_band_ne_zero {n : ℕ} {b : Fin n → ℝ × ℝ → F}
    (hb : IsBandFamily (𝓡∂ 2) b) {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : IsSmoothChart (𝓡 2) e) {i : Fin n} {s : ℝ} (hx : b i (s, 0) ∈ e.source) :
    planeDet (deriv (fun s => e (b i (s, 0))) s) (deriv (fun t => e (b i (s, t))) 0) ≠ 0 := by
  obtain ⟨hf, hinj⟩ := injective_fderiv_chart_band hb he (x := (s, 0)) (by simp) hx
  have hL := (hf.differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun s => e (b i (s, 0)))
      (fderiv ℝ (fun z => e (b i z)) (s, 0) (1, 0)) s :=
    HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (u, (0 : ℝ))) s hL
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
  have h2 : HasDerivAt (fun t => e (b i (s, t)))
      (fderiv ℝ (fun z => e (b i z)) (s, 0) (0, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (s, u)) 0 hL
      ((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id 0))
  rw [h1.deriv, h2.deriv]
  refine planeDet_ne_zero_of_linearIndependent (LinearIndependent.pair_iff.2 fun a c h => ?_)
  rw [← map_smul, ← map_smul, ← map_add] at h
  have := hinj (h.trans (map_zero _).symm)
  simpa [Prod.ext_iff] using this

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The images of the open half strips of a band are open. -/
theorem isOpen_image_band {n : ℕ} {b : Fin n → ℝ × ℝ → F} (hb : IsBandFamily (𝓡∂ 2) b)
    (hc : ∀ y : F, ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      IsSmoothChart (𝓡 2) e ∧ y ∈ e.source)
    (i : Fin n) {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hW' : ∀ z ∈ W, |z.2| ≤ 1) :
    IsOpen (b i '' W) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, he, hy⟩ := hc (b i x)
  obtain ⟨hf, hinj⟩ := injective_fderiv_chart_band hb he (hW' x hx) hy
  have hsurj : Function.Surjective (fderiv ℝ (fun z => e (b i z)) x).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj
  have hmap := (hf.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 hsurj)
  have heq : (e.symm ∘ fun z => e (b i z)) =ᶠ[𝓝 x] b i :=
    ((hb.1 i).continuous.continuousAt.eventually (e.open_source.mem_nhds hy)).mono
      fun z hz => e.left_inv hz
  have h : map (b i) (𝓝 x) = 𝓝 (b i x) := by
    rw [← map_congr heq, ← Filter.map_map, hmap, e.symm.map_nhds_eq (e.map_source hy),
      e.left_inv hy]
  rw [← h]
  exact image_mem_map (hW.mem_nhds hx)

/-- **Flat lifts are diagrams.**  Disjoint circles of an oriented surface without boundary have
a flat lift whose diagram is their union, without crossings, with half-twist number `0`, and
none of them is one-sided. -/
theorem exists_flat_diagram [T2Space F] [BoundarylessManifold (𝓡∂ 2) F]
    (o : Manifold.Orientation (𝓡∂ 2) F) {C : Set F} (hC : Surface.IsSmoothMulticurve C) :
    ∃ (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)) (n : ℕ)
      (b : Fin n → ℝ × ℝ → F × ℝ) (D : SurfaceDiagram (∅ : Set F)),
      (L : Set (F × ℝ)) ⊆ univ ×ˢ {1 / 2} ∧
      IsRegularProjection (thickenedOrientation o) Prod.fst L b ∧
      IsLinkDiagramOver (thickenedOrientation o) Prod.fst (fun i t => b i (t, 0)) D ∧
      IsFramingHalfTwists (thickenedOrientation o) Prod.fst b 0 ∧
      D.crossings = ∅ ∧ D.carrier = C ∧ oneSidedCircles C = ∅ := by
  obtain ⟨n, c, hc, hd, rfl⟩ := hC
  obtain ⟨b, hb, hbc⟩ := exists_isBandFamily_range_eq o (fun i => (hc i).1) hd
  set g : Fin n → ℝ × ℝ → F × ℝ := fun i z => (b i z, 1 / 2)
  have hg : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g := isBandFamily_levelCopy hb _
  have hp : IsSmoothlyFibred (thickenedOrientation o) (Prod.fst : F × ℝ → F) :=
    isSmoothlyFibred_thickened (finrank_euclideanSpace_fin) o (Diffeomorph.refl (𝓡∂ 2) F ∞)
  have hcharts : ∀ y : F, ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      IsSmoothChart (𝓡 2) e ∧ y ∈ e.source := fun y => by
    obtain ⟨e, ψ, h, hy⟩ := hp.1 (y, 0) BoundarylessManifold.isInteriorPoint
    exact ⟨e, hp.2 e ψ h, hy⟩
  have hinj : ∀ i j s s', b i (s, 0) = b j (s', 0) → i = j ∧ ∃ k : ℤ, s' = s + k :=
    fun i j s s' h =>
      let h' := hb.2.2.2.1 i j s 0 s' 0 (by simp) (by simp) h
      ⟨h'.1, h'.2.2⟩
  have hcore := isCoreSystem_of_isBandFamily hg
  have hdet : ∀ e ψ, IsFibreChart (thickenedOrientation o) Prod.fst e ψ → ∀ i s,
      (g i (s, 0)).1 ∈ e.source → twistDet Prod.fst e g i s ≠ 0 :=
    fun e ψ h i s hs => planeDet_band_ne_zero hb (hp.2 e ψ h) hs
  have hreg : IsRegularOver (thickenedOrientation o) Prod.fst (fun i s => g i (s, 0)) univ := by
    refine ⟨fun e ψ h i s _ hs h0 => hdet e ψ h i s hs ?_,
      fun e ψ h i j s s' _ _ hij hne => absurd (hinj i j s s' hij) hne,
      fun i j k s s' s'' _ hij _ => Or.inl (hinj i j s s' hij)⟩
    simp only [twistDet, h0]
    simp [planeDet]
  obtain ⟨D, hD⟩ := exists_isShadowDiagram hp hcore hreg
  have h0 : crossingSet (Prod.fst : F × ℝ → F) (fun i s => g i (s, 0)) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun y ⟨i, j, s, s', h1, h2, hne⟩ =>
      hne (hinj i j s s' (h1.trans h2.symm))
  have hgerm : IsRegularGerm (thickenedOrientation o) Prod.fst g :=
    ⟨hg.isBandGerm, hreg, fun e ψ h i s hs hz => absurd hz (hdet e ψ h i s hs)⟩
  have hnum : IsHalfTwistNumber (thickenedOrientation o) Prod.fst g 0 :=
    ⟨∅, fun _ => 0, fun x => iff_of_false (Finset.notMem_empty x)
      fun ⟨_, e, ψ, h, hs, hz⟩ => hdet e ψ h x.1 x.2 hs hz,
      fun x hx => absurd hx (Finset.notMem_empty x), by simp⟩
  let L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ) := ⟨bandSet g, n, g, hg, rfl⟩
  obtain ⟨hr, hh⟩ := presented_of_germ (L := L) hp hg rfl hgerm hnum
  have hcar : D.carrier = ⋃ i, c i := by
    rw [hD.1]
    ext y
    simp only [mem_iUnion, mem_ofPred_eq, ← hbc, mem_range]
    exact Iff.rfl
  refine ⟨L, n, g, D, ?_, hr, linkDiagram_of_shadow hr hD, hh,
    hD.crossings_eq_empty hp hcore hreg h0, hcar, eq_empty_iff_forall_notMem.2 ?_⟩
  · rintro x ⟨i, s, t, -, rfl⟩
    exact ⟨trivial, rfl⟩
  rintro K ⟨⟨x, hx, rfl⟩, hK⟩
  obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
  have hcpt : ∀ j, IsCompact (c j) := fun j => by
    rw [← hbc j]
    exact Function.Periodic.compact_of_continuous (c := (1 : ℝ)) (fun s => hb.2.1 j s 0)
      one_ne_zero ((hb.1 j).continuous.comp (by fun_prop))
  have hcomp : connectedComponentIn (⋃ j, c j) x ⊆ c i := by
    intro y hy
    by_contra hyi
    have hy' : y ∈ ⋃ j ∈ ({i}ᶜ : Set (Fin n)), c j := by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
      exact mem_biUnion (fun hji => hyi (by rwa [mem_singleton_iff.1 hji] at hj)) hj
    obtain ⟨z, -, hzi, hzo⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
      (c i) (⋃ j ∈ ({i}ᶜ : Set (Fin n)), c j) (hcpt i).isClosed
      ((toFinite _).isClosed_biUnion fun j _ => (hcpt j).isClosed)
      (fun z hz => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hz)
        by_cases hji : j = i
        · exact Or.inl (hji ▸ hj)
        · exact Or.inr (mem_biUnion hji hj))
      ⟨x, mem_connectedComponentIn hx, hxi⟩ ⟨y, hy, hy'⟩
    obtain ⟨j, hji, hzj⟩ := mem_iUnion₂.1 hzo
    exact disjoint_left.1 (hd (fun h : i = j => hji h.symm)) hzi hzj
  set W : Set (ℝ × ℝ) := univ ×ˢ Ioo (-1) 1
  have hW : ∀ z ∈ W, |z.2| ≤ 1 := fun z hz => abs_le.2 ⟨hz.2.1.le, hz.2.2.le⟩
  refine hK ⟨b i '' W, isOpen_image_band hb hcharts i (isOpen_univ.prod isOpen_Ioo) hW, ?_,
    ⟨⟨_, mem_image_of_mem _ (show ((0 : ℝ), (0 : ℝ)) ∈ W by simp [W])⟩,
      (isPreconnected_univ.prod isPreconnected_Ioo).image _ (hb.1 i).continuous.continuousOn⟩,
    fun hpre => ?_⟩
  · intro y hy
    obtain ⟨s, rfl⟩ := (hbc i).symm.subset (hcomp hy)
    exact ⟨(s, 0), by simp [W], rfl⟩
  have hu : IsOpen (b i '' (univ ×ˢ Ioo 0 1)) := isOpen_image_band hb hcharts i
    (isOpen_univ.prod isOpen_Ioo) fun z hz => abs_le.2 ⟨by linarith [hz.2.1], hz.2.2.le⟩
  have hv : IsOpen (b i '' (univ ×ˢ Ioo (-1) 0)) := isOpen_image_band hb hcharts i
    (isOpen_univ.prod isOpen_Ioo) fun z hz => abs_le.2 ⟨hz.2.1.le, by linarith [hz.2.2]⟩
  have hmem : ∀ t ∈ Ioo (-1 : ℝ) 1, t ≠ 0 →
      b i (0, t) ∈ b i '' W \ connectedComponentIn (⋃ j, c j) x := fun t ht h0t => by
    refine ⟨⟨_, ⟨trivial, ht⟩, rfl⟩, fun h => ?_⟩
    obtain ⟨s, hs⟩ := (hbc i).symm.subset (hcomp h)
    exact h0t (hb.2.2.2.1 i i s 0 0 t (by simp) (abs_le.2 ⟨ht.1.le, ht.2.le⟩) hs).2.1.symm
  have hcore' : ∀ s, b i (s, 0) ∈ connectedComponentIn (⋃ j, c j) x := fun s => by
    have hpc : IsPreconnected (c i) := by
      rw [← hbc i]
      exact isPreconnected_range ((hb.1 i).continuous.comp (by fun_prop))
    exact hpc.subset_connectedComponentIn hxi (subset_iUnion c i) ((hbc i).subset ⟨s, rfl⟩)
  obtain ⟨y, -, ⟨z, hz, rfl⟩, ⟨z', hz', hzz⟩⟩ := hpre _ _ hu hv
    (fun y ⟨⟨z, hz, hzy⟩, hy⟩ => by
      subst hzy
      rcases lt_trichotomy z.2 0 with h | h | h
      · exact Or.inr ⟨z, ⟨trivial, hz.2.1, h⟩, rfl⟩
      · exact absurd (by rw [← Prod.eta z, h]; exact hcore' z.1) hy
      · exact Or.inl ⟨z, ⟨trivial, h, hz.2.2⟩, rfl⟩)
    ⟨_, hmem (1 / 2) (by norm_num) (by norm_num), ⟨_, ⟨trivial, by norm_num⟩, rfl⟩⟩
    ⟨_, hmem (-1 / 2) (by norm_num) (by norm_num), ⟨_, ⟨trivial, by norm_num⟩, rfl⟩⟩
  have := (hb.2.2.2.1 i i z'.1 z'.2 z.1 z.2
    (abs_le.2 ⟨hz'.2.1.le, by linarith [hz'.2.2]⟩)
    (abs_le.2 ⟨by linarith [hz.2.1], hz.2.2.le⟩) (by simpa using hzz)).2.1
  linarith [hz.2.1, hz'.2.2]

end Export.BracketWitness
