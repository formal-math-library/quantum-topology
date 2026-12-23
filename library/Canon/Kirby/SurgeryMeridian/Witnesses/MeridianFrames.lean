/-
Loops of frames moved along curves in the exterior of a link.
-/
import Canon.Kirby.SurgeryMeridian
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Knot.TubeTopology
import Canon.Manifold.Models.SphereFramesThree

/-!
# Meridian values read on homotopic curves

Let the map `g` of the exterior be smooth there and preserve orientation.  A loop of frames of the
sphere over a curve moves along a homotopy of the curve inside the exterior, and so does its image
under the differential of `g`.  So the values of classes and of spin structures on the meridians
may be read on any curve freely homotopic to the meridian in the exterior.

## Main results

* `Kirby.isMeridianClassValue_iff_of_homotopy`: values of classes of the manifold.
* `Manifold.GeneralisedSpinStructure.isMeridianValue_iff_of_homotopy`: values of generalised spin
  structures.
-/

open scoped Manifold ContDiff
open Metric Module

noncomputable section

namespace Manifold.OrientedFrameBundle

/-- A differentiable map that preserves orientation on a set carries a continuous family of
positive frames based in the set to one. -/
theorem exists_imageFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' 1 M'] {o : Orientation I M} {o' : Orientation I' M'} {f : M → M'} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I I' 1 f U) (hpres : ∀ x ∈ U, o.PreservesAt o' f x)
    {X : Type*} [TopologicalSpace X] (Γ : C(X, OrientedFrameBundle o))
    (hΓ : ∀ x, (Γ x).1.1 ∈ U) :
    ∃ Γ' : C(X, OrientedFrameBundle o'), ∀ x, (Γ' x).1.1 = f (Γ x).1.1 ∧
      ∀ i, (Γ' x).1.2 i = tangentMap I I' f ((Γ x).1.2 i) := by
  have hmem : ∀ x, IsOrientedFrame o'
      (f (Γ x).1.1, fun i => tangentMap I I' f ((Γ x).1.2 i)) := fun x => by
    obtain ⟨b, hb, hv⟩ := (Γ x).2
    obtain ⟨A, hA, hAo⟩ := hpres _ (hΓ x)
    refine ⟨(b.map A).reindex (finCongr rfl), ?_, fun i => ?_⟩
    · rw [Basis.orientation_reindex, Basis.orientation_map, hb]
      exact hAo
    · show tangentMap I I' f ((Γ x).1.2 i) = _
      rw [hv, Basis.reindex_apply, Basis.map_apply, hA]
      rfl
  have hcont : ∀ i, Continuous fun x => tangentMap I I' f ((Γ x).1.2 i) := fun i => by
    have h1 := hf.continuousOn_tangentMapWithin le_rfl hU.uniqueMDiffOn
    have h2 : ∀ x, ((Γ x).1.2 i).1 ∈ U := fun x => by
      rw [← OrientedFrameBundle.totalSpaceMk_vec (Γ x) i]
      exact hΓ x
    refine (h1.comp_continuous ((continuous_apply i).comp
      (continuous_snd.comp (continuous_subtype_val.comp Γ.continuous))) h2).congr fun x => ?_
    exact tangentMapWithin_eq_tangentMap (hU.uniqueMDiffOn _ (h2 x))
      (((hf _ (h2 x)).contMDiffAt (hU.mem_nhds (h2 x))).mdifferentiableAt one_ne_zero)
  exact ⟨⟨fun x => ⟨_, hmem x⟩, ((hf.continuousOn.comp_continuous
    (continuous_fst.comp (continuous_subtype_val.comp Γ.continuous)) hΓ).prodMk
      (continuous_pi hcont)).subtype_mk _⟩, fun x => ⟨rfl, fun i => rfl⟩⟩

/-- An image loop is determined by the loop and the map. -/
theorem IsImageLoop.eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' 1 M'] {o : Orientation I M} {o' : Orientation I' M'} {f : M → M'}
    {γ : C(Circle, OrientedFrameBundle o)} {δ δ' : C(Circle, OrientedFrameBundle o')}
    (h : IsImageLoop f γ δ) (h' : IsImageLoop f γ δ') : δ = δ' :=
  ContinuousMap.ext fun z => Subtype.ext (Prod.ext ((h z).1.trans (h' z).1.symm)
    (funext fun i => ((h z).2 i).trans ((h' z).2 i).symm))

open ClosedBall ClosedBall.SphereFrames in
/-- A loop of frames of the 3-sphere moves along a homotopy of its curve: in two steps, the first
over the curve itself. -/
theorem exists_frameHomotopy (γ : C(Circle, OrientedFrameBundle (sphereOrientation 3)))
    (K : C(unitInterval × Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hK : ∀ z, (γ z).1.1 = K (0, z)) :
    ∃ H₁ H₂ : C(unitInterval × Circle, OrientedFrameBundle (sphereOrientation 3)),
      (∀ z, H₁ (0, z) = γ z) ∧ (∀ z, H₁ (1, z) = H₂ (0, z)) ∧
        (∀ s z, (H₁ (s, z)).1.1 = K (0, z)) ∧ ∀ s z, (H₂ (s, z)).1.1 = K (s, z) := by
  let e := sphereFrameHomeomorph 3
  let w : C(unitInterval × Circle, SphereFrames 3) :=
    ⟨fun p => e (γ p.2), e.continuous.comp (γ.continuous.comp continuous_snd)⟩
  let G : C(unitInterval × Circle, SphereFrames 3) :=
    ⟨fun p => ⟨(1 - (p.1 : ℝ)) • (w p : Fin 4 → EuclideanSpace ℝ (Fin 4)) +
      (p.1 : ℝ) • InnerProductSpace.gramSchmidtNormed ℝ
        (w p : Fin 4 → EuclideanSpace ℝ (Fin 4)),
      lineMap_gramSchmidtNormed_mem (n := 3) (w p).2 p.1.2.1 p.1.2.2⟩,
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp w.continuous)).add
        ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp
          ((PositiveFrames.orthonormalize 4).continuous.comp
            ((toPositiveFrames 3).continuous.comp w.continuous))))).subtype_mk _⟩
  have hpt : ∀ p, point (w p) = K (0, p.2) := fun p => hK p.2
  have hbase : ∀ v : SphereFrames 3, ((e.symm v).1.1) = point v := fun _ => rfl
  refine ⟨⟨fun p => e.symm (G p), e.symm.continuous.comp G.continuous⟩,
    ⟨fun p => e.symm (ofPair ((toPair (w p)).1, K p)),
      e.symm.continuous.comp (ofPair.continuous.comp
        (((continuous_fst.comp toPair.continuous).comp w.continuous).prodMk K.continuous))⟩,
    fun z => ?_, fun z => ?_, fun s z => ?_, fun s z => ?_⟩
  · refine (congrArg e.symm ?_).trans (e.symm_apply_apply (γ z))
    exact Subtype.ext (by simp [G, w])
  · refine congrArg e.symm ?_
    have h : (((toPair (w (0, z))).1, K (0, z))) = toPair (w (1, z)) := Prod.ext rfl (hpt (1, z)).symm
    refine Subtype.ext ?_
    show _ = (ofPair _ : Fin 4 → EuclideanSpace ℝ (Fin 4))
    rw [h, coe_ofPair_toPair]
    change (1 - ((1 : unitInterval) : ℝ)) • _ + ((1 : unitInterval) : ℝ) • _ = _
    simp
  · refine (hbase _).trans ((Subtype.ext ?_).trans (hpt (s, z)))
    show (1 - (s : ℝ)) • (w (s, z) : Fin 4 → EuclideanSpace ℝ (Fin 4)) 0 + (s : ℝ) •
      InnerProductSpace.gramSchmidtNormed ℝ (w (s, z) : Fin 4 → EuclideanSpace ℝ (Fin 4)) 0 = _
    rw [SphereFrames.gramSchmidtNormed_zero (w (s, z)).2.2.1, ← add_smul, sub_add_cancel, one_smul]
    rfl
  · exact (hbase _).trans (congrArg Prod.snd (toPair_ofPair _))

end Manifold.OrientedFrameBundle

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A point of the tube at a distance greater than one from the core is outside the closed tube. -/
theorem apply_notMem_closedTube_of_one_lt (T : Tube L) (i : Fin n) {w : ℂ} (hw : 1 < ‖w‖) :
    T i (0, w) ∉ T.closedTube := fun hm => by
  obtain ⟨j, ⟨t, v⟩, ⟨-, hv⟩, he⟩ := Set.mem_iUnion.1 hm
  rw [mem_closedBall_zero_iff, (T.injective he).2.1] at hv
  exact absurd hv (not_le.2 hw)

end Knot.Tube

namespace Kirby

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The value of a class may be read on any curve to which the positive meridian is freely
homotopic in the exterior, where the map of the exterior is continuous. -/
theorem isMeridianClassValue_iff_of_homotopy {M : Type*} [TopologicalSpace M] {x₀ : M}
    {G : Type*} [CommGroup G] (h : FundamentalGroup M x₀ →* G)
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {T : Knot.Tube L} {i : Fin n} {a : G}
    (hg : ContinuousOn g T.closedTubeᶜ)
    (K : C(unitInterval × Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (h0 : ∀ z, K (0, z) = T.positiveMeridian i z) (hK : ∀ p, K p ∉ T.closedTube) :
    (∃ (γ : C(Circle, M)) (u : FundamentalGroup M x₀),
        (∀ z, γ z = g (K (1, z))) ∧ FundamentalGroup.RepresentsLoop u γ ∧ h u = a) ↔
      IsMeridianClassValue h g T i a := by
  let F : C(unitInterval × Circle, M) :=
    ⟨fun p => g (K p), hg.comp_continuous K.continuous hK⟩
  let f : unitInterval → C(Circle, M) := fun s => F.comp ((ContinuousMap.const _ s).prodMk (.id _))
  have hF : (f 0).Homotopic (f 1) := ⟨⟨F, fun _ => rfl, fun _ => rfl⟩⟩
  constructor
  · rintro ⟨γ, u, hγ, hu, ha⟩
    obtain rfl : γ = f 1 := ContinuousMap.ext hγ
    exact ⟨f 0, u, fun z => congrArg g (h0 z), hu.of_homotopic hF.symm, ha⟩
  · rintro ⟨γ, u, hγ, hu, ha⟩
    obtain rfl : γ = f 0 := ContinuousMap.ext fun z => (hγ z).trans (congrArg g (h0 z)).symm
    exact ⟨f 1, u, fun z => rfl, hu.of_homotopic hF, ha⟩

end Kirby

namespace Manifold.GeneralisedSpinStructure

open OrientedFrameBundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Orientation (𝓡 3) M}

/-- A loop of frames over one end of a homotopy inside the set and its image are freely homotopic
to a loop over the other end and its image. -/
theorem exists_homotopic_over {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓡 3) (𝓡 3) 1 g U)
    (hpres : ∀ x ∈ U, (sphereOrientation 3).PreservesAt o g x)
    (K : C(unitInterval × Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hKU : ∀ p, K p ∈ U)
    {γ : C(Circle, OrientedFrameBundle (sphereOrientation 3))}
    {γ' : C(Circle, OrientedFrameBundle o)} (hγ : ∀ z, (γ z).1.1 = K (0, z))
    (hi : IsImageLoop g γ γ') :
    ∃ (δ : C(Circle, OrientedFrameBundle (sphereOrientation 3)))
      (δ' : C(Circle, OrientedFrameBundle o)), (∀ z, (δ z).1.1 = K (1, z)) ∧
        IsImageLoop g δ δ' ∧ γ.Homotopic δ ∧ γ'.Homotopic δ' := by
  obtain ⟨H₁, H₂, h10, h12, hb1, hb2⟩ := exists_frameHomotopy γ K hγ
  obtain ⟨H₁', h1'⟩ := exists_imageFamily hU hg hpres H₁ fun p => hb1 p.1 p.2 ▸ hKU _
  obtain ⟨H₂', h2'⟩ := exists_imageFamily hU hg hpres H₂ fun p => hb2 p.1 p.2 ▸ hKU _
  have e1 : H₁.curry 0 = γ := ContinuousMap.ext h10
  have e2 : H₁.curry 1 = H₂.curry 0 := ContinuousMap.ext h12
  have hi' : IsImageLoop g γ (H₁'.curry 0) := by
    rw [← e1]
    exact fun z => h1' (0, z)
  have hm : IsImageLoop g (H₁.curry 1) (H₂'.curry 0) := by
    rw [e2]
    exact fun z => h2' (0, z)
  have hn : IsImageLoop g (H₁.curry 1) (H₁'.curry 1) := fun z => h1' (1, z)
  have e2' : H₁'.curry 1 = H₂'.curry 0 := hn.eq hm
  have k1 : (H₁.curry 0).Homotopic (H₁.curry 1) := ⟨⟨H₁, fun _ => rfl, fun _ => rfl⟩⟩
  have k2 : (H₂.curry 0).Homotopic (H₂.curry 1) := ⟨⟨H₂, fun _ => rfl, fun _ => rfl⟩⟩
  have k1' : (H₁'.curry 0).Homotopic (H₁'.curry 1) := ⟨⟨H₁', fun _ => rfl, fun _ => rfl⟩⟩
  have k2' : (H₂'.curry 0).Homotopic (H₂'.curry 1) := ⟨⟨H₂', fun _ => rfl, fun _ => rfl⟩⟩
  rw [e1, e2] at k1
  rw [hi'.eq hi, e2'] at k1'
  exact ⟨H₂.curry 1, H₂'.curry 1, fun z => hb2 1 z, fun z => h2' (1, z), k1.trans k2,
    k1'.trans k2'⟩

variable [ConnectedSpace M] {p₀ : OrientedFrameBundle o} {G : Type*} [CommGroup G] {c : G} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The value of a generalised spin structure may be read on any curve to which the positive
meridian is freely homotopic in the exterior, where the map of the exterior is smooth and
preserves orientation: it is the quotient of the values on a loop of frames over that curve. -/
theorem isMeridianValue_iff_of_homotopy (σ : GeneralisedSpinStructure o p₀ c)
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {T : Knot.Tube L} {i : Fin n} {a : G}
    (hg : ContMDiffOn (𝓡 3) (𝓡 3) 1 g T.closedTubeᶜ)
    (hpres : ∀ x, x ∉ T.closedTube → (sphereOrientation 3).PreservesAt o g x)
    (K : C(unitInterval × Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (h0 : ∀ z, K (0, z) = T.positiveMeridian i z) (hK : ∀ p, K p ∉ T.closedTube) :
    ((∃ (q₀ : OrientedFrameBundle (sphereOrientation 3))
        (σ₀ : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) q₀ →* G),
        IsGeneralisedSpinClass c σ₀ ∧
          ∃ (γ : C(Circle, OrientedFrameBundle (sphereOrientation 3)))
            (γ' : C(Circle, OrientedFrameBundle o)),
            (∀ z, (γ z).1.1 = K (1, z)) ∧ IsImageLoop g γ γ' ∧
              (∃ u : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) q₀,
                FundamentalGroup.RepresentsLoop u γ) ∧
              ∃ u' : FundamentalGroup (OrientedFrameBundle o) p₀,
                FundamentalGroup.RepresentsLoop u' γ') ∧
      ∀ (q₀ : OrientedFrameBundle (sphereOrientation 3))
        (σ₀ : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) q₀ →* G),
        IsGeneralisedSpinClass c σ₀ →
          ∀ (γ : C(Circle, OrientedFrameBundle (sphereOrientation 3)))
            (γ' : C(Circle, OrientedFrameBundle o)),
            (∀ z, (γ z).1.1 = K (1, z)) → IsImageLoop g γ γ' →
              ∀ (u : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) q₀)
                (u' : FundamentalGroup (OrientedFrameBundle o) p₀),
                FundamentalGroup.RepresentsLoop u γ → FundamentalGroup.RepresentsLoop u' γ' →
                  σ.1 u' = a * σ₀ u) ↔
      σ.IsMeridianValue g T i a := by
  have hU : IsOpen T.closedTubeᶜ := T.isCompact_closedTube.isClosed.isOpen_compl
  let Kr : C(unitInterval × Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨fun p => K (unitInterval.symm p.1, p.2), by fun_prop⟩
  have hr1 : ∀ z, Kr (0, z) = K (1, z) := fun z => by simp [Kr]
  have hr0 : ∀ z, Kr (1, z) = T.positiveMeridian i z := fun z => by simp [Kr, h0]
  have key := @exists_homotopic_over M _ _ _ o g _ hU hg hpres
  constructor
  · rintro ⟨⟨q₀, σ₀, hσ₀, γ, γ', hγ, hi, ⟨u, hu⟩, u', hu'⟩, hall⟩
    obtain ⟨δ, δ', hδ, hj, h1, h2⟩ :=
      key Kr (fun p => hK _) (fun z => (hγ z).trans (hr1 z).symm) hi
    refine ⟨⟨q₀, σ₀, hσ₀, δ, δ', fun z => (hδ z).trans (hr0 z), hj,
      ⟨u, hu.of_homotopic h1⟩, u', hu'.of_homotopic h2⟩, ?_⟩
    intro q τ hτ e e' he hie v v' hv hv'
    obtain ⟨d, d', hd, hid, k1, k2⟩ :=
      key K hK (fun z => (he z).trans (h0 z).symm) hie
    exact hall q τ hτ d d' hd hid v v' (hv.of_homotopic k1) (hv'.of_homotopic k2)
  · rintro ⟨⟨q₀, σ₀, hσ₀, γ, γ', hγ, hi, ⟨u, hu⟩, u', hu'⟩, hall⟩
    obtain ⟨δ, δ', hδ, hj, h1, h2⟩ := key K hK (fun z => (hγ z).trans (h0 z).symm) hi
    refine ⟨⟨q₀, σ₀, hσ₀, δ, δ', hδ, hj,
      ⟨u, hu.of_homotopic h1⟩, u', hu'.of_homotopic h2⟩, ?_⟩
    intro q τ hτ e e' he hie v v' hv hv'
    obtain ⟨d, d', hd, hid, k1, k2⟩ :=
      key Kr (fun p => hK _) (fun z => (he z).trans (hr1 z).symm) hie
    exact hall q τ hτ d d' (fun z => (hd z).trans (hr0 z)) hid v v'
      (hv.of_homotopic k1) (hv'.of_homotopic k2)

end Manifold.GeneralisedSpinStructure

end
