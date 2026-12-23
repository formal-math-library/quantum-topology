/-
Charts of pairs of pants lifted to a model of the piece which contains them.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Surface.PantsModel
import Canon.Lemmas.Topology.ClosedLift
import Canon.Surface.Curve

/-!
# Models of pieces

A model of a piece of a surface is a compact surface with a map which carries its interior
bijectively onto the piece, keeping orientation, and each of its boundary circles injectively
onto a curve of the cut or a boundary circle.  Two boundary circles may have the same image.

A chart of a pair of pants inside the piece lifts to the model: on the interior by injectivity,
and up to the circles because near a point of a circle the interior is connected, so that the
lift can tend to one of the finitely many points over the image only.

## Main results

* `BordismPresentation.Markings.IsPieceModel`: the models.
* `BordismPresentation.Markings.IsPieceModel.preserves_comp_iff`: orientation through the map.
* `BordismPresentation.Markings.IsPieceModel.exists_lift`: the lift of a chart.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter Surface Surface.Planar

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y]

/-- A continuous injective map of an open set of the plane into a surface, with or without
boundary, has an open image. -/
theorem isOpen_image_planeMap [FiniteDimensional ℝ E'] (I' : ModelWithCorners ℝ E' H')
    (hE : Module.finrank ℝ E' = 2) {f : ℂ → Y} {W : Set ℂ} (hW : IsOpen W)
    (hc : ContinuousOn f W) (hi : InjOn f W) :
    IsOpen (f '' W) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨u, hu, rfl⟩
  set e := extChartAt I' (f u) with he
  set W₀ := W ∩ f ⁻¹' e.source with hW₀
  have hW₀o : IsOpen W₀ := hc.isOpen_inter_preimage hW (isOpen_extChartAt_source _)
  have hopen : IsOpen ((e ∘ f) '' W₀) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq (by rw [Complex.finrank_real_complex, hE]) hW₀o
      ((continuousOn_extChartAt (f u)).comp (hc.mono inter_subset_left) fun _ hw => hw.2)
      fun a ha b hb h => hi ha.1 hb.1 (e.injOn ha.2 hb.2 h)
  refine mem_of_superset (((continuousOn_extChartAt (f u)).isOpen_inter_preimage
    (isOpen_extChartAt_source _) hopen).mem_nhds ⟨mem_extChartAt_source _, u,
      ⟨hu, mem_extChartAt_source _⟩, rfl⟩) ?_
  rintro y ⟨hy, v, hv, hvy⟩
  exact ⟨v, hv.1, e.injOn hv.2 hy hvy⟩

/-- Let a map of the plane into a surface preserve orientation before and after another map.  Then
every map of the plane with the same value does so before the other map if and only if it does so
after it. -/
theorem preservesOrientationAt_comp_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hE : Module.finrank ℝ E' = 2) {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' Y}
    {π : Y → S} {f φ : ℂ → Y} {N W : Set ℂ} {u z : ℂ} (hN : IsOpen N) (hfc : ContinuousOn f N)
    (hfi : InjOn f N) (hu : u ∈ N) (hfZ : PreservesOrientationAt o' f u)
    (hfX : PreservesOrientationAt o (π ∘ f) u) (hW : IsOpen W) (hc : ContinuousOn φ W)
    (hi : InjOn φ W) (hz : z ∈ W) (hfu : f u = φ z) :
    PreservesOrientationAt o (π ∘ φ) z ↔ PreservesOrientationAt o' φ z := by
  -- near the point the map is the local parametrisation after a map of the plane
  set g : ℂ → ℂ := fun w => Function.invFunOn f N (φ w) with hg
  set W₁ := W ∩ φ ⁻¹' (f '' N) with hW₁
  have hW₁o : IsOpen W₁ :=
    hc.isOpen_inter_preimage hW (isOpen_image_planeMap I' hE hN hfc hfi)
  have hz₁ : z ∈ W₁ := ⟨hz, u, hu, hfu⟩
  have hgN : MapsTo g W₁ N := fun w hw => Function.invFunOn_mem hw.2
  have hfg : EqOn (f ∘ g) φ W₁ := fun w hw => Function.invFunOn_eq hw.2
  have hgz : g z = u := hfi (hgN hz₁) hu ((hfg hz₁).trans hfu.symm)
  have hgi : InjOn g W₁ := fun a ha b hb h =>
    hi ha.1 hb.1 ((hfg ha).symm.trans ((congrArg f h).trans (hfg hb)))
  have hgc : ContinuousOn g W₁ := by
    refine (_root_.continuousOn_iff').2 fun O hO => ⟨W₁ ∩ φ ⁻¹' (f '' (N ∩ O)), ?_, ?_⟩
    · exact (hc.mono inter_subset_left).isOpen_inter_preimage hW₁o
        (isOpen_image_planeMap I' hE (hN.inter hO) (hfc.mono inter_subset_left)
          (hfi.mono inter_subset_left))
    · ext w
      constructor
      · exact fun ⟨ho, hw⟩ => ⟨⟨hw, g w, ⟨hgN hw, ho⟩, hfg hw⟩, hw⟩
      · rintro ⟨⟨-, v, ⟨hvN, hvO⟩, hv⟩, hw⟩
        exact ⟨(hfi (hgN hw) hvN ((hfg hw).trans hv.symm) ▸ hvO :), hw⟩
  have hev : φ =ᶠ[𝓝 z] f ∘ g :=
    Filter.eventuallyEq_of_mem (hW₁o.mem_nhds hz₁) hfg.symm
  rcases Complex.isOrientationPreservingAt_or_conj hW₁o hgc hgi hz₁ with h | h
  · exact iff_of_true (((hgz.symm ▸ hfX).comp_right h).congr (hev.symm.fun_comp π))
      (((hgz.symm ▸ hfZ).comp_right h).congr hev.symm)
  · have h' : IsOrientationPreservingAt (g ∘ conj) (conj z) := by
      refine (h.conj Complex.conjCLE).congr (Eventually.of_forall fun w => ?_)
      have hw : Complex.conjCLE.symm w = conj w :=
        Complex.conjCLE.symm_apply_eq.2 (Complex.conj_conj w).symm
      simp [hw]
    have e : g (conj (conj z)) = u := by rw [Complex.conj_conj, hgz]
    have hev' : (f ∘ g) ∘ conj =ᶠ[𝓝 (conj z)] φ ∘ conj := by
      have ht : Tendsto (fun w : ℂ => conj w) (𝓝 (conj z)) (𝓝 z) := by
        simpa using Complex.continuous_conj.tendsto (conj z)
      exact hev.symm.comp_tendsto ht
    have hX : PreservesOrientationAt o ((π ∘ φ) ∘ conj) (conj z) :=
      ((show PreservesOrientationAt o (π ∘ f) ((g ∘ conj) (conj z)) by
        rwa [Function.comp_apply, e]).comp_right h').congr (hev'.fun_comp π)
    have hZ : PreservesOrientationAt o' (φ ∘ conj) (conj z) :=
      ((show PreservesOrientationAt o' f ((g ∘ conj) (conj z)) by
        rwa [Function.comp_apply, e]).comp_right h').congr hev'
    exact iff_of_false (fun h' => not_preservesOrientationAt_conj h' hX)
      fun h' => not_preservesOrientationAt_conj h' hZ

/-- The map `π` makes the e-surface `Z` a model of a piece of `X` cut along `D`, with
distinguished points in `V`. -/
structure IsPieceModel (Z : ESurface I' Y) (X : ESurface I S) (D : Set (Set S)) (V : Set S)
    (π : Y → S) : Prop where
  /-- The map is continuous. -/
  continuous : Continuous π
  /-- It is injective on the interior. -/
  injOn : InjOn π (I'.boundary Y)ᶜ
  /-- The interior goes onto a piece. -/
  isCutComponent : IsCutComponent I D (π '' (I'.boundary Y)ᶜ)
  /-- It preserves orientation in the interior. -/
  preserves : ∀ y ∉ I'.boundary Y, ∃ (f : ℂ → Y) (u : ℂ) (W : Set ℂ), IsOpen W ∧ u ∈ W ∧
    ContinuousOn f W ∧ InjOn f W ∧ f u = y ∧ PreservesOrientationAt Z.orientation f u ∧
      PreservesOrientationAt X.orientation (π ∘ f) u
  /-- There are finitely many boundary circles. -/
  finite_circles : {d : Set Y | IsBoundaryCircle I' d}.Finite
  /-- They are simple closed curves. -/
  isSimpleClosedCurve : ∀ d : Set Y, IsBoundaryCircle I' d → IsSimpleClosedCurve d
  /-- The map is injective on each of them. -/
  injOn_circle : ∀ d : Set Y, IsBoundaryCircle I' d → InjOn π d
  /-- Each goes onto a curve of the cut or a boundary circle. -/
  image_circle : ∀ d : Set Y, IsBoundaryCircle I' d → π '' d ∈ D ∨ IsBoundaryCircle I (π '' d)
  /-- Marked points go to distinguished points. -/
  mapsTo : MapsTo π Z.markedPoints V

namespace IsPieceModel

variable {Z : ESurface I' Y} {X : ESurface I S} {D : Set (Set S)} {V : Set S} {π : Y → S}
  (hπ : IsPieceModel Z X D V π)
include hπ

/-- The boundary goes outside the piece. -/
theorem map_boundary_notMem {y : Y} (hy : y ∈ I'.boundary Y) :
    π y ∉ π '' (I'.boundary Y)ᶜ := by
  intro h
  obtain ⟨x, -, hU⟩ := hπ.isCutComponent
  rw [hU] at h
  have hr := connectedComponentIn_subset _ _ h
  refine hr ?_
  rcases hπ.image_circle _ ⟨y, hy, rfl⟩ with hd | ⟨z, -, hd⟩
  · exact Or.inr ⟨_, hd, mem_image_of_mem π (mem_connectedComponentIn hy)⟩
  · exact Or.inl (connectedComponentIn_subset _ _
      (hd ▸ mem_image_of_mem π (mem_connectedComponentIn hy)))

/-- The interior is saturated. -/
theorem preimage_image : π ⁻¹' (π '' (I'.boundary Y)ᶜ) = (I'.boundary Y)ᶜ :=
  Subset.antisymm (fun _ hy hb => hπ.map_boundary_notMem hb hy) (subset_preimage_image _ _)

/-- Finitely many points lie over each point. -/
theorem finite_fibre (x : S) : (π ⁻¹' {x}).Finite := by
  refine ((hπ.finite_circles.biUnion (t := fun d => d ∩ π ⁻¹' {x}) fun d hd => ?_).union
    (?_ : ((I'.boundary Y)ᶜ ∩ π ⁻¹' {x}).Finite)).subset fun y hy => ?_
  · exact Set.Subsingleton.finite fun a ha b hb =>
      hπ.injOn_circle d hd ha.1 hb.1 (Eq.trans ha.2 hb.2.symm)
  · exact Set.Subsingleton.finite fun a ha b hb => hπ.injOn ha.1 hb.1 (Eq.trans ha.2 hb.2.symm)
  · by_cases hb : y ∈ I'.boundary Y
    · exact Or.inl (mem_iUnion₂.2 ⟨_, ⟨y, hb, rfl⟩, mem_connectedComponentIn hb, hy⟩)
    · exact Or.inr ⟨hb, hy⟩

/-- A map of the plane into the interior of the model, continuous and injective near a point,
preserves orientation there if and only if its composite with the map does. -/
theorem preserves_comp_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {φ : ℂ → Y}
    {W : Set ℂ} {z : ℂ} (hW : IsOpen W) (hc : ContinuousOn φ W) (hi : InjOn φ W) (hz : z ∈ W)
    (hy : φ z ∉ I'.boundary Y) :
    PreservesOrientationAt X.orientation (π ∘ φ) z ↔ PreservesOrientationAt Z.orientation φ z := by
  obtain ⟨f, u, N, hN, hu, hfc, hfi, hfu, hfZ, hfX⟩ := hπ.preserves _ hy
  exact preservesOrientationAt_comp_iff Z.finrank_eq_two hN hfc hfi hu hfZ hfX hW hc hi hz hfu

/-- **The lift of a chart.**  A chart of a pair of pants inside the piece is the model map after
a map of the closed standard pair of pants, which is injective and preserves orientation on the
open one and carries it into the interior. -/
theorem exists_lift [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {D' : Set (Set S)}
    {V' : Set S} {φ : ℂ → S} (hφ : IsPieceChart X D' V' 2 pantsHoles φ)
    (hsub : φ '' openHoledDisc 2 pantsHoles ⊆ π '' (I'.boundary Y)ᶜ) :
    ∃ ψ : ℂ → Y, ContinuousOn ψ (holedDisc 2 pantsHoles) ∧
      EqOn (π ∘ ψ) φ (holedDisc 2 pantsHoles) ∧
      MapsTo ψ (openHoledDisc 2 pantsHoles) (I'.boundary Y)ᶜ ∧
      InjOn ψ (openHoledDisc 2 pantsHoles) ∧
      (∀ z ∈ openHoledDisc 2 pantsHoles, PreservesOrientationAt Z.orientation ψ z) ∧
      ∀ C ∈ circles 2 pantsHoles, InjOn ψ C := by
  have := X.t2Space
  have := Z.t2Space
  have := Z.compactSpace
  have hφc : Continuous fun p : PantsModel.Pants => φ p :=
    (PantsModel.carrier_eq.symm ▸ hφ.1 :
      ContinuousOn φ PantsModel.pants.carrier).comp_continuous continuous_subtype_val fun p => p.2
  have hint : ((𝓡∂ 2).boundary PantsModel.Pants)ᶜ =
      Subtype.val ⁻¹' openHoledDisc 2 pantsHoles := by
    rw [PantsModel.pants.boundary_eq, ← PantsModel.inner_eq]
    ext p
    simp
  have hdense : Dense ((𝓡∂ 2).boundary PantsModel.Pants)ᶜ := by
    rw [ModelWithCorners.compl_boundary]
    exact ModelWithCorners.dense_interior (I := 𝓡∂ 2) (M := PantsModel.Pants)
  obtain ⟨G, hGc, hG⟩ := hπ.continuous.isClosedMap.exists_continuous_lift hπ.finite_fibre
    hπ.injOn hπ.preimage_image hφc hdense (fun p N hN => by
      obtain ⟨B, hB, hpB, hBN, hpre⟩ := 
        Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := 2) p hN
      exact ⟨B, hB.mem_nhds hpB, hBN, by rwa [ModelWithCorners.compl_boundary]⟩)
    (fun p hp => hsub (mem_image_of_mem φ (hint ▸ hp :)))
  have hval : EqOn (fun z => ((PantsModel.lift z : PantsModel.Pants) : ℂ)) id
      (holedDisc 2 pantsHoles) := fun z hz => PantsModel.val_lift (PantsModel.carrier_eq ▸ hz)
  have hoc : openHoledDisc 2 pantsHoles ⊆ holedDisc 2 pantsHoles := fun z hz =>
    PantsModel.carrier_eq ▸ PantsModel.pants.inner_subset_carrier (PantsModel.inner_eq.symm ▸ hz)
  set ψ : ℂ → Y := G ∘ PantsModel.lift with hψ
  have hπψ : EqOn (π ∘ ψ) φ (holedDisc 2 pantsHoles) := fun z hz => by
    show π (G (PantsModel.lift z)) = φ z
    rw [hG]
    exact congrArg φ (hval hz)
  have hψc : ContinuousOn ψ (holedDisc 2 pantsHoles) :=
    hGc.comp_continuousOn (PantsModel.carrier_eq ▸ PantsModel.continuousOn_lift)
  have hmaps : MapsTo ψ (openHoledDisc 2 pantsHoles) (I'.boundary Y)ᶜ := fun z hz => by
    rw [← hπ.preimage_image]
    exact hsub ⟨z, hz, (hπψ (hoc hz)).symm⟩
  have hopen : IsOpen (openHoledDisc 2 pantsHoles) :=
    PantsModel.inner_eq ▸ PantsModel.pants.isOpen_inner
  have hψi : InjOn ψ (openHoledDisc 2 pantsHoles) := fun a ha b hb h =>
    hφ.2.1 ha hb ((hπψ (hoc ha)).symm.trans
      ((congrArg π h).trans (hπψ (hoc hb))))
  refine ⟨ψ, hψc, hπψ, hmaps, hψi, fun z hz => ?_, fun C hC a ha b hb h => ?_⟩
  · refine (hπ.preserves_comp_iff hopen (hψc.mono hoc) hψi hz
      (hmaps hz)).1 ((hφ.2.2.2.1 z hz).congr ?_)
    exact Filter.eventuallyEq_of_mem (hopen.mem_nhds hz)
      fun w hw => (hπψ (hoc hw)).symm
  · have hsubC : C ⊆ holedDisc 2 pantsHoles := by
      obtain ⟨k, rfl⟩ := PantsModel.circles_eq ▸ hC
      exact PantsModel.carrier_eq ▸ PantsModel.pants.sphere_subset_carrier k
    exact (hφ.2.2.2.2.1 C hC).1 ha hb ((hπψ (hsubC ha)).symm.trans
      ((congrArg π h).trans (hπψ (hsubC hb))))

end IsPieceModel

end BordismPresentation.Markings
