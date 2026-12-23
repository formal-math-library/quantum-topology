/-
The exterior of a diagram without crossings cut along its state surface is one prism.
-/
import Canon.Knot.StateSurface.Proofs.FibreCrossingless
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.FibreCut
import Canon.Knot.StateSurfaceGuts.Proofs.CutAlong
import Canon.Knot.StateSurfaceGuts.Proofs.Model.DrawingPared
import Canon.Knot.StateSurfaceGuts.Proofs.Model.DrawingTube
import Canon.Topology.Plane.JordanSchoenflies

/-!
# The crossingless diagram

The state surface of a connected diagram without crossings is a disc whose rim is the link.  In an
exterior adapted to it what is left of it is bounded by a Jordan curve in the disc, so it is a
disc again, and it is a fibre.  Hence the exterior cut along it is a prism.

## Main results

* `SkeinStructure.Guts.nonempty_homeomorph_exterior_of_crossingless`
* `SkeinStructure.Guts.isPrism_preimage_exterior_of_crossingless`
* `SkeinStructure.Guts.exists_drawing_of_crossingless`
-/

open scoped Manifold unitInterval
open Set Metric Topology Function Manifold3

noncomputable section

namespace SkeinStructure.Guts

open StateSurface

/-- No map of the disc into the circle is the identity on the circle. -/
theorem not_exists_retraction_circle (f : closedBall (0 : ℂ) 1 → Circle) (hf : Continuous f) :
    ¬ ∀ z : Circle, f ⟨z, by simp [Circle.norm_coe]⟩ = z := by
  intro hfix
  have hr : ∀ w : ℂ, (max 1 ‖w‖)⁻¹ • w ∈ closedBall (0 : ℂ) 1 := fun w => by
    have h0 : 0 < max 1 ‖w‖ := lt_max_of_lt_left one_pos
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h0.le,
      inv_mul_le_iff₀ h0, mul_one]
    exact le_max_right _ _
  let g : C(ℂ, {z : ℂ // z ≠ 0}) :=
    ⟨fun w => ⟨f ⟨_, hr w⟩, Circle.coe_ne_zero _⟩, Continuous.subtype_mk
      (continuous_subtype_val.comp (hf.comp (Continuous.subtype_mk
        (((continuous_const.max continuous_norm).inv₀
          fun w => (lt_max_of_lt_left one_pos).ne').smul continuous_id) _))) _⟩
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0
    (Complex.log (g 0 : ℂ)) (Subtype.ext (Complex.exp_log (g 0).2))
  have h0 : (0 : ℂ) ∉ sphere (0 : ℂ) 1 := by simp
  refine Schoenflies.Log.no_log_of_bounded (sphere 0 1) 0 (isCompact_sphere 0 1) h0 ?_ G
    G.continuous.continuousOn fun w hw => ?_
  · refine isBounded_ball.subset (isPreconnected_connectedComponentIn.subset_left_of_subset_union
      isOpen_ball isClosed_closedBall.isOpen_compl
      (disjoint_left.2 fun w hw hw' => hw' (ball_subset_closedBall hw))
      (fun w hw => ?_) ⟨0, mem_connectedComponentIn h0, mem_ball_self one_pos⟩)
    have hne : ‖w‖ ≠ 1 := by simpa using connectedComponentIn_subset _ _ hw
    rcases hne.lt_or_gt with h | h
    · exact Or.inl (mem_ball_zero_iff.2 h)
    · exact Or.inr fun h' => (not_lt.2 (mem_closedBall_zero_iff.1 h')) h
  · have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
    let z : Circle := ⟨w, by simp [Submonoid.unitSphere, hw1]⟩
    rw [show Complex.exp (G w) = (g w : ℂ) from congrArg Subtype.val (congrFun hG w), sub_zero]
    show ((f ⟨(max 1 ‖w‖)⁻¹ • w, hr w⟩ : Circle) : ℂ) = w
    rw [show (⟨(max 1 ‖w‖)⁻¹ • w, hr w⟩ : closedBall (0 : ℂ) 1) =
      ⟨(z : ℂ), by simp [Circle.norm_coe]⟩ from Subtype.ext (by simp [hw1, z]), hfix z]

/-- The inside of a subset of the closed disc lies in it. -/
theorem ins_subset_closedBall {J : Set ℂ} (hJ : J ⊆ closedBall 0 1) :
    Schoenflies.ins J ⊆ closedBall 0 1 := by
  rintro u ⟨-, hb⟩
  by_contra hu'
  have hu1 : 1 < ‖u‖ := by simpa using hu'
  have hray : (fun t : ℝ => t • u) '' Ici 1 ⊆ connectedComponentIn Jᶜ u := by
    refine ((isPreconnected_Ici).image _ (by fun_prop)).subset_connectedComponentIn
      ⟨1, self_mem_Ici, one_smul _ _⟩ ?_
    rintro _ ⟨t, ht, rfl⟩ hmem
    have h := mem_closedBall_zero_iff.1 (hJ hmem)
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht)] at h
    nlinarith [mem_Ici.1 ht]
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hb
  have h := hM _ (hray ⟨max 1 M + 1, (le_max_left 1 M).trans (by linarith), rfl⟩)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h
  nlinarith [le_max_right 1 M, le_max_left 1 M]

variable {n : ℕ} {P : Diagram.PD} {o : P.Orientation} {D : Diagram.PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- In an adapted exterior the state surface of a connected diagram without crossings is a
disc. -/
theorem nonempty_homeomorph_exterior_of_crossingless (h : P.Presents o D) (hc : P.IsConnected)
    (hn : P.numCrossings = 0) (hF : D.IsAllAStateSurface L F)
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E) :
    Nonempty (closedBall (0 : ℂ) 1 ≃ₜ ↥(Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E)) := by
  obtain ⟨Δ, hΔ, hFΔ, hL⟩ := exists_embedding_ball_of_crossingless h hc hn hF
  obtain ⟨rfl, -⟩ := eq_one_of_isConnected_of_numCrossings_eq_zero h hc hn
  have hoff := exterior_subset_compl_carrier hE
  obtain ⟨ν, hν, -, hdisj, hray, hEq⟩ := id hE
  obtain ⟨u, hu⟩ := hray 0
  set Fs := Knot.stereoInv '' F with hFs
  let g : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := Knot.stereoInv ∘ Δ
  have hg : IsEmbedding g := Knot.isOpenEmbedding_stereoInv.isEmbedding.comp hΔ
  have hrg : range g = Fs := by rw [hFs, hFΔ, range_comp]
  have hrim : ∀ v : closedBall (0 : ℂ) 1, ‖(v : ℂ)‖ = 1 → g v ∉ E := fun v hv hvE => hoff hvE (by
    rw [Knot.Link.carrier_toSphere, hL]
    exact mem_image_of_mem _ (mem_image_of_mem _ hv))
  set N := ⋃ i, ν i '' {p | ‖p.2‖ ≤ 1}
  -- the curve of the tube
  have hcore : ∀ z, ν 0 (z, (u z : ℂ)) ∈ range g := fun z => by
    rw [hrg]
    exact (hu z _ (Circle.norm_coe _).le).2 (by rw [Circle.norm_coe]; simp)
  let φ : ↥(range g) ≃ₜ closedBall (0 : ℂ) 1 := hg.toHomeomorph.symm
  let c : Circle → closedBall (0 : ℂ) 1 := fun z => φ ⟨ν 0 (z, (u z : ℂ)), hcore z⟩
  have hgc : ∀ z, g (c z) = ν 0 (z, (u z : ℂ)) := fun z =>
    congrArg Subtype.val (hg.toHomeomorph.apply_symm_apply _)
  have hcE : ∀ z, g (c z) ∈ E := fun z => by
    rw [hgc, Tubes.mem_exterior_iff hν hdisj hEq]
    exact (Circle.norm_coe _).ge
  let γ : Circle → ℂ := fun z => c z
  have hγc : Continuous γ := continuous_subtype_val.comp
    (φ.continuous.comp (((hν 0).continuous.comp (by fun_prop)).subtype_mk hcore))
  have hγi : Injective γ := fun a b hab => by
    have h' := congrArg g (Subtype.ext hab : c a = c b)
    rw [hgc, hgc] at h'
    exact (Prod.ext_iff.1 ((hν 0).injective h')).1
  -- the disc in the exterior without its curve
  set S' : Set ℂ := Subtype.val '' (g ⁻¹' E)
  have hS'c : IsClosed S' := (isClosed_closedBall).isClosedEmbedding_subtypeVal.isClosedMap _
    ((Tubes.isClosed_exterior hν hEq).preimage hg.continuous)
  set W : Set ℂ := Subtype.val '' {v | ‖((v : closedBall (0 : ℂ) 1) : ℂ)‖ < 1 ∧ g v ∉ N}
  have hWo : IsOpen W := by
    obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1
      ((Tubes.isClosed_iUnion_image_closedBall hν).isOpen_compl.preimage hg.continuous)
    have : W = O ∩ ball 0 1 := by
      ext w
      constructor
      · rintro ⟨v, ⟨hv, hvN⟩, rfl⟩
        exact ⟨hOV.symm.subset hvN, mem_ball_zero_iff.2 hv⟩
      · rintro ⟨hwO, hw⟩
        exact ⟨⟨w, ball_subset_closedBall hw⟩, ⟨mem_ball_zero_iff.1 hw, hOV.subset hwO⟩, rfl⟩
    rw [this]
    exact hO.inter isOpen_ball
  have hγS : range γ ⊆ S' := range_subset_iff.2 fun z => mem_image_of_mem _ (hcE z)
  have hWS : W ⊆ S' := image_mono fun v hv => Tubes.compl_closedBundle_subset hEq hv.2
  have hSW : S' \ range γ ⊆ W := by
    rintro _ ⟨⟨v, hv, rfl⟩, hvγ⟩
    refine mem_image_of_mem _ ⟨lt_of_le_of_ne (mem_closedBall_zero_iff.1 v.2)
      fun h1 => hrim v h1 hv, fun hvN => ?_⟩
    obtain ⟨i, ⟨z, w⟩, hw, hvw⟩ := mem_iUnion.1 hvN
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hw1 : ‖w‖ = 1 := le_antisymm hw
      ((Tubes.mem_exterior_iff hν hdisj hEq 0 (z, w)).1 (hvw ▸ hv))
    have hwu : w = (u z : ℂ) := by
      have h' := (hu z w hw).1 (hvw ▸ hrg ▸ mem_range_self v)
      rwa [hw1, Complex.ofReal_one, one_mul] at h'
    exact hvγ ⟨z, congrArg Subtype.val (hg.injective ((hgc z).trans (hwu ▸ hvw)))⟩
  have hWγ : Disjoint W (range γ) := by
    rw [disjoint_left]
    rintro _ ⟨v, ⟨-, hvN⟩, rfl⟩ ⟨z, hz⟩
    obtain rfl : c z = v := Subtype.ext hz
    exact hvN (mem_iUnion.2 ⟨0, (z, (u z : ℂ)), (Circle.norm_coe _).le, (hgc z).symm⟩)
  -- the Jordan curve
  have hJ : Schoenflies.IsJordan (range γ) := ⟨γ, hγc, hγi, rfl⟩
  obtain ⟨-, hIn, hOut, -, -⟩ := Schoenflies.jordan_curve hJ
  have hball : Schoenflies.ins (range γ) ⊆ closedBall 0 1 :=
    ins_subset_closedBall (range_subset_iff.2 fun z => (c z).2)
  have hsplit : (range γ)ᶜ ⊆ W ∪ S'ᶜ := fun w hw =>
    (em (w ∈ S')).imp (fun hwS => hSW ⟨hwS, hw⟩) id
  have hdis : Disjoint W S'ᶜ := disjoint_compl_right.mono_left hWS
  have hOutA : (range γ)ᶜ \ Schoenflies.ins (range γ) ⊆ S'ᶜ := by
    have h2 : (2 : ℂ) ∉ closedBall (0 : ℂ) 1 := by simp
    have hsub : S' ⊆ closedBall 0 1 := Subtype.coe_image_subset _ _
    refine hOut.isPreconnected.subset_right_of_subset_union hWo hS'c.isOpen_compl hdis
      (sdiff_subset.trans hsplit)
      ⟨2, ⟨fun h' => h2 (hsub (hγS h')), fun h' => h2 (hball h')⟩, fun h' => h2 (hsub h')⟩
  obtain ⟨d, hd, hdr, hdγ⟩ := Schoenflies.schoenflies_disc γ hγc hγi
  have hd1 : ∀ v, d v ∈ closedBall (0 : ℂ) 1 := fun v => by
    rcases hdr.subset (mem_range_self v) with h' | ⟨z, hz⟩
    exacts [hball h', hz ▸ (c z).2]
  have hInW : Schoenflies.ins (range γ) ⊆ W := by
    refine (hIn.isPreconnected.subset_or_subset hWo hS'c.isOpen_compl hdis
      (fun w hw => hsplit hw.1)).resolve_right
      fun hIA => ?_
    have hdν : ∀ v, g ⟨d v, hd1 v⟩ ∈ range (ν 0) := fun v => by
      rcases hdr.subset (mem_range_self v) with h' | ⟨z, hz⟩
      · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 (not_not.1 (show ¬ g ⟨d v, hd1 v⟩ ∉
            ⋃ i, ν i '' {p | ‖p.2‖ < 1} from fun hno =>
          hIA h' ⟨⟨d v, hd1 v⟩, hEq.symm.subset hno, rfl⟩))
        exact ⟨p, Subsingleton.elim i 0 ▸ hp⟩
      · exact ⟨_, (hgc z).symm.trans (congrArg g (Subtype.ext hz))⟩
    let f : closedBall (0 : ℂ) 1 → Circle := fun v =>
      ((hν 0).isEmbedding.toHomeomorph.symm ⟨_, hdν v⟩).1
    have hf : Continuous f :=
      continuous_fst.comp ((Homeomorph.continuous _).comp
        ((hg.continuous.comp (hd.continuous.subtype_mk hd1)).subtype_mk hdν))
    refine not_exists_retraction_circle f hf fun z => ?_
    show ((hν 0).isEmbedding.toHomeomorph.symm _).1 = z
    rw [show (hν 0).isEmbedding.toHomeomorph.symm ⟨_, hdν _⟩ = (z, (u z : ℂ)) from
      (Homeomorph.symm_apply_eq _).2 (Subtype.ext
        ((congrArg g (Subtype.ext (hdγ z) : (⟨d _, hd1 _⟩ : closedBall (0 : ℂ) 1) = c z)).trans
          (hgc z)))]
  have hdS : range d = S' := by
    rw [hdr]
    refine (union_subset (hInW.trans hWS) hγS).antisymm fun w hw => ?_
    by_contra hw'
    rw [mem_union, not_or] at hw'
    exact hOutA ⟨hw'.2, hw'.1⟩ hw
  have hmem : ∀ v, g ⟨d v, hd1 v⟩ ∈ E := fun v => by
    obtain ⟨w, hw, hwv⟩ := hdS.subset (mem_range_self v)
    obtain rfl : w = ⟨d v, hd1 v⟩ := Subtype.ext hwv
    exact hw
  let H : closedBall (0 : ℂ) 1 → ↥(Subtype.val ⁻¹' Fs : Set E) := fun v =>
    ⟨⟨g ⟨d v, hd1 v⟩, hmem v⟩, hrg.subset (mem_range_self _)⟩
  have hH : Bijective H := by
    refine ⟨fun a b hab => hd.injective (congrArg Subtype.val
      (hg.injective (congrArg (fun y => ((y.1 : E) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        hab))), fun y => ?_⟩
    obtain ⟨w, hw⟩ := hrg.symm.subset y.2
    obtain ⟨v, hv⟩ := hdS.symm.subset (mem_image_of_mem Subtype.val
      (show w ∈ g ⁻¹' E from (congrArg (· ∈ E) hw).mpr y.1.2))
    exact ⟨v, Subtype.ext (Subtype.ext ((congrArg g (Subtype.ext hv)).trans hw))⟩
  have hHc : Continuous H :=
    ((hg.continuous.comp (hd.continuous.subtype_mk hd1)).subtype_mk hmem).subtype_mk _
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H hH) hHc⟩

/-- **The crossingless diagram.** Cut along the state surface of a connected diagram without
crossings, an exterior adapted to it is one prism. -/
theorem isPrism_preimage_exterior_of_crossingless (h : P.Presents o D) (hc : P.IsConnected)
    (hn : P.numCrossings = 0) (hF : D.IsAllAStateSurface L F)
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E) {X : Type} [TopologicalSpace X]
    {π : X → E} (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' F)) π) :
    IsPrism (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) univ := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : Nonempty (closedBall (0 : ℂ) 1) := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  obtain ⟨φ⟩ := nonempty_homeomorph_exterior_of_crossingless h hc hn hF hE
  obtain ⟨p, hp, hp1⟩ := Fibre.exists_fibration_of_crossingless h hc hn hF hE
    (exists_sideChart_allAStateSurface hF hE)
  obtain ⟨g, hg, hends⟩ :=
    exists_isCutAlongSurface_of_fibration p TopManifold.isTopologicalManifold_complexClosedBall hp
      (φ.trans (Homeomorph.setCongr hp1.symm))
  rw [hp1] at hg hends
  have := compactSpace_exterior hE
  obtain ⟨e, he⟩ := exists_homeomorph_of_isCutAlongSurface (isTopologicalManifold_exterior hE)
    (isClosed_exterior_allAStateSurface hF) (exists_sideChart_allAStateSurface hF hE) hg hπ
  refine ⟨e, e.isEmbedding, e.surjective.range_eq, fun q => ?_⟩
  rw [← hends q]
  exact iff_of_eq (congrArg (· ∈ (Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E)) (congrFun he q))

/-- A connected diagram without crossings has a drawing with tubes in every neighbourhood of the
link whose cut exteriors are incompressible pairs and prisms. -/
theorem exists_drawing_of_crossingless (h : P.Presents o D) (hc : P.IsConnected)
    (hA : P.IsAAdequate) (hn : P.numCrossings = 0) :
    ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (F : Set (EuclideanSpace ℝ (Fin 3))), D.IsAllAStateSurface L F ∧
      ∀ U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsOpen U → L.toSphere.carrier ⊆ U →
        ∃ E, L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E ∧ Eᶜ ⊆ U ∧
          (∃ (X : Type) (_ : TopologicalSpace X) (π : X → E),
            IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' F)) π) ∧
          ∀ (X : Type) [TopologicalSpace X] (π : X → E),
            IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' F)) π →
            IsIncompressiblePair (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) ∧
              IsPrism (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) univ := by
  obtain ⟨L, F, hF, hU⟩ := exists_adapted_surface D
  refine ⟨L, F, hF, fun U hUo hLU => ?_⟩
  obtain ⟨E, hE, hEU⟩ := hU U hUo hLU
  exact ⟨E, hE, hEU, exists_isCutAlongSurface_exterior hF hE, fun X _ π hπ =>
    ⟨isIncompressiblePair_preimage_exterior h hc hA hF hE hπ,
      isPrism_preimage_exterior_of_crossingless h hc hn hF hE hπ⟩⟩

end SkeinStructure.Guts

end
