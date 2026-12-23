/-
Surgery on the cube along the twisted Y-graph.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Cube
import Canon.Lemmas.Clasper.FramedDehn
import Canon.Lemmas.Clasper.FramedSurgeryResult
import Canon.Lemmas.Clasper.SurgeryHausdorff
import Canon.Lemmas.Clasper.TwistedYGroup
import Canon.Lemmas.Clasper.YHomology
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubePatch
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TwistedBoxY
import Canon.Lemmas.FiniteTypeFoundations.Topology.OpenSolidTori
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryUnique
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Surgery on the cube along solid tori of the model space, and the twisted Y-graph

The cube lies in the 3-sphere as the dilated closed box.  So a result of surgery on it along
dilated solid tori, such as those of the twisted Y-graph, sits in the closed result of the same
surgery on the sphere as the complement of an open ball, onto which the punctured manifold
retracts.

## Main results

* `FiniteTypeFoundations.sphereScale`: the dilated inclusion of three-space in the sphere.
* `FiniteTypeFoundations.not_simplyConnectedSpace_cubeSurgery`: what the sphere gives on the
  cube.
* `FiniteTypeFoundations.not_simplyConnectedSpace_twistedSurgery`: a result of the surgery on the
  cube is not simply connected and has trivial first homology.
-/

open Clasper Set Topology Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- The 3-sphere. -/
abbrev threeSphere : Set (EuclideanSpace ℝ (Fin 4)) :=
  Metric.sphere 0 1

/-- Three-space in the sphere, dilated about the centre of the open box. -/
def sphereScale (q : Space) : threeSphere := Knot.stereoInv ((100 : ℝ) • (q - boxCentre))

/-- The dilations match. -/
theorem sphereScale_boxScale (p : ℝ × ℂ) : sphereScale (boxScale p) = modelToSphere p := by
  simp [sphereScale, boxScale, modelToSphere]

/-- The dilated inclusion is an open embedding. -/
theorem isOpenEmbedding_sphereScale : IsOpenEmbedding sphereScale :=
  Knot.isOpenEmbedding_stereoInv.comp
    ((Homeomorph.addRight (-boxCentre)).trans
      (Homeomorph.smulOfNeZero (100 : ℝ) (by norm_num))).isOpenEmbedding

/-- It misses the pole only. -/
theorem range_sphereScale : range sphereScale = {Knot.spherePole}ᶜ := by
  rw [← Knot.range_stereoInv_eq_compl_pole]
  exact Function.Surjective.range_comp
    (fun z => ⟨(100 : ℝ)⁻¹ • z + boxCentre, by simp⟩) Knot.stereoInv

/-- The segment from a point outside the open cube to its nearest point stays outside. -/
theorem segment_cubeClamp_notMem {q : Space} (h : q ∉ interior standardCube) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) • q + t • cubeClamp q ∉ interior standardCube := by
  rw [interior_standardCube] at h ⊢
  have key : ∀ i, 1 ≤ |q i| → 1 ≤ |((1 - t) • q + t • cubeClamp q) i| := by
    intro i hi
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cubeClamp]
    rcases le_abs.1 hi with h' | h'
    · refine le_trans ?_ (le_abs_self _)
      rw [min_eq_left h', max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      nlinarith [ht.1, ht.2]
    · refine le_trans ?_ (neg_le_abs _)
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      nlinarith [ht.1, ht.2]
  intro hh
  simp only [mem_ofPred_eq, not_and_or, not_lt] at h
  rcases h with h | h | h
  · exact (key 0 h).not_gt hh.1
  · exact (key 1 h).not_gt hh.2.1
  · exact (key 2 h).not_gt hh.2.2

/-- The closed result of surgery on the sphere along the tube of a connected allowable graph
clasper, in the form of a framed surgery along solid tori given in the model space: it is
connected with trivial abelianised fundamental group. -/
theorem exists_isFramedSurgery_sphere {G : GraphClasper (Manifold.sphereOrientation 3)
      (∅ : Set threeSphere)} (hc : IsConnected G.carrier) (ha : G.IsAllowable)
    {N : BordismB.ClosedOrientedManifold 3} (hr : G.IsSurgeryResult N.orientation)
    {ι : Type} {tube : ι → ℝ × ℂ → ℝ × ℂ} {c : ℕ} (e : Fin c ≃ ι)
    {L : Knot.Link (𝓡 3) threeSphere c} {T : Knot.Tube L}
    (hT : ∀ j, (T j : ℝ × ℂ → threeSphere) = modelToSphere ∘ tube (e j))
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0)
      (fun _ => 1) N.orientation) :
    ∃ (f : threeSphere → N.carrier) (ν : ι → ℝ × ℂ → N.carrier),
      IsFramedSurgery (Manifold.sphereOrientation 3) (fun y => modelToSphere ∘ tube y)
        N.orientation f ν ∧ PathConnectedSpace N.carrier ∧
        ∀ x, Subsingleton (Abelianization (FundamentalGroup N.carrier x)) := by
  obtain ⟨f, ν, hf⟩ := exists_isFramedSurgery_of_isOrientedDehnSurgery hs
  have : SimplyConnectedSpace threeSphere :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PreconnectedSpace N.carrier :=
    (preconnectedSpace_iff_of_isOrientedDehnSurgery hs).1 inferInstance
  have : ConnectedSpace N.carrier := { toNonempty := ⟨f Knot.spherePole⟩ }
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N.carrier
  refine ⟨f, fun y => ν (e.symm y), ?_, PathConnectedSpace.of_locallyPathConnectedSpace,
    fun x => ?_⟩
  · have h := hf.reindex e.symm
    have e1 : (fun y => (T (e.symm y) : ℝ × ℂ → threeSphere)) =
        fun y => modelToSphere ∘ tube y := by
      funext y
      rw [hT, Equiv.apply_symm_apply]
    rwa [e1] at h
  · refine (hr.subsingleton_abelianization_iff hc ha Knot.spherePole x).1 ?_
    exact Quotient.mk''_surjective.subsingleton

/-- The closed result of surgery on the sphere along the solid tori of the twisted Y-graph. -/
theorem exists_twistedSurgery_sphere :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (f : threeSphere → N.carrier)
      (ν : Fin 3 × Bool → ℝ × ℂ → N.carrier),
      IsFramedSurgery (Manifold.sphereOrientation 3) (fun y => modelToSphere ∘ twistedYTube y)
        N.orientation f ν ∧ PathConnectedSpace N.carrier ∧ ¬ SimplyConnectedSpace N.carrier ∧
        ∀ x, Subsingleton (Abelianization (FundamentalGroup N.carrier x)) := by
  obtain ⟨N, c, e, L, T, hT, hs, hr⟩ := exists_isSurgeryResult_twistedY
  obtain ⟨f, ν, hf, hpc, hab⟩ := exists_isFramedSurgery_sphere isConnected_twistedY_carrier
    isAllowable_twistedY hr (tube := twistedYTube) e hT hs
  exact ⟨N, f, ν, hf, hpc,
    not_simplyConnectedSpace_of_isOrientedDehnSurgery_twistedY isDiscCompression_discCompress hT
      hs, hab⟩

/-- Points of the bounded region are dilated into the open cube. -/
theorem boxScale_mem_interior_standardCube {p : ℝ × ℂ} (h1 : |p.1| ≤ 1) (h2 : ‖p.2‖ ≤ 20) :
    boxScale p ∈ interior standardCube := by
  obtain ⟨h0, h1, h2⟩ : boxScale p ∈ openBox := boxScale_mem_openBox h1 h2
  rw [interior_standardCube]
  exact ⟨abs_lt.2 ⟨h0.1, h0.2⟩, abs_lt.2 ⟨by linarith [h1.1], h1.2⟩,
    abs_lt.2 ⟨by linarith [h2.1], h2.2⟩⟩

/-- The solid tori lie in the open cube. -/
theorem boxScale_twistedYTube_mem (y : Fin 3 × Bool) (p : ℝ × ℂ) :
    boxScale (twistedYTube y p) ∈ interior standardCube :=
  have hb := abs_twistedYChart_le _ (slotRot_stdTube_discMap_mem isDiscCompression_discCompress
    (flatYEnds.symm y) p)
  boxScale_mem_interior_standardCube hb.1 hb.2

section CubePiece

variable {ι : Type} {tube : ι → ℝ × ℂ → ℝ × ℂ}

/-- The cores in the sphere. -/
abbrev sphereCores (tube : ι → ℝ × ℂ → ℝ × ℂ) : Set threeSphere :=
  GraphClasper.tubeCores fun y => modelToSphere ∘ tube y

/-- The sphere less the open cube. -/
abbrev cubeOutside : Set threeSphere := (sphereScale '' interior standardCube)ᶜ

/-- It is compact. -/
theorem isCompact_cubeOutside : IsCompact cubeOutside :=
  (isOpenEmbedding_sphereScale.isOpenMap _ isOpen_interior).isClosed_compl.isCompact

/-- It misses the cores. -/
theorem cubeOutside_subset (hin : ∀ y p, boxScale (tube y p) ∈ interior standardCube) :
    cubeOutside ⊆ (sphereCores tube)ᶜ := fun z hz hzC => by
  obtain ⟨y, t, rfl⟩ := mem_iUnion.1 hzC
  exact hz ⟨_, hin y (t, 0), sphereScale_boxScale _⟩

/-- The pole is outside. -/
theorem spherePole_mem_cubeOutside : Knot.spherePole ∈ cubeOutside := by
  rintro ⟨q, -, hq⟩
  have h1 : sphereScale q ∈ range sphereScale := mem_range_self q
  rw [range_sphereScale, hq] at h1
  exact h1 rfl

/-- The image of the cube is closed. -/
theorem isClosed_image_cube : IsClosed (sphereScale '' standardCube) :=
  ((isCompact_iff_compactSpace.2 compactSpace_standardCube).image
    isOpenEmbedding_sphereScale.continuous).isClosed

/-- What is outside the closed cube is outside the open one. -/
theorem compl_image_cube_subset : (sphereScale '' standardCube)ᶜ ⊆ cubeOutside :=
  compl_subset_compl.2 (image_mono interior_subset)

/-- The part of the result of the surgery on the sphere which stands for the cube. -/
abbrev cubePiece {Y : Type} (f : threeSphere → Y) : Set Y := (f '' (sphereScale '' standardCube)ᶜ)ᶜ

/-- The piece is compact and is a regluing of the cube along the same solid tori. -/
theorem exists_isTopologicalRegluing_cubePiece [Finite ι] [Nonempty ι]
    (hin : ∀ y p, boxScale (tube y p) ∈ interior standardCube)
    {N : BordismB.ClosedOrientedManifold 3}
    {f : threeSphere → N.carrier}
    {ν : ι → ℝ × ℂ → N.carrier}
    (hf : IsFramedSurgery (Manifold.sphereOrientation 3) (fun y => modelToSphere ∘ tube y)
      N.orientation f ν)
    {κ : ι → ℝ × ℂ → standardCube}
    (hκ : ∀ y q, (κ y q : Space) = boxScale (tube y q)) :
    CompactSpace (cubePiece f) ∧
      ∃ (φA : standardCube → cubePiece f) (νA : ι → ℝ × ℂ → cubePiece f),
        IsTopologicalRegluing κ φA νA := by
  classical
  obtain ⟨hft, hfs, hfi, -, hνs, -, hνi, hcore, hcov, hglue⟩ := id hf
  set τ : ι → ℝ × ℂ → threeSphere := fun y => modelToSphere ∘ tube y with hτdef
  set C := GraphClasper.tubeCores τ
  have hC : IsClosed C := hft.isCompact_tubeCores.isClosed
  have hs := isOpenEmbedding_sphereScale
  have hτ : ∀ y q, τ y q = sphereScale (κ y q : Space) := fun y q => by
    rw [hκ, sphereScale_boxScale]
    rfl
  have hmemC : ∀ q : standardCube, q ∈ GraphClasper.tubeCores κ ↔ sphereScale (q : Space) ∈ C := by
    intro q
    simp only [C, GraphClasper.tubeCores, mem_iUnion, mem_range, hτ, hs.injective.eq_iff,
      Subtype.coe_inj]
  set D : Set threeSphere := sphereScale '' standardCube
  have hD : IsClosed D := isClosed_image_cube
  have hDC : Dᶜ ⊆ Cᶜ := compl_image_cube_subset.trans (cubeOutside_subset hin)
  set A : Set N.carrier := (f '' Dᶜ)ᶜ
  have hA : IsClosed A := (hf.isOpen_image hD.isOpen_compl hDC).isClosed_compl
  have hfA : ∀ q : standardCube, q ∉ GraphClasper.tubeCores κ → f (sphereScale q) ∈ A := by
    rintro q hq ⟨z, hz, hzq⟩
    exact hz ⟨q, q.2, (hfi (hDC hz) (mt (hmemC q).2 hq) hzq).symm⟩
  have hpolar : ∀ v : ℂ, v ≠ 0 → ‖v‖ < 1 → (‖v‖ : ℝ) ∈ Ioo (0 : ℝ) 1 := fun v h h' =>
    ⟨norm_pos_iff.2 h, h'⟩
  have hνA : ∀ y, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, ν y q ∈ A := by
    rintro y ⟨s, v⟩ ⟨-, hv⟩ ⟨z, hz, hzq⟩
    rcases eq_or_ne v 0 with rfl | hv0
    · exact hcore y s ⟨z, hDC hz, hzq⟩
    · have e := hglue y v.arg (-s) ‖v‖ (hpolar v hv0 (mem_ball_zero_iff.1 hv))
      rw [neg_neg, Complex.norm_mul_exp_arg_mul_I] at e
      have hd : τ y (v.arg, (‖v‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)) ∈ D :=
        ⟨_, (κ y _).2, (hτ _ _).symm⟩
      have hnc : τ y (v.arg, (‖v‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)) ∉ C := by
        intro hc
        obtain ⟨y', t, ht⟩ := mem_iUnion.1 hc
        have h2 := ((hft.2.2.2 y' y (t, 0) ⟨trivial, by simp⟩ _ ⟨trivial, ?_⟩).1 ht).2.1
        · exact hv0 (norm_eq_zero.1 (by simpa using (congrArg norm h2).symm))
        · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
            Complex.norm_real, norm_norm]
          exact (mem_ball_zero_iff.1 hv).le
      exact hz (hfi (hDC hz) hnc (hzq.trans e.symm) ▸ hd)
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  obtain ⟨a₀⟩ : Nonempty A :=
    ⟨⟨ν (Classical.arbitrary ι) (0, 0), hνA _ _ ⟨trivial, by simp⟩⟩⟩
  obtain ⟨φA, hφA⟩ : ∃ φA : standardCube → A, ∀ q, q ∉ GraphClasper.tubeCores κ →
      (φA q : N.carrier) = f (sphereScale q) :=
    ⟨fun q => if hq : q ∈ GraphClasper.tubeCores κ then a₀ else ⟨f (sphereScale q), hfA q hq⟩,
      fun q hq => by simp [hq]⟩
  obtain ⟨νA, hνA'⟩ : ∃ νA : ι → ℝ × ℂ → A, ∀ y,
      ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, (νA y q : N.carrier) = ν y q :=
    ⟨fun y q => if hq : q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 then ⟨ν y q, hνA y q hq⟩ else a₀,
      fun y q hq => by simp only [dif_pos hq]⟩
  have hfe : IsOpenEmbedding (Cᶜ.domRestrict f) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hfs.continuousOn.domRestrict
      hfi.injective fun U hU => ?_
    rw [show Cᶜ.domRestrict f '' U = f '' (Subtype.val '' U) by rw [image_image]; rfl]
    exact hf.isOpen_image (hC.isOpen_compl.isOpenMap_subtype_val U hU)
      (Subtype.coe_image_subset _ _)
  set Cκ := GraphClasper.tubeCores κ
  let lift₀ : (Cκᶜ : Set standardCube) → (Cᶜ : Set threeSphere) :=
    fun q => ⟨sphereScale (q.1 : Space), mt (hmemC q.1).2 q.2⟩
  have hlift : IsEmbedding lift₀ :=
    (hs.isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)).codRestrict Cᶜ
      fun q : (Cκᶜ : Set standardCube) => mt (hmemC q.1).2 q.2
  have hφe : IsOpenEmbedding (Cκᶜ.domRestrict φA) := by
    have he : (Subtype.val : A → N.carrier) ∘ Cκᶜ.domRestrict φA = Cᶜ.domRestrict f ∘ lift₀ :=
      funext fun q => hφA q.1 q.2
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.1 ?_, ?_⟩
    · rw [he]
      exact hfe.isEmbedding.comp hlift
    · have : range (Cκᶜ.domRestrict φA) = Subtype.val ⁻¹' (f '' Cᶜ) := by
        ext a
        constructor
        · rintro ⟨q, rfl⟩
          exact ⟨_, mt (hmemC q.1).2 q.2, (hφA q.1 q.2).symm⟩
        · rintro ⟨z, hz, hza⟩
          by_cases hzD : z ∈ D
          · obtain ⟨q, hq, rfl⟩ := hzD
            exact ⟨⟨⟨q, hq⟩, fun hc => hz ((hmemC ⟨q, hq⟩).1 hc)⟩,
              Subtype.ext ((hφA ⟨q, hq⟩ fun hc => hz ((hmemC ⟨q, hq⟩).1 hc)).trans hza)⟩
          · exact absurd ⟨z, hzD, hza⟩ a.2
      rw [this]
      exact (hf.isOpen_image hC.isOpen_compl Subset.rfl).preimage continuous_subtype_val
  have hνc : ∀ y, ContinuousOn (νA y) ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) := fun y => by
    rw [IsEmbedding.subtypeVal.continuousOn_iff]
    exact (hνs y).continuousOn.congr fun q hq => hνA' y q hq
  have hνo : ∀ y, IsOpenMap (((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1).domRestrict (νA y)) := fun y => by
    have h := ((isOpenSolidTori_of_injective
      (fun p : N.carrier => ⟨(chartAt _ p).trans (EuclideanHalfSpace.expChart 3), by simp⟩)
      (fun y => (hνs y).continuousOn) hνi).1 y).2
    intro W hW
    have hpre : ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1).domRestrict (νA y) '' W = Subtype.val ⁻¹'
        (((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1).domRestrict (ν y) '' W) := by
      ext a
      exact ⟨fun ⟨q, hq, e⟩ => ⟨q, hq, (hνA' y q q.2).symm.trans (congrArg Subtype.val e)⟩,
        fun ⟨q, hq, e⟩ => ⟨q, hq, Subtype.ext ((hνA' y q q.2).trans e)⟩⟩
    rw [hpre]
    exact (h W hW).preimage continuous_subtype_val
  have h' : IsTopologicalRegluing κ φA νA := by
    refine ⟨hφe, ⟨fun y => ⟨hνc y, hνo y⟩, fun y y' q hq q' hq' => ?_⟩, ?_, ?_, ?_⟩
    · rw [← hνi y y' q hq q' hq', ← hνA' y q hq, ← hνA' y' q' hq', Subtype.coe_inj]
    · rintro y s ⟨q, hq, he⟩
      refine hcore y s ⟨_, mt (hmemC q).2 hq, ?_⟩
      rw [← hφA q hq, he, hνA' y _ ⟨trivial, by simp⟩]
    · refine eq_univ_of_forall fun a => ?_
      rcases hcov.ge (mem_univ (a : N.carrier)) with ⟨z, hz, hza⟩ | ha
      · by_cases hzD : z ∈ D
        · obtain ⟨q, hq, rfl⟩ := hzD
          have hn : (⟨q, hq⟩ : standardCube) ∉ GraphClasper.tubeCores κ :=
            fun hc => hz ((hmemC ⟨q, hq⟩).1 hc)
          exact Or.inl ⟨⟨q, hq⟩, hn, Subtype.ext ((hφA ⟨q, hq⟩ hn).trans hza)⟩
        · exact absurd ⟨z, hzD, hza⟩ a.2
      · obtain ⟨y, q, hq, hqa⟩ := mem_iUnion.1 ha
        exact Or.inr (mem_iUnion.2 ⟨y, q, hq, Subtype.ext ((hνA' y q hq).trans hqa)⟩)
    · intro y t θ r hr
      have hn : κ y (t, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∉
          GraphClasper.tubeCores κ := by
        rw [hmemC, ← hτ]
        intro hc
        obtain ⟨y', s, hs'⟩ := mem_iUnion.1 hc
        have h2 := ((hft.2.2.2 y' y (s, 0) ⟨trivial, by simp⟩ _ ⟨trivial, ?_⟩).1 hs').2.1
        · exact hr.1.ne (by simpa [abs_of_pos hr.1] using congrArg norm h2)
        · simp [abs_of_pos hr.1, hr.2.le]
      refine Subtype.ext ?_
      rw [hφA _ hn, ← hτ, hglue y t θ r hr,
        hνA' y _ ⟨trivial, by simp [abs_of_pos hr.1, hr.2]⟩]
  exact ⟨inferInstance, φA, νA, h'⟩

/-- A result of the surgery on the cube is the piece of the result on the sphere. -/
theorem nonempty_homeomorph_cubePiece [Finite ι] [Nonempty ι]
    (hin : ∀ y p, boxScale (tube y p) ∈ interior standardCube)
    {N : BordismB.ClosedOrientedManifold 3}
    {f : threeSphere → N.carrier}
    {ν : ι → ℝ × ℂ → N.carrier}
    (hf : IsFramedSurgery (Manifold.sphereOrientation 3) (fun y => modelToSphere ∘ tube y)
      N.orientation f ν)
    {X : Type} [TopologicalSpace X] [CompactSpace X]
    (hX : TopManifold.IsTopologicalManifold 3 X) {κ : ι → ℝ × ℂ → standardCube}
    (hκ : ∀ y q, (κ y q : Space) = boxScale (tube y q)) {φ : standardCube → X}
    {μ : ι → ℝ × ℂ → X} (h : IsTopologicalRegluing κ φ μ) :
    Nonempty (X ≃ₜ cubePiece f) := by
  obtain ⟨hcA, φA, νA, h'⟩ := exists_isTopologicalRegluing_cubePiece hin hf hκ
  have hκ' : ∀ y t (w : ℂ), w ≠ 0 → ‖w‖ < 1 → κ y (t, w) ∉ GraphClasper.tubeCores κ := by
    intro y t w hw hw1 hc
    obtain ⟨y', s, hs'⟩ := mem_iUnion.1 hc
    have e : modelToSphere (tube y' (s, 0)) = modelToSphere (tube y (t, w)) :=
      congrArg modelToSphere (injective_boxScale
        ((hκ y' (s, 0)).symm.trans ((congrArg Subtype.val hs').trans (hκ y (t, w)))))
    exact hw ((hf.1.2.2.2 y' y (s, 0) ⟨trivial, by simp⟩ _
      ⟨trivial, by simpa using hw1.le⟩).1 e).2.1.symm
  obtain ⟨F, hF, hFν⟩ := IsTopologicalRegluing.exists_comparison hκ' h h'
  obtain ⟨G, hG, hGν⟩ := IsTopologicalRegluing.exists_comparison hκ' h' h
  have hGF : ∀ x, G (F x) = x := fun x => by
    rcases h.2.2.2.1.ge (mem_univ x) with ⟨q, hq, rfl⟩ | hx
    · rw [hF q hq, hG q hq]
    · obtain ⟨y, q, hq, rfl⟩ := mem_iUnion.1 hx
      rw [hFν y q hq, hGν y q hq]
  have hFG : ∀ a, F (G a) = a := fun a => by
    rcases h'.2.2.2.1.ge (mem_univ a) with ⟨q, hq, rfl⟩ | hx
    · rw [hG q hq, hF q hq]
    · obtain ⟨y, q, hq, rfl⟩ := mem_iUnion.1 hx
      rw [hGν y q hq, hFν y q hq]
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := ⟨F, G, hGF, hFG⟩) (IsTopologicalRegluing.continuous_comparison hX h h' hF hFν)⟩

/-- The punctured result retracts onto the piece. -/
theorem nonempty_homotopyEquiv_cubePiece [Finite ι] [Nonempty ι]
    (hin : ∀ y p, boxScale (tube y p) ∈ interior standardCube)
    {N : BordismB.ClosedOrientedManifold 3}
    {f : threeSphere → N.carrier}
    {ν : ι → ℝ × ℂ → N.carrier}
    (hf : IsFramedSurgery (Manifold.sphereOrientation 3) (fun y => modelToSphere ∘ tube y)
      N.orientation f ν) :
    Nonempty (ContinuousMap.HomotopyEquiv (cubePiece f)
      ({f Knot.spherePole}ᶜ : Set N.carrier)) := by
  classical
  obtain ⟨hft, hfs, hfi, -⟩ := id hf
  set C := sphereCores tube
  have hC : IsClosed C := hft.isCompact_tubeCores.isClosed
  have hs := isOpenEmbedding_sphereScale
  set K := cubeOutside
  have hK : IsCompact K := isCompact_cubeOutside
  have hKC : K ⊆ Cᶜ := (cubeOutside_subset hin)
  have hpK : Knot.spherePole ∈ K := spherePole_mem_cubeOutside
  have hDK : (sphereScale '' standardCube)ᶜ ⊆ K := compl_image_cube_subset
  set A := cubePiece f
  have hA : IsClosed A :=
    (hf.isOpen_image isClosed_image_cube.isOpen_compl (hDK.trans hKC)).isClosed_compl
  set pt : N.carrier := f Knot.spherePole
  set W : Set N.carrier := {pt}ᶜ
  have hAW : A ⊆ W := by
    rintro a ha rfl
    refine ha ⟨_, ?_, rfl⟩
    rintro ⟨q, -, hq⟩
    have h1 : sphereScale q ∈ range sphereScale := mem_range_self q
    rw [range_sphereScale, hq] at h1
    exact h1 rfl
  set O : Set Space := (sphereScale ⁻¹' C)ᶜ
  have hO : IsOpen O := (hC.preimage hs.continuous).isOpen_compl
  have hΦ : IsOpenEmbedding (O.domRestrict fun q => f (sphereScale q)) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hfs.continuousOn.comp_continuous (hs.continuous.comp continuous_subtype_val)
        fun q => q.2) (fun q q' e => Subtype.ext (hs.injective (hfi q.2 q'.2 e))) fun U hU => ?_
    rw [show (O.domRestrict fun q => f (sphereScale q)) '' U =
      f '' (sphereScale '' (Subtype.val '' U)) by rw [image_image, image_image]; rfl]
    refine hf.isOpen_image (hs.isOpenMap _ (hO.isOpenMap_subtype_val U hU)) ?_
    rintro _ ⟨_, ⟨q, -, rfl⟩, rfl⟩
    exact q.2
  have : Nonempty O := ⟨⟨_, fun hc => hKC (show sphereScale (cubeClamp !₂[2, 0, 0]) ∈ K by
    rintro ⟨q, hq, e⟩
    rw [hs.injective e, interior_standardCube] at hq
    simpa [cubeClamp] using hq.1) hc⟩⟩
  let E := hΦ.toOpenPartialHomeomorph _
  set B : Set W := Subtype.val ⁻¹' (f '' K)
  have hB : IsClosed B :=
    ((hK.image_of_continuousOn (hfs.continuousOn.mono hKC)).isClosed).preimage
      continuous_subtype_val
  have hcover : (Subtype.val ⁻¹' A : Set W) ∪ B = univ := eq_univ_of_forall fun a =>
    (em ((a : N.carrier) ∈ A)).imp id fun ha => image_mono hDK (not_not.1 ha)
  have hBval : ∀ a ∈ B, ∃ q : O, (q : Space) ∉ interior standardCube ∧
      E.symm (a : N.carrier) = q ∧ f (sphereScale q) = a := by
    rintro a ⟨z, hz, hza⟩
    obtain ⟨q, rfl⟩ : z ∈ range sphereScale := by
      rw [range_sphereScale]
      rintro (rfl : z = Knot.spherePole)
      exact a.2 hza.symm
    refine ⟨⟨q, fun hc => hKC hz hc⟩, fun hq => hz ⟨q, hq, rfl⟩, ?_, hza⟩
    rw [← hza]
    exact hΦ.toOpenPartialHomeomorph_left_inv (x := ⟨q, fun hc => hKC hz hc⟩)
  have hEc : ContinuousOn (fun a : W => (E.symm (a : N.carrier) : Space)) B := by
    refine continuous_subtype_val.comp_continuousOn (E.symm.continuousOn.comp
      continuous_subtype_val.continuousOn fun a ha => ?_)
    obtain ⟨q, -, -, hq⟩ := hBval a ha
    exact ⟨q, trivial, hq⟩
  -- the homotopy
  let Hv : I × W → N.carrier := fun p => if (p.2 : N.carrier) ∈ A then p.2 else
    f (sphereScale ((1 - (p.1 : ℝ)) • (E.symm (p.2 : N.carrier) : Space) +
      (p.1 : ℝ) • cubeClamp (E.symm (p.2 : N.carrier))))
  have hagree : ∀ a ∈ B, (a : N.carrier) ∈ A → ∀ t : ℝ,
      f (sphereScale ((1 - t) • (E.symm (a : N.carrier) : Space) +
        t • cubeClamp (E.symm (a : N.carrier)))) = a := by
    intro a ha haA t
    obtain ⟨q, hq, hEq, hqa⟩ := hBval a ha
    have hqc : (q : Space) ∈ standardCube := by
      by_contra hn
      exact haA ⟨_, fun ⟨q', hq', e⟩ => hn (hs.injective e ▸ hq'), hqa⟩
    rw [hEq, cubeClamp_of_mem hqc, ← add_smul, sub_add_cancel, one_smul, hqa]
  have hseg : ∀ a ∈ B, ∀ t : I, sphereScale ((1 - (t : ℝ)) • (E.symm (a : N.carrier) : Space) +
      (t : ℝ) • cubeClamp (E.symm (a : N.carrier))) ∈ K := by
    intro a ha t
    obtain ⟨q, hq, hEq, -⟩ := hBval a ha
    rintro ⟨q', hq', e⟩
    rw [hEq] at e
    exact segment_cubeClamp_notMem hq t.2 (hs.injective e ▸ hq')
  have hHB : ∀ p : I × W, p.2 ∈ B → Hv p = f (sphereScale
      ((1 - (p.1 : ℝ)) • (E.symm (p.2 : N.carrier) : Space) +
        (p.1 : ℝ) • cubeClamp (E.symm (p.2 : N.carrier)))) := by
    intro p hp
    by_cases hA' : (p.2 : N.carrier) ∈ A
    · simp only [Hv, if_pos hA', hagree _ hp hA']
    · simp only [Hv, if_neg hA']
  have hHW : ∀ p, Hv p ∈ W := by
    intro p
    by_cases hA' : (p.2 : N.carrier) ∈ A
    · simpa only [Hv, if_pos hA'] using p.2.2
    · have hp : p.2 ∈ B := (hcover.ge (mem_univ p.2)).resolve_left hA'
      rw [hHB p hp]
      intro e
      have e' := hfi (hKC (hseg _ hp p.1)) (hKC hpK) e
      have h1 := mem_range_self (f := sphereScale) ((1 - (p.1 : ℝ)) •
        (E.symm (p.2 : N.carrier) : Space) + (p.1 : ℝ) • cubeClamp (E.symm (p.2 : N.carrier)))
      rw [range_sphereScale, e'] at h1
      exact h1 rfl
  have hHc : Continuous Hv := by
    rw [← continuousOn_univ, ← show (Prod.snd ⁻¹' (Subtype.val ⁻¹' A) ∪ Prod.snd ⁻¹' B :
      Set (I × W)) = univ by rw [← preimage_union, hcover, preimage_univ]]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((hA.preimage continuous_subtype_val).preimage continuous_snd)
      (hB.preimage continuous_snd)
    · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr
        fun p (hp : (p.2 : N.carrier) ∈ A) => if_pos hp
    · refine ContinuousOn.congr ?_ fun p hp => hHB p hp
      have he : ContinuousOn (fun p : I × W => (E.symm (p.2 : N.carrier) : Space))
          (Prod.snd ⁻¹' B) := hEc.comp continuous_snd.continuousOn fun p hp => hp
      refine (hfs.continuousOn.mono hKC).comp (hs.continuous.comp_continuousOn ?_)
        fun p hp => hseg _ hp p.1
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousOn.smul
        he).add ((continuous_subtype_val.comp continuous_fst).continuousOn.smul
          (continuous_cubeClamp.comp_continuousOn he))
  have hH1 : ∀ a : W, Hv (1, a) ∈ A := by
    intro a
    by_cases hA' : (a : N.carrier) ∈ A
    · simpa only [Hv, if_pos hA'] using hA'
    · have hp : a ∈ B := (hcover.ge (mem_univ a)).resolve_left hA'
      rw [hHB (1, a) hp]
      simp only [Icc.coe_one, sub_self, zero_smul, zero_add, one_smul]
      rintro ⟨z, hz, e⟩
      obtain ⟨q, hq, hEq, -⟩ := hBval a hp
      have hk := hseg a hp 1
      simp only [Icc.coe_one, sub_self, zero_smul, zero_add, one_smul] at hk
      exact hz ⟨_, cubeClamp_mem _, (hfi (hKC (hDK hz)) (hKC hk) e).symm⟩
  let incl : C(A, W) := ⟨inclusion hAW, continuous_inclusion hAW⟩
  let retr : C(W, A) :=
    ⟨fun a => ⟨Hv (1, a), hH1 a⟩, (hHc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have h0 : ∀ a : W, Hv (0, a) = a := by
    intro a
    by_cases hA' : (a : N.carrier) ∈ A
    · simp only [Hv, if_pos hA']
    · have hp : a ∈ B := (hcover.ge (mem_univ a)).resolve_left hA'
      obtain ⟨q, -, hEq, hqa⟩ := hBval a hp
      rw [hHB (0, a) hp]
      simp [hEq, hqa]
  let H : ContinuousMap.Homotopy (ContinuousMap.id W) (incl.comp retr) :=
    { toFun := fun p => ⟨Hv p, hHW p⟩
      continuous_toFun := hHc.subtype_mk _
      map_zero_left := fun a => Subtype.ext (h0 a)
      map_one_left := fun a => rfl }
  let eAW : ContinuousMap.HomotopyEquiv A W :=
    { toFun := incl
      invFun := retr
      left_inv := by
        have : retr.comp incl = ContinuousMap.id A := ContinuousMap.ext fun a =>
          Subtype.ext (if_pos a.2)
        rw [this]
      right_inv := ⟨H.symm⟩ }
  exact ⟨eAW⟩

end CubePiece

/-- Removing a point from a connected 3-manifold leaves it path connected, with the same
fundamental group. -/
theorem pathConnectedSpace_and_bijective_puncture {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [PathConnectedSpace M]
    (pt : M) :
    PathConnectedSpace ({pt}ᶜ : Set M) ∧ ∀ w : ({pt}ᶜ : Set M), Function.Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(({pt}ᶜ : Set M), M)) w) := by
  set W : Set M := {pt}ᶜ
  obtain ⟨i, hi, hii, hi0⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 3)) pt
  have hj : IsOpenEmbedding i := IsOpenEmbedding.of_continuous_injective_isOpenMap
    hi.contMDiff.continuous hii hi.isLocalHomeomorph.isOpenMap
  have hWp : IsPathConnected W := by
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have hV : IsOpen (range i) := hj.isOpen_range
    have hUV : W ∪ range i = univ := eq_univ_of_forall fun y => by
      rcases eq_or_ne y pt with rfl | hy
      · exact Or.inr ⟨0, hi0⟩
      · exact Or.inl hy
    refine isPathConnected_of_isOpen_union_of_inter isClosed_singleton.isOpen_compl hV hUV ?_
    have : W ∩ range i = i '' {0}ᶜ := by
      rw [image_compl_eq_range_sdiff_image hii, image_singleton, hi0, inter_comm]
      rfl
    rw [this]
    exact (isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) (0 : Space)).image
      hj.continuous
  have : PathConnectedSpace W := isPathConnected_iff_pathConnectedSpace.1 hWp
  have hπ : ∀ w : W, Function.Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(W, M)) w) := by
    intro w
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have hsc : ∀ S : Set Space, IsSimplyConnected S → IsSimplyConnected (i '' S) := fun S hS => by
      have := hS.simplyConnectedSpace
      exact (hj.isEmbedding.homeomorphImage S).symm.toHomotopyEquiv.simplyConnectedSpace
    refine FundamentalGroup.map_subtypeVal_bijective_of_compl_singleton isClosed_singleton
      (hj.isOpenMap _ (isOpen_ball (x := (0 : Space)) (ε := 1)))
      ⟨0, mem_ball_self one_pos, hi0⟩ (hsc _ ?_) ?_ w
    · have := (convex_ball (0 : Space) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
      exact SimplyConnectedSpace.ofContractible _
    · rw [← hi0, ← image_singleton, ← image_sdiff hii]
      exact hsc _ (Metric.isSimplyConnected_ball_diff_singleton one_pos)
  exact ⟨inferInstance, hπ⟩

/-- **Surgery on the cube is not trivial when that on the sphere is not**: if surgery on the
sphere along solid tori inside the dilated cube gives a manifold which is not simply connected
with trivial abelianised fundamental group, then a result of the same surgery on the cube is not
simply connected and has trivial first homology. -/
theorem not_simplyConnectedSpace_cubeSurgery {ι : Type} [Finite ι] [Nonempty ι]
    {tube : ι → ℝ × ℂ → ℝ × ℂ} (hin : ∀ y p, boxScale (tube y p) ∈ interior standardCube)
    {N : BordismB.ClosedOrientedManifold 3} {f : threeSphere → N.carrier}
    {ν : ι → ℝ × ℂ → N.carrier}
    (hf : IsFramedSurgery (Manifold.sphereOrientation 3) (fun y => modelToSphere ∘ tube y)
      N.orientation f ν) (hNc : PathConnectedSpace N.carrier)
    (hnsc : ¬ SimplyConnectedSpace N.carrier)
    (hab : ∀ x, Subsingleton (Abelianization (FundamentalGroup N.carrier x)))
    {X : Type} [TopologicalSpace X] [CompactSpace X]
    (hX : TopManifold.IsTopologicalManifold 3 X) {κ : ι → ℝ × ℂ → standardCube}
    (hκ : ∀ y q, (κ y q : Space) = boxScale (tube y q)) {φ : standardCube → X}
    {μ : ι → ℝ × ℂ → X} (h : IsTopologicalRegluing κ φ μ) :
    ¬ SimplyConnectedSpace X ∧ Subsingleton (firstHomology X) := by
  obtain ⟨Ψ⟩ := nonempty_homeomorph_cubePiece hin hf hX hκ h
  obtain ⟨eAW⟩ := nonempty_homotopyEquiv_cubePiece hin hf
  obtain ⟨hWp, hπ⟩ := pathConnectedSpace_and_bijective_puncture (f Knot.spherePole)
  set W : Set N.carrier := {f Knot.spherePole}ᶜ
  let eXW : ContinuousMap.HomotopyEquiv X W := Ψ.toHomotopyEquiv.trans eAW
  obtain ⟨w₀⟩ : Nonempty W := inferInstance
  refine ⟨fun hsc => hnsc ?_, ?_⟩
  · have : SimplyConnectedSpace W := eXW.symm.simplyConnectedSpace
    rw [simply_connected_iff_loops_nullhomotopic]
    refine ⟨hNc, fun x γ => ?_⟩
    have : Subsingleton (FundamentalGroup N.carrier (w₀ : N.carrier)) :=
      (hπ w₀).2.subsingleton
    have : Subsingleton (FundamentalGroup N.carrier x) :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (w₀ : N.carrier) x).toEquiv.symm
        |>.subsingleton
    exact Path.Homotopic.Quotient.eq.1 (Subsingleton.elim
      (α := FundamentalGroup N.carrier x) (Path.Homotopic.Quotient.mk γ) _)
  · let g := MulEquiv.ofBijective _ (hπ w₀)
    have : Subsingleton (Abelianization (FundamentalGroup W w₀)) := by
      have := hab (w₀ : N.carrier)
      exact g.abelianizationCongr.toEquiv.subsingleton
    have := Hurewicz.subsingleton_homology_one_of_abelianization (R := ℤ)
      (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv w₀
    exact
      (AlgebraicTopology.singularHomologyLinearEquivOfHomotopyEquiv _ 1 eXW).toEquiv.subsingleton

/-- **Surgery on the cube along the twisted Y-graph is not trivial**: a result is not simply
connected and has trivial first homology. -/
theorem not_simplyConnectedSpace_twistedSurgery {X : Type} [TopologicalSpace X] [CompactSpace X]
    (hX : TopManifold.IsTopologicalManifold 3 X) {κ : Fin 3 × Bool → ℝ × ℂ → standardCube}
    (hκ : ∀ y q, (κ y q : Space) = boxScale (twistedYTube y q)) {φ : standardCube → X}
    {μ : Fin 3 × Bool → ℝ × ℂ → X} (h : IsTopologicalRegluing κ φ μ) :
    ¬ SimplyConnectedSpace X ∧ Subsingleton (firstHomology X) := by
  obtain ⟨N, f, ν, hf, hNc, hnsc, hab⟩ := exists_twistedSurgery_sphere
  exact not_simplyConnectedSpace_cubeSurgery boxScale_twistedYTube_mem hf hNc hnsc hab hX hκ h

end FiniteTypeFoundations
