/-
A graph clasper around the puncture of the thickened punctured plane.
-/
import Canon.Lemmas.Clasper.RestrictOpens
import Canon.Lemmas.Clasper.ClaspWinding
import Canon.Lemmas.Clasper.CylinderEdge
import Canon.Lemmas.Clasper.SurgeryLink
import Canon.Lemmas.Clasper.Annulus
import Canon.Lemmas.Clasper.Interval
import Canon.Lemmas.Clasper.TurnLink
import Canon.Clasper.StringLink

/-!
# A clasp around a puncture

In the thickened punctured plane `(ℂ ∖ {0}) × [0, 1]` the edge from a leaf to a disk-leaf, with
the leaf around the puncture and the vertical arc over `26/5` through the disk-leaf, is an
admissible graph clasper of degree one.  Surgery on it carries the vertical arc to an arc which
winds once around the puncture, so the result is not isotopic to the vertical arc relative to
the end points: surgery on a graph clasper of degree one is not an isotopy in general.

The clasper is the standard one of the model space `ℝ × ℂ`, restricted to the complement of the
vertical axis, which runs through the hole of the leaf, and carried to the thickened punctured
plane by the map `(h, ζ) ↦ (ζ, 1/2 + arctan h / π)`.

## Main definitions and results

* `Clasper.puncturedPlane`, `Clasper.puncturedOrientation`: the punctured plane.
* `Clasper.puncturedStrand`: the vertical arc over `26/5`, a string link on one string.
* `Clasper.puncturedLeafEdge`: the graph clasper.
* `Clasper.isSurgeryMap_puncturedLeafEdge`, `Clasper.isAdmissible_puncturedLeafEdge`,
  `Clasper.isConnected_carrier_puncturedLeafEdge`: it is tame, admissible and connected.
* `Clasper.angle_sub_eq_of_equivalent`: the winding around the puncture is kept by an isotopy
  relative to the end points.
* `Clasper.exists_isSurgery_puncturedStrand_not_equivalent`: the result of the surgery is not
  equivalent to the vertical arc.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-! ### The thickened punctured plane -/

/-- The complement of the vertical axis in the model space `ℝ × ℂ`. -/
def axisCompl : Opens (ℝ × ℂ) :=
  ⟨{p | p.2 ≠ 0}, isOpen_ne_fun continuous_snd continuous_const⟩

/-- The punctured plane `ℂ ∖ {0}`, an open subset of the plane and so a surface. -/
def puncturedPlane : Opens ℂ := ⟨{z | z ≠ 0}, isOpen_ne⟩

instance : Nonempty axisCompl := ⟨⟨(0, 1), one_ne_zero⟩⟩

/-- The orientation of the punctured plane induced by the counterclockwise orientation of the
plane. -/
def puncturedOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) puncturedPlane :=
  PlanarDomain.planeOrientation.restrictOpens puncturedPlane

/-- The point `26/5` of the punctured plane. -/
def puncturedBase : puncturedPlane := ⟨26 / 5, by
  show (26 / 5 : ℂ) ≠ 0
  norm_num⟩

/-- The map `(h, ζ) ↦ (ζ, 1/2 + arctan h / π)` of the complement of the vertical axis in the
model space into the thickened punctured plane. -/
def puncturedCylinderMap (p : axisCompl) : puncturedPlane × unitInterval :=
  (⟨p.1.2, p.2⟩, cylHeight p.1.1)

/-- The map into the thickened punctured plane is smooth. -/
theorem contMDiff_puncturedCylinderMap :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) ∞ puncturedCylinderMap := by
  refine ContMDiff.prodMk ?_
    (contMDiff_cylHeight.comp (contDiff_fst.contMDiff.comp contMDiff_subtype_val))
  refine (ContMDiff.subtypeVal_comp_iff puncturedPlane _).1 ?_
  exact contDiff_snd.contMDiff.comp contMDiff_subtype_val

/-- The map into the thickened punctured plane is injective. -/
theorem injective_puncturedCylinderMap : Function.Injective puncturedCylinderMap := fun _ _ h =>
  Subtype.ext (Prod.ext (strictMono_cylHeight.injective (congrArg Prod.snd h))
    (congrArg (fun z : puncturedPlane × unitInterval => (z.1 : ℂ)) h))

/-- The map into the thickened punctured plane takes its values in the interior. -/
theorem puncturedCylinderMap_mem_interior (p : axisCompl) :
    puncturedCylinderMap p ∈ (𝓘(ℝ, ℂ).prod (𝓡∂ 1)).interior (puncturedPlane × unitInterval) := by
  rw [ModelWithCorners.interior_prod]
  exact ⟨by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _, cylHeight_mem_interior _⟩

/-- The map into the thickened punctured plane preserves orientation, from the standard
orientation of `ℝ × ℂ` to the product orientation. -/
theorem preserves_puncturedCylinderMap :
    (stdOr.restrictOpens axisCompl).Preserves
      (puncturedOrientation.prod (Manifold.Orientation.icc 0 1)) puncturedCylinderMap := by
  intro p
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) puncturedCylinderMap p :=
    contMDiff_puncturedCylinderMap.mdifferentiableAt (by simp)
  have hιd : MDifferentiableAt (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (𝓘(ℝ, ℂ).prod (𝓡∂ 1))
      (Prod.map (Subtype.val : puncturedPlane → ℂ) (id : unitInterval → unitInterval))
      (puncturedCylinderMap p) :=
    ((contMDiff_subtype_val (n := 1)).prodMap contMDiff_id).mdifferentiableAt one_ne_zero
  have hι : (puncturedOrientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt
      (PlanarDomain.planeOrientation.prod (Manifold.Orientation.icc 0 1))
      (Prod.map (Subtype.val : puncturedPlane → ℂ) (id : unitInterval → unitInterval))
      (puncturedCylinderMap p) :=
    Manifold.Orientation.PreservesAt.prodMap
      (PlanarDomain.planeOrientation.restrictOpens_preserves puncturedPlane _)
      (Manifold.Orientation.preservesAt_id _ _)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) mdifferentiableAt_id
  have hcomp : (stdOr.restrictOpens axisCompl).PreservesAt
      (PlanarDomain.planeOrientation.prod (Manifold.Orientation.icc 0 1))
      (Prod.map (Subtype.val : puncturedPlane → ℂ) (id : unitInterval → unitInterval) ∘
        puncturedCylinderMap) p := by
    have h1 : Prod.map (Subtype.val : puncturedPlane → ℂ) (id : unitInterval → unitInterval) ∘
        puncturedCylinderMap = cylinderMap (id : ℂ → ℂ) ∘ (Subtype.val : axisCompl → ℝ × ℂ) :=
      rfl
    rw [h1]
    exact Manifold.Orientation.PreservesAt.comp
      (preserves_cylinderMap contMDiff_id (Manifold.Orientation.Preserves.id _) p.1)
      (stdOr.restrictOpens_preserves axisCompl p)
      ((contMDiff_cylinderMap contMDiff_id).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  exact Manifold.Orientation.PreservesAt.of_comp_left hι hcomp hιd hd

/-! ### The vertical arc and the clasper -/

/-- The vertical arc over the point `26/5` in the thickened punctured plane, a string link on
one string. -/
def puncturedStrand : StringLink 𝓘(ℝ, ℂ) (fun _ : Fin 1 => puncturedBase) :=
  trivialStringLink (I := 𝓘(ℝ, ℂ)) (fun _ : Fin 1 => puncturedBase)
    (Function.injective_of_subsingleton _)

/-- The vertical arc over `26/5` at the level `t`. -/
theorem puncturedStrand_arc (i : Fin 1) (t : unitInterval) :
    puncturedStrand.arc i t = (puncturedBase, t) := rfl

/-- The map into the thickened punctured plane pulls the vertical arc over `26/5` back to the
part off the axis of the two vertical lines over `0` and `26/5`. -/
theorem puncturedCylinderMap_mem_carrier_iff (p : axisCompl) :
    puncturedCylinderMap p ∈ puncturedStrand.carrier ↔
      p ∈ (Subtype.val : axisCompl → ℝ × ℂ) ⁻¹' stdLines := by
  rw [Link.mem_carrier]
  constructor
  · rintro (⟨i, t, ht⟩ | ⟨j, -⟩)
    · rw [puncturedStrand_arc] at ht
      have h1 : (26 / 5 : ℂ) = p.1.2 :=
        congrArg (fun z : puncturedPlane × unitInterval => (z.1 : ℂ)) ht
      exact Or.inr h1.symm
    · exact j.elim0
  · rintro (h | h)
    · exact absurd h p.2
    · refine Or.inl ⟨0, cylHeight p.1.1, ?_⟩
      rw [puncturedStrand_arc]
      exact Prod.ext (Subtype.ext h.symm) rfl

/-- The two chart domains of the edge from a leaf to a disk-leaf lie off the vertical axis. -/
theorem leafEdge_nhd_subset_axisCompl :
    leafDomain ∪ stdFlip false '' diskLeafDomain ⊆ axisCompl := fun _ hq =>
  snd_ne_zero_of_mem_leafEdge_nhd hq

/-- The new solid tori of the surgery on the clasp lie off the vertical axis. -/
theorem claspNu_mem_axisCompl (x : Fin 1 × Bool) {q : ℝ × ℂ}
    (hq : q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) : claspNu x q ∈ axisCompl := by
  have hn : ‖q.2‖ < 1 := mem_ball_zero_iff.1 hq.2
  obtain ⟨i, b⟩ := x
  cases b
  · exact leafEdge_nhd_subset_axisCompl
      (claspXi_mem_leafEdge_nhd (claspSlide_mem_claspDom_of_norm_lt hn))
  · show claspNuTwo q ∈ axisCompl
    rcases eq_or_ne q.2 0 with h0 | h0
    · have hq0 : q = (q.1, 0) := Prod.ext rfl h0
      rw [hq0, claspNuTwo_zero]
      exact leafEdge_nhd_subset_axisCompl
        (Or.inl (stdTube_mem_leafDomain_of_norm_le_two _ (by simp)).1)
    · rw [claspNuTwo_of_ne_zero h0]
      refine claspSurgery_snd_ne_zero (stdFlip_claspPolar_not_mem_cores h0 (by linarith)) ?_
      refine snd_ne_zero_of_mem_leafEdge_nhd (Or.inr ⟨_, ?_, rfl⟩)
      exact (stdTube_mem_leafDomain_of_norm_le_two (Complex.arg q.2)
        (w := (‖q.2‖ : ℂ) * Complex.exp (-((q.1 : ℂ) * Complex.I))) (by
          rw [norm_mul, norm_exp_neg_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
          linarith)).1.1

/-- The edge from a leaf to a disk-leaf as a graph clasper in the complement of the vertical
axis, for the line over `26/5`: the leaf runs around the axis, which is no longer there. -/
def axisLeafEdge : GraphClasper (stdOr.restrictOpens axisCompl)
    ((Subtype.val : axisCompl → ℝ × ℂ) ⁻¹' stdLines) :=
  stdLeafEdge.restrictOpens axisCompl
    ((isSurgeryTube_leafEdge : stdLeafEdge.IsSurgeryTube _ _).exists_isAtlas_of_subset
      leafEdge_nhd_subset_axisCompl)

/-- The surgery map of the clasp, as a map of the complement of the vertical axis. -/
def axisSurgery : axisCompl → axisCompl := opensLift axisCompl (claspSurgery ∘ Subtype.val)

/-- The surgery map of the clasp realises surgery on the edge from a leaf to a disk-leaf in the
complement of the vertical axis. -/
theorem isSurgeryMap_axisLeafEdge : axisLeafEdge.IsSurgeryMap axisSurgery := by
  obtain ⟨K, hK, hKN, hfK⟩ := exists_isCompact_claspSurgery_leafEdge_nhd
  exact GraphClasper.IsSurgeryMap.restrictOpens
    (isSurgeryTube_leafEdge : stdLeafEdge.IsSurgeryTube _ _) leafEdge_nhd_subset_axisCompl hK hKN
    hfK (isTubeRegluing_of_t2 claspSurgery_spec.2) fun x _ hq => claspNu_mem_axisCompl x hq

/-- The edge from a leaf to a disk-leaf in the thickened punctured plane, a graph clasper for
the vertical arc over `26/5`: the arc runs once through the disk-leaf, and the leaf runs around
the puncture. -/
def puncturedLeafEdge : GraphClasper (puncturedOrientation.prod (Manifold.Orientation.icc 0 1))
    puncturedStrand.carrier :=
  axisLeafEdge.map _ _ puncturedCylinderMap contMDiff_puncturedCylinderMap
    injective_puncturedCylinderMap preserves_puncturedCylinderMap
    puncturedCylinderMap_mem_interior puncturedCylinderMap_mem_carrier_iff

/-- The surgery map of the clasp, transported to the thickened punctured plane and extended by
the identity. -/
def puncturedSurgery : puncturedPlane × unitInterval → puncturedPlane × unitInterval :=
  Function.extend puncturedCylinderMap (puncturedCylinderMap ∘ axisSurgery) id

/-- The transported surgery map realises surgery on the edge from a leaf to a disk-leaf in the
thickened punctured plane: the clasper is tame. -/
theorem isSurgeryMap_puncturedLeafEdge : puncturedLeafEdge.IsSurgeryMap puncturedSurgery :=
  isSurgeryMap_axisLeafEdge.map _ _ _ _ _

/-- The surface of the edge from a leaf to a disk-leaf in the thickened punctured plane is
connected. -/
theorem isConnected_carrier_puncturedLeafEdge : IsConnected puncturedLeafEdge.carrier := by
  have hsub : stdLeafEdge.carrier ⊆ range (Subtype.val : axisCompl → ℝ × ℂ) := by
    intro q hq
    refine ⟨⟨q, ?_⟩, rfl⟩
    show q.2 ≠ 0
    have hq' : q ∈ stdAnnulus ∪ stdFlip false '' stdDisc ∪ stdBand := by
      rw [← leafEdge_carrier]
      exact hq
    rcases hq' with (hq' | ⟨p, hp, rfl⟩) | hq'
    · intro h0
      have h1 : (1 : ℝ) / 2 ≤ ‖q.2‖ := hq'.2
      rw [h0, norm_zero] at h1
      norm_num at h1
    · rw [stdFlip_false_apply]
      intro h0
      have h1 : p.2 = 26 / 5 := (sub_eq_zero.1 h0).symm
      have h2 : ‖p.2‖ ≤ 29 / 10 := hp.2.1
      rw [h1] at h2
      norm_num at h2
    · intro h0
      have h1 : (2 : ℝ) ≤ q.2.re := hq'.2.1
      rw [h0] at h1
      norm_num at h1
  have hc : puncturedLeafEdge.carrier =
      puncturedCylinderMap '' ((Subtype.val : axisCompl → ℝ × ℂ) ⁻¹' stdLeafEdge.carrier) := by
    unfold puncturedLeafEdge
    rw [GraphClasper.carrier_map]
    exact congrArg _ (GraphClasper.carrier_restrictOpens _ _)
  rw [hc]
  exact (stdLeafEdge_spec.2.1.preimage_of_isOpenMap Subtype.val_injective
    axisCompl.isOpen.isOpenMap_subtype_val hsub).image _
    contMDiff_puncturedCylinderMap.continuous.continuousOn

/-- A graph clasper with a connected surface and a disk-leaf is admissible. -/
theorem GraphClasper.isAdmissible_of_isConnected {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
    {γ : Set M} {G : GraphClasper o γ} (h : IsConnected G.carrier) (d : Fin G.numDiskLeaves) :
    G.IsAdmissible := fun x hx =>
  ⟨d, by rw [h.isPreconnected.connectedComponentIn hx]; exact G.diskLeaf_subset_carrier d⟩

/-- The edge from a leaf to a disk-leaf in the thickened punctured plane is admissible. -/
theorem isAdmissible_puncturedLeafEdge : puncturedLeafEdge.IsAdmissible :=
  GraphClasper.isAdmissible_of_isConnected isConnected_carrier_puncturedLeafEdge (0 : Fin 1)

/-! ### The arc after surgery -/

/-- The transported surgery map on the vertical arc over `26/5`, at the level of the height `h`
of the model space. -/
theorem puncturedSurgery_strand (h : ℝ) :
    puncturedSurgery (puncturedBase, cylHeight h) =
      (⟨claspStrand h, claspStrand_ne_zero h⟩, cylHeight (claspSurgery (h, 26 / 5)).1) := by
  have hp : ((h, 26 / 5) : ℝ × ℂ) ∈ axisCompl := by
    show (26 / 5 : ℂ) ≠ 0
    norm_num
  have h1 : (puncturedBase, cylHeight h) = puncturedCylinderMap ⟨(h, 26 / 5), hp⟩ := rfl
  have h2 : (axisSurgery ⟨(h, 26 / 5), hp⟩ : ℝ × ℂ) = claspSurgery (h, 26 / 5) :=
    coe_opensLift (g := claspSurgery ∘ Subtype.val) (claspStrand_ne_zero h)
  rw [h1, puncturedSurgery, injective_puncturedCylinderMap.extend_apply]
  refine Prod.ext (Subtype.ext ?_) ?_
  · show (axisSurgery ⟨(h, 26 / 5), hp⟩ : ℝ × ℂ).2 = claspStrand h
    rw [h2]
    rfl
  · show cylHeight (axisSurgery ⟨(h, 26 / 5), hp⟩ : ℝ × ℂ).1 = _
    rw [h2]

/-- The transported surgery map fixes the two end points of the vertical arc. -/
theorem puncturedSurgery_of_end {s : unitInterval} (hs : (s : ℝ) = 0 ∨ (s : ℝ) = 1) :
    puncturedSurgery (puncturedBase, s) = (puncturedBase, s) := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨p, hp⟩
  have h1 : (cylHeight p.1.1 : ℝ) = s := congrArg (fun z : puncturedPlane × unitInterval =>
    (z.2 : ℝ)) hp
  rw [coe_cylHeight] at h1
  have h2 := cylHeightReal_pos p.1.1
  have h3 := cylHeightReal_lt_one p.1.1
  rcases hs with hs | hs <;> linarith

/-- A point of the open interval is the level of the height `tan (π (s - 1/2))`. -/
theorem cylHeight_tan {s : unitInterval} (h0 : 0 < (s : ℝ)) (h1 : (s : ℝ) < 1) :
    cylHeight (Real.tan (Real.pi * ((s : ℝ) - 1 / 2))) = s := by
  apply Subtype.ext
  rw [coe_cylHeight, cylHeightReal, Real.arctan_tan (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])]
  field_simp
  ring

/-- The plane coordinate of the image of the vertical arc under the transported surgery map: at
the level `s` it is the point of the path `claspStrand` at the height `tan (π (s' - 1/2))`,
where `s'` is `s` cut off at `1/4` and `3/4`; below `1/4` and above `3/4` the arc is not
moved. -/
theorem coe_puncturedSurgery_fst (s : unitInterval) :
    ((puncturedSurgery (puncturedBase, s)).1 : ℂ) =
      claspStrand (Real.tan (Real.pi * (max (1 / 4) (min (3 / 4) (s : ℝ)) - 1 / 2))) := by
  have hπ := Real.pi_pos
  have ht1 : Real.tan (Real.pi * ((3 : ℝ) / 4 - 1 / 2)) = 1 := by
    rw [show Real.pi * ((3 : ℝ) / 4 - 1 / 2) = Real.pi / 4 by ring, Real.tan_pi_div_four]
  have ht0 : Real.tan (Real.pi * ((1 : ℝ) / 4 - 1 / 2)) = -1 := by
    rw [show Real.pi * ((1 : ℝ) / 4 - 1 / 2) = -(Real.pi / 4) by ring, Real.tan_neg,
      Real.tan_pi_div_four]
  have hbase : ((puncturedBase : puncturedPlane) : ℂ) = 26 / 5 := rfl
  rcases lt_or_ge (s : ℝ) (1 / 4) with hlo | hlo
  · rw [min_eq_right (by linarith), max_eq_left hlo.le, ht0,
      claspStrand_of_one_le_abs (by simp)]
    rcases eq_or_lt_of_le s.2.1 with h0 | h0
    · rw [puncturedSurgery_of_end (Or.inl h0.symm), hbase]
    · rw [← cylHeight_tan h0 (by linarith), puncturedSurgery_strand]
      show claspStrand _ = 26 / 5
      refine claspStrand_of_one_le_abs ?_
      have hlt : Real.tan (Real.pi * ((s : ℝ) - 1 / 2)) < -1 := by
        rw [← ht0]
        exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by nlinarith) (by nlinarith)
          (by nlinarith)
      rw [abs_of_neg (by linarith)]
      linarith
  · rcases le_or_gt (s : ℝ) (3 / 4) with hhi | hhi
    · rw [min_eq_right hhi, max_eq_right hlo, ← cylHeight_tan (s := s) (by linarith)
        (by linarith), puncturedSurgery_strand, cylHeight_tan (by linarith) (by linarith)]
    · rw [min_eq_left hhi.le, max_eq_right (by norm_num), ht1,
        claspStrand_of_one_le_abs (by simp)]
      rcases eq_or_lt_of_le s.2.2 with h1 | h1
      · rw [puncturedSurgery_of_end (Or.inr h1), hbase]
      · rw [← cylHeight_tan (by linarith) h1, puncturedSurgery_strand]
        show claspStrand _ = 26 / 5
        refine claspStrand_of_one_le_abs ?_
        have hlt : 1 < Real.tan (Real.pi * ((s : ℝ) - 1 / 2)) := by
          rw [← ht1]
          exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by nlinarith) (by nlinarith)
            (by nlinarith)
        rw [abs_of_pos (by linarith)]
        exact hlt.le

/-! ### The winding around the puncture -/

/-- The winding around the puncture of a string link on one string in the thickened punctured
plane is kept by an isotopy relative to the end points: if `β` and `β'` are continuous angle
functions of the plane coordinates of two equivalent string links, they increase by the same
amount from the bottom to the top. -/
theorem angle_sub_eq_of_equivalent {x : puncturedPlane}
    {γ γ' : StringLink 𝓘(ℝ, ℂ) (fun _ : Fin 1 => x)} (h : γ.Equivalent γ') {β β' : ℝ → ℝ}
    (hβ : Continuous β) (hβ' : Continuous β')
    (hγ : ∀ s : unitInterval, Jordan.dir ((γ.arc 0 s).1 : ℂ) = Circle.exp (β s))
    (hγ' : ∀ s : unitInterval, Jordan.dir ((γ'.arc 0 s).1 : ℂ) = Circle.exp (β' s)) :
    β 1 - β 0 = β' 1 - β' 0 := by
  obtain ⟨ψ, hsm, hψ0, hfix, harc, -⟩ := h
  obtain ⟨φ, hφ0, hφ⟩ := harc 0
  have hφ1 := diffeomorph_Icc_apply_one hφ0
  have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := Set.projIcc_left _
  have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := Set.projIcc_right _
  have hcφ : Continuous fun s : ℝ => φ (Set.projIcc 0 1 zero_le_one s) :=
    φ.continuous.comp continuous_projIcc
  have hc : Continuous fun s : ℝ => γ.arc 0 (φ (Set.projIcc 0 1 zero_le_one s)) :=
    (γ.continuous_arc 0).comp hcφ
  have hF : Continuous fun p : ℝ × ℝ =>
      Jordan.dir ((ψ p.1 (γ.arc 0 (φ (Set.projIcc 0 1 zero_le_one p.2)))).1 : ℂ) :=
    Jordan.continuousOn_dir.comp_continuous
      (continuous_subtype_val.comp (continuous_fst.comp
        (hsm.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd)))))
      fun p => (ψ p.1 (γ.arc 0 (φ (Set.projIcc 0 1 zero_le_one p.2)))).1.2
  have hside0 : ∀ t, ψ t (γ.arc 0 (φ (Set.projIcc 0 1 zero_le_one 0))) =
      (x, (0 : unitInterval)) := by
    intro t
    rw [hp0, hφ0, γ.arc_zero]
    exact hfix t (0, false)
  have hside1 : ∀ t, ψ t (γ.arc 0 (φ (Set.projIcc 0 1 zero_le_one 1))) =
      (x, (1 : unitInterval)) := by
    intro t
    rw [hp1, hφ1, γ.arc_one]
    exact hfix t (0, true)
  have key := Circle.angle_sub_eq_of_homotopy_rel hF
    (fun t => by simp only [hside0]) (fun t => by simp only [hside1])
    (β := fun s => β (φ (Set.projIcc 0 1 zero_le_one s)))
    (β' := fun s => β' (Set.projIcc 0 1 zero_le_one s))
    (hβ.comp (continuous_subtype_val.comp hcφ))
    (hβ'.comp (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one))))
    (fun s => by
      show Jordan.dir ((ψ 0 (γ.arc 0 (φ (Set.projIcc 0 1 zero_le_one s)))).1 : ℂ) = _
      rw [hψ0]
      exact hγ _)
    (fun s => by
      show Jordan.dir ((ψ 1 (γ.arc 0 (φ (Set.projIcc 0 1 zero_le_one s)))).1 : ℂ) = _
      rw [← hφ]
      exact hγ' _)
  simp only [hp0, hp1, hφ0, hφ1] at key
  simpa using key

/-- **An `A_1`-type surgery that is not an isotopy, between string links.**  In the thickened
punctured plane, the edge from a leaf to a disk-leaf is an admissible graph clasper for the
vertical arc over `26/5`, connected, with one leaf, one disk-leaf and no node.  The result of
surgery on it is a string link which is not equivalent to the vertical arc: it winds once
around the puncture, and the winding is kept by an isotopy relative to the end points. -/
theorem exists_isSurgery_puncturedStrand_not_equivalent :
    ∃ γ' : StringLink 𝓘(ℝ, ℂ) (fun _ : Fin 1 => puncturedBase),
      puncturedStrand.IsSurgery puncturedLeafEdge γ' ∧ ¬ puncturedStrand.Equivalent γ' := by
  obtain ⟨γ', hs, harc, -⟩ := Link.exists_isSurgery_of_isSurgeryMap (γ := puncturedStrand)
    isSurgeryMap_puncturedLeafEdge
  refine ⟨γ', hs, fun he => ?_⟩
  obtain ⟨θ, hθc, hθ, hθ1⟩ := exists_angle_claspStrand
  have hg : Continuous fun s : ℝ =>
      Real.tan (Real.pi * (max (1 / 4) (min (3 / 4) s) - 1 / 2)) := by
    refine Real.continuousOn_tan_Ioo.comp_continuous (by fun_prop) fun s => ?_
    have h1 : (1 : ℝ) / 4 ≤ max (1 / 4) (min (3 / 4) s) := le_max_left _ _
    have h2 : max (1 / 4) (min (3 / 4) s) ≤ (3 : ℝ) / 4 :=
      max_le (by norm_num) (min_le_left _ _)
    constructor <;> nlinarith [Real.pi_pos]
  have key := angle_sub_eq_of_equivalent he (β := fun _ => 0)
    (β' := fun s => θ (Real.tan (Real.pi * (max (1 / 4) (min (3 / 4) s) - 1 / 2))))
    continuous_const (hθc.comp hg)
    (fun s => by
      rw [puncturedStrand_arc, Circle.exp_zero]
      have h1 : ((puncturedBase : puncturedPlane) : ℂ) = ((26 / 5 : ℝ) : ℂ) := by
        show (26 / 5 : ℂ) = _
        push_cast
        rfl
      rw [h1]
      exact dir_ofReal_of_pos (by norm_num))
    (fun s => by rw [harc, puncturedStrand_arc, coe_puncturedSurgery_fst, hθ])
  have e1 : Real.tan (Real.pi * (max (1 / 4) (min (3 / 4) (1 : ℝ)) - 1 / 2)) = 1 := by
    rw [min_eq_left (by norm_num), max_eq_right (by norm_num),
      show Real.pi * ((3 : ℝ) / 4 - 1 / 2) = Real.pi / 4 by ring, Real.tan_pi_div_four]
  have e0 : Real.tan (Real.pi * (max (1 / 4) (min (3 / 4) (0 : ℝ)) - 1 / 2)) = -1 := by
    rw [min_eq_right (by norm_num), max_eq_left (by norm_num),
      show Real.pi * ((1 : ℝ) / 4 - 1 / 2) = -(Real.pi / 4) by ring, Real.tan_neg,
      Real.tan_pi_div_four]
  simp only [e1, e0] at key
  linarith [Real.pi_pos]

end Clasper
