/-
The band between a handlebody and the surface of its lens, in space.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LineOrientation
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FlagCylinder
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.BandLevel
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Complement
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.SheetGerm

/-!
# The band in space

The cylinder over the surface of genus `g` lies in the rounded handlebody as the points outside
the open handlebody: a point goes to the point of the normal line over its place where the rounded
profile has the level of its height.  Inside, it is a local diffeomorphism that keeps orientation.
At the start it runs along the collar in space, and over the flat part it is vertical.

## Main definitions

* `FieldTheoryResults.Orbifold.bandPoint`: the point of space with a foot on the surface and a level.
* `FieldTheoryResults.Orbifold.bandMap`: the band.

## Main results

* `FieldTheoryResults.Orbifold.range_bandMap`, `injective_bandMap`: the band fills the closed complement.
* `FieldTheoryResults.Orbifold.regular_bandMap`: it is a local diffeomorphism with the orientation.
* `FieldTheoryResults.Orbifold.eventually_bandMap_inCollar`, `eventually_bandMap_outCollar`: the two ends.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Manifold (halfLineMk halfLineCoord lineOrientation)
open RibbonGraphB (spaceOrientation)
open Canon.HandlebodyProfile (Surface rounded edge edge_pos)
open Canon.RegularFunction (incl)
open Canon.StandardCollar (normalMap band climb sink level)
open Canon.StandardSurface (lift sign)
open Canon.DoubleModel (collarLevel levelMap spaceCollar boundarySurface)
open SkeinStructure.GraphBasis (Model.openSolid)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g : ℕ}

/-- The point of space on the normal line over a point of the surface where the rounded profile
has a given level. -/
def bandPoint (g : ℕ) (p : Surface g × ℝ) : ℝ × ℝ × ℝ :=
  Knot.coords3 (normalMap g (sink g p))

/-- The rounded profile at such a point is the level. -/
theorem rounded_bandPoint {p : Surface g × ℝ} (hp : p.2 ∈ Ico 0 (level g)) :
    rounded g (Skein.ofCoords3 (bandPoint g p)) = p.2 := by
  rw [bandPoint, Skein.ofCoords3_coords3]
  exact congrArg Prod.snd (Canon.DoubleModel.sink_spec_of_mem_Ico hp).2

/-- At the level zero it is the point of the surface. -/
theorem bandPoint_zero (a : Surface g) : bandPoint g (a, 0) = Knot.coords3 (incl a) := by
  obtain ⟨h1, h2⟩ := Canon.DoubleModel.sink_spec_of_mem_Ico (p := (a, (0 : ℝ)))
    ⟨le_rfl, (Canon.StandardCollar.level_spec g).1⟩
  have hw := (Canon.StandardCollar.width_spec g).1
  have h0 : (a, (0 : ℝ)) ∈ band g := ⟨mem_univ _, by linarith, by linarith⟩
  have hs : sink g (a, (0 : ℝ)) = (a, 0) := Canon.StandardCollar.injOn_climb g h1 h0
    (h2.trans (Prod.ext rfl (Canon.StandardCollar.rounded_normalMap_zero g a).symm))
  rw [bandPoint, hs]
  simp [normalMap]

/-- A point is known by its foot and level. -/
theorem injOn_bandPoint (g : ℕ) : InjOn (bandPoint g) {p | p.2 ∈ Ico 0 (level g)} := by
  intro p hp q hq e
  obtain ⟨hpb, hpe⟩ := Canon.DoubleModel.sink_spec_of_mem_Ico hp
  obtain ⟨hqb, hqe⟩ := Canon.DoubleModel.sink_spec_of_mem_Ico hq
  rw [← hpe, ← hqe,
    (Canon.StandardCollar.width_spec g).2.1 hpb hqb (Knot.coords3_injective e)]

/-- Down to the surface the point depends smoothly on foot and level. -/
theorem contMDiffAt_bandPoint {p : Surface g × ℝ} (hp : p.2 ∈ Ico 0 (level g)) :
    ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (bandPoint g) p :=
  (Knot.coords3.contMDiff.comp (Canon.StandardCollar.contMDiff_normalMap g)).contMDiffAt.comp p
    (Canon.DoubleModel.contMDiffAt_sink_of_mem_Ico hp)

/-- Off the surface foot and level give the orientation of space. -/
theorem preservesAt_bandPoint {p : Surface g × ℝ} (hp : p.2 ∈ Ioo 0 (level g)) :
    ((Manifold.Orientation.ofOther (boundarySurface g).orientation).prod
      lineOrientation).PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
        (bandPoint g) p := by
  obtain ⟨a, v⟩ := p
  obtain ⟨s, hs⟩ : ∃ s, Real.sigmoid s = v / level g :=
    (Set.ext_iff.1 Real.range_sigmoid _).2 ⟨div_pos hp.1 (hp.1.trans hp.2),
      (div_lt_one (hp.1.trans hp.2)).2 hp.2⟩
  obtain rfl : collarLevel g s = v := by
    rw [collarLevel, hs, mul_div_cancel₀ _ (hp.1.trans hp.2).ne']
  have hc : ((Manifold.Orientation.ofOther (boundarySurface g).orientation).prod
      lineOrientation).Preserves (Manifold.Orientation.euclidean 3) (spaceCollar g) := by
    refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_
    rw [Manifold.Orientation.toOther_prod, GilmerMasbaum.toOther_lineOrientation,
      Manifold.Orientation.toOther_euclidean, Manifold.Orientation.toOther_ofOther]
    exact Canon.DoubleModel.isOrientationPreserving_spaceCollar g
  have hd := (Canon.DoubleModel.contDiff_collarLevel g).differentiable (by simp) s
  have hl : ((Manifold.Orientation.ofOther (boundarySurface g).orientation).prod
      lineOrientation).PreservesAt
        ((Manifold.Orientation.ofOther (boundarySurface g).orientation).prod lineOrientation)
        (levelMap g) (a, s) :=
    Manifold.Orientation.PreservesAt.prodMap (p := (a, s))
      (Manifold.Orientation.preservesAt_id _ a)
      (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hd.hasDerivAt
        (Canon.DoubleModel.deriv_collarLevel_pos g s) _)
      mdifferentiableAt_id hd.mdifferentiableAt
  have hsd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (spaceCollar g) (a, s) :=
    (Canon.DoubleModel.isLocalDiffeomorph_spaceCollar g _).mdifferentiableAt (by simp)
  exact Manifold.Orientation.PreservesAt.of_comp_right (j := levelMap g) (w := (a, s)) hl
    ((CGP.UnitBall.preserves_coords3 _).comp (hc _)
      (Knot.coords3.contMDiff.mdifferentiableAt (n := ∞) (by simp)) hsd)
    ((contMDiffAt_bandPoint ⟨hp.1.le, hp.2⟩).mdifferentiableAt (by simp))
    ((Canon.DoubleModel.contMDiff_levelMap g).mdifferentiableAt (by simp))

/-- Over the flat part the gradient is vertical. -/
theorem gradient_of_flat {u : ℝ × ℝ} (hu : ∀ᶠ v in 𝓝 u, planeProfile g v = edge) (z : ℝ) :
    Canon.StandardCollar.gradient g !₂[u.1, u.2, z] = !₂[0, 0, -(2 * z)] := by
  have hev : rounded g =ᶠ[𝓝 !₂[u.1, u.2, z]] fun p => edge - p 2 ^ 2 := by
    have hc : Tendsto (fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1)) (𝓝 !₂[u.1, u.2, z])
        (𝓝 u) := by
      have h : Continuous fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1) := by fun_prop
      simpa using h.tendsto !₂[u.1, u.2, z]
    filter_upwards [hc.eventually hu] with p hp
    rw [planeProfile_eq] at hp
    rw [rounded, Canon.HandlebodyProfile.profile_congr (q' := !₂[p 0, p 1, 0]) (by simp) (by simp),
      hp]
  have hd : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => edge - p 2 ^ 2)
      (-((2 * z) • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)))
      !₂[u.1, u.2, z] := by
    simpa using (((EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := !₂[u.1, u.2, z])).pow 2).const_sub edge
  ext i
  simp only [Canon.StandardCollar.gradient, hev.fderiv_eq, hd.fderiv]
  fin_cases i <;> simp

/-- **Over the flat part the band is vertical**, on both sheets. -/
theorem bandPoint_lift (c : Bool) {u : ℝ × ℝ} (hu : ∀ᶠ v in 𝓝 u, planeProfile g v = edge)
    {v : ℝ} (hv : v ∈ Ico 0 (level g)) :
    bandPoint g (lift g c u, v) = (u.1, u.2, sign c * √(edge - v)) := by
  have he : planeProfile g u = edge := hu.self_of_nhds
  have hline : ∀ t, normalMap g (lift g c u, t) =
      !₂[u.1, u.2, sign c * √edge * (1 - 2 * t)] := fun t => by
    rw [normalMap, incl_sheet (he ▸ edge_pos.le), he, gradient_of_flat hu]
    ext i
    fin_cases i <;> simp
    ring
  have hval : ∀ t, rounded g (normalMap g (lift g c u, t)) = edge * (1 - (1 - 2 * t) ^ 2) :=
      fun t => by
    rw [hline, rounded, Canon.HandlebodyProfile.profile_congr (q' := !₂[u.1, u.2, 0]) (by simp)
      (by simp), ← planeProfile_eq, he]
    simp [mul_pow, Real.sq_sqrt edge_pos.le]
    ring
  obtain ⟨hm, hy⟩ := Canon.DoubleModel.sink_spec_of_mem_Ico (p := (lift g c u, v)) hv
  unfold bandPoint
  generalize sink g _ = y at hm hy ⊢
  obtain ⟨a, t⟩ := y
  obtain rfl : a = lift g c u := congrArg Prod.fst hy
  have hvt : edge * (1 - (1 - 2 * t) ^ 2) = v := (hval t).symm.trans (congrArg Prod.snd hy)
  have ht : 0 < 1 - 2 * t := by
    have h1 := Canon.StandardCollar.hasDerivAt_rounded_normalMap g (lift g c u) t
    have h2 : HasDerivAt (fun t : ℝ => edge * (1 - (1 - 2 * t) ^ 2))
        (edge * (4 * (1 - 2 * t))) t := by
      refine (((((hasDerivAt_id t).const_mul 2).const_sub 1).pow 2).const_sub (1 : ℝ)
        |>.const_mul edge).congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    simp only [hval] at h1
    have h := (Canon.StandardCollar.width_spec g).2.2.2 _ hm
    rw [h1.unique h2] at h
    nlinarith [edge_pos]
  rw [hline, ← hvt, show edge - edge * (1 - (1 - 2 * t) ^ 2) = edge * (1 - 2 * t) ^ 2 by ring,
    Real.sqrt_mul edge_pos.le, Real.sqrt_sq ht.le]
  simp [Knot.coords3, mul_assoc]

variable {m : ℝ} {c : ℝ → ℝ}

/-- Feet and levels along the band are smooth up to both ends. -/
private theorem contMDiff_bandPath (hc : IsBandLevel g m c) :
    ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun z =>
      bandPoint g ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).2,
        c (BordismB.cylinderDiffeomorph (atomSurface g).surface z).1) := fun z => by
  have hd := (BordismB.cylinderDiffeomorph (atomSurface g).surface).contMDiff z
  exact (contMDiffAt_bandPoint (hc.mem_Ico (Subtype.coe_prop _))).comp z
    ((contMDiffAt_snd.comp z hd).prodMk
      ((hc.contDiffAt _ (Subtype.coe_prop _)).contMDiffAt.comp z
        ((contMDiff_subtypeVal_Icc (n := ∞) _).comp z (contMDiffAt_fst.comp z hd))))

/-- A level of the band is in the rounded handlebody. -/
theorem IsBandLevel.bandPoint_mem (hc : IsBandLevel g m c) (h : Icc (0 : ℝ) 1) (a : Surface g) :
    bandPoint g (a, c h) ∈ closedRounded g := by
  rw [mem_closedRounded_iff, rounded_bandPoint (p := (a, c h)) (hc.mem_Ico h.2)]
  exact (hc.mem_Ico h.2).1

/-- **The band between the handlebody and the surface**, from the cylinder over the surface. -/
def bandMap (hc : IsBandLevel g m c) :
    C((BordismB.cylinder (atomSurface g).surface).carrier, closedRounded g) :=
  ⟨fun z => ⟨bandPoint g ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).2,
      c (BordismB.cylinderDiffeomorph (atomSurface g).surface z).1),
      hc.bandPoint_mem _ _⟩,
    Continuous.subtype_mk (contMDiff_bandPath hc).continuous _⟩

/-- The rounded profile along the band is the level of the height. -/
theorem rounded_bandMap (hc : IsBandLevel g m c)
    (z : (BordismB.cylinder (atomSurface g).surface).carrier) :
    rounded g (Skein.ofCoords3 (bandMap hc z).1) =
      c (BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 :=
  rounded_bandPoint (p := (_, _)) (hc.mem_Ico (BordismB.cylinderDiffeomorph _ z).1.2)

/-- The band is injective. -/
theorem injective_bandMap (hc : IsBandLevel g m c) : Injective (bandMap hc) := fun z w e => by
  have hz := hc.mem_Ico (BordismB.cylinderDiffeomorph (atomSurface g).surface z).1.2
  have hw := hc.mem_Ico (BordismB.cylinderDiffeomorph (atomSurface g).surface w).1.2
  have h := injOn_bandPoint g (x₁ := (_, _)) hz (x₂ := (_, _)) hw (congrArg Subtype.val e)
  refine (BordismB.cylinderDiffeomorph (atomSurface g).surface).injective (Prod.ext ?_ ?_)
  · exact Subtype.ext (hc.strictAntiOn.injOn (Subtype.coe_prop _) (Subtype.coe_prop _)
      (congrArg Prod.snd h :))
  · exact (congrArg Prod.fst h :)

/-- **The band fills the points outside the open handlebody.** -/
theorem range_bandMap (hc : IsBandLevel g m c) :
    range (bandMap hc) = {y | y.1 ∉ Model.openSolid g} := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩ h
    have h' : level g / 2 < rounded g (Skein.ofCoords3 (bandMap hc z).1) := h
    rw [rounded_bandMap] at h'
    exact not_lt.2 (hc.mem_Icc (Subtype.coe_prop _)).2 h'
  · intro hy
    have h0 : 0 ≤ rounded g (Skein.ofCoords3 y.1) := (mem_closedRounded_iff _).1 y.2
    have h1 : rounded g (Skein.ofCoords3 y.1) ≤ level g / 2 := not_lt.1 hy
    have hL := (Canon.StandardCollar.level_spec g).1
    obtain ⟨⟨a, t⟩, hb, hat⟩ := Canon.DoubleModel.exists_normalMap_eq h0 (by linarith)
    obtain ⟨h, hh, hch⟩ := hc.exists_eq ⟨h0, h1⟩
    refine ⟨(BordismB.cylinderDiffeomorph (atomSurface g).surface).symm (⟨h, hh⟩, a),
      Subtype.ext ?_⟩
    show bandPoint g _ = _
    simp only [Diffeomorph.apply_symm_apply]
    have hs : sink g (a, c h) = (a, t) := by
      obtain ⟨h1, h2⟩ := Canon.DoubleModel.sink_spec_of_mem_Ico (p := (a, c h)) (hc.mem_Ico hh)
      exact Canon.StandardCollar.injOn_climb g h1 hb
        (h2.trans (Prod.ext rfl (by rw [hch, climb, hat])))
    rw [bandPoint]
    erw [hs, hat]
    exact Skein.coords3_ofCoords3 _

/-- The band meets the surface at the height one only. -/
theorem bandMap_notMem_openRounded_iff (hc : IsBandLevel g m c)
    (z : (BordismB.cylinder (atomSurface g).surface).carrier) :
    (bandMap hc z).1 ∉ openRounded g ↔
      ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) = 1 := by
  have e : planeProfile g ((bandMap hc z).1.1, (bandMap hc z).1.2.1) =
      Canon.HandlebodyProfile.profile g (Skein.ofCoords3 (bandMap hc z).1) :=
    Canon.HandlebodyProfile.profile_congr (by simp [Skein.ofCoords3]) (by simp [Skein.ofCoords3])
  have h := rounded_bandMap hc z
  rw [← hc.eq_zero_iff (Subtype.coe_prop _), ← h]
  have h0 := (mem_closedRounded_iff _).1 (bandMap hc z).2
  simp only [openRounded, mem_ofPred_eq, e, not_lt, rounded] at h0 ⊢
  simp only [Skein.ofCoords3] at h0 ⊢
  constructor <;> intro h' <;> simp at h0 h' ⊢ <;> linarith

/-- At the height one the band is the surface. -/
theorem bandMap_top (hc : IsBandLevel g m c)
    {z : (BordismB.cylinder (atomSurface g).surface).carrier}
    (hz : ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) = 1) :
    (bandMap hc z).1 =
      Knot.coords3 (incl (f := Canon.HandlebodyProfile.regular g)
        (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2) := by
  show bandPoint g _ = _
  rw [hz, hc.one]
  exact bandPoint_zero _

/-- The band is smooth up to both ends. -/
theorem contMDiff_bandMap (hc : IsBandLevel g m c) :
    ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun z => (bandMap hc z).1 :=
  contMDiff_bandPath hc

/-- Height and place inside give the orientation of space along the band. -/
private theorem preservesAt_fall (hc : IsBandLevel g m c) {h : Icc (0 : ℝ) 1}
    (h1 : (h : ℝ) < 1) (a : Surface g) :
    ((Manifold.Orientation.icc 0 1).prod
      (-Manifold.Orientation.ofOther (boundarySurface g).orientation)).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
        (fun p : Icc (0 : ℝ) 1 × Surface g => bandPoint g (p.2, c p.1)) (h, a) ∧
      MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun p : Icc (0 : ℝ) 1 × Surface g => bandPoint g (p.2, c p.1)) (h, a) := by
  set oB := Manifold.Orientation.ofOther (boundarySurface g).orientation
  have hv : c h ∈ Ioo 0 (level g) :=
    ⟨lt_of_le_of_ne (hc.mem_Ico h.2).1 fun e => h1.ne ((hc.eq_zero_iff h.2).1 e.symm),
      (hc.mem_Ico h.2).2⟩
  have hcd := (hc.contDiffAt _ h.2).differentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) h :=
    ((contMDiff_subtypeVal_Icc (n := 1)) _).mdifferentiableAt one_ne_zero
  have hfall : (Manifold.Orientation.icc 0 1).PreservesAt (-lineOrientation)
      (c ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) h :=
    (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hcd.hasDerivAt
      (hc.deriv_neg _ h.2) _).comp (Manifold.Orientation.preservesAt_subtypeVal_icc h1)
      hcd.mdifferentiableAt hval
  have hmap : ((-oB).prod (Manifold.Orientation.icc 0 1)).PreservesAt (oB.prod lineOrientation)
      (Prod.map id (c ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ))) (a, h) := by
    rw [← Manifold.Orientation.neg_prod_neg oB lineOrientation]
    exact Manifold.Orientation.PreservesAt.prodMap (p := (a, h))
      (Manifold.Orientation.preservesAt_id _ _) hfall mdifferentiableAt_id
      (hcd.mdifferentiableAt.comp _ hval)
  have hmd : MDifferentiableAt ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ))
      (Prod.map id (c ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ))) (a, h) :=
    mdifferentiableAt_id.prodMap (hcd.mdifferentiableAt.comp _ hval)
  have hbd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (bandPoint g) (a, c h) :=
    (contMDiffAt_bandPoint ⟨hv.1.le, hv.2⟩).mdifferentiableAt (by simp)
  have hswap : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡 2).prod (𝓡∂ 1))
      (Prod.swap : Icc (0 : ℝ) 1 × Surface g → Surface g × Icc (0 : ℝ) 1) (h, a) :=
    (contMDiff_snd.prodMk contMDiff_fst).mdifferentiableAt (n := ∞) (by simp)
  have hcomp : MDifferentiableAt ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (bandPoint g ∘ Prod.map id (c ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ))) (a, h) :=
    MDifferentiableAt.comp (a, h) hbd hmd
  have hF : ((-oB).prod (Manifold.Orientation.icc 0 1)).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (bandPoint g ∘ Prod.map id (c ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ))) (a, h) :=
    Manifold.Orientation.PreservesAt.comp (x := (a, h)) (preservesAt_bandPoint (p := (a, c h)) hv)
      hmap hbd hmd
  exact ⟨Manifold.Orientation.PreservesAt.comp (f := Prod.swap) (x := (h, a)) hF
    (Manifold.Orientation.preserves_prod_swap_of_even (Manifold.Orientation.icc 0 1) (-oB)
      (by simp) (h, a)) hcomp hswap, MDifferentiableAt.comp (h, a) (f := Prod.swap) hcomp hswap⟩

/-- **Inside, the band is a local diffeomorphism that keeps the orientation.** -/
theorem regular_bandMap (hc : IsBandLevel g m c)
    {z : (BordismB.cylinder (atomSurface g).surface).carrier}
    (hz : z ∉ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun z => (bandMap hc z).1) z ∧
      (BordismB.cylinder (atomSurface g).surface).orientation.PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
        (fun z => (bandMap hc z).1) z := by
  have hlt : ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) < 1 :=
    lt_of_le_of_ne (BordismB.cylinderDiffeomorph (atomSurface g).surface z).1.2.2 fun e => hz <| by
      rw [← (BordismB.cylinderDiffeomorph (atomSurface g).surface).symm_apply_apply z]
      exact (cylinderLevel_mem_boundary_iff _ _).2 (Or.inr e)
  let D := BordismB.cylinderDiffeomorph (atomSurface g).surface
  obtain ⟨h, hd⟩ := preservesAt_fall hc hlt (D z).2
  let F : Icc (0 : ℝ) 1 × (atomSurface g).surface.carrier → ℝ × ℝ × ℝ :=
    fun p => bandPoint g (p.2, c p.1)
  have hF : ((Manifold.Orientation.icc 0 1).prod (atomSurface g).surface.orientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) F (D z) := h
  have hFd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) F (D z) := hd
  have hp : (BordismB.cylinder (atomSurface g).surface).orientation.PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (fun z => (bandMap hc z).1) z :=
    hF.comp (BordismB.preserves_cylinderDiffeomorph (atomSurface g).surface z) hFd
      (D.mdifferentiable (by simp) z)
  refine ⟨?_, hp⟩
  obtain ⟨A, hA, -⟩ := hp
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint z).resolve_right hz)
    (Eventually.of_forall (contMDiff_bandMap hc)) ?_
  rw [← funext hA]
  exact A.bijective

/-- **At the start the band runs along the collar in space.** -/
theorem eventually_bandMap_inCollar (hc : IsBandLevel g m c) :
    ∀ᶠ u in 𝓝[≥] (0 : ℝ), ∀ y,
      bandMap hc ((BordismB.cylinder (atomSurface g).surface).inCollar (halfLineMk u, y)) =
        collarPoint g y (-u) := by
  have ht : Tendsto BordismB.collarProfile (𝓝[≥] (0 : ℝ)) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : ContinuousAt BordismB.collarProfile 0 :=
        continuousAt_id.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
          (by norm_num)
      simpa [BordismB.collarProfile] using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu using BordismB.collarProfile_nonneg hu
  filter_upwards [ht.eventually hc.bottom, self_mem_nhdsWithin] with u hu (h0 : 0 ≤ u) y
  refine Subtype.ext ?_
  show bandPoint g (y, c (BordismB.cylinderInCollar _ (halfLineMk u, y)).1) = _
  rw [BordismB.cylinderInCollar_fst, Manifold.halfLineCoord_mk_of_nonneg h0, hu]
  have e : BordismB.collarProfile u / (1 - 2 * BordismB.collarProfile u) = u := by
    have h2 : (1 + 2 * u) ≠ 0 := by positivity
    rw [BordismB.collarProfile, show 1 - 2 * (u / (1 + 2 * u)) = 1 / (1 + 2 * u) by
      field_simp; ring]
    field_simp
  rw [e]
  rfl

/-- At a height the band over the flat part is vertical, on both sheets. -/
theorem bandMap_cylinderLevel_lift (hc : IsBandLevel g m c) (b : Bool) {u : ℝ × ℝ}
    (hu : ∀ᶠ v in 𝓝 u, planeProfile g v = edge) (h : Icc (0 : ℝ) 1) :
    (bandMap hc (cylinderLevel (atomSurface g).surface (h, lift g b u))).1 =
      (u.1, u.2, sign b * √(edge - c h)) := by
  show bandPoint g _ = _
  simp only [cylinderLevel, ContinuousMap.coe_mk, Diffeomorph.apply_symm_apply]
  exact bandPoint_lift b hu (hc.mem_Ico h.2)

/-- **At the end the band over the flat part is linear** in the parameter of the collar. -/
theorem eventually_bandMap_outCollar (hc : IsBandLevel g m c) :
    ∀ᶠ s in 𝓝[≥] (0 : ℝ), ∀ (b : Bool) (u : ℝ × ℝ), (∀ᶠ v in 𝓝 u, planeProfile g v = edge) →
      (bandMap hc ((BordismB.cylinder (atomSurface g).surface).outCollar
          (halfLineMk s, lift g b u))).1 = (u.1, u.2, sign b * (√edge - m * s)) := by
  have ht : Tendsto (fun s => 1 - BordismB.collarProfile s) (𝓝[≥] (0 : ℝ)) (𝓝[≤] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : ContinuousAt (fun s => 1 - BordismB.collarProfile s) 0 :=
        continuousAt_const.sub (continuousAt_id.div
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by norm_num))
      simpa [BordismB.collarProfile] using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_le_self 1 (BordismB.collarProfile_nonneg hs)
  filter_upwards [ht.eventually hc.top, self_mem_nhdsWithin] with s hs (h0 : 0 ≤ s) b u hu
  show bandPoint g (lift g b u,
    c (BordismB.cylinderOutCollar _ (halfLineMk s, lift g b u)).1) = _
  rw [bandPoint_lift b hu (hc.mem_Ico (Subtype.coe_prop _)), BordismB.cylinderOutCollar_fst,
    Manifold.halfLineCoord_mk_of_nonneg h0, hs]
  have e : (1 - (1 - BordismB.collarProfile s)) / (2 * (1 - BordismB.collarProfile s) - 1) = s := by
    have h2 : (1 + 2 * s) ≠ 0 := by positivity
    rw [BordismB.collarProfile, show 2 * (1 - s / (1 + 2 * s)) - 1 = 1 / (1 + 2 * s) by
      field_simp; ring]
    field_simp
    ring
  rw [e]

end FieldTheoryResults.Orbifold

end
