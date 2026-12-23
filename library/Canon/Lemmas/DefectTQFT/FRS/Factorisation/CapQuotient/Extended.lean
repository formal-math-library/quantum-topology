/-
Caps continued past their rims, with coordinates.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Folded
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.DefectTQFT.FRS.RoundCap
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Caps continued past their rims

The maps of the hemispheres of a family of pairs of caps embed slightly larger caps of the round
sphere disjointly, with smooth inverses, and a map that closes the pairs is on the added bands the
map of a band about the equator.

## Main definitions

* `DefectTQFT.FRS.CapCharts P glue`: these data.

## Main results

* `DefectTQFT.FRS.IsFolded.exists_capCharts`: they exist.
-/

open CategoryTheory DGGPR RibbonGraphB Set Module
open DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

theorem spacePoint_mem_roundSphere (x : S2) : spacePoint x ∈ roundSphere :=
  RoundSheets.sqLength_spacePoint x

theorem sqLength_pos_of_mem_roundSphere {p : ℝ × ℝ × ℝ} (hp : p ∈ roundSphere) :
    0 < sqLength p :=
  lt_of_lt_of_eq one_pos (hp : sqLength p = 1).symm

theorem spacePoint_ofSpace {p : ℝ × ℝ × ℝ} (hp : p ∈ roundSphere) :
    spacePoint (ofSpace p) = p :=
  toE3_injective ((RoundSheets.toE3_spacePoint _).trans (val_ofSpace_of_sqLength hp))

/-- The inclusion of the round sphere in space is smooth. -/
theorem contMDiff_spacePoint : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ spacePoint := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ :=
    (EuclideanSpace.proj 0).prod ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2))
  show ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun x : S2 =>
    L ((show Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 from x) :
      EuclideanSpace ℝ (Fin (2 + 1)))
  exact L.contMDiff.comp contMDiff_coe_sphere

/-- An open set round the sublevel `g ≤ 0` of a compact space contains a larger sublevel. -/
theorem exists_sublevel_subset {K : Type*} [TopologicalSpace K] [CompactSpace K] {g : K → ℝ}
    (hg : Continuous g) {U : Set K} (hU : IsOpen U) (h : {x | g x ≤ 0} ⊆ U) :
    ∃ δ > (0 : ℝ), {x | g x < δ} ⊆ U := by
  rcases (Uᶜ).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x _ => not_notMem.1 fun hx => he.le hx⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hU.isClosed_compl.isCompact.exists_isMinOn hne hg.continuousOn
  refine ⟨g x₀, not_le.1 fun hle => hx₀ (h hle), fun x (hx : g x < g x₀) => ?_⟩
  by_contra hxU
  exact absurd (hmin hxU) (not_le.2 hx)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C}

/-- Caps continued past their rims by bands of width `width`, with coordinates, and the map of
the bands about the equator that closes them. -/
structure CapCharts (P : ArcPairs S) (glue : S.surface.carrier → T.surface.carrier) where
  /-- The width of the bands. -/
  width : ℝ
  /-- The width is admissible. -/
  width_mem : width ∈ Ioo (0 : ℝ) (1 / 2)
  /-- The map of the bands about the equator. -/
  rim : Fin P.num → ℝ × ℝ × ℝ → T.surface.carrier
  /-- The images of the continued caps. -/
  region : Fin P.num → Bool → TopologicalSpace.Opens S.surface.carrier
  /-- The coordinates on them. -/
  coord : Fin P.num → Bool → S.surface.carrier → ℝ × ℝ × ℝ
  contMDiffAt_cap : ∀ i b, ∀ p ∈ sphereCap width b,
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (P.cap i b) p
  cap_mem : ∀ i b, ∀ p ∈ sphereCap width b,
    P.cap i b p ∈ region i b ∧ coord i b (P.cap i b p) = p
  coord_mem : ∀ i b, ∀ s ∈ region i b,
    coord i b s ∈ sphereCap width b ∧ P.cap i b (coord i b s) = s
  contMDiffAt_coord : ∀ i b, ∀ s ∈ region i b,
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (coord i b) s
  preservesAt_cap : ∀ i b, ∀ x : S2, spacePoint x ∈ sphereCap width b →
    (BordismB.ClosedOrientedManifold.sphere 2).orientation.PreservesAt S.surface.orientation
      (P.cap i b ∘ spacePoint) x
  disjoint : ∀ i j b c, ∀ s, s ∈ region i b → s ∈ region j c → i = j ∧ b = c
  contMDiffAt_rim : ∀ i, ∀ p ∈ equatorialAnnulus width,
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (rim i) p
  preservesAt_rim : ∀ i, ∀ x : S2, spacePoint x ∈ equator →
    (BordismB.ClosedOrientedManifold.sphere 2).orientation.PreservesAt T.surface.orientation
      (rim i ∘ spacePoint) x
  rim_injective : ∀ i j, ∀ p ∈ equator, ∀ p' ∈ equator, rim i p = rim j p' → i = j ∧ p = p'
  glue_ne_rim : ∀ i, ∀ p ∈ equator, ∀ s ∉ P.closedCaps, glue s ≠ rim i p
  glue_cap : ∀ i b, ∀ p ∈ equatorialAnnulus width, side b * p.2.2 ≤ 0 →
    glue (P.cap i b p) = rim i p
  marks_avoid : ∀ m ∈ S.marks, ∀ i b, m.pt ∈ region i b → 0 ≤ side b * (coord i b m.pt).2.2

theorem hemisphere_eq_setOf_side (b : Bool) :
    hemisphere b = {p ∈ roundSphere | 0 ≤ side b * p.2.2} := rfl

theorem abs_side_mul (b : Bool) (z : ℝ) : |side b * z| = |z| := by
  cases b <;> simp [side]

theorem equatorialAnnulus_subset_sphereCap (ε : ℝ) (b : Bool) :
    equatorialAnnulus ε ⊆ sphereCap ε b := fun p hp => by
  have h : |p.2.2| < ε := hp.2
  rw [← abs_side_mul b] at h
  exact ⟨hp.1, (abs_lt.1 h).1⟩

namespace ArcPairs

variable (P : ArcPairs S)

theorem cap_mem_closedCaps (i : Fin P.num) {b : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ hemisphere b) :
    P.cap i b p ∈ P.closedCaps :=
  mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨b, mem_image_of_mem _ hp⟩⟩

theorem exists_of_mem_closedCaps {s : S.surface.carrier} (hs : s ∈ P.closedCaps) :
    ∃ i b, ∃ p ∈ hemisphere b, P.cap i b p = s := by
  simpa [closedCaps] using hs

theorem openCaps_subset_closedCaps : P.openCaps ⊆ P.closedCaps := fun s hs => by
  simp only [openCaps, mem_iUnion] at hs
  obtain ⟨i, b, p, hp, rfl⟩ := hs
  exact P.cap_mem_closedCaps i hp.1

theorem isCompact_closedCaps : IsCompact P.closedCaps := by
  refine isCompact_iUnion fun i => isCompact_iUnion fun b => ?_
  obtain ⟨O, -, hO, hs⟩ := P.contMDiffOn_cap i b
  have hh : hemisphere b = spacePoint '' {x : S2 | 0 ≤ side b * (spacePoint x).2.2} := by
    rw [hemisphere_eq_setOf_side]
    ext p
    exact ⟨fun h => ⟨ofSpace p, by simpa [spacePoint_ofSpace h.1] using h.2,
      spacePoint_ofSpace h.1⟩, by rintro ⟨x, hx, rfl⟩; exact ⟨spacePoint_mem_roundSphere x, hx⟩⟩
  have hc : Continuous fun x : S2 => side b * (spacePoint x).2.2 :=
    continuous_const.mul (continuous_snd.comp (continuous_snd.comp contMDiff_spacePoint.continuous))
  exact (hh ▸ ((isClosed_le continuous_const hc).isCompact.image
    contMDiff_spacePoint.continuous)).image_of_continuousOn (hs.continuousOn.mono hO)

end ArcPairs

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A map of the round sphere, read through space, preserves orientation where it sends positive
frames to positive frames. -/
theorem preservesAt_comp_spacePoint {F : ℝ × ℝ × ℝ → T.surface.carrier} {x : S2}
    (hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) F (spacePoint x))
    (h : ∀ v w : ℝ × ℝ × ℝ,
      (spacePoint x).1 * v.1 + (spacePoint x).2.1 * v.2.1 + (spacePoint x).2.2 * v.2.2 = 0 →
      (spacePoint x).1 * w.1 + (spacePoint x).2.1 * w.2.1 + (spacePoint x).2.2 * w.2.2 = 0 →
      0 < det3 (spacePoint x) v w →
        IsPositiveFrame T.surface.orientation (F (spacePoint x))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) F (spacePoint x) v,
            mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) F (spacePoint x) w]) :
    (BordismB.ClosedOrientedManifold.sphere 2).orientation.PreservesAt T.surface.orientation
      (F ∘ spacePoint) x := by
  obtain ⟨v, w, hv, hw, hdet⟩ : ∃ v w : ℝ × ℝ × ℝ,
      (spacePoint x).1 * v.1 + (spacePoint x).2.1 * v.2.1 + (spacePoint x).2.2 * v.2.2 = 0 ∧
      (spacePoint x).1 * w.1 + (spacePoint x).2.1 * w.2.1 + (spacePoint x).2.2 * w.2.2 = 0 ∧
      0 < det3 (spacePoint x) v w := by
    have h1 : (spacePoint x).1 ^ 2 + (spacePoint x).2.1 ^ 2 + (spacePoint x).2.2 ^ 2 = 1 :=
      spacePoint_mem_roundSphere x
    generalize spacePoint x = p at h1
    obtain ⟨a, b, c⟩ := p
    by_cases hab : a ^ 2 + b ^ 2 = 0
    · obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg b)).1 hab
      obtain rfl : a = 0 := by simpa using ha
      obtain rfl : b = 0 := by simpa using hb
      refine ⟨(1, 0, 0), (0, c, 0), by simp, by simp, ?_⟩
      simp only [det3]
      ring_nf at h1 ⊢
      linarith
    · refine ⟨(-b, a, 0), (-a * c, -b * c, a ^ 2 + b ^ 2), by ring, by ring, ?_⟩
      have hp : 0 < a ^ 2 + b ^ 2 :=
        lt_of_le_of_ne (add_nonneg (sq_nonneg a) (sq_nonneg b)) (Ne.symm hab)
      have e : det3 (a, b, c) (-b, a, 0) (-a * c, -b * c, a ^ 2 + b ^ 2) =
          (a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2) := by
        simp only [det3]; ring
      rw [e, show a ^ 2 + b ^ 2 + c ^ 2 = 1 from h1, mul_one]
      exact hp
  have hs : sqLength (spacePoint x) = 1 := spacePoint_mem_roundSphere x
  have hq : 0 < sqLength (spacePoint x) := sqLength_pos_of_mem_roundSphere hs
  have hx : ofSpace (spacePoint x) = x := RoundSheets.ofSpace_spacePoint x
  have hsp : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) spacePoint x :=
    contMDiff_spacePoint.mdifferentiableAt (by simp)
  have key : ∀ u : ℝ × ℝ × ℝ,
      (spacePoint x).1 * u.1 + (spacePoint x).2.1 * u.2.1 + (spacePoint x).2.2 * u.2.2 = 0 →
      mfderiv (𝓡 2) (𝓡 2) (F ∘ spacePoint) x
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (spacePoint x) u) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) F (spacePoint x) u := by
    intro u hu
    refine (mfderiv_comp_apply x hF hsp _).trans ?_
    congr 1
    have hof : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (spacePoint x) :=
      (contMDiffAt_ofSpace hq).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply_of_eq (g := spacePoint) _ hsp hof hx u
    refine hcomp.symm.trans ?_
    rw [mfderiv_eq_fderiv]
    refine toE3_injective ?_
    have hd : DifferentiableAt ℝ (spacePoint ∘ ofSpace) (spacePoint x) :=
      ((hx.symm ▸ hsp).comp _ hof).differentiableAt
    have h2 : fderiv ℝ (toE3 ∘ (spacePoint ∘ ofSpace)) (spacePoint x) u =
        toE3 (fderiv ℝ (spacePoint ∘ ofSpace) (spacePoint x) u) := by
      rw [(toE3.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv]
      rfl
    refine h2.symm.trans ?_
    rw [show toE3 ∘ spacePoint ∘ ofSpace =
      fun y : ℝ × ℝ × ℝ => ((ofSpace y).1 : EuclideanSpace ℝ (Fin 3)) from
        funext fun y => RoundSheets.toE3_spacePoint _]
    refine (Manifold.fderiv_coe_sphere_comp_apply 2 (f := ofSpace) hof u).trans
      ((spaceVector_mfderiv_ofSpace hq).trans ?_)
    rw [hs, hu]
    simp
  obtain ⟨hn, β, hβ, ho⟩ := positive_basis_ofSpace hq hdet
  obtain ⟨hn', γ, hγ, ho'⟩ := h v w hv hw hdet
  let β' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x) := β
  have hxo : β'.orientation =
      (BordismB.ClosedOrientedManifold.sphere 2).orientation.toFun x := hx ▸ ho
  refine Manifold.Orientation.preservesAt_of_basis_det_pos rfl rfl β' γ
    (by simpa using hxo.symm) (by simpa [Function.comp] using ho'.symm) ?_
  have e : (fun l => mfderiv (𝓡 2) (𝓡 2) (F ∘ spacePoint) x (β' l)) = γ := funext fun l => by
    rw [show β' l = _ from hβ l, hγ]
    generalize Fin.cast hn l = m
    fin_cases m
    · exact key v hv
    · exact key w hw
  rw [e, γ.det_self]
  exact one_pos

/-- **The continued caps exist.** -/
theorem IsFolded.exists_capCharts {P : ArcPairs S}
    {glue : S.surface.carrier → T.surface.carrier} (h : IsFolded P glue) :
    Nonempty (CapCharts P glue) := by
  classical
  obtain ⟨γ, δ₀, hδ₀, hγs, hγp, hγi, hγn, hγe⟩ := h.exists_rim
  choose O hOo hOh hOs using P.contMDiffOn_cap
  choose Q hQo hQe hQs using hγs
  set F : (Fin P.num × Bool) × S2 → S.surface.carrier :=
    fun a => P.cap a.1.1 a.1.2 (spacePoint a.2) with hF
  set g : (Fin P.num × Bool) × S2 → ℝ := fun a => -(side a.1.2 * (spacePoint a.2).2.2)
  have hsc := contMDiff_spacePoint.continuous
  have hgc : Continuous g :=
    ((continuous_of_discreteTopology (f := fun k : Fin P.num × Bool => side k.2)).comp
      continuous_fst |>.mul (hsc.snd.snd.comp continuous_snd)).neg
  have hK : ∀ a, g a ≤ 0 → spacePoint a.2 ∈ hemisphere a.1.2 := fun a ha =>
    ⟨spacePoint_mem_roundSphere _, by simpa [g, side] using ha⟩
  have hFd : ∀ a : (Fin P.num × Bool) × S2, spacePoint a.2 ∈ O a.1.1 a.1.2 →
      ContMDiffAt (𝓡 2) (𝓡 2) ∞ (P.cap a.1.1 a.1.2 ∘ spacePoint) a.2 := fun a ha =>
    (((hOs _ _).contMDiffAt ((hOo _ _).mem_nhds ha))).comp a.2 (contMDiff_spacePoint _)
  have hpres : ∀ a, g a ≤ 0 →
      (BordismB.ClosedOrientedManifold.sphere 2).orientation.PreservesAt S.surface.orientation
        (P.cap a.1.1 a.1.2 ∘ spacePoint) a.2 := fun a ha =>
    preservesAt_comp_spacePoint
      (((hOs _ _).contMDiffAt ((hOo _ _).mem_nhds (hOh _ _ (hK a ha)))).mdifferentiableAt (by simp))
      (P.cap_positive _ _ _ (hK a ha))
  have hev : ∀ a, g a ≤ 0 → ∀ᶠ x in 𝓝 a.2,
      ContMDiffAt (𝓡 2) (𝓡 2) ∞ (P.cap a.1.1 a.1.2 ∘ spacePoint) x := fun a ha =>
    (hsc.continuousAt.eventually
      ((hOo a.1.1 a.1.2).eventually_mem (hOh a.1.1 a.1.2 (hK a ha)))).mono
      fun x hx => hFd (a.1, x) hx
  have hLD : ∀ a, g a ≤ 0 →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (P.cap a.1.1 a.1.2 ∘ spacePoint) a.2 := fun a ha =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (hev a ha) (hpres a ha).bijective_mfderiv
  have hinj : InjOn F {a | g a ≤ 0} := fun a ha b hb e => by
    obtain ⟨h1, h2, h3⟩ := P.cap_injective _ _ _ _ _ _ (hK a ha) (hK b hb) e
    exact Prod.ext (Prod.ext h1 h2)
      ((RoundSheets.ofSpace_spacePoint _).symm.trans
        ((congrArg ofSpace h3).trans (RoundSheets.ofSpace_spacePoint _)))
  have hloc : ∀ a ∈ {a | g a ≤ 0}, ∃ u ∈ 𝓝 a, InjOn F u := fun a ha => by
    obtain ⟨u, hu, hi⟩ := (hLD a ha).exists_injOn
    refine ⟨{a.1} ×ˢ u, prod_mem_nhds ((isOpen_discrete _).mem_nhds rfl) hu, ?_⟩
    rintro ⟨k, x⟩ ⟨rfl : k = a.1, hx⟩ ⟨l, y⟩ ⟨rfl : l = a.1, hy⟩ e
    exact Prod.ext rfl (hi hx hy e)
  obtain ⟨W, hW, hWi⟩ := hinj.exists_mem_nhdsSet (isClosed_le hgc continuous_const).isCompact
    (fun a ha => ((hFd a (hOh _ _ (hK a ha))).continuousAt.comp continuousAt_snd).congr
      (by
        filter_upwards [continuousAt_fst ((isOpen_discrete _).mem_nhds rfl : {a.1} ∈ 𝓝 a.1)]
          with b hb
        obtain ⟨k, y⟩ := b
        obtain rfl : k = a.1 := hb
        rfl)) hloc
  obtain ⟨W', hW'W, hW'o, hKW'⟩ : ∃ W', W' ⊆ W ∧ IsOpen W' ∧ {a | g a ≤ 0} ⊆ W' :=
    ⟨interior W, interior_subset, isOpen_interior, subset_interior_iff_mem_nhdsSet.2 hW⟩
  set M₀ : Set S.surface.carrier := MarkedPoint.pt '' {m ∈ S.marks | m.pt ∉ P.closedCaps}
  set G : Set ((Fin P.num × Bool) × S2) := {a | spacePoint a.2 ∈ O a.1.1 a.1.2 ∧
    Function.Bijective (mfderiv (𝓡 2) (𝓡 2) (P.cap a.1.1 a.1.2 ∘ spacePoint) a.2) ∧
    (BordismB.ClosedOrientedManifold.sphere 2).orientation.PreservesAt S.surface.orientation
      (P.cap a.1.1 a.1.2 ∘ spacePoint) a.2 ∧ F a ∉ M₀}
  have hG : ∀ a ∈ {a | g a ≤ 0}, G ∈ 𝓝 a := fun a ha => by
    have hM : IsClosed M₀ :=
      ((S.finite_marks.subset fun _ hm => hm.1).image _).isClosed
    have ha' : F a ∉ M₀ := by
      rintro ⟨m, ⟨-, hm⟩, he⟩
      exact hm (he ▸ P.cap_mem_closedCaps _ (hK a ha))
    have h1 : ∀ᶠ x in 𝓝 a.2, spacePoint x ∈ O a.1.1 a.1.2 :=
      hsc.continuousAt.eventually ((hOo _ _).eventually_mem (hOh _ _ (hK a ha)))
    have h2 := (hev a ha).and (Manifold.eventually_bijective_mfderiv
      ((hev a ha).self_of_nhds.of_le (by simp)) (hpres a ha).bijective_mfderiv)
    have h3 := (hpres a ha).eventually
      (((hev a ha).self_of_nhds).of_le (by simp))
    have h4 : ∀ᶠ x in 𝓝 a.2, P.cap a.1.1 a.1.2 (spacePoint x) ∉ M₀ :=
      (hFd a (hOh _ _ (hK a ha))).continuousAt.eventually
        (hM.isOpen_compl.eventually_mem ha')
    have hk : {a.1} ∈ 𝓝 a.1 := (isOpen_discrete _).mem_nhds rfl
    filter_upwards [prod_mem_nhds hk (h1.and (h2.and (h3.and h4)))] with ⟨k, y⟩ hb
    obtain ⟨rfl : k = a.1, e1, ⟨-, e2⟩, e3, e4⟩ := hb
    exact ⟨e1, e2, e3, e4⟩
  have hGi : {a | g a ≤ 0} ⊆ interior G := fun a ha => mem_interior_iff_mem_nhds.2 (hG a ha)
  obtain ⟨δ₁, hδ₁, hsub⟩ := exists_sublevel_subset hgc (hW'o.inter isOpen_interior)
    (subset_inter hKW' hGi)
  set g' : Fin P.num × S2 → ℝ := fun a => |(spacePoint a.2).2.2|
  have hg' : Continuous g' := (hsc.snd.snd.comp continuous_snd).abs
  set R : Set (Fin P.num × S2) := {a | spacePoint a.2 ∈ Q a.1}
  have hR : IsOpen R := isOpen_iff_mem_nhds.2 fun a ha => by
    filter_upwards [prod_mem_nhds ((isOpen_discrete _).mem_nhds rfl : {a.1} ∈ 𝓝 a.1)
      (((hQo a.1).preimage hsc).mem_nhds ha)] with ⟨k, y⟩ hb
    obtain ⟨rfl : k = a.1, e⟩ := hb
    exact e
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := exists_sublevel_subset hg' hR fun a (ha : |_| ≤ (0 : ℝ)) =>
    hQe _ ⟨spacePoint_mem_roundSphere _, abs_nonpos_iff.1 ha⟩
  set w := min (min δ₀ δ₁) (min δ₂ (1 / 4)) with hw
  have hw0 : 0 < w := lt_min (lt_min hδ₀ hδ₁) (lt_min hδ₂ (by norm_num))
  let V : Bool → TopologicalSpace.Opens S2 := fun b =>
    ⟨{x | -w < side b * (spacePoint x).2.2},
      isOpen_lt continuous_const (continuous_const.mul hsc.snd.snd)⟩
  have hV : ∀ i b, ∀ x ∈ V b, ((i, b), x) ∈ W' ∩ interior G := fun i b x hx => hsub (by
    show -(side b * (spacePoint x).2.2) < δ₁
    have : -w < side b * (spacePoint x).2.2 := hx
    linarith [min_le_left (min δ₀ δ₁) (min δ₂ (1 / 4)), min_le_right δ₀ δ₁])
  have hVd : ∀ i b, ∀ x ∈ V b,
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (P.cap i b ∘ spacePoint) x := fun i b x hx => by
    have hG' := interior_subset (hV i b x hx).2
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ hG'.2.1
    exact (hsc.continuousAt.eventually ((hOo i b).eventually_mem hG'.1)).mono
      fun y hy => hFd ((i, b), y) hy
  have hVi : ∀ i b, InjOn (P.cap i b ∘ spacePoint) (V b) := fun i b x hx y hy e =>
    (Prod.ext_iff.1 (hWi (hW'W (hV i b x hx).1) (hW'W (hV i b y hy).1) e)).2
  have hD := fun i b => Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt (n := ∞) (V b)
    (P.cap i b ∘ spacePoint) (hVi i b) (hVd i b)
  choose D hDU hDV hDσ hDs using hD
  have hmemV : ∀ b, ∀ p ∈ sphereCap w b, ofSpace p ∈ V b ∧ spacePoint (ofSpace p) = p :=
    fun b p hp => ⟨show -w < side b * (spacePoint (ofSpace p)).2.2 by
      rw [spacePoint_ofSpace hp.1]; exact hp.2, spacePoint_ofSpace hp.1⟩
  refine ⟨{
    width := w
    width_mem := ⟨hw0, lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)⟩
    rim := γ
    region := fun i b => (D i b).V
    coord := fun i b => spacePoint ∘ (D i b).τ
    contMDiffAt_cap := fun i b p hp => ?_
    cap_mem := fun i b p hp => ?_
    coord_mem := fun i b s hs => ?_
    contMDiffAt_coord := fun i b s hs => (contMDiff_spacePoint _).comp s ((hDs i b).2 s hs)
    preservesAt_cap := fun i b x hx => ?_
    disjoint := fun i j b c s hs hs' => ?_
    contMDiffAt_rim := fun i p hp => ?_
    preservesAt_rim := fun i x hx => ?_
    rim_injective := hγi
    glue_ne_rim := hγn
    glue_cap := fun i b p hp hb => hγe i b p hp.1 (hp.2.trans_le
      ((min_le_left _ _).trans (min_le_left _ _))) hb
    marks_avoid := fun m hm i b hs => ?_ }⟩
  · obtain ⟨hx, he⟩ := hmemV b p hp
    have h1 := (interior_subset (hV i b _ hx).2).1
    rw [show spacePoint (ofSpace p) = p from he] at h1
    exact (hOs i b).contMDiffAt ((hOo i b).mem_nhds h1)
  · obtain ⟨hx, he⟩ := hmemV b p hp
    have e : (D i b).σ (ofSpace p) = P.cap i b p := by
      rw [hDσ, Function.comp_apply, he]
    have hU : ofSpace p ∈ (D i b).U := by rw [hDU]; exact hx
    refine ⟨e ▸ (D i b).σ_mem _ hU, ?_⟩
    rw [Function.comp_apply, ← e, (D i b).τ_σ _ hU, he]
  · have h1 : (D i b).τ s ∈ V b := by rw [← hDU i b]; exact (D i b).τ_mem s hs
    refine ⟨⟨spacePoint_mem_roundSphere _, h1⟩, ?_⟩
    have h2 := (D i b).σ_τ s hs
    rwa [hDσ] at h2
  · exact (interior_subset (hV i b x hx.2).2).2.2.1
  · have h1 : (D i b).τ s ∈ V b := by rw [← hDU i b]; exact (D i b).τ_mem s hs
    have h2 : (D j c).τ s ∈ V c := by rw [← hDU j c]; exact (D j c).τ_mem s hs'
    have e1 := (D i b).σ_τ s hs
    have e2 := (D j c).σ_τ s hs'
    rw [hDσ] at e1 e2
    have := hWi (hW'W (hV i b _ h1).1) (hW'W (hV j c _ h2).1) (e1.trans e2.symm)
    exact Prod.ext_iff.1 (Prod.ext_iff.1 this).1
  · have := hsub₂ (show (i, ofSpace p) ∈ {a | g' a < δ₂} by
      show |(spacePoint (ofSpace p)).2.2| < δ₂
      rw [spacePoint_ofSpace hp.1]
      exact hp.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rw [show R = {a | spacePoint a.2 ∈ Q a.1} from rfl, mem_ofPred_eq,
      spacePoint_ofSpace hp.1] at this
    exact (hQs i).contMDiffAt ((hQo i).mem_nhds this)
  · exact preservesAt_comp_spacePoint
      (((hQs i).contMDiffAt ((hQo i).mem_nhds (hQe i hx))).mdifferentiableAt (by simp))
      (hγp i _ hx)
  · have h1 : (D i b).τ m.pt ∈ V b := by rw [← hDU i b]; exact (D i b).τ_mem _ hs
    have e1 := (D i b).σ_τ _ hs
    rw [hDσ] at e1
    have hin : m.pt ∈ P.closedCaps := by
      by_contra hn
      exact (interior_subset (hV i b _ h1).2).2.2.2 ⟨m, ⟨hm, hn⟩, e1.symm⟩
    obtain ⟨j, c, p, hp, hpe⟩ := P.exists_of_mem_closedCaps hin
    have hpc : ((j, c), ofSpace p) ∈ {a : (Fin P.num × Bool) × S2 | g a ≤ 0} := by
      show -(side c * (spacePoint (ofSpace p)).2.2) ≤ 0
      rw [spacePoint_ofSpace hp.1]
      linarith [show 0 ≤ side c * p.2.2 from hp.2]
    have := hWi (hW'W (hV i b _ h1).1) (hW'W (hKW' hpc))
      (e1.trans (hpe.symm.trans (by simp [hF, spacePoint_ofSpace hp.1])))
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 this
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 h2
    show 0 ≤ side b * (spacePoint ((D i b).τ m.pt)).2.2
    rw [show (D i b).τ m.pt = ofSpace p from h3, spacePoint_ofSpace hp.1]
    exact hp.2

end DefectTQFT.FRS

end
