/-
Two spheres with one pair of caps that close to one sphere.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Extended

/-!
# Two spheres that close to one

Two round spheres, the first with a negative point at its north pole and the second at its south
pole, with the upper hemisphere of the first and the lower of the second as one pair of caps.
Forgetting the copy closes the pair.

## Main definitions

* `DefectTQFT.ArchExample.archPairs`: the pair.

## Main results

* `DefectTQFT.ArchExample.isFolded_archGlue`: it closes to one sphere.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory BordismB DGGPR Set DefectTQFT.RoundSphere DefectTQFT.FRS

noncomputable section

universe v u

namespace DefectTQFT.ArchExample

/-- The copy of the sphere with the cap of the side `b`. -/
def copy : Bool → S2 → S2 ⊕ S2
  | true => Sum.inl
  | false => Sum.inr

/-- The cap of the side `b`: the radial projection to its copy. -/
def archCap (b : Bool) (p : ℝ × ℝ × ℝ) : S2 ⊕ S2 :=
  copy b (ofSpace p)

theorem contMDiff_copy (b : Bool) : ContMDiff (𝓡 2) (𝓡 2) ∞ (copy b) := by
  cases b
  · exact ContMDiff.inr
  · exact ContMDiff.inl

theorem copy_injective {b b' : Bool} {x x' : S2} (h : copy b x = copy b' x') :
    b = b' ∧ x = x' := by
  cases b <;> cases b' <;> simp_all [copy]

theorem exists_copy (s : S2 ⊕ S2) : ∃ b x, copy b x = s := by
  rcases s with x | x
  · exact ⟨true, x, rfl⟩
  · exact ⟨false, x, rfl⟩

theorem mfderiv_archCap (b : Bool) (p v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (archCap b) p v : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace p v := by
  cases b
  · exact DFunLike.congr_fun (Manifold.mfderiv_inr_comp (M := S2) ofSpace p) v
  · exact DFunLike.congr_fun (Manifold.mfderiv_inl_comp (M' := S2) ofSpace p) v

theorem contMDiffAt_archCap (b : Bool) {p : ℝ × ℝ × ℝ} (hp : 0 < sqLength p) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (archCap b) p :=
  (contMDiff_copy b _).comp p (contMDiffAt_ofSpace hp)

theorem pole_mem_roundSphere (b : Bool) : pole b ∈ roundSphere := by
  cases b <;> norm_num [pole, roundSphere]

theorem archCap_injective {b b' : Bool} {p q : ℝ × ℝ × ℝ} (hp : p ∈ roundSphere)
    (hq : q ∈ roundSphere) (h : archCap b p = archCap b' q) : b = b' ∧ p = q :=
  ⟨(copy_injective h).1, ofSpace_injOn hp hq (copy_injective h).2⟩

variable {C : Type u}

/-- The negative point at the centre of a cap, framed by the image of `(0, 1, 0)`. -/
def archMark (c : Bool → C) (b : Bool) :
    MarkedPoint C ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)) where
  pt := archCap b (pole b)
  positive := false
  vec := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (archCap b) (pole b) (0, 1, 0)
  vec_ne_zero h := by
    have hp : 0 < sqLength (pole b) :=
      sqLength_pos_of_mem_roundSphere (pole_mem_roundSphere b)
    have h' := spaceVector_mfderiv_ofSpace (v := (0, 1, 0)) hp
    rw [show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (pole b) (0, 1, 0) = 0 from
      (mfderiv_archCap b (pole b) (0, 1, 0)).symm.trans h, map_zero] at h'
    have h2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) (toE3_injective ((map_zero toE3).trans h'))
    cases b <;> simp [pole, sqLength] at h2
  colour := c b

/-- Two spheres with the two points. -/
def archSurface (c : Bool → C) : DecoratedSurface C where
  toExtendedSurface := CGP.extendedSphere.sum CGP.extendedSphere
  marks := range (archMark c)
  finite_marks := finite_range _
  injOn_pt := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rw [(copy_injective h).1]

/-- One sphere. -/
def archTarget : DecoratedSurface C :=
  ⟨CGP.extendedSphere, ∅, finite_empty, injOn_empty _⟩

/-- The map that forgets the copy. -/
def archGlue : S2 ⊕ S2 → S2 :=
  Sum.elim id id

theorem archGlue_copy (b : Bool) (x : S2) : archGlue (copy b x) = x := by
  cases b <;> rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The pair of caps. -/
def archPairs (c : Bool → C) (e : (c false)ᘁ ⟶ c true) : ArcPairs (archSurface c) where
  num := 1
  cap _ := archCap
  colour _ := c
  coupon _ := e
  contMDiffOn_cap _ b := ⟨{p | 0 < sqLength p}, isOpen_sqLength_pos,
    fun p hp => sqLength_pos_of_mem_roundSphere hp.1,
    fun p hp => (contMDiffAt_archCap b hp).contMDiffWithinAt⟩
  cap_injective i j _ _ _ _ hp hq h :=
    ⟨Subsingleton.elim i j, archCap_injective hp.1 hq.1 h⟩
  cap_positive _ b p hp v w _ _ h := by
    obtain ⟨hn, β, hβ, ho⟩ :=
      positive_basis_ofSpace (sqLength_pos_of_mem_roundSphere hp.1) h
    refine ⟨hn, β, fun i => (hβ i).trans ?_, ho.trans ?_⟩
    · exact congrArg (fun f => f (Fin.cast hn i)) (congrArg₂ (fun x y => ![x, y])
        (mfderiv_archCap b p v).symm (mfderiv_archCap b p w).symm)
    · cases b <;> rfl
  mark _ b := ⟨archMark c b, rfl, mem_range_self b, rfl, rfl, 1, one_pos, (one_smul ℝ (archMark c b).vec).symm⟩
  mark_unique _ b p hp := by
    rintro _ ⟨b', rfl⟩ h
    obtain ⟨rfl, e⟩ := archCap_injective (pole_mem_roundSphere b') hp.1 h
    exact e.symm

variable {c : Bool → C} (e : (c false)ᘁ ⟶ c true)

theorem centres_archPairs : (archPairs c e).centres = range fun b => archCap b (pole b) :=
  Subset.antisymm (by rintro _ ⟨⟨i, b⟩, rfl⟩; exact ⟨b, rfl⟩)
    (by rintro _ ⟨b, rfl⟩; exact ⟨((0 : Fin 1), b), rfl⟩)

theorem mem_closedCaps_iff {a : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ roundSphere) :
    archCap a p ∈ (archPairs c e).closedCaps ↔ 0 ≤ side a * p.2.2 := by
  refine ⟨fun h => ?_, fun h => (archPairs c e).cap_mem_closedCaps ⟨0, Nat.one_pos⟩ (b := a) ⟨hp, h⟩⟩
  obtain ⟨i, h⟩ := mem_iUnion.1 h
  obtain ⟨b, q, hq, he⟩ := mem_iUnion.1 h
  obtain ⟨rfl, rfl⟩ := archCap_injective hq.1 hp he
  exact hq.2

theorem exists_archCap (s : S2 ⊕ S2) : ∃ b p, p ∈ roundSphere ∧ archCap b p = s := by
  obtain ⟨b, x, rfl⟩ := exists_copy s
  exact ⟨b, _, spacePoint_mem_roundSphere x,
    congrArg (copy b) (RoundSheets.ofSpace_spacePoint x)⟩

/-- **Forgetting the copy closes the pair.** -/
theorem isFolded_archGlue : IsFolded (T := archTarget) (archPairs c e) archGlue where
  smooth s _ := ⟨(contMDiff_id.sumElim contMDiff_id).contMDiffAt,
    Manifold.Orientation.preserves_iff_forall_preservesAt.1
      ((Manifold.Orientation.preserves_sum_iff _ _ _ _).2
        ⟨Manifold.Orientation.Preserves.id _, Manifold.Orientation.Preserves.id _⟩) s⟩
  injOn := by
    intro s hs s' hs' h
    obtain ⟨a, p, hp, rfl⟩ := exists_archCap s
    obtain ⟨a', p', hp', rfl⟩ := exists_archCap s'
    obtain rfl : p = p' := ofSpace_injOn hp hp'
      ((archGlue_copy a _).symm.trans (h.trans (archGlue_copy a' _)))
    replace hs := not_le.1 (mt (mem_closedCaps_iff e hp).2 hs)
    replace hs' := not_le.1 (mt (mem_closedCaps_iff e hp).2 hs')
    cases a <;> cases a' <;>
      first | rfl | (simp only [side] at hs hs'; norm_num at hs hs'; linarith)
  exists_rim := by
    refine ⟨fun _ => ofSpace, 1, one_pos, fun _ => ⟨{p | 0 < sqLength p},
      isOpen_sqLength_pos, fun p hp => sqLength_pos_of_mem_roundSphere hp.1,
      fun p hp => (contMDiffAt_ofSpace hp).contMDiffWithinAt⟩, fun _ p hp v w _ _ h => ?_,
      fun i j p hp q hq h => ⟨Subsingleton.elim (α := Fin 1) i j, ofSpace_injOn hp.1 hq.1 h⟩,
      fun _ p hp s hs h => ?_, fun _ b p _ _ _ => archGlue_copy b _⟩
    · exact positive_basis_ofSpace (sqLength_pos_of_mem_roundSphere hp.1) h
    · obtain ⟨a, q, hq, rfl⟩ := exists_archCap s
      obtain rfl : q = p := ofSpace_injOn hq hp.1 ((archGlue_copy a _).symm.trans h)
      refine hs ((mem_closedCaps_iff e hq).2 ?_)
      rw [hp.2, mul_zero]
  surj t := by
    refine ⟨archCap (decide ((RoundSheets.spacePoint t).2.2 ≤ 0)) (RoundSheets.spacePoint t),
      fun h => ?_, (archGlue_copy _ _).trans (RoundSheets.ofSpace_spacePoint t)⟩
    obtain ⟨i, h⟩ := mem_iUnion.1 h
    obtain ⟨b, q, ⟨hq, hz⟩, he⟩ := mem_iUnion.1 h
    obtain ⟨rfl, rfl⟩ := archCap_injective hq.1 (spacePoint_mem_roundSphere t) he
    have h2 := hq.2
    by_cases h3 : (RoundSheets.spacePoint t).2.2 ≤ 0 <;> simp [h3] at h2
    exact hz (by linarith)
  marks m hm hne := by
    obtain ⟨b, rfl⟩ := hm
    exact absurd (centres_archPairs e ▸ ⟨b, rfl⟩) hne
  marks_surj m' hm' := absurd hm' (notMem_empty m')

end DefectTQFT.ArchExample

end
