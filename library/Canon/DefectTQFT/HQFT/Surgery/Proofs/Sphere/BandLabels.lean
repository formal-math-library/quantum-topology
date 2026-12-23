/-
The labels of a presentation read from the map seen from the viewer in the sphere.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.PresentationLayout
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.LaneLabels
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.BandMap

/-!
# The labels along the bands

In the sphere of a presentation the potentials below the slots and along the strands give the
labels of its rows.  So the parallel of a component of the link, which passes all coupons, has the
degree one, and its meridian the degree of the component.

## Main definitions

* `ShortProofs.SurgeryHQFT.sphereDegree`: the degrees of the paths of free points.

## Main results

* `ShortProofs.SurgeryHQFT.ringValue_slot`: the rings about the slots.
* `ShortProofs.SurgeryHQFT.laneJoint_component`: the labels along a component.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT Braid Braid.ClosedBraid
open FieldTheoryResults.SurgeryHQFT
open DefectTQFT.SurgeryHQFT (PathDegree mapDegree)
open DefectTQFT.SurgeryHQFT.OpenBook (page toPage toPage_of_mem slotPath slotLoopAt_mem_page
  slotLoopAt_quarter)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

attribute [local instance] contractibleSpace_lowDomain contractibleSpace_laneDomain

section Rows

variable {G : Type w'} [Group G] {ι : Type} {d : ι → G}

/-- The row below a crossing is determined by the row above it. -/
theorem crossRow_injective : ∀ (i : ℕ) (e : Bool) (r r' : List (G × ι)),
    r.length = r'.length → crossRow d i e r = crossRow d i e r' → r = r'
  | _, _, [], [], _, _ => rfl
  | 0, true, [_], [_], _, h => h
  | 0, false, [_], [_], _, h => h
  | 0, true, a :: b :: r, a' :: b' :: r', _, h => by
    simp only [crossRow, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h₁, h₂⟩, rfl, rfl⟩ := h
    exact congrArg (fun c => a :: c :: r) (Prod.ext (mul_left_cancel h₁) h₂)
  | 0, false, a :: b :: r, a' :: b' :: r', _, h => by
    simp only [crossRow, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, ⟨h₁, h₂⟩, rfl⟩ := h
    exact congrArg (fun c => c :: b :: r) (Prod.ext (mul_left_cancel h₁) h₂)
  | i + 1, e, a :: r, a' :: r', hl, h => by
    simp only [crossRow, List.cons.injEq] at h
    rw [h.1, crossRow_injective i e r r' (by simpa using hl) h.2]

/-- The row below a word is determined by the row above it. -/
theorem wordRow_injective {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r r' : List (G × ι)),
    r.length = r'.length → wordRow d w r = wordRow d w r' → r = r'
  | [], _, _, _, h => h
  | a :: w, r, r', hl, h => by
    rw [wordRow, wordRow] at h
    exact wordRow_injective w r r' hl (crossRow_injective _ _ _ _
      (by rw [DefectTQFT.SurgeryHQFT.length_wordRow, DefectTQFT.SurgeryHQFT.length_wordRow, hl]) h)

end Rows

section Lanes

variable {n : ℕ} {G : Type w'} [Group G] {w : List (Fin (n - 1) × Bool)} {a b : ℕ}
  (ρ : PathDegree (drawnFree w a b) G)
  (hper : ∀ (j : ℤ) {u v : drawnFree w a b} (q : Path u v),
    ρ.deg (q.map (drawnShift w a b j).continuous) = ρ.deg q)

include hper in
/-- A turn of a lane is the first turn of the lane through the slot that it has reached. -/
theorem lanePotential_turn (k : Fin n) (j : ℕ) {y : ℝ} (hy : y ∈ Icc (1 / 20 : ℝ) (1 / 2)) :
    (lanePotential w a b ρ k (lanePt ((j : ℝ) * (2 * Real.pi)) y hy))⁻¹ *
        lanePotential w a b ρ k (lanePt (((j + 1 : ℕ) : ℝ) * (2 * Real.pi)) y hy) =
      (lanePotential w a b ρ ((strandPerm w ^ j) k) (lanePt 0 y hy))⁻¹ *
        lanePotential w a b ρ ((strandPerm w ^ j) k) (lanePt (2 * Real.pi) y hy) := by
  let p : Path (lanePt ((j : ℝ) * (2 * Real.pi)) y hy)
      (lanePt (((j + 1 : ℕ) : ℝ) * (2 * Real.pi)) y hy) :=
    ⟨⟨fun t => lanePt (2 * Real.pi * (t : ℝ) + (j : ℝ) * (2 * Real.pi)) y hy, by
      unfold lanePt; fun_prop⟩, by simp [lanePt], by simp [lanePt]; ring⟩
  let q : Path (lanePt 0 y hy) (lanePt (2 * Real.pi) y hy) :=
    ⟨⟨fun t => lanePt (2 * Real.pi * (t : ℝ)) y hy, by unfold lanePt; fun_prop⟩,
      by simp [lanePt], by simp [lanePt]⟩
  rw [lanePotential, lanePotential, ← deg_comap_eq_potential ρ (laneMap w a b k) _ p,
    ← deg_comap_eq_potential ρ (laneMap w a b ((strandPerm w ^ j) k)) _ q,
    PathDegree.comap_deg, PathDegree.comap_deg,
    ← hper j (q.map (laneMap w a b ((strandPerm w ^ j) k)).continuous)]
  refine ρ.deg_eq_of_apply_eq _ _ fun t => Subtype.ext (Prod.ext ?_ rfl)
  show drawnPoint w k (2 * Real.pi * (t : ℝ) + (j : ℝ) * (2 * Real.pi)) + ((-y : ℝ) : ℂ) * Complex.I =
    drawnPoint w ((strandPerm w ^ j) k) (2 * Real.pi * (t : ℝ)) + ((-y : ℝ) : ℂ) * Complex.I
  rw [← Int.cast_natCast j, Exact.drawnPoint_add_int_mul, zpow_natCast]

include hper in
/-- The joints of the turns of a lane compose from those of first turns. -/
theorem laneJoint_succ (k : Fin n) (j : ℕ) :
    laneJoint w a b ρ k (j + 1) = laneJoint w a b ρ ((strandPerm w ^ j) k) 1 *
      (laneJoint w a b ρ ((strandPerm w ^ j) k) 0)⁻¹ * laneJoint w a b ρ k j := by
  have h := lanePotential_turn ρ hper k j (y := 1 / 4) ⟨by norm_num, by norm_num⟩
  have e : (strandPerm w ^ (1 : ℕ)) ((strandPerm w ^ j) k) = (strandPerm w ^ (j + 1)) k := by
    rw [pow_one, pow_succ', Equiv.Perm.mul_apply]
  simp only [laneJoint, e, pow_zero, Equiv.Perm.one_apply, Nat.cast_zero, zero_mul, Nat.cast_one,
    one_mul]
  refine (show ∀ A B C D L L' : G, A⁻¹ * B = C⁻¹ * D →
      L * B⁻¹ = L * D⁻¹ * (L' * C⁻¹)⁻¹ * (L' * A⁻¹) from
    fun A B C D L L' h => ?_) _ _ _ _ _ _ h
  rw [inv_mul_eq_iff_eq_mul.1 h]
  group

end Lanes

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

/-- The free points of the drawing off the graph with bands. -/
def freeBand : C(drawnFree Q.word 0 Q.slots, ↥(bandGraph Q).supportᶜ) :=
  ⟨fun v => ⟨spaceSphere (spacePoint Q.slots (v : ℂ × ℝ).1 (v : ℂ × ℝ).2),
      spaceSphere_free_notMem (bandLayout Q) v.2⟩,
    Continuous.subtype_mk (contMDiff_spaceSphere.continuous.comp
      ((contDiff_cyl ((contDiff_pagePos Q.slots).comp contDiff_fst) contDiff_snd).continuous.comp
        continuous_subtype_val)) _⟩

variable (γ : ∀ z, Path x z)

/-- The degrees of the paths of free points under the map in the sphere. -/
def sphereDegree : PathDegree (drawnFree Q.word 0 Q.slots) G :=
  (mapDegree φ γ (bandMap Q)).comap (freeBand Q)

/-- The place of a free point. -/
theorem bandMap_freeBand (v : drawnFree Q.word 0 Q.slots) : ∃ h,
    bandMap Q (freeBand Q v) = Q.viewed ⟨Q.surgery (Knot.stereoInv
      (spacePoint Q.slots (v : ℂ × ℝ).1 (v : ℂ × ℝ).2)), h⟩ := by
  have e : (bandPlace Q (freeBand Q v) : P.bare.W) = _ :=
    bandPlace_spaceSphere Q (freeBand Q v).2
  exact ⟨e ▸ (bandPlace Q (freeBand Q v)).2, congrArg Q.viewed (Subtype.ext e)⟩

/-- The side of the viewer is blind. -/
theorem sphereDegree_high {u v : drawnFree Q.word 0 Q.slots} (q : Path u v)
    (h : ∀ t, (q t : ℂ × ℝ).1.im ≤ -1) : (sphereDegree Q γ).deg q = 1 :=
  mapDegree_eq_one_of_const φ γ (bandMap Q) _ (z := x) fun t => by
    obtain ⟨hm, e⟩ := bandMap_freeBand Q (q t)
    exact e.trans (Q.viewed_high _ (by rw [spacePoint_apply_two]; linarith [h t]) hm)

/-- Full turns are not seen. -/
theorem sphereDegree_shift (j : ℤ) {u v : drawnFree Q.word 0 Q.slots} (q : Path u v) :
    (sphereDegree Q γ).deg (q.map (drawnShift Q.word 0 Q.slots j).continuous) =
      (sphereDegree Q γ).deg q :=
  (mapDegree φ γ (bandMap Q)).deg_eq_of_apply_eq _ _ fun _ => Subtype.ext
    (congrArg spaceSphere (spacePoint_add_int_mul _ _ j))

/-- A quarter turn after the coupons a strand is clear. -/
theorem isClearAt_of_cos_nonpos (i : Fin Q.slots) {θ : ℝ} (h : Real.cos θ ≤ 0) :
    IsClearAt Q.word 0 Q.slots i θ :=
  Or.inl (lt_of_le_of_lt h (by positivity))

theorem cos_quarter (j : ℕ) : Real.cos (Real.pi / 2 + j * (2 * Real.pi)) ≤ 0 := by
  rw [Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]

variable (hγ : γ x = Path.refl x)

include hγ in
/-- **The rings about the slots**: the element from the lane to the label conjugates the degree of
the arc or component into the ring. -/
theorem ringValue_slot (i : Fin Q.slots) :
    ringValue Q.word 0 Q.slots (sphereDegree Q γ) (isClearAt_of_cos_nonpos Q i (cos_quarter 0))
        (y := 1 / 20) ⟨le_rfl, by norm_num⟩ =
      (laneJoint Q.word 0 Q.slots (sphereDegree Q γ) i 0)⁻¹ *
        strandDegree (Sum.elim P.colouring.degree Q.linkDegree) (Q.topAt i) *
        laneJoint Q.word 0 Q.slots (sphereDegree Q γ) i 0 := by
  let ℓ := ((slotPath i (1 / 4) (by norm_num) le_rfl).map (toPage Q.slots).continuous).map
    (pageAt Q.word 0 Q.slots Real.cos_pi_div_two).continuous
  let q := ℓ.map (freeBand Q).continuous
  have hpos : ∀ t, (ℓ t : ℂ × ℝ) = (slotLoop i (t : ℝ), Real.pi / 2) := fun t => by
    show ((toPage Q.slots (slotPath i (1 / 4) (by norm_num) le_rfl t) : ℂ), Real.pi / 2) = _
    have hm : (slotPath i (1 / 4) (by norm_num) le_rfl t : ℂ) ∈ page Q.slots :=
      slotLoopAt_mem_page i (by norm_num) le_rfl t.2
    rw [toPage_of_mem hm]
    exact congrArg (·, Real.pi / 2) (slotLoopAt_quarter _ _)
  obtain ⟨p, lab, hlab, hp, hφ⟩ := Q.meridian i
  have hlab' : lab = Q.topAt i := by
    rw [List.getElem?_eq_getElem (by rw [Q.length_eq]; exact i.isLt)] at hlab
    exact (Option.some_injective _ hlab).symm
  have hcls : pathClass φ γ p = (mapDegree φ γ (bandMap Q)).deg q :=
    pathClass_eq_mapDegree φ γ (bandMap Q) p q fun t => by
      obtain ⟨hm, e⟩ := bandMap_freeBand Q (ℓ t)
      obtain ⟨hm', e'⟩ := hp t
      refine e'.trans ((congrArg Q.viewed (Subtype.ext ?_)).trans e.symm)
      simp only [hpos t]
  have h := deg_slotPath_lanes Q.word 0 Q.slots (sphereDegree Q γ) (sphereDegree_high Q γ)
    (sphereDegree_shift Q γ) (fun _ : Unit => ringValue Q.word 0 Q.slots (sphereDegree Q γ)
      (isClearAt_of_cos_nonpos Q i (cos_quarter 0)) (y := 1 / 20) ⟨le_rfl, by norm_num⟩)
    i i 0 rfl 1 () (isClearAt_of_cos_nonpos Q i (cos_quarter 0)) (by simp)
  rw [show (pageDegree Q.word 0 Q.slots (sphereDegree Q γ) Real.cos_pi_div_two).deg
      (slotPath i (1 / 4) (by norm_num) le_rfl) = (mapDegree φ γ (bandMap Q)).deg q from rfl,
    ← hcls, ← pathClass_of_loop φ γ hγ, hφ, hlab'] at h
  simp only [strandDegree, mul_one] at h
  simp only [strandDegree]
  rw [h]
  group

include hγ in
/-- **The rows are read from the lanes.** -/
theorem laneJoint_mul_topAt (y : Fin Q.slots) :
    laneJoint Q.word 0 Q.slots (sphereDegree Q γ) y 1 *
        (laneJoint Q.word 0 Q.slots (sphereDegree Q γ) y 0)⁻¹ * (Q.topAt y).1 =
      (Q.bottomAt (strandPerm Q.word y)).1 := by
  set π := strandPerm Q.word
  set J := laneJoint Q.word 0 Q.slots (sphereDegree Q γ)
  set d := Sum.elim P.colouring.degree Q.linkDegree
  have hclear : ∀ i : Fin Q.slots, IsClearAt Q.word 0 Q.slots i
      (-(Real.pi / 2) + (((0 : ℕ) + 1 : ℕ) : ℝ) * (2 * Real.pi)) := fun i =>
    isClearAt_of_cos_nonpos Q i (by
      rw [Real.cos_add_nat_mul_two_pi, Real.cos_neg, Real.cos_pi_div_two])
  have hΘ : ∀ i : Fin Q.slots, ∀ θ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2),
      IsClearAt Q.word 0 Q.slots i θ := fun i θ hθ => isClearAt_of_cos_nonpos Q i
    (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2]))
  have hring : ∀ i, ringValue Q.word 0 Q.slots (sphereDegree Q γ) (hclear i) (y := 1 / 20)
      ⟨le_rfl, by norm_num⟩ = ((J i 0)⁻¹ * (Q.topAt i).1) * d (Q.topAt i).2 *
        ((J i 0)⁻¹ * (Q.topAt i).1)⁻¹ := fun i => by
    have h := ringValue_eq Q.word 0 Q.slots (sphereDegree Q γ) (convex_Icc _ _) (hΘ i)
      (θ := Real.pi / 2 + ((0 : ℕ) : ℝ) * (2 * Real.pi))
      (θ' := -(Real.pi / 2) + (((0 : ℕ) + 1 : ℕ) : ℝ) * (2 * Real.pi))
      (y := 1 / 20) (y' := 1 / 20) (by simp; linarith [Real.pi_pos])
      (by push_cast; constructor <;> linarith [Real.pi_pos]) ⟨le_rfl, by norm_num⟩
      ⟨le_rfl, by norm_num⟩
    refine (h.symm.trans (ringValue_slot Q γ hγ i)).trans ?_
    simp only [strandDegree, J, d]
    group
  have hrow := wordRow_lanes Q.word 0 Q.slots (sphereDegree Q γ) (sphereDegree_high Q γ)
    (sphereDegree_shift Q γ) d id (fun _ => 0) (fun _ => rfl)
    (fun i => (J i 0)⁻¹ * (Q.topAt i).1) (fun i => (Q.topAt i).2) hclear hring
  have htop : (List.ofFn fun i : Fin Q.slots =>
      (J (id i) 0 * ((J i 0)⁻¹ * (Q.topAt i).1), (Q.topAt i).2)) =
      layerTop P.drawnInputs Q.shift Q.segments :=
    List.ext_getElem (by simp [Q.length_eq]) fun j _ _ => by
      simp [SurgeryPresentation.topAt]
  rw [htop, ← Q.row_eq] at hrow
  have hbot := wordRow_injective Q.word _ _ (by simp [Q.length_layerBottom]) hrow
  have h := congrArg (·[(π y : ℕ)]?) hbot
  simp only [List.getElem?_ofFn, dif_pos (π y).isLt, Fin.eta] at h
  rw [List.getElem?_eq_getElem (by rw [Q.length_layerBottom]; exact Fin.isLt _)] at h
  have h' := congrArg Prod.fst (Option.some_injective _ h)
  simp only [π, id, Equiv.symm_apply_apply, zero_add] at h'
  rw [mul_assoc]
  exact h'

include hγ in
/-- **The labels along a component of the link.** -/
theorem laneJoint_component (c : Fin Q.components) (j : ℕ) :
    laneJoint Q.word 0 Q.slots (sphereDegree Q γ) (Q.componentSlot c) j =
      (Q.topAt ((strandPerm Q.word ^ j) (Q.componentSlot c))).1 *
        ((Q.topAt (Q.componentSlot c)).1)⁻¹ *
        laneJoint Q.word 0 Q.slots (sphereDegree Q γ) (Q.componentSlot c) 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    set y := (strandPerm Q.word ^ j) (Q.componentSlot c)
    have hpass : Q.bottomAt (strandPerm Q.word y) = Q.topAt (strandPerm Q.word y) := by
      refine Q.bottomAt_eq_topAt ?_
      rintro ⟨a, ha⟩
      refine not_sameCycle_slot Q c a ?_
      rw [← Q.layout_slot a, ha, ← Equiv.Perm.mul_apply, ← pow_succ']
      exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
    have hstep := laneJoint_mul_topAt Q γ hγ y
    rw [hpass] at hstep
    rw [laneJoint_succ (sphereDegree Q γ) (sphereDegree_shift Q γ), ih,
      show (strandPerm Q.word ^ (j + 1)) (Q.componentSlot c) = strandPerm Q.word y by
        rw [pow_succ', Equiv.Perm.mul_apply]]
    rw [← hstep]
    simp only [y]
    group

include hγ in
/-- **The parallel of a component has the degree one.** -/
theorem laneJoint_period_eq (c : Fin Q.components) :
    laneJoint Q.word 0 Q.slots (sphereDegree Q γ) (Q.componentSlot c) (period Q c) =
      laneJoint Q.word 0 Q.slots (sphereDegree Q γ) (Q.componentSlot c) 0 := by
  rw [laneJoint_component Q γ hγ c (period Q c), pow_period, mul_inv_cancel, one_mul]

end ShortProofs.SurgeryHQFT

end
