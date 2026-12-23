import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Member.FoldRegion
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Labelled

/-!
# A family with a patch as a family of patches

When all points of a labelled family have one colour and one patch parametrises them, the family is
that of labelled patches over its simplex: the positions are the parametrisation, the frame and
the label are read in its coordinates, and pullbacks of the family are the labelled families
along maps of parameters.  So deformations of patches start at any member with a form.

## Main definitions

* `CobordismLow.Sites.gridOf`: a grid over a simplex as a moving grid.
* `CobordismLow.Sites.coordinatePatches`, `coordinateTag`: the patch with frame and label.

## Main results

* `CobordismLow.Sites.IsPatchOf.isPlaced_coordinatePatches`: it is placed.
* `CobordismLow.Sites.IsPatchOf.labelled_coordinatePatches`: its families are the pullbacks.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

/-- A grid over a simplex as a grid of intervals moving with the point of the simplex. -/
def gridOf {l : ℕ} {k : Fin 2 → ℕ} (I : IntervalGrid k l) :
    MovingGrid (Canon.TopologicalSimplex l) k where
  lo r j := ⟨(I r).lo j, (I r).continuous_lo j⟩
  hi r j := ⟨(I r).hi j, (I r).continuous_hi j⟩
  lo_lt_hi r j s := (I r).lo_lt_hi j s
  monotone_lo r s := (I r).monotone_lo s
  monotone_hi r s := (I r).monotone_hi s

variable {m N : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  (σ : StructuredFamily (fieldStructure labelType) m k a) (β : Fin m)
  (dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len))
  (φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ))

open scoped Classical in
/-- The value of a family at the point with given coordinates, zero if there is none. -/
def coordinateValue (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) :
    (Fin 2 → Ambient 2) × (ℝ × ℝ) :=
  if h : inclPoint N (φ q, q.2) ∈ σ.family.total then value σ ⟨_, h⟩ else 0

/-- The label in the coordinates. -/
def coordinateTag (_ : Fin 1) (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) : ℝ × ℝ :=
  (coordinateValue σ φ q).2

/-- The frame of a family read in the coordinates. -/
def coordinateFrame (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) (j : Fin 2) : Fin 2 → ℝ :=
  invFun (fibreDeriv φ q) (projLinear 2 N ((coordinateValue σ φ q).1 j))

/-- The patch with the frame read in the coordinates. -/
def coordinatePatches : Patches (Canon.TopologicalSimplex a.len) 2 m where
  num := 1
  coords := N
  label _ := β
  dom _ := dom
  param _ := φ
  frame _ := coordinateFrame σ φ

section Part

variable {σ dom φ} {W : Set (Point 2 a.len)} (h : IsPatchOf σ.family.total W dom φ)
include h

/-- The value at a point of the patch. -/
theorem IsPatchOf.coordinateValue_eq {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ dom) : coordinateValue σ φ q = value σ ⟨_, (h.mem_inter hq).2⟩ := by
  exact dif_pos (h.mem_inter hq).2

/-- The values are continuous in the coordinates. -/
theorem IsPatchOf.continuousOn_coordinateValue : ContinuousOn (coordinateValue σ φ) dom := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous fun q : dom ↦ (⟨inclPoint N (φ q.1, q.1.2), (h.mem_inter q.2).2⟩ :
      σ.family.total) :=
    ((continuous_inclPoint N).comp
      ((h.smooth.continuousOn.domRestrict).prodMk continuous_subtype_val.snd)).subtype_mk _
  exact ((σ.str : TangentField labelType σ.family.total).continuous_value.comp hc).congr
    fun q ↦ (h.coordinateValue_eq q.2).symm

/-- The frame read in the coordinates is sent to the frame of the family. -/
theorem IsPatchOf.fibreDeriv_frame {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ dom) (j : Fin 2) :
    inclLinear 2 N (fibreDeriv φ q (coordinateFrame σ φ q j)) =
      (value σ ⟨_, (h.mem_inter hq).2⟩).1 j := by
  have hv := ((σ.str : TangentField labelType σ.family.total).isAdmissible
    ⟨_, (h.mem_inter hq).2⟩).2 j
  rw [h.verticalTangent_eq hq] at hv
  obtain ⟨e, ⟨y, hy⟩, he⟩ := hv
  change inclLinear 2 N e = (value σ ⟨_, (h.mem_inter hq).2⟩).1 j at he
  change fibreDeriv φ q y = e at hy
  have hw : projLinear 2 N ((coordinateValue σ φ q).1 j) = fibreDeriv φ q y := by
    rw [h.coordinateValue_eq hq, ← he, hy]
    exact projLinear_inclLinear e
  show inclLinear 2 N (fibreDeriv φ q (invFun (fibreDeriv φ q)
    (projLinear 2 N ((coordinateValue σ φ q).1 j)))) = _
  rw [invFun_eq ⟨y, hw.symm⟩, hw, hy, he]

/-- The frame read in the coordinates is continuous. -/
theorem IsPatchOf.continuousOn_frame :
    ContinuousOn (coordinateFrame σ φ) dom := by
  refine continuousOn_pi.2 fun j q₀ hq₀ ↦ ?_
  obtain ⟨π₀, hπ₀⟩ := (fibreDeriv φ q₀).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (h.injective_fibreDeriv q₀ hq₀))
  let π : (Fin N → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := π₀.toContinuousLinearMap
  let B : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    fun q ↦ π.comp (fibreDeriv φ q)
  have hB : ContinuousOn B dom :=
    continuousOn_const.clm_comp (h.smooth.fibreDeriv h.isOpen).continuousOn
  have hB₀ : B q₀ = 1 := ContinuousLinearMap.ext fun y ↦ DFunLike.congr_fun hπ₀ y
  have hunit : ∀ᶠ q in 𝓝[dom] q₀, IsUnit (B q) :=
    (hB q₀ hq₀).eventually (Units.isOpen.mem_nhds (by rw [hB₀]; exact isUnit_one))
  have hinv : ContinuousWithinAt (fun q ↦ Ring.inverse (B q)) dom q₀ := by
    refine ContinuousAt.comp_continuousWithinAt (g := Ring.inverse) ?_ (hB q₀ hq₀)
    obtain ⟨x, hx⟩ : IsUnit (B q₀) := by rw [hB₀]; exact isUnit_one
    rw [← hx]
    exact NormedRing.inverse_continuousAt x
  have hv : ContinuousWithinAt
      (fun q ↦ π (projLinear 2 N ((coordinateValue σ φ q).1 j))) dom q₀ :=
    (π.continuous.comp ((projLinear 2 N).continuous.comp
      (continuous_apply (A := fun _ : Fin 2 ↦ Ambient 2) j))).continuousAt.comp_continuousWithinAt
      (h.continuousOn_coordinateValue q₀ hq₀).fst
  have key : ∀ q ∈ dom, IsUnit (B q) → coordinateFrame σ φ q j =
      Ring.inverse (B q) (π (projLinear 2 N ((coordinateValue σ φ q).1 j))) := by
    intro q hq hu
    have hz : fibreDeriv φ q (coordinateFrame σ φ q j) =
        projLinear 2 N ((coordinateValue σ φ q).1 j) := by
      rw [h.coordinateValue_eq hq, ← h.fibreDeriv_frame hq j]
      exact (projLinear_inclLinear _).symm
    rw [← hz]
    exact (DFunLike.congr_fun (Ring.inverse_mul_cancel (B q) hu) _).symm
  exact (hinv.clm_apply hv).congr_of_eventuallyEq
    ((eventually_and.2 ⟨self_mem_nhdsWithin, hunit⟩).mono fun q hq ↦ key q hq.1 hq.2)
    (key q₀ hq₀ (by rw [hB₀]; exact isUnit_one))

/-- The label read in the coordinates is continuous. -/
theorem IsPatchOf.continuousOn_coordinateTag (i : Fin 1) :
    ContinuousOn (coordinateTag σ φ i) dom :=
  continuous_snd.comp_continuousOn h.continuousOn_coordinateValue

end Part

variable {σ β dom φ} (h : IsPatchOf σ.family.total univ dom φ)
include h

/-- A family with one patch is placed as a patch. -/
theorem IsPatchOf.isPlaced_coordinatePatches :
    (coordinatePatches σ β dom φ).IsPlaced (gridOf σ.family.intervals) := by
  have hM := σ.family.isBordismFamily_total
  refine
    { isOpen := fun _ ↦ h.isOpen
      smooth := fun _ ↦ h.smooth
      continuousOn_frame := fun i ↦ ?_
      inj := fun {s i i' u u'} hu hu' e ↦
        ⟨Subsingleton.elim (α := Fin 1) _ _, congrArg Prod.fst (h.injOn hu hu' (Prod.ext e rfl))⟩
      injective_deriv := fun {_ q} hq ↦ h.injective_fibreDeriv q hq
      frame_indep := fun {i q} hq ↦ ?_
      mem_span := fun {i q} hq r ↦ h.mem_box hq r
      proper := fun i K hK hKbox ↦ h.isCompact_inter hM hK hKbox
      bounded := fun i ↦ ?_
      regular := fun {i q} hq r j hj w ↦ ?_ }
  · exact h.continuousOn_frame
  · refine LinearIndependent.of_comp
      ((inclLinear 2 N).toLinearMap.comp (fibreDeriv φ q).toLinearMap) ?_
    refine (linearIndependent_iff'.2 ?_)
    intro s c hc r hr
    have hi := ((σ.str : TangentField labelType σ.family.total).isAdmissible
      ⟨_, (h.mem_inter hq).2⟩).1
    refine linearIndependent_iff'.1 hi s c ?_ r hr
    rw [← hc]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact congrArg (c x • ·) (h.fibreDeriv_frame hq x).symm
  · refine Bornology.forall_isBounded_image_eval_iff.1 fun c ↦ ?_
    refine (Bornology.forall_isBounded_image_eval_iff.2 hM.bounded (c : ℕ)).subset ?_
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, (h.mem_inter hq).2, rfl⟩, ?_⟩
    have hc : (c : ℕ) < N := c.2
    simp [coordinatePatches, inclPoint_eq, inclLinear, hc]
    rfl
  · obtain ⟨e, he, hew⟩ := hM.submersive _ (h.mem_inter hq).2 r j (by
      rw [inclPoint_eq]; exact hj) w
    rw [h.verticalTangent_eq hq] at he
    obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := he
    exact ⟨v, fun r' hr ↦ hew r' hr⟩

/-- The labelled families of the patch are the pullbacks of the family. -/
theorem IsPatchOf.labelled_coordinatePatches
    (hone : ∀ γ, γ ≠ β → σ.family.part γ = ∅) {b : SimplexCategory}
    (g : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) :
    (h.isPlaced_coordinatePatches (β := β)).labelled h.continuousOn_coordinateTag g =
      DimensionOne.pullField g σ := by
  have hβ : ∀ p, p ∈ σ.family.total ↔ p ∈ σ.family.part β := fun p ↦ by
    refine ⟨fun hp ↦ ?_, fun hp ↦ mem_iUnion.2 ⟨β, hp⟩⟩
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 hp
    by_contra hne
    rw [hone γ fun e ↦ hne (e ▸ hγ)] at hγ
    exact hγ
  refine ((h.isPlaced_coordinatePatches (β := β)).eq_labelled h.continuousOn_coordinateTag g
    rfl (fun γ ↦ Set.ext fun p ↦ ?_) fun i u p hu he ↦ ?_).symm
  · show ((p.1, g p.2) : Point 2 a.len) ∈ σ.family.part γ ↔ _
    refine Iff.trans ?_ ((coordinatePatches σ β dom φ).mem_piece_iff g _ p).symm
    constructor
    · intro hp
      have hγ : γ = β := by
        by_contra hne
        rw [hone γ hne] at hp
        exact hp
      obtain ⟨⟨u, s⟩, hu, he⟩ : ((p.1, g p.2) : Point 2 a.len) ∈
          (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
        rw [h.image_eq]
        exact ⟨trivial, mem_iUnion.2 ⟨γ, hp⟩⟩
      simp only [inclPoint_eq, Prod.mk.injEq] at he
      obtain ⟨he, rfl⟩ := he
      exact ⟨(0 : Fin 1), u, hγ.symm, hu, he⟩
    · rintro ⟨i, u, hi, hu, he⟩
      obtain rfl : β = γ := hi
      refine (hβ _).1 ?_
      have := (h.mem_inter hu).2
      rw [inclPoint_eq, show inclLinear 2 N (φ (u, g p.2)) = p.1 from he] at this
      exact this
  · have hmem := (h.mem_inter hu).2
    have e : value (DimensionOne.pullField g σ) p = value σ ⟨_, hmem⟩ := by
      refine congrArg (value σ) (Subtype.ext ?_)
      exact (Prod.ext he.symm rfl : ((p.1.1, g p.1.2) : Point 2 a.len) =
        (inclLinear 2 N (φ (u, g p.1.2)), g p.1.2)).trans
          (inclPoint_eq (φ (u, g p.1.2), g p.1.2)).symm
    rw [e]
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · exact (h.fibreDeriv_frame hu j).symm
    · have e₂ := congrArg Prod.snd (h.coordinateValue_eq hu)
      exact e₂.symm

end CobordismLow.Sites
