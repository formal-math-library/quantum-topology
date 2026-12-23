/-
Oriented squares with one minimum are those of framed ones.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedFrame
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedTheory
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.CapConnection

/-!
# Oriented squares with one minimum

An oriented surface with the form of an extremum has a vector field without zeros, the image of
the first coordinate of the form, and so a frame of positive sign, continuous in the point, which
orients it. So an oriented square with one minimum is the orientation of a framed one. As those
form a contractible space, it lies in the component of the oriented standard disc.

## Main results

* `FusionFieldTheory.exists_minimumSquare_orienting`: **squares with one minimum lift.**
* `FusionFieldTheory.π₀_mk_eq_orientedDisc`: **they are joined to the standard disc.**
* `FusionFieldTheory.mem_regularSub_boundary`: the boundaries of all squares have no critical point,
  so each path of squares carries a path of boundaries without critical points.
-/

open CategoryTheory Simplicial Opposite Set Filter Function Canon Canon.Bordism HigherCat
open CobordismLow.Sites (IsPatchOf IsExtremumForm)
open CobordismLow.DimensionTwo.Framed (labelType forgetLabels)
open CobordismLow.Opens (fieldBord value)
open FusionFieldTheory.Extension (Signs frameAt levelVectors orientedFrame)
open scoped Topology

noncomputable section

namespace FusionFieldTheory

variable {N m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
  {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}

/-- The points of a patch on a whole family have coordinates moving continuously with them. -/
theorem exists_continuous_coordinates {M : Set (Point 2 a.len)} {I : IntervalGrid k a.len}
    (h : IsPatchOf M univ dom φ) (hM : IsBordismFamily I M) :
    ∃ g : C(M, (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len),
      ∀ p : M, g p ∈ dom ∧ inclPoint N (φ (g p), (g p).2) = p.1 := by
  have himage : ∀ p : M, ∃ q ∈ dom, inclPoint N (φ q, q.2) = p.1 := fun p ↦ by
    have : p.1 ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := h.image_eq ▸ ⟨trivial, p.2⟩
    exact this
  choose f hfd hf using himage
  refine ⟨⟨f, continuous_iff_continuousAt.2 fun p ↦ tendsto_def.2 fun O hO ↦ ?_⟩,
    fun p ↦ ⟨hfd p, hf p⟩⟩
  have hev := h.eventually_exists hM (hfd p) hO
  rw [hf p] at hev
  filter_upwards [continuous_subtype_val.continuousAt.eventually hev] with z hz
  obtain ⟨q, hq, hqz⟩ := hz z.2
  rw [mem_preimage, ← h.injOn hq.2 (hfd z) (inclPoint_injective (hqz.trans (hf z).symm))]
  exact hq.1

/-- The product of the first coordinates and times of two vectors. -/
def truncatedDot (T : (Fin N → ℝ) × (Fin 2 → ℝ)) : Ambient 2 →ₗ[ℝ] ℝ where
  toFun e := T.1 ⬝ᵥ (projLinear 2 N e).1 + T.2 ⬝ᵥ (projLinear 2 N e).2
  map_add' e e' := by simp only [map_add, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring
  map_smul' c e := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul,
      RingHom.id_apply]
    ring

/-- A vector is not orthogonal to itself. -/
theorem truncatedDot_self_ne_zero {T : (Fin N → ℝ) × (Fin 2 → ℝ)} (hT : T ≠ 0) :
    truncatedDot T (inclLinear 2 N T) ≠ 0 := fun h ↦ by
  change T.1 ⬝ᵥ (projLinear 2 N (inclLinear 2 N T)).1 +
    T.2 ⬝ᵥ (projLinear 2 N (inclLinear 2 N T)).2 = 0 at h
  rw [projLinear_inclLinear] at h
  have h₁ : 0 ≤ T.1 ⬝ᵥ T.1 := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have h₂ : 0 ≤ T.2 ⬝ᵥ T.2 := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  exact hT (Prod.ext (dotProduct_self_eq_zero.1 (by linarith))
    (dotProduct_self_eq_zero.1 (by linarith)))

/-- The last time exchanged for the product with a vector, kept before the other coordinates. -/
def straighten (T : (Fin N → ℝ) × (Fin 2 → ℝ)) : Ambient 2 →ₗ[ℝ] Ambient 2 where
  toFun e := (fun j ↦ Nat.casesOn j (e.2 1) e.1, ![e.2 0, truncatedDot T e])
  map_add' e e' := Prod.ext (funext fun j ↦ by cases j <;> rfl)
    (funext (Fin.forall_fin_two.2 ⟨rfl, map_add _ e e'⟩))
  map_smul' c e := Prod.ext (funext fun j ↦ by cases j <;> rfl)
    (funext (Fin.forall_fin_two.2 ⟨rfl, map_smul _ c e⟩))

/-- The inverse of straightening. -/
def unstraighten : Ambient 2 →ₗ[ℝ] Ambient 2 where
  toFun e := (fun j ↦ e.1 (j + 1), ![e.2 0, e.1 0])
  map_add' _ _ := Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  map_smul' _ _ := Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- Straightening is undone. -/
theorem unstraighten_straighten (T : (Fin N → ℝ) × (Fin 2 → ℝ)) (e : Ambient 2) :
    unstraighten (straighten T e) = e :=
  Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- Straightening along vectors which move continuously is continuous. -/
theorem continuous_straighten {X : Type} [TopologicalSpace X]
    {T : X → (Fin N → ℝ) × (Fin 2 → ℝ)} (hT : Continuous T) :
    Continuous fun q : X × Ambient 2 ↦ straighten (T q.1) q.2 := by
  refine Continuous.prodMk (continuous_pi fun j ↦ ?_)
    (continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · cases j with
    | zero =>
      change Continuous fun q : X × Ambient 2 ↦ q.2.2 1
      fun_prop
    | succ j =>
      change Continuous fun q : X × Ambient 2 ↦ q.2.1 j
      fun_prop
  · change Continuous fun q : X × Ambient 2 ↦ q.2.2 0
    fun_prop
  · change Continuous fun q : X × Ambient 2 ↦
      (T q.1).1 ⬝ᵥ (projLinear 2 N q.2).1 + (T q.1).2 ⬝ᵥ (projLinear 2 N q.2).2
    simp only [dotProduct]
    fun_prop

/-- Undoing the straightening is continuous. -/
theorem continuous_unstraighten : Continuous fun e : Ambient 2 ↦ unstraighten e := by
  change Continuous fun e : Ambient 2 ↦ ((fun j ↦ e.1 (j + 1)), ![e.2 0, e.1 0])
  fun_prop

/-- A linear map on the class of a pair. -/
theorem mapClass_mk (L : Ambient 2 →ₗ[ℝ] Ambient 2) (s : Signs 2) (w : Fin 2 → Ambient 2) :
    mapClass L (Quotient.mk _ (s, w)) = Quotient.mk _ (s, fun i ↦ L (w i)) :=
  rfl

variable (σ : StructuredFamily (fieldStructure (structureClassType 2 (Signs 2))) m k a)

/-- **Frames which orient a family with a patch.** An oriented family parametrised by one patch is
oriented by frames of positive sign moving continuously with its points. -/
theorem exists_orientingFrames (h : IsPatchOf σ.family.total univ dom φ) :
    ∃ v : σ.family.total → Fin 2 → Ambient 2, Continuous v ∧
      ∀ p, value σ p = Quotient.mk _ ((QuotientGroup.mk 1 : Signs 2), v p) := by
  obtain ⟨g, hg⟩ := exists_continuous_coordinates h σ.family.isBordismFamily_total
  let T : σ.family.total → (Fin N → ℝ) × (Fin 2 → ℝ) :=
    fun p ↦ fibreDeriv φ (g p) (Pi.single 0 1)
  have hT : Continuous T :=
    ((h.smooth.fibreDeriv h.isOpen).continuousOn.comp_continuous g.continuous
      fun p ↦ (hg p).1).clm_apply continuous_const
  let c : σ.family.total → (structureClassType 2 (Signs 2)).Value :=
    fun p ↦ (structureClassType 2 (Signs 2)).map (straighten (T p)) (value σ p)
  have hval : Continuous (value σ) :=
    (σ.str : TangentField _ σ.family.total).continuous_value
  have hc : Continuous c := FieldType.continuous_map (structureClassType 2 (Signs 2))
    (X := σ.family.total) (L := fun p ↦ straighten (T p)) (v := value σ)
    (continuous_straighten (T := T) hT) hval
  have hne : ∀ p, 0 < (levelVectors (c p) 1).2 1 := fun p ↦ by
    obtain ⟨⟨s, w⟩, hsw⟩ := Quotient.exists_rep (value σ p)
    obtain ⟨-, hspan⟩ := (σ.str : TangentField _ σ.family.total).isAdmissible p s w hsw.symm
    have hmem : inclLinear 2 N (T p) ∈ Submodule.span ℝ (range w) := by
      rw [hspan, ← (hg p).2, h.verticalTangent_eq (hg p).1]
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    have hT0 : T p ≠ 0 := fun e ↦ by
      have e₁ : (Pi.single 0 1 : Fin 2 → ℝ) = 0 :=
        h.injective_fibreDeriv _ (hg p).1 (e.trans (map_zero _).symm)
      simpa using congrFun e₁ 0
    have hc' : c p = Quotient.mk _ (s, fun i ↦ straighten (T p) (w i)) := by
      change mapClass _ (value σ p) = _
      rw [← hsw]
      exact mapClass_mk _ s w
    rw [hc', Extension.levelVectors_mk, Extension.pairVectors_one_last]
    by_contra hle
    have hz : ∀ i, truncatedDot (T p) (w i) = 0 := Fin.forall_fin_two.2
      ⟨sq_eq_zero_iff.1 (le_antisymm (not_lt.1 fun h₀ ↦ hle
          (add_pos_of_pos_of_nonneg h₀ (sq_nonneg _))) (sq_nonneg _)),
        sq_eq_zero_iff.1 (le_antisymm (not_lt.1 fun h₀ ↦ hle
          (add_pos_of_nonneg_of_pos (sq_nonneg _) h₀)) (sq_nonneg _))⟩
    exact truncatedDot_self_ne_zero hT0
      ((Submodule.span_le (p := LinearMap.ker (truncatedDot (T p)))).2
        (range_subset_iff.2 hz) hmem)
  refine ⟨fun p i ↦ unstraighten (orientedFrame (c p) i), ?_, fun p ↦ ?_⟩
  · have hv : Continuous fun p ↦ levelVectors (c p) := levelVectors.continuous.comp hc
    have hs : Continuous fun p ↦ (√((levelVectors (c p) 1).2 1))⁻¹ :=
      ((continuous_apply 1).comp (continuous_snd.comp ((continuous_apply 1).comp hv))).sqrt.inv₀
        fun p ↦ (Real.sqrt_pos.2 (hne p)).ne'
    have ho : Continuous fun p ↦ orientedFrame (c p) := hs.smul hv
    exact continuous_pi fun i ↦
      continuous_unstraighten.comp ((continuous_apply i).comp ho)
  · obtain ⟨⟨s, w⟩, hsw⟩ := Quotient.exists_rep (value σ p)
    have hback : mapClass unstraighten (c p) = value σ p := by
      change mapClass unstraighten (mapClass (straighten (T p)) (value σ p)) = _
      rw [← hsw, mapClass_mk, mapClass_mk]
      simp only [unstraighten_straighten]
    exact hback.symm.trans ((congrArg (mapClass unstraighten)
      (Extension.mk_orientedFrame (c p) (hne p).ne')).trans (mapClass_mk _ _ _))

open CobordismLow.Local (Index unitIndex part boundary)
open RotationSphere (minimumSquares discExtremum discIndex)

/-- An oriented minimum square, from one of labelled frames. -/
def orientMinimum : minimumSquares ⟶ (fieldBord (structureClassType 2 (Signs 2))).obj discIndex :=
  (CobordismLow.Sites.extremumPart 1 univ discIndex (0 : Fin 1) RotationSphere.squareSlots).ι ≫
    (forgetLabels ≫ frameAt (QuotientGroup.mk 1 : Signs 2)).app discIndex

/-- The standard disc oriented by the positive sign. -/
def orientedDisc : ((fieldBord (structureClassType 2 (Signs 2))).obj discIndex) _⦋0⦌ :=
  orientMinimum.app (op ⦋0⦌) discExtremum

open MonoidalCategory in
/-- **The boundaries of squares have no critical point of the last time**: such a point of a square
lies between its intervals in both directions. -/
theorem mem_regularSub_boundary {D : FieldType 2} {S : SSet.{0}}
    (x : S ⟶ (fieldBord D).obj discIndex) {d : Index 2} {L : SimplexCategoryᵒᵖ}
    (y : (((part (boundary 1 unitIndex)).toDiagram ⋙ tensorRight S).obj d).obj L) :
    (CobordismLow.Slices.regularSub (fieldStructure D)).Mem
      (((Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight S) ≫
        CobordismLow.Local.cellMap x).app d).app L y) := by
  intro p hp
  by_contra hns
  have hb : CobordismLow.Sites.IsBetweenAll
      (((fieldBord D).map y.1.1).app L (x.app L y.2)) p :=
    ⟨hp, fun i ↦ CobordismLow.Sites.isBetween_of_not_surjects hp (Fin.le_last i) hns⟩
  have hg := CobordismLow.Sites.slotAt_notMem_boundary (l := L) (p := ⟨p, hb.1⟩) hb
  rw [CobordismLow.Sites.slotAt_map hb] at hg
  exact hg y.1.2

variable (z : ((fieldBord (structureClassType 2 (Signs 2))).obj discIndex) _⦋0⦌)

/-- **Oriented squares with one minimum lift.** An oriented square with the form of a minimum and a
centre is the orientation of a framed square with one minimum. -/
theorem exists_minimumSquare_orienting (hform : IsExtremumForm 1 z.1.total univ)
    {e : Ambient 2} {s : Canon.TopologicalSimplex 0} (he : (e, s) ∈ z.1.total)
    (hcrit : ¬ SurjectsOntoTimesFrom (verticalTangent z.1.total (e, s)) 1) :
    ∃ x : minimumSquares _⦋0⦌, orientMinimum.app (op ⦋0⦌) x = z := by
  obtain ⟨N, dom, φ, F, h, hF⟩ := id hform
  obtain ⟨v, hv, hval⟩ := exists_orientingFrames
    (z : StructuredFamily (fieldStructure (structureClassType 2 (Signs 2))) _ _ _) h
  have hadm : ∀ p, LinearIndependent ℝ (v p) ∧
      Submodule.span ℝ (range (v p)) = verticalTangent z.1.total p.1 := fun p ↦
    (z.2 : TangentField _ z.1.total).isAdmissible p _ _ (hval p)
  let ξ : StructuredFamily (fieldStructure labelType) 1 (fun i ↦ (unitIndex i).len) ⦋0⦌ :=
    ⟨z.1, (show TangentField labelType z.1.total from
      { value := fun p ↦ (v p, 0)
        continuous_value := hv.prodMk continuous_const
        isAdmissible := fun p ↦ ⟨(hadm p).1, fun i ↦
          (hadm p).2 ▸ Submodule.subset_span (mem_range_self i)⟩ })⟩
  have hex : CobordismLow.Sites.IsExtremum ξ 1 :=
    .of_exists hform (show CobordismLow.Sites.IsCentre ξ e s from ⟨he, hcrit⟩)
  have hξ : CobordismLow.Sites.IsExtremumAt 1 univ (0 : Fin 1) RotationSphere.squareSlots ξ := by
    refine ⟨hex, fun _ _ _ _ ↦ mem_univ _, fun s ↦ ?_,
      fun s i ↦ OrderHom.ext _ _ (funext fun j ↦ ?_)⟩
    · obtain ⟨β, hβ⟩ := mem_iUnion.1 (hex.isCentre_centre s).1
      exact Subsingleton.elim (α := Fin 1) β 0 ▸ hβ
    · have hb := hex.isBetween_centreTime i s
      have hI := hex.centreTime_mem i s
      change CobordismLow.Sites.slot _ (hex.centreTime i s) s j = _
      change Fin 2 at j
      fin_cases j
      · exact (CobordismLow.Sites.slot_eq_zero_iff _).2 hI.1.le
      · refine (CobordismLow.Sites.slot_eq_one_iff _).2 (not_le.1 fun hle ↦ hb _ ⟨hle, ?_⟩)
        exact hI.2.le
  refine ⟨⟨ξ, hξ⟩, ?_⟩
  let w := (forgetLabels.app discIndex).app (op ⦋0⦌) ξ
  have hw := Extension.value_frameAt (QuotientGroup.mk 1 : Signs 2) (d := discIndex) w
  exact StructuredFamily.eq_of_value_eq hw.1 fun p hp hp' ↦
    (hw.2 p hp hp').trans (hval ⟨p, hp'⟩).symm

/-- **Oriented squares with one minimum are joined to the standard disc.** -/
theorem π₀_mk_eq_orientedDisc (hform : IsExtremumForm 1 z.1.total univ)
    {e : Ambient 2} {s : Canon.TopologicalSimplex 0} (he : (e, s) ∈ z.1.total)
    (hcrit : ¬ SurjectsOntoTimesFrom (verticalTangent z.1.total (e, s)) 1) :
    SSet.π₀.mk z = SSet.π₀.mk orientedDisc := by
  obtain ⟨x, rfl⟩ := exists_minimumSquare_orienting z hform he hcrit
  exact congrArg (SSet.mapπ₀ orientMinimum) (((Bridge.isWeakEquivalence_iff _).1
    RotationSphere.isContractible_minimumSquares).bijective_mapπ₀.1
      (Subsingleton.elim (h := subsingleton_π₀_stdSimplex_zero.{0}) (SSet.mapπ₀ _ (SSet.π₀.mk x))
        (SSet.mapπ₀ _ (SSet.π₀.mk discExtremum))))

end FusionFieldTheory
