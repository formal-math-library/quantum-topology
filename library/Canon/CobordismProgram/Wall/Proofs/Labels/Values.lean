import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.FrameChange
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.FixedDeformation
import Canon.CobordismLow.Structured.Proofs.Generic.Bump
import Canon.CobordismProgram.Wall.Proofs.Labels.WallFamily
import Mathlib.Analysis.Complex.Tietze

/-!
# Frames and labels of the wall lifted to the family

A homotopy of the frame of the wall near the identity and a change of its labels extend from the
wall to the family: the first vectors of the frame are mixed and the last one is kept.  This is a
deformation through families with a wall, constant where nothing changes on the wall.

## Main results

* `CobordismProgram.Wall.exists_extension_zero`: extensions vanishing on a closed set.
* `CobordismProgram.Wall.exists_liftedValues`: the deformation.
-/

open CategoryTheory Simplicial Set Filter Canon Canon.Bordism
open CobordismGeneral (labelType)
open CobordismGeneral.FramedFunctions (CoordEnd mixFrame mixFrame_one linearIndependent_mixFrame
  injective_of_norm_sub_one_le)
open CobordismLow.DimensionOne (pullFamily pullPoint fibre_total_pullFamily)
open CobordismLow.Generic (atParam exists_clamp)
open CobordismLow.Opens (value)
open CobordismLow.Tower (Deformation)
open CobordismProgram.Folded (wallPlace wallLift wallFrame wallLift_wallPlace wallPlace_wallLift
  fst_wallLift_zero)
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Wall

/-- A continuous function on a closed set which vanishes where this meets another closed set
extends to one vanishing on the other. -/
theorem exists_extension_zero {X : Type} [TopologicalSpace X] [NormalSpace X] {V : Type}
    [TopologicalSpace V] [Zero V] [TietzeExtension.{0} V] {A B : Set X} (hA : IsClosed A)
    (hB : IsClosed B) (f : C(A, V)) (h : ∀ a : A, a.1 ∈ B → f a = 0) :
    ∃ F : C(X, V), (∀ a : A, F a = f a) ∧ ∀ b ∈ B, F b = 0 := by
  classical
  obtain ⟨F₁, hF₁⟩ := f.exists_restrict_eq hA
  have hF₁' : ∀ a : A, F₁ a = f a := fun a ↦ DFunLike.congr_fun hF₁ a
  let g : X → V := B.piecewise (fun _ ↦ 0) F₁
  have hgA : ∀ a : A, g a = f a := fun a ↦ by
    by_cases ha : a.1 ∈ B
    · simp [g, ha, h a ha]
    · simp [g, ha, hF₁' a]
  have hg : ContinuousOn g (A ∪ B) :=
    ContinuousOn.union_of_isClosed
      (continuousOn_iff_continuous_domRestrict.2 (by
        rw [show A.domRestrict g = f from funext hgA]
        exact f.continuous))
      (continuousOn_const.congr fun b hb ↦ piecewise_eq_of_mem _ _ _ hb) hA hB
  obtain ⟨F, hF⟩ := (⟨_, continuousOn_iff_continuous_domRestrict.1 hg⟩ :
    C(↥(A ∪ B), V)).exists_restrict_eq (hA.union hB)
  have hF' : ∀ p ∈ A ∪ B, F p = g p := fun p hp ↦ DFunLike.congr_fun hF ⟨p, hp⟩
  exact ⟨F, fun a ↦ (hF' a (.inl a.2)).trans (hgA a),
    fun b hb ↦ (hF' b (.inr hb)).trans (piecewise_eq_of_mem _ _ _ hb)⟩

variable {n : ℕ}

/-- The frame with the first vectors mixed and the last one kept. -/
def mixKeepLast (v : Fin (n + 2) → Ambient (n + 2)) (M : CoordEnd n) :
    Fin (n + 2) → Ambient (n + 2) :=
  Fin.snoc (mixFrame (fun i ↦ v i.castSucc) M) (v (Fin.last (n + 1)))

/-- The identity keeps the frame. -/
theorem mixKeepLast_one (v : Fin (n + 2) → Ambient (n + 2)) : mixKeepLast v 1 = v := by
  rw [mixKeepLast, mixFrame_one]
  exact Fin.snoc_init_self v

/-- The last vector is kept. -/
theorem mixKeepLast_last (v : Fin (n + 2) → Ambient (n + 2)) (M : CoordEnd n) :
    mixKeepLast v M (Fin.last (n + 1)) = v (Fin.last (n + 1)) :=
  Fin.snoc_last _ _

/-- Mixing the first vectors mixes the frame of the wall. -/
theorem wallFrame_mixKeepLast (v : Fin (n + 2) → Ambient (n + 2)) (M : CoordEnd n) :
    wallFrame (mixKeepLast v M) = mixFrame (wallFrame v) M := by
  funext i
  simp only [wallFrame, mixKeepLast, Fin.snoc_castSucc, Fin.snoc_last, mixFrame, map_sub, map_smul,
    map_sum, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    smul_sub, Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_smul, smul_smul, mul_div_assoc]

/-- An injective mixing keeps a frame admissible. -/
theorem isAdmissible_mixKeepLast {W : Submodule ℝ (Ambient (n + 2))}
    {v : Fin (n + 2) → Ambient (n + 2)} (hv : LinearIndependent ℝ v) (hW : ∀ i, v i ∈ W)
    {M : CoordEnd n} (hM : Function.Injective M) :
    LinearIndependent ℝ (mixKeepLast v M) ∧ ∀ i, mixKeepLast v M i ∈ W := by
  have hv' : LinearIndependent ℝ
      (Fin.snoc (fun i : Fin (n + 1) ↦ v i.castSucc) (v (Fin.last (n + 1))) :
        Fin (n + 2) → Ambient (n + 2)) := (Fin.snoc_init_self v).symm ▸ hv
  rw [linearIndependent_finSnoc] at hv'
  refine ⟨linearIndependent_finSnoc.2 ⟨linearIndependent_mixFrame hv'.1 hM, fun h ↦ hv'.2
    (Submodule.span_le.2 (range_subset_iff.2 fun i ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))) h)⟩,
    Fin.lastCases (by rw [mixKeepLast_last]; exact hW _) fun i ↦ ?_⟩
  rw [mixKeepLast, Fin.snoc_castSucc]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hW _)

variable {L : Type} [TopologicalSpace L] {m : ℕ} {k : Fin (n + 2) → ℕ} {b : SimplexCategory}
  {x y : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k b}

/-- A change of the values which keeps the last vectors at the wall keeps the wall. -/
theorem IsWalled.of_family_eq (hx : IsWalled x) (hf : y.family = x.family)
    (hv : ∀ p (hp : p ∈ y.family.total), p.1.1 0 = 0 →
      (value y ⟨p, hp⟩).1 (Fin.last (n + 1)) = (value x ⟨p, hf ▸ hp⟩).1 (Fin.last (n + 1))) :
    IsWalled y := by
  obtain ⟨fam, str⟩ := y
  change fam = x.family at hf
  subst hf
  exact ⟨fun p h0 ↦ by rw [hv p.1 p.2 h0]; exact hx.1 p h0, hx.2⟩

/-- Families with the same members have walls with the same members. -/
theorem family_wallFamily_eq (hx : IsWalled x) (hy : IsWalled y) (hf : y.family = x.family) :
    (wallFamily hy).family = (wallFamily hx).family := by
  obtain ⟨fam, str⟩ := y
  change fam = x.family at hf
  subst hf
  rfl

variable [AddCommGroup L] [Module ℝ L] [ContinuousSMul ℝ L] [ContinuousAdd L]
  [TietzeExtension.{0} L]

/-- **Frames and labels of the wall lifted.** A homotopy of mixings near the identity of the frame
of the wall, starting at it, and a change of the labels of the wall are made by a deformation
through families with a wall, fixing the parameters of a closed set over which nothing changes. -/
theorem exists_liftedValues (hx : IsWalled x)
    (A : C((wallFamily hx).family.total × I, CoordEnd n)) (hA : ∀ z, ‖A z - 1‖ ≤ 1 / 2)
    (hA0 : ∀ p, A (p, 0) = 1) (c : C((wallFamily hx).family.total, L))
    {S : Set (TopologicalSimplex b.len)} (hS : IsClosed S)
    (hAS : ∀ p r, p.1.2 ∈ S → A (p, r) = 1) (hcS : ∀ p, p.1.2 ∈ S → c p = 0) :
    ∃ (y : StructuredFamily (fieldStructure (labelType (n + 2) L)) m k b) (hy : IsWalled y)
      (G : Deformation x y) (hf : (wallFamily hy).family = (wallFamily hx).family),
      y.family = x.family ∧ G.FixesOver S ∧
      (∀ p (hp : p ∈ (wallFamily hy).family.total), value (wallFamily hy) ⟨p, hp⟩ =
        (mixFrame (value (wallFamily hx) ⟨p, hf ▸ hp⟩).1 (A (⟨p, hf ▸ hp⟩, 1)),
          (value (wallFamily hx) ⟨p, hf ▸ hp⟩).2 + c ⟨p, hf ▸ hp⟩)) ∧
      ∀ s r, ∃ h : IsWalled (G.member s r),
        (wallFamily h).family = (atParam (wallFamily hx) s).family ∧
          ∀ p (hp : p ∈ (wallFamily h).family.total),
            ∃ hp' : (p.1, s) ∈ (wallFamily hx).family.total, value (wallFamily h) ⟨p, hp⟩ =
              (mixFrame (value (wallFamily hx) ⟨_, hp'⟩).1 (A (⟨_, hp'⟩, r)),
                (value (wallFamily hx) ⟨_, hp'⟩).2 + (r : ℝ) • c ⟨_, hp'⟩) := by
  let := TopologicalSpace.metrizableSpaceMetric x.family.total
  let Z : Set x.family.total := Set.ofPred fun p ↦ p.1.1.1 0 = 0
  let pl : Z → (wallFamily hx).family.total := fun p ↦
    ⟨(wallPlace (n + 1) p.1.1.1, p.1.1.2), by
      change _ ∈ (wallBordism hx).total
      rw [total_wallBordism]
      change (wallLift (n + 1) (wallPlace (n + 1) p.1.1.1), p.1.1.2) ∈ x.family.total
      rw [wallLift_wallPlace p.2]
      exact p.1.2⟩
  have hpl : Continuous pl := (((wallPlace (n + 1)).continuous.comp
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
  have hwall : IsClosed Z :=
    isClosed_eq (by fun_prop) continuous_const
  have hover : IsClosed (Set.ofPred fun p : x.family.total ↦ p.1.2 ∈ S) :=
    hS.preimage (continuous_snd.comp continuous_subtype_val)
  obtain ⟨E, hEA, hE0⟩ := exists_extension_zero (X := x.family.total × I) (V := CoordEnd n)
    (A := Prod.fst ⁻¹' Z) (B := Set.ofPred fun z ↦ z.2 = 0 ∨ z.1.1.2 ∈ S)
    (hwall.preimage continuous_fst)
    ((isClosed_singleton.preimage continuous_snd).union (hover.preimage continuous_fst))
    ⟨fun z ↦ A (pl ⟨z.1.1, z.2⟩, z.1.2) - 1, by fun_prop⟩ (by
      rintro ⟨⟨p, r⟩, hz⟩ (h | h)
      · obtain rfl : r = 0 := h
        simp [hA0]
      · simp [hAS (pl ⟨p, hz⟩) r h])
  obtain ⟨C, hC, hCA, hC0⟩ : ∃ C : C(x.family.total, L), Continuous C ∧
      (∀ p : Z, C p = c (pl p)) ∧
        ∀ p : x.family.total, p.1.2 ∈ S → C p = 0 := by
    obtain ⟨C, h₁, h₂⟩ := exists_extension_zero hwall hover (⟨c ∘ pl, c.continuous.comp hpl⟩)
      fun p h ↦ hcS (pl p) h
    exact ⟨C, C.continuous, h₁, h₂⟩
  obtain ⟨clamp, hclamp, hclamp_le, hclamp_self⟩ :=
    exists_clamp (P := CoordEnd n) one_half_pos
  let M : x.family.total × I → CoordEnd n := fun z ↦ 1 + clamp (E z)
  have hM : ∀ z, Function.Injective (M z) := fun z ↦
    injective_of_norm_sub_one_le le_rfl (by simpa [M] using hclamp_le (E z))
  have hM1 : ∀ z, E z = 0 → M z = 1 := fun z hz ↦ by
    simp [M, hz, hclamp_self 0 (by simp)]
  have hMA : ∀ (p : x.family.total) r (h0 : p.1.1.1 0 = 0), M (p, r) = A (pl ⟨p, h0⟩, r) :=
    fun p r h0 ↦ by
      have he : E (p, r) = A (pl ⟨p, h0⟩, r) - 1 := hEA ⟨(p, r), h0⟩
      simp [M, he, hclamp_self _ (hA (pl ⟨p, h0⟩, r))]
  let vf : x.family.total → (Fin (n + 2) → Ambient (n + 2)) := fun p ↦ (value x p).1
  have hval : Continuous fun p ↦ ((value x p) : (Fin (n + 2) → Ambient (n + 2)) × L) :=
    (x.str : TangentField (labelType (n + 2) L) x.family.total).continuous_value
  let w : C(x.family.total × I, (labelType (n + 2) L).Value) :=
    ⟨fun z ↦ ((mixKeepLast (value x z.1).1 (M z), (value x z.1).2 + (z.2 : ℝ) • C z.1) :
      (Fin (n + 2) → Ambient (n + 2)) × L), by
      have hMc : Continuous M := continuous_const.add (hclamp.comp E.continuous)
      have hv : ∀ i, Continuous fun z : x.family.total × I ↦ (value x z.1).1 i := fun i ↦
        (continuous_apply i).comp ((continuous_fst.comp hval).comp continuous_fst)
      refine (continuous_pi fun i ↦ ?_).prodMk (((continuous_snd.comp hval).comp continuous_fst).add
        ((continuous_subtype_val.comp continuous_snd).smul (hC.comp continuous_fst)))
      induction i using Fin.lastCases with
      | last => simpa only [mixKeepLast_last] using hv _
      | cast i =>
        simp only [mixKeepLast, Fin.snoc_castSucc, mixFrame]
        exact continuous_finsetSum _ fun j _ ↦
          ((continuous_apply j).comp (hMc.clm_apply continuous_const)).smul (hv _)⟩
  have hw : ∀ p r, (labelType (n + 2) L).IsAdmissible (verticalTangent x.family.total p.1)
      (w (p, r)) := fun p r ↦ by
    obtain ⟨h₁, h₂⟩ := (x.str : TangentField (labelType (n + 2) L) x.family.total).isAdmissible p
    exact isAdmissible_mixKeepLast h₁ h₂ (hM _)
  obtain ⟨y, G, hfy, hvy, hfamG⟩ := CobordismLow.Tower.exists_valueDeformation w hw fun p ↦ by
    change (mixKeepLast (value x p).1 (M (p, 0)), (value x p).2 + (0 : ℝ) • C p) = value x p
    rw [hM1 _ (hE0 _ (.inl rfl)), mixKeepLast_one, zero_smul, add_zero]
    rfl
  have hy : IsWalled y := hx.of_family_eq hfy fun p hp _ ↦ by
    rw [show value y ⟨p, hp⟩ = w (⟨p, hfy ▸ hp⟩, 1) from hvy p hp]
    exact mixKeepLast_last _ _
  -- the values on the wall
  have hon : ∀ (q : Point (n + 1) b.len) (hq : q ∈ (wallFamily hx).family.total) (r : I),
      ((wallFrame (w (wallPoint hx ⟨q, hq⟩, r)).1, (w (wallPoint hx ⟨q, hq⟩, r)).2) :
        (Fin (n + 1) → Ambient (n + 1)) × L) =
        (mixFrame (value (wallFamily hx) ⟨q, hq⟩).1 (A (⟨q, hq⟩, r)),
          (value (wallFamily hx) ⟨q, hq⟩).2 + (r : ℝ) • c ⟨q, hq⟩) := fun q hq r ↦ by
    have h0 := wallPoint_fst_zero hx ⟨q, hq⟩
    have e : pl ⟨wallPoint hx ⟨q, hq⟩, h0⟩ = ⟨q, hq⟩ :=
      Subtype.ext (Prod.ext (wallPlace_wallLift q.1) rfl)
    change (wallFrame (mixKeepLast _ _), _) = _
    rw [wallFrame_mixKeepLast, hMA _ r h0, e]
    refine Prod.ext rfl ?_
    change _ + (r : ℝ) • C _ = _
    rw [hCA ⟨_, h0⟩, e]
    rfl
  have hwfam := family_wallFamily_eq hx hy hfy
  refine ⟨y, hy, G, hwfam, hfy, fun s hs Q hQ t ht r ↦ ?_, fun p hp ↦ ?_, fun s r ↦ ?_⟩
  · obtain rfl : t = s := ht
    obtain ⟨h, hv⟩ := hfamG (ContinuousMap.const (TopologicalSimplex 0) t) (ContinuousMap.const _ r)
    rw [show G.member t r = atParam x t from
      StructuredFamily.eq_of_value_eq h fun p hp hp' ↦ (hv p hp).trans (by
        change (mixKeepLast _ (M (_, r)), _ + (r : ℝ) • C _) = _
        rw [hM1 _ (hE0 _ (.inr hs)), mixKeepLast_one, hC0 _ hs, smul_zero, add_zero]
        rfl)]
    exact hQ
  · have hp' : p ∈ (wallFamily hx).family.total := hwfam ▸ hp
    have h := hon p hp' 1
    rw [show ((1 : I) : ℝ) = 1 from rfl, one_smul] at h
    exact (congrArg (fun v : (Fin (n + 2) → Ambient (n + 2)) × L ↦ (wallFrame v.1, v.2))
      (hvy _ (wallPoint hy ⟨p, hp⟩).2)).trans h
  · obtain ⟨hfm, hvm⟩ := hfamG (ContinuousMap.const (TopologicalSimplex 0) s)
      (ContinuousMap.const _ r)
    have hwm : IsWalled (G.member s r) :=
      (hx.pullField (ContinuousMap.const (TopologicalSimplex 0) s)).of_family_eq hfm fun p hp _ ↦ by
        rw [show value (G.member s r) ⟨p, hp⟩ = w _ from hvm p hp]
        exact mixKeepLast_last _ _
    have hfw : (wallFamily hwm).family = (atParam (wallFamily hx) s).family :=
      family_wallFamily_eq (hx.pullField (ContinuousMap.const (TopologicalSimplex 0) s)) hwm hfm
    refine ⟨hwm, hfw, fun p hp ↦ ?_⟩
    have hpp : p ∈ (atParam (wallFamily hx) s).family.total := hfw ▸ hp
    have hp' : (p.1, s) ∈ (wallFamily hx).family.total :=
      (pullPoint (ContinuousMap.const _ s) (wallFamily hx).family ⟨p, hpp⟩).2
    refine ⟨hp', ?_⟩
    exact (congrArg (fun v : (Fin (n + 2) → Ambient (n + 2)) × L ↦ (wallFrame v.1, v.2))
      (hvm _ (wallPoint hwm ⟨p, hp⟩).2)).trans (hon _ hp' r)

end CobordismProgram.Wall
