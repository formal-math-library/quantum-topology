import Canon.Lemmas.CobordismProgram.StrictLifts.LocalLift
import Canon.Lemmas.CobordismProgram.StructuredFamily
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Implicit

/-!
# Charts of families of submanifolds over an extended simplex

A smooth family of submanifolds over an extended simplex submerses onto it.  So near each point it
has coordinates to which all coordinates of the simplex but one belong, and its part over the faces
is a union of coordinate hyperplanes.

## Main results

* `HigherBord.IsSubmersiveOnAt.exists_chart`
-/

open Bundle Set

namespace HigherBord

variable {r k l n : ℕ}

/-- **Charts with the coordinates of the simplex.**  A set that submerses onto the extended simplex
near a point has coordinates that contain those of the simplex, except one. -/
theorem IsSubmersiveOnAt.exists_chart {N : Set (Ambient r k l)} {x : Ambient r k l}
    (h : IsSubmersiveOnAt n N (simplexProj r k l) (simplexDirection l) x) (j : Fin (l + 1)) :
    ∃ (m : ℕ) (W : Set (Ambient r k l)) (O : Set (Fin (l + m) → ℝ))
      (e : Ambient r k l → Fin (l + m) → ℝ) (p : (Fin (l + m) → ℝ) → Ambient r k l),
      IsOpen W ∧ x ∈ W ∧ IsOpen O ∧ ContinuousOn e W ∧ ContinuousOn p O ∧
        (∀ y ∈ N ∩ W, e y ∈ O ∧ p (e y) = y) ∧ (∀ z ∈ O, p z ∈ N) ∧
          (∀ y i, e y (Fin.castAdd m i) = y.2.2 (j.succAbove i)) ∧
            ∀ z ∈ O, ∀ i, (p z).2.2 (j.succAbove i) = z (Fin.castAdd m i) := by
  obtain ⟨hx, c, F, -, ⟨hF, hsurj, V, hV, hxV, hNV⟩, -, hT⟩ := h
  let q : Ambient r k l →L[ℝ] (Fin l → ℝ) := ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj (j.succAbove i) ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
      ContinuousLinearMap.snd ℝ _ _
  have hf : HasStrictFDerivAt (fun y ↦ (F y, q y)) ((fderiv ℝ F x).prod q) x :=
    (hF.contDiffAt.hasStrictFDerivAt (by simp)).prodMk q.hasStrictFDerivAt
  have hr : ((fderiv ℝ F x).prod q).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun ⟨w, u⟩ ↦ ?_
    obtain ⟨a, ha⟩ := hsurj w
    obtain ⟨b, hb, hb'⟩ := hT (j.insertNth (-∑ i, (u - q a) i) (u - q a)) (by
      rw [mem_simplexDirection, Fin.sum_insertNth]
      exact neg_add_cancel _)
    refine ⟨a + b, Prod.ext ?_ (funext fun i ↦ ?_)⟩
    · simp [ha, hb]
    · have hi : b.2.2 (j.succAbove i) = u i - q a i :=
        (congrFun hb' _).trans (Fin.insertNth_apply_succAbove ..)
      change a.2.2 (j.succAbove i) + b.2.2 (j.succAbove i) = u i
      rw [hi]
      exact add_sub_cancel _ _
  let φ := hf.implicitToOpenPartialHomeomorph _ _ hr
  let A := (Module.finBasis ℝ ((fderiv ℝ F x).prod q).ker).equivFunL
  let P (z : Fin (l + _) → ℝ) : ((Fin c → ℝ) × (Fin l → ℝ)) × ((fderiv ℝ F x).prod q).ker :=
    ((0, fun i ↦ z (Fin.castAdd _ i)), A.symm fun i ↦ z (Fin.natAdd _ i))
  have hP : Continuous P := by fun_prop
  refine ⟨_, φ.source ∩ V, P ⁻¹' (φ.target ∩ φ.symm ⁻¹' V),
    fun y ↦ Fin.append (q y) (A (φ y).2), fun z ↦ φ.symm (P z), φ.open_source.inter hV,
    ⟨hf.mem_implicitToOpenPartialHomeomorph_source hr, hxV⟩,
    (φ.isOpen_inter_preimage_symm hV).preimage hP, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Fin.appendHomeomorph l _).continuous.comp_continuousOn (q.continuous.continuousOn.prodMk
      (A.continuous.comp_continuousOn (continuous_snd.comp_continuousOn
        (φ.continuousOn.mono inter_subset_left))))
  · exact φ.continuousOn_symm.comp hP.continuousOn fun z hz ↦ hz.1
  · rintro y ⟨hyN, hy, hyV⟩
    have hy0 : F y = 0 := (hNV.subset ⟨hyN, hyV⟩).1
    have e : P (Fin.append (q y) (A (φ y).2)) = φ y := by
      refine Prod.ext (Prod.ext hy0.symm (funext fun i ↦ Fin.append_left ..)) ?_
      simp only [P, Fin.append_right]
      exact A.symm_apply_apply _
    have e' : φ.symm (P (Fin.append (q y) (A (φ y).2))) = y := by rw [e, φ.left_inv hy]
    refine ⟨⟨?_, ?_⟩, e'⟩
    · rw [e]
      exact φ.map_source hy
    · rw [mem_preimage, e']
      exact hyV
  · intro z hz
    have := congrArg (fun w ↦ w.1.1) (φ.right_inv hz.1)
    exact (hNV.superset ⟨this, hz.2⟩).1
  · exact fun y i ↦ Fin.append_left ..
  · intro z hz i
    exact congrArg (fun w ↦ w.1.2 i) (φ.right_inv hz.1)

end HigherBord

namespace CobordismProgram

open BaseChange HigherBord

namespace StrictLifts

/-- Extension of vectors by zero is continuous. -/
theorem continuous_extendZero (r : ℕ) : Continuous (extendZero r) :=
  continuous_pi fun i ↦ by
    by_cases h : i < r
    · simp only [extendZero, h, dif_pos]
      fun_prop
    · simp only [extendZero, h, dif_neg, not_false_eq_true, continuous_const]

variable {k l d : ℕ} {X F : Type} {E : X → Type}

/-- The space of the points of the submanifolds of a structured family. -/
abbrev Points (G : Set (GraphInf F E k l)) : Type :=
  ((fun z ↦ z.1.1) '' G : Set (TotalInf k l))

/-- The points over the faces of the simplex of parameters. -/
def overFaces (G : Set (GraphInf F E k l)) : Set (Points G) :=
  {y | ∃ i, y.1.2.2.1 i = 0}

end StrictLifts

variable {k l d : ℕ} {X F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {Ω : Set ((Fin k → ℝ) × ExtSimplex l)}
  {G : Set (GraphInf F E k l)}

open StrictLifts

namespace IsStructuredFamily

/-- Near each parameter the points under a structured family form one family in some `ℝ^r × ℝ^k`,
which their first `r` coordinates give. -/
theorem exists_points (hG : IsStructuredFamily F E d Ω G) (s : ExtSimplex l) :
    ∃ U : Set (ExtSimplex l), IsOpen U ∧ s ∈ U ∧
      ∃ (r : ℕ) (M : Set (Total r k l)) (f : verticalBundle M → TotalSpace F E),
        IsFamily d (Ω ∩ Prod.snd ⁻¹' U) M ∧ IsBundleMap F M f ∧
          bundleGraph f = G ∩ {z | z.1.1.2.2 ∈ U} ∧
            (∀ x ∈ M, x.toInf ∈ (fun z ↦ z.1.1) '' G) ∧ ∀ y ∈ (fun z ↦ z.1.1) '' G, y.2.2 ∈ U →
              ((fun i ↦ y.1 i, y.2) : Total r k l) ∈ M ∧
                Total.toInf ((fun i ↦ y.1 i, y.2) : Total r k l) = y := by
  obtain ⟨U, hU, hs, r, M, f, hM, hf, hfG⟩ := hG s
  refine ⟨U, hU, hs, r, M, f, hM, hf, hfG, fun x hx ↦
    ⟨_, (hfG.subset ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩).1, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ hzU
  obtain ⟨q, rfl⟩ := hfG.superset ⟨hz, hzU⟩
  have e : ((fun i ↦ q.1.1.toInf.1 i, q.1.1.toInf.2) : Total r k l) = q.1.1 :=
    Prod.ext (funext fun i ↦ by simp [Total.toInf, extendZero]) rfl
  exact ⟨e.symm ▸ q.2.1, congrArg Total.toInf e⟩

/-- **The faces of a structured family are walls.**  Near each point a smooth family over an
extended simplex is an open set of a euclidean space, with its part over the faces in coordinate
hyperplanes. -/
theorem hasWalls (hG : IsStructuredFamily F E d Ω G) : HasWalls (overFaces G) := fun x ↦ by
  classical
  obtain ⟨U, hU, hs, r, M, f, hM, -, -, hMG, hGM⟩ := hG.exists_points x.1.2.2
  obtain ⟨j, hj⟩ : ∃ j, x.1.2.2.1 j ≠ 0 := by
    by_contra! h
    exact zero_ne_one ((Finset.sum_eq_zero fun i _ ↦ h i).symm.trans x.1.2.2.2)
  obtain ⟨m, W, O, e, p, hW, hxW, hO, he, hp, hNW, hpO, hei, hpi⟩ :=
    (hM.submersion _ (hGM x.1 x.2 hs).1).exists_chart j
  choose q hqM hq using hpO
  let τ (y : Points G) : Ambient r k l := (fun i ↦ y.1.1 i, y.1.2.1, y.1.2.2.1)
  have hτ : Continuous τ := by fun_prop
  refine ⟨l + m, range (Fin.castAdd m), {y | y.1.2.2 ∈ U ∧ y.1.2.2.1 j ≠ 0} ∩ τ ⁻¹' W, O, e ∘ τ,
    fun z ↦ if hz : z ∈ O then ⟨(q z hz).toInf, hMG _ (hqM z hz)⟩ else x, ?_, ⟨⟨hs, hj⟩, hxW⟩, hO,
    he.comp hτ.continuousOn fun y hy ↦ hy.2, ?_, ?_, ?_⟩
  · exact ((hU.preimage (by fun_prop)).inter (isOpen_ne_fun ((continuous_apply j).comp
      (continuous_subtype_val.comp (by fun_prop))) continuous_const)).inter (hW.preimage hτ)
  · have hi : Topology.IsInducing fun y : Points G ↦ (y.1.1, y.1.2.1, y.1.2.2.1) :=
      (Topology.IsInducing.id.prodMap (Topology.IsInducing.id.prodMap .subtypeVal)).comp
        .subtypeVal
    have hr : Continuous fun y : Ambient r k l ↦ (extendZero r y.1, y.2) :=
      ((continuous_extendZero r).comp continuous_fst).prodMk continuous_snd
    refine hi.continuousOn_iff.2 ((hr.comp_continuousOn hp).congr fun z hz ↦ ?_)
    simp only [Function.comp_apply, dif_pos hz, ← hq z hz]
    rfl
  · rintro y ⟨⟨hyU, hyj⟩, hyW⟩
    obtain ⟨hyM, hy⟩ := hGM y.1 y.2 hyU
    obtain ⟨hyO, hpy⟩ := hNW (τ y) ⟨⟨_, hyM, rfl⟩, hyW⟩
    refine ⟨hyO, ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · have e : (q _ hyO).toAmbient = Total.toAmbient (fun i ↦ y.1.1 i, y.1.2) :=
        (hq _ hyO).trans hpy
      exact (dif_pos hyO).trans (Subtype.ext
        ((congrArg Total.toInf (Total.toAmbient_injective e)).trans hy))
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq (x := i) (y := j) (by rintro rfl; exact hyj hi)
      exact ⟨_, ⟨i', rfl⟩, (hei _ _).trans hi⟩
  · rintro z hz ⟨_, ⟨i, rfl⟩, hi⟩
    refine ⟨j.succAbove i, ?_⟩
    simp only [dif_pos hz]
    exact (congrFun (congrArg (fun y : Ambient r k l ↦ y.2.2) (hq z hz)) _).trans
      ((hpi z hz i).trans hi)

end IsStructuredFamily

end CobordismProgram
