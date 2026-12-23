/-
The outgoing end of a handle of index one and the open tube around its belt.
-/
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.BordismPresentation.Generation.Handle.Belt
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold3.BicollarProper
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Isometry

/-!
# The tube of a handle of index one

For a handle of index one given by its two pieces, the outgoing end consists of the top of the
cylinder outside the open feet and of the side of the solid cylinder, by invariance of domain.
The side, continued by the punctured planes of the feet, is an open tube in the outgoing surface.

## Main definitions

* `BordismPresentation.Handle.IsHandlePieces W d e h`: the cylinder `e` and the solid cylinder
  `h` of a handle of index one with feet `d`.

## Main results

* `BordismPresentation.Handle.IsHandlePieces.mem_range_outEnd_iff`: the side is outgoing.
* `BordismPresentation.Handle.IsHandlePieces.exists_openTube`: the open tube.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Module BordismB
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Handle

/-- The end of the segment with label `i`. -/
def endPoint (i : Bool) : I :=
  if i then 1 else 0

@[simp] theorem endPoint_false : endPoint false = 0 := rfl

@[simp] theorem endPoint_true : endPoint true = 1 := rfl

/-- An end of the segment is labelled. -/
theorem eq_endPoint {t : I} (h : t = 0 ∨ t = 1) : ∃ i, t = endPoint i :=
  h.elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩

/-- The labels of the two ends are distinct. -/
theorem endPoint_injective : Injective endPoint := by
  intro i j h
  cases i <;> cases j <;> simp_all

/-- The inclusion of the outgoing end is injective. -/
theorem injective_outEnd {L M : ClosedOrientedManifold 2} (W : BordismB L M) :
    Injective W.outEnd :=
  fun _ _ e' => congrArg Prod.snd (W.injective_outCollar e')

/-- An embedding of the open annulus in a surface is open, by invariance of domain. -/
theorem isOpenMap_of_circle_prod_real
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    {f : Circle × ℝ → X} (hf : Continuous f) (hi : Injective f) : IsOpenMap f := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨θ, u⟩, hp, rfl⟩
  set a := Complex.arg (θ : ℂ)
  have ha : Circle.exp a = θ := Circle.exp_arg θ
  let φ := chartAt (EuclideanSpace ℝ (Fin 2)) (f (θ, u))
  let g : ℝ × ℝ → X := fun q => f (Circle.exp q.1, q.2)
  have hgc : Continuous g := hf.comp (Circle.exp.continuous.prodMap continuous_id)
  let s : Set (ℝ × ℝ) := (Ioo (a - Real.pi) (a + Real.pi) ×ˢ univ) ∩
    (Prod.map Circle.exp id ⁻¹' U) ∩ g ⁻¹' φ.source
  have hs : IsOpen s := ((isOpen_Ioo.prod isOpen_univ).inter
    (hU.preimage (Circle.exp.continuous.prodMap continuous_id))).inter
      (φ.open_source.preimage hgc)
  have hgi : InjOn g s := fun q hq q' hq' he => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hi he)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e₁
    have h1 := hq.1.1.1
    have h2 := hq'.1.1.1
    simp only [mem_Ioo] at h1 h2
    have hm0 : m = 0 := by
      have hlt : |(m : ℝ)| < 1 := abs_lt.2 ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    exact Prod.ext (by simp [hm, hm0]) e₂
  have ho := Brouwer.isOpen_image_of_injOn_of_finrank_eq (f := φ ∘ g) (by simp) hs
    (φ.continuousOn.comp hgc.continuousOn fun q hq => hq.2)
    (φ.injOn.comp hgi fun q hq => hq.2)
  have hga : g (a, u) = f (θ, u) := by simp [g, ha]
  have hpa : (a, u) ∈ s := ⟨⟨⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    mem_univ _⟩, show Prod.map Circle.exp id (a, u) ∈ U by simp [ha, hp]⟩,
    show g (a, u) ∈ φ.source from hga.symm ▸ mem_chart_source _ _⟩
  refine Filter.mem_of_superset ((φ.isOpen_inter_preimage ho).mem_nhds
    ⟨mem_chart_source _ _, show f (θ, u) ∈ φ ⁻¹' (φ ∘ g '' s) from ⟨(a, u), hpa, by simp [hga]⟩⟩) ?_
  rintro y ⟨hy, q, hq, he⟩
  exact ⟨(Circle.exp q.1, q.2), hq.1.2, φ.injOn hq.2 hy he⟩

variable {L M : ClosedOrientedManifold 2}

/-- The two pieces of a handle of index one: a cylinder on the incoming end and a solid cylinder
attached to its top along the unit discs of the two planes. -/
structure IsHandlePieces (W : BordismB L M) (d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier)
    (e : L.carrier × I → W.carrier)
    (h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier) : Prop where
  /-- The feet. -/
  disc : IsDiscPair d
  /-- The cylinder. -/
  cylinder : IsEndCylinder W e
  /-- The solid cylinder is continuous. -/
  continuous : Continuous h
  /-- The solid cylinder is embedded. -/
  injective : Injective h
  /-- The pieces fill the bordism. -/
  cover : range e ∪ range h = univ
  /-- The solid cylinder stands on the feet. -/
  apply_end : ∀ i z, h (endPoint i, z) = e (d i z, 1)
  /-- The pieces meet in the feet alone. -/
  meet : ∀ q, h q ∈ range e → q.1 = 0 ∨ q.1 = 1

variable {W : BordismB L M} {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}
  {e : L.carrier × I → W.carrier}
  {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}

/-- A handle with a belt is made of two pieces with the belt half way round. -/
theorem HasBelt.exists_pieces {c : Set M.carrier} (hW : HasBelt W c) :
    ∃ d e h, IsHandlePieces W d e h ∧
      W.outEnd '' c = h '' {q | (q.1 : ℝ) = 1 / 2 ∧ ‖(q.2 : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
  obtain ⟨d, e, h, hd, he, hh, hhi, hu, h0, h1, hm, hc⟩ := hW
  exact ⟨d, e, h, ⟨hd, he, hh, hhi, hu, fun i z => by cases i <;> simp [h0, h1], hm⟩, hc⟩

/-- A point of a cylinder on the incoming end strictly between bottom and top is interior. -/
theorem IsEndCylinder.isInteriorPoint (hc : IsEndCylinder W e) {x : L.carrier} {s : I}
    (h0 : s ≠ 0) (h1 : s ≠ 1) : (𝓡∂ 3).IsInteriorPoint (e (x, s)) := by
  let φ := chartAt (EuclideanSpace ℝ (Fin 2)) x
  let f : (EuclideanSpace ℝ (Fin 2)) × ℝ → W.carrier := fun p =>
      e (φ.symm p.1, projIcc 0 1 zero_le_one p.2)
  have hf : ContinuousOn f (φ.target ×ˢ Ioo 0 1) :=
    hc.continuous.comp_continuousOn ((φ.continuousOn_symm.comp continuousOn_fst
      fun p hp => hp.1).prodMk (continuous_projIcc.comp continuous_snd).continuousOn)
  have hfi : InjOn f (φ.target ×ˢ Ioo 0 1) := fun p hp p' hp' he => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hc.injective he)
    refine Prod.ext (φ.symm.injOn hp.1 hp'.1 e₁) ?_
    have := congrArg Subtype.val e₂
    rwa [projIcc_of_mem _ (Ioo_subset_Icc_self hp.2),
      projIcc_of_mem _ (Ioo_subset_Icc_self hp'.2)] at this
  have hp : (φ x, (s : ℝ)) ∈ φ.target ×ˢ Ioo (0 : ℝ) 1 :=
    ⟨φ.map_source (mem_chart_source _ x),
      lt_of_le_of_ne s.2.1 fun e' => h0 (Subtype.ext e'.symm),
      lt_of_le_of_ne s.2.2 fun e' => h1 (Subtype.ext e')⟩
  have := Brouwer.isInteriorPoint_of_continuousOn_injOn (𝓡∂ 3) (by simp)
    (φ.open_target.prod isOpen_Ioo) hf hfi hp
  simpa [f, φ, φ.left_inv (mem_chart_source _ x)] using this

namespace IsHandlePieces

variable (H : IsHandlePieces W d e h)
include H

/-- The solid cylinder run backwards. -/
theorem swap : IsHandlePieces W (fun i => d (!i)) e fun q => h (σ q.1, q.2) := by
  refine ⟨H.disc.swap, H.cylinder, H.continuous.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd),
    fun p q hpq => ?_, ?_, fun i z => ?_, fun q hq => ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (H.injective hpq)
    exact Prod.ext (unitInterval.symm_bijective.injective h₁) h₂
  · rw [← H.cover]
    congr 1
    exact (unitInterval.symm_bijective.surjective.prodMap surjective_id).range_comp h
  · have : σ (endPoint i) = endPoint (!i) := by cases i <;> simp
    rw [this, H.apply_end]
  · rcases H.meet _ hq with e' | e'
    · exact .inr (by simpa using congrArg σ e')
    · exact .inl (by simpa using congrArg σ e')

/-- A point of the cylinder which lies in the solid cylinder is a point of a foot at the top. -/
theorem exists_foot {p : L.carrier × I} {q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hpq : e p = h q) :
    ∃ i, q.1 = endPoint i ∧ p = (d i q.2, 1) := by
  obtain ⟨i, hi⟩ := eq_endPoint (H.meet q ⟨p, hpq⟩)
  refine ⟨i, hi, H.cylinder.injective (hpq.trans ?_)⟩
  rw [show q = (endPoint i, q.2) from Prod.ext hi rfl, H.apply_end]

/-- The solid cylinder meets the incoming end nowhere. -/
theorem ne_inEnd (q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (x : L.carrier) : h q ≠ W.inEnd x := fun he => by
  rw [← H.cylinder.apply_zero] at he
  obtain ⟨i, -, hi⟩ := H.exists_foot he.symm
  exact zero_ne_one (congrArg Prod.snd hi)

/-- A point of the cylinder inside the bordism: strictly between bottom and top. -/
theorem isInteriorPoint_cylinder {x : L.carrier} {s : I} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    (𝓡∂ 3).IsInteriorPoint (e (x, s)) :=
  H.cylinder.isInteriorPoint h0 h1

/-- A point over the open disc of the end `0` lies inside the bordism. -/
theorem isInteriorPoint_end_false {z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hz : ‖(z : EuclideanSpace ℝ (Fin 2))‖ < 1) :
    (𝓡∂ 3).IsInteriorPoint (h (0, z)) := by
  let hext : ℝ × EuclideanSpace ℝ (Fin 2) → W.carrier := Function.extend
    (fun q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        ((q.1 : ℝ), (q.2 : EuclideanSpace ℝ (Fin 2)))) h fun _ => h (0, z)
  have hval : ∀ q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      hext ((q.1 : ℝ), (q.2 : EuclideanSpace ℝ (Fin 2))) = h q :=
    fun q => Injective.extend_apply (f := fun q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      ((q.1 : ℝ), (q.2 : EuclideanSpace ℝ (Fin 2)))) (fun a b e' => Prod.ext
      (Subtype.ext (Prod.ext_iff.1 e').1) (Subtype.ext (Prod.ext_iff.1 e').2)) _ _ q
  have hextc : ContinuousOn hext (Icc 0 1 ×ˢ closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (H.continuous.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
      fun q => q.2.1).prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk
        fun q => q.2.2))).congr fun q => (hval (⟨_, q.2.1⟩, ⟨_, q.2.2⟩)).symm
  let f : ℝ × EuclideanSpace ℝ (Fin 2) → W.carrier := fun p =>
    if p.1 ≤ 0 then e (d false p.2, projIcc 0 1 zero_le_one (1 + p.1)) else hext p
  let U : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := Ioo (-1) 1 ×ˢ ball 0 1
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_ball
  have hlow : ∀ p ∈ U, p.1 ≤ 0 →
      ∃ s : I, f p = e (d false p.2, s) ∧ (s : ℝ) = 1 + p.1 ∧ s ≠ 0 := fun p hp hle =>
    ⟨⟨1 + p.1, by linarith [hp.1.1], by linarith⟩, by
      simp only [f, if_pos hle, projIcc_of_mem _
        (show 1 + p.1 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hp.1.1], by linarith⟩)], rfl,
      fun e' => by have h := congrArg Subtype.val e'; simp at h; linarith [hp.1.1]⟩
  have hup : ∀ p ∈ U, 0 < p.1 → ∃ q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f p = h q ∧ (q.1 : ℝ) = p.1 ∧ (q.2 : EuclideanSpace ℝ (Fin 2)) = p.2 := fun p hp hlt =>
    ⟨(⟨p.1, hlt.le, hp.1.2.le⟩, ⟨p.2, ball_subset_closedBall hp.2⟩),
      (if_neg (not_le.2 hlt)).trans (hval (⟨p.1, hlt.le, hp.1.2.le⟩,
        ⟨p.2, ball_subset_closedBall hp.2⟩)), rfl, rfl⟩
  have hfc : ContinuousOn f U := by
    refine ContinuousOn.if (fun p hp => ?_) ?_ (hextc.mono fun p hp => ?_)
    · obtain h0 : p.1 = 0 := frontier_le_subset_eq continuous_fst continuous_const hp.2
      have h' := hval (endPoint false, ⟨p.2, ball_subset_closedBall hp.1.2⟩)
      rw [H.apply_end] at h'
      simp only [endPoint_false, Icc.coe_zero] at h'
      rw [show p = (0, p.2) from Prod.ext h0 rfl, h']
      simp
    · exact (H.cylinder.continuous.comp
        (((H.disc.isLocalDiffeomorph false).contMDiff.continuous.comp continuous_snd).prodMk
          (continuous_projIcc.comp (continuous_const.add continuous_fst)))).continuousOn
    · have hcl : closure {a : ℝ × EuclideanSpace ℝ (Fin 2) | ¬a.1 ≤ 0} ⊆ {a | 0 ≤ a.1} :=
        closure_minimal (fun x hx => le_of_lt (not_le.1 hx))
          (isClosed_le continuous_const continuous_fst)
      exact ⟨⟨hcl hp.2, hp.1.1.2.le⟩, ball_subset_closedBall hp.1.2⟩
  have hsep : ∀ p ∈ U, ∀ p' ∈ U, p.1 ≤ 0 → 0 < p'.1 → f p ≠ f p' := fun p hp p' hp' hle hlt he => by
    obtain ⟨s, hs, -⟩ := hlow p hp hle
    obtain ⟨q, hq, hq1, -⟩ := hup p' hp' hlt
    obtain ⟨i, hi, -⟩ := H.exists_foot (hs.symm.trans (he.trans hq))
    cases i
    · rw [hi, endPoint_false, Icc.coe_zero] at hq1; linarith
    · rw [hi, endPoint_true, Icc.coe_one] at hq1; linarith [hp'.1.2]
  have hfi : InjOn f U := by
    intro p hp p' hp' he
    rcases le_or_gt p.1 0 with h₁ | h₁ <;> rcases le_or_gt p'.1 0 with h₂ | h₂
    · obtain ⟨s, hs, hs1, -⟩ := hlow p hp h₁
      obtain ⟨s', hs', hs1', -⟩ := hlow p' hp' h₂
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (H.cylinder.injective (hs.symm.trans (he.trans hs')))
      refine Prod.ext ?_ (Prod.ext_iff.1 (@H.disc.injective (false, p.2) (false, p'.2) e₁)).2
      have := congrArg Subtype.val e₂
      linarith
    · exact absurd he (hsep p hp p' hp' h₁ h₂)
    · exact absurd he.symm (hsep p' hp' p hp h₂ h₁)
    · obtain ⟨q, hq, hq1, hq2⟩ := hup p hp h₁
      obtain ⟨q', hq', hq1', hq2'⟩ := hup p' hp' h₂
      obtain rfl := H.injective (hq.symm.trans (he.trans hq'))
      exact Prod.ext (hq1.symm.trans hq1') (hq2.symm.trans hq2')
  have hz' : ((0 : ℝ), (z : EuclideanSpace ℝ (Fin 2))) ∈ U :=
      ⟨⟨by norm_num, by norm_num⟩, mem_ball_zero_iff.2 hz⟩
  have := Brouwer.isInteriorPoint_of_continuousOn_injOn (𝓡∂ 3) (by simp) hU hfc hfi hz'
  have e0 : f ((0 : ℝ), (z : EuclideanSpace ℝ (Fin 2))) = h (0, z) := by
    rw [show h (0, z) = h (endPoint false, z) from rfl, H.apply_end]
    simp [f]
  rwa [e0] at this

/-- A point of the open solid cylinder lies inside the bordism. -/
theorem isInteriorPoint_open {t : I} {z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hz : ‖(z : EuclideanSpace ℝ (Fin 2))‖ < 1) :
    (𝓡∂ 3).IsInteriorPoint (h (t, z)) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact H.isInteriorPoint_end_false hz
  rcases eq_or_ne t 1 with rfl | ht1
  · simpa using H.swap.isInteriorPoint_end_false hz
  let f : ℝ × EuclideanSpace ℝ (Fin 2) → W.carrier := Function.extend
    (fun q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        ((q.1 : ℝ), (q.2 : EuclideanSpace ℝ (Fin 2)))) h fun _ => h (0, z)
  have hval : ∀ q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f ((q.1 : ℝ), (q.2 : EuclideanSpace ℝ (Fin 2))) = h q :=
    fun q => Injective.extend_apply (f := fun q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      ((q.1 : ℝ), (q.2 : EuclideanSpace ℝ (Fin 2)))) (fun a b e' => Prod.ext
      (Subtype.ext (Prod.ext_iff.1 e').1) (Subtype.ext (Prod.ext_iff.1 e').2)) _ _ q
  let U : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := Ioo 0 1 ×ˢ ball 0 1
  let j : U → I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun p =>
    (⟨p.1.1, Ioo_subset_Icc_self p.2.1⟩, ⟨p.1.2, ball_subset_closedBall p.2.2⟩)
  have hfc : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (H.continuous.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))).congr
        fun p : U => (hval (j p)).symm
  have hfi : InjOn f U := fun p hp p' hp' he => by
    rw [show p = (((j ⟨p, hp⟩).1 : ℝ), ((j ⟨p, hp⟩).2 : EuclideanSpace ℝ (Fin 2))) from rfl,
      show p' = (((j ⟨p', hp'⟩).1 : ℝ), ((j ⟨p', hp'⟩).2 : EuclideanSpace ℝ (Fin 2))) from rfl,
          hval, hval] at he
    have := Prod.ext_iff.1 (H.injective he)
    exact Prod.ext (congrArg Subtype.val this.1) (congrArg Subtype.val this.2)
  have hp : ((t : ℝ), (z : EuclideanSpace ℝ (Fin 2))) ∈ U :=
    ⟨⟨lt_of_le_of_ne t.2.1 fun e' => ht0 (Subtype.ext e'.symm),
      lt_of_le_of_ne t.2.2 fun e' => ht1 (Subtype.ext e')⟩, mem_ball_zero_iff.2 hz⟩
  have := Brouwer.isInteriorPoint_of_continuousOn_injOn (𝓡∂ 3) (by simp)
    (isOpen_Ioo.prod isOpen_ball) hfc hfi hp
  rwa [hval (t, z)] at this

omit H in
/-- Coordinates around an interior point which is near only one piece give, through that piece,
an injective map of space around it. -/
theorem exists_injOn_of_isInteriorPoint {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {g : A → W.carrier} (hg : Continuous g) (hgi : Injective g) {a : A} {K : Set W.carrier}
    (hK : IsClosed K) (hKg : Kᶜ ⊆ range g) (ha : g a ∉ K)
    (hint : (𝓡∂ 3).IsInteriorPoint (g a)) :
    ∃ (s : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → A),
      IsOpen s ∧ ContinuousOn u s ∧ InjOn u s ∧ ∃ p ∈ s, u p = a := by
  obtain ⟨φ, hφ⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 3) (g a)).1 hint
  let β := ((hg.isClosedEmbedding hgi).isEmbedding.toHomeomorph).symm
  classical
  let u : EuclideanSpace ℝ (Fin 3) → A := fun p =>
    if hp : φ.symm p ∈ range g then β ⟨φ.symm p, hp⟩ else a
  have hgu : ∀ p, φ.symm p ∈ range g → g (u p) = φ.symm p := fun p hp => by
    simp only [u, dif_pos hp]
    exact congrArg Subtype.val ((hg.isClosedEmbedding hgi).isEmbedding.toHomeomorph.apply_symm_apply
      ⟨φ.symm p, hp⟩)
  refine ⟨φ.target ∩ φ.symm ⁻¹' Kᶜ, u, φ.isOpen_inter_preimage_symm hK.isOpen_compl, ?_,
    fun p hp p' hp' he => φ.symm.injOn hp.1 hp'.1 ?_, φ (g a), ⟨φ.map_source hφ, ?_⟩, hgi ?_⟩
  · refine (hg.isClosedEmbedding hgi).isInducing.continuousOn_iff.2 ?_
    exact (φ.continuousOn_symm.mono inter_subset_left).congr fun p hp => hgu p (hKg hp.2)
  · rw [← hgu p (hKg hp.2), ← hgu p' (hKg hp'.2), he]
  · show φ.symm (φ (g a)) ∈ Kᶜ
    rw [φ.left_inv hφ]
    exact ha
  · rw [hgu _ (by rw [φ.left_inv hφ]; exact mem_range_self a), φ.left_inv hφ]

/-- The side of the solid cylinder over the open segment lies on the boundary. -/
theorem isBoundaryPoint_side {t : I} (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    {z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hz : ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1) : (𝓡∂ 3).IsBoundaryPoint (h (t, z)) := by
  rw [(𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint]
  intro hint
  obtain ⟨s, u, hs, huc, hui, p, hp, hpa⟩ := exists_injOn_of_isInteriorPoint H.continuous
    H.injective (isCompact_range H.cylinder.continuous).isClosed
    (compl_subset_iff_union.2 H.cover)
    (fun hr => by rcases H.meet _ hr with e' | e'; exacts [ht0 e', ht1 e']) hint
  let v : EuclideanSpace ℝ (Fin 3) → ℝ × EuclideanSpace ℝ (Fin 2) := fun p =>
      (((u p).1 : ℝ), ((u p).2 : EuclideanSpace ℝ (Fin 2)))
  have hvc : ContinuousOn v s :=
    (continuous_subtype_val.comp_continuousOn (continuous_fst.comp_continuousOn huc)).prodMk
      (continuous_subtype_val.comp_continuousOn (continuous_snd.comp_continuousOn huc))
  have hvi : InjOn v s := fun p hp p' hp' he => hui hp hp' <| Prod.ext
    (Subtype.ext (Prod.ext_iff.1 he).1) (Subtype.ext (Prod.ext_iff.1 he).2)
  have hmem := interior_maximal (s := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (by rintro _ ⟨p, -, rfl⟩; exact ⟨(u p).1.2, (u p).2.2⟩)
    (Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp) hs hvc hvi) (mem_image_of_mem v hp)
  rw [interior_prod_eq, interior_closedBall _ one_ne_zero] at hmem
  have := hmem.2
  simp [v, hpa, hz] at this

/-- The top of the cylinder outside the solid cylinder lies on the boundary. -/
theorem isBoundaryPoint_top {x : L.carrier} (hx : e (x, 1) ∉ range h) :
    (𝓡∂ 3).IsBoundaryPoint (e (x, 1)) := by
  rw [(𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint]
  intro hint
  obtain ⟨s, u, hs, huc, hui, p, hp, hpa⟩ := exists_injOn_of_isInteriorPoint
    H.cylinder.continuous H.cylinder.injective (isCompact_range H.continuous).isClosed
    (compl_subset_iff_union.2 (by rw [union_comm]; exact H.cover)) hx hint
  let φ := chartAt (EuclideanSpace ℝ (Fin 2)) x
  let s' := s ∩ u ⁻¹' (φ.source ×ˢ univ)
  have hs' : IsOpen s' := huc.isOpen_inter_preimage hs (φ.open_source.prod isOpen_univ)
  let v : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 2)) × ℝ := fun p =>
      (φ (u p).1, ((u p).2 : ℝ))
  have hvc : ContinuousOn v s' :=
    (φ.continuousOn.comp (continuous_fst.comp_continuousOn (huc.mono inter_subset_left))
      fun p hp => hp.2.1).prodMk (continuous_subtype_val.comp_continuousOn
        (continuous_snd.comp_continuousOn (huc.mono inter_subset_left)))
  have hvi : InjOn v s' := fun p hp p' hp' he => hui hp.1 hp'.1 <| Prod.ext
    (φ.injOn hp.2.1 hp'.2.1 (Prod.ext_iff.1 he).1) (Subtype.ext (Prod.ext_iff.1 he).2)
  have hps : p ∈ s' := ⟨hp, by rw [mem_preimage, hpa]; exact ⟨mem_chart_source _ x, mem_univ _⟩⟩
  have hmem := interior_maximal (s := (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Iic (1 : ℝ))
    (by rintro _ ⟨p, -, rfl⟩; exact ⟨mem_univ _, (u p).2.2.2⟩)
    (Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp) hs' hvc hvi) (mem_image_of_mem v hps)
  rw [interior_prod_eq, interior_Iic] at hmem
  have := hmem.2
  simp [v, hpa] at this

omit H in
/-- A boundary point off the incoming end is outgoing. -/
theorem mem_range_outEnd_of_isBoundaryPoint {w : W.carrier} (hw : (𝓡∂ 3).IsBoundaryPoint w)
    (hin : ∀ x, W.inEnd x ≠ w) : w ∈ range W.outEnd := by
  have hz : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = halfLineMk 0 := fun t ht =>
    Manifold.halfLine_ext (ht.trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
  have hw' : w ∈ (𝓡∂ 3).boundary W.carrier := hw
  rw [W.boundary_eq] at hw'
  rcases hw' with ⟨⟨t, x⟩, ht, he⟩ | ⟨⟨t, x⟩, ht, he⟩ <;> rw [hz t ht] at he
  exacts [absurd he (hin x), ⟨x, he⟩]

omit H in
/-- An outgoing point does not lie inside the bordism. -/
theorem not_isInteriorPoint_outEnd (y : M.carrier) :
    ¬(𝓡∂ 3).IsInteriorPoint (W.outEnd y) := by
  rw [← (𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint]
  show W.outEnd y ∈ (𝓡∂ 3).boundary W.carrier
  rw [W.boundary_eq]
  exact .inr ⟨(halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

/-- The outgoing points of the cylinder are at its top. -/
theorem eq_one_of_outEnd {y : M.carrier} {p : L.carrier × I} (hy : W.outEnd y = e p) :
    p.2 = 1 := by
  by_contra h1
  obtain ⟨x, s⟩ := p
  rcases eq_or_ne s 0 with rfl | h0
  · rw [H.cylinder.apply_zero] at hy
    exact disjoint_left.1 W.disjoint_range (mem_range_self (halfLineMk 0, x))
      ⟨(halfLineMk 0, y), hy⟩
  · exact not_isInteriorPoint_outEnd y (hy ▸ H.isInteriorPoint_cylinder h0 h1)

/-- The outgoing points of the solid cylinder are those of its side. -/
theorem mem_range_outEnd_iff (q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    h q ∈ range W.outEnd ↔ ‖(q.2 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  obtain ⟨t, z⟩ := q
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨y, hy⟩
    refine le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 fun hz => ?_)
    exact not_isInteriorPoint_outEnd y (hy ▸ H.isInteriorPoint_open hz)
  refine mem_range_outEnd_of_isBoundaryPoint ?_ fun x => (H.ne_inEnd _ x).symm
  have hcl : IsClosed {s : I | (𝓡∂ 3).IsBoundaryPoint (h (s, z))} :=
    (Brouwer.isClosed_manifoldBoundary (𝓡∂ 3)).preimage
      (H.continuous.comp (continuous_id.prodMk continuous_const))
  have hsub : {s : I | (s : ℝ) ∈ Ioo (0 : ℝ) 1} ⊆ {s : I | (𝓡∂ 3).IsBoundaryPoint (h (s, z))} :=
    fun s hs => H.isBoundaryPoint_side (fun e' => by simp [e'] at hs) (fun e' => by simp [e'] at hs)
      hz
  refine hcl.closure_subset_iff.2 hsub ?_
  rw [closure_subtype]
  have himg : ((↑) : I → ℝ) '' {s : I | (s : ℝ) ∈ Ioo (0 : ℝ) 1} = Ioo 0 1 :=
    Subset.antisymm (by rintro _ ⟨s, hs, rfl⟩; exact hs)
      fun r hr => ⟨⟨r, Ioo_subset_Icc_self hr⟩, hr, rfl⟩
  rw [himg, closure_Ioo zero_ne_one]
  exact t.2

/-- The top of the cylinder is outgoing outside the open feet. -/
theorem mem_range_outEnd_top {x : L.carrier} (hx : ∀ i v, ‖v‖ < 1 → d i v ≠ x) :
    e (x, 1) ∈ range W.outEnd := by
  by_cases hr : e (x, 1) ∈ range h
  · obtain ⟨q, hq⟩ := hr
    obtain ⟨i, -, hi⟩ := H.exists_foot hq.symm
    rw [← hq, H.mem_range_outEnd_iff]
    exact le_antisymm (mem_closedBall_zero_iff.1 q.2.2)
      (not_lt.1 fun hlt => hx i _ hlt (congrArg Prod.fst hi).symm)
  · refine mem_range_outEnd_of_isBoundaryPoint (H.isBoundaryPoint_top hr) fun x' he => ?_
    rw [← H.cylinder.apply_zero] at he
    exact zero_ne_one (congrArg Prod.snd (H.cylinder.injective he))

/-- The side of the solid cylinder, continued by the punctured planes of the feet, is an open tube
in the outgoing surface around the middle circle. -/
theorem exists_openTube :
    ∃ τ : Circle × ℝ → M.carrier, Topology.IsOpenEmbedding τ ∧
      τ '' (univ ×ˢ Icc (-1) 1) = W.outEnd ⁻¹' range h ∧
      W.outEnd '' (τ '' (univ ×ˢ {0})) =
        h '' {q | (q.1 : ℝ) = 1 / 2 ∧ ‖(q.2 : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
  let ζ : Circle → (EuclideanSpace ℝ (Fin 2)) := fun θ => Complex.orthonormalBasisOneI.repr (θ : ℂ)
  have hζc : Continuous ζ :=
    Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val
  have hζn : ∀ θ, ‖ζ θ‖ = 1 := fun θ =>
    (Complex.orthonormalBasisOneI.repr.norm_map _).trans (Circle.norm_coe θ)
  have hζi : Injective ζ := fun a b e' =>
    Subtype.ext (Complex.orthonormalBasisOneI.repr.injective e')
  have hζs : ∀ z : (EuclideanSpace ℝ (Fin 2)), ‖z‖ = 1 → ∃ θ, ζ θ = z := fun z hz =>
    ⟨⟨Complex.orthonormalBasisOneI.repr.symm z, mem_sphere_zero_iff_norm.2
      ((Complex.orthonormalBasisOneI.repr.symm.norm_map z).trans hz)⟩,
      Complex.orthonormalBasisOneI.repr.apply_symm_apply z⟩
  let ζb : Circle → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun θ => ⟨ζ θ, by simp [hζn]⟩
  let side : Circle × ℝ → W.carrier := fun p =>
    h (projIcc 0 1 zero_le_one ((p.2 + 1) / 2), ζb p.1)
  let outer : Bool → Circle × ℝ → W.carrier := fun i p => e (d i (|p.2| • ζ p.1), 1)
  let w : Circle × ℝ → W.carrier := fun p =>
    if p.2 ≤ -1 then outer false p else if p.2 ≤ 1 then side p else outer true p
  have hside : Continuous side := H.continuous.comp
    ((continuous_projIcc.comp ((continuous_snd.add continuous_const).div_const 2)).prodMk
      ((hζc.comp continuous_fst).subtype_mk _))
  have houter : ∀ i, Continuous (outer i) := fun i => H.cylinder.continuous.comp
    (((H.disc.isLocalDiffeomorph i).contMDiff.continuous.comp
      (continuous_snd.abs.smul (hζc.comp continuous_fst))).prodMk continuous_const)
  have hends : ∀ i θ, h (endPoint i, ζb θ) = e (d i (ζ θ), 1) := fun i θ => H.apply_end i _
  have hwc : Continuous w := by
    refine (houter false).if_le (Continuous.if_le hside (houter true) continuous_snd
      continuous_const fun p hp => ?_) continuous_snd continuous_const fun p hp => ?_
    · show side p = outer true p
      simp [side, outer, hp, ← hends]
    · show outer false p = _
      rw [if_pos (by linarith)]
      simp [side, outer, hp, ← hends]
  have hfar : ∀ i v, 1 ≤ ‖v‖ → e (d i v, 1) ∈ range W.outEnd := fun i v hv =>
    H.mem_range_outEnd_top fun j v' hv' he => by
      have := Prod.ext_iff.1 (@H.disc.injective (j, v') (i, v) he)
      obtain rfl := this.2
      linarith
  have hnorm : ∀ p : Circle × ℝ, ‖|p.2| • ζ p.1‖ = |p.2| := fun p => by
    simp [norm_smul, hζn]
  have hwmem : ∀ p, w p ∈ range W.outEnd := fun p => by
    simp only [w]
    split_ifs with h₁ h₂
    · exact hfar _ _ (by rw [hnorm]; linarith [neg_le_abs p.2])
    · exact (H.mem_range_outEnd_iff _).2 (hζn _)
    · exact hfar _ _ (by rw [hnorm]; linarith [le_abs_self p.2])
  let o := (W.outEnd.continuous.isClosedEmbedding (injective_outEnd W)).isEmbedding.toHomeomorph
  let τ : Circle × ℝ → M.carrier := fun p => o.symm ⟨w p, hwmem p⟩
  have hτ : ∀ p, W.outEnd (τ p) = w p := fun p => congrArg Subtype.val (o.apply_symm_apply _)
  have hτc : Continuous τ := o.symm.continuous.comp (hwc.subtype_mk _)
  have hproj : ∀ u ∈ Icc (-1 : ℝ) 1,
      (projIcc 0 1 zero_le_one ((u + 1) / 2) : ℝ) = (u + 1) / 2 := fun u hu => by
    rw [projIcc_of_mem _ ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  have hband : ∀ p : Circle × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → w p = side p := fun p hp => by
    simp only [w]
    split_ifs with h₁ h₂
    · have : p.2 = -1 := le_antisymm h₁ hp.1
      simp [side, outer, this, ← hends]
    · rfl
    · exact absurd hp.2 h₂
  have hout : ∀ p : Circle × ℝ, p.2 ∉ Icc (-1 : ℝ) 1 →
      ∃ i, w p = outer i p ∧ 1 < |p.2| ∧ (i = true ↔ 0 < p.2) := fun p hp => by
    simp only [mem_Icc, not_and_or, not_le] at hp
    rcases hp with hp | hp
    · exact ⟨false, if_pos hp.le, by linarith [neg_le_abs p.2], by simp; linarith⟩
    · exact ⟨true, by simp only [w]; rw [if_neg (by linarith), if_neg (by linarith)],
        by linarith [le_abs_self p.2], by simp; linarith⟩
  have hnot : ∀ p : Circle × ℝ, p.2 ∉ Icc (-1 : ℝ) 1 → w p ∉ range h := fun p hp => by
    obtain ⟨i, hi, hp1, -⟩ := hout p hp
    rintro ⟨q, hq⟩
    obtain ⟨j, -, hj⟩ := H.exists_foot (hi.symm.trans hq.symm)
    have hj' := (Prod.ext_iff.1 (@H.disc.injective (i, _) (j, _) (congrArg Prod.fst hj))).2
    have := congrArg norm hj'
    rw [hnorm] at this
    linarith [mem_closedBall_zero_iff.1 q.2.2]
  have hτi : Injective τ := by
    intro p p' he
    have hw : w p = w p' := by rw [← hτ, ← hτ, he]
    by_cases hp : p.2 ∈ Icc (-1 : ℝ) 1 <;> by_cases hp' : p'.2 ∈ Icc (-1 : ℝ) 1
    · rw [hband p hp, hband p' hp'] at hw
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (H.injective hw)
      refine Prod.ext (hζi (congrArg Subtype.val e₂)) ?_
      have e₃ := congrArg Subtype.val e₁
      simp only at e₃
      rw [hproj _ hp, hproj _ hp'] at e₃
      linarith
    · exact absurd ⟨_, (hw.symm.trans (hband p hp)).symm⟩ (hnot p' hp')
    · exact absurd ⟨_, (hw.trans (hband p' hp')).symm⟩ (hnot p hp)
    · obtain ⟨i, hi, hi1, hi'⟩ := hout p hp
      obtain ⟨j, hj, hj1, hj'⟩ := hout p' hp'
      rw [hi, hj] at hw
      obtain ⟨rfl, e₂⟩ := Prod.ext_iff.1
        (@H.disc.injective (i, _) (j, _) (congrArg Prod.fst (H.cylinder.injective hw)))
      have hab : |p.2| = |p'.2| := by rw [← hnorm p, ← hnorm p']; exact congrArg norm e₂
      have hpos : |p'.2| ≠ 0 := by linarith
      have he₂ : |p.2| • ζ p.1 = |p'.2| • ζ p'.1 := e₂
      rw [hab] at he₂
      refine Prod.ext (hζi (smul_right_injective _ hpos he₂)) ?_
      rcases abs_eq_abs.1 hab with e₃ | e₃
      · exact e₃
      · exfalso
        have h0 : (0 < p.2 ↔ 0 < p'.2) := hi'.symm.trans hj'
        rcases abs_cases p'.2 with ⟨-, h⟩ | ⟨-, h⟩
        · have := h0.2 (lt_of_le_of_ne h fun e' => hpos (by simp [← e']))
          linarith
        · have := h0.1 (by linarith)
          linarith
  refine ⟨τ, .of_continuous_injective_isOpenMap hτc hτi (isOpenMap_of_circle_prod_real hτc hτi),
    Subset.antisymm ?_ fun y hy => ?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, ((hτ p).trans (hband p hp.2)).symm⟩
  · obtain ⟨⟨t, z⟩, hq⟩ := hy
    have hz : h (t, z) ∈ range W.outEnd := ⟨y, hq.symm⟩
    obtain ⟨θ, hθ⟩ := hζs z.1 ((H.mem_range_outEnd_iff (t, z)).1 hz)
    have hmem : 2 * (t : ℝ) - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    refine ⟨(θ, 2 * (t : ℝ) - 1), ⟨mem_univ _, hmem⟩, injective_outEnd W ?_⟩
    rw [hτ, hband _ hmem, ← hq]
    exact congrArg h (Prod.ext (Subtype.ext ((hproj _ hmem).trans (by ring))) (Subtype.ext hθ))
  · rintro _ ⟨_, ⟨⟨θ, u⟩, ⟨-, hu⟩, rfl⟩, rfl⟩
    obtain rfl : u = 0 := hu
    refine ⟨_, ?_, ((hτ _).trans (hband _ ⟨by norm_num, by norm_num⟩)).symm⟩
    exact ⟨(hproj 0 ⟨by norm_num, by norm_num⟩).trans (by norm_num), hζn θ⟩
  · rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    obtain ⟨θ, hθ⟩ := hζs z hz
    refine ⟨_, ⟨(θ, 0), ⟨mem_univ _, rfl⟩, rfl⟩, (hτ _).trans ((hband _ ⟨by norm_num,
      by norm_num⟩).trans (congrArg h (Prod.ext (Subtype.ext ?_) (Subtype.ext hθ))))⟩
    exact ((hproj 0 ⟨by norm_num, by norm_num⟩).trans (by norm_num)).trans ht.symm

/-- The part of the outgoing surface on the cylinder is the closure of what is off the tube. -/
theorem preimage_range_cylinder :
    W.outEnd ⁻¹' range e = closure (W.outEnd ⁻¹' range h)ᶜ := by
  refine Subset.antisymm (fun y hy => ?_)
    (((isCompact_range H.cylinder.continuous).isClosed.preimage W.outEnd.continuous
      ).closure_subset_iff.2 fun y hy => ?_)
  swap
  · exact (H.cover.symm ▸ mem_univ (W.outEnd y) : W.outEnd y ∈ range e ∪ range h).resolve_right hy
  by_cases hyh : W.outEnd y ∈ range h
  swap
  · exact subset_closure hyh
  -- a point of the rim of a foot is a limit from outside
  obtain ⟨p, hp⟩ := hy
  obtain ⟨q, hq⟩ := hyh
  obtain ⟨i, hqi, rfl⟩ := H.exists_foot (hp.trans hq.symm)
  have hv : ‖(q.2 : EuclideanSpace ℝ (Fin 2))‖ = 1 := (H.mem_range_outEnd_iff q).1 ⟨y, hq.symm⟩
  let g : ℝ → W.carrier := fun r => e (d i (r • (q.2 : EuclideanSpace ℝ (Fin 2))), 1)
  have hgc : Continuous g := H.cylinder.continuous.comp
    (((H.disc.isLocalDiffeomorph i).contMDiff.continuous.comp
      (continuous_id.smul continuous_const)).prodMk continuous_const)
  have hgr : ∀ r, 1 < r → g r ∈ W.outEnd '' (W.outEnd ⁻¹' range h)ᶜ := fun r hr => by
    have hn : ‖r • (q.2 : EuclideanSpace ℝ (Fin 2))‖ = r := by
      simp [norm_smul, hv, abs_of_pos (zero_lt_one.trans hr)]
    obtain ⟨y', hy'⟩ := H.mem_range_outEnd_top
        (x := d i (r • (q.2 : EuclideanSpace ℝ (Fin 2)))) fun j v' hv' he => by
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (@H.disc.injective (j, v') (i, _) he)
      linarith
    refine ⟨y', fun ⟨q', hq'⟩ => ?_, hy'⟩
    obtain ⟨j, -, hj⟩ := H.exists_foot (hy'.symm.trans hq'.symm)
    have e' := congrArg norm
      (Prod.ext_iff.1 (@H.disc.injective (i, _) (j, _) (congrArg Prod.fst hj))).2
    rw [hn] at e'
    linarith [mem_closedBall_zero_iff.1 q'.2.2]
  have h1 : g 1 ∈ closure (W.outEnd '' (W.outEnd ⁻¹' range h)ᶜ) :=
    map_mem_closure hgc (show (1 : ℝ) ∈ closure (Ioi 1) by simp) hgr
  rw [(W.outEnd.continuous.isClosedEmbedding (injective_outEnd W)).closure_image_eq] at h1
  obtain ⟨y', hy', he⟩ := h1
  rw [show g 1 = W.outEnd y by simp [g, hp]] at he
  exact (injective_outEnd W he.symm).symm ▸ hy'

end IsHandlePieces

end BordismPresentation.Handle
