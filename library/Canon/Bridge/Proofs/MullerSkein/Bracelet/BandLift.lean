/-
Every vertical band over a curve of a lamination is a lift of that curve.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Clockwise
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Irreducible
import Canon.Bridge.Proofs.MullerSkein.Value
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Reparam
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.IdealArc
import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Skein.LaminationNumbering
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftProduct

/-!
# Bands over the curves of a lamination

A vertical band over a parametrisation of a curve of a lamination is the lift of the link of that
curve at some heights, and the exponent of the ends of the band is the exponent of this lift.
The exponent of the ends of two such bands is the twist of the pair of curves, with the opposite
sign.

## Main results

* `Skein.MarkedTangle.ext_points`: a tangle without states is determined by its points;
* `Canon.MarkedSurface.IntegerLamination.mk_eq_smul_liftValue`: the class of a band;
* `Canon.MarkedSurface.IntegerLamination.crossExponent_eq`: the exponent of two bands.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Skein

/-- A tangle without states is determined by its points: its ends are its boundary points. -/
theorem MarkedTangle.ext_points {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] {P : Set S} {T T' : MarkedTangle I P}
    (h : T.1.1 = T'.1.1) : T = T' := by
  have key : ∀ T : MarkedTangle I P, T.1.2 () = T.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
    intro T
    obtain ⟨n, m, c, a, σ, ⟨⟨⟨-, -, -, -, hint⟩, -, -, -, hbd, -⟩, -⟩, hB, he⟩ := T.2
    rw [hB, he]
    ext p
    constructor
    · rintro ⟨j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · exact ⟨.inr (mem_iUnion.2 ⟨j, (0, s), ⟨by simp, hs⟩, rfl⟩),
          (hbd j (0, s) ⟨by simp, hs⟩).2 (.inl rfl)⟩
      · exact ⟨.inr (mem_iUnion.2 ⟨j, (1, s), ⟨by simp, hs⟩, rfl⟩),
          (hbd j (1, s) ⟨by simp, hs⟩).2 (.inr rfl)⟩
    · rintro ⟨⟨i, t, s, hs, rfl⟩ | hp, hpb⟩
      · exact absurd hpb (((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (hint i t s hs))
      · obtain ⟨j, ⟨t, s⟩, hts, rfl⟩ := mem_iUnion.1 hp
        refine ⟨j, s, hts.2, ?_⟩
        rcases (hbd j _ hts).1 hpb with h | h <;> simp only at h <;> subst h
        exacts [.inl ⟨Subsingleton.elim _ _, rfl⟩, .inr ⟨Subsingleton.elim _ _, rfl⟩]
  exact Subtype.ext (Prod.ext h (funext fun _ => by rw [key T, key T', h]))

end Skein

namespace Canon.MarkedSurface

open _root_.Skein.MullerSkein.IsQuantumBracelet

variable {S : MarkedSurface}

/-- A linear map of the plane which is injective does not vanish in its first component, when
that component depends on the first coordinate only. -/
lemma ne_zero_of_injective_prod_comp_fst {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {γ' : ℝ →L[ℝ] V} {ζ' : ℝ × ℝ →L[ℝ] ℝ}
    (h : Function.Injective ((γ'.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod ζ')) : γ' ≠ 0 := by
  rintro rfl
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (ζ' : ℝ × ℝ →ₗ[ℝ] ℝ)) (by simp))
  refine hw0 (h ?_)
  rw [map_zero]
  exact Prod.ext (by simp) hw

section Band

variable {γ : ℝ → S.carrier} {η : ℝ → ℝ} {r : ℝ}

/-- A band with ends has a smooth regular core, smooth heights, ends over marked points and its
other points inside. -/
lemma core_of_arcBand {c : Fin 0 → ℝ × ℝ → S.carrier × ℝ}
    (h : _root_.Skein.IsTangleParam (𝓡∂ 2) (S.marked : Set S.carrier) c
      (fun _ : Fin 1 => _root_.Skein.verticalBand γ η r)) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1) ∧ ContDiffOn ℝ ∞ η (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, curveVelocityWithin S true γ t ≠ 0) ∧
      (∀ b, γ (endParam b) ∈ S.marked) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (γ t ∈ (𝓡∂ 2).boundary S.carrier ↔ t = 0 ∨ t = 1) := by
  obtain ⟨⟨-, hsm, hinj, -, hbd, -⟩, hend, -⟩ := h
  have hemb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (t, (0 : ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hmaps : MapsTo (fun t : ℝ => (t, (0 : ℝ))) (Icc 0 1) _root_.Skein.bandRect :=
    fun t ht => ⟨ht, by simp⟩
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1) :=
    (contMDiff_fst.comp_contMDiffOn ((hsm 0).comp hemb.contMDiffOn hmaps)).congr fun t _ => rfl
  have hη : ContDiffOn ℝ ∞ η (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiff_snd.comp_contMDiffOn
      ((hsm 0).comp hemb.contMDiffOn hmaps)).congr fun t _ => by
        simp [_root_.Skein.verticalBand])
  refine ⟨hγ, hη, fun t ht h0 => ?_, fun b => ?_, fun t ht => ?_⟩
  · have hp : ((t, 0) : ℝ × ℝ) ∈ _root_.Skein.bandRect := hmaps ht
    have hγd := (hγ t ht).mdifferentiableWithinAt (by simp)
    have hζ : HasFDerivWithinAt (fun q : ℝ × ℝ => η q.1 + r * q.2)
        ((fderivWithin ℝ η (Icc 0 1) t).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          r • ContinuousLinearMap.snd ℝ ℝ ℝ) _root_.Skein.bandRect (t, 0) :=
      HasFDerivWithinAt.add
        ((hη.differentiableOn (by simp) t ht).hasFDerivWithinAt.comp ((t, 0) : ℝ × ℝ)
          hasFDerivWithinAt_fst _root_.Skein.bandRect_subset_fst)
        ((hasFDerivWithinAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((t, 0) : ℝ × ℝ))).const_mul r)
    have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (_root_.Skein.verticalBand γ η r) _root_.Skein.bandRect (t, 0) _ :=
      _root_.Skein.hasMFDerivWithinAt_curve_height (I := 𝓡∂ 2) (p := (t, 0))
        _root_.Skein.bandRect_subset_fst hγd.hasMFDerivWithinAt hζ
    have hi := hinj 0 (t, 0) hp
    rw [hd.mfderivWithin (_root_.Skein.uniqueMDiffOn_bandRect _ hp)] at hi
    have h1 : (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t) = 0 := by
      ext : 1
      exact h0
    exact ne_zero_of_injective_prod_comp_fst hi h1
  · cases b
    · exact (hend 0 0 (by simp) 0 (by simp)).1
    · exact (hend 0 1 (by simp) 0 (by simp)).1
  · have := hbd 0 (t, 0) (hmaps ht)
    rw [ModelWithCorners.boundary_of_boundaryless_right] at this
    exact ⟨fun h => this.1 ⟨h, mem_univ _⟩, fun h => (this.2 h).1⟩

/-- A closed band has a smooth regular periodic core inside, and smooth periodic heights. -/
lemma core_of_loopBand {a : Fin 0 → ℝ × ℝ → S.carrier × ℝ}
    (h : _root_.Skein.IsTangleParam (𝓡∂ 2) (S.marked : Set S.carrier)
      (fun _ : Fin 1 => _root_.Skein.verticalBand γ η r) a) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ ∧ ContDiff ℝ ∞ η ∧ Function.Periodic γ 1 ∧
      Function.Periodic η 1 ∧ (∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ) ≠ 0) ∧
      ∀ t, γ t ∉ (𝓡∂ 2).boundary S.carrier := by
  obtain ⟨⟨⟨hsm, hper, hinj, -, hint⟩, -⟩, -⟩ := h
  have hemb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (t, (0 : ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ := contMDiff_fst.comp ((hsm 0).comp hemb)
  have hη : ContDiff ℝ ∞ η := by
    have := contMDiff_iff_contDiff.1 (contMDiff_snd.comp ((hsm 0).comp hemb))
    simpa [Function.comp_def, _root_.Skein.verticalBand] using this
  refine ⟨hγ, hη, fun t => congrArg Prod.fst (hper 0 t 0), fun t => ?_, fun t h0 => ?_,
    fun t hb => ?_⟩
  · simpa [_root_.Skein.verticalBand] using congrArg Prod.snd (hper 0 t 0)
  · have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (_root_.Skein.verticalBand γ η r) univ (t, 0) _ :=
      _root_.Skein.hasMFDerivWithinAt_curve_height (I := 𝓡∂ 2) (D := univ) (p := (t, 0))
        (subset_univ _) ((hγ t).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt
        ((((hη.differentiable (by simp) t).hasFDerivAt.comp ((t, 0) : ℝ × ℝ)
          hasFDerivAt_fst).add (hasFDerivAt_snd.const_mul r)).hasFDerivWithinAt)
    have hi := hinj 0 t 0 (by simp)
    rw [(hd.hasMFDerivAt univ_mem).mfderiv] at hi
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t = 0 := by
      ext : 1
      exact h0
    exact ne_zero_of_injective_prod_comp_fst hi h1
  · refine (((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hint 0 t 0 (by simp)) ?_
    show _ ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S.carrier × ℝ)
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨hb, mem_univ _⟩

end Band

namespace IntegerLamination

variable (X : IntegerLamination S) (i : Fin X.numCurves)

/-- Two different ends at one point have independent velocities. -/
lemma planeDet_endVelocity_ne (hS : S.BoundaryMarked) {i j : Fin X.numCurves}
    (hi : X.isArc i = true) (hj : X.isArc j = true) {a b : Bool}
    (hp : X.curve i (endParam a) = X.curve j (endParam b)) (hne : ¬(i = j ∧ a = b)) :
    planeDet (endVelocity S (X.curve i) a) (endVelocity S (X.curve j) b) ≠ 0 := by
  intro h0
  let p : X.ends := ⟨(i, a), by simp [CurveDiagram.ends, hi]⟩
  let q : X.ends := ⟨(j, b), by simp [CurveDiagram.ends, hj]⟩
  have hpq : p ≠ q := fun e => hne (Prod.ext_iff.1 (congrArg Subtype.val e))
  obtain ⟨k, -, hk⟩ := exists_isPositiveFrame_iff (X.curve i (endParam a))
  have hf := CurveDiagram.frame_iff_not hS (a := p) (b := q) hp hpq
  simp only [CurveDiagram.endPoint, CurveDiagram.endVec, p, q, hk] at hf
  simp only [planeDet] at h0
  rw [h0, show endVelocity S (X.curve j) b 0 * endVelocity S (X.curve i) a 1 -
    endVelocity S (X.curve i) a 0 * endVelocity S (X.curve j) b 1 = 0 by linarith] at hf
  simp at hf

/-- The relation of a band over an arc of a lamination to the arc: the core runs through the
points of the arc, in the direction given by `d`. -/
structure IsEndReparam (γ : ℝ → S.carrier) (d : Bool) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1)
  end_eq : ∀ b, γ (endParam (b ^^ d)) = X.curve i (endParam b)
  velocity_eq : ∀ b, ∃ c : ℝ, 0 < c ∧
    endVelocity S (X.curve i) b = c • endVelocity S γ (b ^^ d)

variable {X i}

/-- **The exponent of a pair of ends of two bands.** -/
lemma endPairExponent_eq (hS : S.BoundaryMarked) {j : Fin X.numCurves}
    (hi : X.isArc i = true) (hj : X.isArc j = true) {γ γ' : ℝ → S.carrier} {d d' : Bool}
    (H : X.IsEndReparam i γ d) (H' : X.IsEndReparam j γ' d') {a b : Bool}
    (hp : X.curve i (endParam a) = X.curve j (endParam b)) (hne : ¬(i = j ∧ a = b))
    [Decidable (IsPositiveFrame (X.curve i (endParam a)) (endVelocity S (X.curve i) a)
      (endVelocity S (X.curve j) b))] :
    endPairExponent (_root_.Manifold.Orientation.ofOther S.orientation) (γ (endParam (a ^^ d)))
        (endGerm γ (a ^^ d)) (endGerm γ' (b ^^ d')) =
      if IsPositiveFrame (X.curve i (endParam a)) (endVelocity S (X.curve i) a)
        (endVelocity S (X.curve j) b) then -1 else 1 := by
  classical
  obtain ⟨c, hc, ec⟩ := H.velocity_eq a
  obtain ⟨c', hc', ec'⟩ := H'.velocity_eq b
  have hd := X.planeDet_endVelocity_ne hS hi hj hp hne
  rw [ec, ec'] at hd
  rw [endPairExponent_endGerm H.contMDiffOn H'.contMDiffOn
    (by rw [H.end_eq, H'.end_eq, hp]) fun h0 => hd (by
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
      linear_combination c * c' * h0)]
  refine if_congr ?_ rfl rfl
  rw [ec, ec', H.end_eq, isPositiveFrame_smul_iff hc hc']

/-- A band over a loop of a lamination has no point over a marked point. -/
lemma notMem_marked_of_loop {γ : ℝ → S.carrier} (hi : X.isArc i = false)
    (himg : γ '' Icc 0 1 = X.component i) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t ∉ (S.marked : Set S.carrier) := fun hm =>
  Bool.false_ne_true (hi.symm.trans
    (X.eq_endParam_of_mem_component i (himg ▸ mem_image_of_mem γ ht) hm).1)

variable {γ : ℝ → S.carrier} {η : ℝ → ℝ} {r : ℝ}
  {T : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier)}

/-- A band over an arc of a lamination is a band with ends, over a reparametrisation of it. -/
theorem exists_reparam_arc (hS : S.BoundaryMarked) (hi : X.isArc i = true)
    (hT : IsBandOver T γ η r) (himg : γ '' Icc 0 1 = X.component i) :
    (_root_.Skein.IsTangleParam (𝓡∂ 2) (S.marked : Set S.carrier) (fun k : Fin 0 => k.elim0)
      (fun _ : Fin 1 => _root_.Skein.verticalBand γ η r)) ∧
    ∃ (g : ℝ → ℝ) (d : Bool), ContDiffOn ℝ ∞ g (Icc 0 1) ∧ g '' Icc 0 1 = Icc 0 1 ∧
      (∀ b, g (endParam b) = endParam (b ^^ d)) ∧ (∀ t ∈ Icc (0 : ℝ) 1, γ (g t) = X.curve i t) ∧
      X.IsEndReparam i γ d := by
  obtain ⟨-, hinj, -, hpar⟩ := hT
  have hcomp : X.component i = X.curve i '' Icc 0 1 := by
    simp [CurveDiagram.component, paramDomain, hi]
  have hpar' := hpar.resolve_left fun h => by
    obtain ⟨-, -, -, -, -, hnb⟩ := core_of_loopBand h
    obtain ⟨t, -, e⟩ := himg.ge (hcomp ▸ mem_image_of_mem (X.curve i) (show (0 : ℝ) ∈ Icc 0 1 by
      simp) : X.curve i 0 ∈ X.component i)
    exact hnb t (e ▸ hS (X.isTransverse.end_mem_marked hi false))
  obtain ⟨hγ, -, hv, hm, hbd⟩ := core_of_arcBand hpar'
  refine ⟨hpar', ?_⟩
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (X.curve i) (Icc 0 1) :=
    (X.toCurveDiagram.isRegularPath i).contMDiffOn
  have hinner : MapsTo γ (Ioo 0 1) (S.marked : Set S.carrier)ᶜ := fun t ht hmt => by
    rcases (hbd t (Ioo_subset_Icc_self ht)).1 (hS hmt) with h | h
    exacts [ht.1.ne' h, ht.2.ne h]
  have hI : ∀ (p : ℝ → S.carrier), p 0 ∈ (S.marked : Set S.carrier) →
      p 1 ∈ (S.marked : Set S.carrier) → MapsTo p (Ioo 0 1) (S.marked : Set S.carrier)ᶜ →
      p '' Ioo 0 1 = p '' Icc 0 1 \ (S.marked : Set S.carrier) := by
    intro p h0 h1 h
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨mem_image_of_mem p (Ioo_subset_Icc_self ht), h ht⟩
    · rintro ⟨⟨t, ht, rfl⟩, hx⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
      exacts [absurd h0 hx, absurd h1 hx, mem_image_of_mem p ht']
  have he : γ '' Ioo 0 1 = X.curve i '' Ioo 0 1 := by
    rw [hI γ (hm false) (hm true) hinner, hI (X.curve i) (X.isTransverse.end_mem_marked hi false)
      (X.isTransverse.end_mem_marked hi true) fun t ht =>
        X.isTransverse.notMem_marked (by rw [hi]; exact ht), himg, hcomp]
  have hinjc : InjOn (X.curve i) (Ioo 0 1) := fun s hs t ht e => by
    obtain ⟨-, k, hk⟩ := X.isIrreducible.1 i i s (by rw [hi]; exact hs) t (by rw [hi]; exact ht) e
    have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2, hs.1]
    have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [ht.1, hs.2]
    rw [Int.cast_lt] at h1 h2
    simp [hk, show k = 0 by omega]
  obtain ⟨g, hgc, hgm, hgI, hgi, hg01, hge⟩ := IdealArc.exists_reparam
    (M := (S.marked : Set S.carrier)) hγ.continuousOn
    (fun s hs t ht e => by
      rcases hinj s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht) e with h | ⟨h, -⟩ | ⟨h, -⟩
      exacts [h, absurd h hs.1.ne', absurd h hs.2.ne])
    (hm false) (hm true) hc.continuousOn hinjc hinner he
  have hgs := contDiffOn_of_curve_reparam hγ hv hc hgc hgm hge
  obtain ⟨d, hd⟩ : ∃ d, ∀ b, g (endParam b) = endParam (b ^^ d) := by
    rcases hg01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    exacts [⟨false, fun b => by cases b <;> simp [endParam, h0, h1]⟩,
      ⟨true, fun b => by cases b <;> simp [endParam, h0, h1]⟩]
  have hsurj : g '' Icc 0 1 = Icc 0 1 := by
    refine Subset.antisymm hgm.image_subset fun u hu => ?_
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu'
    · exact ⟨endParam d, by cases d <;> simp [endParam], by rw [hd]; simp [endParam]⟩
    · exact ⟨endParam (!d), by cases d <;> simp [endParam], by rw [hd]; simp [endParam]⟩
    · exact image_mono Ioo_subset_Icc_self (hgI.ge hu')
  refine ⟨g, d, hgs, hsurj, hd, hge, hγ, fun b => ?_, fun b => ?_⟩
  · rw [← hd, hge _ (by cases b <;> simp [endParam])]
  · have hb : endParam b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endParam]
    have hvel : curveVelocityWithin S true (X.curve i) (endParam b) =
        derivWithin g (Icc 0 1) (endParam b) •
          curveVelocityWithin S true γ (endParam (b ^^ d)) := by
      rw [← hd b]
      refine mfderivWithin_curve_of_eventuallyEq
        ((hγ _ (hgm hb)).mdifferentiableWithinAt (by simp))
        (hgs.differentiableOn (by simp) _ hb) (uniqueDiffOn_Icc zero_lt_one _ hb) hb ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using ⟨hgm ht, (hge t ht).symm⟩
    have hne : derivWithin g (Icc 0 1) (endParam b) ≠ 0 := fun h0 => by
      refine X.isTransverse.2.2.1 i (endParam b) (by rw [hi]; exact hb) ?_
      rw [hi, hvel, h0, zero_smul]
    have hinj' : InjOn g (Icc 0 1) := by
      intro s hs t ht e
      have hval : ∀ {u : ℝ}, u ∈ Ioo (0 : ℝ) 1 → g u ∈ Ioo (0 : ℝ) 1 := fun hu =>
        hgI.le (mem_image_of_mem g hu)
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs' <;>
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht' <;>
        first
          | rfl
          | exact hgi hs' ht' e
          | (exfalso
             rcases hg01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
             all_goals first
               | (have := hval hs'; rw [e] at this; simp [h0, h1] at this)
               | (have := hval ht'; rw [← e] at this; simp [h0, h1] at this)
               | (rw [h0, h1] at e; norm_num at e))
    rcases hgc.strictMonoOn_of_injOn_Icc' zero_le_one hinj' with hmono | hanti
    · have hd0 : d = false := by
        have := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
        rcases hg01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have h := hd false
          cases d
          · rfl
          · simp [endParam, h0] at h
        · rw [h0, h1] at this; norm_num at this
      subst hd0
      refine ⟨_, hmono.monotoneOn.derivWithin_nonneg.lt_of_ne' hne, ?_⟩
      rw [endVelocity, endVelocity, hvel, smul_comm]
      cases b <;> rfl
    · have hd0 : d = true := by
        have := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
        rcases hg01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [h0, h1] at this; norm_num at this
        · have h := hd false
          cases d
          · simp [endParam, h0] at h
          · rfl
      subst hd0
      refine ⟨-derivWithin g (Icc 0 1) (endParam b),
        neg_pos.2 (hanti.antitoneOn.derivWithin_nonpos.lt_of_ne hne), ?_⟩
      rw [endVelocity, endVelocity, hvel, smul_smul, smul_smul]
      cases b <;> simp

/-- **The exponent of two bands over two curves is their twist with the opposite sign.** -/
theorem crossExponent_eq (hS : S.BoundaryMarked) {j : Fin X.numCurves} (hij : i ≠ j)
    (hT : IsBandOver T γ η r) (himg : γ '' Icc 0 1 = X.component i)
    {T' : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier)} {γ' : ℝ → S.carrier}
    {η' : ℝ → ℝ} {r' : ℝ} (hT' : IsBandOver T' γ' η' r')
    (himg' : γ' '' Icc 0 1 = X.component j) :
    crossExponent (_root_.Manifold.Orientation.ofOther S.orientation)
      (S.marked : Set S.carrier) γ γ' = -X.pairTwist i j := by
  classical
  have hI : ∀ b, endParam b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endParam]
  rw [crossExponent, pairTwist]
  by_cases ha : X.isArc i = true ∧ X.isArc j = true
  · obtain ⟨-, -, d, -, -, -, -, H⟩ := exists_reparam_arc hS ha.1 hT himg
    obtain ⟨-, -, d', -, -, -, -, H'⟩ := exists_reparam_arc hS ha.2 hT' himg'
    rw [if_pos ha, ← Finset.sum_neg_distrib]
    refine (Fintype.sum_equiv (Equiv.ofBijective (· ^^ d) (Function.Involutive.bijective
      fun b => by cases b <;> cases d <;> rfl)) _ _ fun a => ?_).symm
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.ofBijective (· ^^ d') (Function.Involutive.bijective
      fun b => by cases b <;> cases d' <;> rfl)) _ _ fun b => ?_
    simp only [Equiv.ofBijective_apply, endGerm_zero, H.end_eq, H'.end_eq]
    by_cases hp : X.curve i (endParam a) = X.curve j (endParam b)
    · rw [if_pos hp, if_pos (show X.curve i (endParam a) ∈ (S.marked : Set S.carrier) ∧
          X.curve i (endParam a) = X.curve j (endParam b) from
            ⟨X.isTransverse.end_mem_marked ha.1 a, hp⟩), ← H.end_eq a,
        endPairExponent_eq hS ha.1 ha.2 H H' hp fun h => hij h.1]
      rw [H.end_eq]
      split_ifs <;> simp_all
    · rw [if_neg hp, if_neg fun h => hp h.2, neg_zero]
  · rw [if_neg ha, neg_zero]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun b' _ => if_neg ?_
    rw [endGerm_zero, endGerm_zero]
    rintro ⟨hm, e⟩
    exact ha ⟨(X.eq_endParam_of_mem_component i (himg ▸ mem_image_of_mem γ (hI b)) hm).1,
      (X.eq_endParam_of_mem_component j (himg' ▸ mem_image_of_mem γ' (hI b')) (e ▸ hm)).1⟩

/-- The exponent of the band over an arc is the exponent of the lift of the arc. -/
theorem liftExponent_eq_selfExponent (hS : S.BoundaryMarked) (hi : X.isArc i = true) {d : Bool}
    (H : X.IsEndReparam i γ d) {h : Fin (X.componentLink i).numCurves → ℝ → ℝ}
    (hh : ∀ b, h (0 : Fin 1) (endParam b) = η (endParam (b ^^ d)))
    (hne : γ 0 = γ 1 → η 0 ≠ η 1) :
    liftExponent (X.componentLink i) h =
      selfExponent (_root_.Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) γ η := by
  classical
  let e : Bool ≃ (X.componentLink i).ends :=
    { toFun := fun b => ⟨((0 : Fin 1), b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      invFun := fun z => z.1.2
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl) }
  set F : Bool → Bool → Prop := fun a b => IsPositiveFrame (X.curve i (endParam a))
    (endVelocity S (X.curve i) a) (endVelocity S (X.curve i) b)
  have hw : ∀ a b, (X.componentLink i).pairWeight h (e a) (e b) =
      if X.curve i (endParam a) = X.curve i (endParam b) ∧ F a b then
        -1 + if η (endParam (a ^^ d)) < η (endParam (b ^^ d)) then 2 else 0
      else 0 := fun a b => by
    have : ∀ c, h (e c).1.1 (endParam (e c).1.2) = η (endParam (c ^^ d)) := hh
    unfold Link.pairWeight
    rw [show (X.componentLink i).endHeight (e a) - (X.componentLink i).endHeight (e b) = 0 from
        sub_self 0]
    simp only [this, sign_zero, SignType.coe_zero, zero_sub]
    rfl
  have hdiag : ∀ a, ¬F a a := fun a h => by
    obtain ⟨k, -, hk⟩ := exists_isPositiveFrame_iff (X.curve i (endParam a))
    simp [F, hk] at h
  have hsum : liftExponent (X.componentLink i) h =
      (if X.curve i (endParam false) = X.curve i (endParam true) ∧ F false true then
        -1 + if η (endParam (false ^^ d)) < η (endParam (true ^^ d)) then 2 else 0 else 0) +
      if X.curve i (endParam true) = X.curve i (endParam false) ∧ F true false then
        -1 + if η (endParam (true ^^ d)) < η (endParam (false ^^ d)) then 2 else 0 else 0 := by
    rw [liftExponent, ← Link.sum_pairWeight, ← e.sum_comp]
    simp only [← e.sum_comp (fun z => (X.componentLink i).pairWeight h (e _) z), Fintype.sum_bool,
        hw, hdiag,
      and_false, if_false, zero_add, add_zero]
    ring
  by_cases hp : X.curve i (endParam false) = X.curve i (endParam true)
  · have h01 : γ 1 = γ 0 := by
      cases d
      · have h0 := H.end_eq false
        have h1 := H.end_eq true
        simp [endParam] at h0 h1
        rw [h0, h1]
        exact hp.symm
      · have h0 := H.end_eq false
        have h1 := H.end_eq true
        simp [endParam] at h0 h1
        rw [h0, h1]
        exact hp
    have hm : γ 0 ∈ (S.marked : Set S.carrier) := by
      have := X.isTransverse.end_mem_marked hi d
      rw [← H.end_eq] at this
      simpa [endParam] using this
    have hframe : F true false ↔ ¬F false true := by
      have := isPositiveFrame_comm_iff (x := X.curve i (endParam false))
        (X.planeDet_endVelocity_ne hS hi hi hp (by simp))
      rw [show F true false ↔ IsPositiveFrame (X.curve i (endParam false))
        (endVelocity S (X.curve i) true) (endVelocity S (X.curve i) false) by
            simp only [F]; rw [hp]]
      exact this
    rw [hsum, selfExponent,
      if_pos (show γ 0 ∈ (S.marked : Set S.carrier) ∧ γ 1 = γ 0 from ⟨hm, h01⟩)]
    have key : ∀ a b, a ≠ b → endPairExponent (_root_.Manifold.Orientation.ofOther S.orientation)
        (γ 0) (endGerm γ (a ^^ d)) (endGerm γ (b ^^ d)) = if F a b then -1 else 1 := by
      intro a b hab
      have hpt : X.curve i (endParam a) = X.curve i (endParam b) := by
        cases a <;> cases b <;> first | rfl | exact hp | exact hp.symm
      rw [show γ 0 = γ (endParam (a ^^ d)) by
        cases a <;> cases d <;> simp [endParam, h01],
        endPairExponent_eq hS hi hi H H hpt fun h => hab h.2]
    have hp01 : X.curve i 0 = X.curve i 1 := hp
    rcases (hne h01.symm).lt_or_gt with hlt | hlt <;>
    · cases d
      · have k1 := key false true (by simp)
        have k2 := key true false (by simp)
        simp only [Bool.bne_false] at k1 k2
        by_cases hF : F false true <;>
          simp [hp01, hframe, hF, endParam, hlt, hlt.not_gt, k1, k2]
      · have k1 := key false true (by simp)
        have k2 := key true false (by simp)
        simp only [Bool.bne_true, Bool.not_true, Bool.not_false] at k1 k2
        by_cases hF : F false true <;>
          simp [hp01, hframe, hF, endParam, hlt, hlt.not_gt, k1, k2]
  · have h01 : γ 1 ≠ γ 0 := fun h01 => hp (by
      rw [← H.end_eq, ← H.end_eq]
      cases d <;> simp [endParam, h01])
    rw [hsum, selfExponent,
      if_neg (show ¬(γ 0 ∈ (S.marked : Set S.carrier) ∧ γ 1 = γ 0) from fun h => h01 h.2),
          if_neg fun h => hp h.1,
      if_neg fun h => hp h.1.symm, add_zero]

variable {R : Type*} [CommRing R] {v : Rˣ}

/-- **The class of a band over a curve of a lamination** is the class of the curve times the
power of `v` of the exponent of its ends. -/
theorem mk_eq_smul_liftValue (hS : S.BoundaryMarked)
    (hex : HasLiftExchange hS (_root_.Manifold.Orientation.ofOther S.orientation) v)
    (hT : IsBandOver T γ η r) (himg : γ '' Icc 0 1 = X.component i) :
    _root_.Skein.MullerSkein.mk (_root_.Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) R (v ^ 2) T =
      ((v ^ (-selfExponent (_root_.Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) γ η) : Rˣ) : R) •
        liftValue hS (_root_.Manifold.Orientation.ofOther S.orientation) v (X.componentLink i) := by
  set L := X.componentLink i
  have hno : ∀ (a b : Fin L.numCurves), ∀ s ∈ innerDomain (L.isArc a),
      ∀ t ∈ innerDomain (L.isArc b), L.curve a s = L.curve b t →
      a = b ∧ ∃ k : ℤ, t = s + k := fun a b s hs t ht e =>
    ⟨Subsingleton.elim (α := Fin 1) a b, (X.isIrreducible.1 i i s hs t ht e).2⟩
  suffices h : ∃ (h : Fin L.numCurves → ℝ → ℝ) (H : IsLiftHeight L h r),
      liftTangle hS H = T ∧ liftExponent L h =
        selfExponent (_root_.Manifold.Orientation.ofOther S.orientation)
          (S.marked : Set S.carrier) γ η by
    obtain ⟨h, H, hTe, hexp⟩ := h
    rw [hex.liftValue_eq_smul_mk H, hexp, smul_smul, ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, one_smul, liftClass, hTe]
  have hr := hT.1
  cases hi : X.isArc i with
  | true =>
    obtain ⟨hpar, g, d, hgs, hgI, hgd, hge, H'⟩ := exists_reparam_arc hS hi hT himg
    obtain ⟨-, hη, -, -, -⟩ := core_of_arcBand hpar
    have hgm : MapsTo g (Icc 0 1) (Icc 0 1) := fun t ht => hgI.le (mem_image_of_mem g ht)
    have hend : γ 0 = γ 1 → 2 * r < |η 0 - η 1| := by
      intro e
      by_contra hle
      rw [not_lt, abs_le] at hle
      set s := (η 1 - η 0) / (2 * r)
      have hs : s ∈ Icc (-1 : ℝ) 1 := ⟨by rw [le_div_iff₀ (by linarith)]; linarith,
        by rw [div_le_iff₀ (by linarith)]; linarith⟩
      have := (hpar.1.2.2.2.1 0 0 (0, s) ⟨by simp, hs⟩ (1, -s) ⟨by simp, by
        constructor <;> linarith [hs.1, hs.2]⟩ (Prod.ext e (by
          simp only [_root_.Skein.verticalBand, s]
          field_simp
          ring))).2
      simp at this
    have H : IsLiftHeight L (fun _ t => η (g t)) r :=
      { contDiffOn := fun _ => by
          show ContDiffOn ℝ ∞ (η ∘ g) (paramDomain (X.isArc i))
          rw [hi]
          exact hη.comp hgs hgm
        periodic := fun _ h => by
          rw [show L.isArc _ = X.isArc i from rfl, hi] at h
          cases h
        crossing := fun a b s hs t ht e hne => absurd (hno a b s hs t ht e) hne
        width_pos := hr
        crossing_gap := fun a b s hs t ht e hne => absurd (hno a b s hs t ht e) hne
        end_ne := fun a _ x b _ y e hne h => by
          have hxy : x ≠ y := fun h' => hne ⟨Subsingleton.elim (α := Fin 1) _ _, h'⟩
          have e' : X.curve i (endParam x) = X.curve i (endParam y) := e
          rw [← H'.end_eq, ← H'.end_eq] at e'
          simp only [hgd] at h
          rcases x <;> rcases y <;> rcases d <;> simp [endParam] at hxy e' h
          all_goals
            first
              | (have := hend e'; rw [h] at this; simp at this; linarith)
              | (have := hend e'.symm; rw [h] at this; simp at this; linarith)
        end_gap := fun a _ x b _ y e hne => by
          have hxy : x ≠ y := fun h' => hne ⟨Subsingleton.elim (α := Fin 1) _ _, h'⟩
          have e' : X.curve i (endParam x) = X.curve i (endParam y) := e
          rw [← H'.end_eq, ← H'.end_eq] at e'
          simp only [hgd]
          rcases x <;> rcases y <;> rcases d <;> simp [endParam] at hxy e' ⊢
          all_goals
            first
              | exact hend e'
              | exact hend e'.symm
              | (rw [abs_sub_comm]; first | exact hend e' | exact hend e'.symm) }
    refine ⟨_, H, _root_.Skein.MarkedTangle.ext_points ?_,
      liftExponent_eq_selfExponent hS hi H' (fun b => congrArg η (hgd b))
        fun e h => by have := hend e; rw [h] at this; simp at this; linarith⟩
    rw [hT.2.2.1]
    ext p
    rw [mem_liftTangle_iff]
    constructor
    · rintro ⟨a, t, ht, s, hs, rfl⟩
      rw [show L.isArc a = X.isArc i from rfl, hi] at ht
      exact ⟨(g t, s), ⟨hgm ht, hs⟩, Prod.ext (hge t ht) rfl⟩
    · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hgI.ge hu
      exact ⟨(0 : Fin 1), t, show t ∈ paramDomain (X.isArc i) by rw [hi]; exact ht, s, hs,
        Prod.ext (hge t ht).symm rfl⟩
  | false =>
    obtain ⟨-, hinj, hpts, hpar⟩ := hT
    have hpar' := hpar.resolve_right fun h =>
      notMem_marked_of_loop hi himg (t := endParam false) (by simp [endParam])
        ((core_of_arcBand h).2.2.2.1 false)
    obtain ⟨hγ, hη, hγp, hηp, hv, -⟩ := core_of_loopBand hpar'
    let δ : SimpleClosedCurve (𝓡∂ 2) S.carrier :=
      { toFun := γ
        contMDiff_toFun := hγ
        periodic := hγp
        immersion := hv
        injective_mod := fun s t e => by
          refine ⟨⌊t⌋ - ⌊s⌋, ?_⟩
          have hf : ∀ u, γ (Int.fract u) = γ u := fun u => by
            have := hγp.sub_int_mul_eq (x := u) ⌊u⌋
            rwa [mul_one] at this
          have key : Int.fract s = Int.fract t := by
            rcases hinj (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ (Int.fract t)
              ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ (by rw [hf, hf, e]) with h | h | h
            · exact h
            · exact absurd h.2 (Int.fract_lt_one t).ne
            · exact absurd h.1 (Int.fract_lt_one s).ne
          push_cast
          linarith [Int.self_sub_floor s, Int.self_sub_floor t] }
    have hcs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (X.curve i) := by
      have := X.isTransverse.contMDiffOn i
      rw [hi] at this
      exact contMDiffOn_univ.1 this
    let ε : SimpleClosedCurve (𝓡∂ 2) S.carrier :=
      { toFun := X.curve i
        contMDiff_toFun := hcs
        periodic := X.isTransverse.periodic hi
        immersion := fun t h0 => by
          refine X.isTransverse.2.2.1 i t (by rw [hi]; trivial) ?_
          rw [curveVelocityWithin, hi, show paramDomain false = univ from rfl, mfderivWithin_univ]
          exact h0
        injective_mod := fun s t e =>
          (X.isIrreducible.1 i i s (by rw [hi]; trivial) t (by rw [hi]; trivial) e).2 }
    have hrange : range γ = X.component i := by
      rw [← himg]
      exact (hγp.image_Icc one_pos 0).symm.trans (by rw [zero_add])
    obtain ⟨u, hu, hδu⟩ := SimpleClosedCurve.exists_eq_reparam (γ := ε) (δ := δ) (by
      show range (X.curve i) ⊆ range γ
      rw [hrange]
      simp [CurveDiagram.component, paramDomain, hi])
    have hue : ∀ t, γ (u t) = X.curve i t := fun t => congrFun hδu t
    obtain ⟨dd, -, hshift⟩ := hu.exists_shift
    have hLarc : ∀ a, L.isArc a = false := fun _ => hi
    have H : IsLiftHeight L (fun _ t => η (u t)) r :=
      { contDiffOn := fun _ => (hη.comp hu.contDiff).contDiffOn
        periodic := fun _ _ t => by
          show η (u (t + 1)) = η (u t)
          rw [hshift]
          simpa using hηp.int_mul dd (u t)
        crossing := fun a b s hs t ht e hne => absurd (hno a b s hs t ht e) hne
        end_ne := fun a ha => absurd ha (by simp [hLarc])
        width_pos := hr
        crossing_gap := fun a b s hs t ht e hne => absurd (hno a b s hs t ht e) hne
        end_gap := fun a ha => absurd ha (by simp [hLarc]) }
    have hper : ∀ (k : ℤ) (t s : ℝ), _root_.Skein.verticalBand γ η r (t + k, s) =
        _root_.Skein.verticalBand γ η r (t, s) := fun k t s => by
      simp only [_root_.Skein.verticalBand]
      have h1 := hγp.int_mul k t
      have h2 := hηp.int_mul k t
      rw [mul_one] at h1 h2
      rw [h1, h2]
    refine ⟨_, H, _root_.Skein.MarkedTangle.ext_points ?_, ?_⟩
    · rw [hpts]
      ext p
      rw [mem_liftTangle_iff]
      constructor
      · rintro ⟨a, t, -, s, hs, rfl⟩
        refine ⟨(Int.fract (u t), s), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hs⟩, ?_⟩
        rw [← hper ⌊u t⌋, Int.fract_add_floor]
        exact Prod.ext (hue t) rfl
      · rintro ⟨⟨w, s⟩, ⟨-, hs⟩, rfl⟩
        obtain ⟨t, n, rfl⟩ := hu.exists_eq_add_int w
        refine ⟨(0 : Fin 1), t, show t ∈ paramDomain (X.isArc i) by rw [hi]; trivial, s, hs, ?_⟩
        rw [hper]
        exact Prod.ext (hue t).symm rfl
    · rw [selfExponent, if_neg fun h => notMem_marked_of_loop hi himg (by simp) h.1, liftExponent,
        ← Link.sum_pairWeight]
      exact Finset.sum_eq_zero fun a _ =>
        absurd (CurveDiagram.isArc_of_mem_ends a) (by simp [hLarc])

end IntegerLamination

end Canon.MarkedSurface

end
