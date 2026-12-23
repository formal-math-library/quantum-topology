/-
Cocycles of maps to the circle on listed complexes.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.ListClass
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.LowDimensionalTopology.Tower.BoundedClass

/-!
# The cocycle of a map to the circle

A map to the circle on a listed complex lifts on every member, and the turns of the lifts along the
edges are a cocycle whose affine map differs from the given one by a map that lifts.  Two cocycles
whose maps differ so sum alike along closed walks.

## Main results

* `LowDimensionalTopology.Tower.exists_cocycle_of_circleMap`: the cocycle.
* `LowDimensionalTopology.Tower.cocycleWalkSum_eq_of_exp`: maps that differ by a lifted one have one class.

This file contains auxiliary lemmas only.
-/

open Set Real
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (labelPoint labelPoint_mem faceSet mem_faceSet convex_faceSet
  mem_tetrahedraSpace)
open LowDimensionalTopology.ListedGroup

noncomputable section

namespace LowDimensionalTopology.Tower

variable {c : ℕ × List (List ℕ)}

/-- A sum over the weights of the point of a label. -/
theorem sum_labelPoint_mul {n v : ℕ} (hv : v ≤ n) (f : Fin (n + 1) → ℝ) :
    ∑ i, labelPoint n v i * f i = f ⟨v, Nat.lt_succ_of_le hv⟩ := by
  rw [Finset.sum_eq_single ⟨v, Nat.lt_succ_of_le hv⟩
    (fun i _ hi => by simp [labelPoint, show (i : ℕ) ≠ v from fun e => hi (Fin.ext e)]) (by simp)]
  simp [labelPoint]

/-- A map to the circle lifts on every face of the space. -/
theorem exists_face_lift (F : C(tetrahedraSpace c, Circle)) {m : List ℕ} (hm : m ∈ c.2) :
    ∃ φ : (Fin (c.1 + 1) → ℝ) → ℝ, ContinuousOn φ (faceSet c.1 m) ∧
      ∀ x (hx : x ∈ tetrahedraSpace c), x ∈ faceSet c.1 m → Circle.exp (φ x) = F ⟨x, hx⟩ := by
  classical
  set K := faceSet c.1 m
  have hKsub : K ⊆ tetrahedraSpace c := fun x hx =>
    mem_tetrahedraSpace.2 ⟨m, hm, mem_faceSet.1 hx⟩
  rcases K.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · exact ⟨0, continuousOn_const, fun x _ hxK => absurd hxK (by rw [h0]; exact notMem_empty x)⟩
  let f : (Fin (c.1 + 1) → ℝ) → ℂ := fun x =>
    if hx : x ∈ tetrahedraSpace c then (F ⟨x, hx⟩ : ℂ) else 1
  have hfc : ContinuousOn f K := by
    refine continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp
      (F.continuous.comp (continuous_inclusion hKsub))).congr fun x => ?_)
    simp only [f, Set.domRestrict_apply, dif_pos (hKsub x.2)]
    rfl
  have hKc : IsCompact K := by
    refine (isCompact_stdSimplex ℝ (Fin (c.1 + 1))).of_isClosed_subset ?_
      fun x hx => (mem_faceSet.1 hx).1
    rw [show K = stdSimplex ℝ (Fin (c.1 + 1)) ∩
        ⋂ (i : Fin (c.1 + 1)) (_ : (i : ℕ) ∉ m), {x | x i = 0} by ext x; simp [K, mem_faceSet]]
    exact (isClosed_stdSimplex ℝ _).inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const)
  obtain ⟨ψ, hψ, hψf⟩ := ContinuousLog.hasLogOn_of_isCompact_starConvex hKc
    ((convex_faceSet c.1 m) hx₀) hx₀ hfc fun x _ => by
      simp only [f]
      split_ifs with h
      · exact Circle.coe_ne_zero _
      · exact one_ne_zero
  refine ⟨fun x => (ψ x).im, Complex.continuous_im.comp_continuousOn hψ, fun x hx hxK => ?_⟩
  have h := hψf x hxK
  simp only [f, dif_pos hx] at h
  have hre : (ψ x).re = 0 := by
    have hn := congrArg (‖·‖) h
    simp only [Circle.norm_coe, Complex.norm_exp] at hn
    exact Real.exp_eq_one_iff _ |>.1 hn.symm
  refine Circle.ext ?_
  rw [Circle.coe_exp, h]
  congr 1
  apply Complex.ext <;> simp [hre]

/-- **The cocycle of a map to the circle.** -/
theorem exists_cocycle_of_circleMap (F : C(tetrahedraSpace c, Circle)) :
    ∃ z, IsListCocycle c z ∧ ∀ G : C(tetrahedraSpace c, Circle), IsCocycleMap c z G →
      ∃ θ : C(tetrahedraSpace c, ℝ), ∀ x, F x = G x * Circle.exp (θ x) := by
  classical
  choose! φ hφc hφ using fun m (hm : m ∈ c.2) => exists_face_lift F hm
  let P : ℕ → Fin (c.1 + 1) → ℝ := labelPoint c.1
  let a : ℕ → ℝ := fun v =>
    if hv : P v ∈ tetrahedraSpace c then Complex.arg (F ⟨P v, hv⟩ : ℂ) else 0
  have ha : ∀ m ∈ c.2, ∀ v ≤ c.1, v ∈ m → Circle.exp (φ m (P v)) = Circle.exp (a v) :=
    fun m hm v hv hvm => by
      have hvK := labelPoint_mem hv hvm
      have hmem : P v ∈ tetrahedraSpace c := mem_tetrahedraSpace.2 ⟨m, hm, mem_faceSet.1 hvK⟩
      rw [hφ m hm _ hmem hvK]
      simp [a, dif_pos hmem, Circle.exp_arg]
  have hdiff : ∀ m ∈ c.2, ∀ m' ∈ c.2, ∀ {x y : Fin (c.1 + 1) → ℝ},
      x ∈ faceSet c.1 m → y ∈ faceSet c.1 m → x ∈ faceSet c.1 m' → y ∈ faceSet c.1 m' →
      φ m x - φ m y = φ m' x - φ m' y := fun m hm m' hm' x y hx hy hx' hy' =>
    sub_eq_sub_of_exp_eq ((convex_faceSet c.1 m).inter (convex_faceSet c.1 m')).isPreconnected
      ((hφc m hm).mono inter_subset_left) ((hφc m' hm').mono inter_subset_right)
      (fun p hp => by
        have hps : p ∈ tetrahedraSpace c := mem_tetrahedraSpace.2 ⟨m, hm, mem_faceSet.1 hp.1⟩
        rw [hφ m hm p hps hp.1, hφ m' hm' p hps hp.2]) ⟨hx, hx'⟩ ⟨hy, hy'⟩
  have hk : ∀ x y, ∃ k : ℤ, ∀ m ∈ c.2, x ∈ m → y ∈ m → x ≤ c.1 → y ≤ c.1 →
      φ m (P y) - φ m (P x) = a y - a x + k * (2 * π) := fun x y => by
    by_cases h : SameMember c x y
    · obtain ⟨hx, hy, m, hm, hxm, hym⟩ := h
      obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (ha m hm x hx hxm)
      obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (ha m hm y hy hym)
      refine ⟨j - i, fun m' hm' hxm' hym' _ _ => ?_⟩
      rw [← hdiff m hm m' hm' (labelPoint_mem hy hym) (labelPoint_mem hx hxm)
        (labelPoint_mem hy hym') (labelPoint_mem hx hxm'), hi, hj]
      push_cast
      ring
    · exact ⟨0, fun m hm hxm hym hx hy => absurd ⟨hx, hy, m, hm, hxm, hym⟩ h⟩
  choose z hz using hk
  refine ⟨z, fun m hm x hx y hy w hw h1 h2 h3 => ?_, fun G hG => ?_⟩
  · have e1 := hz x y m hm hx hy h1 h2
    have e2 := hz y w m hm hy hw h2 h3
    have e3 := hz x w m hm hx hw h1 h3
    have h : ((z x y + z y w : ℤ) : ℝ) * (2 * π) = ((z x w : ℤ) : ℝ) * (2 * π) := by
      push_cast
      linarith
    exact_mod_cast mul_right_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) h
  -- the lift of the quotient on a member, from one of its labels
  let η : List ℕ → ℕ → (Fin (c.1 + 1) → ℝ) → ℝ := fun m o x =>
    φ m x - φ m (P o) + a o - 2 * π * ∑ v : Fin (c.1 + 1), x v * z o v
  have hη : ∀ m ∈ c.2, ∀ o ≤ c.1, o ∈ m →
      ContinuousOn (η m o) (faceSet c.1 m) ∧ (∀ v ≤ c.1, v ∈ m → η m o (P v) = a v) ∧
      ∀ x (hx : x ∈ tetrahedraSpace c), x ∈ faceSet c.1 m →
        G ⟨x, hx⟩ * Circle.exp (η m o x) = F ⟨x, hx⟩ := by
    intro m hm o ho hom
    refine ⟨?_, fun v hv hvm => ?_, fun x hx hxK => ?_⟩
    · exact (((hφc m hm).sub continuousOn_const).add continuousOn_const).sub
        (continuousOn_const.mul (continuous_finsetSum _ fun v _ =>
          (continuous_apply v).mul continuous_const).continuousOn)
    · simp only [η, P, sum_labelPoint_mul hv]
      linarith [hz o v m hm hom hvm ho hv]
    · rw [hG m hm ⟨o, Nat.lt_succ_of_le ho⟩ hom ⟨x, hx⟩ fun i hi => (mem_faceSet.1 hxK).2 i hi,
        ← Circle.exp_add]
      simp only [η, add_sub_cancel]
      rw [Circle.exp_add, Circle.exp_sub, ha m hm o ho hom, div_mul_cancel, hφ m hm x hx hxK]
  let T : tetrahedraSpace c → ℝ := fun x =>
    if h : ∃ m o, m ∈ c.2 ∧ o ∈ m ∧ o ≤ c.1 ∧ x.1 ∈ faceSet c.1 m then
      η h.choose h.choose_spec.choose x.1 else 0
  have hT : ∀ m ∈ c.2, ∀ o ≤ c.1, o ∈ m → ∀ x : tetrahedraSpace c, x.1 ∈ faceSet c.1 m →
      T x = η m o x.1 := fun m hm o ho hom x hx => by
    have h : ∃ m o, m ∈ c.2 ∧ o ∈ m ∧ o ≤ c.1 ∧ x.1 ∈ faceSet c.1 m := ⟨m, o, hm, hom, ho, hx⟩
    simp only [T, dif_pos h]
    obtain ⟨hm', hom', ho', hx'⟩ := h.choose_spec.choose_spec
    set m' := h.choose
    set o' := h.choose_spec.choose
    obtain ⟨v, hv⟩ : ∃ v : Fin (c.1 + 1), x.1 v ≠ 0 := by
      by_contra! h0
      simpa [h0] using (mem_faceSet.1 hx).1.2
    have hvm : ∀ {n : List ℕ}, x.1 ∈ faceSet c.1 n → (v : ℕ) ∈ n := fun hn =>
      by_contra fun hn' => hv ((mem_faceSet.1 hn).2 v hn')
    have hvn : (v : ℕ) ≤ c.1 := Nat.lt_succ_iff.1 v.isLt
    have hd := sub_eq_sub_of_exp_eq
      ((convex_faceSet c.1 m).inter (convex_faceSet c.1 m')).isPreconnected
      (((hη m' hm' o' ho' hom').1).mono inter_subset_right)
      (((hη m hm o ho hom).1).mono inter_subset_left)
      (fun p hp => by
        have hps : p ∈ tetrahedraSpace c := mem_tetrahedraSpace.2 ⟨m, hm, mem_faceSet.1 hp.1⟩
        exact mul_left_cancel (((hη m' hm' o' ho' hom').2.2 p hps hp.2).trans
          ((hη m hm o ho hom).2.2 p hps hp.1).symm))
      ⟨hx, hx'⟩ ⟨labelPoint_mem hvn (hvm hx), labelPoint_mem hvn (hvm hx')⟩
    linarith [(hη m' hm' o' ho' hom').2.1 v hvn (hvm hx'), (hη m hm o ho hom).2.1 v hvn (hvm hx)]
  have hnon : ∀ (m : List ℕ) (x : Fin (c.1 + 1) → ℝ), x ∈ faceSet c.1 m →
      ∃ o ≤ c.1, o ∈ m := fun m x hx => by
    obtain ⟨v, hv⟩ : ∃ v : Fin (c.1 + 1), x v ≠ 0 := by
      by_contra! h0
      simpa [h0] using (mem_faceSet.1 hx).1.2
    exact ⟨v, Nat.lt_succ_iff.1 v.isLt, by_contra fun h => hv ((mem_faceSet.1 hx).2 v h)⟩
  let S : {m // m ∈ c.2} → Set (tetrahedraSpace c) := fun m => {x | x.1 ∈ faceSet c.1 m.1}
  have hS : ∀ m, IsClosed (S m) := fun m => by
    rw [show S m = ⋂ (i : Fin (c.1 + 1)) (_ : (i : ℕ) ∉ m.1), {x | x.1 i = 0} by
      ext x
      simp only [S, mem_ofPred_eq, mem_faceSet, mem_iInter]
      exact ⟨fun h => h.2, fun h => ⟨(mem_tetrahedraSpace.1 x.2).choose_spec.2.1, h⟩⟩]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  have hTc : Continuous T := (locallyFinite_of_finite S).continuous
    (eq_univ_of_forall fun x => by
      obtain ⟨m, hm, hx⟩ := mem_tetrahedraSpace.1 x.2
      exact mem_iUnion.2 ⟨⟨m, hm⟩, mem_faceSet.2 hx⟩) hS fun m x hx => by
    obtain ⟨o, ho, hom⟩ := hnon m.1 x.1 hx
    exact (((hη m.1 m.2 o ho hom).1.comp continuous_subtype_val.continuousOn fun y hy => hy).congr
      fun y hy => hT m.1 m.2 o ho hom y hy) x hx
  refine ⟨⟨T, hTc⟩, fun x => ?_⟩
  obtain ⟨m, hm, hx⟩ := mem_tetrahedraSpace.1 x.2
  obtain ⟨o, ho, hom⟩ := hnon m x.1 (mem_faceSet.2 hx)
  show F x = G x * Circle.exp (T x)
  rw [hT m hm o ho hom x (mem_faceSet.2 hx)]
  exact ((hη m hm o ho hom).2.2 x.1 x.2 (mem_faceSet.2 hx)).symm

/-- **Maps that differ by a lifted one have one class.** -/
theorem cocycleWalkSum_eq_of_exp {z z' : ℕ → ℕ → ℤ} (hz : IsListCocycle c z)
    (hz' : IsListCocycle c z') {G G' : C(tetrahedraSpace c, Circle)}
    (hG : IsCocycleMap c z G) (hG' : IsCocycleMap c z' G') (θ : C(tetrahedraSpace c, ℝ))
    (hθ : ∀ x, G x = G' x * Circle.exp (θ x)) {u : ℕ} {l : List ℕ} (hl : isWalk c u u l) :
    cocycleWalkSum z l = cocycleWalkSum z' l := by
  classical
  let f : ℕ → ℝ := fun v =>
    if hv : labelPoint c.1 v ∈ tetrahedraSpace c then θ ⟨_, hv⟩ / (2 * π) else 0
  let θ₀ : (Fin (c.1 + 1) → ℝ) → ℝ := fun x =>
    if hx : x ∈ tetrahedraSpace c then θ ⟨x, hx⟩ else 0
  have hstep : ∀ x y, SameMember c x y → ((z x y - z' x y : ℤ) : ℝ) = f y - f x := by
    rintro x y ⟨hx, hy, m, hm, hxm, hym⟩
    have hsub : faceSet c.1 m ⊆ tetrahedraSpace c := fun p hp =>
      mem_tetrahedraSpace.2 ⟨m, hm, mem_faceSet.1 hp⟩
    have hθc : ContinuousOn θ₀ (faceSet c.1 m) :=
      continuousOn_iff_continuous_domRestrict.2 (
        (θ.continuous.comp (continuous_inclusion hsub)).congr
        fun p => by
          simp only [θ₀, Set.domRestrict_apply, dif_pos (hsub p.2), Function.comp_apply,
            Set.inclusion])
    have hd := sub_eq_sub_of_exp_eq (convex_faceSet c.1 m).isPreconnected hθc
      (θ' := fun p => 2 * π * ∑ v : Fin (c.1 + 1), p v * ((z x v : ℝ) - z' x v))
      ((continuous_const.mul (continuous_finsetSum _ fun v _ =>
        (continuous_apply v).mul continuous_const)).continuousOn) (fun p hp => by
        have h := hθ ⟨p, hsub hp⟩
        rw [hG m hm ⟨x, Nat.lt_succ_of_le hx⟩ hxm ⟨p, hsub hp⟩
            fun i hi => (mem_faceSet.1 hp).2 i hi,
          hG' m hm ⟨x, Nat.lt_succ_of_le hx⟩ hxm ⟨p, hsub hp⟩
            fun i hi => (mem_faceSet.1 hp).2 i hi] at h
        simp only [θ₀, dif_pos (hsub hp), mul_sub, Finset.sum_sub_distrib, Circle.exp_sub]
        rw [eq_div_iff_mul_eq', mul_comm]
        exact h.symm) (labelPoint_mem hy hym) (labelPoint_mem hx hxm)
    simp only [θ₀, dif_pos (hsub (labelPoint_mem hy hym)),
      dif_pos (hsub (labelPoint_mem hx hxm)), sum_labelPoint_mul hy,
      sum_labelPoint_mul hx] at hd
    rw [hz.self_eq_zero ⟨hx, hx, m, hm, hxm, hxm⟩,
      hz'.self_eq_zero ⟨hx, hx, m, hm, hxm, hxm⟩] at hd
    simp only [f, dif_pos (hsub (labelPoint_mem hy hym)),
      dif_pos (hsub (labelPoint_mem hx hxm))]
    push_cast at hd ⊢
    field_simp
    linarith
  have hcast : ∀ l : List ℕ, cocycleWalkSum (fun x y => ((z x y - z' x y : ℤ) : ℝ)) l =
      ((cocycleWalkSum z l - cocycleWalkSum z' l : ℤ) : ℝ) := fun l => by
    induction l with
    | nil => simp [cocycleWalkSum]
    | cons x t ih =>
      cases t with
      | nil => simp [cocycleWalkSum]
      | cons y r =>
        simp only [cocycleWalkSum] at ih ⊢
        rw [ih]
        push_cast
        ring
  have h := walkSum_eq_sub (f := f) hstep hl
  rw [hcast, sub_self, Int.cast_eq_zero] at h
  omega

end LowDimensionalTopology.Tower
