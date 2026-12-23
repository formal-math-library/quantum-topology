/-
The quantum bracelet of a lamination is the class of Muller of its weighted points.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.BandLift

/-!
# The bracelet class of a lamination

A homomorphism from the algebra of links to the skein algebra which sends a link to the class of
its lifts sends the quantum bracelet of a lamination to the bracelet class of the weighted
points of the lamination: the classes of the bands, the powers of `v` of their ends and the
twists of the pairs of curves give the twisted product of the factors, in any order.

## Main results

* `Canon.MarkedSurface.IntegerLamination.exists_isBandOver`: bands over the curves exist;
* `Canon.MarkedSurface.IntegerLamination.isBraceletClass_weightedImage`.
-/

noncomputable section

open Set Polynomial
open scoped Manifold ContDiff

namespace Skein

/-- A parametrisation of a tangle with its bands counted by equal numbers. -/
lemma IsTangleParam.of_card_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] {P : Set S} {n m n' m' : ℕ} (hn : n = n') (hm : m = m')
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I P c a) :
    IsTangleParam I P (fun i => c (Fin.cast hn.symm i)) fun j => a (Fin.cast hm.symm j) := by
  subst hn hm
  exact h

end Skein

namespace Canon.MarkedSurface

open _root_.Skein.MullerSkein.IsQuantumBracelet
open ShiftBoxes (loopOf arcOf LoopIndex ArcIndex)

variable {S : MarkedSurface}

/-- Powers of a unit come out of an ordered product. -/
lemma prod_map_zpow_smul {ι R A : Type*} [CommRing R] [Ring A] [Algebra R A] (v : Rˣ)
    (f : ι → ℤ) (g : ι → A) (l : List ι) :
    (l.map fun j => ((v ^ f j : Rˣ) : R) • g j).prod =
      ((v ^ (l.map f).sum : Rˣ) : R) • (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, zpow_add, Units.val_mul,
      smul_mul_smul_comm]

namespace IntegerLamination

variable (X : IntegerLamination S)

/-- A band stands over every curve of a lamination. -/
theorem exists_isBandOver (hS : S.BoundaryMarked) (i : Fin X.numCurves) :
    ∃ (γ : ℝ → S.carrier) (η : ℝ → ℝ) (r : ℝ)
      (T : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier)),
      γ '' Icc 0 1 = X.component i ∧ IsBandOver T γ η r := by
  obtain ⟨G, -, r, H⟩ := Link.exists_isLiftHeight hS (X.componentLink i)
  set h := fieldHeight G (X.componentLink i)
  refine ⟨X.curve i, h (0 : Fin 1), r, liftTangle hS H, ?_, H.width_pos, fun t ht t' ht' e => ?_,
    ?_, ?_⟩
  · cases hi : X.isArc i
    · have hr : X.curve i '' Icc 0 1 = range (X.curve i) := by
        simpa using (X.isTransverse.periodic hi).image_Icc one_pos 0
      rw [hr]
      simp [CurveDiagram.component, paramDomain, hi]
    · simp [CurveDiagram.component, paramDomain, hi]
  · cases hi : X.isArc i
    · obtain ⟨k, hk⟩ :=
        (X.isIrreducible.1 i i t (by rw [hi]; trivial) t' (by rw [hi]; trivial) e).2
      have h1 : (k : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith [ht.1, ht'.2]
      have h2 : ((-2 : ℤ) : ℝ) < k := by push_cast; linarith [ht.2, ht'.1]
      rw [Int.cast_lt] at h1 h2
      rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl | rfl | rfl
      · exact .inr (.inr ⟨by push_cast at hk; linarith [ht.2, ht'.1],
          by push_cast at hk; linarith [ht.2, ht'.1]⟩)
      · exact .inl (by simpa using hk.symm)
      · exact .inr (.inl ⟨by push_cast at hk; linarith [ht.1, ht'.2],
          by push_cast at hk; linarith [ht.1, ht'.2]⟩)
    · have hinner : ∀ {s u : ℝ}, s ∈ Ioo (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
          X.curve i s = X.curve i u → s = u := fun {s u} hs hu e => by
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu'
        · exact absurd (e ▸ X.isTransverse.end_mem_marked hi false)
            (X.isTransverse.notMem_marked (by rw [hi]; exact hs))
        · exact absurd (e ▸ X.isTransverse.end_mem_marked hi true)
            (X.isTransverse.notMem_marked (by rw [hi]; exact hs))
        · obtain ⟨-, k, hk⟩ :=
            X.isIrreducible.1 i i s (by rw [hi]; exact hs) u (by rw [hi]; exact hu') e
          have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hu'.2, hs.1]
          have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hu'.1, hs.2]
          rw [Int.cast_lt] at h1 h2
          simp [hk, show k = 0 by omega]
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht1 <;>
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht' with rfl | rfl | ht2
      all_goals first
        | exact .inl rfl
        | exact .inr (.inl ⟨rfl, rfl⟩)
        | exact .inr (.inr ⟨rfl, rfl⟩)
        | exact .inl (hinner ht1 ht' e)
        | exact .inl (hinner ht2 ht e.symm).symm
  · ext p
    rw [mem_liftTangle_iff]
    constructor
    · rintro ⟨a, t, ht, s, hs, rfl⟩
      obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      cases hi : X.isArc i
      · refine ⟨(Int.fract t, s), ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hs⟩, ?_⟩
        have hp : ∀ {Z : Type} {f : ℝ → Z}, Function.Periodic f 1 → f (Int.fract t) = f t :=
          fun {Z f} hf => by
            have := hf.sub_int_mul_eq (x := t) ⌊t⌋
            rwa [mul_one] at this
        simp only [_root_.Skein.verticalBand, liftBand, hp (X.isTransverse.periodic hi),
          hp (H.periodic (0 : Fin 1) hi)]
        rfl
      · rw [show (X.componentLink i).isArc (0 : Fin 1) = X.isArc i from rfl, hi] at ht
        exact ⟨(t, s), ⟨ht, hs⟩, rfl⟩
    · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      refine ⟨(0 : Fin 1), t, ?_, s, hs, rfl⟩
      show t ∈ paramDomain (X.isArc i)
      cases X.isArc i
      exacts [trivial, ht]
  · have hsub : ∀ a, _root_.Skein.verticalBand ((X.componentLink i).curve a) (h a) r =
        _root_.Skein.verticalBand (X.curve i) (h (0 : Fin 1)) r := fun a => by
      obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
    cases hi : X.isArc i
    · left
      have h0 : Fintype.card (ArcIndex (X.componentLink i)) = 0 :=
        Fintype.card_eq_zero_iff.2 ⟨fun y =>
          Bool.false_ne_true (hi.symm.trans y.2)⟩
      have h1 : Fintype.card (LoopIndex (X.componentLink i)) = 1 :=
        Fintype.card_eq_one_iff.2 ⟨⟨(0 : Fin 1), hi⟩,
          fun y => Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)⟩
      convert _root_.Skein.IsTangleParam.of_card_eq h1 h0 (H.isTangleParam hS) using 1
      funext j
      exact (hsub _).symm
    · right
      have h0 : Fintype.card (LoopIndex (X.componentLink i)) = 0 :=
        Fintype.card_eq_zero_iff.2 ⟨fun y =>
          Bool.false_ne_true (y.2.symm.trans hi)⟩
      have h1 : Fintype.card (ArcIndex (X.componentLink i)) = 1 :=
        Fintype.card_eq_one_iff.2 ⟨⟨(0 : Fin 1), hi⟩,
          fun y => Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)⟩
      convert _root_.Skein.IsTangleParam.of_card_eq h0 h1 (H.isTangleParam hS) using 1
      funext j
      exact (hsub _).symm

variable {R : Type*} [CommRing R] {v : Rˣ}

/-- **The quantum bracelet of a lamination is the class of Muller of its weighted points**, read
through a homomorphism which sends a link to the class of its lifts. -/
theorem isBraceletClass_weightedImage (hS : S.BoundaryMarked)
    (hex : HasLiftExchange hS (_root_.Manifold.Orientation.ofOther S.orientation) v)
    (ψ : MullerAlgebra S R v →ₐ[R] _root_.Skein.MullerSkein
      (_root_.Manifold.Orientation.ofOther S.orientation) (S.marked : Set S.carrier) R (v ^ 2))
    (hψ : ∀ L, ψ (MullerAlgebra.mk R v L) =
      liftValue hS (_root_.Manifold.Orientation.ofOther S.orientation) v L)
    (hne : ∀ i j, i ≠ j → ¬ _root_.MarkedSurface.AmbientIsotopic (S.marked : Set S.carrier)
      (X.component i) (X.component j)) :
    _root_.Skein.MullerSkein.IsBraceletClass
      (_root_.Manifold.Orientation.ofOther S.orientation) (S.marked : Set S.carrier) R v
      X.weightedImage (ψ (X.quantumBracelet R v)) := by
  classical
  refine ⟨⟨by simp, S.marked.finite_toSet, hS⟩, X.isIntegerLamination_weightedImage hne, ?_, ?_⟩
  · choose γ η r T hγ hT using X.exists_isBandOver hS
    refine ⟨_, _, X.numCurves, X.component, γ, η, r, T, ?_, fun i => ⟨hγ i, hT i⟩, rfl, rfl⟩
    refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 X.component_injective)
      (Finset.nodup_toList _)).2 fun C => ?_
    simp [List.mem_ofFn, support_weightedImage]
  rintro n y ⟨k, C, γ, η, r, T, hperm, hC, rfl, rfl⟩
  have hmem : ∀ j, ∃ i, C j = X.component i := fun j => by
    have h := hperm.mem_iff.1 (List.mem_ofFn.2 ⟨j, rfl⟩)
    rw [Finset.mem_toList, support_weightedImage, Finset.mem_image] at h
    obtain ⟨i, -, hi⟩ := h
    exact ⟨i, hi.symm⟩
  choose e he using hmem
  obtain rfl : C = fun j => X.component (e j) := funext he
  have he' : Function.Injective e := fun a b h =>
    List.nodup_ofFn.1 (hperm.nodup_iff.2 (Finset.nodup_toList _)) (congrArg X.component h)
  have hperm' : (List.ofFn (id : Fin X.numCurves → _)).Perm (List.ofFn e) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 Function.injective_id)
      (List.nodup_ofFn.2 he')).2 fun i => ?_
    simp only [List.mem_ofFn]
    refine ⟨fun _ => ?_, fun _ => ⟨i, rfl⟩⟩
    have h : X.component i ∈ X.weightedImage.support.toList := by
      simp [support_weightedImage]
    obtain ⟨j, hj⟩ := List.mem_ofFn.1 (hperm.mem_iff.2 h)
    exact ⟨j, X.component_injective hj⟩
  set p : ℕ → R[X] := fun a => Chebyshev.C R a
  have hfac : ∀ j, (if X.component (e j) ∩ (S.marked : Set S.carrier) = ∅ then
      aeval (_root_.Skein.MullerSkein.mk (_root_.Manifold.Orientation.ofOther S.orientation)
        _ R (v ^ 2) (T j))
        (Chebyshev.C R (X.weightedImage (X.component (e j)) : ℕ))
      else _root_.Skein.MullerSkein.mk (_root_.Manifold.Orientation.ofOther S.orientation)
        _ R (v ^ 2) (T j) ^
        X.weightedImage (X.component (e j))) =
      ((v ^ (-((X.weight (e j) : ℤ) * selfExponent
          (_root_.Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) (γ j) (η j))) :
        Rˣ) : R) • ψ (X.factor p (e j)) := fun j => by
    have hmk := mk_eq_smul_liftValue (R := R) hS hex (hC j).2 (hC j).1
    rw [← hψ] at hmk
    rw [weightedImage_component, factor]
    cases hi : X.isArc (e j)
    · have hself : selfExponent (_root_.Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) (γ j) (η j) = 0 :=
        if_neg fun h => notMem_marked_of_loop hi (hC j).1 (by simp) h.1
      have hdisj : X.component (e j) ∩ (S.marked : Set S.carrier) = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => Bool.false_ne_true (hi.symm.trans
          (X.eq_endParam_of_mem_component (e j) hx.1 hx.2).1)
      rw [if_pos hdisj, hself, mul_zero, neg_zero, zpow_zero, Units.val_one, one_smul, cond_false,
        ← aeval_algHom_apply]
      rw [hself, neg_zero, zpow_zero, Units.val_one, one_smul] at hmk
      rw [hmk]
    · have hne' : X.component (e j) ∩ (S.marked : Set S.carrier) ≠ ∅ :=
        Set.nonempty_iff_ne_empty.1 ⟨X.curve (e j) (endParam false),
          mem_image_of_mem _ (by rw [hi]; exact endParam_mem_paramDomain false),
          X.isTransverse.end_mem_marked hi false⟩
      rw [if_neg hne', hmk, cond_true, smul_pow, ← map_pow, map_pow (aeval _), aeval_X]
      congr 1
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
      congr 2
      ring
  have hexp : exponent (_root_.Manifold.Orientation.ofOther S.orientation)
      (S.marked : Set S.carrier)
      (fun j => (X.weightedImage (X.component (e j)) : ℤ)) γ η =
      ∑ j, (X.weight (e j) : ℤ) * selfExponent (_root_.Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) (γ j) (η j) -
        pairSum (fun a b => (X.weight a * X.weight b : ℤ) * X.pairTwist a b) (List.ofFn e) := by
    rw [exponent, pairSum_ofFn, Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => by rw [weightedImage_component])
      (Finset.sum_congr rfl fun a _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [weightedImage_component, weightedImage_component,
      crossExponent_eq hS (he'.ne (Finset.mem_Ioi.1 hb).ne) (hC a).2 (hC a).1 (hC b).2 (hC b).1]
    ring
  simp only [hfac]
  rw [quantumBracelet, X.quantumProduct_eq_pairSum,
    twisted_prod_eq_of_perm _ (X.factor p) (fun a b hab => X.factor_mul_factor hS p hab)
      (fun a b hab => by rw [X.pairTwist_swap hS hab]; ring) hperm',
    map_smul, map_list_prod, List.map_map, List.map_ofFn, hexp]
  rw [show (List.ofFn fun j => ((v ^ (-((X.weight (e j) : ℤ) *
      selfExponent (_root_.Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) (γ j) (η j))) : Rˣ) : R) • ψ (X.factor p (e j))) =
    (List.ofFn id).map fun j => ((v ^ (-((X.weight (e j) : ℤ) *
      selfExponent (_root_.Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) (γ j) (η j))) : Rˣ) : R) • ψ (X.factor p (e j)) by
    rw [List.map_ofFn]; rfl, prod_map_zpow_smul, List.map_ofFn, List.map_ofFn, List.sum_ofFn,
    smul_smul, ← Units.val_mul, ← zpow_add]
  simp only [Function.comp_def, id, Finset.sum_neg_distrib, sub_eq_add_neg]
  congr 3
  ring

end IntegerLamination

end Canon.MarkedSurface

end
