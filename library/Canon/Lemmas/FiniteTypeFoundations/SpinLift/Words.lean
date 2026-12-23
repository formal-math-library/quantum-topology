/-
The spins of sequences of exchanges of neighbours in an ordered basis.
-/
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.Frames
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Instances.Matrix

/-!
# Spins of exchanges

A sequence of exchanges of neighbours in an ordered basis gives a product of unit spacelike
vectors that carries the frame of the basis to that of the reordered basis. Two sequences with the
same reordering and parities give products that differ by one sign for all bases whose first three
vectors lie in the open cone: the sign is invariant under isometries, and the bases with a given
frame form a convex set.

## Main results

* `FiniteTypeFoundations.SpinLift.transports_wordProd`
* `FiniteTypeFoundations.SpinLift.exists_wordProd_eq_smul`
-/

noncomputable section

open Hyperbolic.SiteCells
open scoped Topology

namespace FiniteTypeFoundations.SpinLift

/-- The reordering of a sequence of exchanges. -/
def wordPerm : List (Fin 3) → Equiv.Perm (Fin 4)
  | [] => 1
  | p :: w => adjacentSwap p * wordPerm w

/-- The reordering of a joined sequence. -/
theorem wordPerm_append (w u : List (Fin 3)) : wordPerm (w ++ u) = wordPerm w * wordPerm u := by
  induction w with
  | nil => rw [List.nil_append, wordPerm, one_mul]
  | cons p w ih => rw [List.cons_append, wordPerm, ih, wordPerm, mul_assoc]

/-- No reordering along the sequence puts the last vector first. -/
def IsValidWord (w : List (Fin 3)) : Prop :=
  ∀ n ∈ List.range (w.length + 1), wordPerm (w.take n) 0 ≠ 3

instance : DecidablePred IsValidWord := fun _ => inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- The product of the vectors of a sequence of exchanges. -/
def wordProd : List (Fin 3) → (Fin 4 → Space) → Cl
  | [], _ => 1
  | p :: w, v => wordProd w (v ∘ adjacentSwap p) * vec (normal v p)

/-- The product in the opposite order. -/
def wordInv : List (Fin 3) → (Fin 4 → Space) → Cl
  | [], _ => 1
  | p :: w, v => vec (normal v p) * wordInv w (v ∘ adjacentSwap p)

/-- All reorderings along the sequence are good. -/
def Along (w : List (Fin 3)) (v : Fin 4 → Space) : Prop :=
  ∀ n, IsGood (v ∘ wordPerm (w.take n))

/-- An ordered basis whose first three vectors lie in the open cone. -/
structure IsBase (v : Fin 4 → Space) : Prop where
  linearIndependent : LinearIndependent ℝ v
  future : ∀ i, i ≠ 3 → v i ∈ future

/-- A valid sequence is good along any base. -/
theorem IsValidWord.along {w : List (Fin 3)} (hw : IsValidWord w) {v : Fin 4 → Space}
    (hv : IsBase v) : Along w v := fun n => by
  refine ⟨hv.linearIndependent.comp _ (Equiv.injective _), hv.future _ ?_⟩
  rcases le_or_gt n w.length with h | h
  · exact hw n (List.mem_range.2 (by omega))
  · rw [List.take_of_length_le h.le, ← List.take_length (l := w)]
    exact hw _ (List.mem_range.2 (by omega))

/-- The first basis of a good sequence is good. -/
theorem Along.head {w : List (Fin 3)} {v : Fin 4 → Space} (h : Along w v) : IsGood v := h 0

/-- The rest of a good sequence is good. -/
theorem Along.tail {p : Fin 3} {w : List (Fin 3)} {v : Fin 4 → Space} (h : Along (p :: w) v) :
    Along w (v ∘ adjacentSwap p) := fun n => h (n + 1)

/-- The product of a joined sequence. -/
theorem wordProd_append (w u : List (Fin 3)) (v : Fin 4 → Space) :
    wordProd (w ++ u) v = wordProd u (v ∘ wordPerm w) * wordProd w v := by
  induction w generalizing v with
  | nil => simp [wordProd, wordPerm]
  | cons p w ih =>
    rw [List.cons_append, wordProd, ih, wordProd, mul_assoc]
    rfl

/-- **The product carries the frame to the frame of the reordered basis.** -/
theorem transports_wordProd :
    ∀ {w : List (Fin 3)} {v : Fin 4 → Space}, Along w v →
      Transports (w.length : ZMod 2) (wordProd w v) (frame v) (frame (v ∘ wordPerm w))
  | [], v, _ => by simpa [wordProd, wordPerm] using transports_one (frame v)
  | p :: w, v, h => by
    obtain ⟨hn, he⟩ := frame_comp_adjacentSwap h.head h.tail.head
    have h1 := transports_vec hn (frame v)
    rw [← he] at h1
    simpa [wordProd, wordPerm, Function.comp_assoc] using h1.trans (transports_wordProd h.tail)

/-- The product in the opposite order is the inverse. -/
theorem wordProd_mul_wordInv :
    ∀ {w : List (Fin 3)} {v : Fin 4 → Space}, Along w v →
      wordProd w v * wordInv w v = 1 ∧ wordInv w v * wordProd w v = 1
  | [], v, _ => ⟨mul_one 1, mul_one 1⟩
  | p :: w, v, h => by
    obtain ⟨hn, -⟩ := frame_comp_adjacentSwap h.head h.tail.head
    obtain ⟨h1, h2⟩ := wordProd_mul_wordInv h.tail
    have hsq : vec (normal v p) * vec (normal v p) = 1 := by
      rw [vec_mul_self, hn, neg_neg, one_smul]
    exact ⟨by rw [wordProd, wordInv, mul_assoc, ← mul_assoc (vec _), hsq, one_mul, h1],
      by rw [wordProd, wordInv, mul_assoc, ← mul_assoc (wordInv w _), h2, one_mul, hsq]⟩

/-- An isometry of the cone with a spin that conjugates as it acts. -/
structure Intertwines (ε : ZMod 2) (X : Cl) (L : Space →ₗ[ℝ] Space) : Prop where
  isPin : IsPin ε X
  polar_map : ∀ x y, polar (L x) (L y) = polar x y
  map_future : ∀ x ∈ future, L x ∈ future
  mul_vec : ∀ x, X * vec x = sgn ε • (vec (L x) * X)

namespace Intertwines

variable {ε : ZMod 2} {X : Cl} {L : Space →ₗ[ℝ] Space} (hL : Intertwines ε X L)
include hL

/-- The determinant is preserved. -/
theorem quad_map (x : Space) : quad (L x) = quad x := by
  have := hL.polar_map x x
  rw [polar_self, polar_self] at this
  linarith

/-- The map is injective. -/
theorem injective : Function.Injective L := fun x y h => by
  refine sub_eq_zero.1 (eq_zero_of_forall_polar_eq_zero fun z => ?_)
  rw [← hL.polar_map, map_sub, h, sub_self, map_zero, LinearMap.zero_apply]

/-- Good bases go to good bases. -/
theorem isGood {v : Fin 4 → Space} (hv : IsGood v) : IsGood (L ∘ v) :=
  ⟨hv.linearIndependent.map' L (LinearMap.ker_eq_bot.2 hL.injective), hL.map_future _ hv.future⟩

/-- Frames go to frames. -/
theorem frame_comp {v : Fin 4 → Space} (hv : IsGood v) : frame (L ∘ v) = L ∘ frame v := by
  have hf := isAdapted_frame hv.linearIndependent hv.future
  refine (IsAdapted.unique ?_
    (isAdapted_frame (hL.isGood hv).linearIndependent (hL.isGood hv).future))
  refine ⟨⟨hL.map_future _ hf.isFrame.future, fun i => (hL.quad_map _).trans
    (hf.isFrame.quad_eq i), fun i j h => (hL.polar_map _ _).trans
    (hf.isFrame.polar_eq_zero i j h)⟩, fun r q h => (hL.polar_map _ _).trans (hf.perp r q h),
    fun q => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, hL.polar_map]
  exact hf.pos q

/-- The vectors of exchanges go to those of the images. -/
theorem normal_comp {v : Fin 4 → Space} {p : Fin 3} (hv : IsGood v)
    (hv' : IsGood (v ∘ adjacentSwap p)) : normal (L ∘ v) p = L (normal v p) := by
  rw [normal, normal, hL.frame_comp hv, Function.comp_assoc, hL.frame_comp hv']
  simp only [Function.comp_apply, unitSpace, map_smul, map_sub]
  rw [← map_sub, hL.quad_map]

/-- Products of sequences are conjugated. -/
theorem mul_wordProd :
    ∀ {w : List (Fin 3)} {v : Fin 4 → Space}, Along w v →
      X * wordProd w v = sgn (ε * (w.length : ZMod 2)) • (wordProd w (L ∘ v) * X) ∧
        X * wordInv w v = sgn (ε * (w.length : ZMod 2)) • (wordInv w (L ∘ v) * X)
  | [], v, _ => by simp [wordProd, wordInv, sgn]
  | p :: w, v, h => by
    have hn := hL.normal_comp h.head h.tail.head
    obtain ⟨h1, h2⟩ := mul_wordProd h.tail
    rw [wordProd, wordProd, wordInv, wordInv, hn, List.length_cons, Nat.cast_succ, mul_add, mul_one,
      sgn_add, Function.comp_assoc]
    constructor
    · rw [← mul_assoc, h1, smul_mul_assoc, mul_assoc, hL.mul_vec, mul_smul_comm, smul_smul,
        mul_assoc]
    · rw [← mul_assoc, hL.mul_vec, smul_mul_assoc, mul_assoc, h2, mul_smul_comm, smul_smul,
        mul_comm (sgn ε), mul_assoc]

end Intertwines

/-- A vector of positive determinant on the side of a vector of the open cone is in the cone. -/
theorem mem_future_of_polar_pos {P x : Space} (hP : P ∈ future) (hq : 0 < quad x)
    (h : 0 < polar P x) : x ∈ future := by
  refine ⟨?_, hq⟩
  by_contra hx
  have hn : -x ∈ future := by
    refine ⟨?_, by rw [← neg_one_smul ℝ x, quad_smul]; linarith⟩
    rcases (not_lt.1 hx).lt_or_eq with h' | h'
    · simpa using h'
    · rw [quad, h', zero_mul] at hq
      linarith [Complex.normSq_nonneg x.2.2]
  have := polar_pos hP (future_subset_causal hn) fun e => zero_notMem_future (e ▸ hn)
  rw [map_neg] at this
  linarith

/-- The reflection as a linear map. -/
def reflectHom (n : Space) : Space →ₗ[ℝ] Space :=
  LinearMap.id + (LinearMap.smulRight (polar.flip n) n)

/-- The value of the reflection map. -/
theorem reflectHom_apply (n x : Space) : reflectHom n x = reflect n x := rfl

/-- The reflection of the difference of two vectors, one fixed vector of the cone being orthogonal
to the difference, composes with an isometry. -/
theorem Intertwines.reflect_comp {ε : ZMod 2} {X : Cl} {L : Space →ₗ[ℝ] Space}
    (hL : Intertwines ε X L) {n P : Space} (hn : quad n = -1) (hP : P ∈ future)
    (hPn : polar P n = 0) : Intertwines (1 + ε) (vec n * X) (reflectHom n ∘ₗ L) := by
  refine ⟨(isPin_vec hn).mul hL.isPin, fun x y => by
    simp only [LinearMap.comp_apply, reflectHom_apply, polar_reflect hn, hL.polar_map],
    fun x hx => ?_, fun x => ?_⟩
  · have hf := hL.map_future x hx
    rw [LinearMap.comp_apply, reflectHom_apply]
    refine mem_future_of_polar_pos hP ?_ ?_
    · have := polar_reflect hn (L x) (L x)
      rw [polar_self, polar_self] at this
      linarith [hf.2]
    · have e : polar P (reflect n (L x)) = polar P (L x) := by
        rw [reflect, map_add, map_smul, hPn, smul_zero, add_zero]
      rw [e]
      exact polar_pos hP (future_subset_causal hf) fun e => zero_notMem_future (e ▸ hf)
  · rw [mul_assoc, hL.mul_vec, mul_smul_comm, ← mul_assoc, vec_mul_vec_eq_neg hn,
      LinearMap.comp_apply, reflectHom_apply, neg_mul, mul_assoc, sgn_add, mul_comm, mul_smul]
    simp [sgn]

/-- The standard frame. -/
def stdFrame : Fin 4 → Space := ![(1, 1, 0), (1, -1, 0), (0, 0, 1), (0, 0, Complex.I)]

/-- The standard frame is a frame. -/
theorem isFrame_stdFrame : IsFrame stdFrame := by
  refine ⟨⟨by simp [stdFrame], by simp [stdFrame, quad]⟩, fun i => ?_, fun i j h => ?_⟩
  · fin_cases i <;> simp [stdFrame, quad, eta]
  · fin_cases i <;> fin_cases j <;> simp at h <;> simp [stdFrame, polar_apply]

/-- An isometry with a spin carries any frame to the standard one. -/
theorem exists_intertwines {f : Fin 4 → Space} (hf : IsFrame f) :
    ∃ ε X L, Intertwines ε X L ∧ ∀ i, L (f i) = stdFrame i := by
  suffices ∀ k : ℕ, k ≤ 4 →
      ∃ ε X L, Intertwines ε X L ∧ ∀ i : Fin 4, (i : ℕ) < k → L (f i) = stdFrame i by
    obtain ⟨ε, X, L, hL, h⟩ := this 4 le_rfl
    exact ⟨ε, X, L, hL, fun i => h i i.2⟩
  intro k hk
  induction k with
  | zero =>
    exact ⟨0, 1, LinearMap.id, ⟨isPin_one, fun x y => rfl, fun x hx => hx,
      fun x => by simp [sgn]⟩, fun i h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨ε, X, L, hL, hi⟩ := ih (by omega)
    set q : Fin 4 := ⟨k, by omega⟩
    rcases eq_or_ne (L (f q)) (stdFrame q) with he | he
    · refine ⟨ε, X, L, hL, fun i h => ?_⟩
      rcases (Nat.lt_succ_iff.1 h).lt_or_eq with h' | h'
      exacts [hi i h', by rw [show i = q from Fin.ext h', he]]
    set n := unitSpace (L (f q) - stdFrame q)
    have hquad : quad (L (f q)) = quad (stdFrame q) := by
      rw [hL.quad_map, hf.quad_eq, isFrame_stdFrame.quad_eq]
    obtain ⟨hneg, P, hP, hPd⟩ : quad (L (f q) - stdFrame q) < 0 ∧
        ∃ P ∈ future, polar P (L (f q) - stdFrame q) = 0 := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · have hq0 : q = 0 := Fin.ext h0
        have h1 : quad (stdFrame q) = 1 := by
          rw [isFrame_stdFrame.quad_eq, hq0]; exact if_pos rfl
        have hfu : L (f q) ∈ future := hq0 ▸ hL.map_future _ hf.future
        have hsu : stdFrame q ∈ future := hq0 ▸ isFrame_stdFrame.future
        refine ⟨quad_sub_neg hfu (hquad.trans h1) hsu h1 he.symm, L (f q) + stdFrame q,
          add_mem_future hfu (future_subset_causal hsu), ?_⟩
        simp only [map_add, map_sub, LinearMap.add_apply, polar_self, hquad,
          polar_comm (stdFrame q) (L (f q))]
        ring
      · have hne : (0 : Fin 4) ≠ q := fun e => by
          have := congrArg Fin.val e
          simp [q] at this
          omega
        have hz : polar (stdFrame 0) (L (f q) - stdFrame q) = 0 := by
          rw [map_sub, isFrame_stdFrame.polar_eq_zero 0 q hne, ← hi 0 (by simpa using h0),
            hL.polar_map, hf.polar_eq_zero 0 q hne, sub_zero]
        exact ⟨quad_neg_of_polar_eq_zero isFrame_stdFrame.future hz (sub_ne_zero.2 he), _,
          isFrame_stdFrame.future, hz⟩
    have hn : quad n = -1 := quad_unitSpace hneg
    refine ⟨_, _, _, hL.reflect_comp hn hP (by simp [n, unitSpace, hPd]), fun i h => ?_⟩
    rw [LinearMap.comp_apply, reflectHom_apply]
    rcases (Nat.lt_succ_iff.1 h).lt_or_eq with h' | h'
    · have hiq : i ≠ q := fun e => by rw [e] at h'; exact lt_irrefl _ h'
      have hz : polar (stdFrame i) (L (f q) - stdFrame q) = 0 := by
        rw [map_sub, isFrame_stdFrame.polar_eq_zero i q hiq, ← hi i h', hL.polar_map,
          hf.polar_eq_zero i q hiq, sub_zero]
      rw [hi i h', reflect]
      simp [n, unitSpace, hz]
    · rw [show i = q from Fin.ext h']
      exact reflect_unitSpace_sub hquad hneg

/-- The normalisation of timelike vectors is continuous. -/
theorem continuousAt_unitTime {Y : Type*} [TopologicalSpace Y] {g : Y → Space} {y : Y}
    (hg : ContinuousAt g y) (h : 0 < quad (g y)) : ContinuousAt (fun z => unitTime (g z)) y :=
  (((continuous_quad.continuousAt.comp hg).sqrt).inv₀ (Real.sqrt_pos.2 h).ne').smul hg

/-- The normalisation of spacelike vectors is continuous. -/
theorem continuousAt_unitSpace {Y : Type*} [TopologicalSpace Y] {g : Y → Space} {y : Y}
    (hg : ContinuousAt g y) (h : quad (g y) < 0) : ContinuousAt (fun z => unitSpace (g z)) y :=
  (((continuous_quad.continuousAt.comp hg).neg.sqrt).inv₀
    (Real.sqrt_pos.2 (by simpa using h)).ne').smul hg

/-- The frame depends continuously on the basis. -/
theorem continuousAt_frame {v : Fin 4 → Space} (hv : IsGood v) : ContinuousAt frame v := by
  have hne : ∀ x : Space, quad (unitSpace x) = -1 → quad x < 0 := fun x hx => by
    by_contra h
    rw [unitSpace, quad_smul, Real.sqrt_eq_zero'.2 (by linarith)] at hx
    simp at hx
  have hq := (isAdapted_frame hv.linearIndependent hv.future).isFrame.quad_eq
  have hp : Continuous fun p : Space × Space => polar p.1 p.2 := by
    simp only [polar_apply]
    fun_prop
  have hres : Continuous fun p : Space × Space × Space × Space =>
      residual p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [residual, polar_apply]
    fun_prop
  have h0 : ContinuousAt (fun z : Fin 4 → Space => unitTime (z 0)) v :=
    continuousAt_unitTime (continuous_apply 0).continuousAt hv.future.2
  have hw1 : ContinuousAt (fun z : Fin 4 → Space => residual (unitTime (z 0)) 0 0 (z 1)) v :=
    hres.continuousAt.comp (h0.prodMk (continuousAt_const.prodMk
      (continuousAt_const.prodMk (continuous_apply 1).continuousAt)))
  have h1 := continuousAt_unitSpace hw1 (hne _ (by simpa [frame, eta] using hq 1))
  have hw2 : ContinuousAt (fun z : Fin 4 → Space =>
      residual (unitTime (z 0)) (unitSpace (residual (unitTime (z 0)) 0 0 (z 1))) 0 (z 2)) v :=
    hres.continuousAt.comp (h0.prodMk (h1.prodMk
      (continuousAt_const.prodMk (continuous_apply 2).continuousAt)))
  have h2 := continuousAt_unitSpace hw2 (hne _ (by simpa [frame, eta] using hq 2))
  have hw3 := hres.continuousAt.comp (h0.prodMk (h1.prodMk (h2.prodMk
    (continuous_apply 3 : Continuous fun z : Fin 4 → Space => z 3).continuousAt)))
  have h3 := continuousAt_unitSpace hw3 (hne _ (by simpa [frame, eta] using hq 3))
  refine continuousAt_pi.2 fun i => ?_
  fin_cases i
  exacts [h0, h1, h2, h3]

/-- The products of a good sequence depend continuously on the basis. -/
theorem continuousAt_wordProd :
    ∀ {w : List (Fin 3)} {v : Fin 4 → Space}, Along w v →
      ContinuousAt (wordProd w) v ∧ ContinuousAt (wordInv w) v
  | [], _, _ => ⟨continuousAt_const, continuousAt_const⟩
  | p :: w, v, h => by
    obtain ⟨h1, h2⟩ := continuousAt_wordProd h.tail
    have hc : Continuous fun z : Fin 4 → Space => z ∘ adjacentSwap p :=
      continuous_pi fun i => continuous_apply _
    have hn : ContinuousAt (fun z => normal z p) v := by
      refine continuousAt_unitSpace (((continuousAt_pi.1 (continuousAt_frame h.head)) _).sub
        (((continuousAt_pi.1 (continuousAt_frame h.tail.head)) _).comp
          (f := fun z : Fin 4 → Space => z ∘ adjacentSwap p) hc.continuousAt)) ?_
      by_contra hq
      have := (frame_comp_adjacentSwap h.head h.tail.head).1
      rw [normal, unitSpace, quad_smul, Real.sqrt_eq_zero'.2 (by simpa using hq)] at this
      simp at this
    have hvec : ContinuousAt (fun z => vec (normal z p)) v :=
      (LinearMap.continuous_of_finiteDimensional vec).continuousAt.comp hn
    exact ⟨(h1.comp (f := fun z => z ∘ adjacentSwap p) hc.continuousAt).mul hvec,
      hvec.mul (h2.comp (f := fun z => z ∘ adjacentSwap p) hc.continuousAt)⟩

/-- Vectors with an adapted frame are linearly independent. -/
theorem IsAdapted.linearIndependent {v f : Fin 4 → Space} (hf : IsAdapted v f) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hpair : ∀ q, ∑ i, c i * polar (f q) (v i) = 0 := fun q => by
    have := congrArg (polar (f q)) hc
    simpa [map_sum] using this
  intro q
  induction q using WellFoundedGT.induction with
  | _ q ih =>
    have h := hpair q
    rw [Finset.sum_eq_single q (fun i _ hi => by
      rcases hi.lt_or_gt with hlt | hgt
      · rw [hf.perp i q hlt, mul_zero]
      · rw [ih i hgt, zero_mul]) (by simp)] at h
    exact (mul_eq_zero.1 h).resolve_right fun h0 => by
      have := hf.pos q
      rw [h0, mul_zero] at this
      exact lt_irrefl _ this

/-- The bases with the standard frame. -/
def stdBases : Set (Fin 4 → Space) :=
  {v | IsAdapted v stdFrame ∧ ∀ i, i ≠ 3 → v i ∈ future}

/-- The bases with the standard frame form a convex set. -/
theorem convex_stdBases : Convex ℝ stdBases := by
  intro x hx y hy a b ha hb hab
  refine ⟨⟨isFrame_stdFrame, fun r q h => ?_, fun q => ?_⟩, fun i hi => ?_⟩
  · simp [map_add, hx.1.perp r q h, hy.1.perp r q h]
  · have h1 := hx.1.pos q
    have h2 := hy.1.pos q
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul, mul_add]
    rcases ha.lt_or_eq with ha' | rfl
    · nlinarith [mul_pos ha' h1, mul_nonneg hb h2.le]
    · rw [show b = 1 by linarith]
      simpa using h2
  · simp only [Pi.add_apply, Pi.smul_apply]
    rcases ha.lt_or_eq with ha' | rfl
    · exact add_mem_future (smul_mem_future ha' (hx.2 i hi))
        (smul_mem_causal hb (future_subset_causal (hy.2 i hi)))
    · rw [show b = 1 by linarith]
      simpa using hy.2 i hi

/-- A member of the standard bases is a base. -/
theorem isBase_of_mem_stdBases {v : Fin 4 → Space} (hv : v ∈ stdBases) : IsBase v :=
  ⟨hv.1.linearIndependent, hv.2⟩

/-- **Two sequences with one reordering give one product up to a sign that is the same for all
bases.** -/
theorem exists_wordProd_eq_smul {w w' : List (Fin 3)} (hw : IsValidWord w) (hw' : IsValidWord w')
    (hperm : wordPerm w = wordPerm w') (hlen : (w.length : ZMod 2) = w'.length) :
    ∃ κ : ℝ, κ * κ = 1 ∧ ∀ v, IsBase v → wordProd w v = κ • wordProd w' v := by
  set Q : (Fin 4 → Space) → Cl := fun v => wordProd w v * wordInv w' v
  set c : (Fin 4 → Space) → ℝ := fun v => (Q v (Sum.inl 0) (Sum.inl 0)).re
  have hsign : ∀ v, IsBase v → (c v = 1 ∨ c v = -1) ∧ Q v = c v • 1 := fun v hv => by
    have h := transports_wordProd (hw.along hv)
    have h' := transports_wordProd (hw'.along hv)
    rw [← hperm, ← hlen] at h'
    obtain ⟨h1, h2⟩ := wordProd_mul_wordInv (hw'.along hv)
    rcases h'.eq_or_eq_neg (isAdapted_frame hv.linearIndependent
      (hv.future 0 (by decide))).isFrame.span_eq_top h with e | e
    · have hQ : Q v = 1 := by simp only [Q, e, h1]
      exact ⟨Or.inl (by simp [c, hQ]), by simp [c, hQ]⟩
    · have hQ : Q v = -1 := by simp only [Q, e, neg_mul, h1]
      exact ⟨Or.inr (by simp [c, hQ]), by simp [c, hQ]⟩
  have hinv : ∀ {v}, IsBase v → ∀ {ε X L}, Intertwines ε X L → IsBase (L ∘ v) →
      c (L ∘ v) = c v := fun {v} hv {ε X L} hL hLv => by
    obtain ⟨Y, -, -, hY⟩ := hL.isPin.exists_inverse
    have e : X * Q v = Q (L ∘ v) * X := by
      simp only [Q]
      rw [← mul_assoc, (hL.mul_wordProd (hw.along hv)).1, smul_mul_assoc, mul_assoc,
        (hL.mul_wordProd (hw'.along hv)).2, mul_smul_comm, smul_smul, ← sgn_add, ← mul_add, hlen,
        CharTwo.add_self_eq_zero, mul_zero, mul_assoc]
      simp [sgn]
    rw [(hsign v hv).2, (hsign _ hLv).2, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at e
    have e' := congrArg (· * Y) e
    simp only [smul_mul_assoc, hY] at e'
    simpa using (congrArg (fun A : Cl => (A (Sum.inl 0) (Sum.inl 0)).re) e').symm
  have hstd : ∀ v, IsBase v → ∃ u ∈ stdBases, c u = c v := fun v hv => by
    have hf := isAdapted_frame hv.linearIndependent (hv.future 0 (by decide))
    obtain ⟨ε, X, L, hL, he⟩ := exists_intertwines hf.isFrame
    have hmem : L ∘ v ∈ stdBases := ⟨⟨isFrame_stdFrame, fun r q h => by
      rw [← he, Function.comp_apply, hL.polar_map, hf.perp r q h], fun q => by
      rw [← he, Function.comp_apply, hL.polar_map]; exact hf.pos q⟩,
      fun i hi => hL.map_future _ (hv.future i hi)⟩
    exact ⟨_, hmem, hinv hv hL (isBase_of_mem_stdBases hmem)⟩
  have hcont : ContinuousOn c stdBases := fun v hv => by
    have hb := isBase_of_mem_stdBases hv
    have hQ : ContinuousAt Q v :=
      (continuousAt_wordProd (hw.along hb)).1.mul (continuousAt_wordProd (hw'.along hb)).2
    exact (Complex.continuous_re.continuousAt.comp
      (((continuous_apply (Sum.inl 0)).comp (continuous_apply (Sum.inl 0))).continuousAt.comp
        hQ)).continuousWithinAt
  have hconst : ∀ u ∈ stdBases, ∀ u' ∈ stdBases, c u = c u' := by
    intro u hu u' hu'
    refine convex_stdBases.isPreconnected.constant_of_mapsTo (T := ({1, -1} : Set ℝ))
      (Set.Finite.isDiscrete (Set.toFinite _)) hcont
      (fun z hz => ?_) hu hu'
    simpa using (hsign z (isBase_of_mem_stdBases hz)).1
  rcases Set.eq_empty_or_nonempty {v | IsBase v} with he | ⟨v₀, hv₀⟩
  · exact ⟨1, one_mul 1, fun v hv => absurd hv (Set.eq_empty_iff_forall_notMem.1 he v)⟩
  refine ⟨c v₀, ?_, fun v hv => ?_⟩
  · rcases (hsign v₀ hv₀).1 with h | h <;> rw [h] <;> norm_num
  · obtain ⟨u, hu, hcu⟩ := hstd v hv
    obtain ⟨u₀, hu₀, hcu₀⟩ := hstd v₀ hv₀
    have e := (hsign v hv).2
    rw [show c v = c v₀ by rw [← hcu, ← hcu₀, hconst u hu u₀ hu₀]] at e
    rw [← mul_one (wordProd w v), ← (wordProd_mul_wordInv (hw'.along hv)).2, ← mul_assoc]
    show Q v * _ = _
    rw [e, smul_mul_assoc, one_mul]

end FiniteTypeFoundations.SpinLift

end
