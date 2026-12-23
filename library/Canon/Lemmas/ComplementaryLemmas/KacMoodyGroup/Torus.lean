import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Entries
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.PositiveGroup

/-!
# The torus and the lifts of the Weyl group

The torus and the root groups act faithfully, and the lifts of the simple reflections normalise the
torus. If an element of the Weyl group carries one simple root to another, then its lifts carry the
lifts of the reflections to each other, up to the torus.
-/

noncomputable section

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

open IntegrableLattice

variable {I X : Type*} [Finite I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {D : KacMoodyRootDatum I X} {R : Type*} [CommRing R]

/-- The torus acts by diagonal operators. -/
lemma torusElt_eq_diag (t : Multiplicative X →* Rˣ) :
    (torusElt D R t : Operators D R) = diag fun p ↦ (t (.ofAdd (weight p).1) : R) := by
  have h (M : IntegrableLattice D) :
      M.torusEnd R t = diag fun b ↦ (t (.ofAdd (M.weight b)) : R) := rfl
  rw [val_torusElt]
  simp only [h]
  exact sigmaEnd_diag _

/-- The torus is faithful. -/
lemma torusElt_injective : Function.Injective (torusElt D R) := fun t t' h ↦
  MonoidHom.ext fun x ↦ Units.ext (by
    obtain ⟨p, hp⟩ := exists_weight_eq D x.toAdd
    have h1 := congrArg (fun u : (Operators D R)ˣ ↦ (u : Operators D R) (single p 1) p) h
    simp only [torusElt_eq_diag, diag_apply, single_eq_same, mul_one, hp] at h1
    exact h1)

variable (D R) in
/-- The reflection on the torus. -/
def reflectTorus (i : I) (t : Multiplicative X →* Rˣ) : Multiplicative X →* Rˣ :=
  t.comp (AddMonoidHom.toMultiplicative
    (LinearMap.id - (D.coroot i).smulRight (D.root i)).toAddMonoidHom)

/-- The lifts of the simple reflections reflect the torus. -/
lemma weylElt_mul_torusElt (i : I) (t : Multiplicative X →* Rˣ) :
    weylElt D i 1 * torusElt D R t = torusElt D R (reflectTorus D R i t) * weylElt D i 1 := by
  classical
  refine Units.ext (lhom_ext' fun p ↦ LinearMap.ext_ring (Finsupp.ext fun q ↦ ?_))
  have h1 := DFunLike.congr_fun (mul_diag_single (weylElt D i (1 : Rˣ)).val
    (fun p ↦ (t (.ofAdd (weight p).1) : R)) p) q
  have h2 := diag_apply (fun p ↦ (reflectTorus D R i t (.ofAdd (weight p).1) : R))
    ((weylElt D i (1 : Rˣ)).val (single p 1)) q
  rw [← torusElt_eq_diag] at h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [Finsupp.smul_apply, smul_eq_mul]
  by_cases h : (weylElt D i (1 : Rˣ)).val (single p 1) q = 0
  · rw [h, mul_zero, mul_zero]
  · have h3 := moves_weylElt i 1 p q h
    have h4 : weight p = (gradedRoots D).reflection i (weight q) := by
      rw [h3, GradedRoots.reflection_reflection]
    rw [h4]
    rfl

/-- The root groups are faithful. -/
lemma rootElt_injective (s : ℤˣ) (i : I) : Function.Injective (rootElt D R s i) := by
  classical
  intro a b h
  obtain ⟨p, q, hpq⟩ := exists_isUnit_entry D s i
  have hpq' : weight q = weight p + (s : ℤ) • (gradedRoots D).root i := by
    have h := moves_chevalley s i 1 p q hpq.ne_zero
    rwa [one_smul] at h
  have h1 := congrArg (fun u : (Operators D R)ˣ ↦ (u : Operators D R) (single p 1) q) h
  have h2 := (rootElt_apply s i a.toAdd hpq').symm.trans (h1.trans (rootElt_apply s i b.toAdd hpq'))
  rw [chevalley_apply] at h2
  exact (hpq.map (Int.castRingHom R)).mul_right_cancel h2

variable [DecidableEq I]

omit [DecidableEq I] in
/-- The square of a lift of a simple reflection lies in the torus. -/
lemma weylElt_mul_weylElt (i : I) : weylElt D i (1 : Rˣ) * weylElt D i 1 =
    torusElt D R (cocharacter D R i (-1)) := by
  have h := weylElt_neg (D := D) i (1 : Rˣ)
  rw [weylElt_eq] at h
  have h1 : torusElt D R (cocharacter D R i (-1)) * torusElt D R (cocharacter D R i (-1)) = 1 := by
    rw [← map_mul, ← map_mul, neg_one_mul, neg_neg, map_one, map_one]
  rw [← mul_right_inj (torusElt D R (cocharacter D R i (-1))), ← mul_assoc, h, inv_mul_cancel, h1]

variable (D R) in
/-- The product of the lifts of simple reflections in a word. -/
def wordElt (l : List I) : (Operators D R)ˣ := (l.map fun i ↦ weylElt D i 1).prod

omit [DecidableEq I] in
lemma wordElt_cons (i : I) (l : List I) :
    wordElt D R (i :: l) = weylElt D i 1 * wordElt D R l := by
  rw [wordElt, List.map_cons, List.prod_cons]
  rfl

lemma wordElt_mem_lifts (l : List I) :
    (wordElt D R l, D.cartan.toCoxeterMatrix.toCoxeterSystem.wordProd l) ∈ lifts D R := by
  induction l with
  | nil =>
    rw [CoxeterSystem.wordProd_nil]
    exact one_mem_lifts
  | cons i l ih =>
    rw [wordElt_cons, CoxeterSystem.wordProd_cons]
    exact mul_mem_lifts (weylElt_mem_lifts i) ih

section Field

variable {k : Type*} [Field k]

/-- If an element of the Weyl group carries one simple root to another, then its lifts carry the
lifts of the reflections to each other, up to the torus. -/
theorem exists_mul_weylElt {n : (Operators D k)ˣ} {w : D.cartan.toCoxeterMatrix.Group} {i j : I}
    (hn : (n, w) ∈ lifts D k)
    (h : (gradedRoots D).act w ((gradedRoots D).root j) = (gradedRoots D).root i) :
    ∃ t, n * weylElt D j 1 = torusElt D k t * weylElt D i 1 * n := by
  set G := gradedRoots D
  set cs := D.cartan.toCoxeterMatrix.toCoxeterSystem
  obtain ⟨c, hc⟩ := exists_conj_eq hn h 1
  have h1 : ((weylElt D i 1)⁻¹ * n * weylElt D j 1, cs.simple i * w * cs.simple j) ∈ lifts D k := by
    have h := mul_mem_lifts (mul_mem_lifts (inv_mem_lifts (weylElt_mem_lifts i)) hn)
      (weylElt_mem_lifts j)
    rwa [cs.inv_simple] at h
  obtain ⟨c', hc'⟩ := exists_conj_eq h1 (i := i) (j := j) (by
    rw [GradedRoots.act_mul_apply, GradedRoots.act_mul_apply, GradedRoots.act_simple,
      GradedRoots.act_simple, GradedRoots.reflection_root, map_neg, map_neg, h,
      GradedRoots.reflection_root, neg_neg]) 1
  have hy : n * rootElt D k (-1) j (.ofAdd (-1)) * n⁻¹ = rootElt D k (-1) i (.ofAdd (-c')) := by
    rw [← mul_inv_eq_iff_eq_mul.2 (weylElt_mul_rootElt j 1),
      ← mul_inv_eq_iff_eq_mul.2 (weylElt_mul_rootElt i c'), ← hc']
    group
  have hn' : n * weylElt D j 1 * n⁻¹ = rootElt D k 1 i (.ofAdd c) *
      rootElt D k (-1) i (.ofAdd (-c')) * rootElt D k 1 i (.ofAdd c) := by
    rw [← hy, ← hc, weylElt, inv_one, Units.val_one]
    group
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [ofAdd_zero, map_one (rootElt D k 1 i), mul_inv_eq_one, mul_eq_left,
      ← map_one (rootElt D k 1 j)] at hc
    exact one_ne_zero (α := k) (congrArg Multiplicative.toAdd (rootElt_injective 1 j hc))
  set u := Units.mk0 c hc0
  have hu : weylElt D i u = rootElt D k 1 i (.ofAdd c) *
      rootElt D k (-1) i (.ofAdd (-c⁻¹)) * rootElt D k 1 i (.ofAdd c) := by
    rw [weylElt, Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_mk0]
  have hz : rootElt D k (-1) i (.ofAdd (c⁻¹ - c')) = (rootElt D k 1 i (.ofAdd c))⁻¹ *
      (n * weylElt D j 1 * n⁻¹ * weylElt D i (-u)) * rootElt D k 1 i (.ofAdd c) := by
    rw [weylElt_neg, hn', hu, sub_eq_neg_add, ofAdd_add, map_mul, rootElt_neg _ _ c⁻¹]
    group
  have hm : Moves weight (fun a b ↦ a = b)
      (n * weylElt D j 1 * n⁻¹ * weylElt D i (-u) : (Operators D k)ˣ).val := by
    have h2 := (moves_of_mem_lifts (mul_mem_lifts (mul_mem_lifts hn (weylElt_mem_lifts j))
      (inv_mem_lifts hn))).1
    refine h2.mul (moves_weylElt i (-u)) fun a b c h3 h4 ↦ ?_
    rw [h4, h3, GradedRoots.mul_simple_eq h, mul_inv_cancel_right, GradedRoots.act_simple,
      GradedRoots.reflection_reflection]
  have hx (b : k) := moves_of_mem_unipotentGroup
    (rootElt_mem_unipotentGroup (D := D) (R := k) 1 i (.ofAdd b))
  have hy' : Moves weight (fun a b ↦ a = b ∨ Along (G.root i) a b)
      (rootElt D k (-1) i (.ofAdd (c⁻¹ - c')) : (Operators D k)ˣ).val := by
    rw [Units.val_one, one_smul] at hx
    rw [hz, ← rootElt_neg]
    refine ((hx (-c)).mul (r'' := fun a b ↦ a = b ∨ Along (G.root i) a b) hm
      fun a b c h h' ↦ h ▸ h').mul (hx c) ?_
    rintro a b c (rfl | h) (rfl | h')
    exacts [.inl rfl, .inr h', .inr h, .inr (_root_.trans h h')]
  have hc1 : c⁻¹ - c' = 0 := by
    by_contra hne
    obtain ⟨p, q, hpq⟩ := exists_isUnit_entry D (-1) i
    have hpq' : weight q = weight p + ((-1 : ℤˣ) : ℤ) • G.root i := by
      have h := moves_chevalley (-1) i 1 p q hpq.ne_zero
      rwa [one_smul] at h
    have h2 := rootElt_apply (-1) i (c⁻¹ - c') hpq'
    rw [chevalley_apply] at h2
    have h3 := hy' p q (h2 ▸ mul_ne_zero hne (hpq.map (Int.castRingHom k)).ne_zero)
    rw [hpq', Units.val_neg, Units.val_one, neg_one_smul] at h3
    rcases h3 with h3 | ⟨m, h3⟩
    · exact G.root_ne_zero i (by simpa using h3)
    · have h4 := congrArg (G.coroot i) (add_left_cancel h3)
      rw [map_neg, map_nsmul, G.coroot_root, G.isGeneralizedCartan.diag, nsmul_eq_mul] at h4
      push_cast at h4
      linarith
  refine ⟨cocharacter D k i u, ?_⟩
  rw [← weylElt_eq, ← mul_inv_eq_iff_eq_mul, hn', hu, sub_eq_zero.1 hc1]

end Field

end ComplementaryLemmas.KacMoodyGroup
