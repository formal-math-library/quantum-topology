/-
The algebra of tangles of the source is the Kauffman tangle algebra.
-/
import Canon.Lemmas.BMW.MinusPlus
import Canon.Lemmas.BMW.SkeinAlgebra.Phase
import Canon.Lemmas.BMW.SkeinAlgebra.Relations

/-!
# The two forms of the algebra of tangles

Over a ring with a unit `j` of square `-1`, the algebra of tangles with the skein relation for the
sum of the two crossings, `BMWShortAlgebra.SkeinAlgebra`, is the Kauffman tangle algebra, which has
the relation for their difference.  The class of a tangle goes to its class times a power of `j`,
whose exponent is the phase of the tangle.

## Main definitions

* `BMWShortAlgebra.SkeinAlgebra.kauffmanEquiv`: the isomorphism.
-/

noncomputable section

open Diagram Diagram.Sliced
open KauffmanTangleAlgebra (inContext)
open FurtherNotions FurtherNotions.UndirectedTangle

namespace BMWShortAlgebra.SkeinAlgebra

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The powers of a square root `j` of `-1`, with exponents modulo `4`. -/
def turn (j : R) (k : ZMod 4) : R :=
  j ^ k.val

theorem turn_zero (j : R) : turn j 0 = 1 :=
  pow_zero j

theorem turn_one (j : R) : turn j 1 = j :=
  pow_one j

theorem turn_add {j : R} (hj : j * j = -1) (a b : ZMod 4) :
    turn j (a + b) = turn j a * turn j b := by
  have h : j ^ 4 = 1 := by linear_combination (j * j - 1) * hj
  rw [turn, turn, turn, ← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ h]

theorem turn_two {j : R} (hj : j * j = -1) : turn j 2 = -1 :=
  (pow_two j).trans hj

theorem turn_neg_one {j : R} (hj : j * j = -1) : turn j (-1) = -j :=
  (pow_succ j 2).trans (by rw [pow_two, hj, neg_one_mul])

/-- The phase of a diagram in rows with a region. -/
theorem wordPhase_inContext (u v w : List (List Elementary)) (a b : ℕ) :
    wordPhase 0 (inContext u v a b w) = wordPhase 0 (u ++ v) + wordPhase a w := by
  simp only [inContext, wordPhase_append, wordPhase_map_pad, zero_add]
  ring

variable (l m : Rˣ) {j : Rˣ} (hj : (j : R) * j = -1)

/-- The class of a tangle in the Kauffman tangle algebra, times the power of `j` whose exponent is
the phase of the tangle. -/
def toKauffmanHom : UndirectedTangle n n →* KauffmanTangleAlgebra R (j⁻¹ * l)
    (-BMWAlgebraB.delta l m) ((j⁻¹ * m : Rˣ) : R) n where
  toFun x := turn (j : R) (phase x) • kauffmanClass _ _ _ x
  map_one' := by
    rw [show (1 : UndirectedTangle n n) = strands n from rfl, phase_strands, turn_zero, one_smul,
      kauffmanClass_strands]
  map_mul' x y := by
    rw [show x * y = comp y x from rfl, phase_comp, kauffmanClass_comp, turn_add hj,
      smul_mul_smul_comm]

/-- The value at the tangle of a diagram in rows with a region. -/
theorem toKauffmanHom_ofRows (u v w : List (List Elementary)) (a b : ℕ)
    (h : IsSliced (inContext u v a b w) n n) : toKauffmanHom l m hj (ofRows _ h) =
      (turn (j : R) (wordPhase 0 (u ++ v)) * turn (j : R) (wordPhase a w)) •
        KauffmanTangleAlgebra.mk _ _ _ (StripTangle.mk _ h) := by
  rw [← turn_add hj, ← wordPhase_inContext u v w a b, ← phase_ofRows _ h, ← kauffmanClass_ofRows]
  rfl

/-- The value at a tangle with rows in a region. -/
theorem exists_toKauffmanHom_plug {a b c d : ℕ} {v u : List (List Elementary)}
    (hv : IsSliced v n (a + (c + b))) (hu : IsSliced u (a + (d + b)) n)
    (w : List (List Elementary)) (hw : IsSliced w c d) :
    ∃ h : IsSliced (inContext u v a b w) n n,
      toKauffmanHom l m hj (plug (ofRows v hv) (ofRows u hu) (ofRows w hw)) =
        (turn (j : R) (wordPhase 0 (u ++ v)) * turn (j : R) (wordPhase a w)) •
          KauffmanTangleAlgebra.mk _ _ _ (StripTangle.mk _ h) := by
  have h : IsSliced (inContext u v a b w) n n := isSliced_stack (isSliced_stack hu
    (by simpa only [add_assoc] using isSliced_padded hw a b)) hv
  exact ⟨h, (congrArg _ (comp_tensor_ofRows hv hu hw h)).trans (toKauffmanHom_ofRows ..)⟩

/-- The skein relation for a difference gives that for a sum. -/
theorem smul_add_smul_eq {M : Type*} [AddCommGroup M] [Module R M] (t : R) {j m z : R}
    (hz : j * z = m) {p q e i : M} (h : p - q = z • (e - i)) :
    (t * -j) • p + (t * j) • q = m • ((t * -1) • e + (t * 1) • i) := by
  rw [show (t * -j) • p + (t * j) • q = -(t * j) • (p - q) by module, h, ← hz]
  module

/-- The relations of the source hold in the Kauffman tangle algebra. -/
theorem lift_toKauffmanHom_eq {x y : MonoidAlgebra R (UndirectedTangle n n)}
    (h : SkeinRel R (l : R) m n x y) :
    MonoidAlgebra.lift R _ _ (toKauffmanHom l m hj) x =
      MonoidAlgebra.lift R _ _ (toKauffmanHom l m hj) y := by
  have hf : ∀ x, MonoidAlgebra.lift R _ _ (toKauffmanHom l m hj)
      (MonoidAlgebra.of R (UndirectedTangle n n) x) = toKauffmanHom l m hj x :=
    fun x => MonoidAlgebra.lift_of _ _
  obtain ⟨a, b, ⟨v, u, rfl, rfl⟩ | ⟨v, u, rfl, rfl⟩⟩ := h <;>
    obtain ⟨v, hv, rfl⟩ := exists_ofRows v <;> obtain ⟨u, hu, rfl⟩ := exists_ofRows u <;>
    simp only [map_add, map_smul, hf]
  · rw [crossing_eq_ofRows, crossing_eq_ofRows, comp_cap_cup_eq_ofRows, strands_two_eq_ofRows]
    obtain ⟨hp, ep⟩ := exists_toKauffmanHom_plug l m hj hv hu [[.crossPos]] (by decide)
    obtain ⟨hm, em⟩ := exists_toKauffmanHom_plug l m hj hv hu [[.crossNeg]] (by decide)
    obtain ⟨he, ee⟩ := exists_toKauffmanHom_plug l m hj hv hu [[.min], [.max]] (by decide)
    obtain ⟨hi, ei⟩ := exists_toKauffmanHom_plug l m hj hv hu [[.id, .id]] (by decide)
    have hp' (a : ZMod 2) : wordPhase a [[.crossPos]] = -1 := by decide +revert
    have hm' (a : ZMod 2) : wordPhase a [[.crossNeg]] = 1 := by decide +revert
    have he' (a : ZMod 2) : wordPhase a [[.min], [.max]] = 2 := by decide +revert
    have hi' (a : ZMod 2) : wordPhase a [[.id, .id]] = 0 := by decide +revert
    rw [hp', turn_neg_one hj] at ep
    rw [hm', turn_one] at em
    rw [he', turn_two hj] at ee
    rw [hi', turn_zero] at ei
    have key := KauffmanTangleAlgebra.mk_skein (lam := j⁻¹ * l) (δ := -BMWAlgebraB.delta l m)
      (z := ((j⁻¹ * m : Rˣ) : R)) u v a b rfl rfl rfl rfl hp hm he hi
    refine (congrArg₂ _ ep em).trans (.trans ?_ (congrArg _ (congrArg₂ _ ee ei)).symm)
    exact smul_add_smul_eq _ (by rw [← Units.val_mul, mul_inv_cancel_left]) key
  · rw [comp_cup_crossing_eq_ofRows, cup_eq_ofRows]
    obtain ⟨hk, ek⟩ := exists_toKauffmanHom_plug l m hj hv hu [[.crossNeg], [.min]] (by decide)
    obtain ⟨hc, ec⟩ := exists_toKauffmanHom_plug l m hj hv hu [[.min]] (by decide)
    have h (a : ZMod 2) : wordPhase a [[.crossNeg], [.min]] = 1 + wordPhase a [[.min]] := by
      decide +revert
    rw [h, turn_add hj, turn_one] at ek
    refine ek.trans (.trans ?_ (congrArg _ ec).symm)
    rw [KauffmanTangleAlgebra.mk_curl_neg u v a b rfl rfl hk hc, smul_smul, smul_smul]
    have hl : (j : R) * ((j⁻¹ * l : Rˣ) : R) = l := by rw [← Units.val_mul, mul_inv_cancel_left]
    rw [← hl]
    congr 1
    ring

/-- The map from the algebra of tangles of the source to the Kauffman tangle algebra. -/
def toKauffman : SkeinAlgebra R (l : R) m n →ₐ[R] KauffmanTangleAlgebra R (j⁻¹ * l)
    (-BMWAlgebraB.delta l m) ((j⁻¹ * m : Rˣ) : R) n :=
  RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R _ _ (toKauffmanHom l m hj),
    fun _ _ h => lift_toKauffmanHom_eq l m hj h⟩

theorem toKauffman_ofRows {w : List (List Elementary)} (h : IsSliced w n n) :
    toKauffman l m hj (mk (l : R) m (ofRows w h)) =
      turn (j : R) (wordPhase 0 w) • KauffmanTangleAlgebra.mk _ _ _ (StripTangle.mk w h) := by
  rw [← phase_ofRows w h, ← kauffmanClass_ofRows]
  exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (MonoidAlgebra.lift_of _ _)

/-- The class of the tangle of a diagram in the algebra of the source, times the power of `j` whose
exponent is minus the phase. -/
def ofKauffmanHom : StripTangle n →* SkeinAlgebra R (l : R) m n where
  toFun T := turn (j : R) (-phase (FramedTangleAlgebra.ofRowsHom T)) •
    mk (l : R) m (FramedTangleAlgebra.ofRowsHom T)
  map_one' := by
    rw [map_one, show (1 : UndirectedTangle n n) = strands n from rfl, phase_strands, neg_zero,
      turn_zero, one_smul]
    exact map_one (mk (l : R) m)
  map_mul' x y := by
    rw [map_mul, map_mul, show ∀ x y : UndirectedTangle n n, x * y = comp y x from fun _ _ => rfl,
      phase_comp, neg_add, turn_add hj, smul_mul_smul_comm]

/-- The value at the tangle of a diagram in rows with a region. -/
theorem ofKauffmanHom_mk (u v w : List (List Elementary)) (a b : ℕ)
    (h : IsSliced (inContext u v a b w) n n) : ofKauffmanHom l m hj (StripTangle.mk _ h) =
      (turn (j : R) (-wordPhase 0 (u ++ v)) * turn (j : R) (-wordPhase a w)) •
        mk (l : R) m (ofRows _ h) := by
  rw [← turn_add hj, ← neg_add, ← wordPhase_inContext u v w a b, ← phase_ofRows _ h]
  rfl

/-- Kauffman's relations hold in the algebra of tangles of the source. -/
theorem lift_ofKauffmanHom_eq (hn : 0 < n) {x y : MonoidAlgebra R (StripTangle n)}
    (h : KauffmanTangleAlgebra.Rel R (j⁻¹ * l) (-BMWAlgebraB.delta l m) ((j⁻¹ * m : Rˣ) : R) n
      x y) :
    MonoidAlgebra.lift R _ _ (ofKauffmanHom l m hj) x =
      MonoidAlgebra.lift R _ _ (ofKauffmanHom l m hj) y := by
  have hd (u v w : List (List Elementary)) (a b : ℕ) (h : IsSliced (inContext u v a b w) n n) :
      MonoidAlgebra.lift R _ _ (ofKauffmanHom l m hj) (KauffmanTangleAlgebra.diagram R h) =
        (turn (j : R) (-wordPhase 0 (u ++ v)) * turn (j : R) (-wordPhase a w)) •
          mk (l : R) m (ofRows _ h) :=
    (MonoidAlgebra.lift_of _ _).trans (ofKauffmanHom_mk l m hj u v w a b h)
  have hjinv := BWMAlgebra.val_inv_of_mul_self j hj
  obtain ⟨u, v, a, b, ⟨hp, hm, he, hi, rfl, rfl⟩ | ⟨hk, hc, rfl, rfl⟩ | ⟨hk, hc, rfl, rfl⟩ |
    ⟨hk, hc, rfl, rfl⟩⟩ := h <;> simp only [map_sub, map_smul, hd]
  · have hp' (a : ZMod 2) : -wordPhase a [[.crossPos]] = 1 := by decide +revert
    have hm' (a : ZMod 2) : -wordPhase a [[.crossNeg]] = -1 := by decide +revert
    have he' (a : ZMod 2) : -wordPhase a [[.min], [.max]] = 2 := by decide +revert
    have hi' (a : ZMod 2) : -wordPhase a [[.id, .id]] = 0 := by decide +revert
    rw [hp', hm', he', hi', turn_one, turn_neg_one hj, turn_two hj, turn_zero]
    have key := class_skein (l : R) m u v a b rfl rfl rfl rfl hp hm he hi
    have hz : ((j⁻¹ * m : Rˣ) : R) = -(j : R) * m := by rw [Units.val_mul, hjinv]
    rw [hz]
    generalize turn (j : R) (-wordPhase 0 (u ++ v)) = t
    calc _ = (t * j) • (mk (l : R) m (ofRows _ hp) + mk (l : R) m (ofRows _ hm)) := by module
      _ = _ := by rw [key]; module
  · have h (a : ZMod 2) : -wordPhase a [[.crossPos], [.min]] = 1 + -wordPhase a [[.min]] := by
      decide +revert
    rw [h, turn_add hj, turn_one, ← class_curl_pos (l : R) m u v a b rfl rfl hk hc]
    have hl : (((j⁻¹ * l)⁻¹ : Rˣ) : R) * l = j := by
      rw [← Units.val_mul, mul_inv_rev, inv_inv, inv_mul_cancel_comm]
    generalize turn (j : R) (-wordPhase 0 (u ++ v)) = t
    simp only [smul_smul]
    congr 1
    linear_combination (-t * turn (j : R) (-wordPhase a [[.min]])) * hl
  · have h (a : ZMod 2) : -wordPhase a [[.crossNeg], [.min]] = -1 + -wordPhase a [[.min]] := by
      decide +revert
    rw [h, turn_add hj, turn_neg_one hj, class_curl_neg (l : R) m u v a b rfl rfl hk hc]
    have hl : ((j⁻¹ * l : Rˣ) : R) = -(j : R) * l := by rw [Units.val_mul, hjinv]
    rw [hl]
    module
  · have h (a : ZMod 2) : -wordPhase a [[.max], [.min]] = 2 := by decide +revert
    have h' (a : ZMod 2) : -wordPhase a [] = 0 := neg_zero
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [h, h', turn_two hj, turn_zero, class_loop l m u v a b rfl rfl hk hc]
    module

/-- The map from the Kauffman tangle algebra to the algebra of tangles of the source. -/
def ofKauffman (hn : 0 < n) : KauffmanTangleAlgebra R (j⁻¹ * l) (-BMWAlgebraB.delta l m)
    ((j⁻¹ * m : Rˣ) : R) n →ₐ[R] SkeinAlgebra R (l : R) m n :=
  RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R _ _ (ofKauffmanHom l m hj),
    fun _ _ h => lift_ofKauffmanHom_eq l m hj hn h⟩

theorem ofKauffman_mk (hn : 0 < n) {w : List (List Elementary)} (h : IsSliced w n n) :
    ofKauffman l m hj hn (KauffmanTangleAlgebra.mk _ _ _ (StripTangle.mk w h)) =
      turn (j : R) (-wordPhase 0 w) • mk (l : R) m (ofRows w h) := by
  rw [← phase_ofRows w h]
  exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (MonoidAlgebra.lift_of _ _)

theorem turn_mul_turn_neg {j : R} (hj : j * j = -1) (a : ZMod 4) : turn j a * turn j (-a) = 1 := by
  rw [← turn_add hj, add_neg_cancel, turn_zero]

theorem ofKauffman_toKauffman (hn : 0 < n) {w : List (List Elementary)} (h : IsSliced w n n) :
    ofKauffman l m hj hn (toKauffman l m hj (mk (l : R) m (ofRows w h))) =
      mk (l : R) m (ofRows w h) := by
  rw [toKauffman_ofRows, map_smul, ofKauffman_mk, smul_smul, turn_mul_turn_neg hj, one_smul]

theorem toKauffman_ofKauffman (hn : 0 < n) {w : List (List Elementary)} (h : IsSliced w n n) :
    toKauffman l m hj (ofKauffman l m hj hn (KauffmanTangleAlgebra.mk _ _ _ (StripTangle.mk w h))) =
      KauffmanTangleAlgebra.mk _ _ _ (StripTangle.mk w h) := by
  rw [ofKauffman_mk, map_smul, toKauffman_ofRows, smul_smul, mul_comm (turn _ _) (turn _ _),
    turn_mul_turn_neg hj, one_smul]

/-- **The algebra of tangles of the source is the Kauffman tangle algebra**, over a ring with a unit
`j` of square `-1` and for tangles with at least one end point on each line. -/
def kauffmanEquiv (hn : 0 < n) : SkeinAlgebra R (l : R) m n ≃ₐ[R] KauffmanTangleAlgebra R (j⁻¹ * l)
    (-BMWAlgebraB.delta l m) ((j⁻¹ * m : Rˣ) : R) n :=
  .ofAlgHom (toKauffman l m hj) (ofKauffman l m hj hn)
    (RingQuot.ringQuot_ext' _ _ _ <| MonoidAlgebra.algHom_ext (fun T => Quotient.inductionOn T
      fun D => toKauffman_ofKauffman l m hj hn D.2) (Subsingleton.elim _ _))
    (RingQuot.ringQuot_ext' _ _ _ <| MonoidAlgebra.algHom_ext (fun x => by
      obtain ⟨w, h, rfl⟩ := exists_ofRows x
      exact ofKauffman_toKauffman l m hj hn h) (Subsingleton.elim _ _))

/-- The isomorphism sends a crossing to `j⁻¹` times a crossing. -/
theorem kauffmanEquiv_crossing (hn : 0 < n) (i : Fin (n - 1)) :
    kauffmanEquiv l m hj hn (mk (l : R) m (place i (crossing true))) =
      ((j⁻¹ : Rˣ) : R) • KauffmanTangleAlgebra.G _ _ _ i := by
  have h (a : ZMod 2) : wordPhase a [[.crossPos]] = -1 := by decide +revert
  rw [crossing_eq_ofRows, BWMAlgebra.val_inv_of_mul_self j hj, ← turn_neg_one hj, ← h (0 + i.val),
    ← wordPhase_map_pad]
  exact (congrArg (fun x => toKauffman l m hj (mk (l : R) m x))
    (place_ofRows (w := [[.crossPos]]) _ _ (KauffmanTangleAlgebra.isSliced_crossPos n i))).trans
      (toKauffman_ofRows l m hj _)

/-- The isomorphism sends a minimum over a maximum to minus a minimum over a maximum. -/
theorem kauffmanEquiv_cupCap (hn : 0 < n) (i : Fin (n - 1)) :
    kauffmanEquiv l m hj hn (mk (l : R) m (place i (comp cap cup))) =
      -KauffmanTangleAlgebra.E _ _ _ i := by
  have h (a : ZMod 2) : wordPhase a [[.min], [.max]] = 2 := by decide +revert
  rw [comp_cap_cup_eq_ofRows, ← neg_one_smul R (KauffmanTangleAlgebra.E _ _ _ i), ← turn_two hj,
    ← h (0 + i.val), ← wordPhase_map_pad]
  exact (congrArg (fun x => toKauffman l m hj (mk (l : R) m x))
    (place_ofRows (w := [[.min], [.max]]) _ _ (KauffmanTangleAlgebra.isSliced_min_max n i))).trans
      (toKauffman_ofRows l m hj _)

end BMWShortAlgebra.SkeinAlgebra
