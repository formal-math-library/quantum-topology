/-
The spins that carry the frame of a tetrahedron to that of its neighbour at a face.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.Orientation
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.Words

/-!
# Transitions at faces

The centres of a tetrahedron in decreasing order form a base. Reordered so that the vertex
opposite a face is last, its frame goes to that of the neighbour by the reflection in the unit
normal of the face. Conjugated back this gives the transition at the face, an inverse pair for
the two tetrahedra at it. It does not depend on the order of the vertices of the face.

## Main results

* `FiniteTypeFoundations.SpinLift.transition_eq`: independence of the order.
* `FiniteTypeFoundations.SpinLift.transition_mul_transition`: the two transitions at a face.
* `FiniteTypeFoundations.SpinLift.transition_mul_transition_of_edge`: two steps around an edge.
-/

noncomputable section

open Hyperbolic.SiteCells Hyperbolic.SiteCells.Sites
open scoped MatrixGroups

namespace FiniteTypeFoundations.SpinLift

/-- The product in the opposite order of a joined sequence. -/
theorem wordInv_append (w u : List (Fin 3)) (v : Fin 4 → Space) :
    wordInv (w ++ u) v = wordInv w v * wordInv u (v ∘ wordPerm w) := by
  induction w generalizing v with
  | nil => simp [wordInv, wordPerm]
  | cons p w ih =>
    rw [List.cons_append, wordInv, ih, wordInv, mul_assoc]
    rfl

/-- A multiple of the product gives the same multiple in the opposite order. -/
theorem wordInv_eq_smul {w w' : List (Fin 3)} {v : Fin 4 → Space} (hw : Along w v)
    (hw' : Along w' v) {κ : ℝ} (hκ : κ * κ = 1) (h : wordProd w v = κ • wordProd w' v) :
    wordInv w v = κ • wordInv w' v :=
  left_inv_eq_right_inv (wordProd_mul_wordInv hw).2 (by
    rw [h, smul_mul_assoc, mul_smul_comm, smul_smul, hκ, one_smul, (wordProd_mul_wordInv hw').1])

/-- The opposite of a spin is a spin. -/
theorem IsPin.neg {ε : ZMod 2} {X : Cl} (hX : IsPin ε X) : IsPin ε (-X) := by
  unfold IsPin at hX ⊢
  split at hX
  · rw [if_pos ‹_›]
    obtain ⟨M, rfl⟩ := hX
    exact ⟨-M, diag_neg M⟩
  · rw [if_neg ‹_›]
    obtain ⟨v, M, hv, rfl⟩ := hX
    exact ⟨v, -M, hv, by rw [diag_neg, mul_neg]⟩

/-- The last frame vectors of two bases with one hyperplane of first vectors agree up to the
sign of the coefficient of the last vector. -/
theorem frame_three_eq {v v' : Fin 4 → Space} (hv : IsGood v) (hv' : IsGood v')
    (h : ∀ i, i ≠ 3 → ∃ j, j ≠ 3 ∧ v i = v' j) {β : ℝ}
    (hβ : polar (frame v 3) (v' 3) = β * polar (frame v 3) (v 3)) :
    (0 < β → frame v' 3 = frame v 3) ∧ (β < 0 → frame v' 3 = -frame v 3) := by
  have hf := isAdapted_frame hv.linearIndependent hv.future
  have hg := isAdapted_frame hv'.linearIndependent hv'.future
  have hlt : ∀ i : Fin 4, i ≠ 3 → i < 3 := by decide
  have hperp : ∀ i, i < 3 → polar (frame v' 3) (frame v i) = 0 :=
    hf.polar_frame_eq_zero fun i hi => by
      obtain ⟨j, hj, e⟩ := h i hi.ne
      rw [e]
      exact hg.perp j 3 (hlt j hj)
  set c := eta 3 * polar (frame v' 3) (frame v 3) / 2
  have he : frame v' 3 = c • frame v 3 := by
    conv_lhs => rw [hf.isFrame.eq_sum (frame v' 3)]
    rw [Finset.sum_eq_single 3 (fun i _ hi => by rw [hperp i (hlt i hi)]; simp) (by simp)]
  have h1 := hg.isFrame.quad_eq 3
  have h2 := hg.pos 3
  rw [he, quad_smul, hf.isFrame.quad_eq] at h1
  rw [he, map_smul, LinearMap.smul_apply, smul_eq_mul, hβ] at h2
  have h3 := hf.pos 3
  have heta : eta 3 = -1 := if_neg (by decide)
  rw [heta] at h1 h2 h3
  have hc : c = 1 ∨ c = -1 := mul_self_eq_one_iff.1 (by linarith)
  constructor <;> intro hs <;> rcases hc with hc | hc <;> rw [hc] at h2
  · rw [he, hc, one_smul]
  · nlinarith
  · nlinarith
  · rw [he, hc, neg_one_smul]

/-- An exchange among the first three places is told by these places. -/
theorem normal_congr {v v' : Fin 4 → Space} {p : Fin 3} (hp : p ≠ 2)
    (h : ∀ i, i ≠ 3 → v i = v' i) : normal v p = normal v' p := by
  have hs : ∀ (p : Fin 3) i, p ≠ 2 → i ≤ p.castSucc → i ≠ 3 ∧ adjacentSwap p i ≠ 3 := by decide
  rw [normal, normal, frame_congr fun i hi => h i (hs p i hp hi).1,
    frame_congr (v := v ∘ adjacentSwap p) (v' := v' ∘ adjacentSwap p)
      fun i hi => h _ (hs p i hp hi).2]

/-- The products of exchanges among the first three places are told by these places. -/
theorem wordProd_congr :
    ∀ {u : List (Fin 3)} {v v' : Fin 4 → Space}, (∀ p ∈ u, p ≠ 2) →
      (∀ i, i ≠ 3 → v i = v' i) → wordProd u v = wordProd u v' ∧ wordInv u v = wordInv u v'
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | p :: u, v, v', hu, h => by
    have hs : ∀ (p : Fin 3) i, p ≠ 2 → i ≠ 3 → adjacentSwap p i ≠ 3 := by decide
    obtain ⟨h1, h2⟩ := wordProd_congr (u := u) (v := v ∘ adjacentSwap p)
      (v' := v' ∘ adjacentSwap p) (fun q hq => hu q (List.mem_cons_of_mem p hq))
      fun i hi => h _ (hs p i (hu p List.mem_cons_self) hi)
    simp only [wordProd, wordInv, h1, h2, normal_congr (hu p List.mem_cons_self) h, and_self]

/-- The last frame vector anticommutes with exchanges among the first three places. -/
theorem vec_frame_three_mul_wordProd :
    ∀ {u : List (Fin 3)} {v : Fin 4 → Space}, (∀ p ∈ u, p ≠ 2) → Along u v →
      vec (frame v 3) * wordProd u v = sgn (u.length : ZMod 2) • (wordProd u v * vec (frame v 3)) ∧
        frame (v ∘ wordPerm u) 3 = frame v 3
  | [], v, _, _ => by simp [wordProd, wordPerm, sgn]
  | p :: u, v, hu, h => by
    have hp := hu p List.mem_cons_self
    obtain ⟨hn, -⟩ := frame_comp_adjacentSwap h.head h.tail.head
    have hs : ∀ (p : Fin 3), p ≠ 2 → adjacentSwap p 3 = 3 ∧ p.castSucc ≠ 3 := by decide
    have h3 : frame (v ∘ adjacentSwap p) 3 = frame v 3 := by
      refine (frame_three_eq h.head h.tail.head (fun i hi => ⟨adjacentSwap p i, fun e => hi ?_, ?_⟩)
        (β := 1) ?_).1 one_pos
      · rwa [← (hs p hp).1, (Equiv.injective _).eq_iff] at e
      · simp [adjacentSwap]
      · rw [one_mul, Function.comp_apply, (hs p hp).1]
    have hperp : polar (frame v 3) (normal v p) = 0 := by
      have h1 := (isAdapted_frame h.head.linearIndependent h.head.future).isFrame.polar_eq_zero
        3 p.castSucc (hs p hp).2.symm
      have h2 := (isAdapted_frame h.tail.head.linearIndependent
        h.tail.head.future).isFrame.polar_eq_zero 3 p.castSucc (hs p hp).2.symm
      rw [h3] at h2
      rw [normal, unitSpace, map_smul, map_sub, h1, h2, sub_zero, smul_zero]
    have hcomm : vec (normal v p) * vec (frame v 3) = -(vec (frame v 3) * vec (normal v p)) := by
      rw [eq_neg_iff_add_eq_zero, vec_mul_add_vec_mul, polar_comm, hperp, neg_zero, zero_smul]
    obtain ⟨h1, h2⟩ := vec_frame_three_mul_wordProd (u := u) (v := v ∘ adjacentSwap p)
      (fun q hq => hu q (List.mem_cons_of_mem p hq)) h.tail
    rw [h3] at h1 h2
    refine ⟨?_, by rw [wordPerm, Equiv.Perm.coe_mul, ← Function.comp_assoc, h2]⟩
    rw [wordProd, List.length_cons, Nat.cast_succ, sgn_add, ← mul_assoc, h1, smul_mul_assoc,
      mul_assoc, mul_assoc (wordProd u _), hcomm, mul_smul]
    simp [sgn]

variable {ι : Type*} {S : Sites ι} (C : S.Centres)

/-- The centres of a tetrahedron in decreasing order. -/
def centres (T : S.Tetrahedron) : Fin 4 → Space := fun i => C.centre (T.vertex i.rev)

/-- They form a base. -/
theorem isBase_centres (T : S.Tetrahedron) : IsBase (centres C T) :=
  ⟨(T.linearIndependent C).comp _ Fin.rev_injective, fun i hi =>
    T.centre_mem_future C fun h => hi (by rw [← Fin.rev_rev i, h]; rfl)⟩

/-- The centre of the neighbour opposite a face in the centres of the tetrahedron. -/
theorem exists_neighbour_coefficients (T : S.Tetrahedron) (k : Fin 4) :
    ∃ β : Fin 4 → ℝ, β k < 0 ∧ C.centre ((Tetrahedron.neighbour C T k).vertex k) =
      ∑ j, β j • C.centre (T.vertex j) := by
  classical
  set T' := Tetrahedron.neighbour C T k
  have hmem : C.centre (T'.vertex k) ∈
      Submodule.span ℝ (Set.range fun j => C.centre (T.vertex j)) := by
    rw [(T.linearIndependent C).span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin, finrank_space])]
    exact Submodule.mem_top
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  refine ⟨β, ?_, hβ.symm⟩
  have hv : (fun j => C.centre (T'.vertex j)) =
      Function.update (fun j => C.centre (T.vertex j)) k
        (∑ j, β j • C.centre (T.vertex j)) := by
    funext j
    rcases eq_or_ne j k with rfl | hj
    · rw [Function.update_self, hβ]
    · rw [Function.update_of_ne hj, Tetrahedron.neighbour_vertex C T hj]
  have hvol : T'.volume C = β k * T.volume C := by
    rw [Tetrahedron.volume, hv, AlternatingMap.map_update_sum,
      Finset.sum_eq_single k (fun j _ hj => by
        rw [AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _ hj.symm,
          smul_zero]) (by simp), AlternatingMap.map_update_smul, Function.update_eq_self]
    rfl
  have := Tetrahedron.volume_mul_volume_neg C (Tetrahedron.neighbour_ne C T k)
    fun j hj => Tetrahedron.neighbour_vertex C T hj
  rw [hvol] at this
  nlinarith [mul_self_pos.2 (T.volume_ne_zero C)]

/-- Away from the last place the reordered centres of neighbours agree. -/
theorem centres_neighbour (T : S.Tetrahedron) {k : Fin 4} {a : List (Fin 3)}
    (hk : (wordPerm a 3).rev = k) (i : Fin 4) (hi : i ≠ 3) :
    centres C (Tetrahedron.neighbour C T k) (wordPerm a i) = centres C T (wordPerm a i) :=
  congrArg C.centre (Tetrahedron.neighbour_vertex C T fun e =>
    hi ((wordPerm a).injective (Fin.rev_injective (e.trans hk.symm))))

/-- The last frame vectors of neighbours are opposite. -/
theorem frame_three_neighbour (T : S.Tetrahedron) {k : Fin 4} {a : List (Fin 3)}
    (ha : IsValidWord a) (hk : (wordPerm a 3).rev = k) :
    frame (centres C (Tetrahedron.neighbour C T k) ∘ wordPerm a) 3 =
      -frame (centres C T ∘ wordPerm a) 3 := by
  obtain ⟨β, hβ, hsum⟩ := exists_neighbour_coefficients C T k
  have hg : ∀ U : S.Tetrahedron, IsGood (centres C U ∘ wordPerm a) := fun U => by
    simpa using ha.along (isBase_centres C U) a.length
  refine (frame_three_eq (hg T) (hg _) (fun i hi => ⟨i, hi, ?_⟩) (β := β k) ?_).2 hβ
  · exact (centres_neighbour C T hk i hi).symm
  · have hf := isAdapted_frame (hg T).linearIndependent (hg T).future
    simp only [Function.comp_apply, centres, hk, hsum, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_eq_single k (fun j _ hj => ?_) (by simp)
    obtain ⟨i, rfl⟩ : ∃ i, (wordPerm a i).rev = j := ⟨(wordPerm a).symm j.rev, by simp⟩
    have hi : i < 3 := (show ∀ i : Fin 4, i ≠ 3 → i < 3 by decide) i
      fun e => hj (by rw [e, hk])
    exact mul_eq_zero_of_right _ (hf.perp i 3 hi)

/-- For each face, exchanges after which its opposite vertex is last. -/
def faceWord : Fin 4 → List (Fin 3) := ![[], [2], [1, 2], [0, 1, 2]]

/-- The face words are valid and put the vertex opposite the face last. -/
theorem faceWord_spec : ∀ k, IsValidWord (faceWord k) ∧ (wordPerm (faceWord k) 3).rev = k := by
  decide

/-- The unit normal of a face, directed from the positive tetrahedron to the negative one. -/
def faceNormal (T : S.Tetrahedron) (k : Fin 4) : Space :=
  (-(T.orientation C : ℝ)) • frame (centres C T ∘ wordPerm (faceWord k)) 3

/-- The orientation squares to one. -/
theorem orientation_mul_self (T : S.Tetrahedron) :
    (T.orientation C : ℝ) * (T.orientation C : ℝ) = 1 := by
  rcases (T.volume_ne_zero C).lt_or_gt with h | h <;> simp [Tetrahedron.orientation, h]

/-- The normal is a unit vector. -/
theorem quad_faceNormal (T : S.Tetrahedron) (k : Fin 4) : quad (faceNormal C T k) = -1 := by
  have hg := (faceWord_spec k).1.along (isBase_centres C T) (faceWord k).length
  rw [List.take_length] at hg
  rw [faceNormal, quad_smul, (isAdapted_frame hg.linearIndependent hg.future).isFrame.quad_eq,
    neg_sq, sq, orientation_mul_self]
  simp [eta]

/-- The two tetrahedra at a face give one normal. -/
theorem faceNormal_neighbour (T : S.Tetrahedron) (k : Fin 4) :
    faceNormal C (Tetrahedron.neighbour C T k) k = faceNormal C T k := by
  rw [faceNormal, faceNormal, frame_three_neighbour C T (faceWord_spec k).1 (faceWord_spec k).2,
    Tetrahedron.orientation_neighbour C (Tetrahedron.neighbour_ne C T k)
      fun j hj => Tetrahedron.neighbour_vertex C T hj]
  simp

/-- **The transition at a face.** -/
def transition (T : S.Tetrahedron) (k : Fin 4) : Cl :=
  sgn ((faceWord k).length : ZMod 2) •
    (wordInv (faceWord k) (centres C (Tetrahedron.neighbour C T k)) *
      vec (faceNormal C T k) * wordProd (faceWord k) (centres C T))

/-- **The transition may be computed with any order of the face.** -/
theorem transition_eq (T : S.Tetrahedron) {k : Fin 4} {u : List (Fin 3)} (hu : ∀ p ∈ u, p ≠ 2)
    (ha : IsValidWord (faceWord k ++ u)) :
    transition C T k = sgn ((faceWord k ++ u).length : ZMod 2) •
      (wordInv (faceWord k ++ u) (centres C (Tetrahedron.neighbour C T k)) *
        vec (faceNormal C T k) * wordProd (faceWord k ++ u) (centres C T)) ∧
    faceNormal C T k =
      (-(T.orientation C : ℝ)) • frame (centres C T ∘ wordPerm (faceWord k ++ u)) 3 := by
  set w := faceWord k
  set T' := Tetrahedron.neighbour C T k
  set v := centres C T ∘ wordPerm w
  have halong : Along u v := fun n => by
    have := ha.along (isBase_centres C T) (w.length + n)
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      wordPerm_append] at this
    exact this
  obtain ⟨hanti, h3⟩ := vec_frame_three_mul_wordProd hu halong
  obtain ⟨-, hcongr⟩ := wordProd_congr (u := u) (v := centres C T' ∘ wordPerm w) (v' := v) hu
    fun i hi => centres_neighbour C T (faceWord_spec k).2 i hi
  refine ⟨?_, by rw [faceNormal, wordPerm_append, Equiv.Perm.coe_mul, ← Function.comp_assoc, h3]⟩
  have hν : vec (faceNormal C T k) * wordProd u v =
      sgn (u.length : ZMod 2) • (wordProd u v * vec (faceNormal C T k)) := by
    rw [faceNormal, map_smul, smul_mul_assoc, hanti, mul_smul_comm, smul_comm]
  rw [transition, wordInv_append, wordProd_append, hcongr, List.length_append, Nat.cast_add,
    sgn_add, mul_smul]
  refine congrArg _ ?_
  rw [mul_assoc (wordInv w _ * wordInv u v), ← mul_assoc (vec _), hν, smul_mul_assoc,
    mul_smul_comm, smul_smul, ← sgn_add, CharTwo.add_self_eq_zero]
  simp only [sgn, if_true, one_smul]
  simp only [mul_assoc]
  rw [← mul_assoc (wordInv u v), (wordProd_mul_wordInv halong).2, one_mul]

/-- **The two transitions at a face are inverse to each other.** -/
theorem transition_mul_transition (T : S.Tetrahedron) (k : Fin 4) :
    transition C (Tetrahedron.neighbour C T k) k * transition C T k = 1 := by
  have ha := (faceWord_spec k).1.along (isBase_centres C T)
  have hb := (faceWord_spec k).1.along (isBase_centres C (Tetrahedron.neighbour C T k))
  rw [transition, transition, Tetrahedron.neighbour_neighbour, faceNormal_neighbour,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← sgn_add, CharTwo.add_self_eq_zero]
  simp only [sgn, if_true, one_smul, mul_assoc]
  rw [← mul_assoc (wordProd _ (centres C (Tetrahedron.neighbour C T k))),
    (wordProd_mul_wordInv hb).1, one_mul, ← mul_assoc (vec _), vec_mul_self, quad_faceNormal,
    neg_neg, one_smul, one_mul, (wordProd_mul_wordInv ha).2]

/-- **The transition carries the frame of the tetrahedron to that of its neighbour.** -/
theorem transports_transition (T : S.Tetrahedron) (k : Fin 4) :
    Transports 1 (transition C T k) (frame (centres C T))
      (frame (centres C (Tetrahedron.neighbour C T k))) := by
  set T' := Tetrahedron.neighbour C T k
  obtain ⟨hw, hk⟩ := faceWord_spec k
  have hW := transports_wordProd (hw.along (isBase_centres C T))
  have hW' := transports_wordProd (hw.along (isBase_centres C T'))
  have hinv : Transports ((faceWord k).length : ZMod 2) (wordInv (faceWord k) (centres C T'))
      (frame (centres C T' ∘ wordPerm (faceWord k))) (frame (centres C T')) := by
    obtain ⟨h1, h2⟩ := wordProd_mul_wordInv (hw.along (isBase_centres C T'))
    obtain ⟨Y, hY, hYX, -⟩ := hW'.isPin.exists_inverse
    obtain rfl : Y = wordInv (faceWord k) (centres C T') := left_inv_eq_right_inv hYX h1
    refine ⟨hY, fun i => ?_⟩
    calc _ = wordInv (faceWord k) (centres C T') *
        (vec (frame (centres C T' ∘ wordPerm (faceWord k)) i) *
          wordProd (faceWord k) (centres C T')) * wordInv (faceWord k) (centres C T') := by
          rw [mul_assoc, mul_assoc, h1, mul_one]
      _ = sgn ((faceWord k).length : ZMod 2) • (wordInv (faceWord k) (centres C T') *
          (wordProd (faceWord k) (centres C T') *
          vec (frame (centres C T') i)) * wordInv (faceWord k) (centres C T')) := by
          rw [hW'.mul_vec, mul_smul_comm, smul_mul_assoc, smul_smul, ← sgn_add,
            CharTwo.add_self_eq_zero]
          simp [sgn]
      _ = _ := by rw [← mul_assoc (wordInv (faceWord k) _), h2, one_mul]
  have hν := transports_vec (quad_faceNormal C T k) (frame (centres C T ∘ wordPerm (faceWord k)))
  have hrefl : (fun i => reflect (faceNormal C T k)
        (frame (centres C T ∘ wordPerm (faceWord k)) i)) =
      frame (centres C T' ∘ wordPerm (faceWord k)) := by
    have hgT : IsGood (centres C T ∘ wordPerm (faceWord k)) := by
      simpa using hw.along (isBase_centres C T) (faceWord k).length
    have hf := (isAdapted_frame hgT.linearIndependent hgT.future).isFrame
    funext i
    rcases eq_or_ne i 3 with rfl | hi
    · rw [frame_three_neighbour C T hw hk, reflect, faceNormal, map_smul, polar_self,
        hf.quad_eq, smul_smul]
      rw [show -(T.orientation C : ℝ) • (2 * eta 3) * -(T.orientation C : ℝ) = -2 by
        simp only [smul_eq_mul, eta, show ¬((3 : Fin 4) = 0) by decide, if_false]
        linear_combination -2 * orientation_mul_self C T]
      module
    · rw [reflect, faceNormal, map_smul, hf.polar_eq_zero i 3 hi, smul_zero, zero_smul, add_zero]
      refine frame_congr fun r hr => ?_
      exact (centres_neighbour C T hk r fun e =>
        hi ((show ∀ i : Fin 4, 3 ≤ i → i = 3 by decide) i (e ▸ hr))).symm
  rw [hrefl] at hν
  have h := (hW.trans hν).trans hinv
  rw [← mul_assoc] at h
  have hpar : ((faceWord k).length : ZMod 2) + (1 + (faceWord k).length) = 1 := by
    linear_combination CharTwo.add_self_eq_zero ((faceWord k).length : ZMod 2)
  rw [hpar] at h
  rcases (show sgn ((faceWord k).length : ZMod 2) = 1 ∨ sgn ((faceWord k).length : ZMod 2) = -1 from
    ite_eq_or_eq _ _ _) with e | e <;> rw [transition, e]
  · rwa [one_smul]
  · rw [neg_one_smul]
    exact ⟨h.isPin.neg, fun i => by
      rw [neg_mul, h.mul_vec, ← smul_neg, ← mul_neg]⟩

/-- The transitions are equivariant. -/
theorem diag_mul_transition {T U : S.Tetrahedron} {k : Fin 4} (M : SL(2, ℂ))
    (hU : centres C U = congruence M ∘ centres C T)
    (hU' : centres C (Tetrahedron.neighbour C U k) =
      congruence M ∘ centres C (Tetrahedron.neighbour C T k))
    (hor : U.orientation C = T.orientation C) :
    diag M * transition C T k = transition C U k * diag M := by
  obtain ⟨hw, -⟩ := faceWord_spec k
  have hL : Intertwines 0 (diag M) (congruence M) :=
    ⟨⟨M, rfl⟩, polar_congruence M, fun x hx => congruence_mem_future M hx, fun x => by
      simp [sgn, diag_mul_vec]⟩
  have hg : IsGood (centres C T ∘ wordPerm (faceWord k)) := by
    simpa using hw.along (isBase_centres C T) (faceWord k).length
  have hν : faceNormal C U k = congruence M (faceNormal C T k) := by
    rw [faceNormal, faceNormal, hU, hor, Function.comp_assoc, hL.frame_comp hg, map_smul]
    rfl
  obtain ⟨h1, -⟩ := hL.mul_wordProd (hw.along (isBase_centres C T))
  obtain ⟨-, h2⟩ := hL.mul_wordProd (hw.along (isBase_centres C (Tetrahedron.neighbour C T k)))
  simp only [zero_mul, sgn, if_true, one_smul] at h1 h2
  rw [transition, transition, mul_smul_comm, smul_mul_assoc, hν, hU, hU']
  refine congrArg _ ?_
  rw [← mul_assoc, ← mul_assoc, h2, mul_assoc (wordInv _ _), diag_mul_vec, ← mul_assoc,
    mul_assoc (wordInv _ _ * vec _), h1, ← mul_assoc]

/-- The exchanges that order a face with the edge of two colours first, from either face word. -/
def edgeWords : Fin 4 → Fin 4 → List (Fin 3) × List (Fin 3) :=
  ![![([], []), ([], []), ([1], []), ([0, 1], [])],
    ![([], []), ([], []), ([1], [1]), ([0, 1], [1])],
    ![([], []), ([], []), ([], []), ([0, 1], [0, 1])], ![([], []), ([], []), ([], []), ([], [])]]

/-- The properties of the edge words. -/
theorem edgeWords_spec : ∀ k l : Fin 4, k < l →
    (∀ p ∈ (edgeWords k l).1, p ≠ 2) ∧ (∀ p ∈ (edgeWords k l).2, p ≠ 2) ∧
    IsValidWord (faceWord k ++ (edgeWords k l).1) ∧
    IsValidWord (faceWord k ++ (edgeWords k l).1 ++ [2]) ∧
    IsValidWord (faceWord l ++ (edgeWords k l).2) ∧
    wordPerm (faceWord k ++ (edgeWords k l).1 ++ [2]) =
      wordPerm (faceWord l ++ (edgeWords k l).2) ∧
    ((faceWord k ++ (edgeWords k l).1 ++ [2]).length : ZMod 2) =
      (faceWord l ++ (edgeWords k l).2).length ∧
    (wordPerm (faceWord k ++ (edgeWords k l).1) 2).rev = l := by
  decide

/-- The exchanges that put an edge first and the two colours around it last. -/
def edgeWord (k l : Fin 4) : List (Fin 3) := faceWord k ++ (edgeWords k l).1

/-- The centres reordered for an edge. -/
def edgeOrder (k l : Fin 4) (T : S.Tetrahedron) : Fin 4 → Space :=
  centres C T ∘ wordPerm (edgeWord k l)

/-- **Two steps around an edge.** -/
theorem transition_mul_transition_of_edge {k l : Fin 4} (hkl : k < l) (T : S.Tetrahedron) :
    transition C (Tetrahedron.neighbour C T k) l * transition C T k =
      -(wordInv (edgeWord k l)
          (centres C (Tetrahedron.neighbour C (Tetrahedron.neighbour C T k) l)) *
        (vec (normal (edgeOrder C k l
            (Tetrahedron.neighbour C (Tetrahedron.neighbour C T k) l)) 2) *
          vec (faceNormal C (Tetrahedron.neighbour C T k) l) *
          vec (normal (edgeOrder C k l (Tetrahedron.neighbour C T k)) 2) *
          vec (faceNormal C T k)) * wordProd (edgeWord k l) (centres C T)) := by
  obtain ⟨hu, hu', ha, hb, hb', hperm, hlen, -⟩ := edgeWords_spec k l hkl
  rw [show edgeWord k l = faceWord k ++ (edgeWords k l).1 from rfl]
  set a := faceWord k ++ (edgeWords k l).1 with hadef
  set b := faceWord l ++ (edgeWords k l).2
  set T₂ := Tetrahedron.neighbour C T k
  set T₃ := Tetrahedron.neighbour C T₂ l
  obtain ⟨κ, hκ, hword⟩ := exists_wordProd_eq_smul hb' hb hperm.symm hlen.symm
  rw [(transition_eq C T hu ha).1, (transition_eq C T₂ hu' hb').1, hword _ (isBase_centres C T₂),
    wordInv_eq_smul (hb'.along (isBase_centres C T₃)) (hb.along (isBase_centres C T₃)) hκ
      (hword _ (isBase_centres C T₃)), ← hlen]
  have hinv : wordInv (a ++ [2]) (centres C T₃) =
      wordInv a (centres C T₃) * vec (normal (edgeOrder C k l T₃) 2) := by
    rw [wordInv_append, hadef]
    simp [wordInv, edgeOrder, edgeWord]
  have hprod : wordProd (a ++ [2]) (centres C T₂) =
      vec (normal (edgeOrder C k l T₂) 2) * wordProd a (centres C T₂) := by
    rw [wordProd_append, hadef]
    simp [wordProd, edgeOrder, edgeWord]
  show (sgn _ • (κ • wordInv (a ++ [2]) _ * _ * κ • wordProd (a ++ [2]) _)) *
    (sgn (a.length : ZMod 2) • (wordInv a _ * _ * wordProd a _)) = _
  rw [hinv, hprod, smul_mul_assoc κ, smul_mul_assoc κ, mul_smul_comm κ, smul_smul κ κ, hκ, one_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, List.length_append, Nat.cast_add, sgn_add,
    mul_comm (sgn _) (sgn _), mul_assoc (sgn _), ← sgn_add, CharTwo.add_self_eq_zero]
  simp only [sgn, if_true, List.length_singleton, Nat.cast_one, one_ne_zero, if_false, mul_one,
    neg_one_smul]
  refine congrArg Neg.neg ?_
  simp only [mul_assoc]
  rw [← mul_assoc (wordProd a (centres C T₂)), (wordProd_mul_wordInv
    (ha.along (isBase_centres C T₂))).1, one_mul]

end FiniteTypeFoundations.SpinLift

end
