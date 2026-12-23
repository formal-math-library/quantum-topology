/-
Strong flattenings of a triangulation are logarithms of the areas of its edges.
-/
import Canon.FiniteTypeFoundations.ComplexVolume.Proofs.Unordered.Alternation
import Canon.Lemmas.ExtendedBloch.Decorated.GluingFlattening
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CycleRow
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Positivity
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.SideShape
import Canon.Lemmas.FurtherNotions.ShapedTriangulation.CuspLoopSums
import Canon.FurtherNotions.ShapedTriangulation

/-!
# Strong flattenings and lengths of edges

The ideal tetrahedra of a triangulation carry vectors of `ℂ²` up to sign at their vertices, which
correspond to each other across the faces.  The log parameters of a strong flattening of the shapes
are then alternating sums of numbers at the edges of the triangulation, twice which are logarithms
of the squared areas of the vectors: conditions at the loops in the cusps give numbers at the
corners of the faces, and those at the normal paths give signs at the faces.  Conversely all such
numbers at the edges give a strong flattening, so there is one.

## Main results

* `FurtherNotions.UnorderedGluing.exists_lengths`: a strong flattening comes from lengths of the edges.
* `FurtherNotions.UnorderedGluing.exists_isStrongFlattening`: strong flattenings exist.
-/

noncomputable section

open Complex DecoratedSimplex FlattenedBloch TuraevViro TuraevViro.GluedTetrahedra
open Equiv Finset
open Hyperbolic.Spinor (omega sqVec)
open UpperHalfSpace (edgeParameters)
open scoped Matrix MatrixGroups

namespace FurtherNotions.UnorderedGluing

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-! ### Potentials -/

/-- The pairs of opposite edges at the first vertex of an ordering follow each other, in one
direction or the other. -/
theorem parameterIndex_join : ∀ π : Perm (Fin 4),
    (Perm.sign π = 1 →
      (TetEdge.join (π 0) (π 2)).parameterIndex = (leadingEdge π).parameterIndex + 1 ∧
      (TetEdge.join (π 0) (π 3)).parameterIndex = (leadingEdge π).parameterIndex + 2) ∧
    (Perm.sign π = -1 →
      (TetEdge.join (π 0) (π 2)).parameterIndex = (leadingEdge π).parameterIndex + 2 ∧
      (TetEdge.join (π 0) (π 3)).parameterIndex = (leadingEdge π).parameterIndex + 1) := by
  decide +kernel

/-- A difference of neighbouring pairs of opposite edges, read at an ordering. -/
theorem sign_smul_sub (P : Fin 3 → ℂ) (π : Perm (Fin 4)) :
    (Perm.sign π : ℤ) • (P ((leadingEdge π).parameterIndex + 1) -
        P ((leadingEdge π).parameterIndex + 2)) =
      P (TetEdge.join (π 0) (π 2)).parameterIndex -
        P (TetEdge.join (π 0) (π 3)).parameterIndex := by
  obtain ⟨h1, h2⟩ := parameterIndex_join π
  rcases Int.units_eq_one_or (Perm.sign π) with h | h
  · rw [(h1 h).1, (h1 h).2, h, Units.val_one, one_smul]
  · rw [(h2 h).1, (h2 h).2, h, Units.val_neg, Units.val_one, neg_smul, one_smul, neg_sub]

/-- **Potentials of the log parameters.**  Numbers at the pairs of opposite edges of the tetrahedra
which vanish along all loops of the cusps are differences of numbers at the corners of the faces. -/
theorem exists_sidePotential (hI : ∀ t a, T.ideal t a) (w : T.Tet → Fin 3 → ℂ)
    (hw : ∀ t, ∑ j, w t j = 0)
    (hL : ∀ L : T.CuspLoop, ∑ t, ∑ j, (L.cornerCount t j : ℂ) * w t j = 0) :
    ∃ K : T.Tet → Fin 4 → Fin 4 → ℂ,
      (∀ t (π : Perm (Fin 4)), Perm.sign π = 1 →
        K t (π 0) (π 2) - K t (π 0) (π 3) = w t (leadingEdge π).parameterIndex) ∧
      ∀ t a i, a ≠ i →
        K (T.neighbourSide t i).1 (T.gluingPerm t i a) (T.neighbourSide t i).2 = K t a i := by
  let P : T.Tet → Fin 3 → ℂ := fun t => ![0, w t 0 + w t 1, w t 1]
  have hP : ∀ t j, P t (j + 1) - P t (j + 2) = w t j := fun t j => by
    have h := hw t
    rw [Fin.sum_univ_three] at h
    fin_cases j
    · show w t 0 + w t 1 - w t 1 = w t 0
      ring
    · show w t 1 - 0 = w t 1
      ring
    · show 0 - (w t 0 + w t 1) = w t 2
      linear_combination -h
  obtain ⟨c, hc⟩ := StrongFlattening.exists_invariant_potential (σ := CuspDart.rev (T := T))
    (ctx := fun x => (x.1.1, x.1.2.1))
    (Q := fun x => P x.1.1 (TetEdge.join x.1.2.1 x.1.2.2).parameterIndex)
    CuspDart.rev_ne CuspDart.rev_rev fun m γ hγ => by
      have ht : ∀ k, (γ k).2.1.1 = (γ k).1.1.1 := fun k => (Prod.ext_iff.1 (hγ k).1).1.symm
      have ha : ∀ k, (γ k).2.1.2.1 = (γ k).1.1.2.1 := fun k => (Prod.ext_iff.1 (hγ k).1).2.symm
      choose π h0 h2 h3 using fun k => exists_perm_dart (γ k).1.1.2.1 (γ k).1.1.2.2 (γ k).2.1.2.2
        (γ k).1.2 (ha k ▸ (γ k).2.2) fun h => (hγ k).2.1 (Subtype.ext (Prod.ext (ht k).symm
          (Prod.ext (ha k).symm h)))
      have hn : ∀ k, ((T.neighbourSide (γ k).1.1.1 (π k 3)).1,
          T.gluingPerm (γ k).1.1.1 (π k 3) (π k 0), (T.neighbourSide (γ k).1.1.1 (π k 3)).2) =
            (γ (k + 1)).1.1 := fun k => by
        rw [← (hγ k).2.2, h3, h0, ← ht, ← ha]
        rfl
      let L : T.CuspLoop :=
        { n := m
          step := fun k => ((γ k).1.1.1, π k)
          ideal_step := fun _ => hI _ _
          tet_step_succ := fun k => by
            rw [h2, ← hn k]
          vertex_step_succ := fun k => by
            rw [h0, ← hn k] }
      rw [← hL L, FurtherNotions.sum_cornerCount]
      refine sum_congr rfl fun k _ => ?_
      show P (γ k).2.1.1 (TetEdge.join (γ k).2.1.2.1 (γ k).2.1.2.2).parameterIndex -
        P (γ k).1.1.1 (TetEdge.join (γ k).1.1.2.1 (γ k).1.1.2.2).parameterIndex =
          -((Perm.sign (π k) : ℤ) : ℂ) * w (γ k).1.1.1 (leadingEdge (π k)).parameterIndex
      rw [ht, ha, ← h0, ← h2, ← h3, ← hP, neg_mul, ← zsmul_eq_mul, sign_smul_sub, neg_sub]
  refine ⟨fun t a i => P t (TetEdge.join a i).parameterIndex + c (t, a), fun t π hπ => ?_,
    fun t a i h => (hc ⟨(t, a, i), h⟩).symm⟩
  rw [add_sub_add_right_eq_sub, ← sign_smul_sub, hπ, Units.val_one, one_smul, hP]

/-- The parity of a pair of opposite edges from signs of the sides. -/
theorem parity_eq_sides : ∀ p : Fin 3 → ZMod 2, ∑ j, p j = 1 → ∀ π : Perm (Fin 4),
    p (leadingEdge π).parameterIndex =
      (![0, p 0 + 1, p 1 + 1, p 2 + 1] : Fin 4 → ZMod 2) (π 2) +
        (![0, p 0 + 1, p 1 + 1, p 2 + 1] : Fin 4 → ZMod 2) (π 3) + 1 := by
  decide +kernel

/-- Two vertices are the last two of an ordering. -/
theorem exists_perm_last : ∀ i j : Fin 4, i ≠ j → ∃ π : Perm (Fin 4), π 2 = i ∧ π 3 = j := by
  decide +kernel

/-- **Signs of the sides.**  Parities at the pairs of opposite edges of the tetrahedra, with odd sum
in each of them, which add up to zero along all closed normal paths are sums of two signs of sides
and one, the signs of two glued sides being different. -/
theorem exists_sideSign (p : T.Tet → Fin 3 → ZMod 2) (hp : ∀ t, ∑ j, p t j = 1)
    (h : ∀ (m : ℕ) (γ : Fin (m + 1) → T.Tet × Perm (Fin 4)), FurtherNotions.IsNormalPath T γ →
      ∑ k, p (γ k).1 (leadingEdge (γ k).2).parameterIndex = 0) :
    ∃ s : T.Tet → Fin 4 → ZMod 2,
      (∀ t (π : Perm (Fin 4)), p t (leadingEdge π).parameterIndex = s t (π 2) + s t (π 3) + 1) ∧
      ∀ t i, s (T.neighbourSide t i).1 (T.neighbourSide t i).2 = s t i + 1 := by
  let e : T.Tet → Fin 4 → ZMod 2 := fun t => ![0, p t 0 + 1, p t 1 + 1, p t 2 + 1]
  let β : T.Tet × Fin 4 → ZMod 2 := fun x => if (T.side.symm x).2 then 1 else 0
  have hβ : ∀ x, β (T.neighbourSide x.1 x.2) = β x + 1 := fun x => by
    have h1 : T.side.symm (T.neighbourSide x.1 x.2) = ((T.side.symm x).1, !(T.side.symm x).2) := by
      simp [neighbourSide]
    simp only [β, h1]
    cases (T.side.symm x).2 <;> decide
  obtain ⟨g, hg⟩ := StrongFlattening.exists_invariant_potential
    (σ := fun x : T.Tet × Fin 4 => T.neighbourSide x.1 x.2) (ctx := Prod.fst)
    (Q := fun x => e x.1 x.2 + β x) (fun x => T.neighbourSide_ne x.1 x.2)
    (fun x => T.neighbourSide_neighbourSide x.1 x.2) fun m γ hγ => by
      choose π h2 h3 using fun k => exists_perm_last (γ k).1.2 (γ k).2.2 fun hij =>
        (hγ k).2.1 (Prod.ext (hγ k).1 hij)
      have hn : FurtherNotions.IsNormalPath T fun k => ((γ k).1.1, π k) := fun k => by
        show ((γ (k + 1)).1.1, π (k + 1) 2) = T.neighbourSide (γ k).1.1 (π k 3)
        rw [h2, h3, (hγ k).1]
        exact (hγ k).2.2.symm
      have hs := h m _ hn
      have hb : ∑ k, β (γ k).1 = ∑ k, (β (γ k).2 + 1) := by
        rw [← Equiv.sum_comp (Equiv.addRight 1) fun k => β (γ k).1]
        exact sum_congr rfl fun k _ => by
          show β (γ (k + 1)).1 = _
          rw [← (hγ k).2.2, hβ]
      rw [← hs, sum_sub_distrib, sum_add_distrib, sum_add_distrib, hb, CharTwo.sub_eq_add,
        add_add_add_comm, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      have h4 := parity_eq_sides (p (γ k).1.1) (hp _) (π k)
      rw [h2, h3] at h4
      rw [h4, ← (hγ k).1, add_comm (e _ _), ← add_assoc (β _), CharTwo.add_self_eq_zero, zero_add]
  refine ⟨fun t i => e t i + g t, fun t π => ?_, fun t i => ?_⟩
  · rw [parity_eq_sides (p t) (hp t) π, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  · have h1 := hg (t, i)
    simp only [hβ (t, i)] at h1
    generalize β (t, i) = b at h1
    linear_combination -h1 - (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)

/-! ### Lengths of the edges -/

/-- The exponentials of the log parameters. -/
theorem exp_logParam (F : Flattening) (j : Fin 3) :
    exp (F.logParam j) = StrongFlattening.paritySign (F.parity j) * edgeParameters F.z.1 j := by
  obtain ⟨h0, h1⟩ := StrongFlattening.exp_flat F.z.2.1 F.z.2.2 F.p F.q
  have hz := F.z.2.1
  have hz' : 1 - F.z.1 ≠ 0 := sub_ne_zero.2 (Ne.symm F.z.2.2)
  fin_cases j
  · show exp (RogersSheets.flatFst F.z.1 F.p) = StrongFlattening.paritySign (F.p : ZMod 2) * F.z.1
    rw [h0, StrongFlattening.paritySign_intCast]
  · show exp (RogersSheets.flatSnd F.z.1 F.q) =
      StrongFlattening.paritySign (F.q : ZMod 2) * (1 / (1 - F.z.1))
    rw [h1, StrongFlattening.paritySign_intCast, one_div]
  · show exp (-RogersSheets.flatFst F.z.1 F.p - RogersSheets.flatSnd F.z.1 F.q) =
      StrongFlattening.paritySign (F.p + F.q + 1 : ZMod 2) * (1 - 1 / F.z.1)
    rw [exp_sub, exp_neg, h0, h1, StrongFlattening.paritySign_add, StrongFlattening.paritySign_add,
      StrongFlattening.paritySign_intCast, StrongFlattening.paritySign_intCast,
      show StrongFlattening.paritySign 1 = -1 by simp [StrongFlattening.paritySign, ZMod.val_one]]
    have hs : ∀ n : ℤ, ((-1 : ℂ) ^ n) ^ 2 = 1 := fun n => by
      rw [← zpow_natCast, zpow_comm]; norm_num
    have hp := hs F.p
    have hq := hs F.q
    have hp0 : (-1 : ℂ) ^ F.p ≠ 0 := zpow_ne_zero _ (by norm_num)
    have hq0 : (-1 : ℂ) ^ F.q ≠ 0 := zpow_ne_zero _ (by norm_num)
    generalize (-1 : ℂ) ^ F.p = x at *
    generalize (-1 : ℂ) ^ F.q = y at *
    field_simp
    rw [hp, hq]
    ring

/-- The side vectors of a truncation triangle in terms of the areas. -/
theorem sideVec_eq (D : T.Decoration) (t : T.Tet) {π : Perm (Fin 4)} (hπ : Perm.sign π = 1) :
    D.sideVec t (π 0) (π 2) = D.sideLen t (π 0) (π 1) (π 3) ∧
      D.sideVec t (π 0) (π 3) = -D.sideLen t (π 0) (π 1) (π 2) ∧
      D.sideVec t (π 1) (π 2) = D.sideLen t (π 1) (π 3) (π 0) := by
  have h1 := D.sideVec_of_even t (Decoration.even_cycle π hπ).1
  have h2 := D.sideVec_of_even t (Decoration.even_cycle π hπ).2
  have h3 := D.sideVec_of_even t (π := π * (swap 0 1 * swap 1 2)) (by
    rw [Perm.sign_mul, hπ, Perm.sign_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]
    rfl)
  simp only [Perm.mul_apply, show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 0 by decide,
    show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2 by decide,
    show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3 by decide,
    show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 1 by decide,
    show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 0 = 0 by decide,
    show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 1 = 3 by decide,
    show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 2 = 1 by decide,
    show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 3 = 2 by decide,
    show (swap 0 1 * swap 1 2 : Perm (Fin 4)) 0 = 1 by decide,
    show (swap 0 1 * swap 1 2 : Perm (Fin 4)) 1 = 2 by decide,
    show (swap 0 1 * swap 1 2 : Perm (Fin 4)) 2 = 0 by decide,
    show (swap 0 1 * swap 1 2 : Perm (Fin 4)) 3 = 3 by decide] at h1 h2 h3
  exact ⟨h1, h2.trans (D.sideLen_swap t _ _ _), h3⟩

/-- The side vectors do not vanish. -/
theorem sideVec_ne_zero (D : T.Decoration) (t : T.Tet) {a i : Fin 4} (h : a ≠ i) :
    D.sideVec t a i ≠ 0 := by
  obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a i h
  rw [D.sideVec_of_even t hπ]
  exact div_ne_zero (D.w_ne t (π.injective.ne (by decide))) (mul_ne_zero
    (D.w_ne t (π.injective.ne (by decide))) (D.w_ne t (π.injective.ne (by decide))))

/-- The two other vertices of an edge are the last ones of an even ordering that begins with it. -/
theorem exists_even_edge : ∀ a b i j : Fin 4, a ≠ b → a ≠ i → b ≠ i → a ≠ j → b ≠ j → i ≠ j →
    ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧ π 0 = a ∧ π 1 = b ∧
      ((π 2 = i ∧ π 3 = j) ∨ (π 2 = j ∧ π 3 = i)) := by
  decide +kernel

/-- A vertex off two others. -/
def thirdVertex : Fin 4 → Fin 4 → Fin 4 :=
  ![![1, 2, 1, 1], ![2, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]]

/-- It is different from them. -/
theorem thirdVertex_ne : ∀ a b : Fin 4, a ≠ thirdVertex a b ∧ b ≠ thirdVertex a b := by
  decide

/-- **A strong flattening gives lengths of the edges.** -/
theorem exists_edgeLengths (D : T.Decoration) {z : T.Tet → ℂ}
    (hz : ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2)) {F : T.Tet → Flattening}
    (hF : FurtherNotions.IsStrongFlattening T z F) :
    ∃ k : T.Edge → ℂ, (∀ e, exp (2 * k e) = D.edgeAreaSq e) ∧
      ∀ t j, (F t).logParam j = T.pairWeight k t (j + 1) - T.pairWeight k t (j + 2) := by
  have hO := hF.1
  obtain ⟨K, hK, hKg⟩ := exists_sidePotential hO.1 (fun t => (F t).logParam)
    (fun t => by simp [Fin.sum_univ_three, Flattening.logParam]) hF.2.2.2.1
  obtain ⟨s, hs, hsg⟩ := exists_sideSign (fun t => (F t).parity) (fun t => by
    rw [Fin.sum_univ_three]
    show ((F t).p : ZMod 2) + (F t).q + ((F t).p + (F t).q + 1) = 1
    generalize ((F t).p : ZMod 2) = x
    generalize ((F t).q : ZMod 2) = y
    revert x y
    decide) hF.2.2.2.2
  let σ : ZMod 2 → ℂ := StrongFlattening.paritySign
  have hσ : ∀ x, σ x * σ x = 1 := fun x => by
    rw [← StrongFlattening.paritySign_add, CharTwo.add_self_eq_zero]
    simp [StrongFlattening.paritySign]
  have hσ1 : ∀ x, σ (x + 1) = -σ x := fun x => by
    show StrongFlattening.paritySign (x + 1) = _
    rw [StrongFlattening.paritySign_add,
      show StrongFlattening.paritySign 1 = -1 by simp [StrongFlattening.paritySign, ZMod.val_one],
      mul_neg_one]
  -- the constant of a truncation triangle
  let E : T.Tet → Fin 4 → Fin 4 → ℂ := fun t a i => exp (K t a i) * σ (s t i) / D.sideVec t a i
  have hE : ∀ t (π : Perm (Fin 4)), Perm.sign π = 1 → E t (π 0) (π 2) = E t (π 0) (π 3) :=
    fun t π hπ => by
      have h1 := exp_logParam (F t) (leadingEdge π).parameterIndex
      have h2 := D.sideLen_shape hz t π
      obtain ⟨h3, h4, -⟩ := sideVec_eq D t hπ
      have h5 := sideVec_ne_zero D t (π.injective.ne (show (0 : Fin 4) ≠ 2 by decide))
      have he : edgeParameters (z t) (leadingEdge π).parameterIndex ≠ 0 :=
        Decoration.edgeParameters_ne_zero (hF.2.1 t ▸ (F t).z.2.1) (hF.2.1 t ▸ (F t).z.2.2) _
      rw [← hK t π hπ, exp_sub, hs t π, hF.2.1, div_eq_iff (exp_ne_zero _)] at h1
      rw [hπ, Units.val_one, zpow_neg, zpow_one] at h2
      have h6 : σ (s t (π 2) + s t (π 3) + 1) = -(σ (s t (π 2)) * σ (s t (π 3))) := by
        rw [hσ1]
        exact congrArg Neg.neg (StrongFlattening.paritySign_add _ _)
      have h7 := hσ (s t (π 2))
      simp only [E]
      rw [h3] at h5 ⊢
      rw [h4, h2, h1]
      change StrongFlattening.paritySign _ = _ at h6
      rw [h6]
      field_simp
      linear_combination -σ (s t (π 3)) * h7
  have hE' : ∀ t {a i j : Fin 4}, a ≠ i → a ≠ j → E t a i = E t a j := fun t {a i j} hi hj => by
    rcases eq_or_ne i j with rfl | hij
    · rfl
    obtain ⟨b, hab, hbi, hbj⟩ : ∃ b, a ≠ b ∧ b ≠ i ∧ b ≠ j := by
      clear hE
      revert a i j
      decide
    obtain ⟨π, hπ, rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
      exists_even_edge a b i j hab hi hbi hj hbj hij
    · exact hE t π hπ
    · exact (hE t π hπ).symm
  have hE0 : ∀ t {a i : Fin 4}, a ≠ i → E t a i ≠ 0 := fun t {a i} h =>
    div_ne_zero (mul_ne_zero (exp_ne_zero _) fun h0 => by simpa [h0] using hσ (s t i))
      (sideVec_ne_zero D t h)
  -- the potentials with the areas as exponentials
  let C : T.Tet → Fin 4 → ℂ := fun t a => log (E t a (thirdVertex a a))
  let K' : T.Tet → Fin 4 → Fin 4 → ℂ := fun t a i => K t a i - C t a
  have hK'e : ∀ t {a i : Fin 4}, a ≠ i → exp (K' t a i) = D.sideVec t a i * σ (s t i) :=
    fun t {a i} h => by
      have h1 := hE0 t h
      have h2 := hσ (s t i)
      have h3 := sideVec_ne_zero D t h
      simp only [K', C]
      rw [exp_sub, exp_log (hE0 t (thirdVertex_ne a a).1), hE' t (thirdVertex_ne a a).1 h,
        div_eq_iff h1]
      simp only [E]
      field_simp
      linear_combination -h2
  have hK'g : ∀ t {a i : Fin 4}, a ≠ i →
      K' (T.neighbourSide t i).1 (T.gluingPerm t i a) (T.neighbourSide t i).2 = K' t a i :=
    fun t {a i} h => by
      have h' : T.gluingPerm t i a ≠ (T.neighbourSide t i).2 := by
        rw [← T.gluingPerm_apply_self]
        exact (T.gluingPerm t i).injective.ne h
      have h1 : E (T.neighbourSide t i).1 (T.gluingPerm t i a) (T.neighbourSide t i).2 =
          E t a i := by
        simp only [E]
        rw [hKg t a i h, hsg, hσ1, D.sideVec_glue hO t h, mul_neg, neg_div_neg_eq]
      simp only [K', C]
      rw [hKg t a i h, hE' _ (thirdVertex_ne _ _).1 h', h1, hE' t (thirdVertex_ne a a).1 h]
  have hK'w : ∀ t (π : Perm (Fin 4)), Perm.sign π = 1 →
      K' t (π 0) (π 2) - K' t (π 0) (π 3) = (F t).logParam (leadingEdge π).parameterIndex ∧
      K' t (π 1) (π 3) - K' t (π 1) (π 2) = (F t).logParam (leadingEdge π).parameterIndex :=
    fun t π hπ => by
      have h1 := hK t (π * (swap 0 1 * swap 2 3)) (by
        rw [Perm.sign_mul, hπ, Perm.sign_mul, Perm.sign_swap (by decide),
          Perm.sign_swap (by decide)]
        rfl)
      have h2 : leadingEdge (π * (swap 0 1 * swap 2 3)) = leadingEdge π :=
        Subtype.ext (pair_comm _ _)
      rw [h2] at h1
      simp only [Perm.mul_apply, show (swap 0 1 * swap 2 3 : Perm (Fin 4)) 0 = 1 by decide,
        show (swap 0 1 * swap 2 3 : Perm (Fin 4)) 2 = 3 by decide,
        show (swap 0 1 * swap 2 3 : Perm (Fin 4)) 3 = 2 by decide] at h1
      exact ⟨by rw [← hK t π hπ]; simp only [K']; ring, by rw [← h1]; simp only [K']; ring⟩
  -- the lengths
  let l : T.Tet → Fin 4 → Fin 4 → ℂ := fun t a b =>
    -(K' t a (thirdVertex a b) + K' t b (thirdVertex a b)) / 2
  have hl : ∀ t {a b i : Fin 4}, a ≠ b → a ≠ i → b ≠ i → l t a b = -(K' t a i + K' t b i) / 2 :=
    fun t {a b i} hab hai hbi => by
      have key : ∀ {i j : Fin 4}, a ≠ i → b ≠ i → a ≠ j → b ≠ j →
          K' t a i + K' t b i = K' t a j + K' t b j := fun {i j} hai hbi haj hbj => by
        rcases eq_or_ne i j with rfl | hij
        · rfl
        obtain ⟨π, hπ, rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
          exists_even_edge a b i j hab hai hbi haj hbj hij
        · linear_combination (hK'w t π hπ).1 - (hK'w t π hπ).2
        · linear_combination (hK'w t π hπ).2 - (hK'w t π hπ).1
      simp only [l]
      rw [key (thirdVertex_ne a b).1 (thirdVertex_ne a b).2 hai hbi]
  obtain ⟨k, hk⟩ := T.exists_edgeLift l (fun t a b hab => by
    rw [hl t hab (thirdVertex_ne a b).1 (thirdVertex_ne a b).2,
      hl t hab.symm (thirdVertex_ne a b).2 (thirdVertex_ne a b).1, add_comm])
      fun f a b hab ha hb => by
    have h1 := hK'g (T.side (f, false)).1 ha
    have h2 := hK'g (T.side (f, false)).1 hb
    rw [neighbourSide_side_false, gluingPerm_side_false] at h1 h2
    have hp : ∀ {x : Fin 4}, x ≠ (T.side (f, false)).2 → T.perm f x ≠ (T.side (f, true)).2 :=
      fun hx => T.perm_apex f ▸ (T.perm f).injective.ne hx
    rw [hl _ hab ha hb, hl _ ((T.perm f).injective.ne hab) (hp ha) (hp hb), h1, h2]
  refine ⟨k, fun e => ?_, fun t j => ?_⟩
  · obtain ⟨t, a, b, hab, rfl⟩ := T.exists_joinEdge e
    obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
    have hne : ∀ {i j : Fin 4}, i ≠ j → π i ≠ π j := fun h => π.injective.ne h
    obtain ⟨h1, -, h2⟩ := sideVec_eq D t hπ
    rw [hk t _ _ hab, hl t hab (hne (by decide)) (hne (show (1 : Fin 4) ≠ 2 by decide)),
      mul_div_cancel₀ _ two_ne_zero, exp_neg, exp_add, hK'e t (hne (by decide)),
      hK'e t (hne (by decide)), D.edgeAreaSq_joinEdge t hab, h1, h2]
    have h3 := hσ (s t (π 2))
    have h4 := D.w_ne t hab
    have h5 := D.w_ne t (hne (show (0 : Fin 4) ≠ 3 by decide))
    have h6 := D.w_ne t (hne (show (1 : Fin 4) ≠ 3 by decide))
    refine inv_eq_of_mul_eq_one_left ?_
    rw [Decoration.sideLen, Decoration.sideLen, D.w_swap t (π 0) (π 3), D.w_swap t (π 0) (π 1)]
    field_simp
    linear_combination h3
  · obtain ⟨π, hπ, rfl⟩ : ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧
        (leadingEdge π).parameterIndex = j := by
      clear hl hk
      revert j
      decide +kernel
    have hne : ∀ {i j : Fin 4}, i ≠ j → π i ≠ π j := fun h => π.injective.ne h
    have h1 := sign_smul_sub (T.pairWeight k t) π
    have h2 := pairWeight_leading k t (π * swap 1 2)
    have h3 := pairWeight_leading k t (π * swap 1 3)
    simp only [Perm.mul_apply, show swap (1 : Fin 4) 2 0 = 0 by decide,
      show swap (1 : Fin 4) 2 1 = 2 by decide, show swap (1 : Fin 4) 2 2 = 1 by decide,
      show swap (1 : Fin 4) 2 3 = 3 by decide, show swap (1 : Fin 4) 3 0 = 0 by decide,
      show swap (1 : Fin 4) 3 1 = 3 by decide, show swap (1 : Fin 4) 3 2 = 2 by decide,
      show swap (1 : Fin 4) 3 3 = 1 by decide] at h2 h3
    rw [hπ, Units.val_one, one_smul, h2, h3, hk t _ _ (hne (by decide)), hk t _ _ (hne (by decide)),
      hk t _ _ (hne (by decide)), hk t _ _ (hne (by decide)),
      hl t (i := π 3) (hne (by decide)) (hne (by decide)) (hne (by decide)),
      hl t (i := π 2) (hne (by decide)) (hne (by decide)) (hne (by decide)),
      hl t (i := π 2) (hne (by decide)) (hne (by decide)) (hne (by decide)),
      hl t (i := π 3) (hne (by decide)) (hne (by decide)) (hne (by decide))] at h1
    rw [h1]
    obtain ⟨h4, h5⟩ := hK'w t π hπ
    linear_combination -(h4 + h5) / 2

/-- The exponential of a length of an edge is an area up to sign. -/
theorem exp_joinEdge_sq (D : T.Decoration) {k : T.Edge → ℂ}
    (hk : ∀ e, exp (2 * k e) = D.edgeAreaSq e) (t : T.Tet) {a b : Fin 4} (h : a ≠ b) :
    exp (k (T.joinEdge t a b)) ^ 2 = D.w t a b ^ 2 := by
  rw [← exp_nat_mul, ← D.edgeAreaSq_joinEdge t h, ← hk]
  norm_num

/-- The even orderings with a given third vertex. -/
theorem eq_of_even_of_apply_two : ∀ τ : Perm (Fin 4), Perm.sign τ = 1 → τ 2 = 2 →
    τ = 1 ∨ τ = swap 0 1 * swap 1 3 ∨ τ = swap 0 1 * swap 1 3 * (swap 0 1 * swap 1 3) := by
  decide +kernel

/-- **Lengths of the edges give signs of the sides.** -/
theorem exists_sideSign_of_edgeLengths (hO : T.IsOrientedIdeal) (D : T.Decoration) {k : T.Edge → ℂ}
    (hk : ∀ e, exp (2 * k e) = D.edgeAreaSq e) :
    ∃ s : T.Tet → Fin 4 → ℂ, (∀ t i, s t i * s t i = 1) ∧
      (∀ t i, s (T.neighbourSide t i).1 (T.neighbourSide t i).2 = -s t i) ∧
      ∀ t (π : Perm (Fin 4)), Perm.sign π = 1 → s t (π 2) =
        exp (k (T.joinEdge t (π 1) (π 3)) - k (T.joinEdge t (π 0) (π 1)) -
          k (T.joinEdge t (π 0) (π 3))) / D.sideLen t (π 0) (π 1) (π 3) := by
  let S : T.Tet → Perm (Fin 4) → ℂ := fun t π =>
    exp (k (T.joinEdge t (π 1) (π 3)) - k (T.joinEdge t (π 0) (π 1)) -
      k (T.joinEdge t (π 0) (π 3))) / D.sideLen t (π 0) (π 1) (π 3)
  have hsymm : ∀ t a b, k (T.joinEdge t a b) = k (T.joinEdge t b a) := fun t a b => by
    rw [Decoration.joinEdge_symm]
  have hS : ∀ t π, S t (π * (swap 0 1 * swap 1 3)) = S t π := fun t π => by
    have hne : ∀ {i j : Fin 4}, i ≠ j → π i ≠ π j := fun h => π.injective.ne h
    have h01 := D.w_ne t (hne (show (0 : Fin 4) ≠ 1 by decide))
    have h03 := D.w_ne t (hne (show (0 : Fin 4) ≠ 3 by decide))
    have h13 := D.w_ne t (hne (show (1 : Fin 4) ≠ 3 by decide))
    have e03 := exp_joinEdge_sq D hk t (hne (show (0 : Fin 4) ≠ 3 by decide))
    have e13 := exp_joinEdge_sq D hk t (hne (show (1 : Fin 4) ≠ 3 by decide))
    simp only [S, Perm.mul_apply, show (swap 0 1 * swap 1 3 : Perm (Fin 4)) 0 = 1 by decide,
      show (swap 0 1 * swap 1 3 : Perm (Fin 4)) 1 = 3 by decide,
      show (swap 0 1 * swap 1 3 : Perm (Fin 4)) 3 = 0 by decide]
    rw [hsymm t (π 3) (π 0), hsymm t (π 1) (π 0)]
    simp only [exp_sub, Decoration.sideLen, D.w_swap t (π 0) (π 3), D.w_swap t (π 0) (π 1)]
    have := exp_ne_zero (k (T.joinEdge t (π 0) (π 1)))
    have := exp_ne_zero (k (T.joinEdge t (π 0) (π 3)))
    have := exp_ne_zero (k (T.joinEdge t (π 1) (π 3)))
    field_simp
    rw [e03, e13]
    ring
  have hS' : ∀ t {π ρ : Perm (Fin 4)}, Perm.sign π = 1 → Perm.sign ρ = 1 → π 2 = ρ 2 →
      S t π = S t ρ := fun t {π ρ} hπ hρ h => by
    have h1 := eq_of_even_of_apply_two (ρ⁻¹ * π)
      (by rw [Perm.sign_mul, Perm.sign_inv, hπ, hρ, one_mul]) (by rw [Perm.mul_apply, h]; simp)
    rw [← mul_inv_cancel_left ρ π]
    rcases h1 with h1 | h1 | h1 <;> rw [h1]
    · rw [mul_one]
    · exact hS t ρ
    · rw [← mul_assoc, hS, hS]
  obtain ⟨p, hp, hp2⟩ : ∃ p : Fin 4 → Perm (Fin 4),
      (∀ i, Perm.sign (p i) = 1) ∧ ∀ i, p i 2 = i := by
    have h : ∀ i : Fin 4, ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧ π 2 = i := by decide +kernel
    choose p hp using h
    exact ⟨p, fun i => (hp i).1, fun i => (hp i).2⟩
  refine ⟨fun t i => S t (p i), fun t i => ?_, fun t i => ?_, fun t π hπ => hS' t (hp _) hπ (hp2 _)⟩
  · have hne : ∀ {j l : Fin 4}, j ≠ l → p i j ≠ p i l := fun h => (p i).injective.ne h
    have h01 := D.w_ne t (hne (show (0 : Fin 4) ≠ 1 by decide))
    have h03 := D.w_ne t (hne (show (0 : Fin 4) ≠ 3 by decide))
    have h13 := D.w_ne t (hne (show (1 : Fin 4) ≠ 3 by decide))
    have e01 := exp_joinEdge_sq D hk t (hne (show (0 : Fin 4) ≠ 1 by decide))
    have e03 := exp_joinEdge_sq D hk t (hne (show (0 : Fin 4) ≠ 3 by decide))
    have e13 := exp_joinEdge_sq D hk t (hne (show (1 : Fin 4) ≠ 3 by decide))
    simp only [S, exp_sub, Decoration.sideLen]
    have := exp_ne_zero (k (T.joinEdge t (p i 0) (p i 1)))
    have := exp_ne_zero (k (T.joinEdge t (p i 0) (p i 3)))
    field_simp
    rw [e01, e03, e13]
    ring
  · have hne : ∀ {j : Fin 4}, j ≠ 2 → p i j ≠ i := fun h => by
      conv_rhs => rw [← hp2 i]
      exact (p i).injective.ne h
    have hne' : ∀ {j l : Fin 4}, j ≠ l → p i j ≠ p i l := fun h => (p i).injective.ne h
    have h1 : Perm.sign (T.gluingPerm t i * p i * swap 1 3) = 1 := by
      rw [Perm.sign_mul, Perm.sign_mul, hp, hO.sign_gluingPerm, Perm.sign_swap (by decide)]
      rfl
    show S _ (p _) = -S t (p i)
    rw [hS' _ (hp _) h1 (by
      rw [hp2, Perm.mul_apply, Perm.mul_apply, show swap (1 : Fin 4) 3 2 = 2 by decide, hp2,
        gluingPerm_apply_self])]
    simp only [S, Perm.mul_apply, show swap (1 : Fin 4) 3 0 = 0 by decide,
      show swap (1 : Fin 4) 3 1 = 3 by decide, show swap (1 : Fin 4) 3 3 = 1 by decide]
    rw [D.sideLen_glue t (hne (by decide)) (hne (by decide)) (hne (by decide)),
      T.joinEdge_neighbourSide (hne' (by decide)) (hne (by decide)) (hne (by decide)),
      T.joinEdge_neighbourSide (hne' (by decide)) (hne (by decide)) (hne (by decide)),
      T.joinEdge_neighbourSide (hne' (by decide)) (hne (by decide)) (hne (by decide)),
      D.sideLen_swap t _ (p i 1) (p i 3), div_neg, hsymm t (p i 3) (p i 1), sub_right_comm]

/-- **Lengths of the edges give a strong flattening.** -/
theorem isStrongFlattening_of_edgeLengths (hO : T.IsOrientedIdeal) (D : T.Decoration)
    {z : T.Tet → ℂ} (hz : ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2)) {k : T.Edge → ℂ}
    (hk : ∀ e, exp (2 * k e) = D.edgeAreaSq e) {F : T.Tet → Flattening}
    (hFz : ∀ t, (F t).z.1 = z t)
    (hw : ∀ t j, (F t).logParam j = T.pairWeight k t (j + 1) - T.pairWeight k t (j + 2)) :
    FurtherNotions.IsStrongFlattening T z F := by
  classical
  refine ⟨hO, hFz, fun e => ?_, fun L => ?_, fun m γ hγ => ?_⟩
  · have hs : ∀ t j, (T.edgeCount e t j : ℂ) = T.pairWeight (Pi.single e 1) t j := fun t j => by
      rw [← T.sum_mul_edgeCount]
      simp [Pi.single_apply]
    rw [← sum_pairWeight_wedge hO k (Pi.single e 1)]
    refine sum_congr rfl fun t _ => ?_
    simp only [hs, hw, Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 by rfl,
      show (1 : Fin 3) + 1 = 2 by rfl, show (2 : Fin 3) + 1 = 0 by rfl,
      show (0 : Fin 3) + 2 = 2 by rfl, show (1 : Fin 3) + 2 = 0 by rfl,
      show (2 : Fin 3) + 2 = 1 by rfl]
    ring
  · simp only [hw]
    exact sum_cornerCount_mul_sub L k
  · obtain ⟨s, hs, hsg, hsw⟩ := exists_sideSign_of_edgeLengths hO D hk
    have heven : ∀ t (π : Perm (Fin 4)), Perm.sign π = 1 →
        StrongFlattening.paritySign ((F t).parity (leadingEdge π).parameterIndex) =
          -(s t (π 2) * s t (π 3)) := fun t π hπ => by
      have hne : ∀ {i j : Fin 4}, i ≠ j → π i ≠ π j := fun h => π.injective.ne h
      have h1 := hsw t π hπ
      have h2 := hsw t (π * (swap 0 1 * swap 2 3)) (by
        rw [Perm.sign_mul, hπ, Perm.sign_mul, Perm.sign_swap (by decide),
          Perm.sign_swap (by decide)]
        rfl)
      simp only [Perm.mul_apply, show (swap 0 1 * swap 2 3 : Perm (Fin 4)) 0 = 1 by decide,
        show (swap 0 1 * swap 2 3 : Perm (Fin 4)) 1 = 0 by decide,
        show (swap 0 1 * swap 2 3 : Perm (Fin 4)) 2 = 3 by decide,
        show (swap 0 1 * swap 2 3 : Perm (Fin 4)) 3 = 2 by decide] at h2
      have h3 := exp_logParam (F t) (leadingEdge π).parameterIndex
      have h4 := sign_smul_sub (T.pairWeight k t) π
      have h5 := pairWeight_leading k t (π * swap 1 2)
      have h6 := pairWeight_leading k t (π * swap 1 3)
      simp only [Perm.mul_apply, show swap (1 : Fin 4) 2 0 = 0 by decide,
        show swap (1 : Fin 4) 2 1 = 2 by decide, show swap (1 : Fin 4) 2 2 = 1 by decide,
        show swap (1 : Fin 4) 2 3 = 3 by decide, show swap (1 : Fin 4) 3 0 = 0 by decide,
        show swap (1 : Fin 4) 3 1 = 3 by decide, show swap (1 : Fin 4) 3 2 = 2 by decide,
        show swap (1 : Fin 4) 3 3 = 1 by decide] at h5 h6
      rw [hπ, Units.val_one, one_smul, h5, h6, ← hw] at h4
      have h7 := D.sideLen_shape hz t π
      rw [hπ, Units.val_one, zpow_neg, zpow_one, ← hFz] at h7
      have he : edgeParameters (F t).z.1 (leadingEdge π).parameterIndex ≠ 0 :=
        Decoration.edgeParameters_ne_zero (F t).z.2.1 (F t).z.2.2 _
      have h8 := exp_joinEdge_sq D hk t (hne (show (0 : Fin 4) ≠ 1 by decide))
      have h01 := D.w_ne t (hne (show (0 : Fin 4) ≠ 1 by decide))
      have h02 := D.w_ne t (hne (show (0 : Fin 4) ≠ 2 by decide))
      have h03 := D.w_ne t (hne (show (0 : Fin 4) ≠ 3 by decide))
      have h12 := D.w_ne t (hne (show (1 : Fin 4) ≠ 2 by decide))
      have h13 := D.w_ne t (hne (show (1 : Fin 4) ≠ 3 by decide))
      rw [Decoration.joinEdge_symm t (π 1) (π 0)] at h2
      simp only [Decoration.sideLen, D.w_swap t (π 0) (π 1), exp_sub] at h1 h2 h7
      rw [h4, exp_sub, exp_add, exp_add] at h3
      have h9 : edgeParameters (F t).z.1 (leadingEdge π).parameterIndex =
          D.w t (π 1) (π 3) * D.w t (π 0) (π 2) / (D.w t (π 1) (π 2) * D.w t (π 0) (π 3)) := by
        rw [eq_div_iff (mul_ne_zero h12 h03)]
        field_simp at h7
        linear_combination h7
      refine mul_right_cancel₀ he ?_
      rw [← h3, h1, h2, h9, Decoration.joinEdge_symm t (π 2) (π 1)]
      have := exp_ne_zero (k (T.joinEdge t (π 0) (π 1)))
      have := exp_ne_zero (k (T.joinEdge t (π 0) (π 3)))
      have := exp_ne_zero (k (T.joinEdge t (π 1) (π 2)))
      field_simp
      rw [h8]
    have hall : ∀ t (π : Perm (Fin 4)),
        StrongFlattening.paritySign ((F t).parity (leadingEdge π).parameterIndex) =
          -(s t (π 2) * s t (π 3)) := fun t π => by
      rcases Int.units_eq_one_or (Perm.sign π) with h | h
      · exact heven t π h
      · have h1 := heven t (π * swap 0 1) (by
          rw [Perm.sign_mul, h, Perm.sign_swap (by decide)]
          rfl)
        rwa [show leadingEdge (π * swap 0 1) = leadingEdge π from Subtype.ext (pair_comm _ _),
          Perm.mul_apply, Perm.mul_apply, show swap (0 : Fin 4) 1 2 = 2 by decide,
          show swap (0 : Fin 4) 1 3 = 3 by decide] at h1
    have hprod : ∀ (u : Finset (Fin (m + 1))) (f : Fin (m + 1) → ZMod 2),
        StrongFlattening.paritySign (∑ i ∈ u, f i) =
          ∏ i ∈ u, StrongFlattening.paritySign (f i) := fun u f => by
      induction u using Finset.induction_on with
      | empty => simp [StrongFlattening.paritySign]
      | insert i u hi ih => rw [sum_insert hi, prod_insert hi, StrongFlattening.paritySign_add, ih]
    apply StrongFlattening.paritySign_injective
    have h1 : ∏ k, s (γ k).1 ((γ k).2 2) = ∏ k, -s (γ k).1 ((γ k).2 3) := by
      rw [← Equiv.prod_comp (Equiv.addRight 1) fun k => s (γ k).1 ((γ k).2 2)]
      refine prod_congr rfl fun k _ => ?_
      rw [← hsg, ← hγ k]
      rfl
    rw [hprod, prod_congr rfl fun k _ => (hall _ _).trans (mul_neg _ _).symm, prod_mul_distrib, h1,
      ← prod_mul_distrib, prod_congr rfl fun k _ => (neg_mul_neg _ _).trans (hs _ _),
      prod_const_one]
    simp [StrongFlattening.paritySign]

/-! ### Decorated tetrahedra -/

/-- Vectors up to sign at the vertices of the tetrahedra that correspond to each other across the
faces are a decoration. -/
theorem exists_decoration (u : T.Tet → Fin 4 → SignedVec)
    (hu : ∀ t a b, a ≠ b → areaSq (u t a) (u t b) ≠ 0)
    (hside : ∀ t i, ∃ A : SL(2, ℂ), ∀ b ≠ i,
      A • u t b = u (T.neighbourSide t i).1 (T.gluingPerm t i b)) :
    ∃ D : T.Decoration, ∀ t a b, D.w t a b = CrossRatioCocycle.area (u t a).rep (u t b).rep := by
  choose A hA using hside
  refine ⟨{ v := fun t a => ![(u t a).rep.1, (u t a).rep.2]
            trans := A
            omega_ne := fun t a b h => pow_ne_zero_iff two_ne_zero |>.1 (hu t a b h)
            parallel := fun t b a h => ?_ }, fun t a b => rfl⟩
  have h1 := hA t b a h
  rw [← (u t a).mk_rep, smul_mk, ← (u (T.neighbourSide t b).1 (T.gluingPerm t b a)).mk_rep,
    SignedVec.mk_eq_mk] at h1
  rw [Hyperbolic.Spinor.adjoint_sqVec]
  rcases h1 with h1 | h1 <;>
  · have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    simp only [act] at h2 h3
    simp [sqVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h2, h3]

/-- The log parameters of a decorated tetrahedron when the vertices `2` and `3` are exchanged. -/
theorem logParam_flattening_permute (σ : Simplex 4) (t : T.Tet) {k : T.Edge → ℂ}
    (h : ∀ a b, a ≠ b → σ.len a b = k (T.joinEdge t a b)) (j : Fin 3) :
    (flattening (permute (swap 2 3) σ)).logParam j =
      T.pairWeight k t (j + 1) - T.pairWeight k t (j + 2) := by
  have h0 := (logParam_flattening (permute (swap 2 3) σ)).1
  have h1 := (logParam_flattening (permute (swap 2 3) σ)).2
  have h2 : (flattening (permute (swap 2 3) σ)).logParam 2 =
    -(flattening (permute (swap 2 3) σ)).logParam 0 -
      (flattening (permute (swap 2 3) σ)).logParam 1 := rfl
  change _ = σ.len 0 2 + σ.len 1 3 - σ.len 0 3 - σ.len 1 2 at h0
  change _ = σ.len 0 3 + σ.len 1 2 - σ.len 0 1 - σ.len 3 2 at h1
  rw [h _ _ (by decide), h _ _ (by decide), h _ _ (by decide), h _ _ (by decide)] at h0 h1
  rw [Decoration.joinEdge_symm t 3 2] at h1
  rw [h0, h1] at h2
  fin_cases j
  · refine h0.trans ?_
    show _ = k (T.joinEdge t 0 2) + k (T.joinEdge t 1 3) -
      (k (T.joinEdge t 0 3) + k (T.joinEdge t 1 2))
    ring
  · refine h1.trans ?_
    show _ = k (T.joinEdge t 0 3) + k (T.joinEdge t 1 2) -
      (k (T.joinEdge t 0 1) + k (T.joinEdge t 2 3))
    ring
  · refine h2.trans ?_
    show _ = k (T.joinEdge t 0 1) + k (T.joinEdge t 2 3) -
      (k (T.joinEdge t 0 2) + k (T.joinEdge t 1 3))
    ring

/-- Decorated tetrahedra with given lengths of the edges. -/
theorem exists_simplex_of_edgeLengths (u : T.Tet → Fin 4 → SignedVec) (D : T.Decoration)
    (hD : ∀ t a b, D.w t a b = CrossRatioCocycle.area (u t a).rep (u t b).rep) {k : T.Edge → ℂ}
    (hk : ∀ e, exp (2 * k e) = D.edgeAreaSq e) :
    ∃ S : T.Tet → Simplex 4, (∀ t, (S t).vertex = u t) ∧
      ∀ t a b, a ≠ b → (S t).len a b = k (T.joinEdge t a b) :=
  ⟨fun t =>
    { vertex := u t
      len := fun a b => if a = b then 0 else k (T.joinEdge t a b)
      len_comm := fun a b => by simp only [eq_comm (a := a), Decoration.joinEdge_symm t a]
      len_self := fun a => if_pos rfl
      exp_len := fun a b h => by rw [if_neg h, hk, D.edgeAreaSq_joinEdge t h, hD, areaSq] },
    fun _ => rfl, fun _ _ _ h => if_neg h⟩

/-- The shapes in terms of the areas of a decoration. -/
theorem shape_eq_pairProd {z : T.Tet → ℂ} {u : T.Tet → Fin 4 → SignedVec}
    (hz : ∀ t, z t = CrossRatioCocycle.ratio (u t 0).rep (u t 1).rep (u t 3).rep (u t 2).rep)
    {D : T.Decoration}
    (hD : ∀ t a b, D.w t a b = CrossRatioCocycle.area (u t a).rep (u t b).rep) (t : T.Tet) :
    z t = -(D.pairProd t 1 / D.pairProd t 2) := by
  rw [hz, CrossRatioCocycle.ratio, ← hD, ← hD, ← hD, ← hD]
  show _ = -(D.w t 0 2 * D.w t 3 1 / (D.w t 0 3 * D.w t 1 2))
  rw [D.w_swap t 1 3]
  ring

/-- **Strong flattenings are logarithms of areas.**  A strong flattening of the shapes of decorated
tetrahedra is that of lengths of the edges of the triangulation. -/
theorem exists_lengths {z : T.Tet → ℂ} {F : T.Tet → Flattening}
    (hF : FurtherNotions.IsStrongFlattening T z F) (u : T.Tet → Fin 4 → SignedVec)
    (hu : ∀ t a b, a ≠ b → areaSq (u t a) (u t b) ≠ 0)
    (hz : ∀ t, z t = CrossRatioCocycle.ratio (u t 0).rep (u t 1).rep (u t 3).rep (u t 2).rep)
    (hside : ∀ t i, ∃ A : SL(2, ℂ), ∀ b ≠ i,
      A • u t b = u (T.neighbourSide t i).1 (T.gluingPerm t i b)) :
    ∃ S : T.Tet → Simplex 4, (∀ t, (S t).vertex = u t) ∧
      (∀ t i b c, b ≠ i → c ≠ i → (S (T.neighbourSide t i).1).len (T.gluingPerm t i b)
        (T.gluingPerm t i c) = (S t).len b c) ∧
      ∀ t, flattening (permute (swap 2 3) (S t)) = F t := by
  obtain ⟨D, hD⟩ := exists_decoration u hu hside
  obtain ⟨k, hk, hkF⟩ := exists_edgeLengths D (shape_eq_pairProd hz hD) hF
  obtain ⟨S, hSu, hS⟩ := exists_simplex_of_edgeLengths u D hD hk
  refine ⟨S, hSu, fun t i b c hb hc => ?_, fun t => ?_⟩
  · rcases eq_or_ne b c with rfl | hbc
    · rw [Simplex.len_self, Simplex.len_self]
    · rw [hS _ _ _ ((T.gluingPerm t i).injective.ne hbc), hS t b c hbc,
        T.joinEdge_neighbourSide hbc hb hc]
  · have h1 := fun j => (logParam_flattening_permute (S t) t (hS t) j).trans (hkF t j).symm
    have h2 : (flattening (permute (swap 2 3) (S t))).z = (F t).z := Subtype.ext (by
      rw [hF.2.1, hz, ← hSu]
      rfl)
    generalize flattening (permute (swap 2 3) (S t)) = G at *
    generalize F t = G' at *
    obtain ⟨x, p, q⟩ := G
    obtain ⟨y, p', q'⟩ := G'
    obtain rfl : x = y := h2
    obtain rfl : p = p' := Simplex.flatFst_injective x.1 (h1 0)
    obtain rfl : q = q' := Simplex.flatSnd_injective x.1 (h1 1)
    rfl

/-- **Decorated tetrahedra have strong flattenings.** -/
theorem exists_isStrongFlattening (hT : T.IsOrientedIdeal) {z : T.Tet → ℂ}
    (u : T.Tet → Fin 4 → SignedVec)
    (hu : ∀ t a b, a ≠ b → areaSq (u t a) (u t b) ≠ 0)
    (hz : ∀ t, z t = CrossRatioCocycle.ratio (u t 0).rep (u t 1).rep (u t 3).rep (u t 2).rep)
    (hside : ∀ t i, ∃ A : SL(2, ℂ), ∀ b ≠ i,
      A • u t b = u (T.neighbourSide t i).1 (T.gluingPerm t i b)) :
    ∃ F, FurtherNotions.IsStrongFlattening T z F := by
  obtain ⟨D, hD⟩ := exists_decoration u hu hside
  have hk : ∀ e, exp (2 * (log (D.edgeAreaSq e) / 2)) = D.edgeAreaSq e := fun e => by
    rw [mul_div_cancel₀ _ two_ne_zero, exp_log (D.edgeAreaSq_ne_zero e)]
  obtain ⟨S, hSu, hS⟩ := exists_simplex_of_edgeLengths u D hD hk
  refine ⟨_, isStrongFlattening_of_edgeLengths hT D (shape_eq_pairProd hz hD) hk (fun t => ?_)
    fun t j => logParam_flattening_permute (S t) t (hS t) j⟩
  rw [hz, ← hSu]
  rfl

end FurtherNotions.UnorderedGluing

end
