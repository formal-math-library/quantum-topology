/-
Signs of the transitions that make them flat.
-/
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.EdgePotential
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.FaceLabels

/-!
# Signed transitions

The faces of the orbits of the positive tetrahedra carry labels modulo two whose sum around each
edge is one more than the number of double steps. The transitions with these signs are inverse at
each face, have product one around each edge, and are equivariant.

## Main results

* `FiniteTypeFoundations.SpinLift.exists_labels`
* `FiniteTypeFoundations.SpinLift.isFlat_signedTransition`
-/

noncomputable section

open Hyperbolic.SiteCells Hyperbolic.SiteCells.Sites
open scoped Pointwise

namespace FiniteTypeFoundations.SpinLift

variable {ι : Type*} {S : Sites ι} {C : S.Centres} {G : Type*} [Group G] [MulAction G ι]
  [DecidableEq ι] (ρ : S.Action G) (hC : ρ.IsEquivariant C)
  (hor : ∀ g, 0 < LinearMap.det (ρ.rep g))

include hC hor in
/-- The orientation of the tetrahedron chosen in an orbit. -/
theorem orientation_orbitRep (T : S.Tetrahedron) :
    (ρ.orbitRep (ρ.tetrahedronOrbit T)).orientation C = T.orientation C := by
  obtain ⟨g, hg⟩ := ρ.exists_smulFlag_orbitRep T
  conv_rhs => rw [← hg, ρ.orientation_smulFlag hC (hor g)]

/-- Two vertices are not of two given colours. -/
theorem exists_ne_zero_of_colours :
    ∀ k l : Fin 4, ∃ i : Fin 4, i ≠ k ∧ i ≠ l ∧ i ≠ 0 := by
  decide

include hC hor in
/-- **Labels of the faces that solve the equations of the edges.** -/
theorem exists_labels : ∃ lab : S.Tetrahedron → Fin 4 → ZMod 2,
    (∀ T k, lab (Tetrahedron.neighbour C T k) k = lab T k) ∧
    (∀ g T k, lab (ρ.smulFlag g T) k = lab T k) ∧
    ∀ k l, k < l → ∀ T : S.Tetrahedron, T.orientation C = 1 → ∀ m, 0 < m →
      edgePoint C k l T m = T → (∀ r, 0 < r → r < m → edgePoint C k l T r ≠ T) →
      ∑ r ∈ Finset.range m, (lab (edgePoint C k l T r) k + lab (edgeMid C k l T r) l) =
        (m : ZMod 2) + 1 := by
  classical
  have := ρ.finite_tetrahedronOrbits
  let part : ℤ → Type _ := fun s => {q : ρ.TetrahedronOrbit // (ρ.orbitRep q).orientation C = s}
  have : ∀ s, Fintype (part s) := fun s => Fintype.ofFinite _
  have hnb : ∀ (T : S.Tetrahedron) k,
      (Tetrahedron.neighbour C T k).orientation C = -T.orientation C := fun T k =>
    Tetrahedron.orientation_neighbour C (Tetrahedron.neighbour_ne C T k)
      fun _ hj => Tetrahedron.neighbour_vertex C T hj
  have hflip : ∀ q k, (ρ.pairing C ((ρ.pairing C (q, k)).1, k)).1 = q := fun q k =>
    congrArg Prod.fst (ρ.pairing_pairing (q, k))
  let σ : Fin 4 → part 1 ≃ part (-1) := fun k =>
    { toFun := fun q => ⟨(ρ.pairing C (q.1, k)).1, by rw [ρ.orientation_pairing hC hor, q.2]⟩
      invFun := fun q => ⟨(ρ.pairing C (q.1, k)).1, by
        rw [ρ.orientation_pairing hC hor, q.2, neg_neg]⟩
      left_inv := fun q => Subtype.ext (hflip q.1 k)
      right_inv := fun q => Subtype.ext (hflip q.1 k) }
  obtain ⟨x, hx⟩ := exists_face_labels σ
  let pos : ∀ T : S.Tetrahedron, T.orientation C = 1 → part 1 := fun T h =>
    ⟨ρ.tetrahedronOrbit T, (orientation_orbitRep ρ hC hor T).trans h⟩
  have hneg : ∀ (T : S.Tetrahedron) k, T.orientation C ≠ 1 →
      (Tetrahedron.neighbour C T k).orientation C = 1 := fun T k h => by
    rw [hnb, (orientation_eq_or C T).resolve_left h, neg_neg]
  let lab : S.Tetrahedron → Fin 4 → ZMod 2 := fun T k =>
    if h : T.orientation C = 1 then x (pos T h) k
    else x (pos _ (hneg T k h)) k
  refine ⟨lab, fun T k => ?_, fun g T k => ?_, fun k l hkl T hT m hm hclose hmin => ?_⟩
  · by_cases h : T.orientation C = 1
    · have h' : (Tetrahedron.neighbour C T k).orientation C ≠ 1 := by rw [hnb, h]; decide
      simp only [lab, dif_pos h, dif_neg h', pos, Tetrahedron.neighbour_neighbour]
    · simp only [lab, dif_neg h, dif_pos (hneg T k h)]
  · have e := ρ.orientation_smulFlag hC (hor g) T
    by_cases h : Tetrahedron.orientation C T = 1
    · simp only [lab, dif_pos h, dif_pos (e.trans h), pos, ρ.tetrahedronOrbit_smulFlag]
    · have h' : Tetrahedron.orientation C (ρ.smulFlag g T) ≠ 1 := e.symm ▸ h
      simp only [lab, dif_neg h, dif_neg h', pos, ρ.neighbour_smulFlag,
        ρ.tetrahedronOrbit_smulFlag]
  set π := (σ k).trans (σ l).symm
  have hP := orientation_edgePoint C (k := k) (l := l) hT
  let t : ℕ → part 1 := fun r => pos _ (hP r).1
  have hπ : ∀ r, (π ^ r) (t 0) = t r := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      refine Subtype.ext ?_
      show (ρ.pairing C ((ρ.pairing C (ρ.tetrahedronOrbit _, k)).1, l)).1 = ρ.tetrahedronOrbit _
      rw [ρ.pairing_tetrahedronOrbit, ρ.pairing_tetrahedronOrbit, edgePoint_succ]
  have hper : t m = t 0 := Subtype.ext (congrArg ρ.tetrahedronOrbit hclose)
  have hinj : Set.InjOn t (Finset.range m) := by
    suffices H : ∀ r s, r < s → s < m → t r ≠ t s by
      intro r hr s hs e
      rcases lt_trichotomy r s with h | h | h
      exacts [absurd e (H r s h (Finset.mem_range.1 hs)), h,
        absurd e.symm (H s r h (Finset.mem_range.1 hr))]
    intro r s hrs hs e
    have hd : t (s - r) = t 0 := by
      refine (π ^ r).injective ?_
      rw [hπ r, ← hπ (s - r), ← Equiv.Perm.mul_apply, ← pow_add, hπ, Nat.add_sub_cancel' hrs.le, e]
    obtain ⟨g, hg⟩ := ρ.exists_smulFlag_orbitRep (edgePoint C k l T (s - r))
    obtain ⟨g', hg'⟩ := ρ.exists_smulFlag_orbitRep T
    rw [show ρ.tetrahedronOrbit (edgePoint C k l T (s - r)) = ρ.tetrahedronOrbit T from
      congrArg Subtype.val hd] at hg
    have hmove : ρ.smulFlag (g * g'⁻¹) T = edgePoint C k l T (s - r) := by
      conv_lhs => rw [← hg']
      rw [← ρ.mul_smulFlag, inv_mul_cancel_right]
      exact hg
    obtain ⟨i, hik, hil, hi0⟩ := exists_ne_zero_of_colours k l
    have hfix : ∀ r, (edgePoint C k l T r).vertex i = T.vertex i := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [edgePoint_succ, Tetrahedron.neighbour_vertex C _ hil, edgeMid,
          Tetrahedron.neighbour_vertex C _ hik, ih]
    have hA := congrArg (fun U : S.Tetrahedron => U.vertex i) hmove
    simp only [Action.smulFlag_vertex, hfix] at hA
    rw [ρ.eq_one_of_smul_eq (T.one_lt_card_vertex hi0) hA, ρ.one_smulFlag] at hmove
    exact hmin (s - r) (by omega) (by omega) hmove.symm
  have horbit : orbit π (t 0) = (Finset.range m).image t := by
    ext u
    simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_range]
    refine ⟨fun h => ?_, fun ⟨r, _, hr⟩ => ⟨r, by rw [zpow_natCast, hπ, hr]⟩⟩
    obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
    have hm' : ∀ q, (π ^ (m * q)) (t 0) = t 0 := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hπ m, hper, ih]
    refine ⟨i % m, Nat.mod_lt _ hm, ?_⟩
    rw [← hi, ← hπ, ← congrArg (π ^ (i % m)) (hm' (i / m)), ← Equiv.Perm.mul_apply, ← pow_add,
      Nat.mod_add_div]
  have hx' := hx k l hkl (t 0)
  rw [horbit, Finset.card_image_of_injOn hinj, Finset.card_range,
    Finset.sum_image hinj] at hx'
  have hshift : ∑ r ∈ Finset.range m, x (t (r + 1)) l = ∑ r ∈ Finset.range m, x (t r) l := by
    have h1 := Finset.sum_range_succ (fun r => x (t r) l) m
    rw [Finset.sum_range_succ', hper] at h1
    exact add_right_cancel h1
  rw [← hx', Finset.sum_add_distrib, Finset.sum_add_distrib, ← hshift]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => ?_)
    (Finset.sum_congr rfl fun r _ => ?_)
  · simp only [lab, dif_pos (hP r).1, t]
  · have h' : (edgeMid C k l T r).orientation C ≠ 1 := by rw [(hP r).2]; decide
    simp only [lab, dif_neg h', t, pos, edgePoint_succ]

variable (C) in
/-- A transition with a sign, as a unit. -/
def signedTransition (lab : S.Tetrahedron → Fin 4 → ZMod 2) (T : S.Tetrahedron) (k : Fin 4) :
    Clˣ where
  val := sgn (lab T k) • transition C T k
  inv := sgn (lab T k) • transition C (Tetrahedron.neighbour C T k) k
  val_inv := by
    have h := transition_mul_transition C (Tetrahedron.neighbour C T k) k
    rw [Tetrahedron.neighbour_neighbour] at h
    rw [smul_mul_assoc, mul_smul_comm, h, smul_smul, ← sgn_add, CharTwo.add_self_eq_zero]
    simp [sgn]
  inv_val := by
    rw [smul_mul_assoc, mul_smul_comm, transition_mul_transition, smul_smul, ← sgn_add,
      CharTwo.add_self_eq_zero]
    simp [sgn]

/-- **The signed transitions are flat.** -/
theorem isFlat_signedTransition {lab : S.Tetrahedron → Fin 4 → ZMod 2}
    (hnb : ∀ T k, lab (Tetrahedron.neighbour C T k) k = lab T k)
    (hsum : ∀ k l, k < l → ∀ T : S.Tetrahedron, T.orientation C = 1 → ∀ m, 0 < m →
      edgePoint C k l T m = T → (∀ r, 0 < r → r < m → edgePoint C k l T r ≠ T) →
      ∑ r ∈ Finset.range m, (lab (edgePoint C k l T r) k + lab (edgeMid C k l T r) l) =
        (m : ZMod 2) + 1) :
    IsFlat C (signedTransition C lab) := by
  refine ⟨fun T k => Units.ext ?_, fun k l hkl T hT m hm hclose hmin => Units.ext ?_⟩
  · show sgn _ • transition C _ k * (sgn _ • transition C T k) = 1
    rw [hnb, smul_mul_assoc, mul_smul_comm, transition_mul_transition, smul_smul, ← sgn_add,
      CharTwo.add_self_eq_zero]
    simp [sgn]
  have hval : ∀ r, ((loopProd C (signedTransition C lab) k l T r : Clˣ) : Cl) =
      sgn (∑ s ∈ Finset.range r, (lab (edgePoint C k l T s) k + lab (edgeMid C k l T s) l)) •
        edgeLoop C k l T r := by
    intro r
    induction r with
    | zero => simp [loopProd, edgeLoop, sgn]
    | succ r ih =>
      rw [loopProd, edgeLoop, Units.val_mul, Units.val_mul, ih, Finset.sum_range_succ, sgn_add,
        sgn_add]
      show sgn _ • transition C _ l * (sgn _ • transition C _ k) * _ = _
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [hval, hsum k l hkl T hT m hm hclose hmin,
    edgeLoop_eq_sgn C hkl hT hm hclose hmin, smul_smul, ← sgn_add, CharTwo.add_self_eq_zero]
  simp [sgn]

end FiniteTypeFoundations.SpinLift

end
