/-
Developing vectors of a triangulation on a Farey set with prescribed shear parameters.
-/
import Canon.Lemmas.FareySet.DualTree
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Developing a triangulation with prescribed shear parameters

Let `T` be an ideal triangulation on a Farey set and let `x` give an element of a commutative
ring to every index.  A family `Z` of homogeneous coordinates, one vector for every cusp, is
developing for `x` when the two ends of an edge are independent and, at every lifted square
`v₁ v₂ v₃ v₄` with diagonal `v₂ v₄` of index `i`, the cross-ratio of the four vectors is `x i`:
`x i * [v₁ v₂] * [v₃ v₄] + [v₁ v₄] * [v₃ v₂] = 0` for the determinant `[u v]`.

Starting from one face, such a family is built by recursion on the number of edges that separate
a cusp from that face (`FareySet.Developing.vec`); it is given by polynomials in `x`, it is unique
up to a linear map and scalars, and for positive real `x` it respects the cyclic order of the
cusps.

## Main results

* `FareySet.Developing.isDeveloping_vec`: the recursion gives a developing family.
* `FareySet.Developing.exists_linear_eq`: uniqueness.
* `FareySet.Developing.orient_pos`, `FareySet.Developing.cross_mul_pos`: for positive parameters
  the order of the cusps is respected, and two edges without a common end are not linked.
-/

namespace FareySet

namespace Developing

/-- The determinant of two homogeneous coordinate vectors. -/
def hdet {R : Type*} [CommRing R] (u v : R × R) : R := u.1 * v.2 - u.2 * v.1

/-- The product of the three determinants along a cyclically ordered triple of vectors; over the
reals its sign is the orientation of the three points of the projective line. -/
def orient {R : Type*} [CommRing R] (u v w : R × R) : R := hdet u v * hdet v w * hdet w u

/-- The determinant of two vectors changes sign when they are exchanged. -/
theorem hdet_swap {R : Type*} [CommRing R] (u v : R × R) : hdet v u = -hdet u v := by
  simp [hdet]; ring

/-- The determinant of a vector with itself vanishes. -/
theorem hdet_self {R : Type*} [CommRing R] (u : R × R) : hdet u u = 0 := by
  simp [hdet]; ring

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} (T : IdealTriangulation G p cusp ι)

/-- A family of homogeneous coordinate vectors is developing for the parameters `x`: edges have
independent ends and every lifted square has the cross-ratio prescribed by its diagonal. -/
def IsDeveloping {R : Type*} [CommRing R] (x : ι → R) (Z : C → R × R) : Prop :=
  (∀ a b : C, T.IsEdge s(a, b) → hdet (Z a) (Z b) ≠ 0) ∧
    ∀ (v₁ v₂ v₃ v₄ : C) (i : ι), T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some i →
      x i * hdet (Z v₁) (Z v₂) * hdet (Z v₃) (Z v₄) +
        hdet (Z v₁) (Z v₄) * hdet (Z v₃) (Z v₂) = 0

/-- A face of the triangulation from which the development starts. -/
abbrev BaseFace : Type _ := {F : C × C × C // IdealTriangulation.IsCorner T.label F.1 F.2.1 F.2.2}

/-- A triangulation has a face. -/
theorem nonempty_baseFace : Nonempty (BaseFace T) := by
  obtain ⟨a, b, c, habc⟩ := T.exists_three
  have hab : a ≠ b := habc.1
  have hbc : b ≠ c := habc.2.1
  have hac : a ≠ c := habc.2.2
  obtain ⟨u, v, hu⟩ : ∃ u v : C, T.IsEdge s(u, v) := by
    by_cases he : T.IsEdge s(a, b)
    · exact ⟨a, b, he⟩
    · obtain ⟨u, v, h, -⟩ := T.exists_isEdge_crosses hab he
      exact ⟨u, v, h⟩
  obtain ⟨w, hw⟩ : ∃ w : C, w ≠ u ∧ w ≠ v := by
    by_contra hn
    push Not at hn
    have k1 := hn a
    have k2 := hn b
    have k3 := hn c
    clear hn
    by_cases ha : a = u
    · subst ha
      exact hbc ((k2 hab.symm).trans (k3 hac.symm).symm)
    · have e := k1 ha
      by_cases hb : b = u
      · have hc' : c ≠ u := hb ▸ hbc.symm
        exact hac (e.trans (k3 hc').symm)
      · exact hab (e.trans (k2 hb).symm)
  rcases sbtw_or_sbtw hu.ne (Ne.symm hw.1) (Ne.symm hw.2) with h | h
  · -- `w` lies beyond the pair, from `v` to `u`
    obtain ⟨z, hz, h1, h2⟩ := T.exists_face (T.isEdge_comm.mp hu) (sbtw_cyclic_left h)
    exact ⟨⟨(v, z, u), hz, h1, h2, hu⟩⟩
  · obtain ⟨z, hz, h1, h2⟩ := T.exists_face hu h
    exact ⟨⟨(u, z, v), hz, h1, h2, T.isEdge_comm.mp hu⟩⟩

variable {T} (B : BaseFace T)

/-- The cusp is a vertex of the face from which the development starts. -/
def IsBase (c : C) : Prop := c = B.1.1 ∨ c = B.1.2.1 ∨ c = B.1.2.2

/-- The edge from `p` to `q` cuts the cusp `c` off from the first face. -/
def Cuts (p q c : C) : Prop := T.IsEdge s(p, q) ∧ sbtw p c q ∧ TripleOnArc q p B.1

/-- The edges that cut a cusp off from the first face. -/
def cutSet (c : C) : Set (Sym2 C) := {t | ∃ p q, t = s(p, q) ∧ Cuts B p q c}

/-- The number of edges that cut a cusp off from the first face. -/
noncomputable def rank (c : C) : ℕ := (cutSet B c).ncard

/-- Finitely many edges cut a cusp off from the first face. -/
theorem finite_cutSet (c : C) : (cutSet B c).Finite := by
  have hfin : (⋃ u ∈ ({B.1.1, B.1.2.1, B.1.2.2} : Set C),
      {t : Sym2 C | (T.label t).isSome ∧ Crosses s(c, u) t}).Finite :=
    (Set.toFinite _).biUnion fun u _ => T.finite_crosses _
  refine hfin.subset ?_
  rintro t ⟨p, q, rfl, he, hc, hB⟩
  simp only [Set.mem_iUnion, exists_prop]
  rcases exists_sbtw_of_tripleOnArc B.2.1 hB with h | h | h
  · exact ⟨_, by simp, he, crosses_of_sbtw_of_sbtw hc h⟩
  · exact ⟨_, by simp, he, crosses_of_sbtw_of_sbtw hc h⟩
  · exact ⟨_, by simp, he, crosses_of_sbtw_of_sbtw hc h⟩

/-- A cusp off the first face is cut off by one of its sides. -/
theorem exists_cuts {c : C} (hc : ¬ IsBase B c) : ∃ p q, Cuts B p q c := by
  obtain ⟨h, h1, h2, h3⟩ := B.2
  simp only [IsBase, not_or] at hc
  obtain ⟨⟨a, b, o⟩, hB⟩ := B
  obtain ⟨hca, hcb, hco⟩ := hc
  dsimp only at *
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
  have := hbot b
  have := hbot o
  have := hbot c
  simp only [Cuts, TripleOnArc, OnArc]
  by_cases k1 : sbtw a c b
  · exact ⟨a, b, h1, k1, by simp only [hL] at *; grind⟩
  by_cases k2 : sbtw b c o
  · exact ⟨b, o, h2, k2, by simp only [hL] at *; grind⟩
  refine ⟨o, a, h3, ?_, by simp only [hL] at *; grind⟩
  simp only [hL] at *
  grind

/-- The parent of a cusp off the first face: the innermost edge that cuts it off, whose face on
that side has the cusp for its third vertex, and the vertex of the face beyond it. -/
theorem exists_parent {c : C} (hc : ¬ IsBase B c) : ∃ p q r,
    Cuts B p q c ∧ T.IsEdge s(p, c) ∧ T.IsEdge s(c, q) ∧
      sbtw q r p ∧ T.IsEdge s(q, r) ∧ T.IsEdge s(r, p) := by
  classical
  obtain ⟨p₀, q₀, h₀⟩ := exists_cuts B hc
  -- the edge with the fewest cusps among those cutting `c` off: measured by the cutting edges
  -- inside
  have key : ∀ n : ℕ, ∀ p q, Cuts B p q c →
      {t ∈ cutSet B c | ∀ u ∈ t, OnArc p q u}.ncard ≤ n →
      ∃ p q, Cuts B p q c ∧ T.IsEdge s(p, c) ∧ T.IsEdge s(c, q) := by
    intro n
    induction n with
    | zero =>
      intro p q h hle
      exfalso
      have hmem : s(p, q) ∈ {t ∈ cutSet B c | ∀ u ∈ t, OnArc p q u} :=
        ⟨⟨p, q, rfl, h⟩, fun u hu => by
          rcases Sym2.mem_iff.mp hu with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)⟩
      have h1 := (Set.ncard_pos ((finite_cutSet B c).subset (Set.sep_subset _ _))).mpr ⟨_, hmem⟩
      omega
    | succ n ih =>
      intro p q h hle
      obtain ⟨z, hz, h1, h2⟩ := T.exists_face h.1 h.2.1
      by_cases hzc : z = c
      · exact ⟨p, q, h, hzc ▸ h1, hzc ▸ h2⟩
      -- `c` lies beyond one of the two new sides
      have hsub : ∀ u w, (u = p ∧ w = z ∨ u = z ∧ w = q) → T.IsEdge s(u, w) → sbtw u c w →
          ∃ p q, Cuts B p q c ∧ T.IsEdge s(p, c) ∧ T.IsEdge s(c, q) := by
        intro u w huw he hu
        obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw p
        have := hbot q
        have := hbot z
        have := hbot c
        have := hbot u
        have := hbot w
        have hB := h.2.2
        have hpcq := h.2.1
        have hcut : Cuts B u w c := by
          refine ⟨he, hu, ?_⟩
          have := hbot B.1.1
          have := hbot B.1.2.1
          have := hbot B.1.2.2
          simp only [TripleOnArc, OnArc, hL] at *
          grind
        refine ih u w hcut ?_
        have hss : {t ∈ cutSet B c | ∀ v ∈ t, OnArc u w v} ⊂
            {t ∈ cutSet B c | ∀ v ∈ t, OnArc p q v} := by
          refine Set.ssubset_iff_of_subset ?_ |>.mpr ⟨s(p, q), ⟨⟨p, q, rfl, h⟩, ?_⟩, ?_⟩
          · rintro t ⟨ht, ht'⟩
            refine ⟨ht, fun v hv => ?_⟩
            have hv' := ht' v hv
            have := hbot v
            simp only [OnArc, hL] at *
            grind
          · intro v hv
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · rintro ⟨-, ht'⟩
            have hv1 := ht' p (Sym2.mem_mk_left _ _)
            have hv2 := ht' q (Sym2.mem_mk_right _ _)
            simp only [OnArc, hL] at *
            grind
        have := Set.ncard_lt_ncard hss ((finite_cutSet B c).subset (Set.sep_subset _ _))
        omega
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw p
      have := hbot q
      have := hbot z
      have := hbot c
      by_cases hs : sbtw p c z
      · exact hsub p z (Or.inl ⟨rfl, rfl⟩) h1 hs
      · refine hsub z q (Or.inr ⟨rfl, rfl⟩) h2 ?_
        have hc' := h.2.1
        simp only [hL] at *
        grind
  obtain ⟨p, q, h, h1, h2⟩ := key _ p₀ q₀ h₀ le_rfl
  obtain ⟨b, hb⟩ : ∃ b, sbtw q b p := by
    rcases exists_sbtw_of_tripleOnArc B.2.1 h.2.2 with h' | h' | h' <;> exact ⟨_, h'⟩
  obtain ⟨r, hr, h3, h4⟩ := T.exists_face (T.isEdge_comm.mp h.1) hb
  exact ⟨p, q, r, h, h1, h2, hr, h3, h4⟩

/-- The end of an edge that leaves a cusp strictly inside the arc of another edge stays on that
closed arc. -/
theorem onArc_of_sbtw {u w v z : C} (he : T.IsEdge s(u, w)) (hv : sbtw u v w)
    (hz : T.IsEdge s(v, z)) : OnArc u w z := by
  have h := he.not_crosses hz
  rw [crosses_iff] at h
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw u
  have := hbot w
  have := hbot v
  have := hbot z
  simp only [OnArc, hL] at *
  grind

/-- The edge above a cusp is unique. -/
theorem parent_unique {c p q p' q' : C} (h : Cuts B p q c) (h1 : T.IsEdge s(p, c))
    (h2 : T.IsEdge s(c, q)) (h' : Cuts B p' q' c) (h1' : T.IsEdge s(p', c))
    (h2' : T.IsEdge s(c, q')) : p = p' ∧ q = q' := by
  have a1 := onArc_of_sbtw h'.1 h'.2.1 (T.isEdge_comm.mp h1)
  have a2 := onArc_of_sbtw h'.1 h'.2.1 h2
  have a3 := onArc_of_sbtw h.1 h.2.1 (T.isEdge_comm.mp h1')
  have a4 := onArc_of_sbtw h.1 h.2.1 h2'
  obtain ⟨β, hβ, hβ'⟩ : ∃ β, sbtw q β p ∧ OnArc q' p' β := by
    obtain ⟨k1, k2, k3⟩ := h'.2.2
    rcases exists_sbtw_of_tripleOnArc B.2.1 h.2.2 with k | k | k
    exacts [⟨_, k, k1⟩, ⟨_, k, k2⟩, ⟨_, k, k3⟩]
  have b1 := h.2.1
  have b2 := h'.2.1
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw p
  have := hbot q
  have := hbot c
  have := hbot p'
  have := hbot q'
  have := hbot β
  simp only [OnArc, hL] at *
  grind

/-- The three cusps from which a cusp is developed come earlier. -/
theorem rank_lt {c p q r : C} (h : Cuts B p q c) (h1 : T.IsEdge s(p, c))
    (h2 : T.IsEdge s(c, q)) (hr : sbtw q r p) (h3 : T.IsEdge s(q, r)) (h4 : T.IsEdge s(r, p)) :
    rank B p < rank B c ∧ rank B q < rank B c ∧ rank B r < rank B c := by
  have hc := h.2.1
  have key : ∀ v, (v = p ∨ v = q ∨ v = r) → rank B v < rank B c := by
    intro v hv
    refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset ?_).mpr
      ⟨s(p, q), ⟨p, q, rfl, h⟩, ?_⟩) (finite_cutSet B c)
    · rintro t ⟨u, w, rfl, he, hv', hB⟩
      refine ⟨u, w, rfl, he, ?_, hB⟩
      obtain ⟨β, hβ, hβ'⟩ : ∃ β, sbtw q β p ∧ OnArc w u β := by
        obtain ⟨k1, k2, k3⟩ := hB
        rcases exists_sbtw_of_tripleOnArc B.2.1 h.2.2 with k | k | k
        exacts [⟨_, k, k1⟩, ⟨_, k, k2⟩, ⟨_, k, k3⟩]
      obtain ⟨e1, e2⟩ : OnArc u w p ∧ OnArc u w q := by
        rcases hv with rfl | rfl | rfl
        · exact ⟨Or.inr (Or.inr hv'), onArc_of_sbtw he hv' h.1⟩
        · exact ⟨onArc_of_sbtw he hv' (T.isEdge_comm.mp h.1), Or.inr (Or.inr hv')⟩
        · exact ⟨onArc_of_sbtw he hv' h4,
            onArc_of_sbtw he hv' (T.isEdge_comm.mp h3)⟩
      have e3 : OnArc u w c ∨ (p = u ∧ q = w) ∨ (p = w ∧ q = u) := by
        by_cases hp : sbtw u p w
        · exact Or.inl (onArc_of_sbtw he hp h1)
        by_cases hq : sbtw u q w
        · exact Or.inl (onArc_of_sbtw he hq (T.isEdge_comm.mp h2))
        have hpq : p ≠ q := h.1.ne
        rcases e1 with e | e | e <;> rcases e2 with e' | e' | e' <;> simp_all
      clear hv hv' hB
      have hw : u ≠ w := he.ne
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw u
      have := hbot w
      have := hbot p
      have := hbot q
      have := hbot c
      have := hbot β
      rcases e3 with e3 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [OnArc, hL] at *
        grind
      · exact hc
      · simp only [OnArc, hL] at *
        grind
    · rintro ⟨u, w, huw, -, hv', hB⟩
      rcases Sym2.eq_iff.mp huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hv with rfl | rfl | rfl
        · exact sbtw_irrefl_left hv'
        · exact sbtw_irrefl_right hv'
        · obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw p
          have := hbot q
          have := hbot v
          simp only [hL] at *
          grind
      · exact (not_tripleOnArc_both B.2.1 ⟨h.2.2, hB⟩).elim
  exact ⟨key p (Or.inl rfl), key q (Or.inr (Or.inl rfl)), key r (Or.inr (Or.inr rfl))⟩

/-- The first end of the edge above a cusp off the first face. -/
noncomputable def parentFst {c : C} (hc : ¬ IsBase B c) : C := (exists_parent B hc).choose

/-- The second end of the edge above a cusp off the first face. -/
noncomputable def parentSnd {c : C} (hc : ¬ IsBase B c) : C :=
  (exists_parent B hc).choose_spec.choose

/-- The third vertex of the face beyond the edge above a cusp off the first face. -/
noncomputable def parentApex {c : C} (hc : ¬ IsBase B c) : C :=
  (exists_parent B hc).choose_spec.choose_spec.choose

/-- The laws of the edge above a cusp. -/
theorem parent_spec {c : C} (hc : ¬ IsBase B c) :
    Cuts B (parentFst B hc) (parentSnd B hc) c ∧ T.IsEdge s(parentFst B hc, c) ∧
      T.IsEdge s(c, parentSnd B hc) ∧ sbtw (parentSnd B hc) (parentApex B hc) (parentFst B hc) ∧
      T.IsEdge s(parentSnd B hc, parentApex B hc) ∧ T.IsEdge s(parentApex B hc, parentFst B hc) :=
  (exists_parent B hc).choose_spec.choose_spec.choose_spec

/-- The index of the edge above a cusp. -/
noncomputable def parentLabel {c : C} (hc : ¬ IsBase B c) : ι :=
  (Option.isSome_iff_exists.mp (T.isEdge_comm.mp (parent_spec B hc).1.1)).choose

/-- The index of the edge above a cusp labels that edge. -/
theorem parentLabel_spec {c : C} (hc : ¬ IsBase B c) :
    T.label s(parentSnd B hc, parentFst B hc) = some (parentLabel B hc) :=
  (Option.isSome_iff_exists.mp (T.isEdge_comm.mp (parent_spec B hc).1.1)).choose_spec

open Classical in
/-- The developing vectors: `(1, 0)`, `(0, 1)`, `(1, 1)` on the first face in counterclockwise
order, up to sign, and otherwise determined by the three vertices developed before. -/
noncomputable def vec {R : Type*} [CommRing R] (x : ι → R) (c : C) : R × R :=
  if hc : IsBase B c then
    if c = B.1.1 then (1, 0) else if c = B.1.2.1 then (0, 1) else (1, 1)
  else
    (x (parentLabel B hc) *
        hdet (vec x (parentApex B hc)) (vec x (parentFst B hc))) • vec x (parentSnd B hc) +
      hdet (vec x (parentApex B hc)) (vec x (parentSnd B hc)) • vec x (parentFst B hc)
  termination_by rank B c
  decreasing_by
    all_goals
      have h := parent_spec B hc
      have h' := rank_lt B h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
      first
        | exact h'.1
        | exact h'.2.1
        | exact h'.2.2

/-- The developing vectors commute with homomorphisms of rings: they are given by one polynomial
in the parameters. -/
theorem map_vec {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (x : ι → R) (c : C) :
    (f (vec B x c).1, f (vec B x c).2) = vec B (fun i => f (x i)) c := by
  induction h : rank B c using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    rw [vec, vec]
    by_cases hc : IsBase B c
    · rw [dif_pos hc, dif_pos hc]
      split_ifs <;> simp
    · rw [dif_neg hc, dif_neg hc]
      have hs := parent_spec B hc
      obtain ⟨hp, hq, hr⟩ := rank_lt B hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
      have e1 := ih _ (h ▸ hp) _ rfl
      have e2 := ih _ (h ▸ hq) _ rfl
      have e3 := ih _ (h ▸ hr) _ rfl
      simp only [Prod.ext_iff] at e1 e2 e3 ⊢
      simp only [hdet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        map_add, map_mul, map_sub, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, and_self]

/-- The recursion for a cusp off the first face, read at any edge that has the cusp as the
vertex of its face away from the first face. -/
theorem vec_eq {R : Type*} [CommRing R] (x : ι → R) {c p q r : C} {i : ι} (h : Cuts B p q c)
    (h1 : T.IsEdge s(p, c)) (h2 : T.IsEdge s(c, q)) (hr : sbtw q r p) (h3 : T.IsEdge s(q, r))
    (h4 : T.IsEdge s(r, p)) (hi : T.label s(q, p) = some i) :
    vec B x c = (x i * hdet (vec B x r) (vec B x p)) • vec B x q +
      hdet (vec B x r) (vec B x q) • vec B x p := by
  have hc : ¬ IsBase B c := by
    obtain ⟨k1, k2, k3⟩ := h.2.2
    have hc := h.2.1
    intro hb
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw p
    have := hbot q
    have := hbot c
    rcases hb with rfl | rfl | rfl <;> simp only [OnArc, hL] at * <;> grind
  obtain ⟨g, g1, g2, gr, g3, g4⟩ := parent_spec B hc
  obtain ⟨ep, eq⟩ := parent_unique B g g1 g2 h h1 h2
  have er : parentApex B hc = r := by
    subst ep eq
    exact T.face_unique gr hr g3 g4 h3 h4
  have ei : parentLabel B hc = i := by
    have e := parentLabel_spec B hc
    rw [ep, eq, hi] at e
    exact (Option.some_injective _ e).symm
  conv_lhs => rw [vec]
  rw [dif_neg hc, ep, eq, er, ei]

variable {B}

/-- An edge cuts one of the two faces beside it off from the first face, or it is a side of the
first face. -/
theorem cuts_or_cuts_of_isLiftedSquare {v₁ v₂ v₃ v₄ : C} (h : T.IsLiftedSquare v₁ v₂ v₃ v₄) :
    Cuts B v₄ v₂ v₁ ∨ Cuts B v₂ v₄ v₃ := by
  obtain ⟨k1, k2, -, -, -, -, k7⟩ := h
  have h' := IdealTriangulation.IsCorner.tripleOnArc_or T.label_eq_none_of_isDiag T.not_crosses
    (a := B.1.1) (b := B.1.2.1) (c := B.1.2.2) B.2 (u := v₂) (w := v₄) k7
  have a1 : sbtw v₄ v₁ v₂ ∧ sbtw v₂ v₃ v₄ := by
    have := (T.isEdge_comm.mp k7).ne
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v₁
    have := hbot v₂
    have := hbot v₃
    have := hbot v₄
    simp only [hL] at *
    grind
  rcases h' with h' | h'
  · exact Or.inl ⟨T.isEdge_comm.mp k7, a1.1, h'⟩
  · exact Or.inr ⟨k7, a1.2, h'⟩

/-- At an edge that cuts the cusp `c` off, the developing vectors satisfy the cross-ratio
equation. -/
theorem vec_relation {R : Type*} [CommRing R] (x : ι → R) {c p q r : C} {i : ι}
    (h : Cuts B p q c) (h1 : T.IsEdge s(p, c)) (h2 : T.IsEdge s(c, q)) (hr : sbtw q r p)
    (h3 : T.IsEdge s(q, r)) (h4 : T.IsEdge s(r, p)) (hi : T.label s(q, p) = some i) :
    x i * hdet (vec B x c) (vec B x q) * hdet (vec B x r) (vec B x p) +
      hdet (vec B x c) (vec B x p) * hdet (vec B x r) (vec B x q) = 0 := by
  rw [vec_eq B x h h1 h2 hr h3 h4 hi]
  simp only [hdet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Every edge is a side of the first face or a side of the face that develops one of its ends. -/
theorem edge_cases {u w : C} (he : T.IsEdge s(u, w)) :
    (IsBase B u ∧ IsBase B w) ∨
      ∃ p q, (Cuts B p q u ∧ T.IsEdge s(p, u) ∧ T.IsEdge s(u, q) ∧ (w = p ∨ w = q)) ∨
        (Cuts B p q w ∧ T.IsEdge s(p, w) ∧ T.IsEdge s(w, q) ∧ (u = p ∨ u = q)) := by
  have hdiag := T.label_eq_none_of_isDiag
  have key : ∀ u w, T.IsEdge s(u, w) → TripleOnArc w u B.1 →
      (IsBase B u ∧ IsBase B w) ∨
        ∃ p q, (Cuts B p q u ∧ T.IsEdge s(p, u) ∧ T.IsEdge s(u, q) ∧ (w = p ∨ w = q)) ∨
          (Cuts B p q w ∧ T.IsEdge s(p, w) ∧ T.IsEdge s(w, q) ∧ (u = p ∨ u = q)) := by
    intro u w he hB
    obtain ⟨β, hβ⟩ : ∃ β, sbtw w β u := by
      rcases exists_sbtw_of_tripleOnArc B.2.1 hB with h | h | h <;> exact ⟨_, h⟩
    obtain ⟨z, hz, h1, h2⟩ := T.exists_face (T.isEdge_comm.mp he) hβ
    have hu : sbtw u w z := sbtw_cyclic_right hz |> sbtw_cyclic_right |> fun h => by
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw u
      have := hbot w
      have := hbot z
      simp only [hL] at *
      grind
    have hcor : IdealTriangulation.IsCorner T.label u w z := ⟨hu, he, h1, h2⟩
    rcases IdealTriangulation.IsCorner.tripleOnArc_or hdiag T.not_crosses
      (a := B.1.1) (b := B.1.2.1) (c := B.1.2.2) B.2 (u := w) (w := z) h1 with h | h
    · refine Or.inr ⟨z, w, Or.inl ⟨⟨T.isEdge_comm.mp h1, ?_, h⟩, h2, he, Or.inr rfl⟩⟩
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw u
      have := hbot w
      have := hbot z
      simp only [hL] at *
      grind
    rcases IdealTriangulation.IsCorner.tripleOnArc_or hdiag T.not_crosses
      (a := B.1.1) (b := B.1.2.1) (c := B.1.2.2) B.2 (u := z) (w := u) h2 with h' | h'
    · refine Or.inr ⟨u, z, Or.inr ⟨⟨T.isEdge_comm.mp h2, ?_, h'⟩, he, h1, Or.inl rfl⟩⟩
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw u
      have := hbot w
      have := hbot z
      simp only [hL] at *
      grind
    have e := eq_rotation_of_tripleOnArc hu B.2.1 hB h h'
    left
    simp only [IsBase]
    rcases e with e | e | e <;> simp only [Prod.mk.injEq] at e <;> simp [e.1, e.2.1, e.2.2]
  rcases IdealTriangulation.IsCorner.tripleOnArc_or hdiag T.not_crosses
      (a := B.1.1) (b := B.1.2.1) (c := B.1.2.2) B.2 (u := u) (w := w) he with h | h
  · rcases key w u (T.isEdge_comm.mp he) h with ⟨a, b⟩ | ⟨p, q, hpq | hpq⟩
    · exact Or.inl ⟨b, a⟩
    · exact Or.inr ⟨p, q, Or.inr hpq⟩
    · exact Or.inr ⟨p, q, Or.inl hpq⟩
  · exact key u w he h

/-- Along an edge the developing vectors are independent, when the parameters do not vanish. -/
theorem hdet_vec_ne_zero {R : Type*} [CommRing R] [IsDomain R] {x : ι → R} (hx : ∀ i, x i ≠ 0)
    {u w : C} (he : T.IsEdge s(u, w)) : hdet (vec B x u) (vec B x w) ≠ 0 := by
  induction hn : max (rank B u) (rank B w) using Nat.strong_induction_on generalizing u w with
  | _ n ih =>
    -- the vertex developed from a face is independent of the two vertices below it
    have key : ∀ c p q, max (rank B c) (max (rank B p) (rank B q)) ≤ n → Cuts B p q c →
        T.IsEdge s(p, c) → T.IsEdge s(c, q) →
        hdet (vec B x c) (vec B x p) ≠ 0 ∧ hdet (vec B x c) (vec B x q) ≠ 0 := by
      intro c p q hle h h1 h2
      obtain ⟨β, hβ⟩ : ∃ β, sbtw q β p := by
        rcases exists_sbtw_of_tripleOnArc B.2.1 h.2.2 with h | h | h <;> exact ⟨_, h⟩
      obtain ⟨r, hr, h3, h4⟩ := T.exists_face (T.isEdge_comm.mp h.1) hβ
      obtain ⟨hp, hq, hrc⟩ := rank_lt B h h1 h2 hr h3 h4
      have e1 := ih (max (rank B r) (rank B p)) (by omega) h4 rfl
      have e2 := ih (max (rank B q) (rank B r)) (by omega) h3 rfl
      have e3 := ih (max (rank B p) (rank B q)) (by omega) h.1 rfl
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (T.isEdge_comm.mp h.1)
      have ep : hdet (vec B x c) (vec B x p) =
          x i * hdet (vec B x r) (vec B x p) * -hdet (vec B x p) (vec B x q) := by
        rw [vec_eq B x h h1 h2 hr h3 h4 hi]
        simp only [hdet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have eq : hdet (vec B x c) (vec B x q) =
          -hdet (vec B x q) (vec B x r) * hdet (vec B x p) (vec B x q) := by
        rw [vec_eq B x h h1 h2 hr h3 h4 hi]
        simp only [hdet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [ep, eq]
      exact ⟨mul_ne_zero (mul_ne_zero (hx i) e1) (neg_ne_zero.mpr e3),
        mul_ne_zero (neg_ne_zero.mpr e2) e3⟩
    rcases edge_cases (B := B) he with ⟨hu, hw⟩ | ⟨p, q, h | h⟩
    · obtain ⟨hab, hbc, hac⟩ : B.1.1 ≠ B.1.2.1 ∧ B.1.2.1 ≠ B.1.2.2 ∧ B.1.1 ≠ B.1.2.2 :=
        ⟨fun e => sbtw_irrefl_left (e ▸ B.2.1), fun e => sbtw_irrefl_right (e ▸ B.2.1),
          fun e => sbtw_irrefl_left_right (e ▸ B.2.1)⟩
      have hne := he.ne
      rw [vec, vec, dif_pos hu, dif_pos hw]
      rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        simp_all [hdet, Ne.symm hab, Ne.symm hbc, Ne.symm hac]
    · obtain ⟨h, h1, h2, hw⟩ := h
      obtain ⟨β, hβ⟩ : ∃ β, sbtw q β p := by
        rcases exists_sbtw_of_tripleOnArc B.2.1 h.2.2 with h | h | h <;> exact ⟨_, h⟩
      obtain ⟨r, hr, h3, h4⟩ := T.exists_face (T.isEdge_comm.mp h.1) hβ
      obtain ⟨hp, hq, -⟩ := rank_lt B h h1 h2 hr h3 h4
      have := key u p q (by omega) h h1 h2
      rcases hw with rfl | rfl
      · exact this.1
      · exact this.2
    · obtain ⟨h, h1, h2, hu⟩ := h
      obtain ⟨β, hβ⟩ : ∃ β, sbtw q β p := by
        rcases exists_sbtw_of_tripleOnArc B.2.1 h.2.2 with h | h | h <;> exact ⟨_, h⟩
      obtain ⟨r, hr, h3, h4⟩ := T.exists_face (T.isEdge_comm.mp h.1) hβ
      obtain ⟨hp, hq, -⟩ := rank_lt B h h1 h2 hr h3 h4
      have := key w p q (by omega) h h1 h2
      rw [hdet_swap]
      rcases hu with rfl | rfl
      · exact neg_ne_zero.mpr this.1
      · exact neg_ne_zero.mpr this.2

/-- **Existence of the development.**  For parameters that do not vanish the recursion gives a
developing family. -/
theorem isDeveloping_vec {R : Type*} [CommRing R] [IsDomain R] {x : ι → R}
    (hx : ∀ i, x i ≠ 0) : IsDeveloping T x (vec B x) := by
  refine ⟨fun a b h => hdet_vec_ne_zero hx h, fun v₁ v₂ v₃ v₄ i hsq hi => ?_⟩
  have hsq' := hsq
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hsq'
  obtain ⟨a1, a2⟩ : sbtw v₄ v₁ v₂ ∧ sbtw v₂ v₃ v₄ := by
    have := k7.ne
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v₁
    have := hbot v₂
    have := hbot v₃
    have := hbot v₄
    simp only [hL] at *
    grind
  rcases cuts_or_cuts_of_isLiftedSquare (B := B) hsq with h | h
  · exact vec_relation x h k6 k3 a2 k4 k5 hi
  · have hi' : T.label s(v₄, v₂) = some i := by rwa [Sym2.eq_swap]
    have e := vec_relation x h k4 k5 a1 k6 k3 hi'
    linear_combination e

/-- **Uniqueness of the development.**  A developing family for non-zero parameters in a field is
the image of the developing vectors under a linear map of non-zero determinant, up to scalars. -/
theorem exists_linear_eq {K : Type*} [Field K] {x : ι → K} (hx : ∀ i, x i ≠ 0) {Z : C → K × K}
    (hZ : IsDeveloping T x Z) : ∃ m₁ m₂ : K × K, hdet m₁ m₂ ≠ 0 ∧
      ∀ c, ∃ l : K, l ≠ 0 ∧ (vec B x c).1 • m₁ + (vec B x c).2 • m₂ = l • Z c := by
  obtain ⟨h, e1, e2, e3⟩ := B.2
  obtain ⟨hab, hbc, hac⟩ : B.1.1 ≠ B.1.2.1 ∧ B.1.2.1 ≠ B.1.2.2 ∧ B.1.1 ≠ B.1.2.2 :=
    ⟨fun e => sbtw_irrefl_left (e ▸ h), fun e => sbtw_irrefl_right (e ▸ h),
      fun e => sbtw_irrefl_left_right (e ▸ h)⟩
  set a := Z B.1.1 with ha
  set b := Z B.1.2.1 with hb
  set o := Z B.1.2.2 with ho
  have d1 : hdet a b ≠ 0 := hZ.1 _ _ e1
  have d2 : hdet b o ≠ 0 := hZ.1 _ _ e2
  have d3 : hdet o a ≠ 0 := hZ.1 _ _ e3
  set α := hdet o b / hdet a b with hα
  set β := hdet a o / hdet a b with hβ
  have hα0 : α ≠ 0 := div_ne_zero (by rw [hdet_swap]; exact neg_ne_zero.mpr d2) d1
  have hβ0 : β ≠ 0 := div_ne_zero (by rw [hdet_swap]; exact neg_ne_zero.mpr d3) d1
  have hm : hdet (α • a) (β • b) ≠ 0 := by
    have : hdet (α • a) (β • b) = α * β * hdet a b := by
      simp [hdet]; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero hα0 hβ0) d1
  refine ⟨α • a, β • b, hm, fun c => ?_⟩
  induction hn : rank B c using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases hc : IsBase B c
    · rw [vec, dif_pos hc]
      rcases hc with rfl | rfl | rfl
      · exact ⟨α, hα0, by simp [← ha]⟩
      · exact ⟨β, hβ0, by simp [Ne.symm hab, ← hb]⟩
      · refine ⟨1, one_ne_zero, ?_⟩
        simp only [Ne.symm hac, Ne.symm hbc, if_false, one_smul, ← ho]
        have e1 : α * hdet a b = hdet o b := div_mul_cancel₀ _ d1
        have e2 : β * hdet a b = hdet a o := div_mul_cancel₀ _ d1
        simp only [hdet] at e1 e2
        refine Prod.ext ?_ ?_ <;> refine mul_right_cancel₀ d1 ?_ <;>
          simp only [hdet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · linear_combination a.1 * e1 + b.1 * e2
        · linear_combination a.2 * e1 + b.2 * e2
    · obtain ⟨g, g1, g2, gr, g3, g4⟩ := parent_spec B hc
      set p := parentFst B hc
      set q := parentSnd B hc
      set r := parentApex B hc
      obtain ⟨hp, hq, hr⟩ := rank_lt B g g1 g2 gr g3 g4
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (T.isEdge_comm.mp g.1)
      obtain ⟨lp, hlp, ep⟩ := ih _ (hn ▸ hp) p rfl
      obtain ⟨lq, hlq, eq⟩ := ih _ (hn ▸ hq) q rfl
      obtain ⟨lr, hlr, er⟩ := ih _ (hn ▸ hr) r rfl
      have hsq : T.IsLiftedSquare c q r p := by
        have := g.2.1
        refine ⟨?_, ?_, g2, g3, g4, g1, T.isEdge_comm.mp g.1⟩ <;>
        · obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw p
          have := hbot q
          have := hbot r
          have := hbot c
          simp only [hL] at *
          grind
      have hrel := hZ.2 c q r p i hsq hi
      have hcq := hZ.1 c q g2
      have hpq : hdet (Z p) (Z q) ≠ 0 := hZ.1 p q g.1
      have hrp := hZ.1 r p g4
      set μ := hdet (α • a) (β • b) with hμ
      set κ := lp * lq * lr * x i * hdet (Z r) (Z p) * hdet (Z q) (Z p) /
        (μ * hdet (Z c) (Z p)) with hκ
      have hcp : hdet (Z c) (Z p) ≠ 0 := hZ.1 c p (T.isEdge_comm.mp g1)
      have hqp : hdet (Z q) (Z p) ≠ 0 := hZ.1 q p (T.isEdge_comm.mp g.1)
      refine ⟨κ, div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero hlp hlq) hlr) (hx i)) hrp) hqp) (mul_ne_zero hm hcp), ?_⟩
      rw [vec_eq B x g g1 g2 gr g3 g4 hi]
      -- the vectors of the three vertices below, as images
      have hdetM : ∀ u v : K × K, hdet (u.1 • (α • a) + u.2 • (β • b))
          (v.1 • (α • a) + v.2 • (β • b)) = μ * hdet u v := by
        intro u v
        simp only [hμ, hdet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hscal : ∀ (s t : K) (u v : K × K), hdet (s • u) (t • v) = s * t * hdet u v := by
        intro s t u v
        simp only [hdet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have drp : μ * hdet (vec B x r) (vec B x p) = lr * lp * hdet (Z r) (Z p) := by
        rw [← hdetM, er, ep, hscal]
      have drq : μ * hdet (vec B x r) (vec B x q) = lr * lq * hdet (Z r) (Z q) := by
        rw [← hdetM, er, eq, hscal]
      have hk : κ * (μ * hdet (Z c) (Z p)) =
          lp * lq * lr * x i * hdet (Z r) (Z p) * hdet (Z q) (Z p) :=
        div_mul_cancel₀ _ (mul_ne_zero hm hcp)
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at ep eq ⊢
      constructor <;> refine mul_right_cancel₀ (mul_ne_zero hm (mul_ne_zero hcp hqp)) ?_
      · simp only [hdet] at hrel hk drp drq ⊢
        linear_combination (x i * ((Z c).1 * (Z p).2 - (Z c).2 * (Z p).1) *
            ((Z q).1 * (Z p).2 - (Z q).2 * (Z p).1) *
              ((vec B x q).1 * (α * a.1) + (vec B x q).2 * (β * b.1))) * drp +
          (((Z c).1 * (Z p).2 - (Z c).2 * (Z p).1) *
            ((Z q).1 * (Z p).2 - (Z q).2 * (Z p).1) *
              ((vec B x p).1 * (α * a.1) + (vec B x p).2 * (β * b.1))) * drq +
          (x i * lr * lp * ((Z r).1 * (Z p).2 - (Z r).2 * (Z p).1) *
            ((Z c).1 * (Z p).2 - (Z c).2 * (Z p).1) *
            ((Z q).1 * (Z p).2 - (Z q).2 * (Z p).1)) * eq.1 +
          (lr * lq * ((Z r).1 * (Z q).2 - (Z r).2 * (Z q).1) *
            ((Z c).1 * (Z p).2 - (Z c).2 * (Z p).1) *
            ((Z q).1 * (Z p).2 - (Z q).2 * (Z p).1)) * ep.1 -
          (Z c).1 * ((Z q).1 * (Z p).2 - (Z q).2 * (Z p).1) * hk +
          lp * lq * lr * ((Z q).1 * (Z p).2 - (Z q).2 * (Z p).1) * (Z p).1 * hrel
      · simp only [hdet] at hrel hk drp drq ⊢
        linear_combination (x i * ((Z c).1 * (Z p).2 - (Z c).2 * (Z p).1) *
            ((Z q).1 * (Z p).2 - (Z q).2 * (Z p).1) *
              ((vec B x q).1 * (α * a.2) + (vec B x q).2 * (β * b.2))) * drp +
          (((Z c).1 * (Z p).2 - (Z c).2 * (Z p).1) *
            ((Z q).1 * (Z p).2 - (Z q).2 * (Z p).1) *
              ((vec B x p).1 * (α * a.2) + (vec B x p).2 * (β * b.2))) * drq +
          (x i * lr * lp * ((Z r).1 * (Z p).2 - (Z r).2 * (Z p).1) *
            ((Z c).1 * (Z p).2 - (Z c).2 * (Z p).1) *
            ((Z q).1 * (Z p).2 - (Z q).2 * (Z p).1)) * eq.2 +
          (lr * lq * ((Z r).1 * (Z q).2 - (Z r).2 * (Z q).1) *
            ((Z c).1 * (Z p).2 - (Z c).2 * (Z p).1) *
            ((Z q).1 * (Z p).2 - (Z q).2 * (Z p).1)) * ep.2 -
          (Z c).2 * ((Z q).1 * (Z p).2 - (Z q).2 * (Z p).1) * hk +
          lp * lq * lr * ((Z q).1 * (Z p).2 - (Z q).2 * (Z p).1) * (Z p).2 * hrel

/-- With real positive parameters the two faces beside an edge have the same orientation. -/
theorem orient_mul_orient {R : Type*} [CommRing R] {x : ι → R} {Z : C → R × R}
    (hZ : IsDeveloping T x Z) {v₁ v₂ v₃ v₄ : C} {i : ι} (hsq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) :
    orient (Z v₄) (Z v₁) (Z v₂) * orient (Z v₂) (Z v₃) (Z v₄) =
      x i * (hdet (Z v₁) (Z v₂) * hdet (Z v₃) (Z v₄) * hdet (Z v₂) (Z v₄)) ^ 2 := by
  have e := hZ.2 _ _ _ _ i hsq hi
  simp only [orient, hdet] at e ⊢
  linear_combination (-(((Z v₁).1 * (Z v₂).2 - (Z v₁).2 * (Z v₂).1) *
    ((Z v₃).1 * (Z v₄).2 - (Z v₃).2 * (Z v₄).1) *
    ((Z v₂).1 * (Z v₄).2 - (Z v₂).2 * (Z v₄).1) ^ 2)) * e

/-- The vectors of the three vertices of the first face have positive orientation. -/
theorem orient_base (x : ι → ℝ) :
    0 < orient (vec B x B.1.1) (vec B x B.1.2.1) (vec B x B.1.2.2) := by
  obtain ⟨hab, hbc, hac⟩ : B.1.1 ≠ B.1.2.1 ∧ B.1.2.1 ≠ B.1.2.2 ∧ B.1.1 ≠ B.1.2.2 :=
    ⟨fun e => sbtw_irrefl_left (e ▸ B.2.1), fun e => sbtw_irrefl_right (e ▸ B.2.1),
      fun e => sbtw_irrefl_left_right (e ▸ B.2.1)⟩
  rw [vec, vec, vec]
  simp [IsBase, orient, hdet, Ne.symm hab, Ne.symm hbc, Ne.symm hac]

/-- **Faces keep their orientation.**  For positive parameters the vectors of every face, taken
counterclockwise, have positive orientation. -/
theorem orient_face_pos {x : ι → ℝ} (hx : ∀ i, 0 < x i) {u v w : C}
    (h : IdealTriangulation.IsCorner T.label u v w) :
    0 < orient (vec B x u) (vec B x v) (vec B x w) := by
  have hdev := isDeveloping_vec (B := B) fun i => (hx i).ne'
  have rot : ∀ {u v w : ℝ × ℝ}, orient u v w = orient v w u := fun {u v w} => by
    simp only [orient]; ring
  have key : ∀ n c p q, rank B c = n → Cuts B p q c → T.IsEdge s(p, c) → T.IsEdge s(c, q) →
      0 < orient (vec B x p) (vec B x c) (vec B x q) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c p q hn g g1 g2
      obtain ⟨β, hβ⟩ : ∃ β, sbtw q β p := by
        rcases exists_sbtw_of_tripleOnArc B.2.1 g.2.2 with h | h | h <;> exact ⟨_, h⟩
      obtain ⟨r, hr, g3, g4⟩ := T.exists_face (T.isEdge_comm.mp g.1) hβ
      obtain ⟨hp, hq, hrc⟩ := rank_lt B g g1 g2 hr g3 g4
      have hsq : T.IsLiftedSquare c q r p := by
        have := g.2.1
        refine ⟨?_, ?_, g2, g3, g4, g1, T.isEdge_comm.mp g.1⟩ <;>
        · obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw p
          have := hbot q
          have := hbot r
          have := hbot c
          simp only [hL] at *
          grind
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (T.isEdge_comm.mp g.1)
      have hbelow : 0 < orient (vec B x q) (vec B x r) (vec B x p) := by
        -- the face below is the first face, or develops one of its vertices
        have hc' : IdealTriangulation.IsCorner T.label q r p := ⟨hr, g3, g4, g.1⟩
        rcases IdealTriangulation.IsCorner.tripleOnArc_or T.label_eq_none_of_isDiag T.not_crosses
          (a := B.1.1) (b := B.1.2.1) (c := B.1.2.2) B.2 (u := q) (w := r) g3 with k1 | k1
        · have h' : sbtw r p q := sbtw_cyclic_left hr
          have := ih _ (hn ▸ hp) p r q rfl ⟨T.isEdge_comm.mp g3, h', k1⟩ g4 g.1
          rwa [rot]
        rcases IdealTriangulation.IsCorner.tripleOnArc_or T.label_eq_none_of_isDiag T.not_crosses
          (a := B.1.1) (b := B.1.2.1) (c := B.1.2.2) B.2 (u := r) (w := p) g4 with k2 | k2
        · have h' : sbtw p q r := sbtw_cyclic_right hr
          have := ih _ (hn ▸ hq) q p r rfl ⟨T.isEdge_comm.mp g4, h', k2⟩ g.1 g3
          rwa [rot, rot]
        rcases eq_rotation_of_tripleOnArc hr B.2.1 k1 k2 g.2.2 with e | e | e <;>
          simp only [Prod.mk.injEq] at e <;>
          have hb := orient_base (B := B) x <;> rw [e.1, e.2.1, e.2.2] at hb
        · exact hb
        · rwa [rot]
        · rwa [rot, rot]
      have e := orient_mul_orient hdev hsq hi
      have hpos : 0 < orient (vec B x p) (vec B x c) (vec B x q) *
          orient (vec B x q) (vec B x r) (vec B x p) := by
        rw [e]
        refine mul_pos (hx i) (sq_pos_iff.mpr (mul_ne_zero (mul_ne_zero ?_ ?_) ?_))
        exacts [hdev.1 _ _ g2, hdev.1 _ _ g4, hdev.1 _ _ (T.isEdge_comm.mp g.1)]
      exact (pos_iff_pos_of_mul_pos hpos).mpr hbelow
  obtain ⟨huvw, h1, h2, h3⟩ := h
  rcases IdealTriangulation.IsCorner.tripleOnArc_or T.label_eq_none_of_isDiag T.not_crosses
    (a := B.1.1) (b := B.1.2.1) (c := B.1.2.2) B.2 (u := u) (w := v) h1 with k1 | k1
  · have := key _ w v u rfl ⟨T.isEdge_comm.mp h1, sbtw_cyclic_left huvw, k1⟩ h2 h3
    have e : orient (vec B x u) (vec B x v) (vec B x w) =
        orient (vec B x v) (vec B x w) (vec B x u) := rot
    exact e ▸ this
  rcases IdealTriangulation.IsCorner.tripleOnArc_or T.label_eq_none_of_isDiag T.not_crosses
    (a := B.1.1) (b := B.1.2.1) (c := B.1.2.2) B.2 (u := v) (w := w) h2 with k2 | k2
  · have := key _ u w v rfl ⟨T.isEdge_comm.mp h2, sbtw_cyclic_right huvw, k2⟩ h3 h1
    have e : orient (vec B x u) (vec B x v) (vec B x w) =
        orient (vec B x w) (vec B x u) (vec B x v) := rot.trans rot
    exact e ▸ this
  rcases IdealTriangulation.IsCorner.tripleOnArc_or T.label_eq_none_of_isDiag T.not_crosses
    (a := B.1.1) (b := B.1.2.1) (c := B.1.2.2) B.2 (u := w) (w := u) h3 with k3 | k3
  · exact key _ v u w rfl ⟨T.isEdge_comm.mp h3, huvw, k3⟩ h1 h2
  rcases eq_rotation_of_tripleOnArc huvw B.2.1 k1 k2 k3 with e | e | e <;>
    simp only [Prod.mk.injEq] at e <;>
    have hb := orient_base (B := B) x <;> rw [e.1, e.2.1, e.2.2] at hb
  · exact hb
  · rwa [rot]
  · rwa [rot, rot]

/-- Positive orientations compose: if `c` lies between `p` and `z` and `z` between `p` and `q`,
then `c` lies between `p` and `q`. -/
theorem orient_trans {p c z q : ℝ × ℝ} (h1 : 0 < orient p c z) (h2 : 0 < orient p z q) :
    0 < orient p c q := by
  have e : orient p c q * hdet p z ^ 2 =
      hdet p q ^ 2 * orient p c z + hdet p c ^ 2 * orient p z q := by
    simp only [orient, hdet]; ring
  have hz : hdet p z ≠ 0 := fun hh => h2.ne' (by simp [orient, hh])
  have hq : hdet p q ≠ 0 := fun hh => h2.ne' (by rw [orient, hdet_swap p q, hh]; simp)
  have hpos : 0 < orient p c q * hdet p z ^ 2 := by
    rw [e]
    positivity
  exact pos_of_mul_pos_left hpos (sq_nonneg _)

/-- The same with the two sides exchanged. -/
theorem orient_trans' {p c z q : ℝ × ℝ} (h1 : 0 < orient z c q) (h2 : 0 < orient p z q) :
    0 < orient p c q := by
  have e : orient p c q * hdet z q ^ 2 =
      hdet p q ^ 2 * orient z c q + hdet c q ^ 2 * orient p z q := by
    simp only [orient, hdet]; ring
  have hz : hdet z q ≠ 0 := fun hh => h2.ne' (by simp [orient, hh])
  have hq : hdet p q ≠ 0 := fun hh => h2.ne' (by rw [orient, hdet_swap p q, hh]; simp)
  have hpos : 0 < orient p c q * hdet z q ^ 2 := by
    rw [e]
    positivity
  exact pos_of_mul_pos_left hpos (sq_nonneg _)

/-- **The order is respected.**  For positive parameters a cusp between the ends of an edge
develops between their points. -/
theorem orient_pos {x : ι → ℝ} (hx : ∀ i, 0 < x i) {a b c : C} (he : T.IsEdge s(a, b))
    (hc : sbtw a c b) : 0 < orient (vec B x a) (vec B x c) (vec B x b) := by
  induction hn : {t : Sym2 C | (T.label t).isSome ∧
      ∃ p q, t = s(p, q) ∧ sbtw p c q ∧ OnArc a c p ∧ OnArc c b q}.ncard using
    Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    obtain ⟨z, hz, h1, h2⟩ := T.exists_face he hc
    by_cases hzc : z = c
    · subst hzc
      exact orient_face_pos hx ⟨hz, h1, h2, T.isEdge_comm.mp he⟩
    have hface := orient_face_pos (B := B) hx (u := a) (v := z) (w := b)
      ⟨hz, h1, h2, T.isEdge_comm.mp he⟩
    have hfin : {t : Sym2 C | (T.label t).isSome ∧
        ∃ p q, t = s(p, q) ∧ sbtw p c q ∧ OnArc a c p ∧ OnArc c b q}.Finite := by
      refine (((T.finite_crosses s(c, a)).union (T.finite_crosses s(c, b))).union
        (Set.finite_singleton s(a, b))).subset ?_
      rintro t ⟨ht, p, q, rfl, hpq, hp, hq⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, crosses_iff]
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
      have := hbot b
      have := hbot c
      have := hbot p
      have := hbot q
      by_cases hpa : p = a
      · by_cases hqb : q = b
        · exact Or.inr (by rw [hpa, hqb])
        · refine Or.inl (Or.inr ⟨ht, ?_⟩)
          simp only [OnArc, hL] at *
          grind
      · refine Or.inl (Or.inl ⟨ht, ?_⟩)
        simp only [OnArc, hL] at *
        grind
    have hmem : s(a, b) ∈ {t : Sym2 C | (T.label t).isSome ∧
        ∃ p q, t = s(p, q) ∧ sbtw p c q ∧ OnArc a c p ∧ OnArc c b q} :=
      ⟨he, a, b, rfl, hc, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    by_cases hs : sbtw a c z
    · refine orient_trans (ih _ ?_ h1 hs rfl) hface
      subst hn
      refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset ?_).mpr ⟨_, hmem, ?_⟩) hfin
      · rintro t ⟨ht, p, q, rfl, hpq, hp, hq⟩
        refine ⟨ht, p, q, rfl, hpq, hp, ?_⟩
        obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
        have := hbot b
        have := hbot c
        have := hbot q
        have := hbot z
        simp only [OnArc, hL] at *
        grind
      · rintro ⟨-, p, q, hpq', hpq, hp, hq⟩
        obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
        have := hbot b
        have := hbot c
        have := hbot z
        rcases Sym2.eq_iff.mp hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [OnArc, hL] at * <;> grind
    · have hs' : sbtw z c b := by
        obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
        have := hbot b
        have := hbot c
        have := hbot z
        simp only [hL] at *
        grind
      refine orient_trans' (ih _ ?_ h2 hs' rfl) hface
      subst hn
      refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset ?_).mpr ⟨_, hmem, ?_⟩) hfin
      · rintro t ⟨ht, p, q, rfl, hpq, hp, hq⟩
        refine ⟨ht, p, q, rfl, hpq, ?_, hq⟩
        obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
        have := hbot b
        have := hbot c
        have := hbot p
        have := hbot z
        simp only [OnArc, hL] at *
        grind
      · rintro ⟨-, p, q, hpq', hpq, hp, hq⟩
        obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
        have := hbot b
        have := hbot c
        have := hbot z
        rcases Sym2.eq_iff.mp hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [OnArc, hL] at * <;> grind

/-- **Edges are not linked.**  For positive parameters the cross-ratio of two edges without a
common end is positive. -/
theorem cross_mul_pos {x : ι → ℝ} (hx : ∀ i, 0 < x i) {a b c d : C} (h1 : T.IsEdge s(a, b))
    (h2 : T.IsEdge s(c, d)) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    0 < hdet (vec B x a) (vec B x c) * hdet (vec B x b) (vec B x d) *
      (hdet (vec B x a) (vec B x d) * hdet (vec B x b) (vec B x c)) := by
  have hn := h1.not_crosses h2
  rw [crosses_iff] at hn
  have key : ∀ a b, T.IsEdge s(a, b) → sbtw a c b → sbtw a d b →
      0 < hdet (vec B x a) (vec B x c) * hdet (vec B x b) (vec B x d) *
        (hdet (vec B x a) (vec B x d) * hdet (vec B x b) (vec B x c)) := by
    intro a b h hc hd
    have e1 := orient_pos (B := B) hx h hc
    have e2 := orient_pos (B := B) hx h hd
    have e := mul_pos e1 e2
    have e' : orient (vec B x a) (vec B x c) (vec B x b) *
        orient (vec B x a) (vec B x d) (vec B x b) =
        hdet (vec B x a) (vec B x c) * hdet (vec B x b) (vec B x d) *
          (hdet (vec B x a) (vec B x d) * hdet (vec B x b) (vec B x c)) *
          hdet (vec B x a) (vec B x b) ^ 2 := by
      simp only [orient, hdet]; ring
    rw [e'] at e
    exact pos_of_mul_pos_left e (sq_nonneg _)
  have hab := h1.ne
  have hside : (sbtw a c b ∧ sbtw a d b) ∨ (sbtw b c a ∧ sbtw b d a) := by
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
    have := hbot b
    have := hbot c
    have := hbot d
    simp only [hL] at *
    grind
  rcases hside with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · exact key a b h1 hc hd
  · calc (0 : ℝ) < _ := key b a (T.isEdge_comm.mp h1) hc hd
      _ = _ := by ring

end Developing

end FareySet
