import Canon.Lemmas.Checks.NormalSurface.DiscBoundary
import Canon.Lemmas.Checks.NormalSurface.SameArcs
import Canon.Lemmas.NormalSurface.Gluing.Realisation
import Canon.Lemmas.NormalSurface.Skeleton.Model
import Canon.Lemmas.NormalSurface.Skeleton.PieceLayout
import Canon.Lemmas.NormalSurface.Skeleton.TraceComponents

/-!
# Octagons by their boundary

An octagon is defined as a saddle up to homeomorphisms of the tetrahedron which preserve the faces.
Here it is shown to be the same as a properly embedded disc, cutting the tetrahedron into two balls,
whose boundary meets the faces in eight normal arcs.

## Main results

* `NormalSurface.Checks.exists_arcNumber_mul`: eight arcs which match along the edges are those of
  an octagon, or of two squares of one type.
* `NormalSurface.Checks.exists_isPieceOfType`: a disc with the arcs of disjoint pieces is a piece.
* `NormalSurface.Checks.isOctagon_iff`: the octagons are the discs with eight normal arcs.
-/

open Set Metric Topology TetrahedralGluing Checks.NormalDisc

namespace NormalSurface.Checks

/-- The numbers `u`, `v`, `w` of points on the sides of a triangle are those of some arcs. -/
def IsArcSum (u v w : ℕ) : Prop := (u + v + w) % 2 = 0 ∧ u ≤ v + w ∧ v ≤ u + w ∧ w ≤ u + v

instance (u v w : ℕ) : Decidable (IsArcSum u v w) := inferInstanceAs (Decidable (_ ∧ _))

/-- The numbers of points on the edges 01, 23, 02, 13, 03, 12 of a curve of eight arcs. -/
theorem mem_edge_numbers {u v w x y z : ℕ} (hs : u + v + (w + x) + (y + z) = 8)
    (h₃ : IsArcSum u w z) (h₂ : IsArcSum u y x) (h₁ : IsArcSum w y v) (h₀ : IsArcSum z x v) :
    (u = v ∧ w = x ∧ y = z) ∧
      (u, w, y) ∈ [(0, 2, 2), (2, 0, 2), (2, 2, 0), (2, 1, 1), (1, 2, 1), (1, 1, 2)] := by
  have key : ∀ u v w x y z : Fin 3, u.val + v + (w + x) + (y + z) = 8 →
      IsArcSum u w z → IsArcSum u y x → IsArcSum w y v → IsArcSum z x v →
      (u = v ∧ w = x ∧ y = z) ∧ (u.val, w.val, y.val) ∈
        [(0, 2, 2), (2, 0, 2), (2, 2, 0), (2, 1, 1), (1, 2, 1), (1, 1, 2)] := by
    decide
  have hlt : u < 3 ∧ v < 3 ∧ w < 3 ∧ x < 3 ∧ y < 3 ∧ z < 3 := by
    unfold IsArcSum at h₃ h₂ h₁ h₀
    omega
  simpa using key ⟨u, hlt.1⟩ ⟨v, hlt.2.1⟩ ⟨w, hlt.2.2.1⟩ ⟨x, hlt.2.2.2.1⟩ ⟨y, hlt.2.2.2.2.1⟩
    ⟨z, hlt.2.2.2.2.2⟩ hs h₃ h₂ h₁ h₀

/-- The arcs of a face are determined by their numbers of end points on the edges. -/
theorem eq_of_edge_numbers {n n' : Fin 4 → Fin 4 → ℕ} (h0 : ∀ a, n a a = 0)
    (h0' : ∀ a, n' a a = 0)
    (h : ∀ a b c, b ≠ a → c ≠ a → c ≠ b → n a b + n a c = n' a b + n' a c) (a b : Fin 4) :
    n a b = n' a b := by
  by_cases hab : b = a
  · rw [hab, h0, h0']
  · obtain ⟨c, d, hca, hda, hcb, hdb, hdc⟩ := (by decide : ∀ a b : Fin 4, b ≠ a →
      ∃ c d, c ≠ a ∧ d ≠ a ∧ c ≠ b ∧ d ≠ b ∧ d ≠ c) a b hab
    have h1 := h a b c hab hca hcb
    have h2 := h a b d hab hda hdb
    have h3 := h a c d hca hda hdc
    omega

/-- A table of the edges in which opposite edges have equal entries. -/
def edgeTable (p q r : ℕ) : Fin 4 → Fin 4 → ℕ :=
  ![![0, p, q, r], ![p, 0, r, q], ![q, r, 0, p], ![r, q, p, 0]]

/-- The table is symmetric. -/
theorem edgeTable_comm (p q r : ℕ) (b c : Fin 4) : edgeTable p q r b c = edgeTable p q r c b := by
  fin_cases b <;> fin_cases c <;> rfl

/-- **Eight arcs.**  If eight arcs in the faces of a tetrahedron match along the edges, then they
are those of an octagon or of two squares of one type. -/
theorem exists_arcNumber_mul {n : Fin 4 → Fin 4 → ℕ} (h0 : ∀ a, n a a = 0)
    (hm : ∀ a a' b c, b ≠ a → c ≠ a → b ≠ a' → c ≠ a' → c ≠ b →
      n a b + n a c = n a' b + n a' c) (hs : ∑ a, ∑ b, n a b = 8) :
    ∃ (k : Fin 10) (m : ℕ), 4 ≤ k.val ∧ (7 ≤ k.val → m = 1) ∧
      ∀ a b, n a b = arcNumber k a b * m := by
  have hF : ∀ {p q r : ℕ}, IsArcSum (p + q) (p + r) (q + r) := fun {p q r} =>
    ⟨by omega, by omega, by omega, by omega⟩
  have h23 := hm 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13 := hm 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12 := hm 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h03 := hm 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h02 := hm 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h01 := hm 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [Fin.sum_univ_four, h0, zero_add, add_zero] at hs
  obtain ⟨⟨e1, e2, e3⟩, hmem⟩ := mem_edge_numbers (u := n 2 0 + n 2 1) (v := n 0 2 + n 0 3)
    (w := n 1 0 + n 1 2) (x := n 0 1 + n 0 3) (y := n 1 0 + n 1 3) (z := n 0 1 + n 0 2)
    (by omega) (by rw [h01, h02, h12]; exact hF) (by rw [h03, h13]; exact hF)
    (by rw [h23]; exact hF) hF
  have h : ∀ a b c, b < c → b ≠ a → c ≠ a → n a b + n a c =
      edgeTable (n 2 0 + n 2 1) (n 1 0 + n 1 2) (n 1 0 + n 1 3) b c := by
    intro a b c hbc hb hc
    fin_cases b <;> fin_cases c <;> first
      | exact absurd hbc (by decide)
      | exact hm a 2 0 1 hb hc (by decide) (by decide) (by decide)
      | exact hm a 1 0 2 hb hc (by decide) (by decide) (by decide)
      | exact hm a 1 0 3 hb hc (by decide) (by decide) (by decide)
      | exact (hm a 0 1 2 hb hc (by decide) (by decide) (by decide)).trans e3.symm
      | exact (hm a 0 1 3 hb hc (by decide) (by decide) (by decide)).trans e2.symm
      | exact (hm a 0 2 3 hb hc (by decide) (by decide) (by decide)).trans e1.symm
  have hE : ∀ a b c, b ≠ a → c ≠ a → c ≠ b → n a b + n a c =
      edgeTable (n 2 0 + n 2 1) (n 1 0 + n 1 2) (n 1 0 + n 1 3) b c := by
    intro a b c hb hc hcb
    rcases lt_or_gt_of_ne hcb with hlt | hlt
    · rw [add_comm, h a c b hlt hc hb, edgeTable_comm]
    · exact h a b c hlt hb hc
  have key : ∀ (k : Fin 10) (m : ℕ), 4 ≤ k.val → (7 ≤ k.val → m = 1) →
      (∀ a b c, b ≠ a → c ≠ a → c ≠ b →
        edgeTable (n 2 0 + n 2 1) (n 1 0 + n 1 2) (n 1 0 + n 1 3) b c =
          arcNumber k a b * m + arcNumber k a c * m) →
      ∃ (k : Fin 10) (m : ℕ), 4 ≤ k.val ∧ (7 ≤ k.val → m = 1) ∧
        ∀ a b, n a b = arcNumber k a b * m :=
    fun k m hk hkm hT => ⟨k, m, hk, hkm, eq_of_edge_numbers h0 (by simp [arcNumber])
      fun a b c hb hc hcb => (hE a b c hb hc hcb).trans (hT a b c hb hc hcb)⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨hu, hw, hy⟩ | ⟨hu, hw, hy⟩ | ⟨hu, hw, hy⟩ | ⟨hu, hw, hy⟩ | ⟨hu, hw, hy⟩ |
    ⟨hu, hw, hy⟩ <;> rw [hu, hw, hy] at key
  exacts [key 4 2 (by decide) (by decide) (by decide), key 5 2 (by decide) (by decide) (by decide),
    key 6 2 (by decide) (by decide) (by decide), key 7 1 (by decide) (by decide) (by decide),
    key 8 1 (by decide) (by decide) (by decide), key 9 1 (by decide) (by decide) (by decide)]

section Disc

variable {D : Set (stdSimplex ℝ (Fin 4))}

/-- The boundary of a properly embedded disc is connected. -/
theorem isConnected_boundary {X : Type*} [TopologicalSpace X] {D S : Set X}
    (hD : BallCut.IsBallPair ℂ D S) : IsConnected (D ∩ S) := by
  obtain ⟨e, he⟩ := hD
  have hsph : IsConnected (sphere (0 : ℂ) 1) :=
    isConnected_sphere (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two) 0
      zero_le_one
  have : ConnectedSpace (sphere (0 : ℂ) 1) := isConnected_iff_connectedSpace.1 hsph
  let r : sphere (0 : ℂ) 1 → X := fun z => e.symm ⟨z, sphere_subset_closedBall z.2⟩
  have hr : Continuous r :=
    continuous_subtype_val.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hrange : range r = D ∩ S := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(e.symm _).2, (he _).2 (by
        rw [e.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 z.2)⟩
    · rintro ⟨hx, hxS⟩
      exact ⟨⟨e ⟨x, hx⟩, mem_sphere_zero_iff_norm.2 ((he ⟨x, hx⟩).1 hxS)⟩, by simp [r]⟩
  rw [← hrange]
  exact isConnected_range hr

/-- A properly embedded disc which leaves in the faces the arcs of a family of disjoint pieces is a
piece, and the family has one member. -/
theorem exists_isPieceOfType {x : Unit × Fin 10 → ℕ} (hx : IsCompatible x)
    (hoct : ∑ o : Fin 3, x ((), o.natAdd 7) ≤ 1) (hD : IsProperDisc D)
    {L : Fin 4 → Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))}
    (hL : ∀ a, IsArcLayout a (fun b => arcSum x ((), a) b) (L a))
    (hu : ∀ a, layoutUnion (fun b => arcSum x ((), a) b) (L a) = D ∩ faceSet a) :
    ∃ k, IsPieceOfType k D ∧ ∀ l, x ((), l) = if l = k then 1 else 0 := by
  obtain ⟨P, hP, hPd, -⟩ := exists_layered_pieces hx () hoct
  choose L' hL' hu' using fun a => exists_isArcLayout_pieces hP hPd a
  obtain ⟨g, hg, -, -, hgD⟩ := exists_boundaryMap hL hL' hu hu'
  obtain ⟨A, B, hcut⟩ := id hD
  have hconn := isConnected_boundary hcut.disc
  have hPo := fun p => isNormalDisc_or_isOctagon (hP p)
  have hS : IsClosed simplexBoundary := by
    rw [show simplexBoundary = ⋃ a, faceSet a by ext x; simp [simplexBoundary, faceSet]]
    exact isClosed_iUnion_of_finite fun a =>
      isClosed_eq ((continuous_apply a).comp continuous_subtype_val) continuous_const
  have hcomp : ∀ p, IsCompact (P p ∩ simplexBoundary) := fun p => by
    obtain ⟨_, _, h, -⟩ := isGoodCut_of_disc_or_octagon (hPo p)
    exact h.disc.isCompact.inter_right hS
  rw [iUnion_inter] at hgD
  obtain ⟨j, hj⟩ := exists_subset_of_isConnected hcomp
    (fun p q hpq => (hPd hpq).mono inter_subset_left inter_subset_left)
    (hconn.image g hg.continuousOn) hgD.subset
  have honly : ∀ p, p = j := fun p => by
    by_contra hne
    obtain ⟨y, hy⟩ := (isConnected_inter_simplexBoundary (hPo p)).nonempty
    exact Set.disjoint_left.1 (hPd hne) hy.1 (hj (hgD.superset (mem_iUnion.2 ⟨p, hy⟩))).1
  have hPj : ⋃ p, P p = P j :=
    (iUnion_subset fun p => (honly p ▸ Subset.rfl)).antisymm (subset_iUnion P j)
  obtain ⟨_, _, hcutj, -⟩ := isGoodCut_of_disc_or_octagon (hPo j)
  obtain ⟨φ, hφ, hφD⟩ := exists_isFacePreserving_image_eq ⟨_, _, hcutj⟩ hD hL' hL
    (fun a => hPj ▸ hu' a) hu
  refine ⟨j.1, hφD ▸ (hP j).image hφ, fun l => ?_⟩
  split_ifs with hl
  · subst hl
    have : Subsingleton (Fin (x ((), j.1))) := ⟨fun i i' => by
      have h := (honly ⟨j.1, i⟩).trans (honly ⟨j.1, i'⟩).symm
      simpa using h⟩
    exact le_antisymm (Fin.subsingleton_iff_le_one.1 this) j.2.pos
  · refine Nat.eq_zero_of_not_pos fun hpos => hl ?_
    exact congrArg Sigma.fst (honly ⟨l, ⟨0, hpos⟩⟩)

end Disc

section Arcs

variable {D : Set (stdSimplex ℝ (Fin 4))} {n : ℕ}

/-- The boundary of `D` is `n` normal arcs: `D` meets the faces in disjoint normal arcs, `n` in
all. -/
def HasFaceArcs (n : ℕ) (D : Set (stdSimplex ℝ (Fin 4))) : Prop :=
  ∃ (face : Fin n → Fin 4) (A : Fin n → Set (stdSimplex ℝ (Fin 4))),
    (∀ i, IsNormalArc (face i) (A i)) ∧
    (∀ i j, i ≠ j → face i = face j → Disjoint (A i) (A j)) ∧
    ∀ a, D ∩ faceSet a = ⋃ (i) (_ : face i = a), A i

/-- The arcs of the boundary, numbered from the corners of the faces. -/
theorem HasFaceArcs.exists_isArcLayout (h : HasFaceArcs n D) :
    ∃ (m : Fin 4 → Fin 4 → ℕ) (L : Fin 4 → Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))),
      (∀ a, m a a = 0) ∧ ∑ a, ∑ b, m a b = n ∧ (∀ a, IsArcLayout a (m a) (L a)) ∧
        ∀ a, layoutUnion (m a) (L a) = D ∩ faceSet a := by
  classical
  obtain ⟨face, A, hA, hd, hu⟩ := h
  choose β hβ using fun i => (hA i).exists_isCornerArc
  let m : Fin 4 → Fin 4 → ℕ := fun a b =>
    (Finset.univ.filter fun i : Fin n => (face i, β i) = (a, b)).card
  have hm : ∀ a b, {p : {i // face i = a} | β p = b}.ncard = m a b := fun a b => by
    rw [← ncard_image_of_injective _ Subtype.val_injective]
    refine (congrArg ncard ?_).trans (ncard_coe_finset _)
    ext i
    simp [and_comm]
  choose L hL hLu _ using fun a => NormalSurface.exists_isArcLayout (a := a) (n := m a)
    (ι := {i // face i = a}) (fun p => β p) (fun p => A p) (fun p => by
      have := hβ p
      rwa [p.2] at this) (fun p q hpq => hd p q (fun h => hpq (Subtype.ext h)) (p.2.trans q.2.symm))
    (hm a)
  refine ⟨m, L, fun a => ?_, ?_, hL, fun a => ?_⟩
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi => (hβ i).1 ?_)
    obtain ⟨h1, h2⟩ := Prod.mk.inj hi
    rw [h1, h2]
  · have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := Finset.univ) (f := fun i => (face i, β i)) fun _ _ => by simp
    rw [Finset.card_univ, Fintype.card_fin, Fintype.sum_prod_type] at h
    exact h.symm
  · rw [hLu, hu]
    ext y
    simp

/-- Sets that meet the faces in arcs have equally many arc ends on an edge in either face. -/
theorem arcs_match {m : Fin 4 → Fin 4 → ℕ} {L : Fin 4 → Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))}
    (hL : ∀ a, IsArcLayout a (m a) (L a)) (hu : ∀ a, layoutUnion (m a) (L a) = D ∩ faceSet a)
    (a a' b c : Fin 4) (hba : b ≠ a) (hca : c ≠ a) (hba' : b ≠ a') (hca' : c ≠ a') (hcb : c ≠ b) :
    m a b + m a c = m a' b + m a' c := by
  have h := (hL a).encard_inter_edgeOf hba hca hcb
  have h' := (hL a').encard_inter_edgeOf hba' hca' hcb
  rw [hu, inter_assoc, inter_eq_self_of_subset_right (edgeOf_subset_faceSet hba hca)] at h
  rw [hu, inter_assoc, inter_eq_self_of_subset_right (edgeOf_subset_faceSet hba' hca')] at h'
  exact_mod_cast h.symm.trans h'

/-- **Octagons.**  An octagon is the same as a properly embedded disc whose boundary consists of
eight normal arcs. -/
theorem isOctagon_iff : IsOctagon D ↔ IsProperDisc D ∧ HasFaceArcs 8 D := by
  classical
  constructor
  · intro h
    obtain ⟨A, B, hcut, -, -⟩ := h.isGoodCut
    refine ⟨⟨A, B, hcut⟩, ?_⟩
    obtain ⟨k, hk⟩ := h.exists_isPieceOfType
    choose A hA hA0 hAd hAu using fun a => hk.exists_trace a
    let ι := {p : Fin 4 × Fin 4 // arcNumber (k.natAdd 7) p.1 p.2 = 1}
    have hcard : Fintype.card ι = 8 :=
      (by decide : ∀ k : Fin 3, Fintype.card
        {p : Fin 4 × Fin 4 // arcNumber (k.natAdd 7) p.1 p.2 = 1} = 8) k
    let e : Fin 8 ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨fun i => (e i).1.1, fun i => A (e i).1.1 (e i).1.2,
      fun i => isNormalArc_of_isCornerArc (hA _ _ (e i).2), fun i j hij hf => ?_, fun a => ?_⟩
    · obtain ⟨⟨⟨a, b⟩, hab⟩, hi⟩ : ∃ p, p = e i := ⟨_, rfl⟩
      obtain ⟨⟨⟨a', b'⟩, hab'⟩, hj⟩ : ∃ p, p = e j := ⟨_, rfl⟩
      dsimp only at hf ⊢
      rw [← hi, ← hj] at hf ⊢
      obtain rfl : a = a' := hf
      refine hAd a fun hb => hij (e.injective ?_)
      rw [← hi, ← hj]
      exact Subtype.ext (Prod.ext rfl hb)
    · rw [hAu]
      ext y
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨b, hy⟩
        have hb : arcNumber (k.natAdd 7) a b = 1 := by
          by_contra hb
          rw [hA0 a b hb] at hy
          exact hy
        exact ⟨e.symm ⟨(a, b), hb⟩, by rw [e.apply_symm_apply], by rwa [e.apply_symm_apply]⟩
      · rintro ⟨i, rfl, hy⟩
        exact ⟨_, hy⟩
  · rintro ⟨hD, h⟩
    obtain ⟨m, L, h0, hs, hL, hu⟩ := h.exists_isArcLayout
    obtain ⟨k, r, hk, hkr, hm⟩ := exists_arcNumber_mul h0 (arcs_match hL hu) hs
    let x : Unit × Fin 10 → ℕ := fun q => if q.2 = k then r else 0
    have hx : ∀ a, (fun b => arcSum x ((), a) b) = m a := fun a => funext fun b => by
      simp [arcSum, x, hm]
    have hoct : ∑ o : Fin 3, x ((), o.natAdd 7) ≤ 1 := by
      by_cases h7 : 7 ≤ k.val
      · obtain ⟨o, rfl⟩ : ∃ o : Fin 3, o.natAdd 7 = k :=
          ⟨⟨k.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
        rw [Finset.sum_eq_single o (fun p _ hp => if_neg fun h => hp
          (Fin.ext (by simpa using congrArg Fin.val h))) (by simp)]
        simp [hkr h7]
      · refine (Finset.sum_eq_zero fun o _ => if_neg fun h => h7 ?_).trans_le zero_le_one
        simp [← h]
    obtain ⟨l, hl, hlx⟩ := exists_isPieceOfType (x := x)
      (fun t i j _ _ hij => by
        by_cases hi : i = k
        · exact Or.inr (if_neg fun hj => hij (hi.trans hj.symm))
        · exact Or.inl (if_neg hi)) hoct hD
      (fun a => by rw [hx]; exact hL a) (fun a => by rw [hx]; exact hu a)
    have hlk := hlx l
    simp only [x, if_true] at hlk
    split_ifs at hlk with h
    subst h hlk
    refine isOctagon_of_isPieceOfType ?_ hl
    simp only [hm, mul_one] at hs
    exact (by decide : ∀ k : Fin 10, ∑ a, ∑ b, arcNumber k a b = 8 → 7 ≤ k.val) l hs

end Arcs

end NormalSurface.Checks
