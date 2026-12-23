/-
The gaps of a prime disc system continue to other sides.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Faces
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Cells
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.TwoSides
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Parabolic
import Canon.Lemmas.SkeinStructure.Guts.BoundaryDomain
import Canon.Lemmas.TopManifold.Double

/-!
# The gaps continue to other sides

The parabolic part of the balls consists of rectangles between gaps, and the two gaps of a
rectangle lie between the same two faces.  If all of these gaps at a side were on that side, the
disc would have two edges, and the side, its two faces and its rectangles would make up the
sphere of the ball, against a second side in it.  So chords between neighbouring edges are chords
of the greatest set.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_gapRectangles`: the rectangles.
* `SkeinStructure.Guts.DiscSystem.false_of_rectangles_return`: rectangles do not all return to
  their side.
* `SkeinStructure.Guts.DiscSystem.exists_gap_partner`: a gap continues to another side.
* `SkeinStructure.Guts.DiscSystem.mem_chords_of_isFacial`: facial chords are in the greatest set.
-/

open Set Topology Metric Filter TopManifold
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

variable (D) in
/-- The gap after the edge `j` beside the side `b` of the disc `i`. -/
def sideGap (i : Fin m) (b : Bool) (j : Fin (D.sides i)) : Set X :=
  range fun u => D.side i b (D.gapArc i j u)

variable (D) in
/-- The two faces beside a gap. -/
def gapFaces (i : Fin m) (b : Bool) (j : Fin (D.sides i)) : Set (Set X) :=
  {D.edgeFace i b j, D.edgeFace i b (D.nextSlot ⟨i, j⟩).2}

/-- A gap begins on its edge. -/
theorem gapArc_zero_mem (i : Fin m) (j : Fin (D.sides i)) : D.gapArc i j 0 ∈ D.edgeArc i j :=
  ⟨π * (2 * (j : ℕ) + 1) / D.sides i, ⟨by gcongr; linarith, le_rfl⟩,
    Subtype.ext (congrArg (fun θ : ℝ => (Circle.exp θ : ℂ)) (by simp))⟩

/-- A gap ends on the edge after it. -/
theorem gapArc_one_mem (i : Fin m) (j : Fin (D.sides i)) :
    D.gapArc i j 1 ∈ D.edgeArc i (D.nextSlot ⟨i, j⟩).2 := by
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (j : ℕ) + 1 = ((j : ℕ) + 1) % D.sides i + l * D.sides i :=
    ⟨((j : ℕ) + 1) / D.sides i, by
      have := Nat.mod_add_div ((j : ℕ) + 1) (D.sides i)
      rw [mul_comm] at this
      omega⟩
  refine ⟨π * (2 * ((((j : ℕ) + 1) % D.sides i : ℕ) : ℝ)) / D.sides i,
    ⟨le_rfl, by
      simp only [nextSlot]
      gcongr
      linarith⟩, Subtype.ext ?_⟩
  simp only [rimPoint, gapArc]
  refine congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨-(l : ℤ), ?_⟩)
  have h : ((j : ℕ) : ℝ) + 1 = ((((j : ℕ) + 1) % D.sides i : ℕ) : ℝ) + l * D.sides i := by
    exact_mod_cast hl
  push_cast
  field_simp
  linear_combination -2 * h

/-- An edge is not the one after it in a prime system. -/
theorem IsPrime.ne_nextSlot (hD : D.IsPrime) {i : Fin m} (j : Fin (D.sides i)) :
    j ≠ (D.nextSlot ⟨i, j⟩).2 := fun h => by
  obtain ⟨e, he⟩ := exists_chord_ends hD (⟨i, j⟩ : Σ i, Fin (D.sides i))
  have hc := e.ncard_ends
  rw [he, ← show (⟨i, j⟩ : Σ i, Fin (D.sides i)) = D.nextSlot ⟨i, j⟩ from
    congrArg (Sigma.mk i) h] at hc
  simp at hc

/-- The faces of the two ends of a gap. -/
theorem face_gapArc_mem (i : Fin m) (b : Bool) (j : Fin (D.sides i)) :
    D.face (D.side i b (D.gapArc i j 0)) = D.edgeFace i b j ∧
      D.face (D.side i b (D.gapArc i j 1)) = D.edgeFace i b (D.nextSlot ⟨i, j⟩).2 := by
  have key : ∀ (l : Fin (D.sides i)) {z}, z ∈ D.edgeArc i l →
      D.face (D.side i b z) = D.edgeFace i b l := fun l z hz => by
    obtain ⟨l', hl', -, hf⟩ := exists_face_side_eq_edgeFace (edgeArc_subset_edges i l hz) l.pos.ne'
    obtain rfl := eq_of_mem_edgeArc hl' hz
    exact hf b
  exact ⟨key _ (gapArc_zero_mem i j), key _ (gapArc_one_mem i j)⟩

/-- **The rectangles of the parabolic part of the balls.**  Each end of one is a gap, its long
sides are in `P`, the gaps at its two ends have the same faces, and points of sides are on its
ends only. -/
theorem exists_gapRectangles (hX : IsPared P) (hD : D.IsPrime) :
    ∃ (n : ℕ) (R : Fin n → C(I × I, X)),
      (∀ r, IsEmbedding (R r) ∧ range (R r) ⊆ parabolic P ∩ D.cut ∧
        (∀ p, R r p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) ∧
        (∀ p, (∃ i b z, R r p = D.side i b z) → p.1 = 0 ∨ p.1 = 1) ∧
        ∀ a : I, (a = 0 ∨ a = 1) → ∃ i b j, range (fun u => R r (a, u)) = D.sideGap i b j ∧
          D.gapFaces i b j = {D.face (R r (0, 0)), D.face (R r (0, 1))} ∧
          ((∀ u, R r (a, u) = D.side i b (D.gapArc i j u)) ∨
            ∀ u, R r (a, u) = D.side i b (D.gapArc i j (unitInterval.symm u)))) ∧
      (⋃ r, range (R r)) = parabolic P ∩ D.cut ∧
      ∀ r r' p p', R r p = R r' p' →
        (r = r' ∧ p = p') ∨ ((p.1 = 0 ∨ p.1 = 1) ∧ (p'.1 = 0 ∨ p'.1 = 1)) := by
  have := hX.t2Space
  obtain ⟨n, R, hR, hU, hmeet⟩ := hD.exists_parabolic_rectangles hX
    (κ := PEmpty.{1}) (fun k => k.elim) (fun k => k.elim) (fun k => k.elim) (fun k => k.elim)
    (fun k => k.elim) (fun k => k.elim) fun k => k.elim
  refine ⟨n, R, fun r => ?_, hU, hmeet⟩
  obtain ⟨hemb, hsub, hP, hside, -, hends⟩ := hR r
  refine ⟨hemb, hsub, hP, fun p hp => hside p (Or.inl hp), fun a ha => ?_⟩
  obtain ⟨L, hL, hRL⟩ := hends a ha
  obtain ⟨i, b, j, hj⟩ := hL.resolve_left fun ⟨k, _⟩ => k.elim
  have hLg : ∀ u, L u = D.side i b (D.gapArc i j u) := fun u => hj u
  -- the long sides lie in one face each
  have hlong : ∀ v : I, v = 0 ∨ v = 1 → D.face (R r (a, v)) = D.face (R r (0, v)) := by
    intro v hv
    refine (connectedComponentIn_eq ?_).symm
    refine ((isPreconnected_univ.image (fun s : I => R r (s, v))
      (by fun_prop : Continuous fun s : I => R r (s, v)).continuousOn)).subset_connectedComponentIn
      ⟨0, mem_univ _, rfl⟩ ?_ ⟨a, mem_univ _, rfl⟩
    rintro _ ⟨s, -, rfl⟩
    exact ⟨(hP _).2 hv, (hsub (mem_range_self _)).2⟩
  refine ⟨i, b, j, ?_, ?_, hRL.imp (fun h u => (h u).trans (hLg u))
    fun h u => (h u).trans (hLg _)⟩
  · rcases hRL with h | h
    · simp only [h, hLg]
      rfl
    · simp only [h, hLg]
      exact unitInterval.symm_bijective.surjective.range_comp
        (fun u => D.side i b (D.gapArc i j u))
  · obtain ⟨h0, h1⟩ := face_gapArc_mem (D := D) i b j
    rw [gapFaces, ← h0, ← h1, ← hlong 0 (Or.inl rfl), ← hlong 1 (Or.inr rfl)]
    rcases hRL with h | h
    · rw [h, h, hLg, hLg]
    · rw [h, h, hLg, hLg, unitInterval.symm_zero, unitInterval.symm_one, pair_comm]

/-- Gaps with one range are one gap. -/
theorem eq_of_sideGap_eq {i i' : Fin m} {b b' : Bool} {j : Fin (D.sides i)}
    {j' : Fin (D.sides i')} {u : I} (h : D.side i b (D.gapArc i j u) ∈ D.sideGap i' b' j') :
    (i', b') = (i, b) ∧ (⟨i', j'⟩ : Σ i, Fin (D.sides i)) = ⟨i, j⟩ := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨e, hz⟩ := side_inj hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨rfl, -⟩ := eq_of_gapArc_eq hz
  exact ⟨rfl, rfl⟩

/-- If two gaps of one side have the same two faces, the disc has two edges, so all its gaps have
the same two faces. -/
theorem gapFaces_eq_of_ne (hD : D.IsPrime) {i : Fin m} {b : Bool} {j j' : Fin (D.sides i)}
    (hne : j' ≠ j) (hf : D.gapFaces i b j' = D.gapFaces i b j) :
    D.sides i = 2 ∧ ∀ l : Fin (D.sides i), D.gapFaces i b l = D.gapFaces i b j := by
  have hk := hD.two_le_sides i
  have h1 := j.isLt
  have h2 := j'.isLt
  rcases pair_eq_pair_iff.1 hf with ⟨e, -⟩ | ⟨e, e'⟩
  · exact absurd (hD.edgeFace_injective i b e) hne
  have v₁ := congrArg Fin.val (hD.edgeFace_injective i b e)
  have v₂ := congrArg Fin.val (hD.edgeFace_injective i b e')
  simp only [nextSlot] at v₁ v₂
  have hk2 : D.sides i = 2 := by
    by_contra hk2
    rcases (show (j : ℕ) + 1 ≤ D.sides i by omega).lt_or_eq with q | q <;>
      rcases (show (j' : ℕ) + 1 ≤ D.sides i by omega).lt_or_eq with q' | q' <;>
      [rw [Nat.mod_eq_of_lt q] at v₁; rw [Nat.mod_eq_of_lt q] at v₁;
        rw [q, Nat.mod_self] at v₁; rw [q, Nat.mod_self] at v₁] <;>
      [rw [Nat.mod_eq_of_lt q'] at v₂; rw [q', Nat.mod_self] at v₂;
        rw [Nat.mod_eq_of_lt q'] at v₂; rw [q', Nat.mod_self] at v₂] <;> omega
  refine ⟨hk2, fun l => ?_⟩
  by_cases hl : l = j
  · rw [hl]
  · obtain rfl : l = j' := Fin.ext (by
      have := fun e : (l : ℕ) = j => hl (Fin.ext e)
      have := fun e : (j' : ℕ) = j => hne (Fin.ext e)
      have := l.isLt
      omega)
    exact hf

/-- If a face pair of a gap returns on its side to that gap's side only, the disc has two edges,
so all its gaps have the same two faces. -/
theorem gapFaces_eq_of_returns (hX : IsPared P) (hD : D.IsPrime) (i : Fin m) (b : Bool)
    (j : Fin (D.sides i))
    (hneg : ∀ i' b' (j' : Fin (D.sides i')), D.gapFaces i' b' j' = D.gapFaces i b j →
      (i', b') = (i, b)) :
    D.sides i = 2 ∧ ∀ l : Fin (D.sides i), D.gapFaces i b l = D.gapFaces i b j := by
  obtain ⟨n, R, hR, hU, -⟩ := exists_gapRectangles hX hD
  have hmem : D.side i b (D.gapArc i j 0) ∈ ⋃ r, range (R r) := hU.symm ▸
    ⟨(slab_gapArc_mem i j 0 (height b)).1, side_mem_cut i b _⟩
  obtain ⟨r, p, hp⟩ := mem_iUnion.1 hmem
  obtain ⟨hemb, -, -, hside, hends⟩ := hR r
  have ha := hside p ⟨i, b, _, hp⟩
  obtain ⟨i₁, b₁, j₁, hr₁, hf₁, -⟩ := hends p.1 ha
  have h₁ := eq_of_sideGap_eq (hr₁ ▸ ⟨p.2, hp⟩ :
    D.side i b (D.gapArc i j 0) ∈ D.sideGap i₁ b₁ j₁)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁.1
  obtain rfl : j₁ = j := eq_of_heq (Sigma.mk.inj_iff.1 h₁.2).2
  -- the other end
  obtain ⟨a', ha', hne⟩ : ∃ a' : I, (a' = 0 ∨ a' = 1) ∧ a' ≠ p.1 := by
    rcases ha with e | e
    exacts [⟨1, Or.inr rfl, e ▸ one_ne_zero⟩, ⟨0, Or.inl rfl, e ▸ zero_ne_one⟩]
  obtain ⟨i₂, b₂, j₂, hr₂, hf₂, -⟩ := hends a' ha'
  have hff : D.gapFaces i₂ b₂ j₂ = D.gapFaces i₁ b₁ j₁ := hf₂.trans hf₁.symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hneg i₂ b₂ j₂ hff)
  have hjj : j₂ ≠ j₁ := by
    rintro rfl
    obtain ⟨v, hv⟩ : R r p ∈ range fun u => R r (a', u) := by
      rw [hr₂, ← hr₁]
      exact ⟨p.2, rfl⟩
    exact hne (congrArg Prod.fst (hemb.injective hv))
  exact gapFaces_eq_of_ne hD hjj hff

/-- A point of a face off its boundary has a neighbourhood in the boundary of the manifold
within the face. -/
theorem face_mem_nhdsWithin_boundary [T2Space X] (hX : IsPared P) (hD : D.IsPrime)
    (hP2 : IsTopologicalManifold 2 ↥P) {x y : X} (hy : y ∈ D.face x)
    (hb : (⟨y, hy⟩ : D.face x) ∉ boundary 2 ↥(D.face x)) :
    D.face x ∈ 𝓝[boundary 3 X] y := by
  have hFm := isTopologicalManifold_face x
    (fun i _ _ _ => (lt_of_lt_of_le two_pos (hD.two_le_sides i)).ne') hP2
  obtain ⟨hBm, hB0⟩ := hX.isManifold.boundary
  let U : Set (D.face x) := (boundary 2 ↥(D.face x))ᶜ
  have hU : IsOpen U :=
    (isClosed_boundary_of_forall_exists_chart hFm.exists_halfSpace_chart).isOpen_compl
  let f : U → boundary 3 X := fun v => ⟨v.1, hX.subset_boundary (face_subset x v.1.2).1⟩
  have hf : IsOpenEmbedding f := isOpenEmbedding_of_mem_boundary_iff (hFm.of_isOpen hU) hBm
    (by fun_prop) (fun v w e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :)))
    fun v => iff_of_false (by rw [hB0]; exact notMem_empty _) (by
      rw [boundary_subtype_of_isOpen hU]
      exact v.2)
  obtain ⟨V, hV, hVr⟩ := isOpen_induced_iff.1 hf.isOpen_range
  refine mem_nhdsWithin.2 ⟨V, hV, ?_, ?_⟩
  · exact hVr.symm.subset ⟨⟨⟨y, hy⟩, hb⟩, rfl⟩
  · rintro z ⟨hzV, hzb⟩
    obtain ⟨v, hv⟩ := hVr.subset (show (⟨z, hzb⟩ : boundary 3 X) ∈ Subtype.val ⁻¹' V from hzV)
    exact (show (v.1 : X) = z from congrArg Subtype.val hv) ▸ v.1.2

/-- A point at which a face is a neighbourhood in the boundary of the manifold is off the boundary
of the face. -/
theorem notMem_boundary_of_mem_nhdsWithin [T2Space X] (hX : IsPared P) {x y : X}
    (hy : y ∈ D.face x) (h : D.face x ∈ 𝓝[boundary 3 X] y) :
    (⟨y, hy⟩ : D.face x) ∉ boundary 2 ↥(D.face x) := by
  obtain ⟨V, hV, hyV, hVF⟩ := mem_nhdsWithin.1 h
  obtain ⟨-, hB0⟩ := hX.isManifold.boundary
  let W : Set (D.face x) := Subtype.val ⁻¹' V
  let g : W → boundary 3 X := fun v => ⟨v.1, hX.subset_boundary (face_subset x v.1.2).1⟩
  have hg : IsOpenEmbedding g := by
    refine ⟨(IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict _ _, ?_⟩
    convert hV.preimage (continuous_subtype_val : Continuous fun w : boundary 3 X => (w : X))
      using 1
    ext w
    exact ⟨fun ⟨v, e⟩ => e ▸ v.2, fun hw => ⟨⟨⟨w, hVF ⟨hw, w.2⟩⟩, hw⟩, rfl⟩⟩
  intro hb
  have hb' : (⟨⟨y, hy⟩, hyV⟩ : W) ∈ boundary 2 W := by
    rw [boundary_subtype_of_isOpen (hV.preimage continuous_subtype_val)]
    exact hb
  have := (mem_boundary_iff_of_isOpenEmbedding hg _).2 hb'
  rw [hB0] at this
  exact this

/-- The rectangles at a side of two edges do not all return to it: with the two faces they
would make up the sphere of the ball, against a second side in it. -/
theorem false_of_rectangles_return (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hm : 0 < m) (hD : D.IsPrime) (h2 : D.HasTwoSides) {i : Fin m} {b : Bool}
    {j : Fin (D.sides i)} (hk2 : D.sides i = 2)
    (hall : ∀ l : Fin (D.sides i), D.gapFaces i b l = D.gapFaces i b j) {n : ℕ}
    {R : Fin n → C(I × I, X)}
    (hR : ∀ r, (∀ p, R r p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) ∧ range (R r) ⊆ parabolic P ∩ D.cut ∧
      ∀ a : I, (a = 0 ∨ a = 1) → ∃ i b j, range (fun u => R r (a, u)) = D.sideGap i b j ∧
        D.gapFaces i b j = {D.face (R r (0, 0)), D.face (R r (0, 1))})
    (hU : (⋃ r, range (R r)) = parabolic P ∩ D.cut)
    (hmeet : ∀ r r' p p', R r p = R r' p' →
      (r = r' ∧ p = p') ∨ ((p.1 = 0 ∨ p.1 = 1) ∧ (p'.1 = 0 ∨ p'.1 = 1)))
    (hℛ : ∀ r, (∃ p v, R r p = D.side i b v) →
      ({D.face (R r (0, 0)), D.face (R r (0, 1))} : Set (Set X)) = D.gapFaces i b j ∧
        ∀ p i' b' v, R r p = D.side i' b' v → (i', b') = (i, b)) : False := by
  have := hX.t2Space
  have := hX.compactSpace
  classical
  -- the rectangles at the side
  let ℛ : Set (Fin n) := {r | ∃ p v, R r p = D.side i b v}
  let x₀ := D.side i b ⟨0, by simp⟩
  let K := connectedComponentIn D.cut x₀
  let T : Set X := boundary 3 X ∪ ⋃ l, ⋃ c, range (D.side l c)
  obtain ⟨a, ha⟩ := D.isBallPair_component (x := x₀) hX.isManifold (side_mem_cut i b _)
  let S : Set X := K ∩ T
  let Sig : Set X := range (D.side i b) ∪ ⋃₀ D.gapFaces i b j ∪ ⋃ r ∈ ℛ, range (R r)
  let bad : Set X := (⋃ r ∈ ℛᶜ, range (R r)) ∪
    ⋃ w ∈ ({(i, b)}ᶜ : Set (Fin m × Bool)), range (D.side w.1 w.2)
  have hbadc : IsClosed bad := ((toFinite _).isClosed_biUnion fun r _ =>
      (isCompact_range (R r).continuous).isClosed).union ((toFinite _).isClosed_biUnion fun w _ =>
      (isCompact_range (continuous_side w.1 w.2)).isClosed)
  have hface : ∀ F ∈ D.gapFaces i b j, ∃ e : Fin (D.sides i), F = D.edgeFace i b e := by
    rintro F (rfl | rfl) <;> exact ⟨_, rfl⟩
  have hfaceof : ∀ (e : Fin (D.sides i)), D.edgeFace i b e ∈ D.gapFaces i b j := fun e => by
    rw [← hall e]
    exact Or.inl rfl
  -- the good points are off the bad set
  have hgood : ∀ y, y ∈ range (D.side i b) ∪ (⋃ r ∈ ℛ, range (R r)) → y ∉ bad := by
    intro y hy hyb
    rcases hyb with hyb | hyb
    · obtain ⟨r, hr, p, hp⟩ := mem_iUnion₂.1 hyb
      rcases hy with ⟨v, hv⟩ | hy
      · exact hr ⟨p, v, hp.trans hv.symm⟩
      · obtain ⟨r', hr', q, hq⟩ := mem_iUnion₂.1 hy
        rcases hmeet r r' p q (hp.trans hq.symm) with ⟨rfl, -⟩ | ⟨hp1, -⟩
        · exact hr hr'
        · obtain ⟨i₁, b₁, j₁, hr₁, -⟩ := (hR r).2.2 p.1 hp1
          obtain ⟨w, hw⟩ : R r p ∈ D.sideGap i₁ b₁ j₁ := hr₁ ▸ ⟨p.2, rfl⟩
          have h := (hℛ r' hr').2 q i₁ b₁ _ (hq.trans (hp.symm.trans hw.symm))
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact hr ⟨p, _, hw.symm⟩
    · obtain ⟨w, hw, v, hv⟩ := mem_iUnion₂.1 hyb
      rcases hy with ⟨v', hv'⟩ | hy
      · exact hw (side_inj (hv.trans hv'.symm)).1
      · obtain ⟨r', hr', q, hq⟩ := mem_iUnion₂.1 hy
        exact hw ((hℛ r' hr').2 q w.1 w.2 v (hq.trans hv.symm))
  -- the boundary of each face is good
  have hrim : ∀ F ∈ D.gapFaces i b j, ∀ y ∈ F,
      y ∉ bad ∨ ∃ hy : y ∈ F, F ∈ 𝓝[boundary 3 X] y := by
    intro F hF y hyF
    obtain ⟨e, rfl⟩ := hface F hF
    set x := D.side i b (D.edgePoint i e)
    have hF' : D.edgeFace i b e = D.face x := rfl
    rw [hF'] at hyF ⊢
    by_cases hb : (⟨y, hyF⟩ : D.face x) ∈ boundary 2 ↥(D.face x)
    swap
    · exact Or.inr ⟨hyF, face_mem_nhdsWithin_boundary hX hD hP.2.2.2.2.2.2.1 hyF hb⟩
    refine Or.inl fun hyb => ?_
    obtain ⟨d, hd, hdr, hdb⟩ := exists_disc_face hX hP hm (x := x)
      (fun i _ _ _ => (lt_of_lt_of_le two_pos (hD.two_le_sides i)).ne')
      (side_mem b (D.edgePoint_mem_edges i e))
    let Z : Set X := d '' {z | ‖(z : ℂ)‖ = 1}
    have hZ : IsPreconnected Z := by
      refine IsPreconnected.image ?_ d hd.continuous.continuousOn
      rw [← IsInducing.subtypeVal.isPreconnected_image,
        show Subtype.val '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} = sphere (0 : ℂ) 1 from ?_]
      · exact isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 1
      · ext z
        exact ⟨fun ⟨w, hw, e⟩ => e ▸ mem_sphere_zero_iff_norm.2 hw, fun hz =>
          ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩⟩
    have hyZ : y ∈ Z := by
      obtain ⟨z, rfl⟩ := hdr.symm.subset hyF
      exact ⟨z, (hdb z hyF).1 hb, rfl⟩
    have hx : x ∈ Z := by
      have hxF : x ∈ D.face x := side_mem_edgeFace i b e
      obtain ⟨z, hz⟩ := hdr.symm.subset hxF
      refine ⟨z, (hdb z (hz ▸ hxF)).1 ?_, hz⟩
      convert mem_boundary_face_of_side x (edgePoint_mem_edgeArc i e) hxF using 2
    -- near a good point of the rim all are good
    suffices hcov : Z ⊆ (range (D.side i b) ∪ ⋃ r ∈ ℛ, range (R r)) ∪ bad by
      obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 hZ
        (range (D.side i b) ∪ ⋃ r ∈ ℛ, range (R r)) bad
        ((isCompact_range (continuous_side i b)).isClosed.union
          ((toFinite _).isClosed_biUnion fun r _ => (isCompact_range (R r).continuous).isClosed))
        hbadc hcov ⟨x, hx, Or.inl ⟨_, rfl⟩⟩ ⟨y, hyZ, hyb⟩
      exact hgood z hz1 hz2
    rintro _ ⟨z, hz, rfl⟩
    have hzF : d z ∈ D.face x := hdr.subset (mem_range_self z)
    by_cases hs : ∃ i' b' v, D.side i' b' v = d z
    · obtain ⟨i', b', v, hv⟩ := hs
      by_cases hw : (i', b') = (i, b)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
        exact Or.inl (Or.inl ⟨v, hv⟩)
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨(i', b'), hw, v, hv⟩))
    · push Not at hs
      have hpar : d z ∈ parabolic P := by
        by_contra hnp
        have hnb : D.face x ∈ 𝓝[boundary 3 X] (d z) := by
          refine nhdsWithin_le_iff.2 ?_ (face_mem_nhdsWithin_of_notMem_side hzF hs)
          refine mem_nhdsWithin.2 ⟨(parabolic P)ᶜ, isClosed_closure.isOpen_compl, hnp, ?_⟩
          rintro w ⟨hw, hwb⟩
          exact by_contra fun hwP => hw (subset_closure ⟨hwb, hwP⟩)
        refine notMem_boundary_of_mem_nhdsWithin hX hzF hnb ?_
        exact (hdb z hzF).2 hz
      obtain ⟨r, hr⟩ := mem_iUnion.1
        (hU.symm.subset ⟨hpar, (face_subset x hzF).2⟩ : d z ∈ ⋃ r, range (R r))
      by_cases hrℛ : r ∈ ℛ
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨r, hrℛ, hr⟩))
      · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨r, hrℛ, hr⟩))
  -- the union is open in the sphere
  have hsub : ∀ y ∈ K, y ∈ T → y ∈ Sig → Sig ∈ 𝓝[S] y := by
    intro y hyK _ hy
    have hoff : y ∉ bad → Sig ∈ 𝓝[S] y := fun hyb => by
      have hP' : ∀ᶠ z in 𝓝[S] y, z ∈ P ∩ D.cut → z ∈ ⋃₀ D.gapFaces i b j := by
        by_cases hyP : y ∈ P
        · have hyc : y ∈ P ∩ D.cut := ⟨hyP, connectedComponentIn_subset _ _ hyK⟩
          have hG : D.face y ∈ D.gapFaces i b j := by
            rcases hy with (⟨v, rfl⟩ | ⟨F, hF, hyF⟩) | hy
            · obtain ⟨e, he⟩ := exists_mem_edgeArc ((D.slab_mem_iff i _).1 hyP)
                (by rw [hk2]; norm_num)
              obtain ⟨e', he', -, hf⟩ := exists_face_side_eq_edgeFace
                (edgeArc_subset_edges i e he) e.pos.ne'
              exact (hf b).symm ▸ hfaceof e'
            · obtain ⟨e, rfl⟩ := hface F hF
              exact (show D.face y = D.edgeFace i b e from (connectedComponentIn_eq hyF).symm) ▸
                hfaceof e
            · obtain ⟨r, hr, p, rfl⟩ := mem_iUnion₂.1 hy
              rw [← (hℛ r hr).1]
              have hv := ((hR r).1 p).1 hyP
              have hline : D.face (R r p) = D.face (R r (0, p.2)) := by
                refine (connectedComponentIn_eq ?_).symm
                refine ((isPreconnected_univ.image (fun s : I => R r (s, p.2))
                  (by fun_prop : Continuous fun s : I => R r (s, p.2)).continuousOn)
                  ).subset_connectedComponentIn ⟨0, mem_univ _, rfl⟩ ?_ ⟨p.1, mem_univ _, rfl⟩
                rintro _ ⟨s, -, rfl⟩
                exact ⟨((hR r).1 _).2 hv, ((hR r).2.1 (mem_range_self _)).2⟩
              rcases hv with e | e <;> rw [hline, e]
              exacts [Or.inl rfl, Or.inr rfl]
          refine (eventually_nhdsWithin_iff.1 (D.face_mem_nhdsWithin y hyc.1 hyc.2 :
            ∀ᶠ z in 𝓝[P ∩ D.cut] y, z ∈ D.face y)).filter_mono nhdsWithin_le_nhds |>.mono
            fun z hz hzc => ⟨_, hG, hz hzc⟩
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (hX.isClosed.isOpen_compl.mem_nhds hyP)]
            with z hz hzc using absurd hzc.1 hz
      filter_upwards [hP', mem_nhdsWithin_of_mem_nhds (hbadc.isOpen_compl.mem_nhds hyb),
        self_mem_nhdsWithin] with z hzF hzb hzS
      obtain ⟨hzK, hzT⟩ := hzS
      have hzc : z ∈ D.cut := connectedComponentIn_subset _ _ hzK
      rcases hzT with hzT | hzT
      · by_cases hzP : z ∈ P
        · exact Or.inl (Or.inr (hzF ⟨hzP, hzc⟩))
        · obtain ⟨r, hr⟩ := mem_iUnion.1 (hU.symm.subset
            ⟨subset_closure ⟨hzT, hzP⟩, hzc⟩ : z ∈ ⋃ r, range (R r))
          refine Or.inr (mem_iUnion₂.2 ⟨r, by_contra fun hrℛ => hzb ?_, hr⟩)
          exact Or.inl (mem_iUnion₂.2 ⟨r, hrℛ, hr⟩)
      · obtain ⟨i', b', v, hv⟩ := mem_iUnion₂.1 hzT
        by_cases hw : (i', b') = (i, b)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
          exact Or.inl (Or.inl ⟨v, hv⟩)
        · exact absurd (Or.inr (mem_iUnion₂.2 ⟨(i', b'), hw, v, hv⟩) : z ∈ bad) hzb
    rcases hy with (hy | ⟨F, hF, hyF⟩) | hy
    · exact hoff (hgood y (Or.inl hy))
    · rcases hrim F hF y hyF with h | ⟨-, h⟩
      · exact hoff h
      · have hnb : ∀ᶠ z in 𝓝[S] y, z ∈ boundary 3 X → z ∈ F :=
          (eventually_nhdsWithin_iff.1 h).filter_mono nhdsWithin_le_nhds
        have hoffsides : y ∉ ⋃ w : Fin m × Bool, range (D.side w.1 w.2) := by
          intro hys
          obtain ⟨⟨i', b'⟩, v, rfl⟩ := mem_iUnion.1 hys
          obtain ⟨e, rfl⟩ := hface F hF
          have hve := (D.slab_mem_iff i' _).1 (face_subset _ hyF).1
          obtain ⟨l, hl⟩ := exists_mem_edgeArc hve
            (by have := hD.two_le_sides i'; omega)
          exact notMem_boundary_of_mem_nhdsWithin hX hyF h
            (mem_boundary_face_of_side _ hl hyF)
        filter_upwards [hnb, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isClosed_iUnion_of_finite fun w : Fin m × Bool =>
            (isCompact_range (continuous_side w.1 w.2)).isClosed).isOpen_compl.mem_nhds
            hoffsides)]
          with z hz hzS hzs
        rcases hzS.2 with hzT | hzT
        · exact Or.inl (Or.inr ⟨F, hF, hz hzT⟩)
        · obtain ⟨i', b', v, hv⟩ := mem_iUnion₂.1 hzT
          exact absurd (mem_iUnion.2 ⟨(i', b'), v, hv⟩ :
            z ∈ ⋃ w : Fin m × Bool, range (D.side w.1 w.2)) hzs
    · exact hoff (hgood y (Or.inr hy))
  -- another side is off the union
  obtain ⟨i', b', hne', hball⟩ := h2 i b
  let z₀ := D.side i' b' (⟨0, by simp⟩ : closedBall (0 : ℂ) 1)
  have hSpre : IsPreconnected S := by
    have hcont : Continuous fun v : closedBall (0 : ℂ × ℝ) 1 => (a.symm v : X) :=
      continuous_subtype_val.comp a.symm.continuous
    rw [show S = (fun v => (a.symm v : X)) '' {v | ‖(v : ℂ × ℝ)‖ = 1} from ?_]
    · refine IsPreconnected.image ?_ _ hcont.continuousOn
      rw [← IsInducing.subtypeVal.isPreconnected_image,
        show Subtype.val '' {v : closedBall (0 : ℂ × ℝ) 1 | ‖(v : ℂ × ℝ)‖ = 1} =
          sphere (0 : ℂ × ℝ) 1 from ?_]
      · exact isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 1
      · ext z
        exact ⟨fun ⟨w, hw, e⟩ => e ▸ mem_sphere_zero_iff_norm.2 hw, fun hz =>
          ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩⟩
    · ext y
      refine ⟨fun hy => ⟨a ⟨y, hy.1⟩, (ha ⟨y, hy.1⟩).1 hy.2, by simp⟩, ?_⟩
      rintro ⟨v, hv, rfl⟩
      exact ⟨(a.symm v).2, (ha _).2 (by rwa [a.apply_symm_apply])⟩
  have hSigc : IsClosed Sig :=
    ((isCompact_range (continuous_side i b)).isClosed.union (by
      rw [gapFaces, sUnion_pair]
      exact (isClosed_edgeFace hX.isClosed _ _ _).union
        (isClosed_edgeFace hX.isClosed _ _ _))).union
      ((toFinite _).isClosed_biUnion fun r _ => (isCompact_range (R r).continuous).isClosed)
  have hx₀ : x₀ ∈ S :=
    ⟨mem_connectedComponentIn (side_mem_cut i b _), Or.inr (mem_iUnion₂.2 ⟨i, b, _, rfl⟩)⟩
  have hz₀ : z₀ ∈ S := ⟨hball _ _, Or.inr (mem_iUnion₂.2 ⟨i', b', _, rfl⟩)⟩
  choose! O hOo hOy hOS using fun y (hy : y ∈ S ∩ Sig) =>
    mem_nhdsWithin.1 (hsub y hy.1.1 hy.1.2 hy.2)
  have hz₀' : z₀ ∉ Sig := by
    rintro ((⟨v, hv⟩ | ⟨F, hF, hzF⟩) | hz)
    · exact hne' (side_inj hv.symm).1
    · obtain ⟨e, rfl⟩ := hface F hF
      simpa using ((D.slab_mem_iff i' _).1 (connectedComponentIn_subset _ _ hzF).1).1
    · obtain ⟨r, hr, p, hp⟩ := mem_iUnion₂.1 hz
      exact hne' ((hℛ r hr).2 p i' b' _ hp)
  obtain ⟨w, hwS, hw1, hw2⟩ := hSpre (⋃ y ∈ S ∩ Sig, O y) Sigᶜ
    (isOpen_biUnion fun y hy => hOo y hy) hSigc.isOpen_compl
    (fun y hy => (em (y ∈ Sig)).imp (fun h => mem_iUnion₂.2 ⟨y, ⟨hy, h⟩, hOy y ⟨hy, h⟩⟩) id)
    ⟨x₀, hx₀, mem_iUnion₂.2 ⟨x₀, ⟨hx₀, Or.inl (Or.inl ⟨_, rfl⟩)⟩,
      hOy x₀ ⟨hx₀, Or.inl (Or.inl ⟨_, rfl⟩)⟩⟩⟩
    ⟨z₀, hz₀, hz₀'⟩
  obtain ⟨y, hy, hyw⟩ := mem_iUnion₂.1 hw1
  exact hw2 (hOS y hy ⟨hyw, hwS⟩)

/-- **A gap continues to another side of its ball with the same two faces.** -/
theorem exists_gap_partner (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) (i : Fin m) (b : Bool) (j : Fin (D.sides i)) :
    ∃ i' b' j', (i', b') ≠ (i, b) ∧ D.gapFaces i' b' j' = D.gapFaces i b j := by
  by_contra hcon
  push Not at hcon
  have hneg : ∀ i' b' (j' : Fin (D.sides i')), D.gapFaces i' b' j' = D.gapFaces i b j →
      (i', b') = (i, b) := fun i' b' j' h => by_contra fun hne => hcon i' b' j' hne h
  obtain ⟨hk2, hall⟩ := gapFaces_eq_of_returns hX hD i b j hneg
  obtain ⟨n, R, hR, hU, hmeet⟩ := exists_gapRectangles hX hD
  refine false_of_rectangles_return hX hP hm hD h2 hk2 hall
    (fun r => ⟨(hR r).2.2.1, (hR r).2.1, fun a ha => ?_⟩) hU hmeet ?_
  · obtain ⟨i', b', j', h, h', -⟩ := (hR r).2.2.2.2 a ha
    exact ⟨i', b', j', h, h'⟩
  rintro r ⟨p, v, hp⟩
  obtain ⟨-, -, -, hside, hends⟩ := hR r
  obtain ⟨i₁, b₁, j₁, hr₁, hf₁, -⟩ := hends p.1 (hside p ⟨i, b, v, hp⟩)
  obtain ⟨w, hw⟩ : D.side i b v ∈ D.sideGap i₁ b₁ j₁ := hr₁ ▸ ⟨p.2, hp⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (side_inj hw).1
  refine ⟨hf₁.symm.trans (hall j₁), fun q i' b' v' hq => ?_⟩
  obtain ⟨i₂, b₂, j₂, hr₂, hf₂, -⟩ := hends q.1 (hside q ⟨i', b', v', hq⟩)
  obtain ⟨w', hw'⟩ : D.side i' b' v' ∈ D.sideGap i₂ b₂ j₂ := hr₂ ▸ ⟨q.2, hq⟩
  rw [← (side_inj hw').1]
  exact hneg _ _ _ (hf₂.trans (hf₁.symm.trans (hall j₁)))

/-- **A chord between neighbouring edges is a chord of the greatest set.** -/
theorem mem_chords_of_isFacial (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hm : 0 < m) (hD : D.IsPrime) (h2 : D.HasTwoSides) {c : D.Chord} (hc : IsFacial c) :
    c ∈ D.chords := by
  refine (IsPartnerClosed.subset_chords (S := {c : D.Chord | IsFacial c}) ?_) hc
  intro c hc b
  obtain ⟨j, hj⟩ : ∃ j : Fin (D.sides c.disc),
      D.gapFaces c.disc b j = {D.edgeFace c.disc b c.fst, D.edgeFace c.disc b c.snd} := by
    rcases hc with h | h
    · exact ⟨c.fst, by
        rw [gapFaces, show (D.nextSlot ⟨c.disc, c.fst⟩).2 = c.snd from Fin.ext h.symm]⟩
    · exact ⟨c.snd, by
        rw [gapFaces, show (D.nextSlot ⟨c.disc, c.snd⟩).2 = c.fst from Fin.ext h.symm, pair_comm]⟩
  obtain ⟨i', b', j', hne, hf⟩ := exists_gap_partner hX hP hm hD h2 c.disc b j
  have hjn := hD.ne_nextSlot j'
  rcases pair_eq_pair_iff.1 (hf.trans hj) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨⟨i', j', _, hjn⟩, Or.inl rfl, b', hne.symm, h₁.symm, h₂.symm⟩
  · exact ⟨⟨i', _, j', hjn.symm⟩, Or.inr rfl, b', hne.symm, h₂.symm, h₁.symm⟩

end SkeinStructure.Guts.DiscSystem

end
