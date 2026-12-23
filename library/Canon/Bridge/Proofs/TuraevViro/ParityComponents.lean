/-
Nowhere vanishing components on a gluing of tetrahedra with signs at the corners.
-/
import Canon.Other.Proofs.Lemmas.Manifold.GluedTriangulation
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.EdgeRings
import Mathlib.Topology.Path

/-!
# Components of a sign change on a gluing of tetrahedra

Signs at the corners of the tetrahedra which the glued faces match up to a sign of each face are
carried by a vector of functions on the truncated pieces, one component for every vertex, edge,
face and tetrahedron: it changes by the sign of the face under the gluing and nowhere vanishes.

## Main results

* `Canon.TetrahedralGluing.exists_components`: the vector.
-/

noncomputable section

open Set Topology unitInterval

namespace Canon.TetrahedralGluing

variable (T : TetrahedralGluing)

/-- The coordinates of a point of the truncated pieces. -/
abbrev coordinate (p : T.TruncatedPieces) (a : Fin 4) : ℝ := (p.1.2 : Fin 4 → ℝ) a

/-- The point of the glued space at a point of the truncated pieces. -/
def proj (p : T.TruncatedPieces) : T.GluedSpace := Quot.mk T.PointRel p

theorem continuous_proj : Continuous T.proj := continuous_quot_mk

theorem exists_of_mem_truncationTriangles {x : T.GluedSpace} (hx : x ∈ T.truncationTriangles) :
    ∃ p v, T.proj p = x ∧ T.IsIdealCorner p.1.1 v ∧ T.coordinate p v = 2 / 3 := by
  obtain ⟨p, hp, v, hv, hv'⟩ := hx
  exact ⟨p, v, hp, hv, hv'⟩

theorem surjective_proj : Function.Surjective T.proj := Quot.mk_surjective

/-- A function of the tetrahedron and the coordinates, continuous in these, is continuous on the
truncated pieces. -/
theorem continuous_piecewise {α : Type*} [TopologicalSpace α]
    {g : T.Tetrahedron → (Fin 4 → ℝ) → α} (hg : ∀ t, Continuous (g t)) :
    Continuous fun p : T.TruncatedPieces => g p.1.1 (T.coordinate p) :=
  Continuous.comp (g := fun q : Σ _ : T.Tetrahedron, stdSimplex ℝ (Fin 4) =>
      g q.1 (q.2 : Fin 4 → ℝ))
    (continuous_sigma fun t => (hg t).comp continuous_subtype_val) continuous_subtype_val

/-- Two points of one truncated tetrahedron are joined by a path inside it. -/
theorem joined_of_fst_eq {p q : T.TruncatedPieces} (h : p.1.1 = q.1.1) :
    ∃ γ : Path p q, ∀ t, (γ t).1.1 = p.1.1 := by
  obtain ⟨⟨t, x⟩, hp⟩ := p
  obtain ⟨⟨t', y⟩, hq⟩ := q
  obtain rfl : t = t' := h
  let z : I → T.TruncatedPieces := fun s =>
    ⟨⟨t, ⟨(1 - (s : ℝ)) • (x : Fin 4 → ℝ) + (s : ℝ) • (y : Fin 4 → ℝ),
      convex_stdSimplex ℝ (Fin 4) x.2 y.2 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 _)⟩⟩,
    fun v hv => by
      have hx := hp v hv
      have hy := hq v hv
      show (1 - (s : ℝ)) * (x : Fin 4 → ℝ) v + (s : ℝ) * (y : Fin 4 → ℝ) v ≤ 2 / 3
      change (x : Fin 4 → ℝ) v ≤ 2 / 3 at hx
      change (y : Fin 4 → ℝ) v ≤ 2 / 3 at hy
      nlinarith [s.2.1, s.2.2]⟩
  have hz : Continuous z := by
    refine (continuous_sigmaMk.comp ?_).subtype_mk _
    exact Continuous.subtype_mk (by fun_prop) _
  exact ⟨⟨⟨z, hz⟩, Subtype.ext (congrArg (Sigma.mk t) (Subtype.ext (by simp; rfl))),
    Subtype.ext (congrArg (Sigma.mk t) (Subtype.ext (by simp; rfl)))⟩, fun _ => rfl⟩

/-- The centre of a face lies in its truncated tetrahedron. -/
def faceCentre (t : T.Tetrahedron) (i : Fin 4) : T.TruncatedPieces :=
  ⟨⟨t, ⟨fun v => if v = i then 0 else 1 / 3, ⟨fun v => by dsimp only; split <;> norm_num,
    by fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num⟩⟩⟩,
    fun v _ => by show (if v = i then (0 : ℝ) else 1 / 3) ≤ 2 / 3; split <;> norm_num⟩

/-- The gluing carries the centre of a face to that of its partner. -/
theorem mk_faceCentre (t : T.Tetrahedron) (i : Fin 4) :
    T.proj (T.faceCentre t i) =
      T.proj (T.faceCentre (T.partner (t, i)).1 (T.partner (t, i)).2) := by
  refine Quot.sound ⟨i, if_pos rfl, rfl, fun v => ?_⟩
  show (if T.vertexMap (t, i) v = (T.partner (t, i)).2 then (0 : ℝ) else 1 / 3) =
    if v = i then 0 else 1 / 3
  rw [← T.vertexMap_opposite (t, i)]
  exact if_congr (T.vertexMap (t, i)).injective.eq_iff rfl rfl

variable (s : T.Tetrahedron → Fin 4 → ℤˣ)

/-- An end is chosen at every local edge, compatibly with the gluing. -/
theorem exists_head {sgn : T.Tetrahedron → ℤˣ} (hsgn : T.IsSigned sgn) :
    ∃ head : T.Tetrahedron → Fin 4 → Fin 4 → Prop,
      (∀ t a b, a ≠ b → (head t a b ↔ ¬head t b a)) ∧
      ∀ t i a b, a ≠ b → a ≠ i → b ≠ i →
        (head (T.partner (t, i)).1 (T.vertexMap (t, i) a) (T.vertexMap (t, i) b) ↔
          head t a b) := by
  let endOf : T.Flag → Bool := fun x => ((T.ringEquiv hsgn).symm x).2.2
  have hinv : ∀ j : Fin 4, j = 2 ∨ j = 3 → ∀ x, endOf (T.move j x) = endOf x :=
    fun j hj x =>
    T.comp_ringEquiv_symm_move hsgn (fun p => p.2.2) hj (fun _ _ _ _ => rfl) x
  have hflip : ∀ x, endOf (T.move 0 x) = !endOf x := fun x => by
    obtain ⟨⟨E, k, b⟩, rfl⟩ := (T.ringEquiv hsgn).surjective x
    rw [move_zero_ringEquiv]
    simp only [endOf]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  let head := fun t a b =>
    ∀ π : Equiv.Perm (Fin 4), π 0 = a → π 1 = b → endOf (t, π) = false
  have hex : ∀ a b : Fin 4, a ≠ b → ∃ π : Equiv.Perm (Fin 4), π 0 = a ∧ π 1 = b := by
    decide +kernel
  have hmove : ∀ π π' : Equiv.Perm (Fin 4), π 0 = π' 0 → π 1 = π' 1 →
      π' = π ∨ π' = π * Equiv.swap 2 3 := by decide +kernel
  have hwd : ∀ t (π π' : Equiv.Perm (Fin 4)), π 0 = π' 0 → π 1 = π' 1 →
      endOf (t, π') = endOf (t, π) := fun t π π' h0 h1 => by
    rcases hmove π π' h0 h1 with rfl | rfl
    · rfl
    · have := hinv 2 (Or.inl rfl) (t, π)
      rwa [move_of_ne T (by decide)] at this
  have hhead : ∀ t a b (π : Equiv.Perm (Fin 4)), π 0 = a → π 1 = b →
      (head t a b ↔ endOf (t, π) = false) := fun t a b π h0 h1 =>
    ⟨fun h => h π h0 h1, fun h π' h0' h1' =>
      (hwd t π π' (h0.trans h0'.symm) (h1.trans h1'.symm)).trans h⟩
  refine ⟨head, fun t a b hab => ?_, fun t i a b hab hai hbi => ?_⟩
  · obtain ⟨π, h0, h1⟩ := hex a b hab
    have h := hflip (t, π)
    rw [move_of_ne T (show (0 : Fin 4) ≠ 3 by decide)] at h
    rw [hhead t a b π h0 h1, hhead t b a (π * Equiv.swap 0 1) (by simp [h1]) (by simp [h0])]
    rw [show (0 : Fin 4) + 1 = 1 from rfl] at h
    simp [h]
  · obtain ⟨π, h0, h1, h3⟩ :
        ∃ π : Equiv.Perm (Fin 4), π 0 = a ∧ π 1 = b ∧ π 3 = i := by
      revert hab hai hbi
      revert i a b
      decide +kernel
    have h := hinv 3 (Or.inr rfl) (t, π)
    rw [move_three, h3] at h
    rw [hhead t a b π h0 h1,
      hhead _ _ _ (T.vertexMap (t, i) * π) (by simp [h0]) (by simp [h1]), h]

/-- Signs at the corners that the gluing matches up to a sign of each face, have a system of
components with that property that vanish nowhere together. -/
theorem exists_components {sgn : T.Tetrahedron → ℤˣ} (hsgn : T.IsSigned sgn)
    {δ : T.Tetrahedron × Fin 4 → ℤˣ}
    (hs : ∀ t i b, b ≠ i →
      s (T.partner (t, i)).1 (T.vertexMap (t, i) b) = δ (t, i) * s t b) :
    ∃ (κ : Type) (V : κ → T.TruncatedPieces → ℝ), (∀ k, Continuous (V k)) ∧
      (∀ p, ∃ k, V k p ≠ 0) ∧
      ∀ k p q i, T.coordinate p i = 0 → q.1.1 = (T.partner (p.1.1, i)).1 →
        (∀ v, T.coordinate q (T.vertexMap (p.1.1, i) v) = T.coordinate p v) →
        V k q = ((δ (p.1.1, i) : ℤ) : ℝ) * V k p := by
  classical
  obtain ⟨head, hhead, hglue⟩ := T.exists_head hsgn
  let u : T.Tetrahedron → Fin 4 → ℝ := fun t a => ((s t a : ℤ) : ℝ)
  have hu : ∀ t a, u t a ≠ 0 := fun t a => by simp [u]
  have hu' : ∀ t i b, b ≠ i →
      u (T.partner (t, i)).1 (T.vertexMap (t, i) b) = ((δ (t, i) : ℤ) : ℝ) * u t b :=
    fun t i b hb => by simp only [u, hs t i b hb]; push_cast; ring
  let Vv : T.Vertex → T.TruncatedPieces → ℝ := fun v p =>
    ∑ a, if T.vertex p.1.1 a = v then T.coordinate p a * u p.1.1 a else 0
  let Ve : T.Edge → T.TruncatedPieces → ℝ := fun e p =>
    ∑ z : Fin 4 × Fin 4,
      if h : z.1 ≠ z.2 then
        (if T.edge p.1.1 z.1 z.2 h = e ∧ head p.1.1 z.1 z.2 then
          T.coordinate p z.1 * T.coordinate p z.2 * u p.1.1 z.1 else 0) else 0
  let Vf : T.Face → T.TruncatedPieces → ℝ := fun f p =>
    ∑ i, if T.face (p.1.1, i) = f then
      ∏ l : Fin 3, T.coordinate p (i.succAbove l) * u p.1.1 (i.succAbove l) else 0
  let Vt : T.Tetrahedron → T.TruncatedPieces → ℝ := fun t p =>
    if p.1.1 = t then (∏ a, T.coordinate p a) * u p.1.1 0 else 0
  refine ⟨T.Vertex ⊕ T.Edge ⊕ T.Face ⊕ T.Tetrahedron,
    Sum.elim Vv (Sum.elim Ve (Sum.elim Vf Vt)), ?_, fun p => ?_, ?_⟩
  · rintro (v | e | f | t)
    · exact T.continuous_piecewise (g := fun t' x =>
        ∑ a, if T.vertex t' a = v then x a * u t' a else 0) fun t' =>
        continuous_finsetSum _ fun a _ => by split_ifs <;> fun_prop
    · exact T.continuous_piecewise (g := fun t' x => ∑ z : Fin 4 × Fin 4,
        if h : z.1 ≠ z.2 then
          (if T.edge t' z.1 z.2 h = e ∧ head t' z.1 z.2 then x z.1 * x z.2 * u t' z.1 else 0)
        else 0) fun t' => continuous_finsetSum _ fun z _ => by split_ifs <;> fun_prop
    · exact T.continuous_piecewise (g := fun t' x => ∑ i, if T.face (t', i) = f then
        ∏ l : Fin 3, x (i.succAbove l) * u t' (i.succAbove l) else 0) fun t' =>
        continuous_finsetSum _ fun i _ => by split_ifs <;> fun_prop
    · exact T.continuous_piecewise (g := fun t' x =>
        if t' = t then (∏ a, x a) * u t' 0 else 0) fun t' => by split_ifs <;> fun_prop
  · by_cases h4 : ∀ a, T.coordinate p a ≠ 0
    · exact ⟨.inr (.inr (.inr p.1.1)), by simp [Vt, Finset.prod_ne_zero_iff, h4, hu]⟩
    push Not at h4
    obtain ⟨i, hi⟩ := h4
    by_cases h3 : ∀ a, a ≠ i → T.coordinate p a ≠ 0
    · refine ⟨.inr (.inr (.inl (T.face (p.1.1, i)))), ?_⟩
      simp only [Sum.elim_inr, Sum.elim_inl, Vf]
      rw [Finset.sum_eq_single i, if_pos rfl]
      · exact Finset.prod_ne_zero_iff.2 fun l _ =>
          mul_ne_zero (h3 _ (Fin.succAbove_ne i l)) (hu _ _)
      · intro j _ hj
        obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hj.symm
        exact ite_eq_right_iff.2 fun _ =>
          Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hl, hi, zero_mul])
      · simp
    push Not at h3
    obtain ⟨j, hji, hj⟩ := h3
    obtain ⟨a, b, hab, hsupp⟩ :
        ∃ a b : Fin 4, a ≠ b ∧ ∀ k, k ≠ a → k ≠ b → k = i ∨ k = j := by
      revert hji
      clear hi hj
      revert i j
      decide
    have hzero : ∀ k, k ≠ a → k ≠ b → T.coordinate p k = 0 := fun k ha hb => by
      rcases hsupp k ha hb with rfl | rfl <;> assumption
    by_cases h2 : T.coordinate p a ≠ 0 ∧ T.coordinate p b ≠ 0
    · refine ⟨.inr (.inl (T.edge p.1.1 a b hab)), ?_⟩
      simp only [Sum.elim_inr, Sum.elim_inl, Ve]
      have hswap : T.edge p.1.1 b a hab.symm = T.edge p.1.1 a b hab :=
        congrArg (Quot.mk _) (Prod.ext rfl (Subtype.ext Sym2.eq_swap))
      rw [Finset.sum_eq_add (s := Finset.univ) (a, b) (b, a) (by simp [hab])
        (fun z _ hz => ?_) (by simp) (by simp)]
      · by_cases hh : head p.1.1 a b
        · simp [hab, hab.symm, hh, (hhead _ _ _ hab).1 hh, h2.1, h2.2, hu]
        · have hh' : head p.1.1 b a := (hhead _ _ _ hab.symm).2 hh
          simp [hab, hab.symm, hh, hh', hswap, h2.1, h2.2, hu]
      · obtain ⟨z₁, z₂⟩ := z
        simp only [ne_eq, Prod.mk.injEq, not_and] at hz
        split
        · rename_i hne
          refine ite_eq_right_iff.2 fun _ => ?_
          by_cases h1 : T.coordinate p z₁ = 0
          · simp [h1]
          · have e1 : z₁ = a ∨ z₁ = b := by
              by_contra hn; push Not at hn; exact h1 (hzero _ hn.1 hn.2)
            have e2 : T.coordinate p z₂ = 0 := hzero _
              (fun e => by
                rcases e1 with rfl | rfl
                · exact hne e.symm
                · exact hz.2 rfl e)
              (fun e => by
                rcases e1 with rfl | rfl
                · exact hz.1 rfl e
                · exact hne e.symm)
            simp [e2]
        · rfl
    · obtain ⟨c, hc⟩ : ∃ c, ∀ k, k ≠ c → T.coordinate p k = 0 := by
        by_cases ha : T.coordinate p a = 0
        · exact ⟨b, fun k hk => if h : k = a then h ▸ ha else hzero k h hk⟩
        · exact ⟨a, fun k hk => if h : k = b then h ▸ not_not.1 fun hb => h2 ⟨ha, hb⟩
            else hzero k hk h⟩
      have h1 : T.coordinate p c = 1 := by
        have h : ∑ k, T.coordinate p k = 1 := p.1.2.2.2
        rwa [Finset.sum_eq_single c (fun k _ hk => hc k hk) (by simp)] at h
      refine ⟨.inl (T.vertex p.1.1 c), ?_⟩
      simp only [Sum.elim_inl, Vv]
      rw [Finset.sum_eq_single c (fun k _ hk => by simp [hc k hk]) (by simp), if_pos rfl, h1]
      simpa using hu p.1.1 c
  · intro k p q i hi hq hcoord
    set φ := T.vertexMap (p.1.1, i) with hφ
    have hopp : φ i = (T.partner (p.1.1, i)).2 := T.vertexMap_opposite (p.1.1, i)
    rcases k with v | e | f | t
    · simp only [Sum.elim_inl, Vv]
      rw [Finset.mul_sum, ← Equiv.sum_comp φ]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a = i
      · simp [ha, hcoord, hi]
      · rw [hcoord, hq, hu' _ _ _ ha,
          show T.vertex (T.partner (p.1.1, i)).1 (φ a) = T.vertex p.1.1 a from
            (Quot.sound ⟨i, Ne.symm ha, rfl⟩).symm]
        split <;> ring
    · simp only [Sum.elim_inr, Sum.elim_inl, Ve]
      rw [Finset.mul_sum, ← Equiv.sum_comp (φ.prodCongr φ)]
      refine Finset.sum_congr rfl fun z _ => ?_
      obtain ⟨a, b⟩ := z
      simp only [Equiv.prodCongr_apply, Prod.map]
      by_cases hab : a = b
      · simp [hab]
      rw [dif_pos (φ.injective.ne hab), dif_pos hab]
      by_cases ha : a = i
      · simp [ha, hcoord, hi]
      by_cases hb : b = i
      · simp [hb, hcoord, hi]
      have hedge : T.edge q.1.1 (φ a) (φ b) (φ.injective.ne hab) = T.edge p.1.1 a b hab := by
        refine (Quot.sound ⟨i, ?_, hq, by simp [hφ]⟩).symm
        simpa [Sym2.mem_iff] using ⟨Ne.symm ha, Ne.symm hb⟩
      have hh : head q.1.1 (φ a) (φ b) ↔ head p.1.1 a b := by
        rw [hq]; exact hglue _ _ _ _ hab ha hb
      simp only [hedge, hh, hcoord]
      rw [hq, hu' _ _ _ ha]
      split <;> ring
    · simp only [Sum.elim_inr, Sum.elim_inl, Vf]
      rw [Finset.mul_sum, ← Equiv.sum_comp φ]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj
        rw [hq, hopp, show T.face ((T.partner (p.1.1, j)).1, (T.partner (p.1.1, j)).2) =
          T.face (p.1.1, j) from (T.face_eq_iff _ _).2 (Or.inr (T.partner_partner _).symm),
          ← hopp]
        have hprod : ∀ (w : Fin 4 → ℝ) (m : Fin 4),
            ∏ l : Fin 3, w (m.succAbove l) = ∏ a ∈ Finset.univ.erase m, w a := by
          intro w m
          rw [← Finset.prod_image (g := m.succAbove) (Fin.succAbove_right_injective.injOn)]
          congr 1
          ext a
          simp
        rw [hprod (fun a => T.coordinate q a * u (T.partner (p.1.1, j)).1 a),
          hprod (fun a => T.coordinate p a * u p.1.1 a),
          show Finset.univ.erase (φ j) = (Finset.univ.erase j).map φ.toEmbedding by
            ext a; simp,
          Finset.prod_map]
        simp only [Equiv.coe_toEmbedding]
        rw [Finset.prod_congr rfl fun a (ha : a ∈ Finset.univ.erase j) =>
            show T.coordinate q (φ a) * u (T.partner (p.1.1, j)).1 (φ a) =
              ((δ (p.1.1, j) : ℤ) : ℝ) * (T.coordinate p a * u p.1.1 a) by
            rw [hcoord, hu' _ _ _ (Finset.ne_of_mem_erase ha)]; ring,
          Finset.prod_mul_distrib, Finset.prod_const]
        have h3 : (Finset.univ.erase j).card = 3 := by simp
        rw [h3]
        rcases Int.units_eq_one_or (δ (p.1.1, j)) with h | h <;> rw [h] <;> split <;> norm_num
      · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
        have hz : φ j ≠ φ i := φ.injective.ne hj
        obtain ⟨l', hl'⟩ := Fin.exists_succAbove_eq hz.symm
        rw [Finset.prod_eq_zero (Finset.mem_univ l') (by rw [hl', hcoord, hi, zero_mul]),
          Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hl, hi, zero_mul])]
        simp
    · simp only [Sum.elim_inr, Vt]
      rw [Finset.prod_eq_zero (Finset.mem_univ (φ i)) (by rw [hcoord, hi]),
        Finset.prod_eq_zero (Finset.mem_univ i) hi]
      simp

end Canon.TetrahedralGluing
