/-
Disc patterns of least weight are reduced.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.DiscClass
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Least

/-!
# Disc patterns of least weight are reduced

Removing a removable pair of neighbours keeps a pattern acyclic. If the pair lies on a boundary
edge the surface may fall apart: the arc joining the pair in its tetrahedron has two sides, and
the two boundary triangles at the edge lie on different sides. Labels of the rim of the smaller
pattern may therefore be changed by a constant on each side so that they extend over the pair, so
the smaller pattern keeps an essential rim, and so does one of its components.

## Main results

* `SmithConjecture.Exchange.exists_isDisc_weight_le`: an acyclic pattern with essential rim has a
  disc among its parts, of less weight unless the pattern is one.
* `SmithConjecture.Exchange.IsDisc.isReduced_of_least`: disc patterns of least weight are reduced.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex
open Canon.TetraComplex.Pattern hiding IsLeast

variable {V : Type*} [LinearOrder V] {K : TetraComplex V}

/-- An edge has at most two boundary triangles. -/
theorem card_boundary_trianglesAt_le (hK : K.IsPseudoManifold) {e : Finset V} (he : e ∈ K.edges)
    [DecidablePred K.IsBoundaryTriangle] :
    ({F ∈ K.trianglesAt e | K.IsBoundaryTriangle F}).card ≤ 2 := by
  classical
  obtain ⟨s₀, hs₀, hes₀, he2⟩ := K.mem_edges.1 he
  let I := {F ∈ K.trianglesAt e | ¬ K.IsBoundaryTriangle F}
  have ht₀ : s₀ ∈ K.tetsAt e := mem_filter.2 ⟨hs₀, hes₀⟩
  have hsub : ∀ F ∈ K.trianglesAt e, K.tetsAt F ⊆ K.tetsAt e := fun F hF t ht =>
    mem_filter.2 ⟨(mem_filter.1 ht).1, (mem_filter.1 hF).2.trans (mem_filter.1 ht).2⟩
  have hcount : 2 * (K.tetsAt e).card =
      ({F ∈ K.trianglesAt e | K.IsBoundaryTriangle F}).card + 2 * I.card := by
    calc 2 * (K.tetsAt e).card
        = ∑ s ∈ K.tetsAt e, ({F ∈ K.trianglesAt e | F ⊆ s}).card := by
          rw [sum_congr rfl fun s hs => sum_trianglesAt_in hs he2]
          simp [mul_comm]
      _ = ∑ F ∈ K.trianglesAt e, (K.tetsAt F).card := by
          simp only [card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun F hF => ?_
          rw [← card_filter]
          exact congrArg Finset.card (Finset.ext fun t => ⟨fun h =>
            mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 h).1).1, (mem_filter.1 h).2⟩,
            fun h => mem_filter.2 ⟨hsub F hF h, (mem_filter.1 h).2⟩⟩)
      _ = _ := by
          rw [← sum_filter_add_sum_filter_not _ K.IsBoundaryTriangle,
            sum_congr rfl fun F hF => ((mem_filter.1 hF).2).2,
            sum_congr (s₁ := I) rfl fun F hF => hK.card_tetsAt_eq
              (mem_filter.1 (mem_filter.1 hF).1).1 (mem_filter.1 hF).2]
          simp [I, mul_comm]
  let ext' : ((K.tetsAt e) → ZMod 2) → Finset V → ZMod 2 := fun d t =>
    if h : t ∈ K.tetsAt e then d ⟨t, h⟩ else 0
  let Φ : ((K.tetsAt e) → ZMod 2) → (I → ZMod 2) × ZMod 2 := fun d =>
    (fun F => ∑ t ∈ K.tetsAt F.1, ext' d t, ext' d s₀)
  have hΦ : Function.Injective Φ := by
    intro d d' h
    have h' := Prod.ext_iff.1 h
    have hconst := hK.star_connected e he (fun t => ext' d t + ext' d' t) fun F hF u hu w hw => by
      rcases eq_or_ne u w with rfl | huw
      · rfl
      have hb : ¬ K.IsBoundaryTriangle F := fun hb => by
        have := card_le_card (show ({u, w} : Finset (Finset V)) ⊆ K.tetsAt F by
          simp [insert_subset_iff, hu, hw])
        rw [card_pair huw, hb.2] at this
        omega
      have hpair : K.tetsAt F = {u, w} := (eq_of_subset_of_card_le
        (by simp [insert_subset_iff, hu, hw])
        ((hK.card_tetsAt_le F (mem_filter.1 hF).1).trans (by rw [card_pair huw]))).symm
      have h1 := congrFun h'.1 (⟨F, mem_filter.2 ⟨hF, hb⟩⟩ : I)
      simp only [Φ, hpair, sum_pair huw] at h1
      have solve : ∀ p q r t : ZMod 2, p + q = r + t → p + r = q + t := by decide
      exact solve _ _ _ _ h1
    funext t
    have h0 := hconst t.1 t.2 s₀ ht₀
    simp only [Φ] at h'
    rw [h'.2, CharTwo.add_self_eq_zero] at h0
    simpa [ext', t.2] using CharTwo.add_eq_zero.1 h0
  have hcard := Fintype.card_le_of_injective Φ hΦ
  simp only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_coe] at hcard
  rw [← pow_succ] at hcard
  have := (Nat.pow_le_pow_iff_right (by norm_num)).1 hcard
  omega

variable {G : Type*} [Group G] {g : V → V → G} {P : K.Pattern}

/-- An acyclic pattern with essential rim has a disc among its parts, lighter unless it is one
itself. -/
theorem exists_isDisc_weight_le (hP : P.IsAcyclic) (hE : IsEssentialRim P g) :
    ∃ Q : K.Pattern, IsDisc g Q ∧ (Q.weight < P.weight ∨ Q = P) := by
  classical
  induction hn : P.weight using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hc : P.IsConnected
    · exact ⟨P, ⟨hc, hP, hE⟩, Or.inr rfl⟩
    have hne : P.pts.Nonempty := by
      obtain ⟨F, x, hi, -⟩ := hE.exists_boundary_incidence
      exact ⟨x, hi.2.1⟩
    simp only [Pattern.IsConnected, hne, true_and, not_forall] at hc
    obtain ⟨f, hf, x, hx, y, hy, hxy⟩ := hc
    let S : ZMod 2 → Finset (Finset V × ℤ) := fun v => {z ∈ P.pts | f z = v}
    have hS : ∀ v, ∀ F z, P.IsIncidence F z → z ∈ S v → P.partner F z ∈ S v := fun v F z hi hz =>
      mem_filter.2 ⟨hi.partner.2.1, (hf F z hi).trans (mem_filter.1 hz).2⟩
    let R : ZMod 2 → K.Pattern := fun v => P.ofClosed (S v) (filter_subset _ _) (hS v)
    obtain ⟨v, hv⟩ : ∃ v, IsEssentialRim (R v) g := by
      by_contra hno
      simp only [IsEssentialRim, not_exists, not_forall, not_not] at hno
      choose l hl using hno
      refine hE (fun z => l (f z) z) fun F z hi hb p q hp hq => ?_
      dsimp only
      rw [hf F z hi]
      exact hl (f z) F z ⟨hi.1, mem_filter.2 ⟨hi.2.1, rfl⟩, hi.2.2⟩ hb p q hp hq
    have hlt : (R v).weight < n := by
      refine hn ▸ card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨filter_subset _ _, fun h => hxy ?_⟩)
      have hS' : S v = P.pts := h
      have hxv : x ∈ S v := by rw [hS']; exact hx
      have hyv : y ∈ S v := by rw [hS']; exact hy
      rw [(mem_filter.1 hxv).2, (mem_filter.1 hyv).2]
    obtain ⟨Q, hQ, hle⟩ := ih _ hlt hP.ofClosed hv rfl
    refine ⟨Q, hQ, Or.inl ?_⟩
    rcases hle with hle | rfl
    · exact hle.trans hlt
    · exact hlt

/-- The two sides of a removable pair: a colouring of the other points, constant along the arcs of
the smaller pattern, separates the arcs at the pair in two different boundary triangles. -/
theorem exists_sides (hK : K.IsPseudoManifold) (hP : P.IsAcyclic) (hc : P.IsConnected)
    {a b : Finset V × ℤ} (h : P.IsAdjacent a b) (hr : P.IsRemovable a b)
    (he : K.IsBoundaryEdge a.1) :
    ∃ σ : Finset V × ℤ → ZMod 2,
      (∀ F x, (deletePair h).IsIncidence F x → σ ((deletePair h).partner F x) = σ x) ∧
      ∀ F F', K.IsBoundaryTriangle F → K.IsBoundaryTriangle F' → a.1 ⊆ F → a.1 ⊆ F' →
        P.partner F a ≠ b → P.partner F' a ≠ b → F ≠ F' →
        σ (P.partner F a) ≠ σ (P.partner F' a) := by
  classical
  obtain ⟨s, hs, γ, hγ, hγs, hγb, hγd⟩ := hr
  obtain ⟨X, hX, hXγ⟩ := exists_region_of_relCycle hK hP hc hγ fun x hx => by
    rw [hγb]
    have hxa : x ≠ a := fun e => hx (e ▸ he)
    have hxb : x ≠ b := fun e => hx (e ▸ h.fst_eq ▸ he)
    simp [hxa, hxb]
  let φ : Finset V → Finset V → Finset V × ℤ → ZMod 2 := fun H t x =>
    X t x + if t = s then γ H x else 0
  -- the jump across a triangle
  have hjump : ∀ {H x t u}, P.IsIncidence H x → t ∈ K.tetsAt H → u ∈ K.tetsAt H → t ≠ u →
      φ H t x = φ H u x ∧ X t x + X u x = γ H x := by
    intro H x t u hi ht hu htu
    have hpair : K.tetsAt H = {t, u} := (eq_of_subset_of_card_le
      (by simp [insert_subset_iff, ht, hu])
      ((hK.card_tetsAt_le H hi.1).trans (by rw [card_pair htu]))).symm
    have hb : ¬ K.IsBoundaryTriangle H := fun hb => by
      have := hb.2
      rw [hpair, card_pair htu] at this
      omega
    have h0 := hXγ H x hi hb
    rw [frontier_apply hi, hpair, sum_pair htu] at h0
    refine ⟨?_, h0⟩
    by_cases hHs : H ⊆ s
    · have hs' : s ∈ K.tetsAt H := mem_filter.2 ⟨(mem_filter.1 hs).1, hHs⟩
      rw [hpair, mem_insert, mem_singleton] at hs'
      simp only [φ, ← h0]
      rcases hs' with rfl | rfl
      · simp only [if_true, if_neg htu.symm, add_zero]
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      · simp only [if_true, if_neg htu, add_zero]
        rw [add_comm (X t x), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · have e : ∀ w ∈ K.tetsAt H, w ≠ s := fun w hw e => hHs (e ▸ (mem_filter.1 hw).2)
      rw [hγs H x hHs] at h0
      simp only [φ, if_neg (e t ht), if_neg (e u hu), add_zero]
      exact CharTwo.add_eq_zero.1 h0
  -- the two triangles of a tetrahedron at a point
  have hin : ∀ {x t}, x ∈ P.pts → t ∈ K.tetsAt x.1 →
      ∑ H ∈ K.trianglesAt x.1 with H ⊆ t, (if t = s then γ H x else 0) =
        if t = s then (Pi.single a 1 + Pi.single b 1 : Finset V × ℤ → ZMod 2) x else 0 := by
    intro x t hx ht
    split_ifs with hts
    · subst hts
      rw [sum_filter_of_ne fun H _ hne => by_contra fun hH => hne (hγs H x hH), ← hγb]
      rfl
    · simp
  have hφH : ∀ {x t H H'}, x ∈ P.pts → x ≠ a → x ≠ b → t ∈ K.tetsAt x.1 → H ∈ K.trianglesAt x.1 →
      H ⊆ t → H' ∈ K.trianglesAt x.1 → H' ⊆ t → φ H t x = φ H' t x := by
    intro x t H H' hx hxa hxb ht hH hHt hH' hH't
    rcases eq_or_ne H H' with rfl | hne
    · rfl
    have h2 := sum_trianglesAt_in ht (P.card_fst hx)
    have hpair : {F ∈ K.trianglesAt x.1 | F ⊆ t} = {H, H'} := (eq_of_subset_of_card_le
      (by simp [insert_subset_iff, hH, hHt, hH', hH't]) (by rw [h2, card_pair hne])).symm
    have h0 := hin hx ht
    rw [hpair, sum_pair hne] at h0
    simp only [φ, add_right_inj]
    simp [hxa, hxb] at h0
    exact CharTwo.add_eq_zero.1 h0
  -- one value at each point off the pair
  have hσ : ∀ x ∈ P.pts, ∃ c : ZMod 2, x ≠ a → x ≠ b → ∀ H ∈ K.trianglesAt x.1,
      ∀ t ∈ K.tetsAt H, φ H t x = c := by
    intro x hx
    by_cases hxab : x = a ∨ x = b
    · exact ⟨0, fun h₁ h₂ => absurd hxab (by tauto)⟩
    rw [not_or] at hxab
    let d : Finset V → ZMod 2 := fun t =>
      if ht : ∃ H ∈ K.trianglesAt x.1, H ⊆ t then φ ht.choose t x else 0
    have hd : ∀ H ∈ K.trianglesAt x.1, ∀ t ∈ K.tetsAt H, φ H t x = d t := by
      intro H hH t ht
      have ht' : ∃ H ∈ K.trianglesAt x.1, H ⊆ t := ⟨H, hH, (mem_filter.1 ht).2⟩
      simp only [d, dif_pos ht']
      exact hφH hx hxab.1 hxab.2 (mem_filter.2 ⟨(mem_filter.1 ht).1,
        (mem_filter.1 hH).2.trans (mem_filter.1 ht).2⟩) hH (mem_filter.1 ht).2
        ht'.choose_spec.1 ht'.choose_spec.2
    obtain ⟨t₀, ht₀, hxt₀, -⟩ := K.mem_edges.1 (P.mem_edges x hx)
    refine ⟨d t₀, fun _ _ H hH t ht => ?_⟩
    rw [hd H hH t ht]
    refine hK.star_connected x.1 (P.mem_edges x hx) d (fun F hF u hu w hw => ?_) t
      (mem_filter.2 ⟨(mem_filter.1 ht).1, (mem_filter.1 hH).2.trans (mem_filter.1 ht).2⟩) t₀
      (mem_filter.2 ⟨ht₀, hxt₀⟩)
    rcases eq_or_ne u w with rfl | huw
    · rfl
    rw [← hd F hF u hu, ← hd F hF w hw]
    exact (hjump (isIncidence_of_mem_trianglesAt hx hF) hu hw huw).1
  choose! σ hσ using hσ
  have hσ' : ∀ {H x t}, P.IsIncidence H x → x ≠ a → x ≠ b → t ∈ K.tetsAt H → φ H t x = σ x :=
    fun {H x t} hi h₁ h₂ ht => hσ x hi.2.1 h₁ h₂ H (mem_filter.2 ⟨hi.1, hi.2.2⟩) t ht
  have hpartner : ∀ {H x t}, P.IsIncidence H x → t ∈ K.tetsAt H →
      φ H t (P.partner H x) = φ H t x := by
    intro H x t hi ht
    simp only [φ, hX.2 t H x (mem_filter.1 ht).1 hi (mem_filter.1 ht).2, hγ.2 H x hi]
  -- the pair has one side in each tetrahedron at its edge
  have hab : ∀ t ∈ K.tetsAt a.1, X t a = X t b := by
    intro t ht
    have hconst := hK.star_connected a.1 (P.mem_edges a h.mem_left) (fun t => X t a + X t b)
      (fun F hF u hu w hw => by
        rcases eq_or_ne u w with rfl | huw
        · rfl
        have h₁ := (hjump (isIncidence_of_mem_trianglesAt h.mem_left hF) hu hw huw).2
        have h₂ := (hjump (isIncidence_of_mem_trianglesAt h.mem_right (h.fst_eq ▸ hF))
          hu hw huw).2
        have solve : ∀ p q r v : ZMod 2, p + r = q + v → p + q = r + v := by decide
        exact solve _ _ _ _ (h₁.trans ((hγd F).trans h₂.symm))) t ht s hs
    refine CharTwo.add_eq_zero.1 (hconst.trans ?_)
    let z : Finset V → Finset V × ℤ → ZMod 2 := fun F x =>
      if P.IsIncidence F x ∧ F ⊆ s then X s x else 0
    have hz : z ∈ P.chains := by
      refine ⟨fun F x hn => if_neg (by tauto), fun F x hi => ?_⟩
      by_cases hFs : F ⊆ s
      · simp [z, hi, hi.partner, hFs, hX.2 s F x (mem_filter.1 hs).1 hi hFs]
      · simp [z, hFs]
    have h0 := sum_mul_boundary_eq_zero hγ hz
    have h1 : ∑ x ∈ P.pts, X s x * boundary (K := K) γ x = 0 := by
      rw [← h0]
      refine sum_congr rfl fun x hx => ?_
      simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk, mul_sum]
      refine sum_congr rfl fun F hF => ?_
      by_cases hFs : F ⊆ s
      · simp [z, isIncidence_of_mem_trianglesAt hx hF, hFs, mul_comm]
      · simp [hγs F x hFs]
    rw [hγb] at h1
    simpa [mul_add, sum_add_distrib, Pi.single_apply, h.mem_left, h.mem_right] using h1
  refine ⟨σ, fun F x hx => ?_, fun F F' hF hF' haF haF' hy hy' hne => ?_⟩
  · obtain ⟨hi, hxa, hxb⟩ := (isIncidence_deletePair h).1 hx
    obtain ⟨hyi, hya, hyb, -, -⟩ := deletePartner_spec h hi hxa hxb
    obtain ⟨t, ht⟩ := tetsAt_nonempty hi.1
    show σ (P.deletePartner a b F x) = σ x
    rw [← hσ' hi hxa hxb ht, ← hσ' hyi hya hyb ht]
    have hXab : ∀ {p}, P.IsIncidence F p → (p = a ∨ p = b) → φ F t a = φ F t b := by
      intro p hp hpab
      have : a.1 ⊆ F := by
        rcases hpab with rfl | rfl
        exacts [hp.2.2, h.fst_eq ▸ hp.2.2]
      simp only [φ, hγd F, hab t (mem_filter.2 ⟨(mem_filter.1 ht).1,
        this.trans (mem_filter.1 ht).2⟩)]
    unfold deletePartner
    split_ifs with h₁ h₂
    · have hb : P.IsIncidence F b := ⟨hi.1, h.mem_right, h.fst_eq ▸ (h₁ ▸ hi.partner).2.2⟩
      rw [hpartner hb ht, ← hXab hb (Or.inr rfl), ← h₁, hpartner hi ht]
    · have ha : P.IsIncidence F a := ⟨hi.1, h.mem_left, h.fst_eq.symm ▸ (h₂ ▸ hi.partner).2.2⟩
      rw [hpartner ha ht, hXab ha (Or.inl rfl), ← h₂, hpartner hi ht]
    · exact hpartner hi ht
  · let B := {H ∈ K.trianglesAt a.1 | K.IsBoundaryTriangle H}
    have hB : B = {F, F'} := (eq_of_subset_of_card_le
      (by simp [B, insert_subset_iff, trianglesAt, hF, hF', hF.1, hF'.1, haF, haF'])
      (by rw [card_pair hne]; exact card_boundary_trianglesAt_le hK (P.mem_edges a h.mem_left))).symm
    have hval : ∀ {H}, K.IsBoundaryTriangle H → a.1 ⊆ H → P.partner H a ≠ b →
        σ (P.partner H a) = ∑ t ∈ K.tetsAt H, φ H t a := by
      intro H hH haH hne
      have hi : P.IsIncidence H a := ⟨hH.1, h.mem_left, haH⟩
      obtain ⟨t, ht⟩ := card_eq_one.1 hH.2
      rw [ht, sum_singleton, ← hσ' hi.partner hi.partner_ne hne (t := t) (by simp [ht]),
        hpartner hi (by simp [ht])]
    -- each tetrahedron but the one of the pair gives nothing, interior triangles give nothing
    have hsum : ∑ H ∈ B, ∑ t ∈ K.tetsAt H, φ H t a = 1 := by
      calc ∑ H ∈ B, ∑ t ∈ K.tetsAt H, φ H t a
          = ∑ H ∈ K.trianglesAt a.1, ∑ t ∈ K.tetsAt H, φ H t a := by
            refine sum_subset (filter_subset _ _) fun H hH hHB => ?_
            have hb : ¬ K.IsBoundaryTriangle H := fun hb => hHB (mem_filter.2 ⟨hH, hb⟩)
            obtain ⟨t, u, htu, hpair⟩ :=
              card_eq_two.1 (hK.card_tetsAt_eq (mem_filter.1 hH).1 hb)
            rw [hpair, sum_pair htu, (hjump (isIncidence_of_mem_trianglesAt h.mem_left hH)
              (t := t) (u := u) (by simp [hpair]) (by simp [hpair]) htu).1]
            exact CharTwo.add_self_eq_zero _
        _ = ∑ t ∈ K.tetsAt a.1, ∑ H ∈ K.trianglesAt a.1 with H ⊆ t, φ H t a := by
            refine sum_comm' fun H t => ?_
            simp only [mem_filter, trianglesAt, tetsAt]
            exact ⟨fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ => ⟨⟨⟨h₁, h₂⟩, h₄⟩, h₃, h₂.trans h₄⟩,
              fun ⟨⟨h₁, h₂⟩, h₃, _⟩ => ⟨h₁, h₃, h₂⟩⟩
        _ = ∑ t ∈ K.tetsAt a.1, if t = s then 1 else 0 := by
            refine sum_congr rfl fun t ht => ?_
            simp only [φ]
            rw [sum_add_distrib, hin h.mem_left ht, sum_const,
              sum_trianglesAt_in ht (P.card_fst h.mem_left), two_nsmul,
              CharTwo.add_self_eq_zero, zero_add]
            simp [h.ne]
        _ = 1 := by simp [hs]
    rw [hB, sum_pair hne, ← hval hF haF hy, ← hval hF' haF' hy'] at hsum
    intro e
    rw [e, CharTwo.add_self_eq_zero] at hsum
    exact zero_ne_one hsum

/-- A disc pattern of least weight is reduced. -/
theorem IsDisc.isReduced_of_least (hK : K.IsPseudoManifold) (hg : IsBoundaryCocycle K g)
    (hP : IsDisc g P) (hmin : ∀ Q : K.Pattern, IsDisc g Q → P.weight ≤ Q.weight) : P.IsReduced := by
  classical
  by_contra hred
  obtain ⟨a, b, h, hr⟩ := exists_isRemovable hred
  have hw := weight_deletePair h
  suffices hE : IsEssentialRim (deletePair h) g by
    obtain ⟨Q, hQ, hle⟩ :=
      exists_isDisc_weight_le (isAcyclic_deletePair hK hP.isAcyclic h hr) hE
    have := hmin Q hQ
    rcases hle with hle | rfl <;> omega
  intro f hf
  have hne : ∀ x : Finset V × ℤ, x ∈ P.pts → x.1.Nonempty := fun x hx =>
    card_pos.1 (by rw [P.card_fst hx]; norm_num)
  have hmem : ∀ {F x m}, P.IsIncidence F x → IsLeast (↑x.1 : Set V) m → m ∈ F :=
    fun hi hm => hi.2.2 hm.1
  have hone : ∀ {F}, K.IsBoundaryTriangle F → ∀ p ∈ F, g p p = 1 := fun hF p hp =>
    mul_left_cancel ((hg _ hF p hp p hp p hp).trans (mul_one _).symm)
  have hinv : ∀ {F}, K.IsBoundaryTriangle F → ∀ p ∈ F, ∀ q ∈ F, g p q * g q p = 1 :=
    fun hF p hp q hq => (hg _ hF p hp q hq p hp).trans (hone hF p hp)
  obtain ⟨v, hv⟩ : ∃ v, IsLeast (↑a.1 : Set V) v := ⟨_, a.1.isLeast_min' (hne a h.mem_left)⟩
  -- the triangles in which the pair imposes a value
  let S := {F ∈ K.trianglesAt a.1 | K.IsBoundaryTriangle F ∧ P.partner F a ≠ b}
  obtain ⟨σ, hσ, hsep⟩ : ∃ σ : Finset V × ℤ → ZMod 2,
      (∀ F x, (deletePair h).IsIncidence F x → σ ((deletePair h).partner F x) = σ x) ∧
      ∀ F ∈ S, ∀ F' ∈ S, σ (P.partner F a) = σ (P.partner F' a) → F = F' := by
    by_cases he : K.IsBoundaryEdge a.1
    · obtain ⟨σ, hσ, hsep⟩ := exists_sides hK hP.isAcyclic hP.isConnected h hr he
      refine ⟨σ, hσ, fun F hF F' hF' e => by_contra fun hne => ?_⟩
      obtain ⟨hF, hFb, hy⟩ := mem_filter.1 hF
      obtain ⟨hF', hFb', hy'⟩ := mem_filter.1 hF'
      exact hsep F F' hFb hFb' (mem_filter.1 hF).2 (mem_filter.1 hF').2 hy hy' hne e
    · exact ⟨0, fun _ _ _ => rfl, fun F hF => absurd ⟨F, (mem_filter.1 hF).1,
        (mem_filter.1 hF).2.1⟩ he⟩
  let val : Finset V → G := fun F =>
    if hy : (P.partner F a).1.Nonempty then f (P.partner F a) * g ((P.partner F a).1.min' hy) v
    else 1
  let k : ZMod 2 → G := fun w =>
    if hw : ∃ F ∈ S, σ (P.partner F a) = w then (val hw.choose)⁻¹ else 1
  -- the labels, changed on each side and extended over the pair
  have hk : ∀ F ∈ S, ∀ m, IsLeast (↑(P.partner F a).1 : Set V) m →
      k (σ (P.partner F a)) * f (P.partner F a) * g m v = 1 := by
    intro F hF m hm
    have hw : ∃ F' ∈ S, σ (P.partner F' a) = σ (P.partner F a) := ⟨F, hF, rfl⟩
    have hch : hw.choose = F := hsep _ hw.choose_spec.1 F hF hw.choose_spec.2
    have hy : (P.partner F a).1.Nonempty := ⟨m, hm.1⟩
    simp only [k, dif_pos hw, hch, val, dif_pos hy,
      ((P.partner F a).1.isLeast_min' hy).unique hm, mul_assoc]
    exact inv_mul_cancel _
  let f' : Finset V × ℤ → G := fun x => if x = a ∨ x = b then 1 else k (σ x) * f x
  refine hP.essential f' ?_
  -- the relation may be read in either direction
  have hflip : ∀ {F p q}, K.IsBoundaryTriangle F → p ∈ F → q ∈ F → ∀ {r r' : G},
      r' = r * g p q → r = r' * g q p := fun {F p q} hF hp hq {r r'} e => by
    rw [e, mul_assoc, hinv hF p hp q hq, mul_one]
  have hpair : ∀ {F x}, P.IsIncidence F x → (x = a ∨ x = b) → K.IsBoundaryTriangle F →
      ∀ p q : V, IsLeast (↑x.1 : Set V) p → IsLeast (↑(P.partner F x).1 : Set V) q →
        f' (P.partner F x) = f' x * g p q := by
    intro F x hi hxab hb p q hp hq
    have hx1 : x.1 = a.1 := by rcases hxab with rfl | rfl; exacts [rfl, h.fst_eq.symm]
    obtain rfl : p = v := by rw [hx1] at hp; exact hp.unique hv
    have hfx : f' x = 1 := if_pos hxab
    rw [hfx, one_mul]
    by_cases hpab : P.partner F x = a ∨ P.partner F x = b
    · have hq1 : (P.partner F x).1 = a.1 := by
        rcases hpab with e | e <;> rw [e]
        exact h.fst_eq.symm
      obtain rfl : q = p := by rw [hq1] at hq; exact hq.unique hv
      rw [show f' (P.partner F x) = 1 from if_pos hpab, hone hb q (hmem hi hp)]
    have haF : a.1 ⊆ F := hx1 ▸ hi.2.2
    have ha : P.IsIncidence F a := ⟨hi.1, h.mem_left, haF⟩
    have hyb : P.partner F a ≠ b := by
      intro e
      rcases hxab with rfl | rfl
      · exact hpab (Or.inr e)
      · exact hpab (Or.inl (by rw [← e, ha.partner_partner]))
    have hS : F ∈ S := mem_filter.2 ⟨mem_filter.2 ⟨hi.1, haF⟩, hb, hyb⟩
    obtain ⟨m, hm⟩ : ∃ m, IsLeast (↑(P.partner F a).1 : Set V) m :=
      ⟨_, (P.partner F a).1.isLeast_min' (hne _ ha.partner.2.1)⟩
    have h1 := hk F hS m hm
    have hmF := hmem ha.partner hm
    have hpF : p ∈ F := hmem hi hp
    have hy0 : k (σ (P.partner F a)) * f (P.partner F a) = g p m := by
      rw [← mul_one (k _ * f _), ← hinv hb m hmF p hpF, ← mul_assoc, h1, one_mul]
    simp only [f', if_neg hpab]
    rcases hxab with rfl | rfl
    · rw [hy0, hq.unique hm]
    · have hy' : (deletePair h).IsIncidence F (P.partner F a) :=
        (isIncidence_deletePair h).2 ⟨ha.partner, ha.partner_ne, hyb⟩
      have hd : (deletePair h).partner F (P.partner F a) = P.partner F x := by
        show P.deletePartner a x F (P.partner F a) = _
        rw [deletePartner, ha.partner_partner, if_pos rfl]
      have h2 := hf F _ hy' hb m q hm (by rw [hd]; exact hq)
      rw [hd] at h2
      rw [h2, ← hd, hσ F _ hy', ← mul_assoc, hy0, hg F hb p hpF m hmF q (hmem hi.partner hq)]
  intro F x hi hb p q hp hq
  by_cases hxab : x = a ∨ x = b
  · exact hpair hi hxab hb p q hp hq
  by_cases hyab : P.partner F x = a ∨ P.partner F x = b
  · have h1 := hpair hi.partner hyab hb q p hq (by rw [hi.partner_partner]; exact hp)
    rw [hi.partner_partner] at h1
    exact hflip hb (hmem hi.partner hq) (hmem hi hp) h1
  rw [not_or] at hxab hyab
  have hx' : (deletePair h).IsIncidence F x := (isIncidence_deletePair h).2 ⟨hi, hxab⟩
  have hd : (deletePair h).partner F x = P.partner F x := by
    show P.deletePartner a b F x = _
    rw [deletePartner, if_neg hyab.1, if_neg hyab.2]
  have h2 := hf F x hx' hb p q hp (by rw [hd]; exact hq)
  rw [hd] at h2
  simp only [f', if_neg (not_or.2 hxab), if_neg (not_or.2 hyab)]
  rw [h2, ← hd, hσ F x hx', mul_assoc]

end SmithConjecture.Exchange

end
