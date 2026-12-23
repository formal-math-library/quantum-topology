import Canon.Bridge.Proofs.Manifold3.Ohtsuki.KillExpansion
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.Purify
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.RingSlide

/-!
# The linking matrix of the meridians becomes the unit matrix

A circle framed `±1` around the meridians of at most two packets, slid over their rings, links
nothing and is a new killed strand of these packets; it changes their linking numbers by its
framing. These changes generate the symmetric matrices.

## Main results

* `Canon.BraidGroup.RingState.exists_add_circle`
* `Canon.BraidGroup.RingState.exists_meridianLinking_eq_one`
-/

noncomputable section

open Finset Matrix MonoidAlgebra

namespace Canon.BraidGroup

variable {n : ℕ}

/-- A circle framed `±1` around any one or two strands of every pure braid: blowing it down twists
them. -/
def HasTwistCircles : Prop :=
  ∀ (n : ℕ) (M : Finset (Fin n)), M.card ≤ 2 → ∀ η : ℤ, η = 1 ∨ η = -1 →
    ∃ E : pureBraidGroup (n + 1),
      (∀ (x : pureBraidGroup n) (φ : Fin n → ℤ), closureClass (x : BraidGroup n) φ =
        closureClass ((E * pureInclusion n x : pureBraidGroup (n + 1)) : BraidGroup (n + 1))
          (Fin.snoc (fun p => φ p + if p ∈ M then η else 0) η)) ∧
      (∀ v, v ∉ M → forgetStrand v.castSucc E = E) ∧
      (∀ p q : Fin n, p ≠ q → crossingCount (E : BraidGroup (n + 1)) id s(p.castSucc, q.castSucc) =
        if p ∈ M ∧ q ∈ M then 2 * η else 0) ∧
      ∀ p : Fin n, crossingCount (E : BraidGroup (n + 1)) id s(Fin.last n, p.castSucc) =
        if p ∈ M then 2 else 0

/-- The counts of the factors add. -/
theorem crossingCount_prod_ofFn {K : ℕ} (c : Fin K → pureBraidGroup n) (z : Sym2 (Fin n)) :
    crossingCount ((List.ofFn c).prod : BraidGroup n) id z =
      ∑ k, crossingCount (c k : BraidGroup n) id z := by
  refine (congrArg Multiplicative.toAdd (map_list_prod (pureCrossingCount id z)
      (List.ofFn c))).trans
    ?_
  rw [List.map_ofFn, List.prod_ofFn, toAdd_prod]
  rfl

/-- Two products that differ in one factor, with the others in a submonoid. -/
theorem exists_prod_ofFn_eq {G : Type*} [Monoid G] {K : ℕ} (H : Submonoid G) (f g : Fin K → G)
    (a : Fin K) (hfg : ∀ k, k ≠ a → f k = g k) (hH : ∀ k, k ≠ a → f k ∈ H) :
    ∃ X ∈ H, ∃ Y ∈ H, (List.ofFn f).prod = X * f a * Y ∧ (List.ofFn g).prod = X * g a * Y := by
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.mem_finRange a)
  have hnd := List.nodup_finRange K
  rw [hl, List.nodup_append] at hnd
  have h₁ : ∀ k ∈ l₁, k ≠ a := fun k hk => hnd.2.2 k hk a List.mem_cons_self
  have h₂ : ∀ k ∈ l₂, k ≠ a := fun k hk e => (List.nodup_cons.1 hnd.2.1).1 (e ▸ hk)
  refine ⟨(l₁.map f).prod, H.list_prod_mem fun x hx => ?_, (l₂.map f).prod,
    H.list_prod_mem fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact hH k (h₁ k hk)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact hH k (h₂ k hk)
  · simp [List.ofFn_eq_map, hl, mul_assoc]
  · rw [List.map_congr_left fun k hk => hfg k (h₁ k hk),
      List.map_congr_left fun k hk => hfg k (h₂ k hk)]
    simp [List.ofFn_eq_map, hl, mul_assoc]

namespace RingState

variable {K : ℕ} (s : RingState K)

/-- States with the classes of all words equal have one value. -/
theorem value_eq_of_forall_word (t : RingState K)
    (h : ∀ U, closureClass (t.word U : BraidGroup t.size) t.φ =
      closureClass (s.word U : BraidGroup s.size) s.φ) :
    t.value = s.value := by
  let c : Fin K → Bool → pureBraidGroup t.size × pureBraidGroup s.size := fun k b => (t.packet k b,
      s.packet k b)
  let f : pureBraidGroup t.size × pureBraidGroup s.size →* pureBraidGroup t.size :=
      MonoidHom.fst _ _
  let g : pureBraidGroup t.size × pureBraidGroup s.size →* pureBraidGroup s.size :=
      MonoidHom.snd _ _
  let e : MonoidAlgebra ℚ (pureBraidGroup t.size × pureBraidGroup s.size) := of ℚ
      (pureBraidGroup t.size × pureBraidGroup s.size) (t.base, s.base) *
    (List.ofFn fun k => of ℚ (pureBraidGroup t.size × pureBraidGroup s.size) (c k true) - of ℚ
        (pureBraidGroup t.size × pureBraidGroup s.size) (c k false)).prod
  have hf : mapDomainAlgHom ℚ ℚ f e = t.element := by
    simp only [e, element, map_mul, mapDomainAlgHom_of, map_list_prod, List.map_ofFn,
      Function.comp_def, map_sub]
    rfl
  have hg : mapDomainAlgHom ℚ ℚ g e = s.element := by
    simp only [e, element, map_mul, mapDomainAlgHom_of, map_list_prod, List.map_ofFn,
      Function.comp_def, map_sub]
    rfl
  rw [value_eq, value_eq, ← hf, ← hg]
  let T := (classMap t.size t.φ).comp ((mapDomainAlgHom ℚ ℚ
      (pureBraidGroup t.size).subtype).toLinearMap.comp (mapDomainAlgHom ℚ ℚ f).toLinearMap) -
    (classMap s.size s.φ).comp ((mapDomainAlgHom ℚ ℚ
      (pureBraidGroup s.size).subtype).toLinearMap.comp (mapDomainAlgHom ℚ ℚ g).toLinearMap)
  refine sub_eq_zero.1 (show T e = 0 from ?_)
  refine (Submodule.span_le (p := (LinearMap.ker T).comap (LinearMap.mulLeft ℚ
    (of ℚ (pureBraidGroup t.size × pureBraidGroup s.size) (t.base, s.base))))).2 ?_
        (prod_sub_mem_span c)
  rintro _ ⟨U, rfl⟩
  show T (of ℚ (pureBraidGroup t.size × pureBraidGroup s.size) (t.base, s.base) * of ℚ
      (pureBraidGroup t.size × pureBraidGroup s.size) (List.ofFn fun k => c k (U k)).prod) = 0
  rw [← map_mul]
  simp only [T, LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    mapDomainAlgHom_of, classMap_of]
  rw [map_mul f, map_mul g, map_list_prod f, map_list_prod g, List.map_ofFn, List.map_ofFn]
  exact sub_eq_zero.2 (h U)

/-- Only its packet moves a ring, with the linking number of the ring. -/
theorem crossingCount_packet_ring (k : Fin K) (b : Bool) {q : Fin s.size} (hq : s.ring k ≠ q) :
    crossingCount (s.packet k b : BraidGroup s.size) id s(s.ring k, q) =
      2 * s.lk (s.ring k) q := by
  rw [← s.crossingCount_eq (fun _ => b) _ _ hq, crossingCount_coe_mul, crossingCount_prod_ofFn,
    crossingCount_eq_zero_of_forgetStrand (s.forget_base k) q, zero_add,
    Finset.sum_eq_single k (fun l _ hl =>
      crossingCount_eq_zero_of_forgetStrand (s.forget_packet k l b hl.symm) q) (by simp)]

/-- The rings are framed `0`. -/
theorem φ_ring (k : Fin K) : s.φ (s.ring k) = 0 := by
  rw [← s.lk_diag, s.lk_ring, if_neg (s.meridian_ne_ring k k).symm]

/-- The linking matrix of the meridians is symmetric. -/
theorem meridianLinking_transpose : s.meridianLinkingᵀ = s.meridianLinking := by
  classical
  have hdot : ∀ k l, s.meridianLinking k l =
      (Pi.single (s.meridian k) 1 - s.comb k) ⬝ᵥ
        (s.lk *ᵥ (Pi.single (s.meridian l) 1 - s.comb l)) := fun k l => by
    rw [sub_dotProduct, single_dotProduct, one_mul, eq_comm]
    refine sub_eq_self.2 (Finset.sum_eq_zero fun p _ => ?_)
    by_cases hp : p ∈ s.circles ∨ p ∈ Set.range s.ring ∨ p ∈ Set.range s.meridian
    · rw [s.comb_eq_zero k p hp, zero_mul]
    · simp only [not_or] at hp
      rw [s.lk_comb l p hp.1 hp.2.1 hp.2.2, mul_zero]
  ext k l
  rw [transpose_apply, hdot, hdot, dotProduct_mulVec, ← mulVec_transpose,
    show s.lkᵀ = s.lk from Matrix.ext fun p q => s.lk_symm q p, dotProduct_comm]

/-- **A circle around meridians.** The linking numbers of at most two meridians all change by a
unit, and the value stays. -/
theorem exists_add_circle (hC : HasTwistCircles) (A : Finset (Fin K)) (hA : A.card ≤ 2) {η : ℤ}
    (hη : η = 1 ∨ η = -1) :
    ∃ t : RingState K, t.value = s.value ∧ t.meridianLinking =
      s.meridianLinking + Matrix.of fun k l => if k ∈ A ∧ l ∈ A then η else 0 := by
  classical
  set M := A.map s.meridian with hM
  obtain ⟨E, hclass, hforget, hcount, hlast⟩ := hC s.size M (by rwa [hM, card_map]) η hη
  have hMA : ∀ k, s.meridian k ∈ M ↔ k ∈ A := fun k => mem_map' _
  have hMr : ∀ k, s.ring k ∉ M := fun k h => by
    obtain ⟨l, -, hl⟩ := mem_map.1 h
    exact s.meridian_ne_ring l k hl
  have hMc : ∀ p ∈ s.circles, p ∉ M := fun p hp h => by
    obtain ⟨l, -, rfl⟩ := mem_map.1 h
    exact s.meridian_notMem l hp
  set j := pureInclusion s.size
  set e := Fin.last s.size with he
  let r : Fin K ↪ Fin (s.size + 1) := s.ring.trans Fin.castSuccEmb
  have hr : ∀ k, r k = (s.ring k).castSucc := fun _ => rfl
  have hre : ∀ k, r k ≠ e := fun k => Fin.castSucc_ne_last _
  choose D hD using fun k => exists_isRingSlide (e := e) (R := r k) (hre k).symm
    ((univ.erase k).map r) (fun h => by
      obtain ⟨l, -, hl⟩ := mem_map.1 h
      exact hre l hl) (by simp)
  let P : Fin K → Bool → pureBraidGroup (s.size + 1) := fun k b =>
    if k ∈ A then D k (j (s.packet k b)) else j (s.packet k b)
  have hj : ∀ x, forgetStrand e (j x) = j x := fun x => by
    rw [he, forgetStrand_last, MonoidHom.comp_apply, deleteLast_pureInclusion]
  have hjS : ∀ k b, ∀ v ∈ (univ.erase k).map r,
      forgetStrand v (j (s.packet k b)) = j (s.packet k b) := fun k b v hv => by
    obtain ⟨l, hl, rfl⟩ := mem_map.1 hv
    rw [hr, forgetStrand_pureInclusion, s.forget_packet l k b (ne_of_mem_erase hl)]
  have hP : ∀ k l b, k ≠ l → forgetStrand (r k) (P l b) = P l b := fun k l b hkl => by
    have hk : r k ∈ (univ.erase l).map r := mem_map_of_mem _ (by simp [hkl])
    simp only [P]
    split_ifs
    · exact (hD l).forget_eq _ (hj _) (hjS l b) _ hk
    · exact hjS l b _ hk
  have hbase : ∀ k, forgetStrand (r k) (E * j s.base) = E * j s.base := fun k => by
    rw [map_mul, hr, hforget _ (hMr k), forgetStrand_pureInclusion, s.forget_base]
  let kill : Fin K → Finset (Fin (s.size + 1)) := fun k =>
    (s.kill k).map Fin.castSuccEmb ∪ if k ∈ A then {e} else ∅
  have hkill : ∀ k, forgetStrands (kill k) (P k true) = forgetStrands (kill k) (P k false) := by
    intro k
    have hmap : ∀ b, forgetStrands ((s.kill k).map Fin.castSuccEmb) (j (s.packet k b)) =
        j (forgetStrands (s.kill k) (s.packet k b)) := fun b => by
      have := forgetStrands_map j Fin.castSuccEmb (Function.Embedding.refl _)
        (fun i x => forgetStrand_pureInclusion i x) (s.kill k) (s.packet k b)
      rwa [map_refl] at this
    by_cases hk : k ∈ A
    · have hsub : {e, r k} ⊆ kill k := by
        intro v hv
        rcases mem_insert.1 hv with rfl | hv
        · simp [kill, hk]
        · rw [mem_singleton.1 hv]
          exact mem_union_left _ (mem_map_of_mem _ (s.ring_mem_kill k))
      have hx : ∀ b, forgetStrands (kill k) (P k b) =
          j (forgetStrands (s.kill k) (s.packet k b)) := fun b => by
        simp only [P, if_pos hk]
        rw [← union_eq_left.2 hsub, forgetStrands_union, MonoidHom.comp_apply,
          (hD k).forgetStrands_eq _ (hj _) (hjS k b), ← MonoidHom.comp_apply,
          ← forgetStrands_union, union_eq_left.2 hsub]
        simp only [kill, if_pos hk]
        rw [forgetStrands_union, MonoidHom.comp_apply, ← insert_empty_eq e,
          forgetStrands_insert (notMem_empty e), forgetStrands_empty, MonoidHom.comp_id, hj, hmap]
      rw [hx, hx, s.forget_kill]
    · simp [kill, P, hk, hmap, s.forget_kill]
  -- the linking numbers
  let lk : Matrix (Fin (s.size + 1)) (Fin (s.size + 1)) ℤ := Matrix.of (Fin.snoc
    (fun p => (Fin.snoc (fun q => s.lk p q + if p ∈ M ∧ q ∈ M then η else 0) 0 :
      Fin (s.size + 1) → ℤ)) (Fin.snoc 0 η))
  let φ : Fin (s.size + 1) → ℤ := Fin.snoc (fun p => s.φ p + if p ∈ M then η else 0) η
  have hinner : ∀ k b (p q : Fin s.size), p ≠ q →
      crossingCount (P k b : BraidGroup (s.size + 1)) id s(p.castSucc, q.castSucc) =
        crossingCount (s.packet k b : BraidGroup s.size) id s(p, q) := by
    intro k b p q hpq
    simp only [P]
    split_ifs
    · rw [(hD k).slideCounts _ (hj _) (hjS k b) _ _ (by simpa using hpq),
        if_neg (fun h => by
          rcases Sym2.eq_iff.1 h with ⟨h', -⟩ | ⟨-, h'⟩ <;> exact Fin.castSucc_ne_last _ h'),
        Function.update_of_ne (Fin.castSucc_ne_last p),
        Function.update_of_ne (Fin.castSucc_ne_last q), id, id, coe_pureInclusion,
        crossingCount_inclusion_castSucc]
    · rw [coe_pureInclusion, crossingCount_inclusion_castSucc]
  have houter : ∀ k b (q : Fin s.size),
      crossingCount (P k b : BraidGroup (s.size + 1)) id s(e, q.castSucc) =
        if k ∈ A ∧ q = s.meridian k then -2 else 0 := by
    intro k b q
    simp only [P]
    by_cases hk : k ∈ A
    · rw [if_pos hk, (hD k).slideCounts _ (hj _) (hjS k b) _ _ (Fin.castSucc_ne_last q).symm,
        Function.update_self, Function.update_of_ne (Fin.castSucc_ne_last q), id]
      rcases eq_or_ne q (s.ring k) with rfl | hq
      · rw [if_pos (by rw [hr]), if_neg fun h => s.meridian_ne_ring k k h.2.symm]
      rw [if_neg (fun h => by
          rcases Sym2.eq_iff.1 h with ⟨-, h'⟩ | ⟨h', -⟩
          · exact hq (Fin.castSucc_injective _ h')
          · exact hre k h'.symm),
        hr, coe_pureInclusion, crossingCount_inclusion_castSucc,
        s.crossingCount_packet_ring k b hq.symm, s.lk_ring]
      by_cases hm : q = s.meridian k <;> simp [hm, hk]
    · rw [if_neg hk, crossingCount_eq_zero_of_forgetStrand (hj _) q.castSucc,
        if_neg fun h => hk h.1]
  have hcounts : ∀ U : Fin K → Bool, ∀ p q, p ≠ q →
      crossingCount ((E * j s.base * (List.ofFn fun k => P k (U k)).prod :
        pureBraidGroup (s.size + 1)) : BraidGroup (s.size + 1)) id s(p, q) = 2 * lk p q := by
    intro U p q hpq
    rw [crossingCount_coe_mul, crossingCount_coe_mul, crossingCount_prod_ofFn]
    have hlastq : ∀ q : Fin s.size,
        crossingCount (E : BraidGroup (s.size + 1)) id s(e, q.castSucc) +
          crossingCount (j s.base : BraidGroup (s.size + 1)) id s(e, q.castSucc) +
          ∑ k, crossingCount (P k (U k) : BraidGroup (s.size + 1)) id s(e, q.castSucc) = 0 := by
      intro q
      simp only [houter, hlast]
      rw [crossingCount_eq_zero_of_forgetStrand (hj _) q.castSucc]
      by_cases hq : q ∈ M
      · obtain ⟨a, ha, rfl⟩ := mem_map.1 hq
        rw [if_pos hq, Finset.sum_eq_single a (fun k _ hk => if_neg fun h =>
          hk (s.meridian.injective h.2).symm) (by simp), if_pos ⟨ha, rfl⟩]
        norm_num
      · rw [if_neg hq, Finset.sum_eq_zero fun k _ => if_neg fun h : k ∈ A ∧ q = s.meridian k =>
          hq (h.2 ▸ (hMA k).2 h.1)]
        norm_num
    induction p using Fin.lastCases with
    | last =>
      induction q using Fin.lastCases with
      | last => exact absurd rfl hpq
      | cast q => simpa [lk, he] using hlastq q
    | cast p =>
      induction q using Fin.lastCases with
      | last => rw [Sym2.eq_swap]; simpa [lk, he] using hlastq p
      | cast q =>
        have hpq' : p ≠ q := fun h => hpq (congrArg _ h)
        have h := s.crossingCount_eq U p q hpq'
        rw [crossingCount_coe_mul, crossingCount_prod_ofFn] at h
        simp only [hcount p q hpq', hinner _ _ p q hpq', coe_pureInclusion,
          crossingCount_inclusion_castSucc, j, lk, Matrix.of_apply, Fin.snoc_castSucc]
        split_ifs <;> linarith
  let t : RingState K :=
    { size := s.size + 1
      φ := φ
      base := E * j s.base
      packet := P
      ring := r
      meridian := s.meridian.trans Fin.castSuccEmb
      circles := insert e (s.circles.map Fin.castSuccEmb)
      kill := kill
      lk := lk
      comb := fun k => Fin.snoc (s.comb k) 0
      meridian_ne_ring := fun k l h => s.meridian_ne_ring k l (Fin.castSucc_injective _ h)
      ring_notMem := fun k h => by simp [hr, he, s.ring_notMem k] at h
      meridian_notMem := fun k h => by simp [he, s.meridian_notMem k] at h
      forget_base := hbase
      forget_packet := hP
      ring_mem_kill := fun k => mem_union_left _ (mem_map_of_mem _ (s.ring_mem_kill k))
      kill_subset := fun k p hp => by
        rcases mem_union.1 hp with hp | hp
        · obtain ⟨p, hp', rfl⟩ := mem_map.1 hp
          rcases mem_insert.1 (s.kill_subset k hp') with rfl | hc
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_map_of_mem _ hc))
        · split_ifs at hp
          · rw [mem_singleton.1 hp]
            exact mem_insert_of_mem (mem_insert_self _ _)
          · exact absurd hp (notMem_empty _)
      card_kill_le := fun p => by
        induction p using Fin.lastCases with
        | last =>
          refine le_trans (le_of_eq (congrArg card (ext fun k => ?_))) hA
          simp [kill, ← he]
          split_ifs <;> simp_all
        | cast p =>
          refine le_trans (le_of_eq (congrArg card (ext fun k => ?_))) (s.card_kill_le p)
          simp [kill]
          split_ifs <;> simp [he]
      forget_kill := hkill
      crossingCount_eq := hcounts
      lk_diag := fun p => by
        induction p using Fin.lastCases with
        | last => simp [lk, φ]
        | cast p => simp [lk, φ, s.lk_diag]
      lk_ring := fun k p => by
        induction p using Fin.lastCases with
        | last => simp [lk, hr, (Fin.castSucc_ne_last _).symm]
        | cast p => simp [lk, hr, s.lk_ring, hMr k]
      lk_circle := fun c hc p hp => by
        rcases mem_insert.1 hc with rfl | hc
        · induction p using Fin.lastCases with
          | last => exact absurd rfl hp
          | cast p => simp [lk, he]
        · obtain ⟨c, hc', rfl⟩ := mem_map.1 hc
          induction p using Fin.lastCases with
          | last => simp [lk]
          | cast p =>
            simp [lk, hMc c hc', s.lk_circle c hc' p fun h => hp (congrArg _ h)]
      φ_circle := fun c hc => by
        rcases mem_insert.1 hc with rfl | hc
        · simpa [φ, he] using hη
        · obtain ⟨c, hc', rfl⟩ := mem_map.1 hc
          simpa [φ, hMc c hc'] using s.φ_circle c hc'
      comb_eq_zero := fun k p hp => by
        induction p using Fin.lastCases with
        | last => simp
        | cast p =>
          rw [Fin.snoc_castSucc]
          refine s.comb_eq_zero k p ?_
          simpa [r, he] using hp
      lk_comb := fun k p h₁ h₂ h₃ => by
        induction p using Fin.lastCases with
        | last => exact absurd (mem_insert_self _ _) h₁
        | cast p =>
          have hp : p ∉ M := fun h => by
            obtain ⟨l, -, rfl⟩ := mem_map.1 h
            exact h₃ ⟨l, rfl⟩
          have h := s.lk_comb k p (fun h => h₁ (mem_insert_of_mem (mem_map_of_mem _ h)))
            (fun ⟨l, hl⟩ => h₂ ⟨l, congrArg Fin.castSucc hl⟩)
            (fun ⟨l, hl⟩ => h₃ ⟨l, congrArg Fin.castSucc hl⟩)
          simp only [mulVec, dotProduct, Fin.sum_univ_castSucc] at h ⊢
          simpa [lk, hp, Pi.single_apply] using h }
  refine ⟨t, s.value_eq_of_forall_word t fun U => ?_, ?_⟩
  · -- blowing up and sliding
    let W : Finset (Fin K) → pureBraidGroup (s.size + 1) := fun B => E * j s.base *
      (List.ofFn fun k => if k ∈ B then D k (j (s.packet k (U k))) else j (s.packet k (U k))).prod
    suffices h : ∀ B, closureClass (W B : BraidGroup (s.size + 1)) φ =
        closureClass (s.word U : BraidGroup s.size) s.φ from h A
    intro B
    induction B using Finset.induction_on with
    | empty =>
      rw [hclass (s.word U) s.φ]
      simp [W, word, map_mul, map_list_prod, Function.comp_def, j, φ, mul_assoc]
    | @insert a B ha ih =>
      rw [← ih]
      obtain ⟨X, hX, Y, hY, h₁, h₂⟩ := exists_prod_ofFn_eq
        (MonoidHom.eqLocus (forgetStrand (r a)) (MonoidHom.id _)).toSubmonoid
        (fun k => if k ∈ insert a B then D k (j (s.packet k (U k))) else j (s.packet k (U k)))
        (fun k => if k ∈ B then D k (j (s.packet k (U k))) else j (s.packet k (U k))) a
        (fun k hk => by simp [hk]) (fun k hk => by
          have hm : r a ∈ (univ.erase k).map r := mem_map_of_mem _ (by simp [Ne.symm hk])
          show forgetStrand (r a) _ = _
          split_ifs
          · exact (hD k).forget_eq _ (hj _) (hjS k _) _ hm
          · exact hjS k _ _ hm)
      change forgetStrand (r a) X = X at hX
      change forgetStrand (r a) Y = Y at hY
      simp only [if_pos (mem_insert_self a B), if_neg ha] at h₁ h₂
      simp only [W]
      rw [h₁, h₂]
      set F := E * j s.base * X with hF
      have hrot : ∀ z : pureBraidGroup (s.size + 1),
          closureClass ((E * j s.base * (X * z * Y) : pureBraidGroup _) : BraidGroup _) φ =
            closureClass ((Y * F * z : pureBraidGroup _) : BraidGroup _) φ := fun z => by
        have hY1 : toPerm ((Y⁻¹ : pureBraidGroup (s.size + 1)) : BraidGroup (s.size + 1)) = 1 :=
          (Y⁻¹).2
        have h := closureClass_conj ((E * j s.base * (X * z * Y) : pureBraidGroup _) :
          BraidGroup _) ((Y⁻¹ : pureBraidGroup _) : BraidGroup _) φ
        rw [hY1, Equiv.Perm.coe_one, Function.comp_id] at h
        rw [← h]
        simp only [hF, Subgroup.coe_mul, InvMemClass.coe_inv]
        congr 1
        group
      rw [hrot, hrot]
      refine ((hD a).closureClass_eq _ (hj _) (hjS a _) (Y * F) φ ?_ ?_).symm
      · simp [φ, hr, hMr a, s.φ_ring]
      · rw [hF, map_mul, map_mul, hY, hX, hbase a]
  · ext k l
    simp only [meridianLinking, t, Matrix.of_apply, Matrix.add_apply,
        Function.Embedding.trans_apply,
      mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.coe_castSuccEmb]
    simp only [lk, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, Pi.sub_apply, zero_mul,
        add_zero,
      (Fin.castSucc_ne_last _).symm, Pi.single_apply, Fin.castSucc_inj, add_mul,
      Finset.sum_add_distrib]
    refine congrArg _ ?_
    by_cases hk : k ∈ A
    · simp only [hMA, hk, true_and]
      rw [Finset.sum_eq_single (s.meridian l) (fun q _ hq => ?_) (by simp)]
      · simp [hMA, s.comb_eq_zero l _ (.inr (.inr ⟨l, rfl⟩))]
      by_cases hqM : q ∈ M
      · obtain ⟨a, -, rfl⟩ := mem_map.1 hqM
        simp [hq, s.comb_eq_zero l _ (.inr (.inr ⟨a, rfl⟩))]
      · simp [hqM]
    · simp [hMA, hk]

/-- **Diagonalising.** The value of every state is that of one whose meridians have the unit
matrix. -/
theorem exists_meridianLinking_eq_one (hC : HasTwistCircles) :
    ∃ t : RingState K, t.meridianLinking = 1 ∧ t.value = s.value := by
  classical
  let H : AddSubmonoid (Matrix (Fin K) (Fin K) ℤ) :=
    { carrier := {Δ | ∀ s : RingState K, ∃ t : RingState K,
        t.value = s.value ∧ t.meridianLinking = s.meridianLinking + Δ}
      zero_mem' := fun s => ⟨s, rfl, (add_zero _).symm⟩
      add_mem' := fun {a b} ha hb s => by
        obtain ⟨t, ht, ht'⟩ := ha s
        obtain ⟨u, hu, hu'⟩ := hb t
        exact ⟨u, hu.trans ht, by rw [hu', ht', add_assoc]⟩ }
  have hgen : ∀ (A : Finset (Fin K)), A.card ≤ 2 → ∀ z : ℤ,
      z • (Matrix.of fun k l => if k ∈ A ∧ l ∈ A then (1 : ℤ) else 0) ∈ H := by
    intro A hA z
    set B := Matrix.of fun k l => if k ∈ A ∧ l ∈ A then (1 : ℤ) else 0 with hB
    have hunit : ∀ η : ℤ, η = 1 ∨ η = -1 → η • B ∈ H := fun η hη s => by
      obtain ⟨t, h, h'⟩ := s.exists_add_circle hC A hA hη
      refine ⟨t, h, h'.trans (congrArg _ ?_)⟩
      ext k l
      simp [B]
    rcases Int.natAbs_eq z with h | h <;> rw [h]
    · simpa [natCast_zsmul] using H.nsmul_mem (hunit 1 (.inl rfl)) z.natAbs
    · simpa [natCast_zsmul, neg_zsmul] using H.nsmul_mem (hunit (-1) (.inr rfl)) z.natAbs
  have hone : ∀ a z, Matrix.single a a z ∈ H := fun a z => by
    convert hgen {a} (by simp) z using 1
    ext k l
    simp [Matrix.single_apply, eq_comm]
  have hpair : ∀ a b, a ≠ b → ∀ z, Matrix.single a b z + Matrix.single b a z ∈ H := by
    intro a b hab z
    convert add_mem (hgen {a, b} (card_pair hab).le z) (add_mem (hone a (-z)) (hone b (-z)))
      using 1
    ext k l
    by_cases h₁ : k = a <;> by_cases h₂ : k = b <;> by_cases h₃ : l = a <;>
      by_cases h₄ : l = b <;> simp_all [Matrix.single_apply, eq_comm]
  set Δ := 1 - s.meridianLinking with hΔdef
  have hΔ : ∀ k l, Δ k l = Δ l k := fun k l => by
    have h := congrFun₂ s.meridianLinking_transpose l k
    rw [transpose_apply] at h
    simp [Δ, h, one_apply, eq_comm]
  have hsum : Δ = ∑ a, ∑ b, if a < b then Matrix.single a b (Δ a b) + Matrix.single b a (Δ a b)
      else if a = b then Matrix.single a a (Δ a a) else 0 := by
    ext k l
    simp only [Matrix.sum_apply, apply_ite (fun M : Matrix (Fin K) (Fin K) ℤ => M k l),
      Matrix.add_apply, Matrix.zero_apply, Matrix.single_apply]
    clear hgen hone hpair hC H
    rcases lt_trichotomy k l with h | rfl | h
    · rw [Finset.sum_eq_single k (fun a _ ha => Finset.sum_eq_zero fun b _ => by
          split_ifs <;> grind) (by simp),
        Finset.sum_eq_single l (fun b _ hb => by split_ifs <;> grind) (by simp)]
      simp [h, h.ne, h.ne']
    · rw [Finset.sum_eq_single k (fun a _ ha => Finset.sum_eq_zero fun b _ => by
          split_ifs <;> grind) (by simp),
        Finset.sum_eq_single k (fun b _ hb => by split_ifs <;> grind) (by simp)]
      simp
    · rw [Finset.sum_eq_single l (fun a _ ha => Finset.sum_eq_zero fun b _ => by
          split_ifs <;> grind) (by simp),
        Finset.sum_eq_single k (fun b _ hb => by split_ifs <;> grind) (by simp)]
      simp [h, h.ne, h.ne', hΔ k l]
  have hmem : Δ ∈ H := hsum ▸ sum_mem fun a _ => sum_mem fun b _ => by
    split_ifs with hab hab'
    · exact hpair a b hab.ne _
    · exact hone a _
    · exact zero_mem _
  obtain ⟨t, h, h'⟩ := hmem s
  exact ⟨t, h'.trans (add_sub_cancel _ _), h⟩

end RingState

end Canon.BraidGroup

end
