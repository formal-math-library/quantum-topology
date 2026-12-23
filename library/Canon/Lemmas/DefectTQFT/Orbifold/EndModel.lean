import Canon.Lemmas.DefectTQFT.Bord.Gluing
import Canon.Lemmas.DefectTQFT.Orbifold.BoundaryLink
import Canon.Lemmas.DefectTQFT.Orbifold.ConeShape
import Canon.Lemmas.DefectTQFT.Orbifold.LinkModel

/-!
# The decorated dual at the boundary

At the barycentre of a boundary simplex of an oriented filling the decorated dual is the model
of a decorated end on the dual of the boundary, relative to that dual.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

## Main results

* `DefectTQFT.exists_isOrientation_link`: the orientation of a link, with its boundary values.
* `DefectTQFT.OrbifoldLabels.equivalentRel_natDual_end`: the model of the end.
-/

noncomputable section

open Finset Pachner

namespace DefectTQFT

universe u

/-- Around the simplex listed as `w` an orientation descends to one of the link, and so do the
boundary values. -/
theorem exists_isOrientation_link : ∀ (w : List ℕ) {N d : ℕ} {B B₁ K : Set (Finset ℕ)}
    {σ : Finset ℕ → ℤˣ} {ω : (Fin (N + 1) → ℕ) → ℤ} {τ : List ℕ → ℤˣ}, w.Nodup →
    N = w.length + d → IsOrientation N B K ω →
    (∀ g, Function.Injective g → univ.image g ∈ K →
      ((natSign σ (List.ofFn g) : ℤˣ) : ℤ) = ω g) →
    (∀ f : Fin N → ℕ, Function.Injective f → univ.image f ∈ B₁ → w.toFinset ⊆ univ.image f →
      ∑ᶠ y, ω (Fin.cons y f) = (τ (List.ofFn f) : ℤ)) →
    ∃ ω' : (Fin (d + 1) → ℕ) → ℤ,
      IsOrientation d (Pachner.link B w.toFinset) (Pachner.link K w.toFinset) ω' ∧
      (∀ g, Function.Injective g → univ.image g ∈ Pachner.link K w.toFinset →
        ((natSign (fun F => natSign σ (w ++ F.sort (· ≤ ·))) (List.ofFn g) : ℤˣ) : ℤ) = ω' g) ∧
      ∀ f : Fin d → ℕ, Function.Injective f → univ.image f ∈ Pachner.link B₁ w.toFinset →
        ∑ᶠ y, ω' (Fin.cons y f) = (((-1) ^ w.length * τ (w ++ List.ofFn f) : ℤˣ) : ℤ)
  | [], N, d, B, B₁, K, σ, ω, τ, _, hN, h, hσ, hsum => by
    simp only [List.length_nil, zero_add] at hN
    subst hN
    have hl : ∀ X : Set (Finset ℕ), Pachner.link X ([] : List ℕ).toFinset = X := fun X => by
      ext t; simp [mem_link]
    have he : ∀ F : Finset ℕ, natSign σ ([] ++ F.sort (· ≤ ·)) = σ F := fun F => by
      rw [List.nil_append, natSign, sort_toFinset,
        inversions_eq_zero (Finset.pairwise_sort _ _), pow_zero, mul_one]
    refine ⟨ω, ?_, fun g hg hm => ?_, fun f hf hm => ?_⟩
    · rw [hl, hl]; exact h
    · simp only [he]
      exact hσ g hg (by rwa [hl] at hm)
    · rw [hsum f hf (by rwa [hl] at hm) (by simp)]
      simp
  | a :: w, N, d, B, B₁, K, σ, ω, τ, hw, hN, h, hσ, hsum => by
    obtain ⟨ha, hw'⟩ := List.nodup_cons.1 hw
    rw [List.length_cons, Nat.add_right_comm] at hN
    subst hN
    have himg : ∀ {m : ℕ} (f : Fin m → ℕ),
        univ.image (Fin.cons a f : Fin (m + 1) → ℕ) = insert a (univ.image f) := fun f => by
      ext z; simp [Fin.exists_fin_succ, eq_comm]
    have hswap : ∀ (y : ℕ) (f : Fin (w.length + d) → ℕ),
        ω (Fin.cons a (Fin.cons y f)) = -ω (Fin.cons y (Fin.cons a f)) := fun y f => by
      have := h.alternating (Fin.cons y (Fin.cons a f)) (Equiv.swap 0 1)
      rw [Equiv.Perm.sign_swap (by simp)] at this
      have e : (Fin.cons y (Fin.cons a f) : Fin (w.length + d + 1 + 1) → ℕ) ∘ Equiv.swap 0 1 =
          Fin.cons a (Fin.cons y f) := by
        funext i
        induction i using Fin.cases with
        | zero => simp
        | succ i =>
          induction i using Fin.cases with
          | zero => simp
          | succ j =>
            rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
              (by simp [Fin.ext_iff])]
            rfl
      rw [e] at this
      simpa using this
    have hcons : ∀ (g : Fin (w.length + d + 1) → ℕ), Function.Injective g →
        univ.image g ∈ Pachner.link K {a} →
        Function.Injective (Fin.cons a g : Fin (w.length + d + 1 + 1) → ℕ) ∧
          univ.image (Fin.cons a g : Fin (w.length + d + 1 + 1) → ℕ) ∈ K := fun g hg hm => by
      refine ⟨Fin.cons_injective_iff.2 ⟨fun hr => disjoint_singleton_left.1 hm.1 ?_, hg⟩, ?_⟩
      · obtain ⟨i, hi⟩ := hr
        exact hi ▸ mem_image_of_mem g (mem_univ i)
      · rw [himg, insert_eq]; exact hm.2
    set σa : Finset ℕ → ℤˣ := fun F => natSign σ (a :: F.sort (· ≤ ·)) with hσadef
    have hor : IsOrientation (w.length + d) (Pachner.link B {a}) (Pachner.link K {a})
        (fun g => ω (Fin.cons a g)) := by
      refine ⟨fun g hg => ?_, h.finite.preimage
        (Fin.cons_right_injective (α := fun _ => ℕ) a).injOn, fun g hg hm =>
        h.natAbs_eq _ (hcons g hg hm).1 (hcons g hg hm).2, fun g τ' => ?_, fun f hf => ?_⟩
      · obtain ⟨hi, hm⟩ := h.mem_of_ne_zero _ hg
        obtain ⟨hr, hi'⟩ := Fin.cons_injective_iff.1 hi
        rw [himg, insert_eq] at hm
        exact ⟨hi', disjoint_singleton_left.2 (by simpa [mem_image, eq_comm] using hr), hm⟩
      · have := h.alternating (Fin.cons a g) (Equiv.Perm.decomposeFin.symm (0, τ'))
        rw [Equiv.Perm.decomposeFin.symm_sign, if_pos rfl, one_mul] at this
        rw [← this]
        congr 1
        funext i
        induction i using Fin.cases with
        | zero => simp [Equiv.Perm.decomposeFin_symm_apply_zero]
        | succ i => simp [Equiv.Perm.decomposeFin_symm_apply_succ]
      · simp only [hswap, finsum_neg_distrib]
        by_cases hd : a ∈ univ.image f
        · rw [finsum_eq_zero_of_forall_eq_zero fun y => ?_, neg_zero]
          by_contra h0
          obtain ⟨-, hi⟩ := Fin.cons_injective_iff.1 (h.mem_of_ne_zero _ h0).1
          obtain ⟨hr, -⟩ := Fin.cons_injective_iff.1 hi
          obtain ⟨i, -, hi'⟩ := mem_image.1 hd
          exact hr ⟨i, hi'⟩
        · rw [h.boundary _ fun hm => hf ⟨disjoint_singleton_left.2 hd, by
            rwa [← insert_eq, ← himg]⟩, neg_zero]
    have hσa : ∀ g, Function.Injective g → univ.image g ∈ Pachner.link K {a} →
        ((natSign σa (List.ofFn g) : ℤˣ) : ℤ) = ω (Fin.cons a g) := fun g hg hm => by
      rw [hσadef, natSign_cons_shift σ (List.nodup_ofFn.2 hg),
        ← hσ _ (hcons g hg hm).1 (hcons g hg hm).2, List.ofFn_cons]
    have hsum' : ∀ f : Fin (w.length + d) → ℕ, Function.Injective f →
        univ.image f ∈ Pachner.link B₁ {a} → w.toFinset ⊆ univ.image f →
        ∑ᶠ y, ω (Fin.cons a (Fin.cons y f)) = ((-τ (a :: List.ofFn f) : ℤˣ) : ℤ) := by
      intro f hf hm hwf
      have hinj : Function.Injective (Fin.cons a f : Fin (w.length + d + 1) → ℕ) :=
        Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ =>
          disjoint_singleton_left.1 hm.1 (hi ▸ mem_image_of_mem f (mem_univ i)), hf⟩
      simp only [hswap, finsum_neg_distrib]
      rw [hsum _ hinj (by rw [himg, insert_eq]; exact hm.2) (by
        rw [List.toFinset_cons, himg]; exact insert_subset_insert a hwf), List.ofFn_cons,
        Units.val_neg]
    obtain ⟨ω', h', hσ', hs'⟩ := exists_isOrientation_link w (B₁ := Pachner.link B₁ {a})
      (τ := fun l => -τ (a :: l)) hw' rfl hor hσa hsum'
    have hd : Disjoint ({a} : Finset ℕ) w.toFinset := by simpa using ha
    rw [link_link K hd, link_link B hd, ← insert_eq] at h'
    rw [link_link K hd, ← insert_eq] at hσ'
    rw [link_link B₁ hd, ← insert_eq] at hs'
    rw [List.toFinset_cons]
    refine ⟨ω', h', fun g hg hm => ?_, fun f hf hm => ?_⟩
    · rw [← hσ' g hg hm]
      refine congrArg Units.val ?_
      change natSign σ (a :: (w ++ (List.ofFn g).toFinset.sort (· ≤ ·))) * _ =
        natSign σa (w ++ (List.ofFn g).toFinset.sort (· ≤ ·)) * _
      rw [toFinset_ofFn, hσadef, natSign_cons_shift σ (List.nodup_append'.2 ⟨hw', sort_nodup _ _,
        fun z h1 h2 => disjoint_left.1 hm.1 (by simp [h1]) ((mem_sort _).1 h2)⟩)]
    · rw [hs' f hf hm]
      simp only [List.length_cons, List.cons_append, pow_succ, mul_neg, mul_one, neg_mul]

namespace OrbifoldLabels

variable {n : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D)

open StratifiedComplex

/-- At the barycentre of a boundary simplex of an oriented filling the dual is the model of an
end on the dual of the boundary, relative to it. The sign `κ` compares the boundary values of
the orientation with the signs of the end. -/
theorem equivalentRel_natDual_end {B B₁ K : Set (Finset ℕ)} (hK : IsFilling n B K)
    (hB₁ : IsFiniteComplex B₁) (hsub : B₁ ⊆ B) {σ σB : Finset ℕ → ℤˣ}
    {ω : (Fin (n + 1) → ℕ) → ℤ} (hω : IsOrientation n B K ω)
    (hσ : ∀ g, Function.Injective g → univ.image g ∈ K →
      ((natSign σ (List.ofFn g) : ℤˣ) : ℤ) = ω g) (κ : ℤˣ) {t : Finset ℕ} (ht : t ∈ B₁)
    (hne : t.Nonempty) (hlink : Pachner.link B₁ t = Pachner.link B t)
    (hsum : ∀ f : Fin n → ℕ, Function.Injective f → univ.image f ∈ B₁ → t ⊆ univ.image f →
      ∑ᶠ y, ω (Fin.cons y f) = ((κ * natSign σB (List.ofFn f) : ℤˣ) : ℤ)) :
    StratifiedComplex.EquivalentRel
      ((A.natDual 1 B₁ hB₁ (natSign σB)).link (Finset.equivBitIndices.symm t)).faces
      ((A.natDual 0 K hK.isFiniteComplex (natSign σ)).link (Finset.equivBitIndices.symm t), id)
      ((A.natDual 1 B₁ hB₁ (natSign σB)).endCone (Finset.equivBitIndices.symm t) κ, (· + 1)) := by
  classical
  have htB : t ∈ B := hsub ht
  obtain ⟨htn, hLB⟩ := hK.isSphere_link_bound t htB hne
  obtain ⟨d₀, hd₀, hch⟩ := hK.coneable_link t htB hne
  obtain ⟨a, ha, hmoves⟩ := exists_reflTransGen_boundedMove_coneOn hLB hd₀ hch
  rw [← hlink] at hLB ha hmoves
  set LB := Pachner.link B₁ t with hLBdef
  set d := n - t.card with hd
  set v := Finset.equivBitIndices.symm t with hv
  -- the orientation of the link
  obtain ⟨ω', hω', hσ', hs'⟩ := exists_isOrientation_link (t.sort (· ≤ ·)) (d := d) (B₁ := B₁)
    (τ := fun l => κ * natSign σB l) (sort_nodup _ _) (by rw [length_sort]; omega) hω hσ
    (fun f hf hm hs => hsum f hf hm (by rwa [sort_toFinset] at hs))
  rw [sort_toFinset, ← hlink] at hω'
  rw [sort_toFinset] at hσ' hs'
  simp only [length_sort] at hs'
  set κ₀ : ℤˣ := (-1) ^ (t.card * (n + 1 + t.card)) with hκ₀
  have hplain : ∀ F, plainSign n 0 σ t F = κ₀ * natSign σ (t.sort (· ≤ ·) ++ F.sort (· ≤ ·)) :=
    fun F => by rw [plainSign, hκ₀, zero_mul, pow_zero, one_mul, add_zero]
  have hω₁ : IsOrientation d LB (Pachner.link K t) (fun g => (κ₀ : ℤ) * ω' g) :=
    ⟨fun g hg => hω'.mem_of_ne_zero g (right_ne_zero_of_mul hg),
      hω'.finite.subset fun g hg => right_ne_zero_of_mul hg,
      fun g hg hm => by rw [Int.natAbs_mul, Int.units_natAbs, one_mul, hω'.natAbs_eq g hg hm],
      fun g τ => by rw [hω'.alternating g τ]; ring,
      fun f hf => by rw [← mul_finsum,
        hω'.boundary f hf, mul_zero]⟩
  -- the join over the link is a join over a cone
  obtain ⟨x, hx⟩ : ∃ x, x = A.stratum t.card (natSign σ (t.sort (· ≤ ·))) := ⟨_, rfl⟩
  have hxB : x = A.stratum t.card (natSign σB (t.sort (· ≤ ·))) :=
    hx.trans (A.stratum_eq htn _ _)
  have hxv : (x.1 : ℕ) = n + 1 - t.card := by
    rw [hx, A.stratum_fst_val hne.card_pos (by omega)]
  obtain ⟨τ₀, ω₀, hω₀, hτ₀, hsum₀, hex₂⟩ := exists_iso_joinPlain_coneOn (c := 1) (x := x)
    (S := A.lowerSphere t.card x.1) (d := d) (by omega) hLB.isFiniteComplex
    (fun u hu => hLB.card_le hu) hmoves (hK.isFiniteComplex.link (hK.bound_subset htB)) hω₁
    (τ := plainSign n 0 σ t) (fun g hg hm => by
      rw [funext hplain, natSign_mul, Units.val_mul, hσ' g hg hm])
  obtain ⟨-, i₁, hi₁⟩ := A.exists_iso_natDual_link (c := 0) hK.isFiniteComplex σ
    (hK.bound_subset htB) hne (by omega) hx
  obtain ⟨hMlab, hexM⟩ := A.exists_iso_natDual_link (c := 1) hB₁ σB ht hne (by omega) hxB
  set M := A.natDual 1 B₁ hB₁ (natSign σB) with hM
  set J := joinPlain 1 x (coneOn a LB) (isFiniteComplex_coneOn hLB.isFiniteComplex a) τ₀
    (A.lowerSphere t.card x.1) with hJ
  set J₂ := joinPlain 2 x LB hLB.isFiniteComplex (plainSign n 1 σB t)
    (A.lowerSphere t.card x.1) with hJ₂
  obtain ⟨i₂, hi₂⟩ := hex₂
  obtain ⟨iM, hiM⟩ := hexM
  have hτrel : ∀ E ∈ LB, E.card + (1 + 1) = x.1 + 1 →
      τ₀ (insert a E) * shuffleSign E {a} = κ * plainSign n 1 σB t E := by
    intro E hE hEc
    have hEd : E.card = d := by omega
    have haE : a ∉ E := ha E hE
    have hm : insert a E ∈ coneOn a LB := by rw [mem_coneOn, erase_insert haE]; exact hE
    have hval : ∑ᶠ y, ω₀ (Fin.cons y (E.orderEmbOfFin hEd)) =
        (natSign τ₀ (a :: E.sort (· ≤ ·)) : ℤ) := by
      rw [finsum_eq_single _ a fun y hy => ?_, natSign_cons_eq hτ₀ hEd haE hm]
      by_contra h0
      obtain ⟨hi, hmy⟩ := hω₀.mem_of_ne_zero _ h0
      have hyE : y ∉ E := fun hy' => by
        refine (Fin.cons_injective_iff.1 hi).1 ?_
        rw [range_orderEmbOfFin]
        exact hy'
      rw [image_cons_orderEmb hEd, mem_coneOn, erase_insert_of_ne hy, erase_eq_of_notMem haE]
        at hmy
      have := hLB.card_le hmy
      rw [card_insert_of_notMem hyE] at this
      omega
    have hemb : List.ofFn (E.orderEmbOfFin hEd) = E.sort (· ≤ ·) :=
      List.ext_getElem (by simp [hEd]) fun i h1 h2 => by simp [orderEmbOfFin_apply]
    have himgE : univ.image (E.orderEmbOfFin hEd) = E := by
      rw [← coe_inj, coe_image, coe_univ, Set.image_univ, range_orderEmbOfFin]
    rw [hsum₀, ← mul_finsum,
      hs' _ (E.orderEmbOfFin hEd).injective (himgE.symm ▸ hE), hemb, ← Units.val_mul] at hval
    have hnat : natSign τ₀ (a :: E.sort (· ≤ ·)) * shuffleSign E {a} *
        (-1) ^ (E.sort (· ≤ ·)).countP (fun b => decide (b < a)) =
        τ₀ (insert a E) * shuffleSign E {a} := by
      rw [natSign, inversions, inversions_eq_zero (Finset.pairwise_sort _ _), add_zero,
        List.toFinset_cons, sort_toFinset]
      rcases neg_one_pow_eq_or ℤˣ ((E.sort (· ≤ ·)).countP fun b => decide (b < a)) with h | h <;>
        rw [h] <;> simp [mul_comm, mul_left_comm]
    have hcount : shuffleSign E {a} *
        (-1) ^ (E.sort (· ≤ ·)).countP (fun b => decide (b < a)) = (-1) ^ d := by
      rw [shuffleSign_singleton_right, ← pow_add, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((sort_nodup _ _).filter _), List.toFinset_filter,
        sort_toFinset, ← hEd, ← card_union_of_disjoint]
      · refine congrArg _ (congrArg Finset.card (ext fun y => ?_))
        simp only [mem_union, mem_filter, decide_eq_true_eq]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro hy
          rcases lt_trichotomy y a with h | rfl | h
          · exact Or.inr ⟨hy, h⟩
          · exact absurd hy haE
          · exact Or.inl ⟨hy, h⟩
      · refine disjoint_filter.2 fun y _ h h' => ?_
        simp only [decide_eq_true_eq] at h'
        exact lt_asymm h h'
    rw [← hnat, ← Units.ext hval, mul_assoc _ (shuffleSign E {a}), hcount, plainSign, hκ₀]
    rcases neg_one_pow_eq_or ℤˣ t.card with hp | hp <;>
      rcases neg_one_pow_eq_or ℤˣ n with hn | hn <;>
      simp only [show (-1 : ℤˣ) ^ d = (-1) ^ n * (-1) ^ t.card by
        rw [← pow_add, show n + t.card = d + t.card * 2 by omega, pow_add, mul_comm t.card 2,
          pow_mul, Int.units_sq, one_pow, mul_one],
        pow_mul, pow_add, pow_one, hp, hn] <;>
      simp [mul_comm]
  -- the isomorphism of the bases
  have hinj : Set.InjOn (· + 1) (M.link v).vertices := fun p _ q _ e => by simpa using e
  obtain ⟨em, hem⟩ := exists_iso_map (P := M.link v) hinj
  obtain ⟨e₁, he₁⟩ := exists_iso_of_orient_smul κ (P' := J.link (2 * a))
    (Q' := (M.endCone v κ).link 0)
    (label_link_joinPlain hLB.isFiniteComplex ha (plainSign n 1 σB t))
    (fun s hs => orient_link_joinPlain hLB.isFiniteComplex ha hτrel hs)
    label_link_endCone (fun s hs => orient_link_endCone hs) (iM.symm.trans em)
  have hvM : v ∈ M.vertices := by
    change (M.label {v}).isSome
    rw [hMlab]; rfl
  have hJc : IsConeAt J (2 * a) := isConeAt_joinPlain hLB.isFiniteComplex fun u hu => by
    have := hLB.card_le hu; omega
  have hev : evenPart ({2 * a} : Finset ℕ) = {a} := by ext z; simp [mem_evenPart]
  have hodd : oddPart ({2 * a} : Finset ℕ) = ∅ := by
    ext z; simp only [mem_oddPart, mem_singleton, notMem_empty, iff_false]; omega
  have hlabJ : J.label {2 * a} = (M.endCone v κ).label {0} := by
    rw [hJ, label_joinPlain hJc.apex, if_pos hodd]
    simp only [endCone, erase_singleton, image_empty, singleton_ne_empty, notMem_empty,
      false_or, if_false, insert_empty_eq]
    exact hMlab.symm
  have horJ : J.orient {2 * a} = (M.endCone v κ).orient {0} := by
    by_cases htop : J.IsTop {2 * a}
    · obtain ⟨y, hy, hyc⟩ := id htop
      have htop' : (M.endCone v κ).IsTop {0} := ⟨y, hlabJ ▸ hy, by simpa using hyc⟩
      have hxy : x = y := by
        rw [hJ, label_joinPlain hJc.apex, if_pos hodd] at hy
        exact Option.some_inj.1 hy
      subst hxy
      rw [card_singleton] at hyc
      have hMtop : M.IsTop {v} := ⟨x, hMlab, by rw [card_singleton]; omega⟩
      have h0 := hτrel ∅ hLB.isFiniteComplex.empty_mem (by rw [card_empty]; omega)
      rw [insert_empty_eq, plainSign, sort_empty, List.append_nil] at h0
      rw [hJ, orient_joinPlain htop, hev, hodd, if_pos rfl, image_empty,
        show (M.endCone v κ).orient {0} = _ from if_pos htop', erase_singleton, image_empty,
        insert_empty_eq, show M.orient {v} = _ from A.orient_natDual_singleton hMtop, card_empty,
        pow_zero]
      have hemp : ∀ s : Finset ℕ, shuffleSign ∅ s = 1 := fun s => by simp [shuffleSign]
      rw [hemp] at h0
      simp only [hemp, mul_one] at h0 ⊢
      rw [h0, show n + 1 - t.card + 1 = 2 by omega]
      rw [show n = t.card by omega]
      rcases neg_one_pow_eq_or ℤˣ t.card with hp | hp <;>
        simp [pow_mul, pow_add, hp, mul_comm]
    · rw [J.orient_eq_one _ fun y hy hc => htop ⟨y, hy, hc⟩,
        (M.endCone v κ).orient_eq_one _ fun y hy hc => htop ⟨y, hlabJ.trans hy, by simpa using hc⟩]
  obtain ⟨E, -, hE⟩ :=
    StratifiedComplex.exists_iso_of_isConeAt hJc (isConeAt_endCone M hvM κ) e₁ hlabJ horJ
  refine ⟨i₁.trans (i₂.trans E), fun u hu w hw0 hw1 => ?_⟩
  -- the points of the base stay
  have hzM : markPoint id u w ∈ (M.link v).points :=
    markPoint_mem_points (by rwa [image_id]) (Set.injOn_id _) hw0 hw1
  have huK : u ∈ ((A.natDual 0 K hK.isFiniteComplex (natSign σ)).link v).faces := by
    obtain ⟨hvu, hune, hins⟩ := mem_faces_link.1 hu
    refine mem_faces_link.2 ⟨hvu, hune, ?_⟩
    change (A.natLabel 1 B₁ (natSign σB) (insert v u)).isSome at hins
    change (A.natLabel 0 K (natSign σ) (insert v u)).isSome
    unfold natLabel at hins ⊢
    split_ifs at hins with h
    · rw [if_pos ⟨⟨h.1.1, fun z hz => ⟨hK.bound_subset (hsub (h.1.2.1 z hz).1), (h.1.2.1 z hz).2⟩,
        h.1.2.2⟩, fun z hz => by have := h.2 z hz; omega⟩]
      rfl
    · simp at hins
  have hxK : markPoint id u w ∈ ((A.natDual 0 K hK.isFiniteComplex (natSign σ)).link v).points :=
    markPoint_mem_points (by rwa [image_id]) (Set.injOn_id _) hw0 hw1
  set zM : (M.link v).Space := ⟨_, hzM⟩
  set xK : ((A.natDual 0 K hK.isFiniteComplex (natSign σ)).link v).Space := ⟨_, hxK⟩
  refine ⟨xK, rfl, ?_⟩
  have hoff : ∀ p ∉ u, markPoint id u w p = 0 := fun p hp =>
    sum_eq_zero fun q hq => absurd ((mem_filter.1 hq).2 ▸ (mem_filter.1 hq).1) hp
  have hsupp : ∀ {c' : ℕ} (R : StratifiedComplex D.Label c') (z : R.Space),
      z.1 = markPoint id u w → R.support z.1 ⊆ u := fun R z hz p hp => by
    by_contra hpu
    exact (mem_filter.1 hp).2 (by rw [hz]; exact hoff p hpu)
  have hP : (i₁.toHomeomorph xK).1 = (iM.toHomeomorph zM).1 := by
    rw [hi₁, hiM, evalAt_eq_sum _ _ xK (subset_vertexFinset huK) (hsupp _ xK rfl),
      evalAt_eq_sum _ _ zM (subset_vertexFinset hu) (hsupp _ zM rfl)]
  set zJ₂ := iM.toHomeomorph zM
  have hface : J₂.support zJ₂.1 ∈ J₂.faces := zJ₂.2.2.2.1
  have hev₂ : evenPart ((joinPlain 1 x (Pachner.link K t)
      (hK.isFiniteComplex.link (hK.bound_subset htB)) (plainSign n 0 σ t)
      (A.lowerSphere t.card x.1)).support (i₁.toHomeomorph xK).1) ∈ LB := by
    refine hLB.isFiniteComplex.mem_of_subset (mem_faces_joinPlain.1 hface).2.1 fun p hp => ?_
    refine mem_evenPart.2 ((ne_zero_iff_mem_support zJ₂ _).1 fun h0 => ?_)
    exact (mem_filter.1 (mem_evenPart.1 hp)).2 (by rw [hP]; exact h0)
  have h2 := hi₂ _ hev₂
  have hlink₂ := label_link_joinPlain (c := 1) (x := x) (S := A.lowerSphere t.card x.1)
    (σ := τ₀) (hC := isFiniteComplex_coneOn hLB.isFiniteComplex a) hLB.isFiniteComplex ha
    (plainSign n 1 σB t)
  have hy : zJ₂.1 ∈ (J.link (2 * a)).points := by
    refine mem_points_of_mem_faces (s := J₂.support zJ₂.1) ?_ zJ₂.2.1
      (fun p hp => eq_zero_of_support_subset zJ₂ subset_rfl hp)
      (sum_eq_one _ zJ₂ (filter_subset _ _) subset_rfl)
    rw [mem_faces, hJ, hlink₂]
    exact hface
  change (E.toHomeomorph (i₂.toHomeomorph (i₁.toHomeomorph xK))).1 = _
  rw [hE ⟨_, hy⟩ (i₂.toHomeomorph (i₁.toHomeomorph xK)) (h2.trans hP),
    he₁ ⟨_, hy⟩ zJ₂ rfl]
  change (em.toHomeomorph (iM.toHomeomorph.symm zJ₂)).1 = _
  rw [Homeomorph.symm_apply_apply, hem]
  rw [markPoint_eq_of_subset (subset_vertexFinset hu) fun p _ hp => hoff p hp]
  refine funext fun p => sum_congr rfl fun q hq => ?_
  change (∑ r ∈ u.filter (id · = q), w r) = w q
  rw [show u.filter (id · = q) = {q} by
    ext r
    simp only [mem_filter, mem_singleton, id_eq]
    exact ⟨And.right, fun h => ⟨h ▸ (mem_filter.1 hq).1, h⟩⟩, sum_singleton]

end OrbifoldLabels

end DefectTQFT
