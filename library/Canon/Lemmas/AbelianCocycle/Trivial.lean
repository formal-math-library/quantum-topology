/-
Abelian 3-cocycles with trivial self-braidings are coboundaries.
-/
import Canon.Lemmas.AbelianCocycle.Descent
import Canon.Lemmas.AbelianCocycle.Inflation
import Mathlib.Order.Zorn
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The injectivity half of the theorem of Eilenberg and Mac Lane

An abelian 3-cocycle `(ω, c)` with `c (a, a) = 1` for all `a` is an abelian coboundary, for every
abelian group and every group of values. A maximal pair of a subgroup and a trivialisation on
it is found by Zorn's lemma; one more element is added by inflation from a cyclic quotient.

* `AddAbelianCocycle.exists_coboundary`: the statement written additively.
* `IsAbelianMulCocycle₃.exists_coboundary_of_diag_eq_one`: the statement for
  `groupCohomology.IsAbelianMulCocycle₃`.
-/

namespace groupCohomology

namespace AddAbelianCocycle

variable {X M : Type*} [AddCommGroup X] [AddCommGroup M]

/-- A 2-cochain on a subgroup whose coboundary is the given cocycle there. -/
structure PartialTrivialization (ω : X → X → X → M) (c : X → X → M) where
  /-- The subgroup. -/
  dom : AddSubgroup X
  /-- The 2-cochain, used only on the subgroup. -/
  cochain : X → X → M
  /-- The cochain vanishes at zero in the first place. -/
  zero_left (y : X) : cochain 0 y = 0
  /-- The cochain vanishes at zero in the second place. -/
  zero_right (x : X) : cochain x 0 = 0
  /-- The associator is its coboundary on the subgroup. -/
  assoc_eq : ∀ a ∈ dom, ∀ b ∈ dom, ∀ d ∈ dom, ω a b d = dAssoc cochain a b d
  /-- The braiding is its coboundary on the subgroup. -/
  braid_eq : ∀ a ∈ dom, ∀ b ∈ dom, c a b = dBraid cochain a b

variable {ω : X → X → X → M} {c : X → X → M}

/-- Extension of partial trivialisations. -/
def PartialTrivialization.Extends (p q : PartialTrivialization ω c) : Prop :=
  p.dom ≤ q.dom ∧ ∀ a ∈ p.dom, ∀ b ∈ p.dom, p.cochain a b = q.cochain a b

namespace PartialTrivialization

/-- A chain of partial trivialisations has an upper bound. -/
theorem exists_bound (h : Eqns ω c) (hn : Normalized ω)
    (C : Set (PartialTrivialization ω c)) (hC : IsChain Extends C) :
    ∃ q, ∀ p ∈ C, p.Extends q := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⟨⊥, 0, fun _ => rfl, fun _ => rfl,
      fun a ha b hb d hd => by
        simp [AddSubgroup.mem_bot.1 ha, AddSubgroup.mem_bot.1 hb, AddSubgroup.mem_bot.1 hd,
          dAssoc, hn.fst],
      fun a ha b hb => by
        simp [AddSubgroup.mem_bot.1 ha, AddSubgroup.mem_bot.1 hb, dBraid,
          h.braid_zero_left hn]⟩, fun _ hp => absurd hp (Set.notMem_empty _)⟩
  · have := hne.to_subtype
    have hdir : Directed (· ≤ ·) fun p : C => p.1.dom := fun p q => by
      rcases eq_or_ne p.1 q.1 with e | e
      · exact ⟨p, le_rfl, le_of_eq (congrArg PartialTrivialization.dom e.symm)⟩
      · rcases hC p.2 q.2 e with hpq | hqp
        · exact ⟨q, hpq.1, le_rfl⟩
        · exact ⟨p, le_rfl, hqp.1⟩
    have hagree : ∀ p ∈ C, ∀ q ∈ C, ∀ a b, a ∈ p.dom → b ∈ p.dom → a ∈ q.dom → b ∈ q.dom →
        p.cochain a b = q.cochain a b := fun p hp q hq a b ha hb ha' hb' => by
      rcases eq_or_ne p q with rfl | e
      · rfl
      · rcases hC hp hq e with hpq | hqp
        · exact hpq.2 a ha b hb
        · exact (hqp.2 a ha' b hb').symm
    let κ : X → X → M := fun a b =>
      if hab : ∃ p ∈ C, a ∈ p.dom ∧ b ∈ p.dom then hab.choose.cochain a b else 0
    have hκ : ∀ p ∈ C, ∀ a ∈ p.dom, ∀ b ∈ p.dom, κ a b = p.cochain a b :=
        fun p hp a ha b hb => by
      have hab : ∃ p ∈ C, a ∈ p.dom ∧ b ∈ p.dom := ⟨p, hp, ha, hb⟩
      rw [show κ a b = hab.choose.cochain a b from dif_pos hab]
      exact hagree _ hab.choose_spec.1 p hp a b hab.choose_spec.2.1 hab.choose_spec.2.2 ha hb
    have mem : ∀ x, x ∈ (⨆ p : C, p.1.dom) ↔ ∃ p : C, x ∈ p.1.dom := fun x =>
      AddSubgroup.mem_iSup_of_directed hdir
    have common : ∀ {a b}, a ∈ (⨆ p : C, p.1.dom) → b ∈ (⨆ p : C, p.1.dom) →
        ∃ p : C, a ∈ p.1.dom ∧ b ∈ p.1.dom := fun {a b} ha hb => by
      obtain ⟨p, hp⟩ := (mem a).1 ha
      obtain ⟨q, hq⟩ := (mem b).1 hb
      obtain ⟨r, hpr, hqr⟩ := hdir p q
      exact ⟨r, hpr hp, hqr hq⟩
    refine ⟨⟨⨆ p : C, p.1.dom, κ, fun y => ?_, fun x => ?_, fun a ha b hb d hd => ?_,
      fun a ha b hb => ?_⟩, fun p hp => ⟨le_iSup (fun q : C => q.1.dom) ⟨p, hp⟩,
        fun a ha b hb => (hκ p hp a ha b hb).symm⟩⟩
    · by_cases hab : ∃ p ∈ C, (0 : X) ∈ p.dom ∧ y ∈ p.dom
      · obtain ⟨p, hp, h0, hy⟩ := hab
        rw [hκ p hp 0 h0 y hy, p.zero_left]
      · exact dif_neg hab
    · by_cases hab : ∃ p ∈ C, x ∈ p.dom ∧ (0 : X) ∈ p.dom
      · obtain ⟨p, hp, hx, h0⟩ := hab
        rw [hκ p hp x hx 0 h0, p.zero_right]
      · exact dif_neg hab
    · obtain ⟨p, hpa, hpb⟩ := common ha hb
      obtain ⟨q, hqd⟩ := (mem d).1 hd
      obtain ⟨r, hpr, hqr⟩ := hdir p q
      have a' := hpr hpa
      have b' := hpr hpb
      have d' := hqr hqd
      simp only [r.1.assoc_eq a a' b b' d d', dAssoc, hκ r.1 r.2 b b' d d',
        hκ r.1 r.2 _ (add_mem a' b') d d', hκ r.1 r.2 a a' _ (add_mem b' d'),
        hκ r.1 r.2 a a' b b']
    · obtain ⟨p, hpa, hpb⟩ := common ha hb
      simp only [p.1.braid_eq a hpa b hpb, dBraid, hκ p.1 p.2 a hpa b hpb,
        hκ p.1 p.2 b hpb a hpa]

/-- A partial trivialisation extends to any further element, when the self-braidings are
trivial. -/
theorem exists_extension (h : Eqns ω c) (hn : Normalized ω) (hd : DiagZero c)
    (p : PartialTrivialization ω c) (g : X) : ∃ q, p.Extends q ∧ g ∈ q.dom := by
  classical
  let E : AddSubgroup X := p.dom ⊔ AddSubgroup.zmultiples g
  let H : AddSubgroup E := p.dom.addSubgroupOf E
  have e₁ := (h.sub p.cochain).comp E.subtype
  have n₁ : Normalized fun a b d : E =>
      ω a b d - dAssoc p.cochain (a : X) (b : X) (d : X) :=
    let hs := hn.sub p.zero_left p.zero_right
    ⟨fun y z => hs.fst y z, fun x z => hs.mid x z, fun x y => hs.lst x y⟩
  obtain ⟨κ, hl, hr, hm, hw, hb⟩ := exists_inflation (H := H) e₁ n₁
    (fun x => (hd.sub p.cochain) x)
    (fun a ha b hb d hd' => sub_eq_zero.2 (p.assoc_eq _ ha _ hb _ hd'))
    (fun a ha b hb => sub_eq_zero.2 (p.braid_eq _ ha _ hb))
  let ω₂ : E → E → E → M := fun a b d =>
    ω a b d - dAssoc p.cochain (a : X) (b : X) (d : X) - dAssoc κ a b d
  let c₂ : E → E → M := fun a b => c a b - dBraid p.cochain (a : X) (b : X) - dBraid κ a b
  have e₂ : Eqns ω₂ c₂ := e₁.sub κ
  have n₂ : Normalized ω₂ := n₁.sub hl hr
  let π : E →+ E ⧸ H := QuotientAddGroup.mk' H
  have out : ∀ x : E, (π x).out - x ∈ H := fun x =>
    QuotientAddGroup.eq_iff_sub_mem.1 (Quotient.out_eq (π x))
  let ω₃ : E ⧸ H → E ⧸ H → E ⧸ H → M := fun a b d => ω₂ a.out b.out d.out
  let c₃ : E ⧸ H → E ⧸ H → M := fun a b => c₂ a.out b.out
  have w₃ : ∀ a b d : E, ω₃ (π a) (π b) (π d) = ω₂ a b d := fun a b d =>
    hw _ _ _ _ _ _ (out a) (out b) (out d)
  have b₃ : ∀ a b : E, c₃ (π a) (π b) = c₂ a b := fun a b => hb _ _ _ _ (out a) (out b)
  have e₃ : Eqns ω₃ c₃ := by
    refine ⟨fun a b d e => ?_, fun a b d => ?_, fun a b d => ?_⟩ <;>
      obtain ⟨a, rfl⟩ : ∃ t, π t = a := QuotientAddGroup.mk'_surjective H a <;>
      obtain ⟨b, rfl⟩ : ∃ t, π t = b := QuotientAddGroup.mk'_surjective H b <;>
      obtain ⟨d, rfl⟩ : ∃ t, π t = d := QuotientAddGroup.mk'_surjective H d
    · obtain ⟨e, rfl⟩ : ∃ t, π t = e := QuotientAddGroup.mk'_surjective H e
      simp only [← map_add, w₃]
      exact e₂.pentagon a b d e
    · simp only [← map_add, w₃, b₃]
      exact e₂.hexagon₁ a b d
    · simp only [← map_add, w₃, b₃]
      exact e₂.hexagon₂ a b d
  have n₃ : Normalized ω₃ := by
    refine ⟨fun y z => ?_, fun x z => ?_, fun x y => ?_⟩
    · obtain ⟨y, rfl⟩ : ∃ t, π t = y := QuotientAddGroup.mk'_surjective H y
      obtain ⟨z, rfl⟩ : ∃ t, π t = z := QuotientAddGroup.mk'_surjective H z
      rw [← map_zero π, w₃, n₂.fst]
    · obtain ⟨x, rfl⟩ : ∃ t, π t = x := QuotientAddGroup.mk'_surjective H x
      obtain ⟨z, rfl⟩ : ∃ t, π t = z := QuotientAddGroup.mk'_surjective H z
      rw [← map_zero π, w₃, n₂.mid]
    · obtain ⟨x, rfl⟩ : ∃ t, π t = x := QuotientAddGroup.mk'_surjective H x
      obtain ⟨y, rfl⟩ : ∃ t, π t = y := QuotientAddGroup.mk'_surjective H y
      rw [← map_zero π, w₃, n₂.lst]
  have d₃ : DiagZero c₃ := fun x => by
    simp [c₃, c₂, dBraid, hd (x.out : X)]
  have hg : ∀ y : E ⧸ H,
      ∃ m : ℤ, m • π ⟨g, AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples g)⟩ = y := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk'_surjective H y
    obtain ⟨a, ha, b, hb', rfl⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨m, rfl⟩ := hb'
    refine ⟨m, ?_⟩
    rw [← map_zsmul]
    refine QuotientAddGroup.eq_iff_sub_mem.2 ?_
    simpa [H, AddSubgroup.mem_addSubgroupOf] using p.dom.neg_mem ha
  obtain ⟨ν, νl, νr, νω, νc⟩ := exists_coboundary_cyclic e₃ n₃ d₃ _ hg
  let η : E → E → M := fun a b => p.cochain a b + κ a b + ν (π a) (π b)
  let κ' : X → X → M := fun a b =>
    if ha : a ∈ E then if hb : b ∈ E then η ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0
  have hη : ∀ a b : E, κ' a b = η a b := fun a b => by simp [κ', a.2, b.2]
  refine ⟨⟨E, κ', fun y => ?_, fun x => ?_, fun a ha b hb' d hd' => ?_, fun a ha b hb' => ?_⟩,
    ⟨le_sup_left, fun a ha b hb' => ?_⟩,
    AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples g)⟩
  · by_cases hy : y ∈ E
    · have h0 : (⟨0, E.zero_mem⟩ : E) = 0 := rfl
      simp [κ', hy, η, E.zero_mem, h0, p.zero_left, hl, νl]
    · simp [κ', hy]
  · by_cases hx : x ∈ E
    · have h0 : (⟨0, E.zero_mem⟩ : E) = 0 := rfl
      simp [κ', hx, η, E.zero_mem, h0, p.zero_right, hr, νr]
    · simp [κ', hx]
  · lift a to E using ha
    lift b to E using hb'
    lift d to E using hd'
    have h₁ := νω (π a) (π b) (π d)
    rw [w₃] at h₁
    simp only [ω₂, dAssoc, ← map_add] at h₁
    change ω a b d = κ' b d - κ' ((a + b : E) : X) d + κ' a ((b + d : E) : X) - κ' a b
    simp only [hη, η]
    simp only [AddSubgroup.coe_add] at h₁ ⊢
    linear_combination (norm := abel) h₁
  · lift a to E using ha
    lift b to E using hb'
    have h₁ := νc (π a) (π b)
    rw [b₃] at h₁
    simp only [c₂, dBraid] at h₁
    change c a b = κ' b a - κ' a b
    simp only [hη, η]
    linear_combination (norm := abel) h₁
  · have haE : a ∈ E := AddSubgroup.mem_sup_left ha
    have hbE : b ∈ E := AddSubgroup.mem_sup_left hb'
    have ha0 : π ⟨a, haE⟩ = 0 := (QuotientAddGroup.eq_zero_iff _).2 ha
    change p.cochain a b = κ' ((⟨a, haE⟩ : E) : X) ((⟨b, hbE⟩ : E) : X)
    rw [hη]
    simp [η, ha0, νl, hm ⟨a, haE⟩ ha ⟨b, hbE⟩ hb']

end PartialTrivialization

/-- An additively written abelian 3-cocycle with trivial self-braidings is a coboundary. -/
theorem exists_coboundary (h : Eqns ω c) (hd : DiagZero c) :
    ∃ κ : X → X → M, (∀ a b d, ω a b d = dAssoc κ a b d) ∧ ∀ a b, c a b = dBraid κ a b := by
  obtain ⟨κ₀, hn⟩ := exists_normalized h
  have h' := h.sub κ₀
  have hd' := hd.sub κ₀
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded
    (fun C hC => PartialTrivialization.exists_bound h' hn C hC)
    fun {p q r} hpq hqr => ⟨hpq.1.trans hqr.1,
      fun a ha b hb => (hpq.2 a ha b hb).trans (hqr.2 a (hpq.1 ha) b (hpq.1 hb))⟩
  have htop : ∀ g, g ∈ m.dom := fun g => by
    obtain ⟨q, hq, hg⟩ := m.exists_extension h' hn hd' g
    exact (hm q hq).1 hg
  refine ⟨κ₀ + m.cochain, fun a b d => ?_, fun a b => ?_⟩
  · have h₁ := m.assoc_eq a (htop a) b (htop b) d (htop d)
    rw [dAssoc_add]
    linear_combination (norm := abel) h₁
  · have h₁ := m.braid_eq a (htop a) b (htop b)
    rw [dBraid_add]
    linear_combination (norm := abel) h₁

end AddAbelianCocycle

/-- An abelian 3-cocycle `(ω, c)` with `c (a, a) = 1` for every `a` is the abelian coboundary of
some 2-cochain. -/
theorem IsAbelianMulCocycle₃.exists_coboundary_of_diag_eq_one {G A : Type*} [CommGroup G]
    [CommGroup A] {ω : G → G → G → A} {c : G → G → A} (h : IsAbelianMulCocycle₃ ω c)
    (hd : ∀ a, c a a = 1) :
    ∃ κ : G → G → A,
      (∀ a b d, ω a b d = κ b d * (κ (a * b) d)⁻¹ * κ a (b * d) * (κ a b)⁻¹) ∧
      ∀ a b, c a b = κ b a * (κ a b)⁻¹ := by
  obtain ⟨κ, hω, hc⟩ := AddAbelianCocycle.exists_coboundary (AddAbelianCocycle.eqns_ofMul h)
    fun a => by simp [hd a.toMul]
  refine ⟨fun a b => (κ (Additive.ofMul a) (Additive.ofMul b)).toMul,
    fun a b d => Additive.ofMul.injective ?_, fun a b => Additive.ofMul.injective ?_⟩
  · simpa [AddAbelianCocycle.dAssoc, sub_eq_add_neg] using
      hω (Additive.ofMul a) (Additive.ofMul b) (Additive.ofMul d)
  · simpa [AddAbelianCocycle.dBraid, sub_eq_add_neg] using
      hc (Additive.ofMul a) (Additive.ofMul b)

end groupCohomology
