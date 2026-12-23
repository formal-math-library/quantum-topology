/-
The graph of walls of a quotient without inter-osculation.
-/
import Canon.Lemmas.CubeComplex.Agol.Assembly
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Equivariant
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Stabiliser
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Group

/-!
# The walls of a separating quotient

Let a normal subgroup `K` meet every hyperplane stabiliser in finite index, identify no two
different hyperplanes next to a common vertex, and let no translate by `K` of one of two such
hyperplanes that do not cross, cross the other. Then the `K`-orbits of hyperplanes, joined when
they are at most two contacts apart, form a graph of walls of bounded degree in which crossing
walls seen at one vertex come from crossing hyperplanes. Finitely many single and double cosets
have to be kept out of `K` for this.
-/

open MulAction

universe u

namespace CubeComplex.Agol

variable {G V P W : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G W]

/-- Two walls cross when hyperplanes over them cross. -/
def GluingSetting.WallsCross (D : GluingSetting G V P W) (U U' : W) : Prop :=
  ∃ p q, D.wall p = U ∧ D.wall q = U' ∧ D.X.Crosses p q

/-- Finitely many moves of hyperplanes and finitely many double cosets of stabilisers can be
kept out of a normal subgroup that meets all hyperplane stabilisers in finite index. -/
def HasCrossingSeparation (G : Type u) {V P : Type u} [Group G] [MulAction G V] [MulAction G P]
    (X : HalfspaceSystem V P) : Prop :=
  ∀ (s : Set (P × G)) (t : Set (P × P × G)), s.Finite → t.Finite →
    (∀ x ∈ s, x.2 • x.1 ≠ x.1) →
    (∀ x ∈ t, ∀ h ∈ stabilizer G x.1, ∀ h' ∈ stabilizer G x.2.1, x.2.2 ≠ h * h') →
    ∃ K : Subgroup G, K.Normal ∧
      (∀ p, (∃ v w, X.Step v p w) → K.relIndex (stabilizer G p) ≠ 0) ∧
      (∀ x ∈ s, ∀ k ∈ K, k • x.1 ≠ x.2 • x.1) ∧
      ∀ x ∈ t, ∀ h ∈ stabilizer G x.1, ∀ h' ∈ stabilizer G x.2.1, ∀ k ∈ K, x.2.2 ≠ h * h' * k

/-- The action of the group on the orbits of a normal subgroup. -/
@[instance_reducible]
def orbitsAction (K : Subgroup G) (hK : K.Normal) : MulAction G (orbitRel.Quotient K P) where
  smul g := Quotient.map (g • ·) fun p q h => by
    obtain ⟨k, rfl⟩ := orbitRel_apply.1 h
    refine orbitRel_apply.2 ⟨⟨g * k * g⁻¹, hK.conj_mem k k.2 g⟩, ?_⟩
    simp [Subgroup.smul_def, mul_smul]
  one_smul := Quotient.ind fun p => congrArg (Quotient.mk _) (one_smul G p)
  mul_smul g h := Quotient.ind fun p => congrArg (Quotient.mk _) (mul_smul g h p)

variable (X : HalfspaceSystem V P)

/-- Two different hyperplanes next to a common vertex. -/
def Contact (p q : P) : Prop :=
  p ≠ q ∧ ∃ v, (∃ w, X.Step v p w) ∧ ∃ w, X.Step v q w

theorem Contact.symm {p q : P} (h : Contact X p q) : Contact X q p :=
  ⟨h.1.symm, h.2.imp fun _ hv => hv.symm⟩

variable [Finite (orbitRel.Quotient G V)]
  (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
  (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)

include hstep hnext in
/-- There are finitely many pairs of hyperplanes in contact up to translation. -/
theorem exists_finite_contact_pairs :
    ∃ s : Set (P × P), s.Finite ∧ (∀ x ∈ s, Contact X x.1 x.2) ∧
      ∀ p q, Contact X p q → ∃ g : G, (g • p, g • q) ∈ s := by
  refine ⟨⋃ ω : orbitRel.Quotient G V,
    (({p | ∃ w, X.Step ω.out p w} ×ˢ {q | ∃ w, X.Step ω.out q w}) ∩ {x | x.1 ≠ x.2}),
    Set.finite_iUnion fun ω => ((hnext _).prod (hnext _)).inter_of_left _, fun x hx => ?_, ?_⟩
  · obtain ⟨ω, ⟨hp, hq⟩, hne⟩ := Set.mem_iUnion.1 hx
    exact ⟨hne, ω.out, hp, hq⟩
  · rintro p q ⟨hne, v, ⟨w, hw⟩, w', hw'⟩
    obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) v)
    simp only at hg
    exact ⟨g, Set.mem_iUnion.2 ⟨⟦v⟧, ⟨⟨g • w, hg ▸ hstep g hw⟩, g • w', hg ▸ hstep g hw'⟩,
      fun h => hne (MulAction.injective g h)⟩⟩

include hstep hnext in
/-- The hyperplanes crossing one hyperplane fall into finitely many orbits of its stabiliser. -/
theorem exists_finite_crossing (q : P) :
    ∃ B : Set P, B.Finite ∧ (∀ b ∈ B, X.Crosses q b) ∧
      ∀ b, X.Crosses q b → ∃ h ∈ stabilizer G q, ∃ b₀ ∈ B, b = h • b₀ := by
  obtain ⟨T, hT, hTq⟩ := HalfspaceSystem.exists_finite_carrier_orbits (G := G) hstep hnext q
  refine ⟨(⋃ t ∈ T, {b | ∃ w, X.Step t b w}) ∩ {b | X.Crosses q b},
    (hT.biUnion fun t _ => hnext t).inter_of_left _, fun b hb => hb.2, fun b hb => ?_⟩
  obtain ⟨u, hu, w, hw⟩ := hb.exists_nextTo
  obtain ⟨h, hh, t, ht, rfl⟩ := hTq u hu
  refine ⟨h, hh, h⁻¹ • b, ⟨Set.mem_iUnion₂.2 ⟨t, ht, h⁻¹ • w, ?_⟩, ?_⟩, (smul_inv_smul h b).symm⟩
  · simpa using hstep h⁻¹ hw
  · have := hb.smul hstep h⁻¹
    rwa [show h⁻¹ • q = q from inv_smul_eq_iff.2 (mem_stabilizer_iff.1 hh).symm] at this

omit [Finite (orbitRel.Quotient G V)] [MulAction G V] [MulAction G P] [Group G] in
/-- A connected locally finite median graph has countably many hyperplanes. -/
theorem countable_hyperplanes [Nonempty V] (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hP : ∀ p, ∃ v w, X.Step v p w) : Countable P := by
  obtain ⟨o⟩ := ‹Nonempty V›
  refine Set.countable_univ_iff.1 ((Set.countable_iUnion fun n : ℕ =>
    ((HalfspaceSystem.finite_setOf_dist_le hnext o n).biUnion
      fun v _ => hnext v).countable).mono fun p _ => ?_)
  obtain ⟨v, w, hvw⟩ := hP p
  exact Set.mem_iUnion.2 ⟨X.graph.dist o v, Set.mem_iUnion₂.2 ⟨v, Nat.le_refl _, w, hvw⟩⟩

include hstep hnext in
/-- A separating quotient gives a setting for the gluing with walls of bounded degree in which
walls two contacts apart are adjacent and crossing is seen at every vertex. -/
theorem exists_crossingWalls [Nonempty V] (hstab : ∀ v : V, (stabilizer G v : Set G).Finite)
    (hP : ∀ p, ∃ v w, X.Step v p w) (hsep : HasCrossingSeparation G X) :
    ∃ (W : Type u) (_ : MulAction G W) (D : GluingSetting G V P W),
      D.X = X ∧ Countable W ∧
      (∀ {v p q}, D.NextTo v p → D.NextTo v q → p ≠ q →
        D.WallsCross (D.wall q) (D.wall p) → D.X.Crosses p q) ∧
      (∀ {v p q U}, D.NextTo v p → D.NextTo v q → D.WallsCross (D.wall q) U →
        D.wall p = U ∨ D.Γ.Adj (D.wall p) U) ∧
      ∃ (_ : D.Γ.LocallyFinite) (k : ℕ), ∀ U, D.Γ.degree U ≤ k := by
  classical
  obtain ⟨s, hs, hsC, hscov⟩ := exists_finite_contact_pairs X hstep hnext
  choose B hB hBcr hBcov using fun q : P => exists_finite_crossing X hstep hnext q
  let g₀ : P → P → G := fun p b => if h : ∃ g : G, g • p = b then h.choose else 1
  have hg₀ : ∀ {p b}, (∃ g : G, g • p = b) → g₀ p b • p = b := fun {p b} h => by
    simp only [g₀, dif_pos h]; exact h.choose_spec
  let sep₁ : Set (P × G) :=
    (fun x => (x.1, g₀ x.1 x.2)) '' {x ∈ s | ∃ g : G, g • x.1 = x.2}
  let sep₂ : Set (P × P × G) :=
    (⋃ x ∈ s, (fun b => (x.2, x.1, g₀ x.1 b)) '' {b ∈ B x.2 | ∃ g : G, g • x.1 = b}) ∩
      {y | ∀ h ∈ stabilizer G y.1, ∀ h' ∈ stabilizer G y.2.1, y.2.2 ≠ h * h'}
  obtain ⟨K, hK, hKfin, hK₁, hK₂⟩ := hsep sep₁ sep₂ ((hs.subset fun x hx => hx.1).image _)
    ((hs.biUnion fun x _ => ((hB x.2).subset fun b hb => hb.1).image _).inter_of_left _)
    (by
      rintro _ ⟨x, ⟨hx, hex⟩, rfl⟩ h
      exact (hsC x hx).1 (h.symm.trans (hg₀ hex)))
    (fun y hy => hy.2)
  let Q := orbitRel.Quotient K P
  let _ := orbitsAction (P := P) K hK
  let wall : P → Q := Quotient.mk''
  have hwall : ∀ {p q}, Contact X p q → wall p ≠ wall q := by
    intro p q hpq hw
    obtain ⟨k, hk⟩ := orbitRel_apply.1 (Quotient.exact' hw.symm)
    change (k : G) • p = q at hk
    obtain ⟨g, hg⟩ := hscov p q hpq
    have hex : ∃ a : G, a • (g • p) = g • q := ⟨g * k * g⁻¹, by simp [mul_smul, hk]⟩
    refine hK₁ _ ⟨(g • p, g • q), ⟨hg, hex⟩, rfl⟩ (g * k * g⁻¹) (hK.conj_mem _ k.2 g) ?_
    change (g * (k : G) * g⁻¹) • g • p = g₀ (g • p) (g • q) • g • p
    rw [hg₀ hex]
    simp [mul_smul, hk]
  -- no translate of one of two hyperplanes in contact crosses the other unless they cross
  have hinter : ∀ {p q}, Contact X p q → ∀ k ∈ K, X.Crosses q (k • p) → X.Crosses p q := by
    intro p q hpq k hk hcr
    obtain ⟨g, hg⟩ := hscov p q hpq
    have hcr' : X.Crosses (g • q) ((g * k * g⁻¹) • g • p) := by
      have := hcr.smul hstep g
      simpa [mul_smul] using this
    obtain ⟨h, hh, b, hb, hb'⟩ := hBcov _ _ hcr'
    have hex : ∃ a : G, a • (g • p) = b :=
      ⟨h⁻¹ * (g * k * g⁻¹), by rw [mul_smul, hb', inv_smul_smul]⟩
    by_contra hnot
    let a := g₀ (g • p) b
    have hmem : ((g • q), (g • p), a) ∈ sep₂ := by
      refine ⟨Set.mem_iUnion₂.2 ⟨(g • p, g • q), hg, b, ⟨hb, hex⟩, rfl⟩, fun h₁ hh₁ h₂ hh₂ ha => ?_⟩
      have hb₁ : b = h₁ • g • p := by
        rw [← hg₀ hex]
        change a • g • p = _
        rw [show a = h₁ * h₂ from ha, mul_smul,
          mem_stabilizer_iff.1 (show h₂ ∈ stabilizer G (g • p) from hh₂)]
      have := (hBcr _ b hb).smul hstep h₁⁻¹
      rw [hb₁, inv_smul_smul,
        show h₁⁻¹ • g • q = g • q from inv_smul_eq_iff.2
          (mem_stabilizer_iff.1 (show h₁ ∈ stabilizer G (g • q) from hh₁)).symm] at this
      exact hnot ((HalfspaceSystem.crosses_smul_iff hstep g).1 this.symm)
    -- `a • (g • p) = b = h⁻¹ k' • (g • p)`, so `a` lies in `Stab (g • q) * Stab (g • p) * K`
    let k' := g * k * g⁻¹
    let h' := (h⁻¹ * k')⁻¹ * a
    have hh' : h' ∈ stabilizer G (g • p) := by
      rw [mem_stabilizer_iff, mul_smul, show a • g • p = b from hg₀ hex, inv_smul_eq_iff,
        mul_smul, hb', inv_smul_smul]
    refine hK₂ _ hmem h⁻¹ (inv_mem hh) h' hh' (h'⁻¹ * k' * h')
      (by simpa using hK.conj_mem k' (hK.conj_mem k hk g) h'⁻¹) ?_
    change a = _
    simp only [h']
    group
  let C : Q → Q → Prop := fun U U' => ∃ p q, Contact X p q ∧ wall p = U ∧ wall q = U'
  have hCsymm : ∀ {U U'}, C U U' → C U' U := fun ⟨p, q, h, h₁, h₂⟩ => ⟨q, p, h.symm, h₂, h₁⟩
  let Γ : SimpleGraph Q :=
    { Adj := fun U U' => U ≠ U' ∧ (C U U' ∨ ∃ M, C U M ∧ C M U')
      symm := ⟨fun U U' ⟨hne, h⟩ =>
        ⟨hne.symm, h.imp hCsymm fun ⟨M, h₁, h₂⟩ => ⟨M, hCsymm h₂, hCsymm h₁⟩⟩⟩
      loopless := ⟨fun U h => h.1 rfl⟩ }
  -- the contacts of a wall that come from one pair up to translation
  let nb : Q → P × P → Set Q := fun U x => {U' | ∃ g : G, g • wall x.1 = U ∧ g • wall x.2 = U'}
  have hnb : ∀ U x, (nb U x).Finite ∧ (nb U x).ncard ≤ K.relIndex (stabilizer G x.1) := by
    intro U x
    rcases Set.eq_empty_or_nonempty (nb U x) with h | ⟨U₀, a, ha, -⟩
    · simp [h]
    let H := stabilizer G x.1
    have : Finite (H ⧸ K.subgroupOf H) := Nat.finite_of_card_ne_zero (hKfin x.1 (hP x.1))
    let f : H ⧸ K.subgroupOf H → Q := Quotient.lift (fun h : H => (a * (h : G)) • wall x.2)
      fun h h' hh => by
        have hc := Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hh)
        refine Quotient.sound' (orbitRel_apply.2
          ⟨⟨(a * h') * ((h⁻¹ * h' : H) : G)⁻¹ * (a * h')⁻¹, hK.conj_mem _ (inv_mem hc) _⟩, ?_⟩)
        simp [Subgroup.smul_def, mul_smul]
    have hsub : nb U x ⊆ Set.range f := by
      rintro _ ⟨g, hg, rfl⟩
      rw [← ha] at hg
      obtain ⟨k, hk⟩ := orbitRel_apply.1 (Quotient.exact' hg)
      change (k : G) • a • x.1 = g • x.1 at hk
      refine ⟨QuotientGroup.mk ⟨a⁻¹ * (k : G)⁻¹ * g, ?_⟩, ?_⟩
      · simp [H, mem_stabilizer_iff, mul_smul, ← hk]
      · refine Quotient.sound' (orbitRel_apply.2 ⟨k⁻¹, ?_⟩)
        simp [Subgroup.smul_def, mul_smul]
    refine ⟨(Set.finite_range f).subset hsub,
      (Set.ncard_le_ncard hsub (Set.finite_range f)).trans ?_⟩
    exact (Finite.card_range_le f).trans_eq rfl
  let N₁ : Q → Set Q := fun U => ⋃ x ∈ hs.toFinset, nb U x
  let m := ∑ x ∈ hs.toFinset, K.relIndex (stabilizer G x.1)
  have hN₁ : ∀ {U U'}, C U U' → U' ∈ N₁ U := by
    rintro _ _ ⟨p, q, hpq, rfl, rfl⟩
    obtain ⟨g, hg⟩ := hscov p q hpq
    refine Set.mem_iUnion₂.2 ⟨_, hs.mem_toFinset.2 hg, g⁻¹, ?_, ?_⟩ <;>
      exact congrArg wall (inv_smul_smul g _)
  have hN₁fin : ∀ U, (N₁ U).Finite := fun U =>
    hs.toFinset.finite_toSet.biUnion fun x _ => (hnb U x).1
  have hN₁card : ∀ U, (N₁ U).ncard ≤ m := fun U =>
    (Finset.set_ncard_biUnion_le _ _).trans (Finset.sum_le_sum fun x _ => (hnb U x).2)
  let N₂ : Q → Set Q := fun U => N₁ U ∪ ⋃ M ∈ (hN₁fin U).toFinset, N₁ M
  have hsub : ∀ U, Γ.neighborSet U ⊆ N₂ U := by
    rintro U U' ⟨-, h | ⟨M, h₁, h₂⟩⟩
    · exact Or.inl (hN₁ h)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨M, (hN₁fin U).mem_toFinset.2 (hN₁ h₁), hN₁ h₂⟩)
  have hN₂fin : ∀ U, (N₂ U).Finite := fun U =>
    (hN₁fin U).union ((hN₁fin U).toFinset.finite_toSet.biUnion fun M _ => hN₁fin M)
  let lf : Γ.LocallyFinite := fun U => ((hN₂fin U).subset (hsub U)).fintype
  have hCsmul : ∀ (g : G) {U U' : Q}, C U U' → C (g • U) (g • U') := by
    rintro g _ _ ⟨p, q, ⟨hne, v, ⟨w, hw⟩, w', hw'⟩, rfl, rfl⟩
    exact ⟨g • p, g • q, ⟨fun h => hne (MulAction.injective g h), g • v, ⟨g • w, hstep g hw⟩,
      g • w', hstep g hw'⟩, rfl, rfl⟩
  have hCnext : ∀ {v : V} {p q : P}, (∃ w, X.Step v p w) → (∃ w, X.Step v q w) → p ≠ q →
      C (wall p) (wall q) := fun {v p q} hp hq hne => ⟨p, q, ⟨hne, v, hp, hq⟩, rfl, rfl⟩
  let D : GluingSetting G V P Q :=
    { X := X
      smul_step := hstep
      Γ := Γ
      smul_adj := fun g {U U'} ⟨hne, h⟩ => ⟨fun e => hne (MulAction.injective g e),
        h.imp (hCsmul g) fun ⟨M, h₁, h₂⟩ => ⟨g • M, hCsmul g h₁, hCsmul g h₂⟩⟩
      wall := wall
      wall_smul := fun g p => rfl
      adj_wall := fun {v p q} hp hq hne =>
        ⟨hwall ⟨hne, v, hp, hq⟩, Or.inl (hCnext hp hq hne)⟩
      finite_next := hnext
      finite_stabilizer := hstab }
  refine ⟨Q, inferInstance, D, rfl, ?_, ?_, ?_, lf, m + m * m, fun U => ?_⟩
  · have := countable_hyperplanes X hnext hP
    exact Quotient.mk''_surjective.countable
  · rintro v p q hp hq hne ⟨a, b, ha, hb, hab⟩
    obtain ⟨k₁, hk₁⟩ := orbitRel_apply.1 (Quotient.exact' ha)
    obtain ⟨k₂, hk₂⟩ := orbitRel_apply.1 (Quotient.exact' hb)
    change (k₁ : G) • q = a at hk₁
    change (k₂ : G) • p = b at hk₂
    refine hinter ⟨hne, v, hp, hq⟩ _ (mul_mem (inv_mem k₁.2) k₂.2) ?_
    have := hab.smul hstep (k₁ : G)⁻¹
    rw [← hk₁, ← hk₂, inv_smul_smul] at this
    rwa [mul_smul]
  · rintro v p q U hp hq ⟨a, b, ha, hb, hab⟩
    by_cases hU : D.wall p = U
    · exact Or.inl hU
    obtain ⟨u, hua, hub⟩ := hab.exists_nextTo
    have hqU : C (D.wall q) U := ha ▸ hb ▸ hCnext hua hub hab.ne
    refine Or.inr ⟨hU, ?_⟩
    by_cases hpq : p = q
    · exact Or.inl (hpq ▸ hqU)
    · exact Or.inr ⟨D.wall q, hCnext hp hq hpq, hqU⟩
  · let _ := lf U
    change Γ.degree U ≤ _
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
    refine (Set.ncard_le_ncard (hsub U) (hN₂fin U)).trans
      ((Set.ncard_union_le _ _).trans (add_le_add (hN₁card U) ?_))
    refine (Finset.set_ncard_biUnion_le _ _).trans ((Finset.sum_le_card_nsmul _ _ m
      fun M _ => hN₁card M).trans ?_)
    rw [smul_eq_mul, ← Set.ncard_eq_toFinset_card _ (hN₁fin U)]
    exact Nat.mul_le_mul_right m (hN₁card U)

end CubeComplex.Agol
