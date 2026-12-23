/-
The unglued blocks with which Agol's gluing starts.
-/
import Canon.Lemmas.CubeComplex.Agol.Assembly
import Canon.Lemmas.CubeComplex.Agol.ColouringMeasure
import Canon.Lemmas.CubeComplex.Agol.InvariantWeights
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The initial blocks

A block is a vertex with a class of colourings below the walls next to it. An invariant measure
on proper colourings gives every class a weight, constant on orbits, additive, and divisible by
the orders of stabilisers. Free orbits of blocks in these numbers form an assembly with no edge
glued in which the two sides of every edge balance.
-/

open MulAction MeasureTheory

universe u

namespace CubeComplex.Agol

variable {G V P W : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G W]
  (D : GluingSetting G V P W) (n : ℕ)

/-- The colourings that agree with `c` below every wall next to `v`. -/
def GluingSetting.vertexClass (v : V) (c : W → Fin n) : Set (W → Fin n) :=
  {d | ∀ p, D.NextTo v p → LowerAgree D.Γ (D.wall p) c d}

/-- A vertex with a class of colourings there. -/
abbrev GluingSetting.Atom : Type u :=
  {a : V × Set (W → Fin n) // ∃ c, D.vertexClass n a.1 c = a.2}

variable {D n}

theorem GluingSetting.mem_vertexClass_self (v : V) (c : W → Fin n) : c ∈ D.vertexClass n v c :=
  fun _ _ => (lowerAgree_equivalence D.Γ _).refl c

theorem GluingSetting.vertexClass_eq_of_mem {v : V} {c d : W → Fin n}
    (h : d ∈ D.vertexClass n v c) : D.vertexClass n v d = D.vertexClass n v c :=
  Set.ext fun _ => ⟨fun he p hp => (h p hp).trans D.Γ (he p hp),
    fun he p hp => ((h p hp).symm D.Γ).trans D.Γ (he p hp)⟩

theorem GluingSetting.vertexClass_smul (g : G) (v : V) (c : W → Fin n) :
    D.vertexClass n (g • v) (fun U => c (g⁻¹ • U)) =
      {d : W → Fin n | (fun U => d (g • U)) ∈ D.vertexClass n v c} := by
  have key : ∀ (U : W) (d : W → Fin n), LowerAgree D.Γ (g • U) (fun U => c (g⁻¹ • U)) d ↔
      LowerAgree D.Γ U c (fun U => d (g • U)) := by
    intro U d
    have hc : (fun U => c (g⁻¹ • U)) ∘ D.wallIso g = c :=
      funext fun U => congrArg c (inv_smul_smul g U)
    refine (lowerAgree_comp_iff D.Γ (D.wallIso g) _ d U).symm.trans ?_
    rw [hc]
    rfl
  ext d
  refine ⟨fun h p hp => ?_, fun h p hp => ?_⟩
  · have := h (g • p) (D.nextTo_smul g hp)
    rwa [D.wall_smul, key] at this
  · have := h (g⁻¹ • p) (by simpa using D.nextTo_smul g⁻¹ hp)
    rwa [← key, ← D.wall_smul, smul_inv_smul] at this

instance GluingSetting.atomMulAction : MulAction G (D.Atom n) where
  smul g a := ⟨(g • a.1.1, {d : W → Fin n | (fun U => d (g • U)) ∈ a.1.2}),
    a.2.elim fun c hc => ⟨fun U => c (g⁻¹ • U), by rw [GluingSetting.vertexClass_smul, hc]⟩⟩
  one_smul a := Subtype.ext <| Prod.ext (one_smul G a.1.1) <|
    Set.ext fun d => show (fun U => d ((1 : G) • U)) ∈ a.1.2 ↔ d ∈ a.1.2 by simp
  mul_smul g h a := Subtype.ext <| Prod.ext (mul_smul g h a.1.1) <|
    Set.ext fun d => show (fun U => d ((g * h) • U)) ∈ a.1.2 ↔
      (fun U => d (g • h • U)) ∈ a.1.2 by simp [mul_smul]

variable [D.Γ.LocallyFinite]

theorem GluingSetting.isClopen_vertexClass (v : V) (c : W → Fin n) :
    IsClopen (D.vertexClass n v c) := by
  have : D.vertexClass n v c =
      ⋂ p ∈ {p | D.NextTo v p}, {d | LowerAgree D.Γ (D.wall p) c d} := by
    ext; simp [GluingSetting.vertexClass]
  rw [this]
  exact (D.finite_next v).isClopen_biInter fun p _ => isClopen_setOf_lowerAgree D.Γ _ c

theorem GluingSetting.finite_atoms (v : V) : {a : D.Atom n | a.1.1 = v}.Finite := by
  classical
  have hcl : (Set.range (D.vertexClass n v)).Finite := by
    have := (D.finite_next v).to_subtype
    let I := {p | ∃ w, D.X.Step v p w}
    have := fun p : I => (finite_lowerAgree_classes (n := n) D.Γ (D.wall p.1)).to_subtype
    refine ((Set.toFinite
      (Set.univ : Set (∀ p : I, ↑(Set.range fun c => {d | LowerAgree D.Γ (D.wall p.1) c d})))).image
        fun f => ⋂ p : I, (f p).1).subset ?_
    rintro _ ⟨c, rfl⟩
    refine ⟨fun p => ⟨_, c, rfl⟩, Set.mem_univ _, ?_⟩
    ext d
    simp [GluingSetting.vertexClass, GluingSetting.NextTo, I]
  refine ((hcl.image (Prod.mk v)).preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨⟨_, C⟩, c, hc⟩ rfl
  exact ⟨C, ⟨c, hc⟩, rfl⟩

theorem GluingSetting.finite_atom_orbits [Finite (orbitRel.Quotient G V)] :
    Finite (orbitRel.Quotient G (D.Atom n)) := by
  have : ∀ o : orbitRel.Quotient G V, Finite {a : D.Atom n | a.1.1 = o.out} :=
    fun o => (GluingSetting.finite_atoms o.out).to_subtype
  refine Finite.of_surjective (fun x : Σ o : orbitRel.Quotient G V,
    {a : D.Atom n | a.1.1 = o.out} => (Quotient.mk'' x.2.1 : orbitRel.Quotient G (D.Atom n))) ?_
  intro o
  refine Quotient.inductionOn' o fun a => ?_
  obtain ⟨g, hg⟩ := Quotient.mk_out' (s₁ := orbitRel G V) a.1.1
  exact ⟨⟨Quotient.mk'' a.1.1, g • a, hg⟩, Quotient.sound' ⟨g, rfl⟩⟩

/-- The atoms over `v` below a class at a wall next to `v` partition that class. -/
theorem GluingSetting.exists_atoms_partition (v : V) {p : P} (hp : D.NextTo v p)
    (c : W → Fin n) :
    ∃ T : Finset (D.Atom n), (T : Set (D.Atom n)).PairwiseDisjoint (fun a => a.1.2) ∧
      ⋃ a ∈ T, a.1.2 = {d | LowerAgree D.Γ (D.wall p) c d} ∧
      ∀ (a : D.Atom n) (d : W → Fin n), d ∈ a.1.2 →
        (a ∈ T ↔ a.1.1 = v ∧ LowerAgree D.Γ (D.wall p) c d) := by
  classical
  let T := ((GluingSetting.finite_atoms v).subset (fun a (ha : a.1.1 = v ∧
    a.1.2 ⊆ {d | LowerAgree D.Γ (D.wall p) c d}) => ha.1) :
    {a : D.Atom n | a.1.1 = v ∧ a.1.2 ⊆ {d | LowerAgree D.Γ (D.wall p) c d}}.Finite).toFinset
  have hT : ∀ {a}, a ∈ T ↔ a.1.1 = v ∧ a.1.2 ⊆ {d | LowerAgree D.Γ (D.wall p) c d} := by
    simp [T]
  have hclass : ∀ (a : D.Atom n) d, a.1.1 = v → d ∈ a.1.2 → a.1.2 = D.vertexClass n v d := by
    intro a d hav hd
    obtain ⟨c', hc'⟩ := a.2
    rw [← hc', hav] at hd ⊢
    exact (GluingSetting.vertexClass_eq_of_mem hd).symm
  refine ⟨T, fun a ha b hb hab => Set.disjoint_left.2 fun d hda hdb => hab ?_, ?_, ?_⟩
  · exact Subtype.ext <| Prod.ext ((hT.1 ha).1.trans (hT.1 hb).1.symm)
      ((hclass a d (hT.1 ha).1 hda).trans (hclass b d (hT.1 hb).1 hdb).symm)
  · refine Set.Subset.antisymm (Set.iUnion₂_subset fun a ha => (hT.1 ha).2) fun d hd => ?_
    refine Set.mem_iUnion₂.2 ⟨⟨(v, D.vertexClass n v d), d, rfl⟩, hT.2 ⟨rfl, ?_⟩,
      GluingSetting.mem_vertexClass_self v d⟩
    exact fun d' hd' => hd.trans D.Γ (hd' p hp)
  · intro a d hd
    rw [hT]
    refine and_congr_right fun hv => ⟨fun h => h hd, fun h d' hd' => ?_⟩
    rw [hclass _ _ hv hd] at hd'
    exact h.trans D.Γ (hd' p hp)

/-- Free orbits over the points of a set with an action, as many as a weight asks. -/
theorem nat_card_fibre_free {α : Type u} [MulAction G α] (N : α → ℕ)
    (hN : ∀ (g : G) a, N (g • a) = N a)
    (hdvd : ∀ o : orbitRel.Quotient G α, Nat.card (stabilizer G o.out) ∣ N o.out) (a : α) :
    Nat.card {s : G × Σ o : orbitRel.Quotient G α,
      ULift.{u} (Fin (N o.out / Nat.card (stabilizer G o.out))) // s.1 • s.2.1.out = a} = N a := by
  let o : orbitRel.Quotient G α := Quotient.mk'' a
  obtain ⟨g₀, hg₀⟩ : ∃ g : G, g • o.out = a :=
    (Quotient.mk_out' (s₁ := orbitRel G α) a).elim fun g hg => ⟨g⁻¹, by simp [o, ← hg]⟩
  let e : stabilizer G o.out × ULift.{u} (Fin (N o.out / Nat.card (stabilizer G o.out))) →
      {s : G × Σ o : orbitRel.Quotient G α,
        ULift.{u} (Fin (N o.out / Nat.card (stabilizer G o.out))) // s.1 • s.2.1.out = a} :=
    fun x => ⟨(g₀ * x.1.1, ⟨o, x.2⟩), by
      change (g₀ * x.1.1) • o.out = a
      rw [mul_smul, x.1.2, hg₀]⟩
  have he : Function.Bijective e := by
    refine ⟨fun x y hxy => ?_, fun s => ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 hxy)
      exact Prod.ext (Subtype.ext (mul_left_cancel h₁)) (eq_of_heq (Sigma.ext_iff.1 h₂).2)
    · obtain ⟨⟨g, o', i⟩, hs⟩ := s
      change g • o'.out = a at hs
      obtain rfl : o' = o := by
        simp only [o, ← hs]
        exact (Quotient.out_eq' o').symm.trans (Quotient.sound' ⟨g⁻¹, inv_smul_smul g _⟩)
      exact ⟨(⟨g₀⁻¹ * g, by simp [mem_stabilizer_iff, mul_smul, hs, inv_smul_eq_iff, hg₀]⟩, i),
        Subtype.ext (Prod.ext (mul_inv_cancel_left g₀ g) rfl)⟩
  rw [← Nat.card_eq_of_bijective e he, Nat.card_prod, Nat.card_congr Equiv.ulift,
    Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]
  refine (Nat.mul_div_cancel' (hdvd o)).trans ?_
  rw [← hg₀, hN]

/-- The points over a finite set are counted fibre by fibre. -/
theorem nat_card_preimage_finset {σ α : Type*} (f : σ → α) (T : Finset α)
    (hfin : ∀ a ∈ T, Finite {s // f s = a}) :
    Nat.card {s // f s ∈ T} = ∑ a ∈ T, Nat.card {s // f s = a} := by
  have : ∀ a : T, Finite {s // f s = a.1} := fun a => hfin a.1 a.2
  let e : {s // f s ∈ T} ≃ Σ a : T, {s : σ // f s = a.1} :=
    { toFun := fun s => ⟨⟨f s.1, s.2⟩, ⟨s.1, rfl⟩⟩
      invFun := fun x => ⟨x.2.1, by rw [x.2.2]; exact x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨a, ha⟩, s, hs⟩
        dsimp only at hs
        subst hs
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_coe_sort T fun a => Nat.card {s // f s = a}

/-- The unglued assembly: free orbits of blocks in the numbers given by an invariant measure on
proper colourings. -/
theorem exists_initial [Countable W] [Finite (orbitRel.Quotient G V)] [Nonempty V] {k : ℕ}
    (hdeg : ∀ U, D.Γ.degree U ≤ k) :
    ∃ (S : Type u) (_ : MulAction G S) (A : Assembly D (k + 1) (k + 1) S),
      Nonempty S ∧ ∀ s, A.compStab s = ⊥ := by
  classical
  obtain ⟨μ, hproper, hinv⟩ := exists_invariant_colouring_measure D.Γ hdeg
  have := D.finite_atom_orbits (n := k + 1)
  let _ : Fintype (orbitRel.Quotient G (D.Atom (k + 1))) := Fintype.ofFinite _
  have hstabfin : ∀ a : D.Atom (k + 1), Finite (stabilizer G a) := fun a =>
    ((D.finite_stabilizer a.1.1).subset fun g (hg : g • a = a) =>
      congrArg (fun b : D.Atom (k + 1) => b.1.1) hg).to_subtype
  let cardStab : D.Atom (k + 1) → ℕ := fun a => Nat.card (stabilizer G a)
  let m := ∏ o : orbitRel.Quotient G (D.Atom (k + 1)), cardStab o.out
  have hm : 0 < m := Finset.prod_pos fun o _ => by
    have := hstabfin o.out
    exact Nat.card_pos
  have hmeas : ∀ a : D.Atom (k + 1), MeasurableSet a.1.2 := fun a => a.2.elim fun c hc =>
    hc ▸ (GluingSetting.isClopen_vertexClass a.1.1 c).isClosed.measurableSet
  have hSinv : ∀ (g : G) (a : D.Atom (k + 1)),
      (μ : Measure (W → Fin (k + 1))) (g • a).1.2 =
        (μ : Measure (W → Fin (k + 1))) a.1.2 := fun g a => by
    conv_rhs => rw [← hinv (D.wallIso g)]
    rw [Measure.map_apply (f := fun c : W → Fin (k + 1) => c ∘ D.wallIso g)
      (measurable_pi_lambda _ fun U => measurable_pi_apply _) (hmeas a)]
    rfl
  obtain ⟨N, hNg, hNdvd, hNpos, hNadd⟩ := exists_invariant_nat_weights
    (μ : Measure (W → Fin (k + 1))) (fun a : D.Atom (k + 1) => a.1.2) hmeas hSinv hm
  -- a proper colouring in every class of positive weight
  let bad : Set (W → Fin (k + 1)) := {c | ∃ U U', D.Γ.Adj U U' ∧ c U = c U'}
  have hbad : (μ : Measure (W → Fin (k + 1))) bad = 0 := by
    have : bad = ⋃ x : {x : W × W // D.Γ.Adj x.1 x.2}, {c | c x.1.1 = c x.1.2} := by
      ext c
      simp [bad]
    rw [this]
    exact measure_iUnion_null fun x => hproper _ _ x.2
  have hcol : ∀ a : D.Atom (k + 1), 0 < N a →
      ∃ c ∈ a.1.2, ∀ U U', D.Γ.Adj U U' → c U ≠ c U' := by
    intro a ha
    by_contra hcon
    push Not at hcon
    exact ((hNpos a).1 ha).ne'
      (measure_mono_null (fun c hc => hcon c hc) hbad)
  let Idx : Type u := Σ o : orbitRel.Quotient G (D.Atom (k + 1)),
    ULift.{u} (Fin (N o.out / cardStab o.out))
  have hIdxpos : ∀ i : Idx, 0 < N i.1.out := fun i =>
    Nat.pos_of_ne_zero fun h => absurd i.2.down.isLt (by simp [h])
  choose colOf hcolmem hcolne using fun i : Idx => hcol i.1.out (hIdxpos i)
  let S : Type u := G × Idx
  let _ : MulAction G S :=
    { smul := fun g s => (g * s.1, s.2)
      one_smul := fun s => Prod.ext (one_mul s.1) rfl
      mul_smul := fun g h s => Prod.ext (mul_assoc g h s.1) rfl }
  let atomOf : S → D.Atom (k + 1) := fun s => s.1 • s.2.1.out
  let col : S → W → Fin (k + 1) := fun s U => colOf s.2 (s.1⁻¹ • U)
  have hcol_smul : ∀ (g : G) (s : S) (U : W), col (g • s) (g • U) = col s U := fun g s U =>
    congrArg (colOf s.2) (show (g * s.1)⁻¹ • g • U = s.1⁻¹ • U by simp [mul_smul])
  have hcolmem' : ∀ s : S, col s ∈ (atomOf s).1.2 := fun s => by
    change (fun U => col s (s.1 • U)) ∈ s.2.1.out.1.2
    simp only [col, inv_smul_smul]
    exact hcolmem s.2
  have hdvd : ∀ o : orbitRel.Quotient G (D.Atom (k + 1)),
      Nat.card (stabilizer G o.out) ∣ N o.out := fun o => by
    have h : cardStab o.out ∣ m :=
      Finset.dvd_prod_of_mem (fun o : orbitRel.Quotient G (D.Atom (k + 1)) => cardStab o.out)
        (Finset.mem_univ o)
    exact h.trans (hNdvd o.out)
  have hfibre : ∀ a, Nat.card {s : S // atomOf s = a} = N a := fun a =>
    nat_card_fibre_free N hNg hdvd a
  -- the balance of the two sides of an edge
  have hfin : ∀ a, Finite {s : S // atomOf s = a} := fun a => by
    rcases Nat.eq_zero_or_pos (N a) with h | h
    · refine Finite.of_injective (fun _ => (0 : Fin 1)) fun s => ?_
      have := hIdxpos s.1.2
      rw [← hNg s.1.1, show s.1.1 • s.1.2.1.out = a from s.2, h] at this
      exact absurd this (lt_irrefl 0)
    · exact Nat.finite_of_card_ne_zero (by rw [hfibre]; exact h.ne')
  have hcount : ∀ (v : V) (p : P) (c : W → Fin (k + 1)), D.NextTo v p →
      ∃ T : Finset (D.Atom (k + 1)), (T : Set (D.Atom (k + 1))).PairwiseDisjoint (fun a => a.1.2) ∧
        ⋃ a ∈ T, a.1.2 = {d | LowerAgree D.Γ (D.wall p) c d} ∧
        Nat.card {s : S // (atomOf s).1.1 = v ∧ LowerAgree D.Γ (D.wall p) c (col s)} =
          ∑ a ∈ T, N a := by
    intro v p c hp
    obtain ⟨T, hd, hu, hT⟩ := GluingSetting.exists_atoms_partition v hp c
    refine ⟨T, hd, hu, ?_⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun s => (hT _ _ (hcolmem' s)).symm),
      nat_card_preimage_finset atomOf T fun a _ => hfin a]
    exact Finset.sum_congr rfl fun a _ => hfibre a
  refine ⟨S, inferInstance,
    { proj := fun s => (atomOf s).1.1
      next := fun _ _ _ => False
      step := False.elim
      right_unique := fun h => h.elim
      next_symm := False.elim
      next_square := fun h => h.elim
      free := fun {g s} h => mul_eq_right.1 (Prod.ext_iff.1 h).1
      finite_orbits := Finite.of_surjective
        (fun i : Idx => (Quotient.mk'' ((1 : G), i) : orbitRel.Quotient G S))
        (fun o => Quotient.inductionOn' o fun s => ⟨s.2, Quotient.sound' ⟨s.1⁻¹,
          Prod.ext (inv_mul_cancel s.1) rfl⟩⟩)
      proj_smul := fun g s => mul_smul g s.1 s.2.1.out.1.1
      next_smul := fun _ {_ _ _} h => h.elim
      col := col
      col_smul := hcol_smul
      col_ne := fun s {U U'} h => hcolne s.2 _ _ (D.smul_adj s.1⁻¹ h)
      next_iff := fun s p => ⟨fun ⟨_, h⟩ => h.elim,
        fun h => absurd h.2 (by have := (col s (D.wall p)).isLt; omega)⟩
      agree := fun h => h.elim
      balanced := fun {v p w} hvw c _ => by
        obtain ⟨T₁, hd₁, hu₁, hn₁⟩ := hcount v p c ⟨w, hvw⟩
        obtain ⟨T₂, hd₂, hu₂, hn₂⟩ := hcount w p c ⟨v, hvw.symm⟩
        exact hn₁.trans ((hNadd T₁ T₂ hd₁ hd₂ (hu₁.trans hu₂.symm)).trans hn₂.symm)
      no_cube_fix := fun {g s Q l} hQ _ _ hl _ => ?_ }, ?_, fun s => ?_⟩
  · generalize hy : g • s = y at hl
    cases hl with
    | nil => exact mul_eq_right.1 (Prod.ext_iff.1 hy).1
    | cons h _ => exact h.elim
  · obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨a, ha⟩ : ∃ a : D.Atom (k + 1), 0 < N a := by
      by_contra hcon
      push Not at hcon
      have hnull : ∀ a : D.Atom (k + 1), (μ : Measure (W → Fin (k + 1))) a.1.2 = 0 := fun a =>
        le_antisymm (not_lt.1 fun h => absurd ((hNpos a).2 h) (not_lt.2 (hcon a))) zero_le
      have hcover : (Set.univ : Set (W → Fin (k + 1))) ⊆
          ⋃ a ∈ {a : D.Atom (k + 1) | a.1.1 = v}, a.1.2 := fun d _ =>
        Set.mem_iUnion₂.2 ⟨⟨(v, D.vertexClass (k + 1) v d), d, rfl⟩, rfl,
          GluingSetting.mem_vertexClass_self v d⟩
      have := measure_mono_null hcover
        ((measure_biUnion_null_iff (GluingSetting.finite_atoms v).countable).2 fun a _ => hnull a)
      simp at this
    have hne : 0 < Nat.card {s : S // atomOf s = a} := by rw [hfibre]; exact ha
    obtain ⟨x⟩ := (Nat.card_pos_iff.1 hne).1
    exact ⟨x.1⟩
  · refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
    obtain ⟨l, hl⟩ := hg
    generalize hy : g • s = y at hl
    cases hl with
    | nil => exact mul_eq_right.1 (Prod.ext_iff.1 hy).1
    | cons h _ => exact h.elim

end CubeComplex.Agol
