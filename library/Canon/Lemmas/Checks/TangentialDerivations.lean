import Canon.Algebra.Lie.TangentialDerivation
import Canon.Lemmas.Algebra.Lie.FreeCentralizer
import Canon.Lemmas.Algebra.Lie.FreeElimination
import Canon.Lemmas.ChordDiagram.DrinfeldKohno

/-!
# The Drinfeld–Kohno Lie algebra as a Lie algebra of derivations

Alekseev and Torossian (*The Kashiwara–Vergne conjecture and Drinfeld's associators*, Proposition
3.3) find the Drinfeld–Kohno Lie algebra among the tangential derivations of the free Lie algebra
on `x_1, …, x_n`: the derivation `t^{i,j}` sends `x_i` to `⁅x_i, x_j⁆`, `x_j` to `⁅x_j, x_i⁆` and
the other generators to zero.

* `Checks.Chords.exists_injective_tangentialDerivations`: the generators `t_ij` go to the `t^{i,j}`
  under an injective map of Lie algebras, and all its values annihilate `x_1 + ⋯ + x_n`.
-/

namespace Checks.Chords

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra FreeLieAlgebra

section Relations

variable (R : Type*) [CommRing R] {n : ℕ}

/-- Two derivations of a free Lie algebra that agree on the generators are equal. -/
theorem derivation_ext {X : Type*}
    {D E : LieDerivation R (FreeLieAlgebra R X) (FreeLieAlgebra R X)}
    (h : ∀ x, D (of R x) = E (of R x)) : D = E :=
  LieDerivation.ext_of_lieSpan_eq_top (Set.range (of R))
    (eq_top_of_forall_of_mem fun x => LieSubalgebra.subset_lieSpan ⟨x, rfl⟩)
    (by rintro _ ⟨x, rfl⟩; exact h x)

/-- The derivation `t^{i,j}` for two distinct generators. -/
theorem exists_tangential (i j : Fin n) :
    ∃ D : tangentialDerivations R n,
      ∀ k, (D : LieDerivation R _ _) (of R k) =
        if k = i then ⁅of R i, of R j⁆ else if k = j then ⁅of R j, of R i⁆ else 0 := by
  obtain ⟨D, hD⟩ := exists_derivation (R := R) fun k : Fin n =>
    if k = i then ⁅of R i, of R j⁆ else if k = j then ⁅of R j, of R i⁆ else 0
  refine ⟨⟨D, fun k => ?_⟩, hD⟩
  rw [hD]
  split_ifs with h1 h2
  · exact ⟨of R j, by rw [h1]⟩
  · exact ⟨of R i, by rw [h2]⟩
  · exact ⟨0, (lie_zero _).symm⟩

/-- The generators of the Drinfeld–Kohno Lie algebra go to the derivations `t^{i,j}` under a map of
Lie algebras. -/
theorem exists_lieHom_tangentialDerivations :
    ∃ φ : DrinfeldKohnoLieAlgebra R n →ₗ⁅R⁆ tangentialDerivations R n,
      ∀ (i j : Fin n) (h : i ≠ j) (k : Fin n),
        (φ (gen R i j h) : LieDerivation R _ _) (of R k) =
          if k = i then ⁅of R i, of R j⁆ else if k = j then ⁅of R j, of R i⁆ else 0 := by
  choose D hD using exists_tangential R (n := n)
  obtain ⟨φ, hφ⟩ := exists_lieHom R D (fun i j hij => Subtype.ext (derivation_ext R fun k => by
      rw [hD, hD]
      by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp_all))
    (fun i j l m hij hlm hil him hjl hjm => Subtype.ext (derivation_ext R fun k => by
      rw [LieSubalgebra.coe_bracket, LieDerivation.commutator_apply, hD, hD]
      split_ifs <;> simp_all [hil.symm, him.symm, hjl.symm, hjm.symm]))
    (fun i j l hij hil hjl => Subtype.ext (derivation_ext R fun k => by
      rw [LieSubalgebra.coe_bracket, LieDerivation.commutator_apply, AddMemClass.coe_add,
        LieDerivation.add_apply, LieDerivation.add_apply, hD, hD, hD]
      have key : ∀ a b c : FreeLieAlgebra R (Fin n), ⁅a, ⁅b, c⁆⁆ = ⁅b, ⁅a, c⁆⁆ - ⁅c, ⁅a, b⁆⁆ ∧
          ⁅a, ⁅c, b⁆⁆ = ⁅c, ⁅a, b⁆⁆ - ⁅b, ⁅a, c⁆⁆ := fun a b c => by
        have h : ⁅a, ⁅b, c⁆⁆ = ⁅b, ⁅a, c⁆⁆ - ⁅c, ⁅a, b⁆⁆ := by
          rw [leibniz_lie a b c, ← lie_skew c ⁅a, b⁆, sub_neg_eq_add, add_comm]
        exact ⟨h, by rw [← lie_skew c b, lie_neg, h, neg_sub]⟩
      by_cases h1 : k = i
      · subst h1
        simp [hD, hij, hil, hjl, hij.symm, hil.symm, hjl.symm]
        obtain ⟨e1, e2⟩ := key (of R k) (of R j) (of R l)
        rw [e1, e2]
        abel
      by_cases h2 : k = j
      · subst h2
        simp [hD, hij, hil, hjl, hij.symm, hil.symm, hjl.symm]
        obtain ⟨e1, e2⟩ := key (of R k) (of R i) (of R l)
        rw [e1, e2]
        abel
      by_cases h3 : k = l
      · subst h3
        simp [hD, hij.symm, hil.symm, hjl.symm]
        rw [← lie_skew (of R i), lie_neg, neg_add_cancel]
      simp [h1, h2, h3]))
  exact ⟨φ, fun i j h k => by rw [hφ i j h, hD]⟩

/-- A property that holds for the generators of a free Lie algebra and passes to linear combinations
and brackets holds for every element. -/
theorem free_induction {X : Type*} {P : FreeLieAlgebra R X → Prop} (hof : ∀ x, P (of R x))
    (hzero : P 0) (hadd : ∀ a b, P a → P b → P (a + b)) (hsmul : ∀ (c : R) a, P a → P (c • a))
    (hlie : ∀ a b, P a → P b → P ⁅a, b⁆) (a : FreeLieAlgebra R X) : P a := by
  let S : LieSubalgebra R (FreeLieAlgebra R X) :=
    { carrier := {a | P a}
      zero_mem' := hzero
      add_mem' := fun {a b} => hadd a b
      smul_mem' := hsmul
      lie_mem' := fun {a b} => hlie a b }
  have hS : S = ⊤ := eq_top_of_forall_of_mem hof
  exact (hS ▸ LieSubalgebra.mem_top a : a ∈ S)

end Relations

section Injective

variable {K : Type*} [Field K] [CharZero K]

/-- A map of Lie algebras that sends the generators of the Drinfeld–Kohno Lie algebra to the
derivations `t^{i,j}` is injective. -/
theorem injective_tangentialDerivations : ∀ {n : ℕ}
    (φ : DrinfeldKohnoLieAlgebra K n →ₗ⁅K⁆ tangentialDerivations K n),
    (∀ (i j : Fin n) (h : i ≠ j) (k : Fin n),
      (φ (gen K i j h) : LieDerivation K _ _) (of K k) =
        if k = i then ⁅of K i, of K j⁆ else if k = j then ⁅of K j, of K i⁆ else 0) →
      Function.Injective φ := by
  intro n
  induction n with
  | zero =>
    intro φ _ a b _
    have h0 : ({x | ∃ i j, i ≠ j ∧ x = genFamily K i j} : Set (DrinfeldKohnoLieAlgebra K 0)) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, _⟩ => i.elim0
    have hgen := lieSpan_genFamily K (n := 0)
    rw [h0, LieSubalgebra.span_empty] at hgen
    have h : ∀ y : DrinfeldKohnoLieAlgebra K 0, y = 0 := fun y => by
      simpa using (hgen ▸ LieSubalgebra.mem_top y : y ∈ (⊥ : LieSubalgebra K _))
    rw [h a, h b]
  | succ n ih =>
    intro φ hφ
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hl : ∀ i : Fin n, i.castSucc ≠ Fin.last n := fun i => (Fin.castSucc_lt_last i).ne
    have hne : ∀ {i j : Fin n}, i ≠ j → i.castSucc ≠ j.castSucc := fun h e =>
      h (Fin.castSucc_injective n e)
    let inc : FreeLieAlgebra K (Fin n) →ₗ⁅K⁆ FreeLieAlgebra K (Fin (n + 1)) :=
      lift K fun i => of K i.castSucc
    let prj : FreeLieAlgebra K (Fin (n + 1)) →ₗ⁅K⁆ FreeLieAlgebra K (Fin n) :=
      lift K (Fin.lastCases 0 (of K))
    have hinc : ∀ i, inc (of K i) = of K i.castSucc := lift_of_apply _
    have hprj : ∀ i : Fin n, prj (of K i.castSucc) = of K i := fun i => by simp [prj]
    have hprj0 : prj (of K (Fin.last n)) = 0 := by simp [prj]
    have hpi : ∀ u, prj (inc u) = u := LieHom.congr_fun (f := prj.comp inc) (g := LieHom.id)
      (hom_ext fun i => by rw [LieHom.comp_apply, hinc, hprj, LieHom.id_apply])
    -- the derivations of the elements that avoid the last strand
    obtain ⟨φ', hφ'⟩ := exists_lieHom_tangentialDerivations K (n := n)
    obtain ⟨ψ, hψ⟩ := exists_lieHom K (fun i j : Fin n => genFamily K i.castSucc j.castSucc)
      (fun i j _ => genFamily_comm K _ _)
      (fun i j l m hij hlm hil him hjl hjm => lie_genFamily_of_disjoint K _ _ _ _ (hne hij)
        (hne hlm) (hne hil) (hne him) (hne hjl) (hne hjm))
      (fun i j l hij hil hjl => lie_genFamily_add K _ _ _ (hne hij) (hne hil) (hne hjl))
    have h1 : ∀ a u, (φ (ψ a)).1 (inc u) = inc ((φ' a).1 u) := by
      intro a
      have ha : a ∈ LieSubalgebra.lieSpan K (DrinfeldKohnoLieAlgebra K n)
          {x | ∃ i j, i ≠ j ∧ x = genFamily K i j} := by
        rw [lieSpan_genFamily]; exact LieSubalgebra.mem_top a
      induction ha using LieSubalgebra.lieSpan_induction with
      | mem a ha =>
        obtain ⟨i, j, hij, rfl⟩ := ha
        rw [genFamily_of_ne K hij, hψ i j hij, genFamily_of_ne K (hne hij)]
        refine free_induction K (fun k => ?_) (by simp) (fun u v hu hv => by simp [hu, hv])
          (fun c u hu => by simp [hu]) fun u v hu hv => ?_
        · rw [hinc, hφ, hφ']
          simp only [Fin.castSucc_inj]
          split_ifs <;> simp [hinc]
        · rw [LieHom.map_lie, LieDerivation.apply_lie_eq_add, LieDerivation.apply_lie_eq_add, hu,
            hv, map_add, LieHom.map_lie, LieHom.map_lie]
      | zero => simp
      | add a b _ _ ha hb => intro u; simp [ha, hb]
      | smul c a _ ha => intro u; simp [ha]
      | lie a b _ _ ha hb =>
        intro u
        simp only [LieHom.map_lie, LieSubalgebra.coe_bracket, LieDerivation.commutator_apply, ha,
          hb, map_sub]
    -- the derivations of the free part at the last strand
    let ρ := HorizontalAlgebra.lastStrandLie (K := K) (genFamily K (n := n + 1))
    have hρ : ∀ i k, (φ (ρ (of K i))).1 (of K k) =
        if k = i.castSucc then ⁅of K i.castSucc, of K (Fin.last n)⁆
        else if k = Fin.last n then ⁅of K (Fin.last n), of K i.castSucc⁆ else 0 := fun i k => by
      rw [HorizontalAlgebra.lastStrandLie_of, genFamily_of_ne K (hl i), hφ]
    have h2 : ∀ f u, prj ((φ (ρ f)).1 u) = 0 := by
      refine free_induction K (fun i => ?_) (by simp) (fun f g hf hg u => by simp [hf, hg])
        (fun c f hf u => by simp [hf]) fun f g hf hg u => ?_
      · refine free_induction K (fun k => ?_) (by simp) (fun u v hu hv => by simp [hu, hv])
          (fun c u hu => by simp [hu]) fun u v hu hv => ?_
        · rw [hρ]
          split_ifs <;> simp [hprj0]
        · rw [LieDerivation.apply_lie_eq_add, map_add, LieHom.map_lie, LieHom.map_lie, hu, hv,
            lie_zero, zero_lie, add_zero]
      · simp only [LieHom.map_lie, LieSubalgebra.coe_bracket, LieDerivation.commutator_apply,
          map_sub, hf, hg, sub_zero]
    have h3 : ∀ f, ∃ a, (φ (ρ f)).1 (of K (Fin.last n)) = ⁅of K (Fin.last n), a⁆ ∧ prj a = f := by
      refine free_induction K (fun i => ⟨of K i.castSucc, ?_, hprj i⟩) ⟨0, by simp⟩ ?_ ?_ ?_
      · rw [hρ, if_neg (hl i).symm, if_pos rfl]
      · rintro f g ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, by simp [ha, hb], map_add _ _ _⟩
      · rintro c f ⟨a, ha, rfl⟩
        exact ⟨c • a, by simp [ha], map_smul _ _ _⟩
      · rintro f g ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
        refine ⟨⁅a, b⁆ + (φ (ρ f)).1 b - (φ (ρ g)).1 a, ?_, ?_⟩
        · simp only [LieHom.map_lie, LieSubalgebra.coe_bracket, LieDerivation.commutator_apply, ha,
            hb, LieDerivation.apply_lie_eq_add, lie_add, lie_sub,
            leibniz_lie (of K (Fin.last n)) a b]
          rw [← lie_skew a ⁅of K (Fin.last n), b⁆]
          abel
        · rw [map_sub, map_add, h2, h2, LieHom.map_lie, ha', hb', add_zero, sub_zero]
    obtain ⟨f, x, hx, rfl⟩ := HorizontalAlgebra.exists_eq_lastStrandLie_add (genFamily K)
      (genFamily_comm K) (lie_genFamily_of_disjoint K) (lie_genFamily_add K) (lieSpan_genFamily K) y
    obtain ⟨a, rfl⟩ : ∃ a, ψ a = x := by
      have h : HorizontalAlgebra.otherStrandsLie (K := K) (genFamily K (n := n + 1)) ≤ ψ.range :=
        LieSubalgebra.lieSpan_le.mpr (by
          rintro _ ⟨i, j, hij, rfl⟩
          exact ⟨gen K i j hij, hψ i j hij⟩)
      exact h hx
    have ha : φ' a = 0 := Subtype.ext (LieDerivation.ext fun u => by
      have h := congrArg (fun D => prj (D.1 (inc u))) hy
      simpa [ρ, h1, h2 f, hpi] using h)
    rw [← map_zero φ', (ih φ' hφ').eq_iff] at ha
    subst ha
    rw [map_zero, add_zero] at hy ⊢
    obtain ⟨b, hb, rfl⟩ := h3 f
    obtain ⟨c, rfl⟩ := (of_lie_eq_zero_iff (Fin.last n) b).mp (by rw [← hb]; simp [ρ, hy])
    rw [map_smul, hprj0, smul_zero, map_zero]

/-- **Alekseev–Torossian, Proposition 3.3.** Over a field of characteristic zero the Drinfeld–Kohno
Lie algebra is isomorphic to the Lie algebra that the derivations `t^{i,j}` of the free Lie algebra
on `x_1, …, x_n` generate, with `t_ij` going to `t^{i,j}`. Its elements are special derivations:
they annihilate the sum `x_1 + ⋯ + x_n`. -/
theorem exists_injective_tangentialDerivations (n : ℕ) :
    ∃ φ : DrinfeldKohnoLieAlgebra K n →ₗ⁅K⁆ tangentialDerivations K n, Function.Injective φ ∧
      (∀ (i j : Fin n) (h : i ≠ j), (φ (gen K i j h)).1 (of K i) = ⁅of K i, of K j⁆ ∧
        (φ (gen K i j h)).1 (of K j) = ⁅of K j, of K i⁆ ∧
        ∀ k, k ≠ i → k ≠ j → (φ (gen K i j h)).1 (of K k) = 0) ∧
      ∀ a, (φ a).1 (∑ i, of K i) = 0 := by
  obtain ⟨φ, hφ⟩ := exists_lieHom_tangentialDerivations K (n := n)
  refine ⟨φ, injective_tangentialDerivations φ hφ, fun i j h => ⟨by simp [hφ], by simp [hφ, h.symm],
    fun k hi hj => by simp [hφ, hi, hj]⟩, fun a => ?_⟩
  have ha : a ∈ LieSubalgebra.lieSpan K (DrinfeldKohnoLieAlgebra K n)
      {x | ∃ i j, i ≠ j ∧ x = genFamily K i j} := by
    rw [lieSpan_genFamily]; exact LieSubalgebra.mem_top a
  induction ha using LieSubalgebra.lieSpan_induction with
  | mem a ha =>
    obtain ⟨i, j, hij, rfl⟩ := ha
    rw [genFamily_of_ne K hij, map_sum, Finset.sum_eq_add i j hij
      (fun k _ hk => by simp [hφ, hk.1, hk.2]) (by simp) (by simp), hφ, hφ, if_pos rfl,
      if_neg hij.symm, if_pos rfl, ← lie_skew, neg_add_cancel]
  | zero => rw [map_zero]; rfl
  | add a b _ _ ha hb =>
    rw [map_add, AddMemClass.coe_add, LieDerivation.add_apply, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, SetLike.val_smul, LieDerivation.smul_apply, ha, smul_zero]
  | lie a b _ _ ha hb =>
    rw [LieHom.map_lie, LieSubalgebra.coe_bracket, LieDerivation.commutator_apply, ha, hb, map_zero,
      map_zero, sub_zero]

end Injective

end Checks.Chords
