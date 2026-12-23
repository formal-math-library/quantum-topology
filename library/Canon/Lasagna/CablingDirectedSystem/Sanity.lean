/-
Tests for the cabling directed system.
-/
import Canon.Lasagna.CablingDirectedSystem
import Canon.Lasagna.CablingDirectedSystem.Witnesses.Coinvariants
import Canon.Lasagna.CablingDirectedSystem.Witnesses.TwoColours
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.SignedBasis
import Canon.Models.FurtherNotions.FoamAlgebra.UnlinkValues
import Canon.Models.StatementNotions.ParallelBasis
import Canon.StatementNotions.PairInsertion.Sanity

/-!
# Tests for the cabling directed system

* The parabolic subgroup: its elements, its order, and when it is the whole group.
* For the parabolic subgroup: the fixed classes are the coinvariants of the braids of the parallels,
  and the arrows are those of the cabling system of the coinvariants.
* The 0-framed unknot: the dimensions of the symmetrised homology of its cables, for all
  permutations and for the parabolic subgroup; there is exactly one cabling directed system, and its
  colimit has dimension one in the quantum degrees `0, -2, -4, ...`.
* In a theory of two colours: a trivial group leaves the whole homology; the dimensions of the
  symmetrised homology; there are cabling directed systems, and the arrows of each of them keep the
  sum of the values of a class.
-/

noncomputable section

open scoped Manifold DirectSum
open Metric StatementNotions

namespace Lasagna.CablingDirectedSystemSanity

section Parabolic

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **The parabolic subgroup** consists of the permutations that keep the directions. -/
theorem mem_parabolicSubgroup_iff {σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))} :
    σ ∈ parabolicSubgroup k ↔ ∀ i a, (σ i a).isLeft = a.isLeft := by
  constructor
  · intro h i a
    obtain ⟨τ, hτ⟩ := h i (Set.mem_univ i)
    rw [← hτ]
    cases a <;> rfl
  · refine fun h i _ => Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl ?_
    rintro _ ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := Sum.isLeft_iff.1 (h i (.inl a))
    exact ⟨b, hb.symm⟩

/-- Its order. -/
theorem card_parabolicSubgroup :
    Nat.card (parabolicSubgroup k) = ∏ i, (k.1 i).factorial * (k.2 i).factorial := by
  let e : parabolicSubgroup k ≃ ∀ i, (Equiv.Perm.sumCongrHom (Fin (k.1 i)) (Fin (k.2 i))).range :=
    Equiv.Set.univPi fun i => SetLike.coe (Equiv.Perm.sumCongrHom (Fin (k.1 i)) (Fin (k.2 i))).range
  refine (Nat.card_congr e).trans (Nat.card_pi.trans (Finset.prod_congr rfl fun i _ => ?_))
  rw [← Nat.card_congr (MonoidHom.ofInjective Equiv.Perm.sumCongrHom_injective).toEquiv]
  simp [Fintype.card_perm]

/-- Opposite parallels are not exchanged: all permutations keep the directions only if no component
has parallels of both directions. -/
theorem parabolicSubgroup_eq_top_iff : parabolicSubgroup k = ⊤ ↔ ∀ i, k.1 i = 0 ∨ k.2 i = 0 := by
  classical
  rw [Subgroup.eq_top_iff']
  constructor
  · intro h i
    by_contra! hk
    have := mem_parabolicSubgroup_iff.1 (h (Pi.mulSingle i (Equiv.swap
      (.inl ⟨0, Nat.pos_of_ne_zero hk.1⟩) (.inr ⟨0, Nat.pos_of_ne_zero hk.2⟩)))) i
        (.inl ⟨0, Nat.pos_of_ne_zero hk.1⟩)
    simp at this
  · refine fun h σ => mem_parabolicSubgroup_iff.2 fun i a => ?_
    rcases h i with h | h
    · have : IsEmpty (Fin (k.1 i)) := h ▸ Fin.isEmpty
      rcases a with a | a
      exacts [isEmptyElim a, (σ i (.inr a)).rec isEmptyElim fun _ => rfl]
    · have : IsEmpty (Fin (k.2 i)) := h ▸ Fin.isEmpty
      rcases a with a | a
      exacts [(σ i (.inl a)).rec (fun _ => rfl) isEmptyElim, isEmptyElim a]

end Parabolic

section Coinvariants

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {F : Type w} [Field F] [CharZero F] {N : ℕ} {A : Theory.{v} F N} {T : Knot.Tube L}

/-- **The fixed classes are the coinvariants**, whose quantum degree is shifted. -/
theorem exists_equiv_coinvariants {k : (Fin m → ℕ) × (Fin m → ℕ)}
    (hσ : ∀ σ ∈ parabolicSubgroup k, ∃! f, IsStrandPermutation.InTheory A T σ f) (p : ℤ × ℤ) :
    ∃ e : symmetrizedKhR.InTheory A T k (parabolicSubgroup k)
        (p + (0, ((N : ℤ) - 1) * ∑ i, ((k.1 i : ℤ) + k.2 i))) ≃ₗ[F]
          SymmetrizedCable.gradedPiece A T k p,
      ∀ v, (e v).1 = SymmetrizedCable.mk A T k
        (DirectSum.of (fun d => A.space (cable T k) d) _ v.1) := by
  obtain ⟨a, ha, haf, hax, -⟩ := exists_average (A := A) (T := T)
    (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit hσ
  have hp : p + (0, ((N : ℤ) - 1) * ∑ i, ((k.1 i : ℤ) + k.2 i)) =
      (p.1, p.2 + ((N : ℤ) - 1) * ∑ i, ((k.1 i : ℤ) + k.2 i)) := Prod.ext (add_zero _) rfl
  let l := (SymmetrizedCable.mk A T k ∘ₗ DirectSum.lof F _ (fun d => A.space (cable T k) d)
    (p + (0, ((N : ℤ) - 1) * ∑ i, ((k.1 i : ℤ) + k.2 i)))) ∘ₗ
      (symmetrizedKhR.InTheory A T k (parabolicSubgroup k) _).subtype
  have hl : ∀ v, l v ∈ SymmetrizedCable.gradedPiece A T k p := fun v =>
    ⟨_, hp ▸ ⟨v.1, rfl⟩, rfl⟩
  refine ⟨LinearEquiv.ofBijective (l.codRestrict _ hl) ⟨?_, ?_⟩, fun v => rfl⟩
  · refine (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext ?_
    exact (mk_of_isAverage hσ (ha.2 (congrArg _ (hax _ _ v.2).symm))).2 (congrArg Subtype.val hv)
  · rintro ⟨_, _, hx, rfl⟩
    rw [← hp] at hx
    obtain ⟨x, rfl⟩ := hx
    exact ⟨⟨a _ x, fun σ h f hf => LinearMap.congr_fun (congrFun (haf σ h f hf).1 _) x⟩,
      Subtype.ext (mk_of_isAverage hσ (ha.2 rfl)).1⟩

/-- **The arrows of the cabling system of the coinvariants** are those between the fixed classes, if
each dotted annulus acts by exactly one map. -/
theorem map_coinvariants {A : Theory.{v} F 2} {α : Fin m → ℤ}
    (hσ : ∀ k : (Fin m → ℕ) × (Fin m → ℕ), ∀ σ ∈ parabolicSubgroup k,
      ∃! f, IsStrandPermutation.InTheory A T σ f)
    (hψ : ∀ k i, ∃! ψ, IsPairInsertion.InTheory A T (c := k) i ψ) {φ}
    (hφ : IsCablingDirectedSystem.InTheory A T parabolicSubgroup α φ) (S : CablingSystem A T α)
    (p : ℤ × ℤ) {k k' : Multiplicity α} (h : k ≤ k') (v) :
    S.map k k' h (SymmetrizedCable.mk A T k.1 (DirectSum.of _ _ v.1)) =
      SymmetrizedCable.mk A T k'.1 (DirectSum.of (fun d => A.space (cable T k'.1) d) _
        (φ p k k' h v).1) := by
  have := hφ.1 p
  have := S.directed
  induction h using Multiplicity.induction_addPair with
  | refl =>
    rw [DirectedSystem.map_self (f := fun c c' h => φ p c c' h)]
    exact DirectedSystem.map_self (f := fun c c' h => S.map c c' h) _
  | step b i h ih =>
    obtain ⟨E, x, hf, hx, hE, hS⟩ := S.exists_annulus b i (b.le_addPair i)
    obtain ⟨ψ, h₁, h₂⟩ := hφ.2 b i (b.le_addPair i)
    obtain ⟨ψ', h₁', h₃⟩ := IsPairInsertion.exists_inTheory (T := T) ⟨hx, hE⟩
    obtain rfl := (hψ b.1 i).unique h₁ h₁'
    have h₄ := (mk_of_isAverage (hσ _) (h₂ p (φ p k b h v))).1
    rw [DirectedSystem.map_map (f := fun c c' h => φ p c c' h)] at h₄
    refine (DirectedSystem.map_map (f := fun c c' h => S.map c c' h) h (b.le_addPair i)
      _).symm.trans ((congrArg _ ih).trans (Eq.trans ?_ h₄.symm))
    rw [hS]
    exact congrArg (SymmetrizedCable.mk A T (addPair b.1 i))
      ((annulusMap_of E x _ _).trans (h₃ _ _))

end Coinvariants

section Knot

variable {F : Type} [Field F] [CharZero F] (K : {A : Theory.{0} F 2 // FoamCat.IsFoamKhRAlgebra A})

/-- The homology of the cables of the unknot with framing `0` has bases of sets of parallels, for
each group of permutations whose orbits are numbered by `X`. -/
theorem exists_parallelBasis_unknot
    (G : ∀ k : (Fin 1 → ℕ) × (Fin 1 → ℕ), Subgroup (∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))))
    {X : Type} (orbit : ∀ k : (Fin 1 → ℕ) × (Fin 1 → ℕ), Finset (Strand k) → X)
    (h₁ : ∀ k u u', orbit k u = orbit k u' ↔
      ∃ σ ∈ G k, u.map (Equiv.sigmaCongrRight σ).toEmbedding = u')
    (h₂ : ∀ k i u, orbit (addPair k i) (u.map ⟨Strand.old i, Strand.old_injective⟩) = orbit k u) :
    ∃ B : ParallelBasis K.1 (Knot.SphereTube.tube 0) G Unit X, (∀ k u, B.orbit k u = orbit k u.1) ∧
      (∀ k u, B.degree k u = (0, (Fintype.card (Strand k) : ℤ) - 2 * u.1.card)) ∧
      ∀ k i ψ, IsPairInsertion.InTheory K.1 (Knot.SphereTube.tube 0) (c := k) i ψ →
        B.IsExtension i ψ := by
  obtain ⟨w, hd, hb, he, ha⟩ := FurtherNotions.exists_discBasis K.2.hasUnlinkValues
  obtain ⟨b, hb', hP, hE⟩ := exists_dotBasis (fun c => w c) (fun c => (w c).linearIndependent)
    (fun c => (w c).span_eq.ge) hd hb (fun c => he c) fun c => by
      obtain ⟨μ, hμ, h⟩ := ha c 0
      exact ⟨Units.mk0 μ hμ, fun E x hE s d v hv =>
        ((congrArg (K.1.dotMap E x) hv).trans (Theory.dotMap_of ..)).symm.trans (h E x hE s)⟩
  have hb₁ : ∀ k (u : Finset (Strand k) × Unit),
      (b k).reindex (Equiv.prodPUnit (Finset (Strand k))).symm u = b k u.1 := fun k u =>
    Module.Basis.reindex_apply _ _ _
  refine ⟨
    { basis k := (b k).reindex (Equiv.prodPUnit (Finset (Strand k))).symm
      degree k u := (0, (Fintype.card (Strand k) : ℤ) - 2 * u.1.card)
      exists_of k u := (hb' k u.1).imp fun v hv => (hb₁ k u).trans hv
      lmap_basis k σ _ f hf u :=
        (congrArg (DirectSum.lmap f) (hb₁ k u)).trans ((hP k σ f hf u.1).trans
          (hb₁ k (u.1.map (Equiv.sigmaCongrRight σ).toEmbedding, u.2)).symm)
      orbit k u := orbit k u.1
      orbit_eq_iff k u u' := (h₁ k u.1 u'.1).trans
        ⟨fun ⟨σ, hσ, h⟩ => ⟨σ, hσ, Prod.ext h rfl⟩, fun ⟨σ, hσ, h⟩ => ⟨σ, hσ, congrArg Prod.fst h⟩⟩
      orbit_map k i u := h₂ k i u.1 }, fun _ _ => rfl, fun _ _ => rfl, fun k i ψ hψ u d v hv => ?_⟩
  obtain rfl := Fin.fin_one_eq_zero i
  exact (hE k ψ hψ u.1 d v ((hb₁ k u).symm.trans hv)).trans
    (hb₁ (addPair k 0) (u.1.map ⟨Strand.old 0, Strand.old_injective⟩, u.2)).symm

/-- The number of parallels of a cable of a knot. -/
theorem card_strand (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) : Fintype.card (Strand k) = k.1 0 + k.2 0 := by
  simp [Fintype.card_sigma]

/-- The numbers of elements of the sets of parallels in a bidegree. -/
theorem image_card (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) (p : ℤ × ℤ) :
    (fun u : Finset (Strand k) × Unit => u.1.card) ''
        {u | (0, (Fintype.card (Strand k) : ℤ) - 2 * u.1.card) = p} =
      {j : ℕ | j ≤ k.1 0 + k.2 0 ∧ p = (0, (k.1 0 : ℤ) + k.2 0 - 2 * j)} := by
  ext j
  rw [card_strand, Nat.cast_add]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(Finset.card_le_univ u.1).trans_eq (card_strand k), hu.symm⟩
  · rintro ⟨hj, h⟩
    obtain ⟨u, -, rfl⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Strand k)))
      (n := j) (by rwa [Finset.card_univ, card_strand])
    exact ⟨(u, ()), h.symm, rfl⟩

/-- **The unknot with framing `0`, all permutations.**  Its cable with `n` parallels has symmetrised
homology of dimension one in the bidegrees `(0, n)`, `(0, n - 2)`, ..., `(0, -n)`, the symmetric
power of the homology of the unknot. -/
theorem finrank_unknot_top (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) (p : ℤ × ℤ) :
    Module.finrank F (symmetrizedKhR K (Knot.SphereTube.tube 0) k ⊤ p) =
      Nat.card {j : ℕ // j ≤ k.1 0 + k.2 0 ∧ p = (0, (k.1 0 : ℤ) + k.2 0 - 2 * j)} := by
  obtain ⟨B, ho, hd, -⟩ := exists_parallelBasis_unknot K (fun _ => ⊤) (fun _ => Finset.card)
    (fun _ => exists_mem_top_iff) fun _ _ _ => Finset.card_map _
  refine (B.finrank_symmetrized (k := k) p).trans ?_
  simp only [ho, hd, image_card]
  rfl

/-- **The unknot with framing `0`, the parabolic subgroup.**  Now the symmetrised homology is the
product of two symmetric powers. -/
theorem finrank_unknot_parabolicSubgroup (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) (j : ℕ) :
    Module.finrank F (symmetrizedKhR K (Knot.SphereTube.tube 0) k (parabolicSubgroup k)
        (0, (k.1 0 : ℤ) + k.2 0 - 2 * j)) =
      {a ∈ Finset.range (k.1 0 + 1) ×ˢ Finset.range (k.2 0 + 1) | a.1 + a.2 = j}.card := by
  obtain ⟨B, ho, hd, -⟩ := exists_parallelBasis_unknot K parabolicSubgroup
    (fun k u => ((halves u).1.card, (halves u).2.card)) (fun _ => exists_mem_parabolicSubgroup_iff)
    fun _ => card_halves_map_old
  refine (B.finrank_symmetrized (k := k) _).trans ?_
  simp only [ho, hd, card_strand, Nat.cast_add]
  rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
  congr 2
  refine Set.ext fun a => ?_
  simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h₁ : (k.1 0 : ℤ) + k.2 0 - 2 * u.1.card = k.1 0 + k.2 0 - 2 * j := congrArg Prod.snd hu
    have h₂ := card_halves u.1
    exact ⟨⟨(Finset.card_le_univ _).trans_eq (Fintype.card_fin _),
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)⟩, by simp only; omega⟩
  · rintro ⟨⟨h₁, h₂⟩, h⟩
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (k.1 0))))
      (n := a.1) (by simpa using h₁)
    obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (k.2 0))))
      (n := a.2) (by simpa using h₂)
    have hst := halves.apply_symm_apply (s, t)
    refine ⟨(halves.symm (s, t), ()), ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, ← card_halves, hst, hs, ht, h]
    · show ((halves (halves.symm (s, t))).1.card, (halves (halves.symm (s, t))).2.card) = a
      rw [hst, hs, ht]

/-- **The unknot with framing `0` has exactly one cabling directed system** at each class. -/
theorem existsUnique_unknot (α : Fin 1 → ℤ) :
    ∃! φ, IsCablingDirectedSystem K (Knot.SphereTube.tube 0) (fun _ => ⊤) α φ := by
  obtain ⟨B, -, -, hB⟩ := exists_parallelBasis_unknot K (fun _ => ⊤) (fun _ => Finset.card)
    (fun _ => exists_mem_top_iff) fun _ _ _ => Finset.card_map _
  exact B.existsUnique_isCablingDirectedSystem (fun _ _ =>
    PairInsertionSanity.exists_inTheory_iff.2 K.2.hasUnlinkValues.exists_isDot) hB α

/-- **Its colimit** has dimension one in the bidegrees `(0, 0)`, `(0, -2)`, `(0, -4)`, ..., like the
skein lasagna module of `S² × D²` at each class. -/
theorem finrank_colimit_unknot {α : Fin 1 → ℤ} {φ}
    (hφ : IsCablingDirectedSystem K (Knot.SphereTube.tube 0) (fun _ => ⊤) α φ) (p : ℤ × ℤ) :
    Module.finrank F (Module.DirectLimit _ (φ p)) = Nat.card {j : ℕ // p = (0, -2 * (j : ℤ))} := by
  obtain ⟨B, ho, hd, hB⟩ := exists_parallelBasis_unknot K (fun _ => ⊤) (fun _ => Finset.card)
    (fun _ => exists_mem_top_iff) fun _ _ _ => Finset.card_map _
  refine (B.finrank_directLimit hB hφ p).trans ?_
  simp only [ho, hd, image_card]
  refine congrArg (fun S : Set ℕ => Nat.card S) (Set.ext fun j => ?_)
  have shift (c : Multiplicity α) : p + (0, ∑ i, ((c.1.1 i : ℤ) + c.1.2 i)) =
      (0, (c.1.1 0 : ℤ) + c.1.2 0 - 2 * j) ↔ p = (0, -2 * (j : ℤ)) := by
    simp only [Fin.sum_univ_one, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero]
    exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  constructor
  · intro hj
    obtain ⟨c, -, hj⟩ := Set.mem_iUnion.1 hj
    exact (shift c).1 hj
  · intro hj
    exact Set.mem_iUnion.2 ⟨⟨(fun i => (α i).toNat + j, fun i => (-α i).toNat + j), fun i => by
      dsimp only
      omega⟩, by dsimp only; omega, (shift _).2 hj⟩

end Knot

section TwoColours

variable {N m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L}

/-- **A trivial group** leaves the whole homology. -/
theorem twoColours_bot (k : (Fin m → ℕ) × (Fin m → ℕ)) (p : ℤ × ℤ) :
    symmetrizedKhR.InTheory (gradedColourings ℤˣ ℚ N) T k ⊥ p = ⊤ := by
  refine eq_top_iff.2 fun v _ σ hσ f hf => ?_
  obtain rfl := Subgroup.mem_bot.1 hσ
  rw [gradedColourings_permutation hf, moveColours_one]
  rfl

/-- An average over permutations that keep the directions has the same sum of values. -/
theorem colourTotal_of_isAverage {k : (Fin m → ℕ) × (Fin m → ℕ)} {d d' : ℤ × ℤ}
    {x : (gradedColourings ℤˣ ℚ N).space (cable T k) d}
    {y : (gradedColourings ℤˣ ℚ N).space (cable T k) d'}
    (h : IsCablingDirectedSystem.IsAverage (gradedColourings ℤˣ ℚ N) T (parabolicSubgroup k) x y) :
    colourTotal ℚ T k ℤˣ y = colourTotal ℚ T k ℤˣ x := by
  obtain ⟨f, hf, h⟩ := h
  exact smul_right_injective ℚ Nat.card_pos.ne' (nsmul_colourTotal_eq hf h).1

/-- **Every system keeps the sum of the values** of a class, if the permutations keep the directions
of the parallels. -/
theorem colourTotal_map {α : Fin m → ℤ} {φ} (hφ : IsCablingDirectedSystem.InTheory
      (gradedColourings ℤˣ ℚ 2) T parabolicSubgroup α φ) (p : ℤ × ℤ) (k k' : Multiplicity α)
    (h : k ≤ k') (v) :
    colourTotal ℚ T k'.1 ℤˣ (φ p k k' h v).1 = colourTotal ℚ T k.1 ℤˣ v.1 := by
  have := hφ.1 p
  induction h using Multiplicity.induction_addPair with
  | refl =>
    exact congrArg (fun w => colourTotal ℚ T k.1 ℤˣ w.1)
      (DirectedSystem.map_self (f := fun c c' h => φ p c c' h) v)
  | step b i h ih =>
    obtain ⟨ψ, h₁, h₂⟩ := hφ.2 b i (b.le_addPair i)
    refine (congrArg (fun w => colourTotal ℚ T (addPair b.1 i) ℤˣ w.1)
      (DirectedSystem.map_map (f := fun c c' h => φ p c c' h) h (b.le_addPair i) v).symm).trans ?_
    exact (colourTotal_of_isAverage (h₂ p (φ p k b h v))).trans
      ((colourTotal_pairInsertion h₁ _ _).trans ih)

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube L}

/-- **A knot**: the dimensions of the symmetrised homology in the theory of two colours. -/
theorem finrank_twoColours (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) (p : ℤ × ℤ) :
    Module.finrank ℚ (symmetrizedKhR.InTheory (gradedColourings ℤˣ ℚ 2) T k (parabolicSubgroup k)
      p) = (k.1 0 + 1) * (k.2 0 + 1) := by
  refine ((twoColourBasis T).finrank_symmetrized (k := k) p).trans ?_
  have h : (twoColourBasis T).orbit k '' {u | (twoColourBasis T).degree k u = p} =
      (fun a => (a, p - (0, ∑ i, ((k.1 i : ℤ) + k.2 i)))) ''
        (Finset.range (k.1 0 + 1) ×ˢ Finset.range (k.2 0 + 1) :) := by
    ext a
    constructor
    · rintro ⟨⟨u, q⟩, hu, rfl⟩
      obtain rfl : q = p - (0, ∑ i, ((k.1 i : ℤ) + k.2 i)) := eq_sub_of_add_eq hu
      exact ⟨((halves u).1.card, (halves u).2.card), by
        simpa [Nat.lt_succ_iff] using
          And.intro ((Finset.card_le_univ (halves u).1).trans_eq (Fintype.card_fin _))
            ((Finset.card_le_univ (halves u).2).trans_eq (Fintype.card_fin _)), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      have ha : a.1 ≤ k.1 0 ∧ a.2 ≤ k.2 0 := by simpa [Nat.lt_succ_iff] using ha
      obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (k.1 0))))
        (n := a.1) (by simpa using ha.1)
      obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (k.2 0))))
        (n := a.2) (by simpa using ha.2)
      refine ⟨(halves.symm (s, t), p - (0, ∑ i, ((k.1 i : ℤ) + k.2 i))), sub_add_cancel _ _, ?_⟩
      show (((halves (halves.symm (s, t))).1.card, (halves (halves.symm (s, t))).2.card), _) = _
      rw [halves.apply_symm_apply, hs, ht]
  rw [h, Nat.card_image_of_injective fun a b h => (Prod.mk.inj h).1]
  simp

/-- **There is a cabling directed system** in the theory of two colours. -/
theorem exists_system_twoColours (α : Fin 1 → ℤ) :
    ∃ φ, IsCablingDirectedSystem.InTheory (gradedColourings ℤˣ ℚ 2) T parabolicSubgroup α φ ∧
      ∀ p k k' h v, colourTotal ℚ T k'.1 ℤˣ (φ p k k' h v).1 = colourTotal ℚ T k.1 ℤˣ v.1 := by
  obtain ⟨φ, hφ, h⟩ := (twoColourBasis T).exists_isCablingDirectedSystem
    (exists_isExtension_twoColourBasis T) α
  exact ⟨φ, hφ, fun p k k' hk v => (colourTotal_eq _ _).trans
    ((congrArg _ (h p k k' hk v)).trans (colourTotal_eq _ _).symm)⟩

end TwoColours

end Lasagna.CablingDirectedSystemSanity

end
