/-
The cabling directed system of gl₂ homology on the classes fixed by the permutations.
-/
import Canon.Lasagna.SphereProduct.Proofs.CablingSystem
import Canon.Lemmas.Lasagna.CablingDirectedSystem.ExactlyOne
import Canon.Lemmas.StatementNotions.StrandPermutation.ExactlyOne
import Mathlib.Algebra.Colimit.Module

/-!
# The cabling directed system of `gl₂` homology

The maps of dotted annuli on `gl₂` homology commute with the braids of the parallels, up to braids,
and with each other.  So there is exactly one cabling directed system at each class when the
parallels of each cable are permuted by all permutations that keep their directions.  Its arrows are
those of the system on the coinvariants of the braids, so all classes die in it when the cabled
homology is zero.

## Main results

* `Lasagna.existsUnique_isCablingDirectedSystem_parabolicSubgroup`: there is exactly one system.
* `Lasagna.exists_forall_map_eq_zero`: one of its arrows kills a given class.
* `Lasagna.subsingleton_directLimit`: its colimit is zero.
-/

open scoped Manifold ContDiff DirectSum
open Metric StatementNotions

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

variable {F : Type} [Field F] [CharZero F] {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {A : Theory.{0} F 2}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}

/-- The map of a pair insertion on all bidegrees together is that of a dotted annulus. -/
theorem of_isPairInsertion (hA : A.IsKhRTwo) {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}
    (hx : A.IsDot x)
    {ψ : ∀ d : ℤ × ℤ, A.space (cable T k) d →ₗ[F]
      A.space (cable T (addPair k i)) (d + (0, 2 * (((2 : ℕ) : ℤ) - 1)))}
    (hψ : IsPairInsertion.InTheory A T i ψ) (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    DirectSum.of (fun p => A.space (cable T (addPair k i)) p) _ (ψ d v) =
      A.strandDot T (Strand.newPos k i) x
        (A.bareMap T k i (DirectSum.of (fun p => A.space (cable T k) p) d v)) := by
  obtain ⟨E, y, hE, hψ⟩ := hψ
  obtain rfl := Theory.isDot_unique hA.hasUnlinkValues hx hE.1
  have h := LinearMap.congr_fun (A.dotMap_eq_strandDot_comp_bareMap hE.2 (by simp) x)
    (DirectSum.of (fun p => A.space (cable T k) p) d v)
  exact (hψ d v).symm.trans ((Theory.dotMap_of A E x d v).symm.trans h)

/-- The permutations in the parabolic subgroup are the pairs of permutations of the parallels of
either direction. -/
theorem mem_parabolicSubgroup {σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))} :
    σ ∈ parabolicSubgroup k ↔ ∃ τ : CablePerm k, σ = fun i => (τ i).1.sumCongr (τ i).2 := by
  constructor
  · intro h
    choose τ hτ using fun i => h i (Set.mem_univ i)
    exact ⟨τ, funext fun i => (hτ i).symm⟩
  · rintro ⟨τ, rfl⟩ i -
    exact ⟨τ i, rfl⟩

/-- **The maps of dotted annuli commute with the permutations** that keep the directions. -/
theorem exists_isPairInsertion_comm (hA : A.IsKhRTwo)
    (hA' : ∀ k, A.FactorsThroughSymmetricGroups T k)
    (hσ : ∀ σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i)),
      ∃! f, IsStrandPermutation.InTheory A T σ f)
    {ψ : ∀ d : ℤ × ℤ, A.space (cable T k) d →ₗ[F]
      A.space (cable T (addPair k i)) (d + (0, 2 * (((2 : ℕ) : ℤ) - 1)))}
    (hψ : IsPairInsertion.InTheory A T i ψ) {σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))}
    (h : σ ∈ parabolicSubgroup k) {f : ∀ d : ℤ × ℤ, Module.End F (A.space (cable T k) d)}
    (hf : IsStrandPermutation.InTheory A T σ f) :
    ∃ τ ∈ parabolicSubgroup (addPair k i), ∃ g, IsStrandPermutation.InTheory A T τ g ∧
      ∀ d v, ψ d (f d v) = g _ (ψ d v) := by
  obtain ⟨x, hx⟩ := Theory.exists_isDot_of_isKhRTwo hA
  obtain ⟨σ, rfl⟩ := mem_parabolicSubgroup.1 h
  obtain ⟨b, E, b', E', rfl, hE, hE', ⟨-, hnew, -⟩, hEE'⟩ := A.exists_braid_bareMap T k i σ
  obtain ⟨f', hf'⟩ := exists_actsBy A E fun d => hE.isBraidDiagram.degree_eq b.isBraidPath 2 d
  obtain rfl : f = f' := (hσ _).unique hf (.braid hE hf')
  obtain ⟨g, hg⟩ := exists_actsBy A E' fun d => hE'.isBraidDiagram.degree_eq b'.isBraidPath 2 d
  refine ⟨_, mem_parabolicSubgroup.2 ⟨b'.perm, rfl⟩, g, .braid hE' hg, fun d v =>
    DirectSum.of_injective (β := fun p => A.space (cable T (addPair k i)) p) _ ?_⟩
  obtain ⟨b'', E'', hb'', hE'', hdot⟩ := A.exists_braid_strandDot (T := T) b'.perm
  have he := hdot (Strand.newPos k i) (p := (0, ((2 : ℕ) : ℤ) - 1)) Even.zero x
  rw [hnew, ← Theory.totalMap_eq_of_perm (hA' _) hE' hE'' hb''.symm] at he
  have h₁ : A.totalMap E (DirectSum.of (fun p => A.space (cable T k) p) d v) =
      DirectSum.of (fun p => A.space (cable T k) p) d (f d v) :=
    (A.totalMap_of E d v).trans (hf' d v)
  have h₂ := (A.totalMap_of E' _ (ψ d v)).trans (hg _ (ψ d v))
  rw [← h₂, of_isPairInsertion hA hx hψ, of_isPairInsertion hA hx hψ, ← h₁]
  have h₃ := LinearMap.congr_fun hEE' (DirectSum.of (fun p => A.space (cable T k) p) d v)
  have h₄ := LinearMap.congr_fun he
    (A.bareMap T k i (DirectSum.of (fun p => A.space (cable T k) p) d v))
  simp only [LinearMap.comp_apply] at h₃ h₄
  rw [h₃, h₄]

omit [CharZero F] in
/-- The permutation that moves no parallel acts by the identity. -/
theorem isStrandPermutation_one (hA' : A.FactorsThroughSymmetricGroups T k) :
    IsStrandPermutation.InTheory A T (1 : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))) 1 := by
  obtain ⟨g, b, E, hb, hE, hg⟩ := exists_isBraidMap A T (1 : CablePerm k)
  obtain ⟨act, hact⟩ := hA'
  have h : g = 1 := funext fun d => LinearMap.ext fun v => by
    have h := (hg d v).symm.trans (hact b E hE d v)
    rw [hb, map_one] at h
    exact DirectSum.of_injective (β := fun p => A.space (cable T k) p) _ h
  have e : (fun i => (b.perm i).1.sumCongr (b.perm i).2) = 1 := by
    rw [hb]
    exact funext fun i => Equiv.Perm.sumCongr_one
  exact e ▸ h ▸ .braid hE hg

/-- **The maps of dotted annuli commute** on the sum of the cables of one class. -/
theorem cableClass_isPairInsertion_comm (hA : A.IsKhRTwo) {α : Fin m → ℤ} {k : Multiplicity α}
    {i j : Fin m} (hij : i ≠ j) {ψ : PairMap A T k i} {χ : PairMap A T (k.addPair i) j}
    {ψ' : PairMap A T k j} {χ' : PairMap A T (k.addPair j) i}
    (hψ : IsPairInsertion.InTheory A T i ψ) (hχ : IsPairInsertion.InTheory A T j χ)
    (hψ' : IsPairInsertion.InTheory A T j ψ') (hχ' : IsPairInsertion.InTheory A T i χ')
    (d : ℤ × ℤ) (v : A.space (cable T k.1) d) :
    CabledColimit.cableClass A T ((k.addPair i).addPair j) _ (χ _ (ψ d v)) =
      CabledColimit.cableClass A T ((k.addPair j).addPair i) _ (χ' _ (ψ' d v)) := by
  obtain ⟨x, hx⟩ := Theory.exists_isDot_of_isKhRTwo hA
  let ι (l : Multiplicity α) : (⨁ d, A.space (cable T l.1) d) →+ CableSum A T α :=
    DirectSum.toAddMonoid fun d =>
      DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (l, d)
  have hι : ∀ l d x, ι l (DirectSum.of (fun d => A.space (cable T l.1) d) d x) =
      CabledColimit.cableClass A T l d x := fun l d x => DirectSum.toAddMonoid_of _ _ _
  have key : ∀ (l l' : Multiplicity α) (w : ⨁ d, A.space (cable T l.1) d)
      (w' : ⨁ d, A.space (cable T l'.1) d),
      (⟨l.1, w⟩ : Σ l, ⨁ d, A.space (cable T l) d) = ⟨l'.1, w'⟩ → ι l w = ι l' w' := by
    rintro ⟨l, hl⟩ ⟨l', hl'⟩ w w' e
    cases e
    rfl
  rw [← hι, ← hι]
  have h₁ := (of_isPairInsertion hA hx hχ _ (ψ d v)).trans (congrArg (fun w =>
    A.strandDot T (Strand.newPos (k.addPair i).1 j) x (A.bareMap T (k.addPair i).1 j w))
      (of_isPairInsertion hA hx hψ d v))
  have h₂ := (of_isPairInsertion hA hx hχ' _ (ψ' d v)).trans (congrArg (fun w =>
    A.strandDot T (Strand.newPos (k.addPair j).1 i) x (A.bareMap T (k.addPair j).1 i w))
      (of_isPairInsertion hA hx hψ' d v))
  refine (congrArg (ι _) h₁).trans ((key _ _ _ _ ?_).trans (congrArg (ι _) h₂).symm)
  exact (A.strandDot_bareMap_comm T Even.zero x hij k.1 _).symm

/-- **There is exactly one cabling directed system** in `gl₂` homology, at each class, for the
permutations that keep the directions of the parallels. -/
theorem existsUnique_isCablingDirectedSystem_parabolicSubgroup (hA : A.IsKhRTwo)
    (hA' : ∀ k, A.FactorsThroughSymmetricGroups T k)
    (hσ : ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))),
      ∃! f, IsStrandPermutation.InTheory A T σ f)
    (hψ : ∀ k i, ∃! ψ, IsPairInsertion.InTheory A T (c := k) i ψ) (α : Fin m → ℤ) :
    ∃! φ, IsCablingDirectedSystem.InTheory A T parabolicSubgroup α φ := by
  refine existsUnique_isCablingDirectedSystem
    (fun k => (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit) (fun k σ _ => hσ k.1 σ)
    (fun k i => hψ k.1 i)
    (fun k i ψ h σ h' f hf => exists_isPairInsertion_comm hA hA' (hσ k.1) h h' hf)
    fun k i j ψ χ ψ' χ' h₁ h₂ h₃ h₄ =>
      ⟨1, one_mem _, 1, isStrandPermutation_one (hA' _), fun d v => ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · obtain rfl := (hψ k.1 i).unique h₁ h₃
    obtain rfl := (hψ (k.addPair i).1 i).unique h₂ h₄
    rfl
  · exact cableClass_isPairInsertion_comm hA hij h₁ h₂ h₃ h₄ d v

section Coinvariants

open SymmetrizedCable

/-- A class fixed by the permutations is determined by its image in the coinvariants, where it is
that of every class of which it is the average. -/
theorem mk_of_average (hσ : ∀ σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i)),
      ∃! f, IsStrandPermutation.InTheory A T σ f) {d d' : ℤ × ℤ} {x : A.space (cable T k) d}
    {y : A.space (cable T k) d'}
    (h : IsCablingDirectedSystem.IsAverage A T (parabolicSubgroup k) x y) :
    SymmetrizedCable.mk A T k (DirectSum.of (fun p => A.space (cable T k) p) d' y) =
        SymmetrizedCable.mk A T k (DirectSum.of (fun p => A.space (cable T k) p) d x) ∧
      (SymmetrizedCable.mk A T k (DirectSum.of (fun p => A.space (cable T k) p) d x) = 0 →
        y = 0) := by
  obtain ⟨a, ha, haf, -, hag⟩ := exists_average (A := A) (T := T) (G := parabolicSubgroup k)
    (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit fun σ _ => hσ σ
  rw [ha] at h
  have mk_perm : ∀ σ ∈ parabolicSubgroup k, ∀ f, IsStrandPermutation.InTheory A T σ f →
      ∀ x : A.space (cable T k) d,
        mk A T k (DirectSum.of (fun p => A.space (cable T k) p) d (f d x)) =
          mk A T k (DirectSum.of (fun p => A.space (cable T k) p) d x) := by
    intro σ hσ' f hf x
    obtain ⟨τ, rfl⟩ := mem_parabolicSubgroup.1 hσ'
    obtain ⟨g, b, E, rfl, hE, hg⟩ := exists_isBraidMap A T τ
    obtain rfl := (hσ _).unique hf (.braid hE hg)
    have e := LinearMap.congr_fun (mk_comp_totalMap hE)
      (DirectSum.of (fun p => A.space (cable T k) p) d x)
    rw [LinearMap.comp_apply, A.totalMap_of, hg] at e
    exact e
  refine ⟨h ▸ hag d _ (mk A T k ∘ₗ DirectSum.lof F _ (fun p => A.space (cable T k) p) d)
    mk_perm x, fun h0 => ?_⟩
  -- the average on all bidegrees together kills the relators
  let P : Module.End F (⨁ d, A.space (cable T k) d) := DirectSum.toModule F _ _ fun d =>
    (DirectSum.lof F _ (fun p => A.space (cable T k) p) d).comp (a d)
  have hP : ∀ d x, P (DirectSum.of (fun p => A.space (cable T k) p) d x) =
      DirectSum.of (fun p => A.space (cable T k) p) d (a d x) := fun d x => by
    rw [← DirectSum.lof_eq_of F, ← DirectSum.lof_eq_of F, DirectSum.toModule_lof]
    rfl
  have hker : Submodule.span F (cableBraidRelators A T k) ≤ LinearMap.ker P := by
    rw [Submodule.span_le]
    rintro _ ⟨b, E, d, v, hE, rfl⟩
    obtain ⟨f, hf⟩ := exists_actsBy A E fun d => hE.isBraidDiagram.degree_eq b.isBraidPath 2 d
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, hf, hP, hP]
    exact congrArg _ (LinearMap.congr_fun
      (congrFun (haf _ (mem_parabolicSubgroup.2 ⟨b.perm, rfl⟩) f (.braid hE hf)).2 d) v).symm
  have h1 := hker ((Submodule.Quotient.mk_eq_zero _).1 h0)
  rw [LinearMap.mem_ker, hP, ← h] at h1
  exact (map_eq_zero_iff _ (DirectSum.of_injective (β := fun p => A.space (cable T k) p) d')).1 h1

/-- The arrows of the system on the fixed classes are those on the coinvariants. -/
theorem map_mk_of_isAnnulusComposite (hA : A.IsKhRTwo)
    (hσ : ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))),
      ∃! f, IsStrandPermutation.InTheory A T σ f) {α : Fin m → ℤ}
    {φ : ∀ (p : ℤ × ℤ) (k k' : Multiplicity α), k ≤ k' →
      SystemPart A T parabolicSubgroup p k →ₗ[F] SystemPart A T parabolicSubgroup p k'}
    (hφ : IsCablingDirectedSystem.InTheory A T parabolicSubgroup α φ)
    {l l' : (Fin m → ℕ) × (Fin m → ℕ)} {f : SymmetrizedCable A T l →ₗ[F] SymmetrizedCable A T l'}
    (hf : IsAnnulusComposite f) (hl : ∀ i, (l.1 i : ℤ) - l.2 i = α i) :
    ∃ (hl' : ∀ i, (l'.1 i : ℤ) - l'.2 i = α i) (h : (⟨l, hl⟩ : Multiplicity α) ≤ ⟨l', hl'⟩),
      ∀ (p : ℤ × ℤ) (v : SystemPart A T parabolicSubgroup p ⟨l, hl⟩),
        f (mk A T l (DirectSum.of (fun p => A.space (cable T l) p) _ v.1)) =
          mk A T l' (DirectSum.of (fun p => A.space (cable T l') p) _
            (φ p ⟨l, hl⟩ ⟨l', hl'⟩ h v).1) := by
  induction hf with
  | refl =>
    refine ⟨hl, le_rfl, fun p v => ?_⟩
    rw [(hφ.1 p).map_self]
    rfl
  | @annulus l' i f g hf hg ih =>
    obtain ⟨hl', h, e⟩ := ih
    let k : Multiplicity α := ⟨l', hl'⟩
    refine ⟨(k.addPair i).2, h.trans (k.le_addPair i), fun p v => ?_⟩
    obtain ⟨ψ, hψ, hav⟩ := hφ.2 k i (k.le_addPair i)
    have h₁ := (mk_of_average (hσ _) (hav p (φ p _ _ h v))).1
    rw [(hφ.1 p).map_map h (k.le_addPair i) v] at h₁
    obtain ⟨E, x, hx, hE, hval⟩ := hg
    have h₂ := LinearMap.congr_fun (A.dotMap_eq_strandDot_comp_bareMap hE (by simp) x)
      (DirectSum.of (fun p => A.space (cable T l') p) _ (φ p _ _ h v).1)
    have h₃ := (Theory.dotMap_of A E x _ _).symm.trans
      (h₂.trans (of_isPairInsertion hA hx hψ _ _).symm)
    exact ((congrArg g (e p v)).trans ((hval _ _).trans
      (congrArg (mk A T (addPair l' i)) h₃))).trans h₁.symm

/-- **Every fixed class is killed** by an arrow of the system when the cabled homology is zero. -/
theorem exists_map_eq_zero (hA : A.IsKhRTwo) (hA' : ∀ k, A.FactorsThroughSymmetricGroups T k)
    (hσ : ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))),
      ∃! f, IsStrandPermutation.InTheory A T σ f)
    (h0 : ∀ α : Fin m → ℤ, Subsingleton (CabledHomology A T α)) {α : Fin m → ℤ}
    {φ : ∀ (p : ℤ × ℤ) (k k' : Multiplicity α), k ≤ k' →
      SystemPart A T parabolicSubgroup p k →ₗ[F] SystemPart A T parabolicSubgroup p k'}
    (hφ : IsCablingDirectedSystem.InTheory A T parabolicSubgroup α φ) (p : ℤ × ℤ)
    (k : Multiplicity α) (v : SystemPart A T parabolicSubgroup p k) :
    ∃ k' h, φ p k k' h v = 0 := by
  obtain ⟨c, f, hf, hfv⟩ := exists_killing_of_isKhRTwo A T hA hA' h0 k.1
    (mk A T k.1 (DirectSum.of (fun p => A.space (cable T k.1) p) _ v.1))
  obtain ⟨hc, h, e⟩ := map_mk_of_isAnnulusComposite hA hσ hφ hf k.2
  refine ⟨⟨c, hc⟩, h, Subtype.ext ?_⟩
  obtain ⟨a, ha, -, hax, -⟩ := exists_average (A := A) (T := T) (G := parabolicSubgroup c)
    (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit fun σ _ => hσ c σ
  exact (mk_of_average (hσ c) (ha.2 (congrArg _
    (hax _ _ (φ p k ⟨c, hc⟩ h v).2).symm))).2 ((e p v).symm.trans hfv)

/-- One arrow kills a class of several bidegrees when the cabled homology is zero. -/
theorem exists_forall_map_eq_zero (hA : A.IsKhRTwo)
    (hA' : ∀ k, A.FactorsThroughSymmetricGroups T k)
    (hσ : ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))),
      ∃! f, IsStrandPermutation.InTheory A T σ f)
    (h0 : ∀ α : Fin m → ℤ, Subsingleton (CabledHomology A T α)) {α : Fin m → ℤ}
    {φ : ∀ (p : ℤ × ℤ) (k k' : Multiplicity α), k ≤ k' →
      SystemPart A T parabolicSubgroup p k →ₗ[F] SystemPart A T parabolicSubgroup p k'}
    (hφ : IsCablingDirectedSystem.InTheory A T parabolicSubgroup α φ) (k : Multiplicity α)
    (v : ⨁ p, SystemPart A T parabolicSubgroup p k) :
    ∃ k' h, ∀ p, φ p k k' h (v p) = 0 := by
  classical
  suffices ∀ s : Finset (ℤ × ℤ), ∃ k' h, ∀ p ∈ s, φ p k k' h (v p) = 0 by
    obtain ⟨k', h, hv⟩ := this v.support
    refine ⟨k', h, fun p => ?_⟩
    by_cases hp : p ∈ v.support
    · exact hv p hp
    · rw [DFinsupp.notMem_support_iff.1 hp, map_zero]
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨k, le_rfl, by simp⟩
  | insert q s _ ih =>
    obtain ⟨k', h, hs⟩ := ih
    obtain ⟨k'', h', hq⟩ := exists_map_eq_zero hA hA' hσ h0 hφ q k' (φ q k k' h (v q))
    refine ⟨k'', h.trans h', fun p hp => ?_⟩
    rw [← (hφ.1 p).map_map h h']
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hq
    · rw [hs p hp, map_zero]

/-- The colimit of the system is zero when the cabled homology is zero. -/
theorem subsingleton_directLimit (hA : A.IsKhRTwo)
    (hA' : ∀ k, A.FactorsThroughSymmetricGroups T k)
    (hσ : ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))),
      ∃! f, IsStrandPermutation.InTheory A T σ f)
    (h0 : ∀ α : Fin m → ℤ, Subsingleton (CabledHomology A T α)) {α : Fin m → ℤ}
    {φ : ∀ (p : ℤ × ℤ) (k k' : Multiplicity α), k ≤ k' →
      SystemPart A T parabolicSubgroup p k →ₗ[F] SystemPart A T parabolicSubgroup p k'}
    (hφ : IsCablingDirectedSystem.InTheory A T parabolicSubgroup α φ) (p : ℤ × ℤ) :
    Subsingleton (Module.DirectLimit _ (φ p)) := by
  refine subsingleton_of_forall_eq 0 fun x => LinearMap.congr_fun (f := LinearMap.id)
    (g := (0 : Module.DirectLimit _ (φ p) →ₗ[F] _))
      (Module.DirectLimit.hom_ext fun k => LinearMap.ext fun v => ?_) x
  obtain ⟨k', h, hv⟩ := exists_map_eq_zero hA hA' hσ h0 hφ p k v
  have := Module.DirectLimit.of_f (R := F) (f := φ p) (hij := h) (x := v)
  rw [hv, map_zero] at this
  exact this.symm

end Coinvariants

end Lasagna

end
