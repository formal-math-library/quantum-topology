/-
Proof that a component with a meridian framed zero can be deleted.
-/
import Canon.Bridge.Proofs.Export.FiniteType.ClosureSurgery.Pair
import Canon.Bridge.Proofs.Export.FiniteType.FramedClosure
import Canon.Bridge.Proofs.Export.FiniteType.FramedClosureWord
import Canon.Bridge.Proofs.Export.FiniteType.StrandLoops
import Canon.Export.FiniteType.FramedClosurePair.Statements
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.MeridianStrand.Meridian
import Canon.Lemmas.Braid.PureStabilisation
import Canon.Lemmas.Export.FiniteType.FramedClosureExists
import Canon.Lemmas.Knot.MeridianComponentTransfer

/-!
# Deleting a component with its meridian: proof

* `Export.framedBraidClosure_pair_proved`: the catalogued statement.
-/

open scoped Manifold
open Metric (sphere)

namespace Export

open Braid

/-- A position fixed by a permutation shares its cycle with no other. -/
private theorem ne_of_sameCycle_iff {α β : Type*} {σ : Equiv.Perm α} {g : α → β}
    (hg : ∀ p q, g p = g q ↔ σ.SameCycle p q) {p q : α} (hq : σ q = q) (hpq : p ≠ q) :
    g p ≠ g q := fun e => by
  obtain ⟨i, hi⟩ := ((hg p q).1 e).symm
  exact hpq (hi.symm.trans (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hq i))

/-- The crossings of a power of the full twist of the last two strands. -/
private theorem crossingCount_natGen_zpow {n : ℕ} {κ : Type*} {e : ℤ} (he : e = 1 ∨ e = -1)
    (f : Fin (n + 2) → κ) (z : Sym2 κ) :
    Canon.BraidGroup.crossingCount (Canon.BraidGroup.natGen (n + 2) n ^ (2 * e)) f z =
      2 * e * Canon.BraidGroup.pairIndicator z (f (Fin.last n).castSucc)
        (f (Fin.last (n + 1))) := by
  have h := Canon.BraidGroup.crossingCount_lastLoop (n := n + 1) z 0 (Fin.last n) (by simp) f
  rw [Canon.BraidGroup.lastLoop_of_succ_eq (by simp), Fin.val_last] at h
  rcases he with rfl | rfl
  · simpa using h
  · have h1 := Canon.BraidGroup.crossingCount_mul (Canon.BraidGroup.natGen (n + 2) n ^ 2)
      (Canon.BraidGroup.natGen (n + 2) n ^ 2)⁻¹ f z
    rw [mul_inv_cancel, Canon.BraidGroup.toPerm_natGen_sq, Equiv.Perm.coe_one, Function.comp_id,
      ← Canon.BraidGroup.ofWord_nil, Canon.BraidGroup.crossingCount_ofWord, h] at h1
    rw [mul_neg_one, zpow_neg, zpow_ofNat]
    simp only [Canon.BraidWord.crossingLabelSum] at h1
    linarith

/-- A component with a meridian framed zero is deleted: the linking numbers, the Kirby class and
the surgeries. The meridian and the existence of the closures are proved apart from it.

Route: linking numbers by counting crossings in the braid; the deletion by slides over the
meridian (`Export.ClosureSurgery.presented_pair`, from the older proof of `closureClass_pair`, here
for all closed oriented manifolds) and Kirby's theorem
(`Export.kirbyEquivalent_of_presented_eq`). -/
theorem framedBraidClosure_pair_linking_and_class {n : ℕ} (β : BraidGroup n) (φ : Fin n → ℤ)
    (v : FreeGroup (Fin n)) {e : ℤ} (he : e = 1 ∨ e = -1) (k : ℤ) :
    (∀ (m' : ℕ) (g' : Fin (n + 2) → Fin m')
        (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'),
      (IsBraidClosureThrough (strandInclusion (n + 1) (strandInclusion n β *
            FreeGroup.lift (fun i : Fin n => PureBraidGroup.A i.castSucc (Fin.last n)) v) *
          BraidGroup.σ (n := n + 2) ⟨n, by omega⟩ ^ (2 * e)) g' L'.toLink ∧
        ∀ p, L'.framing (g' p) = (Fin.snoc (Fin.snoc φ k) 0 : Fin (n + 2) → ℤ) p) →
      g' (Fin.last (n + 1)) ≠ g' (Fin.last n).castSucc ∧
        L'.toLink.sphereLinkingNumber (g' (Fin.last (n + 1))) (g' (Fin.last n).castSucc) = e ∧
        (∀ p : Fin n, g' p.castSucc.castSucc ≠ g' (Fin.last n).castSucc ∧
          g' p.castSucc.castSucc ≠ g' (Fin.last (n + 1)) ∧
          L'.toLink.sphereLinkingNumber (g' (Fin.last (n + 1))) (g' p.castSucc.castSucc) = 0) ∧
        ∀ (m : ℕ) (g : Fin n → Fin m)
          (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
          (IsBraidClosureThrough β g L.toLink ∧
             ∀ p, L.framing (g p) = φ p) → Kirby.Equivalent L' L) ∧
      ∀ M : BordismB.ClosedOrientedManifold 3,
        (∃ (m' : ℕ) (g' : Fin (n + 2) → Fin m')
            (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'),
          (IsBraidClosureThrough (strandInclusion (n + 1) (strandInclusion n β *
                FreeGroup.lift (fun i : Fin n => PureBraidGroup.A i.castSucc (Fin.last n)) v) *
              BraidGroup.σ (n := n + 2) ⟨n, by omega⟩ ^ (2 * e)) g' L'.toLink ∧
        ∀ p, L'.framing (g' p) = (Fin.snoc (Fin.snoc φ k) 0 : Fin (n + 2) → ℤ) p) ∧
          Kirby.IsSurgery L' M.carrier M.orientation) ↔
          ∃ (m : ℕ) (g : Fin n → Fin m)
            (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
            (IsBraidClosureThrough β g L.toLink ∧
               ∀ p, L.framing (g p) = φ p) ∧ Kirby.IsSurgery L M.carrier M.orientation := by
  have hB : ∀ h : n < n + 2 - 1, Bridge.Braid.groupEquiv (n + 2)
      (strandInclusion (n + 1) (strandInclusion n β *
          FreeGroup.lift (fun i : Fin n => PureBraidGroup.A i.castSucc (Fin.last n)) v) *
        BraidGroup.σ (n := n + 2) ⟨n, h⟩ ^ (2 * e)) =
      Canon.BraidGroup.inclusion (n + 1).le_succ
          (Canon.BraidGroup.inclusion n.le_succ (Bridge.Braid.groupEquiv n β) *
            FreeGroup.lift (Canon.BraidGroup.lastLoop n) v) *
        Canon.BraidGroup.natGen (n + 2) n ^ (2 * e) := fun h => by
    simp only [strandInclusion, map_mul, map_zpow, groupEquiv_inclSucc, groupEquiv_lift_A_last,
      groupEquiv_σ_natGen]
  have h := ClosureSurgery.presented_pair (Bridge.Braid.groupEquiv n β) φ v he k
  refine ⟨fun m' g' L' hL' => ?_, fun M => by
    rw [exists_isFramedBraidClosure_isSurgery_iff, exists_isFramedBraidClosure_isSurgery_iff,
      hB, h]⟩
  have hg := hL'.1.apply_eq_iff
  have hc := fun i j => hL'.1.crossingCount_eq (i := i) (j := j)
  rw [hB] at hg hc
  set X := Canon.BraidGroup.inclusion n.le_succ (Bridge.Braid.groupEquiv n β) *
    FreeGroup.lift (Canon.BraidGroup.lastLoop n) v with hX
  simp only [map_mul, Canon.BraidGroup.toPerm_natGen_zpow_two_mul, mul_one] at hg
  set τ := Canon.BraidGroup.toPerm (Canon.BraidGroup.inclusion (n + 1).le_succ X) with hτ
  have hlast : τ (Fin.last (n + 1)) = Fin.last (n + 1) :=
    Canon.BraidGroup.toPerm_inclusion_last _ X
  have hstrand : τ (Fin.last n).castSucc = (Fin.last n).castSucc := by
    rw [hτ, Canon.BraidGroup.toPerm_inclusion_castSucc, hX, map_mul,
      Canon.BraidGroup.toPerm_lift_lastLoop, mul_one, Canon.BraidGroup.toPerm_inclusion_last]
  have hlabels : g' ∘ τ = g' := funext fun p =>
    ((hg _ _).2 ⟨1, by rw [zpow_one]⟩).symm
  have hne : ∀ p : Fin (n + 1), g' p.castSucc ≠ g' (Fin.last (n + 1)) := fun p =>
    ne_of_sameCycle_iff hg hlast (Fin.castSucc_ne_last p)
  have key : ∀ p : Fin (n + 1),
      L'.toLink.sphereLinkingNumber (g' (Fin.last (n + 1))) (g' p.castSucc) =
        e * Canon.BraidGroup.pairIndicator s(g' (Fin.last (n + 1)), g' p.castSucc)
          (g' (Fin.last n).castSucc) (g' (Fin.last (n + 1))) := fun p => by
    have hp := hc _ _ (hne p).symm
    rw [Canon.BraidGroup.crossingCount_mul, Canon.BraidGroup.crossingCount_inclusion,
      Canon.BraidGroup.crossingCount_eq_zero_of_forall_ne X (g' ∘ Fin.castSucc)
        (Sym2.mem_mk_left _ _) hne, zero_add, ← hτ, hlabels, crossingCount_natGen_zpow he] at hp
    linarith
  have hother : ∀ p : Fin n, g' p.castSucc.castSucc ≠ g' (Fin.last n).castSucc := fun p =>
    ne_of_sameCycle_iff hg hstrand
      ((Fin.castSucc_injective _).ne (Fin.castSucc_ne_last p))
  refine ⟨(hne _).symm, ?_, fun p => ⟨hother p, hne p.castSucc, ?_⟩, fun m g L hL =>
    kirbyEquivalent_of_presented_eq hL' hL (by rw [hB, h])⟩
  · rw [key, Canon.BraidGroup.pairIndicator, if_pos Sym2.eq_swap, mul_one]
  · rw [key, Canon.BraidGroup.pairIndicator, if_neg, mul_zero]
    intro e'
    rcases Sym2.eq_iff.1 e' with ⟨e₁, -⟩ | ⟨e₁, -⟩
    · exact hne _ e₁
    · exact hother p e₁.symm

/-- The braid with the loops of the added strand keeps the last position fixed and moves the
others as the braid does. -/
private theorem toPerm_strandInclusion_mul_lift {n : ℕ} (β : BraidGroup n)
    (v : FreeGroup (Fin n)) :
    let X := strandInclusion n β *
      FreeGroup.lift (fun i : Fin n => PureBraidGroup.A i.castSucc (Fin.last n)) v
    BraidGroup.toPerm (n + 1) X (Fin.last n) = Fin.last n ∧
      ∀ p : Fin n, BraidGroup.toPerm (n + 1) X p.castSucc =
        (BraidGroup.toPerm n β p).castSucc := by
  intro X
  have hv : BraidGroup.toPerm (n + 1)
      (FreeGroup.lift (fun i : Fin n => PureBraidGroup.A i.castSucc (Fin.last n)) v) = 1 :=
    PureBraidGroup.mem_iff.1 (FreeGroup.range_lift_le
      (Set.range_subset_iff.2 fun i => PureBraidGroup.A_mem _ _) ⟨v, rfl⟩)
  constructor
  · rw [map_mul, hv, mul_one, strandInclusion, BraidGroup.toPerm_inclSucc_last]
  · intro p
    rw [map_mul, hv, mul_one, strandInclusion, BraidGroup.toPerm_inclSucc_castSucc]

/-- A component with a meridian framed zero is deleted, and the closures exist.

Route: the closures are closed braids of any word of the braid; the last strand, following the
full twist, is moved by an isotopy of closed braids to a circle around the axis tilted across the
strand before it and is shrunk in its disc to the boundary circle of a thin tube
(`Braid.MeridianStrand.isMeridianComponent_of_twisted`), so it is a meridian; the linking numbers
are counted from crossings, and the deletion is by slides over the meridian and Kirby's theorem
(`Export.framedBraidClosure_pair_linking_and_class`). -/
theorem framedBraidClosure_pair_proved {n : ℕ} (β : BraidGroup n) (φ : Fin n → ℤ)
    (v : FreeGroup (Fin n)) {e : ℤ} (he : e = 1 ∨ e = -1) (k : ℤ) :
    let pair : BraidGroup (n + 2) :=
      strandInclusion (n + 1) (strandInclusion n β *
          FreeGroup.lift (fun i : Fin n => PureBraidGroup.A i.castSucc (Fin.last n)) v) *
        BraidGroup.σ (n := n + 2) ⟨n, Decidable.byContradiction fun h ↦
          framedBraidClosure_pair._proof_1 h⟩ ^ (2 * e)
    let ψ : Fin (n + 2) → ℤ := Fin.snoc (Fin.snoc φ k) 0
    ((∀ p q, (BraidGroup.toPerm n β).SameCycle p q → φ p = φ q) →
      (∃ (m : ℕ) (g : Fin n → Fin m)
          (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        (IsBraidClosureThrough β g L.toLink ∧
           ∀ p, L.framing (g p) = φ p)) ∧
      ∃ (m' : ℕ) (g' : Fin (n + 2) → Fin m')
          (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'),
        (IsBraidClosureThrough pair g' L'.toLink ∧
           ∀ p, L'.framing (g' p) = ψ p)) ∧
    (∀ (m' : ℕ) (g' : Fin (n + 2) → Fin m')
        (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'),
      (IsBraidClosureThrough pair g' L'.toLink ∧
         ∀ p, L'.framing (g' p) = ψ p) →
      L'.toLink.IsMeridianComponent (g' (Fin.last (n + 1))) (g' (Fin.last n).castSucc) ∧
        g' (Fin.last (n + 1)) ≠ g' (Fin.last n).castSucc ∧
        L'.toLink.sphereLinkingNumber (g' (Fin.last (n + 1))) (g' (Fin.last n).castSucc) = e ∧
        (∀ p : Fin n, g' p.castSucc.castSucc ≠ g' (Fin.last n).castSucc ∧
          g' p.castSucc.castSucc ≠ g' (Fin.last (n + 1)) ∧
          L'.toLink.sphereLinkingNumber (g' (Fin.last (n + 1))) (g' p.castSucc.castSucc) = 0) ∧
        ∀ (m : ℕ) (g : Fin n → Fin m)
          (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
          (IsBraidClosureThrough β g L.toLink ∧
             ∀ p, L.framing (g p) = φ p) → Kirby.Equivalent L' L) ∧
      ∀ M : BordismB.ClosedOrientedManifold 3,
        (∃ (m' : ℕ) (g' : Fin (n + 2) → Fin m')
            (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'),
          (IsBraidClosureThrough pair g' L'.toLink ∧
             ∀ p, L'.framing (g' p) = ψ p) ∧ Kirby.IsSurgery L' M.carrier M.orientation) ↔
          ∃ (m : ℕ) (g : Fin n → Fin m)
            (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
            (IsBraidClosureThrough β g L.toLink ∧
               ∀ p, L.framing (g p) = φ p) ∧ Kirby.IsSurgery L M.carrier M.orientation := by
  intro pair ψ
  obtain ⟨hrest, hM⟩ := framedBraidClosure_pair_linking_and_class β φ v he k
  obtain ⟨hXlast, hXcast⟩ := toPerm_strandInclusion_mul_lift β v
  set X := strandInclusion n β *
    FreeGroup.lift (fun i : Fin n => PureBraidGroup.A i.castSucc (Fin.last n)) v with hX
  have hperm : BraidGroup.toPerm (n + 2) pair =
      BraidGroup.toPerm (n + 1 + 1) (BraidGroup.inclSucc (n + 1) X) := by
    rw [map_mul, zpow_mul, zpow_ofNat, map_zpow, BraidGroup.toPerm_σ_sq, one_zpow, mul_one]
    rfl
  refine ⟨fun hφ => ⟨exists_isFramedBraidClosure_of_constant β φ hφ,
    exists_isFramedBraidClosure_of_constant pair ψ ?_⟩,
    fun m' g' L' hL' => ⟨?_, hrest m' g' L' hL'⟩, hM⟩
  · -- the labels are constant on the components
    have hstep : ∀ p, ψ (BraidGroup.toPerm (n + 2) pair p) = ψ p := by
      intro p
      rw [hperm]
      induction p using Fin.lastCases with
      | last => rw [BraidGroup.toPerm_inclSucc_last]
      | cast a =>
        rw [BraidGroup.toPerm_inclSucc_castSucc]
        simp only [ψ, Fin.snoc_castSucc]
        induction a using Fin.lastCases with
        | last => rw [hXlast]
        | cast p =>
          rw [hXcast]
          simp only [Fin.snoc_castSucc]
          exact (hφ p _ ⟨1, by simp⟩).symm
    intro p q hpq
    obtain ⟨j, rfl⟩ := hpq.exists_nat_pow_eq
    clear hpq
    induction j with
    | zero => simp
    | succ j ih => rw [ih, pow_succ', Equiv.Perm.mul_apply, hstep]
  · -- the last strand is a meridian of the one before it
    obtain ⟨x, hx⟩ := BraidGroup.mk_surjective (n + 1) X
    obtain ⟨u, rfl⟩ : ∃ u, FreeGroup.mk u = x := Quot.exists_rep x
    have hlast : strandPerm u (Fin.last n) = Fin.last n := by
      rw [strandPerm_eq_toPerm_inv, hx, Equiv.Perm.inv_eq_iff_eq, hXlast]
    let i : Fin (n + 1 + 1 - 1) := ⟨n, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, BraidGroup.mk (n + 1 + 1) (FreeGroup.mk [(i, b), (i, b)]) =
        BraidGroup.σ i ^ (2 * e) := by
      have hc : ∀ b : Bool, (FreeGroup.mk [(i, b), (i, b)] : FreeGroup (Fin (n + 1 + 1 - 1))) =
          FreeGroup.mk [(i, b)] * FreeGroup.mk [(i, b)] := fun b => by
        rw [FreeGroup.mul_mk]; rfl
      rcases he with rfl | rfl
      · refine ⟨true, ?_⟩
        rw [hc, map_mul, mul_one, zpow_ofNat, pow_two]
        rfl
      · refine ⟨false, ?_⟩
        rw [hc, map_mul, mul_neg_one, zpow_neg, zpow_ofNat, pow_two, mul_inv_rev]
        have hi : (FreeGroup.mk [(i, false)] : FreeGroup (Fin (n + 1 + 1 - 1))) =
            (FreeGroup.of i)⁻¹ := rfl
        rw [hi, map_inv]
        rfl
    have hw : BraidGroup.mk (n + 1 + 1)
        (FreeGroup.mk (MeridianStrand.twisted u i b)) = pair := by
      rw [MeridianStrand.twisted, ← FreeGroup.mul_mk, map_mul, BraidGroup.mk_map_liftLetter, hx,
        hb]
      rfl
    obtain ⟨f, L₀, hB, hiso, hg⟩ := hL'.1.exists_closedBraid hw
    have hq : f (g' (Fin.last (n + 1))) = Fin.last (n + 1) :=
      ((hg _).symm.eq_of_left (MeridianStrand.strandPerm_twisted_last u i b)).symm
    have hp : f (g' (Fin.last n).castSucc) = (Fin.last n).castSucc :=
      ((hg _).symm.eq_of_left ((MeridianStrand.strandPerm_twisted_castSucc u i b _).trans
        (congrArg Fin.castSucc hlast))).symm
    exact (MeridianStrand.isMeridianComponent_of_twisted u i b rfl hlast hB hp hq).toSphere
      |>.of_isotopicB hiso

end Export
