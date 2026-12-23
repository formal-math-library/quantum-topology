import Canon.CobordismProgram.Collapse.Proofs.Ladder

/-!
# Scanning the heights

Scanning along the axes `a, …, a + k - 1` in turn takes the submanifolds confined from `a` on to
`k`-fold loops of those confined from `a + k` on, the cube coordinate `i` scanning the axis
`a + k - 1 - i`.  It commutes with stabilisation and recolouring and keeps the values over a
subset of the base.

## Main definitions

* `CobordismProgram.Collapse.scanFrom`: the iterated scan.

## Main results

* `CobordismProgram.Collapse.isMember_scanFrom`
* `CobordismProgram.Collapse.scanFrom_stabilise`, `CobordismProgram.Collapse.recolour_scanFrom`
-/

open Set CobordismProgram.Submanifolds CobordismProgram.Stages
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Collapse

variable {d N : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

variable (θ) in
/-- Scanning along the axes `a, …, a + k - 1` in turn. -/
def scanFrom (a : ℕ) : ∀ k : ℕ, a + k ≤ N → Member (kind θ N) → (Fin k → I) → Member (kind θ N)
  | 0, _, μ => fun _ ↦ μ
  | k + 1, h, μ =>
    FamilyClass.suspend (scan (axis ⟨a + k, h⟩))
      (scanFrom a k ((Nat.le_succ _).trans h) μ)

/-- Scanning along `k` axes from `a` on takes confined manifolds to loops. -/
theorem isMember_scanFrom (a : ℕ) : ∀ (k : ℕ) (h : a + k ≤ N) {P : Type} [TopologicalSpace P]
    (v : P → Member (kind θ N)), (confinedClass (kind θ N) d a).IsMember v →
      ((confinedClass (kind θ N) d (a + k)).loops k (emptyMember _)).IsMember
        fun s ↦ scanFrom θ a k h (v s)
  | 0, h, P, _, v, hv =>
    ⟨(confinedClass (kind θ N) d a).comp hv ContinuousMap.fst, fun _ _ ht ↦ ht.choose.elim0⟩
  | k + 1, h, P, _, v, hv => by
    obtain ⟨hk, hk'⟩ := isMember_scanFrom a k ((Nat.le_succ _).trans h) v hv
    refine ⟨(confinedClass (kind θ N) d (a + (k + 1))).comp
      (isMember_scan_confined ⟨a + k, h⟩ hk) (⟨fun p ↦ ((p.1, fun i ↦ p.2 i.succ), p.2 0),
        by fun_prop⟩ : C(P × (Fin (k + 1) → I), (P × (Fin k → I)) × I)), fun x y hy ↦ ?_⟩
    obtain ⟨i, hi⟩ := hy
    show scan _ (y 0) (scanFrom θ a k _ (v x) fun i ↦ y i.succ) = _
    induction i using Fin.cases with
    | zero =>
      rcases hi with h | h <;> rw [h]
      exacts [scan_zero _ _, scan_one _ _]
    | succ l => exact (congrArg _ (hk' x _ ⟨l, hi⟩)).trans (scan_emptyMember _ _)

/-- The iterated scan commutes with stabilisation. -/
theorem scanFrom_stabilise (a : ℕ) : ∀ (k : ℕ) (h : a + k ≤ N) (μ : Member (kind θ N))
    (y : Fin k → I), scanFrom θ a k (Nat.le_succ_of_le h) (stabilise θ N μ) y =
      stabilise θ N (scanFrom θ a k h μ y)
  | 0, _, _, _ => rfl
  | k + 1, h, μ, y => by
    show scan _ (y 0) (scanFrom θ a k _ (stabilise θ N μ) fun i ↦ y i.succ) = _
    rw [scanFrom_stabilise a k ((Nat.le_succ _).trans h) μ]
    refine Eq.trans ?_ (scan_pushMember projSucc_inclSucc (stabValue θ N)
      (axis ⟨a + k, h⟩) (y 0) _)
    rw [inclSucc_axis]
    rfl

/-- The iterated scan commutes with recolouring. -/
theorem recolour_scanFrom {m m' : ℕ} (α : @Quiver.Hom HigherCat.SegalGamma _ m m') (a : ℕ) :
    ∀ (k : ℕ) (h : a + k ≤ N) (μ : Member (kind (colours θ m) N)) (y : Fin k → I),
      recolour θ α (scanFrom (colours θ m) a k h μ y) =
        scanFrom (colours θ m') a k h (recolour θ α μ) y
  | 0, _, _, _ => rfl
  | k + 1, _, μ, _ =>
    (bindValue_scan _ _ _ _).trans (congrArg (scan _ _) (recolour_scanFrom α a k _ μ _))

/-- The iterated scan keeps the values over a subset. -/
theorem ValuesIn.scanFrom {T : Set X} {μ : Member (kind θ N)} (hμ : ValuesIn T μ) (a : ℕ) :
    ∀ (k : ℕ) (h : a + k ≤ N) (y : Fin k → I), ValuesIn T (Collapse.scanFrom θ a k h μ y)
  | 0, _, _ => hμ
  | k + 1, _, y => (ValuesIn.scanFrom hμ a k _ _).scan _ (y 0)

end CobordismProgram.Collapse
