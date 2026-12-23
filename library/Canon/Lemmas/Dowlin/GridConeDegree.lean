/-
The degrees of the reduction of the cone at a block.
-/
import Canon.Lemmas.Dowlin.BlockDegree
import Canon.Lemmas.Dowlin.Family.GradedOps
import Canon.Lemmas.Dowlin.GridConeDelete
import Canon.Lemmas.Dowlin.TurnedGrading

/-!
# Degrees of the cone at a block

For a graded turned grid with blocks the operators of the block algebra at a block are homogeneous, so
the inclusion and the projection of the reduced cone preserve the gradings, the reduced cone
having at both halves the grading of the choice `true` on the states through the point.  Hence the
equivalence from the deleted grid, extended by the pair of the block, to the cone at the block is
graded, by the grading of the deleted grid and `Dowlin.Family.coneGrading`.

## Main declarations

* `Dowlin.HasDegree`, `Dowlin.MapsDegree`: homogeneous vectors and maps.
* `Dowlin.BlockGrid.IsGradedTurned.isGraded_reducedCone`.
* `Dowlin.BlockGrid.IsGradedTurned.exists_equivalence_cone_isGraded`: the graded equivalence.
-/

open Finset Function Grid Matrix MvPolynomial

attribute [local instance] MvPolynomial.invertibleTwo

-- the depth of Mathlib's own build, needed for the modules over polynomials in two sets of variables
set_option maxSynthPendingDepth 3

namespace Dowlin

variable {K σ : Type} [CommRing K] {m : ℕ} {ι ι' ι'' : Type*}

/-- A vector of degree `e` for the grading `γ` of its indices. -/
def HasDegree (γ : ι → ℤ) (e : ℤ) (v : ι → MvPolynomial (Fin m) (MvPolynomial σ K)) : Prop :=
  ∀ x, IsTotalDegree (γ x - e) (v x)

/-- A map that lowers the degree of vectors by `δ`. -/
def MapsDegree (γ : ι → ℤ) (γ' : ι' → ℤ) (δ : ℤ)
    (f : (ι →₀ MvPolynomial (Fin m) (MvPolynomial σ K)) →ₗ[MvPolynomial (Fin m) (MvPolynomial σ K)]
      (ι' →₀ MvPolynomial (Fin m) (MvPolynomial σ K))) : Prop :=
  ∀ e (v : ι →₀ MvPolynomial (Fin m) (MvPolynomial σ K)),
    HasDegree γ e v → HasDegree γ' (e - δ) (f v)

/-- The total degree of a unit vector is that of its index. -/
theorem hasDegree_single [DecidableEq ι] (γ : ι → ℤ) (x : ι) :
    HasDegree (σ := σ) (K := K) (m := m) γ (γ x) (Pi.single x 1) := fun y => by
  rcases eq_or_ne y x with rfl | h
  · rw [Pi.single_eq_same, sub_self]
    exact IsTotalDegree.one
  · rw [Pi.single_eq_of_ne h]
    exact IsTotalDegree.zero

namespace MapsDegree

variable {γ : ι → ℤ} {γ' : ι' → ℤ} {γ'' : ι'' → ℤ} {δ δ' : ℤ}
  {f g : (ι →₀ MvPolynomial (Fin m) (MvPolynomial σ K)) →ₗ[MvPolynomial (Fin m) (MvPolynomial σ K)]
      (ι' →₀ MvPolynomial (Fin m) (MvPolynomial σ K))}

/-- Homogeneous entries give a map of a degree. -/
theorem of_single [Fintype ι] (h : ∀ x y, IsTotalDegree (γ' y - γ x + δ) (f (Finsupp.single x 1) y)) :
    MapsDegree γ γ' δ f := fun e v hv y => by
  have hsum : f v y = ∑ x, v x * f (Finsupp.single x 1) y := by
    conv_lhs => rw [← Finsupp.univ_sum_single v]
    rw [map_sum, Finsupp.finsetSum_apply]
    refine sum_congr rfl fun x _ => ?_
    rw [← Finsupp.smul_single_one x (v x), map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [hsum]
  exact IsTotalDegree.sum fun x _ => ((hv x).mul (h x y)).of_eq (by ring)

/-- The degree can be rewritten. -/
theorem of_eq (hf : MapsDegree γ γ' δ f) (h : δ = δ') : MapsDegree γ γ' δ' f := h ▸ hf

/-- The degrees add along composites. -/
theorem comp {f' : (ι' →₀ MvPolynomial (Fin m) (MvPolynomial σ K))
      →ₗ[MvPolynomial (Fin m) (MvPolynomial σ K)] (ι'' →₀ MvPolynomial (Fin m) (MvPolynomial σ K))}
    (hf' : MapsDegree γ' γ'' δ' f') (hf : MapsDegree γ γ' δ f) :
    MapsDegree γ γ'' (δ + δ') (f' ∘ₗ f) := fun e v hv x =>
  (hf' _ _ (hf e v hv) x).of_eq (by ring)

/-- Sums keep the degree. -/
theorem add (hf : MapsDegree γ γ' δ f) (hg : MapsDegree γ γ' δ g) : MapsDegree γ γ' δ (f + g) :=
  fun e v hv x => (hf e v hv x).add (hg e v hv x)

/-- Differences keep the degree. -/
theorem sub (hf : MapsDegree γ γ' δ f) (hg : MapsDegree γ γ' δ g) : MapsDegree γ γ' δ (f - g) :=
  fun e v hv x => (hf e v hv x).sub (hg e v hv x)

/-- The negative keeps the degree. -/
theorem neg (hf : MapsDegree γ γ' δ f) : MapsDegree γ γ' δ (-f) :=
  fun e v hv x => (hf e v hv x).neg

/-- A scalar adds its degree. -/
theorem smul (hf : MapsDegree γ γ' δ f) {a : MvPolynomial (Fin m) (MvPolynomial σ K)} {k : ℤ}
    (ha : IsTotalDegree k a) : MapsDegree γ γ' (δ + k) (a • f) :=
  fun e v hv x => (ha.mul (hf e v hv x)).of_eq (by ring)

/-- Powers of a map of degree zero have degree zero. -/
theorem pow {F : Module.End (MvPolynomial (Fin m) (MvPolynomial σ K))
      (ι →₀ MvPolynomial (Fin m) (MvPolynomial σ K))} (hF : MapsDegree γ γ 0 F) (i : ℕ) :
    MapsDegree γ γ 0 (F ^ i) := by
  induction i with
  | zero => exact fun e v hv => by simpa using hv
  | succ i ih => exact (ih.comp hF).of_eq (add_zero 0)

/-- Sums over a finite set keep the degree. -/
theorem sum {α : Type*} {s : Finset α}
    {F : α → ((ι →₀ MvPolynomial (Fin m) (MvPolynomial σ K))
      →ₗ[MvPolynomial (Fin m) (MvPolynomial σ K)] (ι' →₀ MvPolynomial (Fin m) (MvPolynomial σ K)))}
    (h : ∀ i ∈ s, MapsDegree γ γ' δ (F i)) : MapsDegree γ γ' δ (∑ i ∈ s, F i) := by
  refine Finset.sum_induction F (MapsDegree γ γ' δ) (fun _ _ => MapsDegree.add) ?_ h
  exact fun e v _ x => IsTotalDegree.zero

end MapsDegree

namespace Family

/-- Changing the signs of the basis is a graded equivalence. -/
theorem isGraded_equivalenceTwist {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : Family (MvPolynomial σ K) m ι} {g : (Fin m → Bool) → ι → ℤ} (hF : F.IsGraded g)
    (u : ι → MvPolynomial σ K) (hu : ∀ x, u x * u x = 1)
    (hu' : ∀ x, IsTotalDegree 0 (C (u x) : MvPolynomial (Fin m) (MvPolynomial σ K))) :
    (F.equivalenceTwist u hu).IsGraded g g :=
  ⟨hF, hF.twist hu hu', fun c x y => by
    show IsTotalDegree _ (diagonal (fun x => C (u x)) x y)
    rcases eq_or_ne x y with rfl | h
    · rw [diagonal_apply_eq, sub_self]
      exact hu' x
    · rw [diagonal_apply_ne _ h]
      exact IsTotalDegree.zero⟩

end Family

namespace BlockGrid

variable {n k : ℕ}

/-- The grading of the reduced cone: that of the choice `true` on the states through the point,
on both halves. -/
def reducedGrading {A : Type*} [CommRing A] (G : BlockGrid A n k)
    (g : (Fin k → Bool) → Equiv.Perm (Fin n) → ℤ) (e : Fin k → Fin m) (j : Fin k)
    (c : Fin m → Bool) : ThroughState (G.point j) ⊕ ThroughState (G.point j) → ℤ :=
  Sum.elim (fun y => g (update (c ∘ e) j true) y.1) fun y => g (update (c ∘ e) j true) y.1

/-- A grading of states through the point read in the coordinates of the reduced cone. -/
theorem hasDegree_smoothingCoords {z : Fin n × Fin n} {γ : ThroughState z → ℤ} {e : ℤ}
    {v : ThroughState z ⊕ ThroughState z → MvPolynomial (Fin m) (MvPolynomial σ K)} :
    HasDegree (Sum.elim γ γ) e v ↔
      HasDegree γ e (smoothingCoords z v).1 ∧ HasDegree γ e (smoothingCoords z v).2 := by
  simp [HasDegree, smoothingCoords, LinearEquiv.sumArrowLequivProdArrow, Sum.forall]

/-- The grading of the cone read in its coordinates. -/
theorem hasDegree_coneCoords {z : Fin n × Fin n} {γ : Equiv.Perm (Fin n) → ℤ} {e : ℤ}
    {v : Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n) → MvPolynomial (Fin m) (MvPolynomial σ K)} :
    HasDegree (Sum.elim (fun x => γ x + 1) fun x => γ x + if x z.1 = z.2 then 1 else 0) e v ↔
      (HasDegree (fun x : ThroughState z => γ x) (e - 1) (coneCoords z v).1.1 ∧
        HasDegree (fun x : OffState z => γ x) (e - 1) (coneCoords z v).1.2) ∧
      HasDegree (fun x : ThroughState z => γ x) (e - 1) (coneCoords z v).2.1 ∧
        HasDegree (fun x : OffState z => γ x) e (coneCoords z v).2.2 := by
  have key : ∀ (p : Equiv.Perm (Fin n) → Prop), (∀ x, p x) ↔
      (∀ x : ThroughState z, p x) ∧ ∀ x : OffState z, p x := fun p =>
    ⟨fun h => ⟨fun x => h _, fun x => h _⟩, fun h x => by
      by_cases hx : x z.1 = z.2
      exacts [h.1 ⟨x, hx⟩, h.2 ⟨x, hx⟩]⟩
  simp only [HasDegree, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  rw [key, key]
  refine and_congr (and_congr ?_ ?_) (and_congr ?_ ?_) <;> refine forall_congr' fun x => ?_ <;>
    simp [coneCoords, stateCoords, splitEquiv_apply, LinearEquiv.sumArrowLequivProdArrow, x.2,
      sub_sub_eq_add_sub]

namespace IsGradedTurned

variable {G : BlockGrid (MvPolynomial σ ℚ) n k} {o : Fin k → Bool} {d : Fin n × Fin n → ℕ}
  {g : (Fin k → Bool) → Equiv.Perm (Fin n) → ℤ} {A : ℤ} (hd : G.IsGradedTurned o d g A)
  {e : Fin k → Fin m} (he : Injective e) (S : SignAssignment n) (j : Fin k) (c : Fin m → Bool)
include hd

/-- The lines of a block have total degree one. -/
theorem isTotalDegree_lines (t : Fin k) :
    IsTotalDegree 1 (C (G.upperRow t) : MvPolynomial (Fin m) (MvPolynomial σ ℚ)) ∧
    IsTotalDegree 1 (C (G.lowerRow t) : MvPolynomial (Fin m) (MvPolynomial σ ℚ)) ∧
    IsTotalDegree 1 (C (G.leftCol t) : MvPolynomial (Fin m) (MvPolynomial σ ℚ)) ∧
    IsTotalDegree 1 (C (G.rightCol t) : MvPolynomial (Fin m) (MvPolynomial σ ℚ)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hd.isHomogeneous_lines t
  exact ⟨(IsTotalDegree.C_of_isHomogeneous h₁).of_eq Nat.cast_one,
    (IsTotalDegree.C_of_isHomogeneous h₂).of_eq Nat.cast_one,
    (IsTotalDegree.C_of_isHomogeneous h₃).of_eq Nat.cast_one,
    (IsTotalDegree.C_of_isHomogeneous h₄).of_eq Nat.cast_one⟩

include he in
/-- The weights of the family read along `e` have the degrees of the choices. -/
theorem isTotalDegree_pushWeight (p : Fin n × Fin n) :
    IsTotalDegree (G.turnDegree d (c ∘ e) p : ℤ) (G.pushWeight e c p) := by
  have h : (rename (R := MvPolynomial σ ℚ) e).toRingHom ∘ G.familyWeight (c ∘ e) =
      G.pushWeight e c := by
    rw [familyWeight, map_weightAt, pushWeight]
    congr 1
    · exact RingHom.ext fun a => rename_C e a
    · funext t
      simp
  rw [← h]
  exact (hd.isTotalDegree_familyWeight (c ∘ e) p).rename he

omit hd in
/-- Outside a block its choice is not seen. -/
theorem turnDegree_congr (c' : Fin k → Bool) (v : Bool) {p : Fin n × Fin n}
    (hp : ¬(p.1 ∈ pointCols (G.point j) ∧ p.2 ∈ pointRows (G.point j))) :
    G.turnDegree d (update c' j v) p = G.turnDegree d c' p := by
  by_cases hB : G.InBlock p
  · obtain ⟨t, h1, h2⟩ := hB
    have ht : t ≠ j := fun h => hp (h ▸ ⟨h1, h2⟩)
    rw [G.turnDegree_of_mem d h1 h2, G.turnDegree_of_mem d h1 h2, update_of_ne ht]
  · rw [G.turnDegree_of_notInBlock d hB, G.turnDegree_of_notInBlock d hB]

/-- The products of the lines in the block algebra are linear. -/
theorem isTotalDegree_pushBlock :
    IsTotalDegree 1 (G.pushBlock S j c e).rN ∧ IsTotalDegree 1 (G.pushBlock S j c e).rS := by
  obtain ⟨hu, hl, -, -⟩ := hd.isTotalDegree_lines (m := m) j
  constructor
  · rw [show (G.pushBlock S j c e).rN = C (G.upperRow j) by
      simp [pushBlock, pushWeight, blockAlgebra, upperRow,
        G.rowProd_weightAt C G.mid j (i := (G.point j).2) (by simp [pointRows])]]
    exact hu
  · rw [show (G.pushBlock S j c e).rS = C (G.lowerRow j) by
      simp [pushBlock, pushWeight, blockAlgebra, lowerRow,
        G.rowProd_weightAt C G.mid j (i := predCircle (G.point j).2) (by simp [pointRows])]]
    exact hl

omit hd in
/-- The degrees of the four cells for the choice `false`. -/
theorem blockDegree_eq (c' : Fin k → Bool) (v : ℤ × ℤ × ℤ × ℤ) :
    blockDegree (G.turnDegree d (update c' j false)) (G.point j) v = v.1 + v.2.1 := by
  have h₁ := predCircle_ne G.two_le (G.point j).1
  have h₂ := predCircle_ne G.two_le (G.point j).2
  rw [blockDegree, G.turnDegree_of_mem d (j := j) (by simp [pointCols]) (by simp [pointRows]),
    G.turnDegree_of_mem d (j := j) (by simp [pointCols]) (by simp [pointRows]),
    G.turnDegree_of_mem d (j := j) (by simp [pointCols]) (by simp [pointRows]),
    G.turnDegree_of_mem d (j := j) (by simp [pointCols]) (by simp [pointRows]), update_self]
  simp [diagonalPair, Prod.ext_iff, h₁, h₂, h₁.symm, h₂.symm]

include he

/-- **The operators of the block are homogeneous.** -/
theorem mapsDegree_blockOp (P Q : Equiv.Perm (Fin n) → Prop) [DecidablePred P] [DecidablePred Q]
    (v : ℤ × ℤ × ℤ × ℤ) :
    MapsDegree (fun x : Subtype P => g (update (c ∘ e) j false) x)
      (fun x : Subtype Q => g (update (c ∘ e) j false) x) (1 - (v.1 + v.2.1))
      (restrictStates P Q (blockOp S (G.pushWeight e c) (G.point j) v)) := by
  refine MapsDegree.of_single fun x y => ?_
  rw [restrictStates_single_apply, blockOp, rectCount_single, Finsupp.finsetSum_apply]
  refine IsTotalDegree.sum fun r hr => ?_
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs with hy hv
  · have hx := (mem_filter.1 hr).2
    set D := G.turnDegree d (update (c ∘ e) j false) with hD
    set D₀ : Fin n × Fin n → ℕ := fun p => if p ∈ ({G.point j,
      (predCircle (G.point j).1, predCircle (G.point j).2), (predCircle (G.point j).1, (G.point j).2),
      ((G.point j).1, predCircle (G.point j).2)} : Finset (Fin n × Fin n)) then 0 else D p with hD₀
    have hw : ∀ p, IsTotalDegree (D₀ p : ℤ) (offBlock (G.pushWeight e c) (G.point j) p) := by
      intro p
      simp only [hD₀, offBlock]
      split_ifs with hp
      · exact IsTotalDegree.one.of_eq Nat.cast_zero.symm
      · exact (hd.isTotalDegree_pushWeight he c p).of_eq (congrArg Nat.cast
          (turnDegree_congr j (c ∘ e) false (mt mem_block_iff.2 hp)).symm)
    have hprod := IsTotalDegree.prod (univ : Finset (Fin n × Fin n))
      (f := fun p => offBlock (G.pushWeight e c) (G.point j) p ^ (r.rect.chain p).toNat)
      fun p _ => (hw p).pow _
    have hdeg : g (update (c ∘ e) j false) y.1 -
        g (update (c ∘ e) j false) x.1 + (1 - (v.1 + v.2.1)) =
          ∑ p, (r.rect.chain p).toNat * (D₀ p : ℤ) := by
      rw [← hy, ← hx, hd.grading_tgt _ r, ← hD,
        cellDegree_eq_add_blockDegree G.two_le D (G.point j), hv, hD,
        blockDegree_eq j, ← hD, cellDegree]
      simp only [hD₀, Int.toNat_of_nonneg (r.rect.chain_nonneg _), mul_comm (r.rect.chain _)]
      ring
    rw [hdeg]
    rcases Int.units_eq_one_or (S.sign r) with hs | hs <;> rw [hs]
    · simpa [cellWeight] using hprod
    · simpa [cellWeight] using hprod.neg
  all_goals
    rw [smul_zero]
    exact IsTotalDegree.zero

/-- The maps built from `bend` and the single cells. -/
theorem mapsDegree_parts (N : ℕ) :
    let B := G.pushBlock S j c e
    let γ := g (update (c ∘ e) j false)
    let γX := fun x : ThroughState (G.point j) => γ x.1
    let γY := fun x : OffState (G.point j) => γ x.1
    MapsDegree γY γY 0 (B.bendInv N) ∧ MapsDegree γX γY 0 B.bendIn ∧
      MapsDegree γX γY 0 B.psiSum ∧ MapsDegree γY γX 1 B.phiSum ∧ MapsDegree γY γX 1 B.bendOut ∧
        MapsDegree γY γY (-1) B.inner := by
  intro B γ γX γY
  let P := fun x : Equiv.Perm (Fin n) => x (G.point j).1 = (G.point j).2
  let Q := fun x : Equiv.Perm (Fin n) => ¬ x (G.point j).1 = (G.point j).2
  have hp : MapsDegree γX γY 0 B.psiP := hd.mapsDegree_blockOp he S j c P Q (1, 0, 0, 0)
  have hq : MapsDegree γX γY 0 B.psiQ := hd.mapsDegree_blockOp he S j c P Q (0, 1, 0, 0)
  have hr : MapsDegree γY γX 1 B.phiR := hd.mapsDegree_blockOp he S j c Q P (0, 0, 1, 0)
  have hs : MapsDegree γY γX 1 B.phiS := hd.mapsDegree_blockOp he S j c Q P (0, 0, 0, 1)
  have hN : MapsDegree γY γY 0 B.north := hd.mapsDegree_blockOp he S j c Q Q (1, 0, 1, 0)
  have hS : MapsDegree γY γY 0 B.south := hd.mapsDegree_blockOp he S j c Q Q (0, 1, 0, 1)
  have hW : MapsDegree γY γY 0 B.west := hd.mapsDegree_blockOp he S j c Q Q (0, 1, 1, 0)
  have hE : MapsDegree γY γY 0 B.east := hd.mapsDegree_blockOp he S j c Q Q (1, 0, 0, 1)
  have hI : MapsDegree γY γY (-1) B.inner := hd.mapsDegree_blockOp he S j c Q Q (1, 1, 1, 1)
  obtain ⟨hn, hs'⟩ := hd.isTotalDegree_pushBlock S j c (e := e)
  have hbend : MapsDegree γY γY 0 B.bend :=
    (((((hW.comp hN).sub (hW.comp hS)).add (hW.comp hE)).sub (hE.comp hN)).add
      (hE.comp hS) |>.add (hE.comp hW)).add
        ((((hI.comp hW).of_eq (zero_add _)).sub ((hI.comp hE).of_eq (zero_add _))).smul
          (hn.sub hs') |>.of_eq (by norm_num))
  exact ⟨MapsDegree.sum fun i _ => hbend.neg.pow i, (hW.comp hp).add (hE.comp hq), hp.add hq,
    hr.add hs, ((hs.comp hW).of_eq (zero_add _)).sub ((hs.comp hN).of_eq (zero_add _)), hI⟩

/-- The grading of the cone at the block in the family read along `e`. -/
theorem coneGrading_eq :
    Family.coneGrading (fun c => g (c ∘ e)) (e j) c =
      Sum.elim (fun x => g (update (c ∘ e) j false) x + 1)
        fun x => g (update (c ∘ e) j false) x +
          if x (G.point j).1 = (G.point j).2 then 1 else 0 := by
  simp only [Family.coneGrading, update_comp_eq_of_injective c he j]
  congr 1
  funext x
  exact hd.grading_update _ j x

omit he in
/-- The grading of the reduced cone at the block. -/
theorem reducedGrading_eq :
    G.reducedGrading g e j c = Sum.elim
      (fun y => g (update (c ∘ e) j false) y.1 + 1)
      fun y => g (update (c ∘ e) j false) y.1 + 1 := by
  have h : (fun y : ThroughState (G.point j) => g (update (c ∘ e) j true) y.1) =
      fun y => g (update (c ∘ e) j false) y.1 + 1 :=
    funext fun y => by rw [hd.grading_update _ j y.1, if_pos y.2]
  rw [reducedGrading, h]

/-- A shear keeps the degrees of the cone. -/
theorem hasDegree_coneShear {t : MvPolynomial (Fin m) (MvPolynomial σ ℚ)}
    (ht : IsTotalDegree 0 t) {d' : ℤ}
    {u : ((ThroughState (G.point j) →₀ MvPolynomial (Fin m) (MvPolynomial σ ℚ)) ×
        (OffState (G.point j) →₀ MvPolynomial (Fin m) (MvPolynomial σ ℚ))) ×
      (ThroughState (G.point j) →₀ MvPolynomial (Fin m) (MvPolynomial σ ℚ)) ×
        (OffState (G.point j) →₀ MvPolynomial (Fin m) (MvPolynomial σ ℚ))}
    (γ : Equiv.Perm (Fin n) → ℤ) (hγ : γ = g (update (c ∘ e) j false))
    (h : (HasDegree (fun x : ThroughState (G.point j) => γ x) (d' - 1) u.1.1 ∧
        HasDegree (fun x : OffState (G.point j) => γ x) (d' - 1) u.1.2) ∧
      HasDegree (fun x : ThroughState (G.point j) => γ x) (d' - 1) u.2.1 ∧
        HasDegree (fun x : OffState (G.point j) => γ x) d' u.2.2) :
    let u' := (G.pushBlock S j c e).coneShear t u
    (HasDegree (fun x : ThroughState (G.point j) => γ x) (d' - 1) u'.1.1 ∧
        HasDegree (fun x : OffState (G.point j) => γ x) (d' - 1) u'.1.2) ∧
      HasDegree (fun x : ThroughState (G.point j) => γ x) (d' - 1) u'.2.1 ∧
        HasDegree (fun x : OffState (G.point j) => γ x) d' u'.2.2 := by
  obtain ⟨-, -, -, -, -, hI⟩ := hd.mapsDegree_parts he S j c 0 (e := e)
  subst hγ
  refine ⟨h.1, ?_, fun x => ?_⟩
  · simpa [BlockAlgebra.coneShear, BlockAlgebra.innerOff] using h.2.1
  · have := (h.2.2 x).add ((ht.mul (hI _ _ h.1.2 x)).of_eq (by ring))
    simpa [BlockAlgebra.coneShear, BlockAlgebra.innerOff] using this

/-- **The inclusion of the reduced cone keeps the degrees.** -/
theorem isTotalDegree_coneInclMatrix (x y) :
    IsTotalDegree (Family.coneGrading (fun c => g (c ∘ e)) (e j) c y -
        G.reducedGrading g e j c x) (G.coneInclMatrix S j c e x y) := by
  rw [hd.coneGrading_eq he j c, hd.reducedGrading_eq j c]
  obtain ⟨hinv, hin, hsum, -, -, -⟩ :=
    hd.mapsDegree_parts he S j c (Fintype.card (Equiv.Perm (Fin n))) (e := e)
  set γ := g (update (c ∘ e) j false) with hγ
  set E := Sum.elim (fun y : ThroughState (G.point j) => γ y.1 + 1) (fun y => γ y.1 + 1) x with hE
  have hv₀ := hasDegree_single (σ := σ) (K := ℚ) (m := m)
    (Sum.elim (fun y : ThroughState (G.point j) => γ y.1 + 1) fun y => γ y.1 + 1) x
  have hv := (hasDegree_smoothingCoords (z := G.point j)
    (γ := fun y : ThroughState (G.point j) => γ y.1 + 1)).1 hv₀
  rw [← hE] at hv
  set v := smoothingCoords (A := MvPolynomial (Fin m) (MvPolynomial σ ℚ)) (G.point j)
    (Pi.single x 1) with hv'
  have h1 : HasDegree (fun z : ThroughState (G.point j) => γ z.1) (E - 1) v.1 :=
    fun z => (hv.1 z).of_eq (by ring)
  have h2 : HasDegree (fun z : ThroughState (G.point j) => γ z.1) (E - 1) v.2 :=
    fun z => (hv.2 z).of_eq (by ring)
  have hout : HasDegree (fun z : OffState (G.point j) => γ z.1) (E - 1)
      (-((G.pushBlock S j c e).bendInv (Fintype.card (Equiv.Perm (Fin n)))
        ((G.pushBlock S j c e).bendIn v.1 + (G.pushBlock S j c e).psiSum v.2))) := fun z =>
    (hinv.neg (E - 1) ((G.pushBlock S j c e).bendIn v.1 + (G.pushBlock S j c e).psiSum v.2)
      (fun z => ((hin _ _ h1 z).add (hsum _ _ h2 z)).of_eq (by ring)) z).of_eq (by ring)
  have hu : ((HasDegree (fun z : ThroughState (G.point j) => γ z.1) (E - 1) v.1 ∧
      HasDegree (fun z : OffState (G.point j) => γ z.1) (E - 1)
        ((G.pushBlock S j c e).coneIncl (Fintype.card (Equiv.Perm (Fin n))) v).1.2) ∧
      HasDegree (fun z : ThroughState (G.point j) => γ z.1) (E - 1) v.2 ∧
      HasDegree (fun z : OffState (G.point j) => γ z.1) E
        ((G.pushBlock S j c e).coneIncl (Fintype.card (Equiv.Perm (Fin n))) v).2.2) :=
    ⟨⟨h1, by simpa [BlockAlgebra.coneIncl] using hout⟩, h2, fun z => IsTotalDegree.zero⟩
  have h := hd.hasDegree_coneShear he S j c
    (IsTotalDegree.C_of_isHomogeneous (m := m) (isHomogeneous_C σ (⅟2 : ℚ))).neg γ hγ
    (u := (G.pushBlock S j c e).coneIncl (Fintype.card (Equiv.Perm (Fin n))) v) hu
  rw [← invOf_two_eq_C] at h
  have hrow : coneCoords (G.point j) (fun y => G.coneInclMatrix S j c e x y) =
      (G.pushBlock S j c e).coneShear (-C ⅟2)
        ((G.pushBlock S j c e).coneIncl (Fintype.card (Equiv.Perm (Fin n))) v) := by
    simp [coneInclMatrix, coordMatrix, hv']
  refine hasDegree_coneCoords (z := G.point j) (v := fun y => G.coneInclMatrix S j c e x y) |>.2 ?_ y
  rw [hrow]
  exact h

/-- **The projection to the reduced cone keeps the degrees.** -/
theorem isTotalDegree_coneProjMatrix (x y) :
    IsTotalDegree (G.reducedGrading g e j c y -
        Family.coneGrading (fun c => g (c ∘ e)) (e j) c x)
      (G.coneProjMatrix S j c e x y) := by
  rw [hd.coneGrading_eq he j c, hd.reducedGrading_eq j c]
  obtain ⟨hinv, -, -, hphi, hout, -⟩ :=
    hd.mapsDegree_parts he S j c (Fintype.card (Equiv.Perm (Fin n))) (e := e)
  set γ := g (update (c ∘ e) j false) with hγ
  set E := Sum.elim (fun x => γ x + 1)
    (fun x => γ x + if x (G.point j).1 = (G.point j).2 then 1 else 0) x with hE
  have hv := hasDegree_coneCoords.1 (hasDegree_single (σ := σ) (K := ℚ) (m := m)
    (Sum.elim (fun x => γ x + 1) fun x => γ x + if x (G.point j).1 = (G.point j).2 then 1 else 0) x)
  rw [← hE] at hv
  have h := hd.hasDegree_coneShear he S j c
    (IsTotalDegree.C_of_isHomogeneous (m := m) (isHomogeneous_C σ (⅟2 : ℚ))) γ hγ hv
  rw [← invOf_two_eq_C] at h
  set u := (G.pushBlock S j c e).coneShear (C ⅟2)
    (coneCoords (A := MvPolynomial (Fin m) (MvPolynomial σ ℚ)) (G.point j) (Pi.single x 1)) with hu
  obtain ⟨⟨h1, -⟩, h2, h3⟩ := h
  have hz := hinv _ _ h3
  have hrow : smoothingCoords (G.point j) (fun y => G.coneProjMatrix S j c e x y) =
      (G.pushBlock S j c e).coneProj (Fintype.card (Equiv.Perm (Fin n))) u := by
    simp [coneProjMatrix, coordMatrix, hu]
  refine hasDegree_smoothingCoords (v := fun y => G.coneProjMatrix S j c e x y) |>.2
    ⟨fun z => ?_, fun z => ?_⟩ y
  · have := (h1 z).add ((hphi _ _ hz z).of_eq (by ring))
    rw [hrow]
    exact IsTotalDegree.of_eq (by simpa [BlockAlgebra.coneProj] using this) (by ring)
  · have := (h2 z).sub ((hout _ _ hz z).of_eq (by ring))
    rw [hrow]
    exact IsTotalDegree.of_eq (by simpa [BlockAlgebra.coneProj] using this) (by ring)

/-- The intertwiners of the reduced cone have the degrees of its grading. -/
theorem isTotalDegree_reducedGauge (i : Fin m) (x) :
    IsTotalDegree (G.reducedGrading g e j (update c i true) x -
        G.reducedGrading g e j (update c i false) x)
      (C (G.reducedGauge he S j i x) : MvPolynomial (Fin m) (MvPolynomial σ ℚ)) := by
  have key : ∀ y : ThroughState (G.point j),
      IsTotalDegree (g (update (update c i true ∘ e) j true) y.1 -
          g (update (update c i false ∘ e) j true) y.1)
        (C (G.otherGauge he S j i y.1) : MvPolynomial (Fin m) (MvPolynomial σ ℚ)) := by
    intro y
    rcases eq_or_ne i (e j) with rfl | hi
    · rw [update_comp_eq_of_injective c he j, update_comp_eq_of_injective c he j, update_idem,
        update_idem, sub_self, otherGauge, if_pos rfl, map_one]
      exact IsTotalDegree.one
    · have h := (hd.isGraded_family S).push (e := e) (he := he) |>.gauge
        (update c (e j) true) i y.1
      simp only [update_comm (Ne.symm hi), update_comp_eq_of_injective _ he j] at h
      rw [otherGauge, if_neg hi]
      exact h
  rcases x with y | y <;> simpa [reducedGrading, reducedGauge] using key y

omit c in
/-- **The reduced cone is graded.** -/
theorem isGraded_reducedCone :
    (G.reducedCone he S j).IsGraded (G.reducedGrading g e j) :=
  (((hd.isGraded_family S).push).cone
      (by rw [invOf_two_eq_C]; exact IsTotalDegree.C_of_isHomogeneous (isHomogeneous_C _ _))
      (e j)).retract
    (fun c => hd.isTotalDegree_coneInclMatrix he S j c)
    (fun c => hd.isTotalDegree_coneProjMatrix he S j c)
    fun c i x => hd.isTotalDegree_reducedGauge he S j c i x

end IsGradedTurned

section Delete

variable {G : BlockGrid (MvPolynomial σ ℚ) (n + 1) (k + 1)} {o : Fin (k + 1) → Bool}
  {d : Fin (n + 1) × Fin (n + 1) → ℕ}
  {g : (Fin (k + 1) → Bool) → Equiv.Perm (Fin (n + 1)) → ℤ} {A : ℤ} {a b : Fin n}
  {j : Fin (k + 1)}

/-- **The graded equivalence at a block**: from the deleted grid extended by the pair of the block
to the cone, both halves of the source graded by `Dowlin.BlockGrid.deleteGrading`. -/
theorem IsGradedTurned.exists_equivalence_cone_isGraded (hd : G.IsGradedTurned o d g A)
    (hj : G.point j = (a.succ, b.succ)) (hn : 2 ≤ n)
    (S' : SignAssignment (n + 1)) {e : Fin (k + 1) → Fin m} (he : Injective e) :
    ∃ (S : SignAssignment n) (E : Family.Equivalence
      ((((G.delete hj hd.turned.interior hn).family S).push (e ∘ j.succAbove)
        (he.comp Fin.succAbove_right_injective)).pair (G.blockDefect j) (G.blockTotal j))
      (((G.family S').push e he).cone ⅟2 (e j))),
      E.IsGraded
        (fun c => Sum.elim (deleteGrading g a b j (c ∘ e ∘ j.succAbove))
          (deleteGrading g a b j (c ∘ e ∘ j.succAbove)))
        (Family.coneGrading (fun c => g (c ∘ e)) (e j)) := by
  obtain ⟨S, T, F, hu, heq, htwist⟩ := exists_reducedCone_eq hj hd.turned.interior hn S' he
  refine ⟨S, ?_⟩
  set D := ((G.delete hj hd.turned.interior hn).family S).push (e ∘ j.succAbove)
    (he.comp Fin.succAbove_right_injective) with hD
  set e₀ := smoothingEquiv hj
  have hκ : IsTotalDegree 0
      (C ⅟2 : MvPolynomial (Fin m) (MvPolynomial σ ℚ)) := by
    rw [invOf_two_eq_C]
    exact IsTotalDegree.C_of_isHomogeneous (isHomogeneous_C _ _)
  have hR := hd.isGraded_reducedCone he T j
  set g₀ := fun c : Fin m → Bool => deleteGrading g a b j (c ∘ e ∘ j.succAbove) with hg₀
  have hg : (fun c x => G.reducedGrading g e j c (e₀.symm.symm x)) =
      fun c => Sum.elim (g₀ c) (g₀ c) := by
    funext c x
    have hc : (j.insertNth true (c ∘ e ∘ j.succAbove) : Fin (k + 1) → Bool) =
        update (c ∘ e) j true := Fin.insertNth_removeNth j true (c ∘ e)
    rcases x with x | x <;>
      simp [reducedGrading, e₀, smoothingEquiv, throughStateEquiv, Equiv.subtypeEquivRight_apply,
        hg₀, hd.deleteGrading_eq hj hn, hc]
  have hP : (D.pair (G.blockDefect j) (G.blockTotal j)).IsGraded
      fun c => Sum.elim (g₀ c) (g₀ c) := by
    rw [← heq, ← hg]
    exact hR.reindex e₀.symm
  have hback : ((D.pair (G.blockDefect j) (G.blockTotal j))).reindex e₀ = G.reducedCone he T j := by
    rw [← heq]
    exact Family.eq_of_data (fun c x y => by simp [Family.reindex]) rfl rfl
      fun i x => by simp [Family.reindex]
  have hgrade : (fun c x => Sum.elim (g₀ c) (g₀ c) (e₀.symm x)) = G.reducedGrading g e j :=
    funext fun c => funext fun x => by
      have h := congrFun (congrFun hg c) (e₀.symm x)
      simp only [Equiv.symm_symm, Equiv.apply_symm_apply] at h
      exact h.symm
  have h₁ : ∃ E : Family.Equivalence (D.pair (G.blockDefect j) (G.blockTotal j))
      ((D.pair (G.blockDefect j) (G.blockTotal j)).reindex e₀),
      E.IsGraded (fun c => Sum.elim (g₀ c) (g₀ c)) (G.reducedGrading g e j) :=
    ⟨_, hgrade ▸ Family.isGraded_equivalenceReindex hP e₀⟩
  rw [hback] at h₁
  obtain ⟨E₁, hE₁⟩ := h₁
  have hF := (hd.isGraded_family T).push (e := e) (he := he)
  have hu' : ∀ x, IsTotalDegree 0 (C (((F x : ℤ) : MvPolynomial σ ℚ)) :
      MvPolynomial (Fin m) (MvPolynomial σ ℚ)) := fun x => by
    rcases Int.units_eq_one_or (F x) with h | h <;> rw [h]
    · simpa using IsTotalDegree.one
    · simpa using IsTotalDegree.one.neg
  have h₃ : ∃ E : Family.Equivalence (((G.family T).push e he).cone ⅟2 (e j))
      ((((G.family T).push e he).twist (fun x => ((F x : ℤ) : MvPolynomial σ ℚ)) hu).cone ⅟2 (e j)),
      E.IsGraded (Family.coneGrading (fun c => g (c ∘ e)) (e j))
        (Family.coneGrading (fun c => g (c ∘ e)) (e j)) :=
    ⟨_, (Family.isGraded_equivalenceTwist hF _ hu hu').cone hκ (e j)⟩
  rw [htwist] at h₃
  obtain ⟨E₃, hE₃⟩ := h₃
  have hE₂ := Family.Equivalence.IsGraded.retractEquivalence (h := G.isRetraction_cone he T j)
    (hF.cone hκ (e j)) (fun c => hd.isTotalDegree_coneInclMatrix he T j c)
    (fun c => hd.isTotalDegree_coneProjMatrix he T j c)
    fun c i x => hd.isTotalDegree_reducedGauge he T j c i x
  exact ⟨_, (hE₁.trans hE₂).trans hE₃⟩

end Delete

end BlockGrid

end Dowlin
