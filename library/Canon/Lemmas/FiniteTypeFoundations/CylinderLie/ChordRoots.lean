/-
Trees in a Lie algebra with the infinitesimal braid relations.
-/
import Canon.Lemmas.Jacobi.TreeAS
import Canon.Lemmas.Jacobi.TreeIHX

/-!
# Trees in a Lie algebra with the infinitesimal braid relations

Let `t p q` be elements of a Lie algebra that are symmetric in two different indices, commute for
four different indices and satisfy the four-term relation, as the generators of the
Drinfeld–Kohno Lie algebra do. A tree whose legs carry the indices gives for each leg `v` an
element: the word read from `v`, with `t v q` for the letter `q`. This element does not depend on
the leg.

The proof of independence rests on one identity: for a monomial `K` in letters other than `v`
and `w`, each at most once, `⁅Θ v K, t v w⁆ = Θ w ⁅v, K⁆`, since the sum of the two
substitutions is again a substitution, by elements that commute with `t v w`.

## Main results

* `ChordRoot.lift_word_eq_lift_word`: independence of the root.
-/

noncomputable section

open TensorProduct

namespace FiniteTypeFoundations.ChordRoot

variable {R : Type*} [CommRing R] {X : Type*} [DecidableEq X] {𝔤 : Type*} [LieRing 𝔤]
  [LieAlgebra R 𝔤]

/-- A bracketing of a set of letters, each used once. -/
inductive Bracketing : Finset X → FreeLieAlgebra R X → Prop
  | of (p : X) : Bracketing {p} (FreeLieAlgebra.of R p)
  | lie {S T : Finset X} {J K : FreeLieAlgebra R X} : Disjoint S T → Bracketing S J →
      Bracketing T K → Bracketing (S ∪ T) ⁅J, K⁆

/-- An endomorphism that is a derivation and kills the generators of a set kills what they
generate. -/
theorem derivation_lift_eq_zero {f : X → 𝔤} (D : 𝔤 →ₗ[R] 𝔤)
    (hD : ∀ x y, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) {S : Finset X} {K : FreeLieAlgebra R X}
    (hK : Bracketing S K) (h : ∀ p ∈ S, D (f p) = 0) :
    D (FreeLieAlgebra.lift R f K) = 0 := by
  induction hK with
  | of p => rw [FreeLieAlgebra.lift_of_apply]; exact h p (Finset.mem_singleton_self p)
  | lie _ _ _ ihJ ihK =>
    rw [LieHom.map_lie, hD, ihJ fun p hp => h p (Finset.mem_union_left _ hp),
      ihK fun p hp => h p (Finset.mem_union_right _ hp), zero_lie, lie_zero, add_zero]

variable (t : X → X → 𝔤)

/-- The element that a word gives from the root `v`: the letter `p` goes to `t v p`. -/
abbrev fromRoot (v : X) : FreeLieAlgebra R X →ₗ⁅R⁆ 𝔤 :=
  FreeLieAlgebra.lift R (t v)

/-- The relations of infinitesimal braids: symmetry, commutation far apart, four terms. -/
structure IsInfinitesimalBraid : Prop where
  /-- `t p q` is symmetric in two different indices. -/
  symm : ∀ p q, p ≠ q → t p q = t q p
  /-- Elements with four different indices commute. -/
  comm : ∀ p q r s, p ≠ q → r ≠ s → p ≠ r → p ≠ s → q ≠ r → q ≠ s → ⁅t p q, t r s⁆ = 0
  /-- The four-term relation. -/
  four : ∀ p q r, p ≠ q → p ≠ r → q ≠ r → ⁅t p q, t p r + t q r⁆ = 0

variable {t}

/-- Words in disjoint sets of letters read from two different roots commute. -/
theorem lie_fromRoot_eq_zero (ht : IsInfinitesimalBraid t) {v w : X} (hvw : v ≠ w)
    {S T : Finset X} {J K : FreeLieAlgebra R X} (hJ : Bracketing S J) (hK : Bracketing T K)
    (hvS : v ∉ S) (hwS : w ∉ S) (hvT : v ∉ T) (hwT : w ∉ T) (hST : Disjoint S T) :
    ⁅fromRoot t v J, fromRoot t w K⁆ = 0 := by
  refine derivation_lift_eq_zero (LieAlgebra.ad R 𝔤 (fromRoot t v J))
    (fun x y => leibniz_lie _ x y) hK fun q hq => ?_
  rw [LieAlgebra.ad_apply]
  have h := derivation_lift_eq_zero (f := t v) (LieAlgebra.ad R 𝔤 (t w q))
    (fun x y => leibniz_lie _ x y) hJ fun p hp => ?_
  · rw [LieAlgebra.ad_apply] at h
    rw [← lie_skew, h, neg_zero]
  rw [LieAlgebra.ad_apply]
  exact ht.comm w q v p (ne_of_mem_of_not_mem hq hwT).symm (ne_of_mem_of_not_mem hp hvS).symm
    hvw.symm (ne_of_mem_of_not_mem hp hwS).symm (ne_of_mem_of_not_mem hq hvT)
    (fun e => Finset.disjoint_left.mp hST hp (e ▸ hq))

/-- The sum of the words read from two roots is the word in the sums of the letters. -/
theorem fromRoot_add_fromRoot (ht : IsInfinitesimalBraid t) {v w : X} (hvw : v ≠ w)
    {S : Finset X} {K : FreeLieAlgebra R X} (hK : Bracketing S K) (hv : v ∉ S) (hw : w ∉ S) :
    fromRoot t v K + fromRoot t w K = FreeLieAlgebra.lift R (fun p => t v p + t w p) K := by
  induction hK with
  | of p => simp only [fromRoot, FreeLieAlgebra.lift_of_apply]
  | @lie S T J K hST hJ hK ihJ ihK =>
    simp only [Finset.mem_union, not_or] at hv hw
    rw [LieHom.map_lie, LieHom.map_lie, LieHom.map_lie, ← ihJ hv.1 hw.1, ← ihK hv.2 hw.2,
      add_lie, lie_add, lie_add, lie_fromRoot_eq_zero ht hvw hJ hK hv.1 hw.1 hv.2 hw.2 hST,
      lie_fromRoot_eq_zero ht hvw.symm hJ hK hw.1 hv.1 hw.2 hv.2 hST, add_zero, zero_add]

/-- **The key identity.** -/
theorem lie_fromRoot_gen (ht : IsInfinitesimalBraid t) {v w : X} (hvw : v ≠ w) {S : Finset X}
    {K : FreeLieAlgebra R X} (hK : Bracketing S K) (hv : v ∉ S) (hw : w ∉ S) :
    ⁅fromRoot t v K, t v w⁆ = fromRoot t w ⁅FreeLieAlgebra.of R v, K⁆ := by
  have h : ⁅t v w, fromRoot t v K + fromRoot t w K⁆ = 0 := by
    rw [fromRoot_add_fromRoot ht hvw hK hv hw]
    refine derivation_lift_eq_zero (LieAlgebra.ad R 𝔤 (t v w))
      (fun x y => leibniz_lie _ x y) hK fun p hp => ?_
    exact ht.four v w p hvw (ne_of_mem_of_not_mem hp hv).symm (ne_of_mem_of_not_mem hp hw).symm
  rw [LieHom.map_lie, FreeLieAlgebra.lift_of_apply, ← ht.symm v w hvw]
  rw [lie_add, add_eq_zero_iff_eq_neg'] at h
  rw [h, lie_skew]

/-- A bracketing with a marked letter `w`, and the linear map that moves the root to `w`: it
sends what the other half of the edge carries to the word read from `w`. -/
inductive Marked (w : X) :
    Finset X → FreeLieAlgebra R X → (FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X) → Prop
  | of : Marked w {w} (FreeLieAlgebra.of R w) LinearMap.id
  | left {S T : Finset X} {J K : FreeLieAlgebra R X}
      {ρ : FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X} : Disjoint S T → Marked w S J ρ →
      Bracketing T K → Marked w (S ∪ T) ⁅J, K⁆ (ρ ∘ₗ LieAlgebra.ad R (FreeLieAlgebra R X) K)
  | right {S T : Finset X} {J K : FreeLieAlgebra R X}
      {ρ : FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X} : Disjoint S T → Bracketing S J →
      Marked w T K ρ →
      Marked w (S ∪ T) ⁅J, K⁆ (-(ρ ∘ₗ LieAlgebra.ad R (FreeLieAlgebra R X) J))

/-- The marked letter is one of the letters. -/
theorem Marked.mem {w : X} {S : Finset X} {J : FreeLieAlgebra R X}
    {ρ : FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X} (h : Marked w S J ρ) : w ∈ S := by
  induction h with
  | of => exact Finset.mem_singleton_self w
  | left _ _ _ ih => exact Finset.mem_union_left _ ih
  | right _ _ _ ih => exact Finset.mem_union_right _ ih

/-- A marked bracketing is a bracketing. -/
theorem Marked.bracketing {w : X} {S : Finset X} {J : FreeLieAlgebra R X}
    {ρ : FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X} (h : Marked w S J ρ) :
    Bracketing S J := by
  induction h with
  | of => exact Bracketing.of w
  | left hST _ hK ih => exact Bracketing.lie hST ih hK
  | right hST hJ _ ih => exact Bracketing.lie hST hJ ih

/-- A derivation that kills the letters other than the marked one passes a rerooting. -/
theorem Marked.derivation_apply {w : X} {S : Finset X} {J : FreeLieAlgebra R X}
    {ρ : FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X} (h : Marked w S J ρ) {D : 𝔤 →ₗ[R] 𝔤}
    (hD : ∀ x y, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) (hS : ∀ p ∈ S, p ≠ w → D (t w p) = 0)
    {P P' : FreeLieAlgebra R X} (hP : D (fromRoot t w P) = fromRoot t w P') :
    D (fromRoot t w (ρ P)) = fromRoot t w (ρ P') := by
  induction h generalizing P P' with
  | of => exact hP
  | @left S T J K ρ hST hm hK ih =>
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply]
    refine ih (fun p hp => hS p (Finset.mem_union_left _ hp)) ?_
    rw [LieHom.map_lie, hD, derivation_lift_eq_zero D hD hK fun p hp =>
      hS p (Finset.mem_union_right _ hp)
        (fun e => Finset.disjoint_left.mp hST hm.mem (e ▸ hp)), zero_lie, zero_add, hP,
      ← LieHom.map_lie]
  | @right S T J K ρ hST hJ hm ih =>
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, map_neg]
    refine congrArg Neg.neg (ih (fun p hp => hS p (Finset.mem_union_right _ hp)) ?_)
    rw [LieHom.map_lie, hD, derivation_lift_eq_zero D hD hJ fun p hp =>
      hS p (Finset.mem_union_left _ hp)
        (fun e => Finset.disjoint_right.mp hST hm.mem (e ▸ hp)), zero_lie, zero_add, hP,
      ← LieHom.map_lie]

/-- One step of moving the root past a vertex. -/
theorem lie_fromRoot_step (ht : IsInfinitesimalBraid t) {v w : X} {S T : Finset X}
    {J K : FreeLieAlgebra R X} {ρ : FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X}
    (hST : Disjoint S T) (hm : Marked w S J ρ) (hK : Bracketing T K) (hvS : v ∉ S) (hvT : v ∉ T)
    (hJ : fromRoot t v J = fromRoot t w (ρ (FreeLieAlgebra.of R v))) :
    ⁅fromRoot t v J, fromRoot t v K⁆ = fromRoot t w (ρ ⁅K, FreeLieAlgebra.of R v⁆) := by
  have hwT : w ∉ T := Finset.disjoint_left.mp hST hm.mem
  have hvw : v ≠ w := fun e => hvS (e ▸ hm.mem)
  have hb : LieAlgebra.ad R 𝔤 (fromRoot t v K) (fromRoot t w (FreeLieAlgebra.of R v)) =
      fromRoot t w ⁅FreeLieAlgebra.of R v, K⁆ := by
    rw [← lie_fromRoot_gen ht hvw hK hvT hwT, LieAlgebra.ad_apply,
      show fromRoot t w (FreeLieAlgebra.of R v) = t w v from FreeLieAlgebra.lift_of_apply (t w) v,
      ht.symm v w hvw]
  have hkill : ∀ p ∈ S, p ≠ w → LieAlgebra.ad R 𝔤 (fromRoot t v K) (t w p) = 0 := by
    intro p hp hpw
    have hp' : Bracketing (R := R) {p} (FreeLieAlgebra.of R p) := Bracketing.of p
    have h := lie_fromRoot_eq_zero ht hvw hK hp' hvT hwT
      (by simpa using (ne_of_mem_of_not_mem hp hvS).symm) (by simpa using hpw.symm)
      (Finset.disjoint_singleton_right.mpr (Finset.disjoint_left.mp hST hp))
    rw [LieAlgebra.ad_apply]
    rwa [show fromRoot t w (FreeLieAlgebra.of R p) = t w p from
      FreeLieAlgebra.lift_of_apply (t w) p] at h
  have h := hm.derivation_apply (D := LieAlgebra.ad R 𝔤 (fromRoot t v K))
    (fun x y => leibniz_lie _ x y) hkill hb
  rw [← lie_skew K (FreeLieAlgebra.of R v), map_neg, map_neg, ← h, LieAlgebra.ad_apply, hJ,
    lie_skew]

/-- **Moving the root**: the word `J` read from `v` is the rerooted word read from a letter
`w` of `J`. -/
theorem fromRoot_eq_fromRoot (ht : IsInfinitesimalBraid t) {w : X} {S : Finset X}
    {J : FreeLieAlgebra R X} {ρ : FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X}
    (h : Marked w S J ρ) {v : X} (hv : v ∉ S) :
    fromRoot t v J = fromRoot t w (ρ (FreeLieAlgebra.of R v)) := by
  induction h with
  | of =>
    rw [LinearMap.id_apply, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply]
    exact ht.symm v w (by simpa using hv)
  | @left S T J K ρ hST hm hK ih =>
    simp only [Finset.mem_union, not_or] at hv
    rw [LieHom.map_lie, lie_fromRoot_step ht hST hm hK hv.1 hv.2 (ih hv.1), LinearMap.comp_apply,
      LieAlgebra.ad_apply]
  | @right S T J K ρ hST hJ hm ih =>
    simp only [Finset.mem_union, not_or] at hv
    rw [LieHom.map_lie, ← lie_skew,
      lie_fromRoot_step ht hST.symm hm hJ hv.2 hv.1 (ih hv.2), LinearMap.neg_apply,
      LinearMap.comp_apply, LieAlgebra.ad_apply, map_neg]

section Tree

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq L] {D : Jacobi.Diagram V L}
  {c : L → X}

omit [DecidableEq L] in
/-- The reading through a half-edge of a tree is a bracketing of its letters. -/
theorem bracketing_word (hc : D.Connected) (hD : ¬ D.HasCycle) (hinj : Function.Injective c) :
    ∀ (n : ℕ) (x : Jacobi.HalfEdge V L), D.Reads n x →
      (D.leaves n x).Nodup ∧
        Bracketing ((D.leaves n x).map c).toFinset (D.lieWord R c n x) := by
  intro n
  induction n with
  | zero => exact fun x h => absurd h (by unfold Jacobi.Diagram.Reads; exact not_false)
  | succ n ih =>
    intro x hx
    have hnd : (D.leaves (n + 1) x).Nodup := by
      have h := Jacobi.Diagram.edgeLeaves_eq_univ hc hD x
      rw [Jacobi.Diagram.edgeLeaves] at h
      have h' : (D.leaves (Fintype.card (Jacobi.HalfEdge V L)) x +
          D.leaves (Fintype.card (Jacobi.HalfEdge V L)) (D.pair x)).Nodup :=
        h ▸ Finset.univ.nodup
      rw [Jacobi.Diagram.leaves_eq_card hD hx]
      exact (Multiset.nodup_add.mp h').1
    refine ⟨hnd, ?_⟩
    rcases hp : D.pair x with ⟨v, i⟩ | l
    · rw [Jacobi.Diagram.reads_succ_iff_of_inl _ hp] at hx
      rw [Jacobi.Diagram.leaves_succ_of_inl D n hp] at hnd ⊢
      rw [Jacobi.Diagram.lieWord_succ_of_inl D c n hp, add_comm, Multiset.map_add,
        Multiset.toFinset_add]
      refine Bracketing.lie ?_ (ih _ hx.2).2 (ih _ hx.1).2
      refine Finset.disjoint_left.mpr fun q hq hq' => ?_
      obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hq)
      obtain ⟨l', hl', e⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hq')
      exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp hnd).2.2 (hinj e ▸ hl') hl
    · rw [Jacobi.Diagram.leaves_succ_of_inr D n hp, Jacobi.Diagram.lieWord_succ_of_inr D c n hp,
        Multiset.map_singleton, Multiset.toFinset_singleton]
      exact Bracketing.of _

omit [DecidableEq L] in
/-- A leg met by the reading through a half-edge marks its word, and the word read from the leg
is the rerooted word of the other half. -/
theorem exists_marked (hc : D.Connected) (hD : ¬ D.HasCycle) (hinj : Function.Injective c) :
    ∀ (n : ℕ) (x : Jacobi.HalfEdge V L), D.Reads n x → ∀ l ∈ D.leaves n x,
      ∃ ρ, Marked (c l) ((D.leaves n x).map c).toFinset (D.lieWord R c n x) ρ ∧
        D.word R c (Sum.inr l) = ρ (D.word R c (D.pair x)) := by
  intro n
  induction n with
  | zero => exact fun x h => absurd h (by unfold Jacobi.Diagram.Reads; exact not_false)
  | succ n ih =>
    intro x hx l hl
    rcases hp : D.pair x with ⟨v, i⟩ | l'
    · have hb := (bracketing_word (R := R) hc hD hinj (n + 1) x hx).1
      rw [Jacobi.Diagram.reads_succ_iff_of_inl _ hp] at hx
      rw [Jacobi.Diagram.leaves_succ_of_inl D n hp] at hl hb ⊢
      rw [Jacobi.Diagram.lieWord_succ_of_inl D c n hp, add_comm, Multiset.map_add,
        Multiset.toFinset_add]
      have hdis : Disjoint ((D.leaves n (Sum.inl (v, i + 2))).map c).toFinset
          ((D.leaves n (Sum.inl (v, i + 1))).map c).toFinset := by
        refine Finset.disjoint_left.mpr fun q hq hq' => ?_
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hq)
        obtain ⟨a', ha', e⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hq')
        exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp hb).2.2 (hinj e ▸ ha') ha
      have h1 : D.word R c (D.pair (Sum.inl (v, i + 1))) =
          ⁅D.word R c (Sum.inl (v, i)), D.word R c (Sum.inl (v, i + 2))⁆ := by
        rw [Jacobi.Diagram.word_of_pair_eq_inl hD c (D.pair_pair (Sum.inl (v, i + 1))),
          Jacobi.Diagram.slot_add_one_add_one, Jacobi.Diagram.slot_add_one_add_two]
      have h2 : D.word R c (D.pair (Sum.inl (v, i + 2))) =
          ⁅D.word R c (Sum.inl (v, i + 1)), D.word R c (Sum.inl (v, i))⁆ := by
        rw [Jacobi.Diagram.word_of_pair_eq_inl hD c (D.pair_pair (Sum.inl (v, i + 2))),
          Jacobi.Diagram.slot_add_two_add_one, Jacobi.Diagram.slot_add_two_add_two]
      rcases Multiset.mem_add.mp hl with hl | hl
      · obtain ⟨ρ, hρ, e⟩ := ih _ hx.1 l hl
        refine ⟨_, Marked.right hdis (bracketing_word hc hD hinj n _ hx.2).2 hρ, ?_⟩
        rw [e, h1, LinearMap.neg_apply, LinearMap.comp_apply, LieAlgebra.ad_apply,
          Jacobi.Diagram.lieWord_eq_word hD c hx.2, ← map_neg, lie_skew]
      · obtain ⟨ρ, hρ, e⟩ := ih _ hx.2 l hl
        refine ⟨_, Marked.left hdis hρ (bracketing_word hc hD hinj n _ hx.1).2, ?_⟩
        rw [e, h2, LinearMap.comp_apply, LieAlgebra.ad_apply,
          Jacobi.Diagram.lieWord_eq_word hD c hx.1]
    · rw [Jacobi.Diagram.leaves_succ_of_inr D n hp, Multiset.mem_singleton] at hl
      subst hl
      rw [Jacobi.Diagram.leaves_succ_of_inr D n hp, Jacobi.Diagram.lieWord_succ_of_inr D c n hp,
        Multiset.map_singleton, Multiset.toFinset_singleton]
      exact ⟨LinearMap.id, Marked.of, by rw [LinearMap.id_apply]⟩

/-- **The root does not matter**: the words of a tree read from two of its legs give one
element. -/
theorem lift_word_eq_lift_word (ht : IsInfinitesimalBraid t) (hc : D.Connected)
    (hD : ¬ D.HasCycle) (hinj : Function.Injective c) (l m : L) :
    fromRoot t (c l) (D.word R c (Sum.inr l)) = fromRoot t (c m) (D.word R c (Sum.inr m)) := by
  by_cases hlm : l = m
  · rw [hlm]
  have hr := Jacobi.Diagram.reads_card hD (Sum.inr l : Jacobi.HalfEdge V L)
  have hm : m ∈ D.leaves (Fintype.card (Jacobi.HalfEdge V L)) (Sum.inr l) := by
    have h := Jacobi.Diagram.edgeLeaves_eq_univ hc hD (Sum.inr l : Jacobi.HalfEdge V L)
    have hmem : m ∈ D.edgeLeaves (Sum.inr l) := h ▸ Finset.mem_univ m
    rw [Jacobi.Diagram.edgeLeaves, Multiset.mem_add,
      Jacobi.Diagram.card_halfEdge_eq_succ (Sum.inr l : Jacobi.HalfEdge V L),
      Jacobi.Diagram.leaves_succ_of_inr D _ (D.pair_pair (Sum.inr l)),
      Multiset.mem_singleton, or_iff_left (Ne.symm hlm)] at hmem
    rwa [Jacobi.Diagram.card_halfEdge_eq_succ (Sum.inr l : Jacobi.HalfEdge V L)]
  obtain ⟨ρ, hρ, e⟩ := exists_marked (R := R) hc hD hinj _ _ hr m hm
  rw [e, Jacobi.Diagram.word_of_pair_eq_inr D c (D.pair_pair (Sum.inr l))]
  refine fromRoot_eq_fromRoot ht hρ fun h => ?_
  obtain ⟨a, ha, e'⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp h)
  exact Jacobi.Diagram.notMem_leaves_inr hD _ l (hinj e' ▸ ha)

end Tree

end FiniteTypeFoundations.ChordRoot
