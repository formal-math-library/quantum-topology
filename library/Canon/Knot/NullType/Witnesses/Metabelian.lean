/-
Surgery on a clasper of any shape with null-homologous leaves, and metabelian representations.
-/
import Canon.Knot.NullType.Witnesses.SlotTwist
import Canon.Lemmas.StatementNotions.NullType.Metabelian

/-!
# Metabelian representations under surgery on a clasper with null leaves

Let `B` be a commutative normal subgroup of a group `G` with commutative quotient.  A representation
of the fundamental group in `G` with non-commutative image is a homomorphism from the group of the
framed link of a clasper which kills the meridians, and for the result of surgery one which kills
the parallels.  If the leaves of the clasper are null-homologous, twisting at the slots of the nodes
turns a homomorphism of either kind into one of the other kind.

The clasper may have any shape, but every edge of a leaf ends at a node.

## Main results

* `StatementNotions.NullType.exists_killsLoop_meridians`,
  `StatementNotions.NullType.exists_killsLoop_parallels`: the two exchanges.
* `StatementNotions.NullType.isColourable_iff_of_hasNullLeaves`: the manifold has a representation in
  `G` with non-commutative image exactly when the result of surgery has one.
-/

open Set Clasper FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.NullType

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} [PathConnectedSpace M]
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {c : ℕ} {L : Knot.Link (𝓡 3) M c}
  (T : Knot.Tube L) {G : Type*} [Group G] {B : Subgroup G} [B.Normal]
  {b : L.complementOf Finset.univ}

/-! ### Twisting a homomorphism at one slot -/

variable (e : Fin c ≃ Fin ne × Bool)
  (hT : ∀ (j : Fin c) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) (w : ℂ), e j = ends x →
    ‖w‖ ≤ 1 → T j (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
  (par : Fin c → C(Circle, L.complementOf Finset.univ))
  (hpar : ∀ j (z : Circle), (par j z : M) = T j ((z : ℂ).arg, 1))

include h hT hpar in
/-- **Twisting a homomorphism at a slot.**  A homomorphism which kills the meridians modulo `B` can
be changed at the slot `k` of the node `v`, without a change modulo `B`, so that its values on the
meridian at this slot and on the parallel at the other end of the edge are multiplied by an element
of `B` or its inverse, up to conjugation, and nothing else changes. -/
theorem exists_slotHom (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (v : Fin nn) (k : Fin 3)
    (φ : FundamentalGroup (L.complementOf Finset.univ) b →* G)
    (hφ : ∀ j, KillsLoop ((QuotientGroup.mk' B).comp φ) (T.meridianOf Finset.univ j)) :
    ∃ τ : PathTransport (L.complementOf Finset.univ) G, τ.holonomyHom b = φ ∧ ∀ a ∈ B,
      ∃ ρ : PathTransport (L.complementOf Finset.univ) G,
        (QuotientGroup.mk' B).comp (ρ.holonomyHom b) = (QuotientGroup.mk' B).comp φ ∧
        (∀ j, ρ.toFun (circleLoop (T.meridianOf Finset.univ j)) =
          τ.toFun (circleLoop (T.meridianOf Finset.univ j)) *
            if e j = ends (Sum.inr (Sum.inr (v, k))) then a else 1) ∧
        ∀ j, (e j = ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2) →
            τ.toFun (circleLoop (par j)) ∈ B) →
          ρ.toFun (circleLoop (par j)) = τ.toFun (circleLoop (par j)) *
            if e j = ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2)
            then a ^ (if twist (ends (Sum.inr (Sum.inr (v, k)))).1 then (1 : ℤ) else -1)
            else 1 := by
  have := simplyConnectedSpace_slotRegion h v k L
  obtain ⟨τ, rfl, hτ⟩ := exists_transport T
    (χ (Sum.inr (Sum.inr v)) '' slotRegion k) φ hφ
  refine ⟨τ, rfl, fun a ha => ?_⟩
  obtain ⟨ρ, h1, h2, h3⟩ := exists_slotTwist h T e hT hB τ hτ ha
  refine ⟨ρ, MonoidHom.ext fun g => ?_, h2, fun j => h3 j (par j) (hpar j)⟩
  induction g using Quotient.inductionOn with
  | _ p =>
    show QuotientGroup.mk' B (ρ.toFun p)⁻¹ = QuotientGroup.mk' B (τ.toFun p)⁻¹
    rw [map_inv, map_inv, h1]

omit [IsManifold (𝓡 3) ∞ M] in
include T in
/-- A homomorphism kills a free loop modulo `B` when the transport round the loop lies in `B`. -/
theorem killsLoop_mk_comp_iff (τ : PathTransport (L.complementOf Finset.univ) G)
    {ℓ : C(Circle, L.complementOf Finset.univ)} :
    KillsLoop ((QuotientGroup.mk' B).comp (τ.holonomyHom b)) ℓ ↔ τ.toFun (circleLoop ℓ) ∈ B := by
  have : PathConnectedSpace (L.complementOf Finset.univ) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf Finset.univ)
  have e1 : (τ.map (QuotientGroup.mk' B)).holonomyHom b =
      (QuotientGroup.mk' B).comp (τ.holonomyHom b) := MonoidHom.ext fun g => by
    induction g using Quotient.inductionOn with
    | _ p => exact (map_inv (QuotientGroup.mk' B) (τ.toFun p)).symm
  rw [← e1, killsLoop_holonomyHom_iff]
  exact QuotientGroup.eq_one_iff _

include h hT hpar in
/-- **Killing the meridian at a slot.** -/
theorem exists_killsLoop_meridian (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (v : Fin nn) (k : Fin 3)
    (φ : FundamentalGroup (L.complementOf Finset.univ) b →* G)
    (hφ : ∀ j, KillsLoop ((QuotientGroup.mk' B).comp φ) (T.meridianOf Finset.univ j)) :
    ∃ φ' : FundamentalGroup (L.complementOf Finset.univ) b →* G,
      (QuotientGroup.mk' B).comp φ' = (QuotientGroup.mk' B).comp φ ∧
      (∀ j, e j = ends (Sum.inr (Sum.inr (v, k))) → KillsLoop φ' (T.meridianOf Finset.univ j)) ∧
      (∀ j, e j ≠ ends (Sum.inr (Sum.inr (v, k))) →
        (KillsLoop φ' (T.meridianOf Finset.univ j) ↔
          KillsLoop φ (T.meridianOf Finset.univ j))) ∧
      (∀ j, e j ≠ ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2) →
        (KillsLoop φ' (par j) ↔ KillsLoop φ (par j))) ∧
      ∀ i j, e i = ends (Sum.inr (Sum.inr (v, k))) →
        e j = ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2) →
        KillsLoop φ (par j) → KillsLoop φ' (par j) → KillsLoop φ (T.meridianOf Finset.univ i) := by
  have : PathConnectedSpace (L.complementOf Finset.univ) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf Finset.univ)
  obtain ⟨τ, rfl, hτ⟩ := exists_slotHom h T e hT par hpar hB v k φ hφ
  set i₀ := e.symm (ends (Sum.inr (Sum.inr (v, k))))
  have hi₀ : ∀ {j}, e j = ends (Sum.inr (Sum.inr (v, k))) → j = i₀ := fun hj =>
    e.injective (hj.trans (e.apply_symm_apply _).symm)
  obtain ⟨ρ, h1, h2, h3⟩ := hτ (τ.toFun (circleLoop (T.meridianOf Finset.univ i₀)))⁻¹
    (B.inv_mem ((killsLoop_mk_comp_iff T τ).1 (hφ i₀)))
  refine ⟨ρ.holonomyHom b, h1, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    fun i j hi hj hp hp' => ?_⟩
  · rw [killsLoop_holonomyHom_iff, h2, if_pos hj, hi₀ hj, mul_inv_cancel]
  · rw [killsLoop_holonomyHom_iff, killsLoop_holonomyHom_iff, h2, if_neg hj, mul_one]
  · rw [killsLoop_holonomyHom_iff, killsLoop_holonomyHom_iff, h3 j fun hj' => absurd hj' hj,
      if_neg hj, mul_one]
  · rw [killsLoop_holonomyHom_iff] at hp hp' ⊢
    rw [h3 j fun _ => hp ▸ B.one_mem, if_pos hj, hp, one_mul] at hp'
    rw [hi₀ hi]
    split_ifs at hp' <;> simpa using hp'

include h hT hpar in
/-- **Killing the parallel at the other end of the edge of a slot.** -/
theorem exists_killsLoop_parallel (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (v : Fin nn) (k : Fin 3)
    (φ : FundamentalGroup (L.complementOf Finset.univ) b →* G)
    (hφ : ∀ j, KillsLoop ((QuotientGroup.mk' B).comp φ) (T.meridianOf Finset.univ j))
    (hφ' : ∀ j, KillsLoop ((QuotientGroup.mk' B).comp φ) (par j)) :
    ∃ φ' : FundamentalGroup (L.complementOf Finset.univ) b →* G,
      (QuotientGroup.mk' B).comp φ' = (QuotientGroup.mk' B).comp φ ∧
      (∀ j, e j = ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2) →
        KillsLoop φ' (par j)) ∧
      (∀ j, e j ≠ ends (Sum.inr (Sum.inr (v, k))) →
        (KillsLoop φ' (T.meridianOf Finset.univ j) ↔
          KillsLoop φ (T.meridianOf Finset.univ j))) ∧
      (∀ j, e j ≠ ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2) →
        (KillsLoop φ' (par j) ↔ KillsLoop φ (par j))) ∧
      ∀ i j, e i = ends (Sum.inr (Sum.inr (v, k))) →
        e j = ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2) →
        KillsLoop φ (T.meridianOf Finset.univ i) → KillsLoop φ' (T.meridianOf Finset.univ i) →
          KillsLoop φ (par j) := by
  have : PathConnectedSpace (L.complementOf Finset.univ) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf Finset.univ)
  obtain ⟨τ, rfl, hτ⟩ := exists_slotHom h T e hT par hpar hB v k φ hφ
  set j₀ := e.symm ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2)
  have hj₀ : ∀ {j}, e j = ((ends (Sum.inr (Sum.inr (v, k)))).1,
      !(ends (Sum.inr (Sum.inr (v, k)))).2) → j = j₀ := fun hj =>
    e.injective (hj.trans (e.apply_symm_apply _).symm)
  let n : ℤ := if twist (ends (Sum.inr (Sum.inr (v, k)))).1 then 1 else -1
  have hn : n * n = 1 := by simp only [n]; split_ifs <;> rfl
  have hmem := fun j => (killsLoop_mk_comp_iff T τ).1 (hφ' j)
  obtain ⟨ρ, h1, h2, h3⟩ := hτ (τ.toFun (circleLoop (par j₀)) ^ (-n)) (B.zpow_mem (hmem j₀) _)
  refine ⟨ρ.holonomyHom b, h1, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    fun i j hi hj hp hp' => ?_⟩
  · rw [killsLoop_holonomyHom_iff, h3 j fun _ => hmem j, if_pos hj, hj₀ hj, ← zpow_mul]
    show τ.toFun (circleLoop (par j₀)) * τ.toFun (circleLoop (par j₀)) ^ (-n * n) = 1
    rw [neg_mul, hn, zpow_neg_one, mul_inv_cancel]
  · rw [killsLoop_holonomyHom_iff, killsLoop_holonomyHom_iff, h2, if_neg hj, mul_one]
  · rw [killsLoop_holonomyHom_iff, killsLoop_holonomyHom_iff, h3 j fun hj' => absurd hj' hj,
      if_neg hj, mul_one]
  · rw [killsLoop_holonomyHom_iff] at hp hp' ⊢
    rw [h2, if_pos hi, hp, one_mul] at hp'
    have h4 := congrArg (· ^ (-n)) hp'
    rw [hj₀ hj]
    simpa only [← zpow_mul, neg_mul_neg, hn, zpow_one, one_zpow] using h4

/-! ### The two exchanges -/

/-- Two ends of edges are equal if the other ends are. -/
theorem eq_of_other_eq {u w : Fin ne × Bool} (h : (u.1, !u.2) = (w.1, !w.2)) : u = w := by
  simpa [Prod.ext_iff] using h

variable (hd : nd = 0) (hleaf : ∀ l : Fin nl, ∃ (v : Fin nn) (k : Fin 3),
  ends (Sum.inr (Sum.inr (v, k))) = ((ends (Sum.inl l)).1, !(ends (Sum.inl l)).2))

include h hT hpar hd hleaf in
/-- **From the parallels to the meridians.**  A homomorphism which kills the parallels, and the
meridians modulo `B`, can be changed into one which kills the meridians.  If this one kills the
parallels too, the first one killed the meridians. -/
theorem exists_killsLoop_meridians (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a)
    (φ : FundamentalGroup (L.complementOf Finset.univ) b →* G) (hp : ∀ j, KillsLoop φ (par j))
    (hφ : ∀ j, KillsLoop ((QuotientGroup.mk' B).comp φ) (T.meridianOf Finset.univ j)) :
    ∃ φ' : FundamentalGroup (L.complementOf Finset.univ) b →* G,
      (∀ j, KillsLoop φ' (T.meridianOf Finset.univ j)) ∧
      ((∀ j, KillsLoop φ' (par j)) → ∀ j, KillsLoop φ (T.meridianOf Finset.univ j)) := by
  classical
  choose vl kl hvk using hleaf
  have key : ∀ S : Finset (Fin nn × Fin 3),
      ∃ φ' : FundamentalGroup (L.complementOf Finset.univ) b →* G,
        (QuotientGroup.mk' B).comp φ' = (QuotientGroup.mk' B).comp φ ∧
        (∀ j l, e j = ends (Sum.inr (Sum.inr (vl l, kl l))) → KillsLoop φ' (par j)) ∧
        (∀ x ∈ S, ∀ i, e i = ends (Sum.inr (Sum.inr x)) →
          KillsLoop φ' (T.meridianOf Finset.univ i) ∧
          ∀ j, e j = ((ends (Sum.inr (Sum.inr x))).1, !(ends (Sum.inr (Sum.inr x))).2) →
            KillsLoop φ' (par j) → KillsLoop φ (T.meridianOf Finset.univ i)) ∧
        ∀ x ∉ S, ∀ i, e i = ends (Sum.inr (Sum.inr x)) →
          (KillsLoop φ' (T.meridianOf Finset.univ i) → KillsLoop φ (T.meridianOf Finset.univ i)) ∧
          ∀ j, e j = ((ends (Sum.inr (Sum.inr x))).1, !(ends (Sum.inr (Sum.inr x))).2) →
            KillsLoop φ' (par j) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨φ, rfl, fun j _ _ => hp j, by simp, fun x _ i _ => ⟨id, fun j _ => hp j⟩⟩
    | insert x S hx ih =>
      obtain ⟨φ₁, a1, a2, a3, a4⟩ := ih
      obtain ⟨φ₂, b1, b2, b3, b4, b5⟩ := exists_killsLoop_meridian h T e hT par hpar hB x.1 x.2 φ₁
        fun j => a1 ▸ hφ j
      have hne : ∀ {x' : Fin nn × Fin 3}, x' ≠ x →
          ends (Sum.inr (Sum.inr x')) ≠ ends (Sum.inr (Sum.inr x)) := fun hx' he =>
        hx' (Sum.inr_injective (Sum.inr_injective (ends.injective he)))
      have hne' : ∀ {x' : Fin nn × Fin 3}, x' ≠ x →
          ((ends (Sum.inr (Sum.inr x'))).1, !(ends (Sum.inr (Sum.inr x'))).2) ≠
            ((ends (Sum.inr (Sum.inr x))).1, !(ends (Sum.inr (Sum.inr x))).2) := fun hx' he =>
        hne hx' (eq_of_other_eq he)
      refine ⟨φ₂, b1.trans a1, fun j l hj => ?_, fun x' hx' i hi => ?_, fun x' hx' i hi => ?_⟩
      · refine (b4 j fun hj' => ?_).2 (a2 j l hj)
        exact Sum.inl_ne_inr (ends.injective
          (eq_of_other_eq ((hvk l).symm.trans (hj.symm.trans hj'))))
      · by_cases hxx : x' = x
        · subst hxx
          exact ⟨b2 i hi, fun j hj hj' => (a4 x' hx i hi).1
            (b5 i j hi hj ((a4 x' hx i hi).2 j hj) hj')⟩
        · have hx'' := (Finset.mem_insert.1 hx').resolve_left hxx
          exact ⟨(b3 i (hi ▸ hne hxx)).2 (a3 x' hx'' i hi).1, fun j hj hj' =>
            (a3 x' hx'' i hi).2 j hj ((b4 j (hj ▸ hne' hxx)).1 hj')⟩
      · have hxx : x' ≠ x := fun he => hx' (he ▸ Finset.mem_insert_self _ _)
        have hx'' : x' ∉ S := fun he => hx' (Finset.mem_insert_of_mem he)
        exact ⟨fun hi' => (a4 x' hx'' i hi).1 ((b3 i (hi ▸ hne hxx)).1 hi'), fun j hj =>
          (b4 j (hj ▸ hne' hxx)).2 ((a4 x' hx'' i hi).2 j hj)⟩
  obtain ⟨φ', -, h2, h3, -⟩ := key Finset.univ
  have huniq : ∀ j (ℓ : C(Circle, L.complementOf Finset.univ)),
      (∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) → ℓ = par j := fun j ℓ hℓ =>
    ContinuousMap.ext fun z => Subtype.ext ((hℓ z).trans (hpar j z).symm)
  have hall : ∀ ψ : FundamentalGroup (L.complementOf Finset.univ) b →* G,
      (∀ j v k, e j = ends (Sum.inr (Sum.inr (v, k))) →
        KillsLoop ψ (T.meridianOf Finset.univ j)) →
      (∀ j l, e j = ends (Sum.inr (Sum.inr (vl l, kl l))) → KillsLoop ψ (par j)) →
      ∀ j, KillsLoop ψ (T.meridianOf Finset.univ j) := fun ψ hn hl j => by
    rcases hx : ends.symm (e j) with l | d | ⟨v, k⟩
    · refine killsLoop_meridian_leaf h T e hT hd hn (hvk l) (fun i hi ℓ hℓ => ?_)
        (by rw [← hx, ends.apply_symm_apply])
      exact huniq i ℓ hℓ ▸ hl i l (hi.trans (hvk l).symm)
    · exact (hd ▸ d).elim0
    · exact hn j v k (by rw [← hx, ends.apply_symm_apply])
  exact ⟨φ', hall φ' (fun j v k hj => (h3 (v, k) (Finset.mem_univ _) j hj).1) h2, fun hp' =>
    hall φ (fun j v k hj => (h3 (v, k) (Finset.mem_univ _) j hj).2 _ (e.apply_symm_apply _) (hp' _))
      fun j _ _ => hp j⟩

include h hT hpar hd hleaf in
/-- **From the meridians to the parallels.**  Let the leaves be null-homologous and the quotient by
`B` commutative.  A homomorphism which kills the meridians can be changed into one which kills the
parallels.  If this one kills the meridians too, the first one killed the parallels. -/
theorem exists_killsLoop_parallels (hχ : HasNullLeaves χ) (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a)
    (hGB : ∀ a b : G ⧸ B, a * b = b * a)
    (φ : FundamentalGroup (L.complementOf Finset.univ) b →* G)
    (hm : ∀ j, KillsLoop φ (T.meridianOf Finset.univ j)) :
    ∃ φ' : FundamentalGroup (L.complementOf Finset.univ) b →* G, (∀ j, KillsLoop φ' (par j)) ∧
      ((∀ j, KillsLoop φ' (T.meridianOf Finset.univ j)) → ∀ j, KillsLoop φ (par j)) := by
  classical
  choose vl kl hvk using hleaf
  have hφ : ∀ j, KillsLoop ((QuotientGroup.mk' B).comp φ) (T.meridianOf Finset.univ j) :=
    fun j g hg => by rw [MonoidHom.comp_apply, hm j g hg, map_one]
  have hφ' : ∀ j, KillsLoop ((QuotientGroup.mk' B).comp φ) (par j) := fun j =>
    killsLoop_parallel h T e hT hd hχ (fun _ _ => hGB _ _) hφ j (hpar j)
  have hnode : ∀ j v k, e j = ends (Sum.inr (Sum.inr (v, k))) → KillsLoop φ (par j) :=
    fun j v k hj => killsLoop_parallel_node h T e hT hm hj (hpar j)
  -- the end at a leaf is the other end of the edge at its slot
  have hvk' : ∀ l, ((ends (Sum.inr (Sum.inr (vl l, kl l)))).1,
      !(ends (Sum.inr (Sum.inr (vl l, kl l)))).2) = ends (Sum.inl l) := fun l => by
    rw [hvk, Bool.not_not]
  have key : ∀ S : Finset (Fin nl),
      ∃ φ' : FundamentalGroup (L.complementOf Finset.univ) b →* G,
        (QuotientGroup.mk' B).comp φ' = (QuotientGroup.mk' B).comp φ ∧
        (∀ j v k, e j = ends (Sum.inr (Sum.inr (v, k))) → KillsLoop φ' (par j)) ∧
        (∀ l ∈ S, ∀ j, e j = ends (Sum.inl l) → KillsLoop φ' (par j) ∧
          ∀ i, e i = ends (Sum.inr (Sum.inr (vl l, kl l))) →
            KillsLoop φ' (T.meridianOf Finset.univ i) → KillsLoop φ (par j)) ∧
        ∀ l ∉ S, ∀ j, e j = ends (Sum.inl l) → (KillsLoop φ' (par j) → KillsLoop φ (par j)) ∧
          ∀ i, e i = ends (Sum.inr (Sum.inr (vl l, kl l))) →
            KillsLoop φ' (T.meridianOf Finset.univ i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨φ, rfl, hnode, by simp, fun l _ j _ => ⟨id, fun i _ => hm i⟩⟩
    | insert l S hl ih =>
      obtain ⟨φ₁, a1, a2, a3, a4⟩ := ih
      obtain ⟨φ₂, b1, b2, b3, b4, b5⟩ := exists_killsLoop_parallel h T e hT par hpar hB (vl l)
        (kl l) φ₁ (fun j => a1 ▸ hφ j) fun j => a1 ▸ hφ' j
      rw [hvk'] at b2 b4 b5
      have hne : ∀ {l'}, l' ≠ l → ends (Sum.inl l') ≠ ends (Sum.inl l) := fun hl' he =>
        hl' (Sum.inl_injective (ends.injective he))
      have hne' : ∀ {l'}, l' ≠ l → ends (Sum.inr (Sum.inr (vl l', kl l'))) ≠
          ends (Sum.inr (Sum.inr (vl l, kl l))) := fun hl' he =>
        hne hl' (by rw [← hvk', ← hvk', he])
      refine ⟨φ₂, b1.trans a1, fun j v k hj => ?_, fun l' hl' j hj => ?_, fun l' hl' j hj => ?_⟩
      · exact (b4 j fun hj' => Sum.inr_ne_inl (ends.injective (hj.symm.trans hj'))).2 (a2 j v k hj)
      · by_cases hll : l' = l
        · subst hll
          exact ⟨b2 j hj, fun i hi hi' => (a4 l' hl j hj).1
            (b5 i j hi hj ((a4 l' hl j hj).2 i hi) hi')⟩
        · have hl'' := (Finset.mem_insert.1 hl').resolve_left hll
          exact ⟨(b4 j (hj ▸ hne hll)).2 (a3 l' hl'' j hj).1, fun i hi hi' =>
            (a3 l' hl'' j hj).2 i hi ((b3 i (hi ▸ hne' hll)).1 hi')⟩
      · have hll : l' ≠ l := fun he => hl' (he ▸ Finset.mem_insert_self _ _)
        have hl'' : l' ∉ S := fun he => hl' (Finset.mem_insert_of_mem he)
        exact ⟨fun hj' => (a4 l' hl'' j hj).1 ((b4 j (hj ▸ hne hll)).1 hj'), fun i hi =>
          (b3 i (hi ▸ hne' hll)).2 ((a4 l' hl'' j hj).2 i hi)⟩
  obtain ⟨φ', -, h2, h3, -⟩ := key Finset.univ
  refine ⟨φ', fun j => ?_, fun hm' j => ?_⟩
  · rcases hx : ends.symm (e j) with l | d | ⟨v, k⟩
    · exact (h3 l (Finset.mem_univ l) j (by rw [← hx, ends.apply_symm_apply])).1
    · exact (hd ▸ d).elim0
    · exact h2 j v k (by rw [← hx, ends.apply_symm_apply])
  · rcases hx : ends.symm (e j) with l | d | ⟨v, k⟩
    · exact (h3 l (Finset.mem_univ l) j (by rw [← hx, ends.apply_symm_apply])).2 _
        (e.apply_symm_apply _) (hm' _)
    · exact (hd ▸ d).elim0
    · exact hnode j v k (by rw [← hx, ends.apply_symm_apply])

include h hT hpar hd hleaf in
/-- A homomorphism with commutative image that kills the parallels kills the meridians, if the
leaves are null-homologous. -/
theorem killsLoop_meridians_of_commute (hχ : HasNullLeaves χ)
    {φ : FundamentalGroup (L.complementOf Finset.univ) b →* G}
    (hφ : ∀ g g', φ g * φ g' = φ g' * φ g) (hp : ∀ j, KillsLoop φ (par j)) (j : Fin c) :
    KillsLoop φ (T.meridianOf Finset.univ j) := by
  have hr : ∀ a b : φ.range, a * b = b * a := by
    rintro ⟨_, g, rfl⟩ ⟨_, g', rfl⟩
    exact Subtype.ext (hφ g g')
  have hk : ∀ {ℓ : C(Circle, L.complementOf Finset.univ)}, KillsLoop φ.rangeRestrict ℓ ↔
      KillsLoop φ ℓ := fun {ℓ} =>
    forall₂_congr fun g _ => by
      rw [← Subtype.coe_inj]
      rfl
  obtain ⟨φ', h1, h2⟩ := exists_killsLoop_meridians h T e hT par hpar hd hleaf
    (B := (⊤ : Subgroup φ.range)) (fun a _ b _ => hr a b) φ.rangeRestrict (fun j => hk.2 (hp j))
    fun _ _ _ => (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_top _)
  exact hk.1 (h2 (fun j => killsLoop_parallel h T e hT hd hχ (fun _ _ => hr _ _) h1 j (hpar j)) j)

include h hT hd hleaf in
/-- **Surgery on a clasper with null leaves keeps metabelian colourability.**  Let `B` be a
commutative normal subgroup of `G` with commutative quotient.  The manifold is colourable by `G`
exactly when the result of surgery on a clasper with null-homologous leaves is, if the edges of the
leaves end at nodes and there are no disk-leaves. -/
theorem isColourable_iff_of_hasNullLeaves (hχ : HasNullLeaves χ)
    (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hGB : ∀ a b : G ⧸ B, a * b = b * a) {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N}
    (hs : Manifold3.IsOrientedDehnSurgery o T (fun _ => 0) (fun _ => 1) oN) :
    IsColourable G M ↔ IsColourable G N := by
  have : PathConnectedSpace (L.complementOf Finset.univ) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf Finset.univ)
  have : PathConnectedSpace (L.complementOf ∅) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf ∅)
  have : PathConnectedSpace N := hs.pathConnectedSpace
  obtain ⟨b⟩ : Nonempty (L.complementOf Finset.univ) := inferInstance
  obtain ⟨ε, hεs, hεk, hεf⟩ := hs.exists_continuousMap_complementOf_factor
  choose par hpar using fun j => Manifold3.exists_parallel_complementOf_univ T j one_ne_zero
  have huniq : ∀ {j} {ℓ : C(Circle, L.complementOf Finset.univ)},
      (∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) → ℓ = par j := fun hℓ =>
    ContinuousMap.ext fun z => Subtype.ext ((hℓ z).trans (hpar _ z).symm)
  let Ψ : L.complementOf ∅ ≃ₜ M :=
    (Homeomorph.setCongr L.coe_complementOf_empty).trans (Homeomorph.Set.univ M)
  set i := L.inclusionOf (Finset.empty_subset Finset.univ) with hi
  constructor
  · intro hM
    obtain ⟨ψ, g, g', hg⟩ := hM.of_surjective (Ψ : C(L.complementOf ∅, M))
      (map_homeomorph_bijective Ψ (i b)).2
    obtain ⟨φ, g, g', hg⟩ := IsColourable.of_surjective
      ⟨i b, ψ.comp (FundamentalGroup.map (Ψ : C(L.complementOf ∅, M)) (i b)), g, g', hg⟩ i
      (T.map_inclusionOf_surjective (Finset.empty_subset Finset.univ) b)
    have hm : ∀ j, KillsLoop (φ.comp (FundamentalGroup.map i b)) (T.meridianOf Finset.univ j) :=
      fun j => KillsLoop.comp_map _ (killsLoop_of_nullhomotopic _ (nullhomotopic_complementOf_empty
        (H := fun p => T j (0, ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)))
        ((T.continuous j).comp (by fun_prop)) (fun z => by simp [hi]; rfl)
        (fun z => by simp)))
    obtain ⟨φ₁, h1, h2⟩ := exists_killsLoop_parallels h T e hT par hpar hd hleaf hχ hB hGB _ hm
    obtain ⟨φ', hp, g, g', hg⟩ : ∃ φ' : FundamentalGroup (L.complementOf Finset.univ) b →* G,
        (∀ j, KillsLoop φ' (par j)) ∧ ∃ g g', φ' g * φ' g' ≠ φ' g' * φ' g := by
      by_cases hc : ∃ g g', φ₁ g * φ₁ g' ≠ φ₁ g' * φ₁ g
      · exact ⟨φ₁, h1, hc⟩
      · push Not at hc
        exact ⟨_, h2 (killsLoop_meridians_of_commute h T e hT par hpar hd hleaf hχ hc h1), g, g',
          hg⟩
    obtain ⟨θ, rfl⟩ := hεf b φ' fun j ℓ hℓ => huniq hℓ ▸ hp j
    exact ⟨ε b, θ, _, _, hg⟩
  · intro hN
    obtain ⟨φ, g, g', hg⟩ := hN.of_surjective ε (hεs b)
    have hp : ∀ j, KillsLoop (φ.comp (FundamentalGroup.map ε b)) (par j) := fun j x hx => by
      rw [MonoidHom.comp_apply, hεk j 1 one_ne_zero _ (hpar j) b x hx, map_one]
    have hm : ∀ j, KillsLoop ((QuotientGroup.mk' B).comp (φ.comp (FundamentalGroup.map ε b)))
        (T.meridianOf Finset.univ j) :=
      killsLoop_meridians_of_commute h T e hT par hpar hd hleaf hχ (fun _ _ => hGB _ _)
        fun j x hx => by rw [MonoidHom.comp_apply, hp j x hx, map_one]
    obtain ⟨φ₁, h1, h2⟩ := exists_killsLoop_meridians h T e hT par hpar hd hleaf hB _ hp hm
    obtain ⟨φ', hm', g, g', hg⟩ : ∃ φ' : FundamentalGroup (L.complementOf Finset.univ) b →* G,
        (∀ j, KillsLoop φ' (T.meridianOf Finset.univ j)) ∧
        ∃ g g', φ' g * φ' g' ≠ φ' g' * φ' g := by
      by_cases hc : ∃ g g', φ₁ g * φ₁ g' ≠ φ₁ g' * φ₁ g
      · exact ⟨φ₁, h1, hc⟩
      · push Not at hc
        exact ⟨_, h2 fun j => killsLoop_parallel h T e hT hd hχ hc h1 j (hpar j), g, g', hg⟩
    obtain ⟨ψ, rfl⟩ := T.exists_monoidHom_comp_map_inclusionOf (Finset.empty_subset Finset.univ) φ'
      fun j _ _ => hm' j
    obtain ⟨θ, rfl⟩ := exists_monoidHom_comp_map_homeomorph Ψ ψ
    exact ⟨_, θ, _, _, hg⟩

end StatementNotions.NullType

end
