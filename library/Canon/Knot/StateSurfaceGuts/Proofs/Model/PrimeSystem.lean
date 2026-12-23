/-
The prime banded disc system left when the bumps are deleted.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.PrimeErase
import Canon.Knot.StateSurfaceGuts.Proofs.Model.PrimeKeeps
import Canon.Knot.StateSurfaceGuts.Proofs.Model.PrimeLabels

/-!
# The prime system with two sides in every ball

A bridge of the state graph leaves a disc whose lower ball has no other side.  Such discs are
left out one after another.  The remaining discs are labelled by the slots that are left, two of
them having one upper face only when they are related in the clusters of all slots.  When no
bump is left every ball has two sides.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsLabelled.erase`: the labels after a bump is left out.
* `SkeinStructure.Guts.DiscSystem.IsLabelled.exists_hasTwoSides`: all bumps left out.
* `SkeinStructure.Guts.DiscSystem.IsLabelled.exists_primeSystem`: the prime banded system of a
  fully compressed state system.

This file contains auxiliary lemmas only.
-/

open Set Equiv Equiv.Perm Relation

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {S V N : Type*} {m : ℕ}

/-- The ball of a slot is the ball beside its disc. -/
theorem slotBall_eq_sideBall {D : DiscSystem P m} (slot : (Σ i, Fin (D.sides i)) ≃ S)
    (b : Fin m → Bool) (x : S) :
    D.slotBall slot b x = D.sideBall (slot.symm x).1 (b (slot.symm x).1) :=
  connectedComponentIn_side _ _ _

section Erase

variable {D : DiscSystem P (m + 1)} {i : Fin (m + 1)}

/-- Another disc has no side in the ball of a bump. -/
theorem IsBump.side_succAbove_notMem {c : Bool} (hi : D.IsBump i c) (l : Fin m) (b : Bool)
    (z : Metric.closedBall (0 : ℂ) 1) : D.side (i.succAbove l) b z ∉ D.sideBall i c := fun h =>
  Fin.succAbove_ne i l (congrArg Prod.fst (hi _ _ _ h))

variable {slot : (Σ i, Fin (D.sides i)) ≃ S} {down : Fin (m + 1) → Bool} {lo : S → V}
  {next : Perm S} {across : S → S} {up : S → S → Prop}

/-- A class of slots is on the disc of a bump or avoids it. -/
theorem IsLabelled.fst_eq_iff_of_sameBlock (h : IsLabelled D slot down lo next across up)
    (hi : D.IsBump i (down i)) {x y : S} (hxy : SameBlock next across x y) :
    (slot.symm x).1 = i ↔ (slot.symm y).1 = i := by
  have hb := h.lowerBall_eq hxy
  rw [slotBall_eq_sideBall, slotBall_eq_sideBall] at hb
  constructor <;> intro e <;> rw [e] at hb
  exacts [congrArg Prod.fst (hi _ _ _ (hb.symm ▸ side_mem_sideBall _ _ 0)),
    congrArg Prod.fst (hi _ _ _ (hb ▸ side_mem_sideBall _ _ 0))]

variable [T2Space X] (hM : TopManifold.IsTopologicalManifold 3 X)
include hM

/-- The smaller system is prime. -/
theorem IsBump.isPrime_erase {c : Bool} (hi : D.IsBump i c) (hD : D.IsPrime) :
    (D.erase hM hi).IsPrime :=
  ⟨fun _ => hD.two_le_sides _, fun l b z hz z' hz' e => hD.edge_eq _ b z hz z' hz'
    ((hi.face_erase_eq_iff hM (hD.edge_eq i c) (side_mem b hz) (side_mem b hz')
      (hi.side_succAbove_notMem l b z) (hi.side_succAbove_notMem l b z')).1 e)⟩

/-- The smaller system has no monogon. -/
theorem IsBump.hasNoMonogon_erase {c : Bool} (hi : D.IsBump i c) (hN : D.HasNoMonogon) :
    (D.erase hM hi).HasNoMonogon :=
  ⟨fun _ => hN.two_le_sides _, fun l b j _ _ γ δ => hN.not_homotopic (i.succAbove l) b j γ δ⟩

/-- The faces at the slots that are left are those of the larger system. -/
theorem IsBump.slotFace_erase_eq_iff {c : Bool} (hi : D.IsBump i c)
    (hinj : ∀ z ∈ D.edges i, ∀ z' ∈ D.edges i, D.face (D.side i c z) = D.face (D.side i c z') →
      z' ∈ connectedComponentIn (D.edges i) z) {S' : Type*} {e : S' → S}
    (slot' : (Σ l, Fin ((D.erase hM hi).sides l)) ≃ S')
    (hslot : ∀ l j, e (slot' ⟨l, j⟩) = slot ⟨i.succAbove l, j⟩) {b b' : Fin (m + 1) → Bool}
    {x y : S'} :
    (D.erase hM hi).slotFace slot' (fun l => b (i.succAbove l)) x =
        (D.erase hM hi).slotFace slot' (fun l => b' (i.succAbove l)) y ↔
      D.slotFace slot b (e x) = D.slotFace slot b' (e y) := by
  obtain ⟨⟨l, j⟩, rfl⟩ := slot'.surjective x
  obtain ⟨⟨l', j'⟩, rfl⟩ := slot'.surjective y
  rw [hslot, hslot, IsLabelled.slotFace_slot, IsLabelled.slotFace_slot,
    show D.slotFace slot b (slot ⟨i.succAbove l, j⟩) = D.edgeFace _ (b _) j from
      IsLabelled.slotFace_slot b _ j,
    show D.slotFace slot b' (slot ⟨i.succAbove l', j'⟩) = D.edgeFace _ (b' _) j' from
      IsLabelled.slotFace_slot b' _ j']
  exact hi.face_erase_eq_iff hM hinj
    (side_mem _ (edgePoint_mem_edges D (i.succAbove l) j))
    (side_mem _ (edgePoint_mem_edges D (i.succAbove l') j'))
    (hi.side_succAbove_notMem l _ _) (hi.side_succAbove_notMem l' _ _)

/-- **The labels after a bump is left out.** -/
theorem IsLabelled.erase (h : IsLabelled D slot down lo next across up)
    (hinj : ∀ z ∈ D.edges i, ∀ z' ∈ D.edges i,
      D.face (D.side i (down i) z) = D.face (D.side i (down i) z') →
        z' ∈ connectedComponentIn (D.edges i) z)
    (hi : D.IsBump i (down i)) {S' : Type*} {e : S' → S} (he : Function.Injective e)
    (slot' : (Σ l, Fin ((D.erase hM hi).sides l)) ≃ S')
    (hslot : ∀ l j, e (slot' ⟨l, j⟩) = slot ⟨i.succAbove l, j⟩) {next' : Perm S'}
    (hnext : ∀ x, e (next' x) = next (e x)) {across' : S' → S'}
    (hacross : ∀ x, e (across' x) = across (e x)) {up' : S' → S' → Prop}
    (hup : ∀ x y, EqvGen up (e x) (e y) → EqvGen up' x y) :
    IsLabelled (D.erase hM hi) slot' (fun l => down (i.succAbove l)) (fun x => lo (e x)) next'
      across' up' := by
  have hne : ∀ x, (slot.symm (e x)).1 ≠ i := fun x => by
    obtain ⟨⟨l, j⟩, rfl⟩ := slot'.surjective x
    rw [hslot, symm_apply_apply]
    exact Fin.succAbove_ne i l
  have hmem : ∀ u, (slot.symm u).1 ≠ i → ∃ x, e x = u := fun u hu => by
    obtain ⟨⟨k, j⟩, rfl⟩ := slot.surjective u
    rw [symm_apply_apply] at hu
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l, rfl⟩
    exacts [absurd rfl hu, ⟨_, hslot l j⟩]
  have hblock : ∀ x y, SameBlock next' across' x y ↔ SameBlock next across (e x) (e y) := by
    refine fun x y => ⟨fun hxy => ?_, fun hxy => ?_⟩
    · induction hxy with
      | rel u v huv =>
        refine .rel _ _ (huv.imp ?_ ?_) <;> rintro rfl
        exacts [hnext u, hacross u]
      | refl u => exact .refl _
      | symm _ _ _ ih => exact ih.symm _ _
      | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans _ _ _ i₂
    · generalize hu : e x = u at hxy
      generalize hv : e y = v at hxy
      induction hxy generalizing x y with
      | rel u v huv =>
        subst hu hv
        exact .rel _ _ (huv.imp (fun q => he (q.trans (hnext x).symm))
          fun q => he (q.trans (hacross x).symm))
      | refl u => exact he (hu.trans hv.symm) ▸ .refl x
      | symm _ _ _ ih => exact (ih y x hv hu).symm _ _
      | trans u w v huw _ i₁ i₂ =>
        obtain ⟨z, rfl⟩ := hmem w fun q => hne x (hu ▸ (h.fst_eq_iff_of_sameBlock hi huw).2 q)
        exact (i₁ x z hu rfl).trans _ _ _ (i₂ z y rfl hv)
  have hface : ∀ (b b' : Fin (m + 1) → Bool) (x y : S'),
      (D.erase hM hi).slotFace slot' (fun l => b (i.succAbove l)) x =
          (D.erase hM hi).slotFace slot' (fun l => b' (i.succAbove l)) y ↔
        D.slotFace slot b (e x) = D.slotFace slot b' (e y) := fun b b' x y =>
    hi.slotFace_erase_eq_iff hM hinj slot' hslot
  refine ⟨fun l => ?_, fun x => by rw [hnext]; exact h.lo_next_ne _,
    fun x => by rw [hacross, hnext]; exact h.lo_across _,
    fun x => by rw [hnext, hacross]; exact h.lo_next_across _,
    fun x y => ?_, fun x y q => ?_, fun x y q => ?_⟩
  · refine (h.next_slot (i.succAbove l)).imp (fun hn j => he ?_) fun hn j => he ?_ <;>
      rw [hnext, hslot, hslot] <;> exact hn j
  · rw [hface down down, h.lowerFace_eq_iff, hblock]
  · exact hup x y (h.upperFace_eq _ _ ((hface (fun k => !down k) (fun k => !down k) x y).1 q))
  · exact h.slotFace_ne _ _ ((hface down (fun k => !down k) x y).1 q)

end Erase

variable [T2Space X] (hM : TopManifold.IsTopologicalManifold 3 X)
include hM

/-- **All bumps left out.**  A prime system labelled by some of the slots, with one upper ball
apart from the lower balls, loses its bumps one after another until every ball has two sides.
What lies above stays above. -/
theorem IsLabelled.exists_hasTwoSides {lo : S → V} {σ : Perm S} {τ : S → S}
    {R : S → S → Prop} (hR : Equivalence R) (Q : Set X → Prop) :
    ∀ (m : ℕ) (D : DiscSystem P m) (keep : S → Prop)
      (slot : (Σ i, Fin (D.sides i)) ≃ {x // keep x}) (down : Fin m → Bool)
      (hσ : ∀ x, keep (σ x) ↔ keep x) (hτ : ∀ x, keep x → keep (τ x)),
      IsLabelled D slot down (fun x => lo x) (σ.subtypePerm hσ) (fun x => ⟨τ x, hτ x x.2⟩)
        (fun x y => R x y) →
      D.IsPrime → D.HasNoMonogon →
      (∀ i i', D.sideBall i (down i) ≠ D.sideBall i' (!down i')) →
      (∀ i i', D.sideBall i (!down i) = D.sideBall i' (!down i')) →
      (∀ i, Q (D.sideBall i (down i))) →
      ∃ (m' : ℕ) (D' : DiscSystem P m') (keep' : S → Prop)
        (slot' : (Σ i, Fin (D'.sides i)) ≃ {x // keep' x}) (down' : Fin m' → Bool)
        (hσ' : ∀ x, keep' (σ x) ↔ keep' x) (hτ' : ∀ x, keep' x → keep' (τ x)),
        IsLabelled D' slot' down' (fun x => lo x) (σ.subtypePerm hσ') (fun x => ⟨τ x, hτ' x x.2⟩)
          (fun x y => R x y) ∧
        D'.IsPrime ∧ D'.HasNoMonogon ∧ D'.HasTwoSides ∧ (∀ i, Q (D'.sideBall i (down' i))) ∧
        (∀ i i', D'.sideBall i (down' i) ≠ D'.sideBall i' (!down' i')) ∧
        (∀ i i', D'.sideBall i (!down' i) = D'.sideBall i' (!down' i')) ∧
        ∀ {C : Type} (Z : Set X) (col : S → C) (hue : X → C), IsPared P →
          D.KeepsAbove slot down Z (fun x => col x) hue →
          D'.KeepsAbove slot' down' Z (fun x => col x) hue := by
  intro m
  induction m with
  | zero =>
    exact fun D keep slot down hσ hτ h hD hN hsep hone hQ =>
      ⟨0, D, keep, slot, down, hσ, hτ, h, hD, hN, fun i => i.elim0, hQ, hsep, hone,
        fun _ _ _ _ hK => hK⟩
  | succ m ih =>
    intro D keep slot down hσ hτ h hD hN hsep hone hQ
    by_cases hb : ∃ i, D.IsBump i (down i)
    · obtain ⟨i, hi⟩ := hb
      let keep' : S → Prop := fun x => ∃ hx : keep x, (slot.symm ⟨x, hx⟩).1 ≠ i
      let f : (Σ l, Fin ((D.erase hM hi).sides l)) → {x // keep' x} := fun p =>
        ⟨slot ⟨i.succAbove p.1, p.2⟩, (slot _).2, by
          rw [Subtype.coe_eta, symm_apply_apply]; exact Fin.succAbove_ne i p.1⟩
      have hf : Function.Bijective f := by
        refine ⟨fun p q hpq => ?_, fun ⟨x, hx, hxi⟩ => ?_⟩
        · have := slot.injective (Subtype.ext (congrArg (fun v : {x // keep' x} => (v : S)) hpq))
          obtain ⟨l, j⟩ := p
          obtain ⟨l', j'⟩ := q
          obtain rfl : l = l' := Fin.succAbove_right_injective (congrArg Sigma.fst this)
          exact congrArg (Sigma.mk l) (eq_of_heq (Sigma.mk.inj_iff.1 this).2)
        · obtain ⟨⟨k, j⟩, hk⟩ := slot.surjective ⟨x, hx⟩
          rw [← hk, symm_apply_apply] at hxi
          rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l, rfl⟩
          exacts [absurd rfl hxi,
            ⟨⟨l, j⟩, Subtype.ext (congrArg (fun v : {x // keep x} => (v : S)) hk)⟩]
      have hσ' : ∀ x, keep' (σ x) ↔ keep' x := fun x => by
        refine ⟨fun ⟨hx, hxi⟩ => ⟨(hσ x).1 hx, fun q => hxi ?_⟩,
          fun ⟨hx, hxi⟩ => ⟨(hσ x).2 hx, fun q => hxi ?_⟩⟩
        · exact (h.fst_slot_symm_next ⟨x, (hσ x).1 hx⟩).trans q
        · exact (h.fst_slot_symm_next ⟨x, hx⟩).symm.trans q
      have hτ' : ∀ x, keep' x → keep' (τ x) := fun x ⟨hx, hxi⟩ =>
        ⟨hτ x hx, fun q => hxi ((h.fst_eq_iff_of_sameBlock hi
          (.rel ⟨x, hx⟩ ⟨τ x, hτ x hx⟩ (Or.inr rfl))).2 q)⟩
      suffices key : _ ∧ _ ∧ _ ∧ _ by
        obtain ⟨m', D', keep'', slot', down', hσ'', hτ'', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
          ih (D.erase hM hi) keep' (Equiv.ofBijective f hf) (fun l => down (i.succAbove l)) hσ'
            hτ' key.1 (hi.isPrime_erase hM hD) (hi.hasNoMonogon_erase hM hN) key.2.1 key.2.2.1
            key.2.2.2
        exact ⟨m', D', keep'', slot', down', hσ'', hτ'', h1, h2, h3, h4, h5, h6, h7,
          fun Z col hue hX hK => h8 Z col hue hX (hi.keepsAbove_erase hX hM hD hsep
            (e := fun x : {x // keep' x} => (⟨x.1, x.2.1⟩ : {x // keep x}))
            (Equiv.ofBijective f hf) (fun _ _ => rfl) hK)⟩
      refine ⟨?_, fun l l' => ?_, fun l l' => ?_, fun l => ?_⟩
      · exact h.erase hM (hD.edge_eq i (down i)) hi
          (e := fun x : {x // keep' x} => (⟨x.1, x.2.1⟩ : {x // keep x}))
          (fun x y q => Subtype.ext (congrArg (fun v : {x // keep x} => (v : S)) q))
          (Equiv.ofBijective f hf) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
          fun x y q => .rel _ _ (by
            have key : ∀ u v, EqvGen (fun x y : {x // keep x} => R x y) u v → R u v :=
              fun u v q => Setoid.eqvGen_le (s := ⟨fun x y : {x // keep x} => R x y,
                fun _ => hR.refl _, hR.symm, hR.trans⟩) (fun _ _ q => q) q
            exact key _ _ q)
      · rw [hi.sideBall_erase_of_notMem hM (hsep (i.succAbove l) i)]
        intro q
        refine hsep (i.succAbove l) (i.succAbove l') (connectedComponentIn_eq ?_)
        show D.side (i.succAbove l') (!down (i.succAbove l')) 0 ∈
          D.sideBall (i.succAbove l) (down (i.succAbove l))
        rw [q]
        exact side_mem_sideBall (D := D.erase hM hi) l' _ 0
      · exact hi.sideBall_erase_eq_of_eq hM (hone _ _)
      · rw [hi.sideBall_erase_of_notMem hM (hsep (i.succAbove l) i)]
        exact hQ _
    · refine ⟨m + 1, D, keep, slot, down, hσ, hτ, h, hD, hN, fun i b => ?_, hQ, hsep, hone,
        fun _ _ _ _ hK => hK⟩
      have hnb : ¬D.IsBump i (down i) := fun hall => hb ⟨i, hall⟩
      simp only [IsBump, not_forall] at hnb
      obtain ⟨l, b', z₀, hz₀, hne⟩ := hnb
      have hl : ∀ z', D.side l b' z' ∈ D.sideBall i (down i) := fun z' => by
        rw [show D.sideBall i (down i) = connectedComponentIn D.cut (D.side l b' z₀) from
          connectedComponentIn_eq hz₀, connectedComponentIn_side]
        exact side_mem_sideBall l b' z'
      by_cases hbd : b = down i
      · subst hbd
        exact ⟨l, b', hne, fun z z' => by rw [connectedComponentIn_side]; exact hl z'⟩
      obtain rfl : b = !down i := by revert hbd; cases b <;> cases down i <;> simp
      have hli : l ≠ i := by
        rintro rfl
        have hb' : b' = !down l := by
          revert hne; cases b' <;> cases down l <;> simp
        subst hb'
        exact hsep l l (connectedComponentIn_eq (hl 0))
      refine ⟨l, !down l, fun q => hli (congrArg Prod.fst q), fun z z' => ?_⟩
      rw [connectedComponentIn_side, hone i l]
      exact side_mem_sideBall l _ z'

namespace IsLabelled

variable {D : DiscSystem P m} {slot : (Σ i, Fin (D.sides i)) ≃ S} {down : Fin m → Bool}
  {lo : S → V} {σ₀ σ τ : Perm S} {node parent : S → N} {circ : N → V} {nodeSide : N → Bool}
  {up : S → S → Prop}

/-- **The prime banded system of a fully compressed state system.**  From a system labelled by
all slots, compressed as far as possible on the lower sides, with one upper ball apart from the
lower ones, comes a prime system without monogons and with two sides in every ball, labelled by
some of the slots inside the clusters of all.  A property of all lower balls is kept, and so is
what lies above. -/
theorem exists_primeSystem [Finite S] (h : IsLabelled D slot down lo σ τ up)
    (hN : D.HasNoMonogon) (hlow : ∀ i, Function.Injective (D.edgeFace i (down i)))
    (hS : IsPrimed σ₀ σ τ lo) (hU : IsUpperNodes σ₀ τ lo node parent circ nodeSide)
    (hτ : ∀ x, τ (τ x) = x)
    (hup : ∀ x y, up x y →
      (SimpleGraph.fromRel fun u v => ∃ a, u = node a ∧ v = parent a).Reachable (node x) (node y))
    (hsep : ∀ i i', D.sideBall i (down i) ≠ D.sideBall i' (!down i'))
    (hone : ∀ i i', D.sideBall i (!down i) = D.sideBall i' (!down i'))
    {Q : Set X → Prop} (hQ : ∀ i, Q (D.sideBall i (down i))) :
    ∃ (K : Clusters S (Quotient (SameCycle.setoid σ)) (Quotient (pieces σ τ)) V N)
      (m' : ℕ) (D' : DiscSystem P m') (keep : S → Prop)
      (slot' : (Σ i, Fin (D'.sides i)) ≃ {x // keep x}) (down' : Fin m' → Bool)
      (hsucc : ∀ x, keep (K.succ x) ↔ keep x) (hacross : ∀ x, keep x → keep (τ x)),
      D'.IsPrime ∧ D'.HasNoMonogon ∧ D'.HasTwoSides ∧
      IsLabelled D' slot' down' (fun x => K.lo x) (K.succ.subtypePerm hsucc)
        (fun x => ⟨τ x, hacross x x.2⟩) (fun x y => K.UpRel x y) ∧
      K.IsBanded τ ∧
      (∀ x y : {x // keep x}, SameBlock (K.succ.subtypePerm hsucc)
        (fun x => ⟨τ x, hacross x x.2⟩) x y → K.block x = K.block y) ∧
      (∀ x y : {x // keep x}, K.disc x = K.disc y ↔ (slot'.symm x).1 = (slot'.symm y).1) ∧
      (∀ i, Q (D'.sideBall i (down' i))) ∧
      (∀ i i', D'.sideBall i (down' i) ≠ D'.sideBall i' (!down' i')) ∧
      (∀ i i', D'.sideBall i (!down' i) = D'.sideBall i' (!down' i')) ∧
      ∀ {C : Type} (Z : Set X) (col : S → C) (hue : X → C), IsPared P →
        D.KeepsAbove slot down Z col hue →
        D'.KeepsAbove slot' down' Z (fun x => col x) hue := by
  have hinj : ∀ a b, σ.SameCycle a b → lo a = lo b → a = b := fun a b => h.eq_of_sameCycle hlow
  set K := hS.clusters hU hinj
  let slot₁ : (Σ i, Fin (D.sides i)) ≃ {x : S // True} :=
    slot.trans (Equiv.subtypeUnivEquiv fun _ => trivial).symm
  have h₁ : IsLabelled D slot₁ down (fun x => lo x) (σ.subtypePerm fun _ => Iff.rfl)
      (fun x => ⟨τ x, trivial⟩) (fun x y => K.UpRel x y) := by
    have hblock : ∀ x y : {x : S // True},
        SameBlock (σ.subtypePerm fun _ => Iff.rfl) (fun x => ⟨τ x, trivial⟩) x y ↔
          SameBlock σ τ x y := by
      refine fun x y => ⟨fun q => ?_, fun q => ?_⟩
      · induction q with
        | rel u v huv => exact .rel _ _ (huv.imp (congrArg Subtype.val) (congrArg Subtype.val))
        | refl u => exact .refl _
        | symm _ _ _ ih => exact ih.symm _ _
        | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans _ _ _ i₂
      · suffices key : ∀ u v, SameBlock σ τ u v → SameBlock (σ.subtypePerm fun _ => Iff.rfl)
            (fun x => ⟨τ x, trivial⟩) (⟨u, trivial⟩ : {x : S // True}) ⟨v, trivial⟩ from
          key _ _ q
        intro u v huv
        induction huv with
        | rel u v huv => exact .rel _ _ (huv.imp Subtype.ext Subtype.ext)
        | refl u => exact .refl _
        | symm _ _ _ ih => exact ih.symm _ _
        | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans _ _ _ i₂
    refine ⟨fun i => (h.next_slot i).imp (fun q j => Subtype.ext (q j))
      fun q j => Subtype.ext (q j), fun x => h.lo_next_ne x.1, fun x => h.lo_across x.1,
      fun x => h.lo_next_across x.1, fun x y => ?_, fun x y q => ?_, fun x y => ?_⟩
    · rw [hblock]
      exact h.lowerFace_eq_iff x.1 y.1
    · exact .rel _ _ (hS.upRel_of_eqvGen hU hinj hup (h.upperFace_eq x.1 y.1 q))
    · exact h.slotFace_ne x.1 y.1
  obtain ⟨m', D', keep, slot', down', hσ', hτ', hL', hP', hN', h2, hQ', hsep', hone', hkeep⟩ :=
    exists_hasTwoSides hM (lo := lo) (σ := σ) (τ := τ) (R := K.UpRel)
      ⟨fun _ => .refl _, SimpleGraph.Reachable.symm, SimpleGraph.Reachable.trans⟩ Q m D
      (fun _ => True) slot₁ down (fun _ => Iff.rfl) (fun _ _ => trivial) h₁
      (h.isPrime hN hlow hS hU hup) hN hsep hone hQ
  refine ⟨K, m', D', keep, slot', down', hσ', hτ', hP', hN', h2, hL', hS.isBanded hU hinj hτ,
    fun x y q => sameBlock_clusters hS hU hinj ?_, fun x y => ?_, hQ', hsep', hone',
    fun Z col hue hX hK => hkeep Z col hue hX ⟨hK.mem, hK.joined, ?_⟩⟩
  · induction q with
    | rel u v huv => exact .rel _ _ (huv.imp (congrArg Subtype.val) (congrArg Subtype.val))
    | refl u => exact .refl _
    | symm _ _ _ ih => exact ih.symm _ _
    | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans _ _ _ i₂
  · rw [← hL'.sameCycle_iff, sameCycle_subtypePerm]
    exact Quotient.eq
  · obtain ⟨Φ, hΦ, hZ⟩ := hK.colour
    exact ⟨Φ, fun x => hΦ x, hZ⟩

end IsLabelled

end SkeinStructure.Guts.DiscSystem

end
