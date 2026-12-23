/-
The split union of two closed braids is the closure of the two braids side by side.
-/
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.Braid.Word.InclusionPure
import Canon.Other.Proofs.Lemmas.Braid.Word.ShiftPerm
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.Diagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BraidSlices
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanBraid.Edges

/-!
# Split unions of closed braids

Two closed-up words side by side have the disjoint union of their diagrams as diagram. So a split
union of the closures of two braids is a closure of the two braids side by side, and the positions
of either braid lie on the components that come from its closure.

## Main results

* `Canon.BraidWord.isIso_closureDiagram_shiftWord_append`
* `Canon.SpatialFramedLink.IsSplitUnion.exists_isLabelledClosure`
-/

noncomputable section

namespace Canon

namespace BraidWord

open BraidGroup SlicedTangle

variable {n m : ℕ}

/-- The closed word beside another closed word. -/
theorem isIso_closureDiagram_shiftWord_append (v : BraidWord n) (w : BraidWord m) :
    (v.closureDiagram.disjointUnion w.closureDiagram).IsIso
      (shiftWord 0 (by omega) v ++ shiftWord n le_rfl w : BraidWord (n + m)).closureDiagram := by
  set W : BraidWord (n + m) := shiftWord 0 (by omega) v ++ shiftWord n le_rfl w with hW
  have hlen : v.length + w.length = W.length := by simp [hW, shiftWord]
  let ι₁ : Fin v.length → Fin W.length := fun c => finCongr hlen (Fin.castAdd _ c)
  let ι₂ : Fin w.length → Fin W.length := fun c => finCongr hlen (Fin.natAdd _ c)
  let P₁ : Fin n → Fin (n + m) := Fin.castAdd m
  let P₂ : Fin m → Fin (n + m) := Fin.natAdd n
  have get₁ : ∀ c, W.get (ι₁ c) = (⟨0 + (v.get c).1, by omega⟩, (v.get c).2) := fun c => by
    simp [hW, shiftWord, ι₁]
  have get₂ : ∀ c, W.get (ι₂ c) = (⟨n + (w.get c).1, by omega⟩, (w.get c).2) := fun c => by
    simp [hW, shiftWord, ι₂]
  have cover : ∀ j, (∃ c, ι₁ c = j) ∨ ∃ c, ι₂ c = j := fun j => by
    obtain ⟨j, rfl⟩ := (finCongr hlen).surjective j
    refine Fin.addCases (fun c => .inl ⟨c, rfl⟩) (fun c => .inr ⟨c, rfl⟩) j
  have lt₁ : ∀ c d, ι₁ c < ι₁ d ↔ c < d := fun c d => Iff.rfl
  have lt₂ : ∀ c d, ι₂ c < ι₂ d ↔ c < d := fun c d => Nat.add_lt_add_iff_left
  have touch₁ : ∀ c p, W.Touches (ι₁ c) (P₁ p) ↔ v.Touches c p := fun c p => by
    unfold Touches
    rw [get₁]
    simp [P₁, left, right, Fin.ext_iff]
  have untouch₂ : ∀ c p, ¬ W.Touches (ι₂ c) (P₁ p) := fun c p => by
    unfold Touches
    rw [get₂]
    simp [P₁, left, right, Fin.ext_iff]
    omega
  have touch₂ : ∀ c j, W.Touches (ι₂ c) (P₂ j) ↔ w.Touches c j := fun c j => by
    unfold Touches
    rw [get₂]
    simp [P₂, left, right, Fin.ext_iff, add_assoc]
  have untouch₁ : ∀ c j, ¬ W.Touches (ι₁ c) (P₂ j) := fun c j => by
    unfold Touches
    rw [get₁]
    simp [P₂, left, right, Fin.ext_iff]
    omega
  have next₁ : ∀ c p, v.Touches c p → W.nextCrossing (P₁ p) (ι₁ c) = ι₁ (v.nextCrossing p c) :=
    fun c p hc => by
    refine nextCrossing_eq ((touch₁ c p).2 hc) ((touch₁ _ p).2 (v.touches_nextCrossing hc)) ?_
    rcases nextCrossing_spec hc with ⟨h, hb⟩ | ⟨ha, hb⟩
    · refine .inl ⟨(lt₁ _ _).2 h, fun j h₁ h₂ hj => ?_⟩
      rcases cover j with ⟨j, rfl⟩ | ⟨j, rfl⟩
      exacts [hb j ((lt₁ _ _).1 h₁) ((lt₁ _ _).1 h₂) ((touch₁ j p).1 hj), untouch₂ _ _ hj]
    · refine .inr ⟨fun j h₁ hj => ?_, fun j h₂ hj => ?_⟩ <;>
        rcases cover j with ⟨j, rfl⟩ | ⟨j, rfl⟩
      exacts [ha j ((lt₁ _ _).1 h₁) ((touch₁ j p).1 hj), untouch₂ _ _ hj,
        hb j ((lt₁ _ _).1 h₂) ((touch₁ j p).1 hj), untouch₂ _ _ hj]
  have next₂ : ∀ c p, w.Touches c p → W.nextCrossing (P₂ p) (ι₂ c) = ι₂ (w.nextCrossing p c) :=
    fun c p hc => by
    refine nextCrossing_eq ((touch₂ c p).2 hc) ((touch₂ _ p).2 (w.touches_nextCrossing hc)) ?_
    rcases nextCrossing_spec hc with ⟨h, hb⟩ | ⟨ha, hb⟩
    · refine .inl ⟨(lt₂ _ _).2 h, fun j h₁ h₂ hj => ?_⟩
      rcases cover j with ⟨j, rfl⟩ | ⟨j, rfl⟩
      exacts [untouch₁ _ _ hj, hb j ((lt₂ _ _).1 h₁) ((lt₂ _ _).1 h₂) ((touch₂ j p).1 hj)]
    · refine .inr ⟨fun j h₁ hj => ?_, fun j h₂ hj => ?_⟩ <;>
        rcases cover j with ⟨j, rfl⟩ | ⟨j, rfl⟩
      exacts [untouch₁ _ _ hj, ha j ((lt₂ _ _).1 h₁) ((touch₂ j p).1 hj), untouch₁ _ _ hj,
        hb j ((lt₂ _ _).1 h₂) ((touch₂ j p).1 hj)]
  let E : Fin (v.closureDiagram.numCrossings + w.closureDiagram.numCrossings) ≃ Fin W.length :=
    finCongr hlen
  have hE₁ : ∀ c, E (Fin.castAdd _ c) = ι₁ c := fun c => rfl
  have hE₂ : ∀ c, E (Fin.natAdd _ c) = ι₂ c := fun c => rfl
  refine ⟨?_, E, fun c => ?_, fun x => ?_⟩
  · -- the free positions are those of the two words
    show (Finset.univ.filter fun p => ∀ c, ¬ v.Touches c p).card +
        (Finset.univ.filter fun p => ∀ c, ¬ w.Touches c p).card =
      (Finset.univ.filter fun p => ∀ c, ¬ W.Touches c p).card
    have h₁ : ∀ p, (∀ c, ¬ W.Touches c (P₁ p)) ↔ ∀ c, ¬ v.Touches c p := fun p =>
      ⟨fun h c hc => h _ ((touch₁ c p).2 hc), fun h c hc => by
        rcases cover c with ⟨c, rfl⟩ | ⟨c, rfl⟩
        exacts [h c ((touch₁ c p).1 hc), untouch₂ _ _ hc]⟩
    have h₂ : ∀ p, (∀ c, ¬ W.Touches c (P₂ p)) ↔ ∀ c, ¬ w.Touches c p := fun p =>
      ⟨fun h c hc => h _ ((touch₂ c p).2 hc), fun h c hc => by
        rcases cover c with ⟨c, rfl⟩ | ⟨c, rfl⟩
        exacts [untouch₁ _ _ hc, h c ((touch₂ c p).1 hc)]⟩
    simp only [Finset.card_filter, Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun p _ => if_congr ?_ rfl rfl
    exacts [(h₁ p).symm, (h₂ p).symm]
  · show (W.get (E c)).2 =
      Sum.elim v.closureDiagram.isPositive w.closureDiagram.isPositive (finSumFinEquiv.symm c)
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · rw [hE₁, finSumFinEquiv_symm_apply_castAdd]
      exact congrArg Prod.snd (get₁ c)
    · rw [hE₂, finSumFinEquiv_symm_apply_natAdd]
      exact congrArg Prod.snd (get₂ c)
  · obtain ⟨y, rfl⟩ := (v.closureDiagram.sumSlots w.closureDiagram.toUnorientedDiagram).surjective x
    set σ := v.closureDiagram.sumSlots w.closureDiagram.toUnorientedDiagram
    rw [show (v.closureDiagram.disjointUnion w.closureDiagram).edge (σ y) =
      σ (v.closureDiagram.edge.sumCongr w.closureDiagram.edge y) from
        congrArg (fun z => σ (v.closureDiagram.edge.sumCongr w.closureDiagram.edge z))
          (σ.symm_apply_apply y)]
    rcases y with y | y
    · have h := edge_map_of_next (w' := W) (e := ι₁) (P := P₁) (Fin.castAdd_injective _ _)
        (fun c => by rw [get₁]; exact Fin.ext (by simp [P₁, right]))
        (fun c => by rw [get₁]; exact Fin.ext (by simp [P₁, left]))
        (fun c => congrArg Prod.snd (get₁ c)) next₁ y
      have k : ∀ z, Prod.map E id (σ (Sum.inl z)) = Prod.map ι₁ id z := fun z =>
        Prod.ext (hE₁ _) rfl
      show Prod.map E id (σ (Sum.inl _)) = W.closureDiagram.edge (Prod.map E id (σ (Sum.inl y)))
      exact (k _).trans (h.trans (congrArg _ (k y)).symm)
    · have h := edge_map_of_next (w' := W) (e := ι₂) (P := P₂) (Fin.natAdd_injective _ _)
        (fun c => by rw [get₂]; exact Fin.ext (by simp [P₂, right, add_assoc]))
        (fun c => by rw [get₂]; exact Fin.ext (by simp [P₂, left]))
        (fun c => congrArg Prod.snd (get₂ c)) next₂ y
      have k : ∀ z, Prod.map E id (σ (Sum.inr z)) = Prod.map ι₂ id z := fun z =>
        Prod.ext (hE₂ _) rfl
      show Prod.map E id (σ (Sum.inr _)) = W.closureDiagram.edge (Prod.map E id (σ (Sum.inr y)))
      exact (k _).trans (h.trans (congrArg _ (k y)).symm)

end BraidWord

namespace BraidGroup

variable {n m : ℕ} (β : BraidGroup n) (γ : BraidGroup m)

/-- The permutation of two braids side by side moves either block as its braid. -/
theorem toPerm_inclusion_mul_shift :
    (∀ p, toPerm (inclusion (Nat.le_add_right n m) β * shift n le_rfl γ) (Fin.castAdd m p) =
        Fin.castAdd m (toPerm β p)) ∧
      ∀ q, toPerm (inclusion (Nat.le_add_right n m) β * shift n le_rfl γ) (Fin.natAdd n q) =
        Fin.natAdd n (toPerm γ q) := by
  have hi := toPerm_inclusion_apply (Nat.le_add_right n m) β
  have he : shiftPlace n (le_refl (n + m)) = Fin.natAddEmb n := by
    ext q
    rfl
  constructor
  · intro p
    rw [map_mul, Equiv.Perm.mul_apply, toPerm_shift, he,
      Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (by
        rintro ⟨q, hq⟩
        have := congrArg Fin.val hq
        simp at this
        omega)]
    exact hi.1 p
  · intro q
    rw [map_mul, Equiv.Perm.mul_apply, toPerm_shift, he]
    have h := Equiv.Perm.viaEmbedding_apply (toPerm γ) (Fin.natAddEmb n) q
    rw [show (Fin.natAddEmb n) q = Fin.natAdd n q from rfl] at h
    rw [h]
    exact hi.2 _ (by simp)

end BraidGroup

namespace SpatialFramedLink

open BraidGroup

/-- A split union of two closed braids closes the two braids side by side, and the positions of
either one lie on the components of its closure. -/
theorem IsSplitUnion.exists_isLabelledClosure {A B L : SpatialFramedLink}
    (h : A.IsSplitUnion B L) {n m : ℕ} {β : BraidGroup n} {γ : BraidGroup m}
    {f : Fin n → Fin A.numComponents} {g : Fin m → Fin B.numComponents}
    (hA : β.IsLabelledClosure A f) (hB : γ.IsLabelledClosure B g) :
    ∃ (f' : Fin (n + m) → Fin L.numComponents)
      (e : Fin L.numComponents ≃ Fin A.numComponents ⊕ Fin B.numComponents),
      (inclusion (Nat.le_add_right n m) β * shift n le_rfl γ).IsLabelledClosure L f' ∧
        (∀ p, e (f' (Fin.castAdd m p)) = .inl (f p)) ∧
        ∀ q, e (f' (Fin.natAdd n q)) = .inr (g q) := by
  obtain ⟨v, hv, hvD⟩ := hA.isFramedClosure
  obtain ⟨w, hw, hwD⟩ := hB.isFramedClosure
  obtain ⟨f', hf'⟩ := isFramedClosure_iff_exists_isLabelledClosure.1
    (show (inclusion (Nat.le_add_right n m) β * shift n le_rfl γ).IsFramedClosure L from
      ⟨SlicedTangle.shiftWord 0 (by omega) v ++ SlicedTangle.shiftWord n le_rfl w, by
          rw [ofWord_append, SlicedTangle.ofWord_shiftWord n, hw, ← hv]
          exact congrArg (· * _)
            (ofWord_map_inclusion (Nat.le_add_right n m) v (fun i => ⟨0 + i, by omega⟩)
              fun i => Nat.zero_add _),
        (h.representsFramed_disjointUnion hvD hwD).of_isIso
          (BraidWord.isIso_closureDiagram_shiftWord_append v w)⟩)
  set δ := inclusion (Nat.le_add_right n m) β * shift n le_rfl γ with hδ
  obtain ⟨h₁, h₂⟩ := toPerm_inclusion_mul_shift β γ
  let lab : Fin (n + m) → Fin A.numComponents ⊕ Fin B.numComponents :=
    Fin.append (Sum.inl ∘ f) (Sum.inr ∘ g)
  have hlab₁ : ∀ p, lab (Fin.castAdd m p) = .inl (f p) := fun p => Fin.append_left _ _ p
  have hlab₂ : ∀ q, lab (Fin.natAdd n q) = .inr (g q) := fun q => Fin.append_right _ _ q
  have hz₁ : ∀ (i : ℕ) p, (toPerm δ ^ i) (Fin.castAdd m p) = Fin.castAdd m ((toPerm β ^ i) p) := by
    intro i p
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, h₁]
  have hz₂ : ∀ (i : ℕ) q, (toPerm δ ^ i) (Fin.natAdd n q) = Fin.natAdd n ((toPerm γ ^ i) q) := by
    intro i q
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, h₂]
  have key : ∀ p q, lab p = lab q ↔ f' p = f' q := by
    intro p q
    rw [hf'.apply_eq_iff]
    constructor
    · intro e
      induction p using Fin.addCases with
      | left p =>
        induction q using Fin.addCases with
        | left q =>
          rw [hlab₁, hlab₁, Sum.inl.injEq, hA.apply_eq_iff] at e
          obtain ⟨i, -, hi⟩ := e.exists_pow_eq'
          exact ⟨i, by rw [zpow_natCast, hz₁, hi]⟩
        | right q => simp [hlab₁, hlab₂] at e
      | right p =>
        induction q using Fin.addCases with
        | left q => simp [hlab₁, hlab₂] at e
        | right q =>
          rw [hlab₂, hlab₂, Sum.inr.injEq, hB.apply_eq_iff] at e
          obtain ⟨i, -, hi⟩ := e.exists_pow_eq'
          exact ⟨i, by rw [zpow_natCast, hz₂, hi]⟩
    · intro e
      obtain ⟨i, -, rfl⟩ := e.exists_pow_eq'
      induction p using Fin.addCases with
      | left p =>
        rw [hz₁, hlab₁, hlab₁, Sum.inl.injEq, hA.apply_eq_iff]
        exact ⟨i, by simp⟩
      | right p =>
        rw [hz₂, hlab₂, hlab₂, Sum.inr.injEq, hB.apply_eq_iff]
        exact ⟨i, by simp⟩
  have hlabs : Function.Surjective lab := by
    rintro (a | b)
    · obtain ⟨p, rfl⟩ := hA.surjective a
      exact ⟨_, hlab₁ p⟩
    · obtain ⟨q, rfl⟩ := hB.surjective b
      exact ⟨_, hlab₂ q⟩
  let ψ : Fin L.numComponents → Fin A.numComponents ⊕ Fin B.numComponents :=
    fun j => lab (Function.surjInv hf'.surjective j)
  have hψ : ∀ p, ψ (f' p) = lab p := fun p =>
    (key _ _).2 (Function.surjInv_eq hf'.surjective _)
  have hψb : Function.Bijective ψ := by
    refine ⟨fun i j hij => ?_, fun x => let ⟨p, hp⟩ := hlabs x; ⟨f' p, (hψ p).trans hp⟩⟩
    rw [← Function.surjInv_eq hf'.surjective i, ← Function.surjInv_eq hf'.surjective j]
    exact (key _ _).1 hij
  exact ⟨f', Equiv.ofBijective ψ hψb, hf', fun p => (hψ _).trans (hlab₁ p),
    fun q => (hψ _).trans (hlab₂ q)⟩

end SpatialFramedLink

end Canon

end
