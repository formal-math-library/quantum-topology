/-
Orientations along subdivisions with carriers.
-/
import Canon.DefectTQFT.Proofs.PL.Chains.FoldCycles
import Canon.Lemmas.DefectTQFT.PL.Staircase
import Mathlib.SetTheory.Cardinal.Order

/-!
# Orientations along subdivisions with carriers

A vertex is sent to itself on `P` and to a chosen vertex of its carrier off `P`, the choice in a
union being the choice in one of the two parts. Along starrings of edges and renamings that keep
carriers the staircase collars are joined by moves that keep the push-forward of each cycle along
this map.

* `DefectTQFT.exists_carrierChoice`: such choices exist.
* `DefectTQFT.carrierMap`: the map of the vertices.
* `DefectTQFT.CarEquiv.foldSteps`: the collars are joined by folds along which it does not change.
* `DefectTQFT.CarEquiv.keepsPush`: the push-forward is kept.
-/

open Finset Function Pachner DefectTQFT.Away
open Canon.Stellar (IsCycle push push_push push_congr)

namespace DefectTQFT

variable {V : Type*} [DecidableEq V] {P : Finset V} {K L : Set (Finset V)} {n : ℕ}

omit [DecidableEq V] in
/-- A vertex can be chosen in every nonempty finite set so that the choice in a union is the choice
in one of the parts. -/
theorem exists_carrierChoice [DecidableEq V] [Nonempty V] : ∃ g : Finset V → V,
    (∀ S, S.Nonempty → g S ∈ S) ∧ ∀ S T, g (S ∪ T) = g S ∨ g (S ∪ T) = g T := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  refine ⟨fun S => if h : S.Nonempty then S.max' h else Classical.arbitrary V,
    fun S hS => by simp [hS, max'_mem], fun S T => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact Or.inr (by simp)
  rcases T.eq_empty_or_nonempty with rfl | hT
  · exact Or.inl (by simp)
  simp only [hS, hT, hS.mono subset_union_left, dif_pos]
  rcases mem_union.1 (max'_mem (S ∪ T) (hS.mono subset_union_left)) with h | h
  · exact Or.inl (le_antisymm (le_max' S _ h) (max'_subset _ subset_union_left))
  · exact Or.inr (le_antisymm (le_max' T _ h) (max'_subset _ subset_union_right))

/-- A vertex of `P` stays, any other goes to the choice in its carrier. -/
def carrierMap (P : Finset V) (g : Finset V → V) (car : V → Finset V) (y : V) : V :=
  if y ∈ P then y else g (car y)

/-- The completions are joined by moves away from the apex that keep push-forwards along `ψ`. -/
def KeepsPush (P : Finset V) (n : ℕ) (ψ : V → V) (K L : Set (Finset V)) : Prop :=
  SphereLinks none (n + 1) (coned (P : Set V) K) →
    (∀ c : (Fin (n + 1) → Option V) →₀ ℤ, IsCycle (coned P K) c → ∃ c' : _ →₀ ℤ,
      IsCycle (coned P L) c' ∧ SignedMoves none n (coned P K, c) (coned P L, c') ∧
        push (Option.map ψ) c' = push (Option.map ψ) c) ∧
    ∀ c' : (Fin (n + 1) → Option V) →₀ ℤ, IsCycle (coned P L) c' → ∃ c : _ →₀ ℤ,
      IsCycle (coned P K) c ∧ SignedMoves none n (coned P K, c) (coned P L, c') ∧
        push (Option.map ψ) c' = push (Option.map ψ) c

variable [Infinite V]

/-- A relative chain is a chain of moves of the completions. -/
theorem RelChain.moves (h : RelChain P K L) (hK : IsFiniteComplex K) (hn : 1 ≤ n)
    (hlinks : SphereLinks none (n + 1) (coned (P : Set V) K)) :
    Moves none (n + 1) (coned (P : Set V) K) (coned P L) := by
  refine moves_of_innerStep (isFiniteComplex_coned hK) hlinks hn
    (by simpa [mem_coned] using hK.empty_mem) (reflTransGen_innerStep_coned (Relation.ReflTransGen.mono (fun X Y hs => ?_) _ _ h))
  obtain ⟨hX, ⟨A, Q, h1, h2, h3, h4⟩ | ⟨π, h1, h2⟩⟩ := hs
  · exact ⟨hX, Or.inl ⟨A, Q, h1, by simpa using h2, by simpa using h3, h4⟩⟩
  · exact ⟨hX, Or.inr ⟨π, fun x hx => h1 x hx, h2⟩⟩

/-- A fold along which `ψ` does not change keeps push-forwards along `ψ`. -/
theorem Folds.keepsPush {f ψ : V → V} (h : Folds P K f) (hK : IsFiniteComplex K) (hn : 1 ≤ n)
    (hψ : ∀ x ∈ vertexSet K, ψ (f x) = ψ x) : KeepsPush P n ψ K (rename f K) := by
  intro hlinks
  obtain ⟨-, hfwd, hbwd⟩ := h.carriesPush hK hn hlinks
  have key : ∀ {c : (Fin (n + 1) → Option V) →₀ ℤ}, IsCycle (coned P K) c →
      push (Option.map ψ) (push (Option.map f) c) = push (Option.map ψ) c := fun hc => by
    rw [push_push]
    refine push_congr fun s hs => funext fun i => ?_
    cases hi : s i with
    | none => simp [hi]
    | some z =>
      have : z ∈ eraseNone (univ.image s) := mem_eraseNone.2 (mem_image.2 ⟨i, mem_univ i, hi⟩)
      simp [hi, hψ z (hK.subset_vertexSet (hc.image_mem s hs).1 this)]
  refine ⟨fun c hc => ⟨_, h.isCycle_push hK hc, hfwd c hc, key hc⟩, fun c' hc' => ?_⟩
  obtain ⟨c, hc, rfl⟩ := hbwd c' hc'
  exact ⟨c, hc, hfwd c hc, key hc⟩

omit [Infinite V] in
/-- Keeping push-forwards goes both ways. -/
theorem KeepsPush.symm {ψ : V → V} (h : KeepsPush P n ψ K L)
    (hlinks : SphereLinks none (n + 1) (coned (P : Set V) L) →
      SphereLinks none (n + 1) (coned (P : Set V) K)) : KeepsPush P n ψ L K := fun hL => by
  obtain ⟨hfwd, hbwd⟩ := h (hlinks hL)
  exact ⟨fun c hc => let ⟨c', h1, h2, h3⟩ := hbwd c hc; ⟨c', h1, h2.symm, h3.symm⟩,
    fun c hc => let ⟨c', h1, h2, h3⟩ := hfwd c hc; ⟨c', h1, h2.symm, h3.symm⟩⟩

variable {B A A' : Set (Finset V)} {car : V → Finset V} {g : Finset V → V}

/-- Two complexes one fold apart along which `ψ` does not change. -/
def FoldStep (P : Finset V) (ψ : V → V) (K L : Set (Finset V)) : Prop :=
  IsFiniteComplex K ∧ ∃ f, Folds P K f ∧ (∀ x ∈ vertexSet K, ψ (f x) = ψ x) ∧ L = rename f K

omit [Infinite V] in
/-- A fold step is a relative chain. -/
theorem FoldStep.relChain {ψ : V → V} (h : FoldStep P ψ K L) : RelChain P K L := by
  obtain ⟨hK, f, hf, -, rfl⟩ := h
  exact hf.relChain hK

omit [Infinite V] in
/-- Linked tops have collars joined by folds that keep the choice in the carriers. -/
theorem CarEquiv.foldSteps (h : CarEquiv P car A A') (hB : IsFiniteComplex B)
    (r : V → ℕ) (hg : ∀ S T, g (S ∪ T) = g S ∨ g (S ∪ T) = g T) :
    Relation.EqvGen (FoldStep P (carrierMap P g car)) (staircase P B car r A)
      (staircase P B car r A') := by
  induction h with
  | refl A => exact .refl _
  | symm A A' _ ih => exact .symm _ _ ih
  | trans A A' A'' _ _ ih ih' => exact .trans _ _ _ ih ih'
  | rel A A' h =>
    obtain ⟨hA, hAP, ⟨u, v, w, huv, huvA, hw, hwP, hcar, rfl⟩ | ⟨π, hπ, hcar, rfl⟩⟩ := h
    · have hd := hAP _ huvA
      rw [disjoint_insert_right, disjoint_singleton_right] at hd
      rw [staircase_exchange hA hB hd.1 hd.2 hwP hcar]
      have hfin := isFiniteComplex_staircase (P := P) hA hB r car
      -- the new vertex goes to the end whose choice it takes
      obtain ⟨a, b, hab, hb, he, hgb⟩ : ∃ a b, a ≠ b ∧ a ∉ P ∧ ({a, b} : Finset V) = {u, v} ∧
          g (car w) = g (car b) ∧ b ∉ P := by
        rcases hg (car u) (car v) with h | h <;> rw [← hcar] at h
        · exact ⟨v, u, huv.symm, hd.2, pair_comm v u, h, hd.1⟩
        · exact ⟨u, v, huv, hd.1, rfl, h, hd.2⟩
      have heX : ({a, b} : Finset V) ∈ staircase P B car r A := by
        rw [he]
        exact (mem_staircase_of_disjoint (hAP _ huvA)).2 huvA
      obtain ⟨hfold, hren⟩ := Folds.starEdge hfin hab heX
        (fun t ht hwt => hw _ ht.1 (mem_sdiff.2 ⟨hwt, hwP⟩)) hb hwP
      rw [← he]
      refine .symm _ _ (.rel _ _ ⟨hfin.exchange (insert_nonempty _ _) _, _, hfold, fun x _ => ?_,
        hren.symm⟩)
      rcases eq_or_ne x w with rfl | hxw
      · rw [update_self, carrierMap, carrierMap, if_neg hgb.2, if_neg hwP, hgb.1]
      · rw [update_of_ne hxw, id]
    · rw [staircase_rename hA hπ hcar]
      refine .rel _ _ ⟨isFiniteComplex_staircase hA hB r car, π, Folds.perm π hπ, fun x hx => ?_,
        rfl⟩
      by_cases hxP : x ∈ P
      · rw [hπ x hxP]
      · have hπx : π x ∉ P := fun h => hxP (by rwa [π.injective (hπ _ h)] at h)
        have hxA : x ∈ vertexSet A := by
          have := hx.1
          rwa [sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 hxP)] at this
        rw [carrierMap, carrierMap, if_neg hπx, if_neg hxP, hcar x hxA]

/-- Folds that keep `ψ` keep finiteness and sphere links. -/
theorem iff_of_eqvGen_foldStep {ψ : V → V} (h : Relation.EqvGen (FoldStep P ψ) K L) (hn : 1 ≤ n) :
    (IsFiniteComplex K ↔ IsFiniteComplex L) ∧ (IsFiniteComplex K →
      (SphereLinks none (n + 1) (coned (P : Set V) K) ↔
        SphereLinks none (n + 1) (coned (P : Set V) L))) := by
  induction h with
  | rel K L h =>
    have hL : IsFiniteComplex L := by
      obtain ⟨hK, f, -, -, rfl⟩ := h
      exact hK.rename f
    exact ⟨iff_of_true h.1 hL, fun hK =>
      ⟨fun hl => (h.relChain.moves hK hn hl).sphereLinks hl,
        fun hl => (h.relChain.symm.moves hL hn hl).sphereLinks hl⟩⟩
  | refl K => exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
  | symm K L _ ih => exact ⟨ih.1.symm, fun hL => (ih.2 (ih.1.2 hL)).symm⟩
  | trans K L M _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hK => (ih.2 hK).trans (ih'.2 (ih.1.1 hK))⟩

/-- Linked tops keep push-forwards along the choice in the carriers. -/
theorem CarEquiv.keepsPush (h : CarEquiv P car A A') (hB : IsFiniteComplex B) (r : V → ℕ)
    (hg : ∀ S T, g (S ∪ T) = g S ∨ g (S ∪ T) = g T) (hn : 1 ≤ n) (hA : IsFiniteComplex A) :
    KeepsPush P n (carrierMap P g car) (staircase P B car r A) (staircase P B car r A') := by
  suffices key : ∀ {ψ : V → V} {X Y : Set (Finset V)}, Relation.EqvGen (FoldStep P ψ) X Y →
      IsFiniteComplex X → KeepsPush P n ψ X Y from
    key (h.foldSteps hB r hg) (isFiniteComplex_staircase hA hB r car)
  intro ψ X Y hXY
  induction hXY with
  | rel X Y h =>
    intro hX
    obtain ⟨-, f, hf, hψ, rfl⟩ := h
    exact hf.keepsPush hX hn hψ
  | refl X => exact fun _ _ => ⟨fun c hc => ⟨c, hc, .refl, rfl⟩, fun c hc => ⟨c, hc, .refl, rfl⟩⟩
  | symm X Y h ih =>
    intro hY
    have hX := (iff_of_eqvGen_foldStep (n := n) h hn).1.2 hY
    exact (ih hX).symm ((iff_of_eqvGen_foldStep h hn).2 hX).2
  | trans X Y Z h _ ih ih' =>
    intro hX hl
    obtain ⟨hY, hlY⟩ := iff_of_eqvGen_foldStep (n := n) h hn
    obtain ⟨h1, h1'⟩ := ih hX hl
    obtain ⟨h2, h2'⟩ := ih' (hY.1 hX) ((hlY hX).1 hl)
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨c', hc', s, e⟩ := h1 c hc
      obtain ⟨c'', hc'', s', e'⟩ := h2 c' hc'
      exact ⟨c'', hc'', s.trans s', e'.trans e⟩
    · obtain ⟨c', hc', s', e'⟩ := h2' c hc
      obtain ⟨c'', hc'', s, e⟩ := h1' c' hc'
      exact ⟨c'', hc'', s.trans s', e'.trans e⟩

end DefectTQFT
