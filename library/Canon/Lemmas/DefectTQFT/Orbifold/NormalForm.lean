/-
Oriented moves and renamings of fillings.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Capped
import Canon.Lemmas.DefectTQFT.Orbifold.OrientedMoves
import Canon.Lemmas.DefectTQFT.PL.RelStep

/-!
# Oriented moves and renamings of fillings

An oriented filling reaches, by bistellar moves that keep the boundary and carry the orientation,
each of its renamings that fix the vertices of the boundary.

* `DefectTQFT.OrientedMove B d`: a move that keeps `B`, with orientations relative to `B`.
* `DefectTQFT.IsFilling.orientedMoves_rename`: renamings.
-/

open Finset Pachner
open DefectTQFT.Away (Agree IsTopCycle coneCycle pushCycle SignedMoves)

namespace DefectTQFT

variable {V : Type*} [DecidableEq V] {B K L : Set (Finset V)} {d : ℕ}
  {ω : (Fin (d + 1) → V) → ℤ}

/-- A bistellar move that keeps `B`, with orientations that agree off it and have one boundary. -/
def OrientedMove (B : Set (Finset V)) (d : ℕ)
    (s t : Set (Finset V) × ((Fin (d + 1) → V) → ℤ)) : Prop :=
  IsOrientation d B s.1 s.2 ∧ IsOrientation d B t.1 t.2 ∧
    (∀ f : Fin d → V, ∑ᶠ x, t.2 (Fin.cons x f) = ∑ᶠ x, s.2 (Fin.cons x f)) ∧
    Away.SignedBoundedMove B Set.univ d s t

/-- An oriented move is a bounded move. -/
theorem OrientedMove.boundedMove {s t : Set (Finset V) × ((Fin (d + 1) → V) → ℤ)}
    (h : OrientedMove B d s t) : Away.BoundedMove B (d + 1) s.1 t.1 := by
  obtain ⟨-, -, -, hs, hBs, hBt, -, -, A, Q, hAQ, hadm, hA, hQ, he, -⟩ := h
  exact ⟨hs, hBs, hBt, A, Q, hAQ, hadm, hA, hQ, he⟩

/-- Signed moves of a capped oriented complex away from the apex are oriented moves. -/
theorem IsOrientation.orientedMoves_of_signedMoves (h : IsOrientation d B K ω)
    (hK : IsFiniteComplex K) (hB : IsFiniteComplex B) (hBK : B ⊆ K)
    {Y : Set (Finset (Option V)) × ((Fin (d + 1) → Option V) → ℤ)}
    (hY : SignedMoves none d (capped B K, coneCycle ω) Y) :
    ∃ (M : Set (Finset V)) (α : (Fin (d + 1) → V) → ℤ), Y = (capped B M, coneCycle α) ∧
      IsFiniteComplex M ∧ B ⊆ M ∧ IsOrientation d B M α ∧
      Relation.ReflTransGen (OrientedMove B d) (K, ω) (M, α) := by
  induction hY with
  | refl => exact ⟨K, ω, rfl, hK, hBK, h, .refl⟩
  | @tail W Z _ hstep ih =>
    obtain ⟨M, α, rfl, hM, hBM, hα, hch⟩ := ih
    obtain ⟨-, -, hZ, A, Q, hAQ, hadm, hoA, hoQ, hZ₁, hagZ⟩ := hstep
    obtain ⟨A₀, Q₀, rfl, rfl, hex, hadm₀, hA, hQ, -⟩ := Away.exists_base_exchange
      (isFiniteComplex_capped hM fun _ _ => hB.mem_of_subset) hAQ hadm hoA hoQ
      fun t => (insert_none_mem_capped hBM).symm
    rw [base_capped] at hex hadm₀
    obtain ⟨α', hα', hag, hbd⟩ := hα.exists_of_isExchange hM hB hBM hex hadm₀ hA
    obtain ⟨-, e⟩ := isExchange_capped hex hBM fun t _ hm =>
      absurd (hB.mem_of_subset hm subset_union_left) hA
    rw [exchange_eq_self (fun _ _ => hB.mem_of_subset) hA] at e
    have hfin := hM.exchange hex.nonempty_left Q₀
    have hBL : B ⊆ exchange M A₀ Q₀ := fun t ht =>
      ⟨fun hs => hA (hB.mem_of_subset ht hs), Or.inl (hBM ht)⟩
    obtain ⟨Z₁, Z₂⟩ := Z
    obtain rfl : Z₁ = capped B (exchange M A₀ Q₀) := hZ₁.trans e.symm
    have hcone : Agree (A₀.image some) (Q₀.image some) (coneCycle α) (coneCycle α') :=
      hα.isRelativeCycle_univ.coneCycle_agree hα'.isRelativeCycle_univ hag hbd
    obtain rfl : Z₂ = coneCycle α' := (hα'.isTopCycle_capped hfin).eq_of_agree hZ
      (fun t ht => (e ▸ ht).1) hAQ.nonempty_right
      fun g hAg hQg => (hagZ g hAg hQg).trans (hcone g hAg hQg).symm
    exact ⟨_, α', rfl, hfin, hBL, hα', hch.tail ⟨hα, hα', hbd, hM, hBM, hBL,
      hα.isRelativeCycle_univ, hα'.isRelativeCycle_univ, A₀, Q₀, hex, hadm₀, hA, hQ, rfl, hag⟩⟩

/-- A renaming that fixes the vertices of the boundary is a chain of oriented moves. -/
theorem IsFilling.orientedMoves_rename [Infinite V] (hK : IsFilling d B K) (hd : 1 ≤ d)
    (hω : IsOrientation d B K ω) (π : Equiv.Perm V) (hπ : ∀ t ∈ B, ∀ x ∈ t, π x = x) :
    IsOrientation d B (rename π K) (pushCycle π ω) ∧
      Relation.ReflTransGen (OrientedMove B d) (K, ω) (rename π K, pushCycle π ω) := by
  have hB := hK.isFiniteComplex_bound
  have hX := isFiniteComplex_capped hK.isFiniteComplex fun _ _ => hB.mem_of_subset
  have eB : rename π B = B := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      show s.image π ∈ B
      rwa [image_congr fun x hx => hπ s hs x hx, image_id']
    · intro ht
      exact ⟨t, ht, (image_congr fun x hx => hπ t ht x hx).trans image_id'⟩
  have ho : {none} ∈ capped B K := by
    rw [mem_capped, show eraseNone {(none : Option V)} = ∅ by ext; simp]
    exact ⟨hK.isFiniteComplex.empty_mem, fun _ => hB.empty_mem⟩
  have h := (Away.carriesRename hX hK.sphereLinks_capped hd ho (Equiv.optionCongr π) rfl
    fun x hx => ?_).2 _ (hω.isTopCycle_capped hK.isFiniteComplex)
  · rw [← capped_rename, eB, ← Away.coneCycle_push] at h
    obtain ⟨M, α, e, -, -, hα, hch⟩ :=
      hω.orientedMoves_of_signedMoves hK.isFiniteComplex hB hK.bound_subset h
    simp only [Prod.mk.injEq] at e
    obtain rfl : rename π K = M := by
      have := congrArg Away.base e.1
      rwa [base_capped, base_capped] at this
    obtain rfl : pushCycle π ω = α := by
      have := congrArg Away.baseCycle e.2
      rwa [Away.baseCycle_coneCycle, Away.baseCycle_coneCycle] at this
    exact ⟨hα, hch⟩
  · cases x with
    | none => rfl
    | some y =>
      have hy : {y} ∈ B := by
        have := hx.2 (mem_insert_self _ _)
        rwa [show eraseNone ({none, some y} : Finset (Option V)) = {y} by ext; simp] at this
      simp [hπ {y} hy y (mem_singleton_self y)]

end DefectTQFT
