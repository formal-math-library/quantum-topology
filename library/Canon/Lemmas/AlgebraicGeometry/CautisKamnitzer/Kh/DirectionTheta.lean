/-
The dots of the directions as an additive map, and the directions related by caps and cups.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CapLift
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.ThetaLinearity
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.LayerRelations

/-!
# The dots of the directions on the chains

A direction is read off a sequence of numbers by its first `n` entries, and its dot is additive in
it.  Two sequences related by a cap or cup at `i` give directions `c` and `capInsert i a c`, those
related by a turn back give insertions in one direction.

## Main definitions

* `CautisKamnitzer.directionTheta`

## Main results

* `CautisKamnitzer.StateLayers.Relates.capInsert_eq`,
  `CautisKamnitzer.StateLayers.exists_capInsert_eq`
* `CautisKamnitzer.StateLayers.exchange_cap`, `exchange_cup`, `exchange_vertical`,
  `exchange_turn_capInsert`: a functor that exchanges the dots as the lift of its kernel says
  exchanges all related sequences.
* `CautisKamnitzer.StateLayers.directionTheta_app_eq_zero`: the dot of a direction supported on the
  pair of a cap vanishes at its values.
-/

noncomputable section

open AlgebraicGeometry GradedRingDiagram CategoryTheory

namespace CautisKamnitzer

variable {N n : ℕ} (hn : n < N) (d : ℤ) (w : Fin 2 → ℤ)

/-- The dot of the direction of the first `n` entries of a sequence. -/
def directionTheta :
    (ℕ → ℂ) →+ (𝟭 (DerivedCategory (chartDiagram hn.le d w).Modules) ⟶
      (chartDiagram hn.le d w).derivedTwist (-d) ⋙
        shiftFunctor (DerivedCategory (chartDiagram hn.le d w).Modules) (2 : ℤ)) :=
  AddMonoidHom.mk' (fun c => deformedTheta hn (fun k => c k) d w) fun c c' => by
    have h := deformedTheta_combination hn (fun k : Fin n => c k) (fun k => c' k) d w 1 1
    rw [one_smul, one_smul, one_smul, one_smul] at h
    exact h

theorem directionTheta_apply (c : ℕ → ℂ) :
    directionTheta hn d w c = deformedTheta hn (fun k => c k) d w :=
  rfl

namespace StateLayers

variable {i : ℕ} {c c' : ℕ → ℂ}

/-- The sequences related by a cap. -/
theorem Relates.capInsert_eq (hi : i ≤ n) (h : Relates (.inl (false, i)) c c') :
    (fun k : Fin (n + 2) => c' k) = capInsert i (c' i) fun k : Fin n => c k := by
  obtain ⟨he, hl, hr⟩ := h
  funext ⟨k, hk⟩
  rw [capInsert]
  split_ifs with h₁ h₂
  · exact hl k h₁.1
  · simp only at h₂ ⊢
    have := hr (k - 2) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  · simp only at h₁ h₂ ⊢
    rcases (by omega : k = i ∨ k = i + 1) with rfl | rfl
    · rfl
    · exact he.symm

/-- The sequences related by a cup are those related by the cap, turned over. -/
theorem relates_cup_iff {R : Type*} [AddCommMonoidWithOne R] {i : ℕ} {c c' : ℕ → R} :
    Relates (.inl (true, i)) c c' ↔ Relates (.inl (false, i)) c' c :=
  Iff.rfl

/-- A sequence that is constant on a pair is an insertion. -/
theorem exists_capInsert_eq (hi : i ≤ n) (hc : c i = c (i + 1)) :
    ∃ c₀ : ℕ → ℂ, (fun k : Fin (n + 2) => c k) = capInsert i (c i) fun k : Fin n => c₀ k := by
  refine ⟨fun k => if k < i then c k else c (k + 2),
    Relates.capInsert_eq (c := fun k => if k < i then c k else c (k + 2)) hi ⟨hc, ?_, ?_⟩⟩
  · exact fun a ha => (if_pos ha).symm
  · exact fun a ha => (if_neg (not_lt.2 ha)).symm

section Exchange

variable {d : ℤ} {w : Fin 2 → ℤ} {h₀ : Bool} {hn₂ : n + 2 < N}
  {Y : DerivedCategory (chartDiagram hn.le d w).Modules}
  {X : DerivedCategory (chartDiagram hn₂.le d w).Modules}
  {G : DerivedCategory (chartDiagram hn.le d w).Modules ⥤
    DerivedCategory (chartDiagram hn₂.le d w).Modules}
  {σ : G.obj (((chartDiagram hn.le d w).derivedTwist (-d) ⋙
      shiftFunctor (DerivedCategory (chartDiagram hn.le d w).Modules) (2 : ℤ)).obj Y) ⟶
    ((chartDiagram hn₂.le d w).derivedTwist (-d) ⋙
      shiftFunctor (DerivedCategory (chartDiagram hn₂.le d w).Modules) (2 : ℤ)).obj (G.obj Y)}
  {H : DerivedCategory (chartDiagram hn₂.le d w).Modules ⥤
    DerivedCategory (chartDiagram hn.le d w).Modules}
  {τ : H.obj (((chartDiagram hn₂.le d w).derivedTwist (-d) ⋙
      shiftFunctor (DerivedCategory (chartDiagram hn₂.le d w).Modules) (2 : ℤ)).obj X) ⟶
    ((chartDiagram hn.le d w).derivedTwist (-d) ⋙
      shiftFunctor (DerivedCategory (chartDiagram hn.le d w).Modules) (2 : ℤ)).obj (H.obj X)}

/-- A functor that exchanges the dots of `c` and `capInsert i a c` exchanges those of the sequences
related by a cap. -/
theorem exchange_cap (hi : i ≤ n)
    (hlift : ∀ (a : ℂ) (e : Fin n → ℂ), G.map ((deformedTheta hn e d w).app Y) ≫ σ =
      (deformedTheta hn₂ (capInsert i a e) d w).app (G.obj Y))
    (h : Relates (.inl (false, i)) c c') :
    G.map ((directionTheta hn d w c).app Y) ≫ σ =
      (directionTheta hn₂ d w c').app (G.obj Y) := by
  rw [directionTheta_apply, directionTheta_apply, h.capInsert_eq hi]
  exact hlift _ _

/-- A functor that exchanges the dots of `capInsert i a c` and `c` exchanges those of the sequences
related by a cup. -/
theorem exchange_cup (hi : i ≤ n)
    (hlift : ∀ (a : ℂ) (e : Fin n → ℂ),
      H.map ((deformedTheta hn₂ (capInsert i a e) d w).app X) ≫ τ =
        (deformedTheta hn e d w).app (H.obj X))
    (h : Relates (.inl (true, i)) c c') :
    H.map ((directionTheta hn₂ d w c).app X) ≫ τ =
      (directionTheta hn d w c').app (H.obj X) := by
  rw [directionTheta_apply, directionTheta_apply, (relates_cup_iff.1 h).capInsert_eq hi]
  exact hlift _ _

/-- A functor that keeps every dot exchanges the sequences related by a vertical resolution. -/
theorem exchange_vertical {Q : DerivedCategory (chartDiagram hn.le d w).Modules ⥤
      DerivedCategory (chartDiagram hn.le d w).Modules}
    {ρ : Q.obj (((chartDiagram hn.le d w).derivedTwist (-d) ⋙
      shiftFunctor (DerivedCategory (chartDiagram hn.le d w).Modules) (2 : ℤ)).obj Y) ⟶
      ((chartDiagram hn.le d w).derivedTwist (-d) ⋙
      shiftFunctor (DerivedCategory (chartDiagram hn.le d w).Modules) (2 : ℤ)).obj (Q.obj Y)}
    (hlift : ∀ e : Fin n → ℂ, Q.map ((deformedTheta hn e d w).app Y) ≫ ρ =
      (deformedTheta hn e d w).app (Q.obj Y))
    (h : Relates (.inr ((false, h₀), i)) c c') :
    Q.map ((directionTheta hn d w c).app Y) ≫ ρ =
      (directionTheta hn d w c').app (Q.obj Y) := by
  rw [show c' = c from funext fun a => h.2 a (fun e => absurd e Bool.false_ne_true)]
  exact hlift _

/-- **A direction supported on the pair of a cap vanishes at its values**, where the functor of the
cap exchanges the dots. -/
theorem directionTheta_app_eq_zero [G.Additive] (hi : i ≤ n)
    (hlift : ∀ (a : ℂ) (e : Fin n → ℂ), G.map ((deformedTheta hn e d w).app Y) ≫ σ =
      (deformedTheta hn₂ (capInsert i a e) d w).app (G.obj Y))
    {Z : DerivedCategory (chartDiagram hn₂.le d w).Modules} (e : Z ≅ G.obj Y)
    (hc : c i = c (i + 1)) (hoff : ∀ a, a ≠ i → a ≠ i + 1 → c a = 0) :
    (directionTheta hn₂ d w c).app Z = 0 := by
  have h : Relates (.inl (false, i)) (0 : ℕ → ℂ) c :=
    ⟨hc, fun a ha => hoff a (by omega) (by omega), fun a ha => hoff _ (by omega) (by omega)⟩
  have h₁ := exchange_cap hn hi hlift h
  rw [map_zero, NatTrans.app_zero, Functor.map_zero, Limits.zero_comp] at h₁
  have h₂ := (directionTheta hn₂ d w c).naturality e.hom
  rw [← h₁, Limits.comp_zero] at h₂
  exact (cancel_mono (((chartDiagram hn₂.le d w).derivedTwist (-d) ⋙
    shiftFunctor (DerivedCategory (chartDiagram hn₂.le d w).Modules) (2 : ℤ)).map e.hom)).1
      (h₂.symm.trans Limits.zero_comp.symm)

/-- **A turn back** that keeps the dot of each insertion exchanges the related sequences, if the
dots of directions supported on the pair vanish above it. -/
theorem exchange_turn_capInsert (hi : i ≤ n)
    {T : DerivedCategory (chartDiagram hn₂.le d w).Modules ⥤
      DerivedCategory (chartDiagram hn₂.le d w).Modules}
    {ρ : T.obj (((chartDiagram hn₂.le d w).derivedTwist (-d) ⋙
      shiftFunctor (DerivedCategory (chartDiagram hn₂.le d w).Modules) (2 : ℤ)).obj X) ⟶
      ((chartDiagram hn₂.le d w).derivedTwist (-d) ⋙
      shiftFunctor (DerivedCategory (chartDiagram hn₂.le d w).Modules) (2 : ℤ)).obj (T.obj X)}
    (hlift : ∀ (a : ℂ) (e : Fin n → ℂ),
      T.map ((deformedTheta hn₂ (capInsert i a e) d w).app X) ≫ ρ =
        (deformedTheta hn₂ (capInsert i a e) d w).app (T.obj X))
    (hzero : ∀ e : ℕ → ℂ, e i = e (i + 1) → (∀ a, a ≠ i → a ≠ i + 1 → e a = 0) →
      (directionTheta hn₂ d w e).app (T.obj X) = 0)
    (h : Relates (.inr ((true, h₀), i)) c c') :
    T.map ((directionTheta hn₂ d w c).app X) ≫ ρ =
      (directionTheta hn₂ d w c').app (T.obj X) := by
  refine exchange_turn (fun e => T.map ((directionTheta hn₂ d w e).app X) ≫ ρ)
    (AddMonoidHom.mk' (fun e => (directionTheta hn₂ d w e).app (T.obj X)) fun e e' => by
      rw [map_add, NatTrans.app_add])
    (fun e he => ?_) hzero h
  obtain ⟨e₀, he₀⟩ := exists_capInsert_eq hi he
  show T.map ((directionTheta hn₂ d w e).app X) ≫ ρ =
    (directionTheta hn₂ d w e).app (T.obj X)
  rw [directionTheta_apply, he₀]
  exact hlift _ _

end Exchange

end StateLayers

end CautisKamnitzer

end
