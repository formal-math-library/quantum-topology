/-
Deformations of the correspondence of a cap.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedUniversal
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.FramedLift
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Existence
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.StepBasis

/-!
# Deformations of the correspondence of a cap

Deformed chains `M` of length `n` and `L` of length `n + 2` are related by the cap at `j` with
parameter `q` when their members agree up to `j` and `z - q` maps the member `k + 2` of `L` into the
member `k` of `M` from `j` on: the parameters of `L` are those of `M` with `q, q` inserted at `j`.
This is a closed condition, for `q = 0` it is the correspondence of the cap, and over dual numbers
every pair in the correspondence lifts to it when the parameters vanish with `ε`.

## Main definitions and results

* `CautisKamnitzer.InDeformedCap`, `CautisKamnitzer.capShift`: the relation.
* `CautisKamnitzer.exists_ideal_inDeformedCap`: it is closed.
* `CautisKamnitzer.exists_inDeformedCap`: pairs in the correspondence lift.
-/

noncomputable section

open DualNumber TrivSqZeroExt Submodule Matrix

namespace CautisKamnitzer

open Chain

variable {A B : Type} [CommRing A] [CommRing B] {N n j : ℕ}

/-- The endomorphism `z - q`. -/
abbrev capShift (q : A) : (Fin 2 × Fin N → A) →ₗ[A] Fin 2 × Fin N → A :=
  shift A N - q • LinearMap.id (R := A) (M := Fin 2 × Fin N → A)

theorem capShift_apply (q : A) (v : Fin 2 × Fin N → A) :
    capShift q v = shift A N v - q • v := rfl

/-- `M` and `L` are related by the deformed cap at `j` with parameter `q`. -/
def InDeformedCap (j n : ℕ) (q : A) (M L : ℕ → Submodule A (Fin 2 × Fin N → A)) : Prop :=
  (∀ k ≤ j, L k ≤ M k ∧ M k ≤ L k) ∧
    ∀ k, j ≤ k → k ≤ n → (L (k + 2)).map (capShift q) ≤ M k

/-- Base change commutes with the images under `z - q`. -/
theorem coordMap_map_capShift (f : A →+* B) (q : A) (S : Submodule A (Fin 2 × Fin N → A)) :
    coordMap f (S.map (capShift q)) = (coordMap f S).map (capShift (f q)) := by
  have h (v : Fin 2 × Fin N → A) : f ∘ capShift q v = capShift (f q) (f ∘ v) := by
    rw [capShift_apply, capShift_apply, ← shift_comp]
    exact funext fun p => by simp
  refine le_antisymm (span_le.2 ?_) ?_
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨f ∘ v, comp_mem_coordMap hv, (h v).symm⟩
  · rw [coordMap, map_span, span_le]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [← h]
    exact comp_mem_coordMap (mem_map_of_mem hv)

/-- **The deformed correspondence is closed.** -/
theorem exists_ideal_inDeformedCap (j n : ℕ) (q : A)
    {M L : ℕ → Submodule A (Fin 2 × Fin N → A)}
    (hM : ∀ k ≤ n, ∃ (m : ℕ) (f : Fin m → Fin 2 × Fin N), (M k).IsFramed f) (hj : j ≤ n)
    (hL : ∀ k ≤ j, ∃ (m : ℕ) (f : Fin m → Fin 2 × Fin N), (L k).IsFramed f) :
    ∃ I : Ideal A, ∀ (B : Type) [CommRing B] (φ : A →+* B), (∀ x ∈ I, φ x = 0) ↔
      InDeformedCap j n (φ q) (fun k => coordMap φ (M k)) fun k => coordMap φ (L k) := by
  obtain ⟨I₁, h₁⟩ := exists_ideal_of_le (fun k : {k // k ≤ j} => L k) (fun k => M k)
    fun k => hM k (k.2.trans hj)
  obtain ⟨I₂, h₂⟩ := exists_ideal_of_le (fun k : {k // k ≤ j} => M k) (fun k => L k)
    fun k => hL k k.2
  obtain ⟨I₃, h₃⟩ := exists_ideal_of_le
    (fun k : {k // j ≤ k ∧ k ≤ n} => (L (k + 2)).map (capShift q)) (fun k => M k)
    fun k => hM k k.2.2
  refine ⟨I₁ ⊔ I₂ ⊔ I₃, fun B _ φ => ?_⟩
  have hsup : (∀ x ∈ I₁ ⊔ I₂ ⊔ I₃, φ x = 0) ↔
      (∀ x ∈ I₁, φ x = 0) ∧ (∀ x ∈ I₂, φ x = 0) ∧ ∀ x ∈ I₃, φ x = 0 := by
    show I₁ ⊔ I₂ ⊔ I₃ ≤ RingHom.ker φ ↔
      I₁ ≤ RingHom.ker φ ∧ I₂ ≤ RingHom.ker φ ∧ I₃ ≤ RingHom.ker φ
    rw [sup_le_iff, sup_le_iff, and_assoc]
  rw [hsup, h₁, h₂, h₃]
  simp only [coordMap_map_capShift, Subtype.forall]
  exact ⟨fun ⟨a, b, c⟩ => ⟨fun k hk => ⟨a k hk, b k hk⟩, fun k hk hkn => c k ⟨hk, hkn⟩⟩,
    fun ⟨a, c⟩ => ⟨fun k hk => (a k hk).1, fun k hk => (a k hk).2, fun k hk => c k hk.1 hk.2⟩⟩

/-- The relation depends on the members up to the lengths only. -/
theorem InDeformedCap.congr {q : A} {M M' L L' : ℕ → Submodule A (Fin 2 × Fin N → A)}
    (h : InDeformedCap j n q M L) (hj : j ≤ n) (hM : ∀ k ≤ n, M k = M' k)
    (hL : ∀ k ≤ n + 2, L k = L' k) : InDeformedCap j n q M' L' :=
  ⟨fun k hk => by rw [← hM k (hk.trans hj), ← hL k (by omega)]; exact h.1 k hk,
    fun k hk hkn => by rw [← hM k hkn, ← hL (k + 2) (by omega)]; exact h.2 k hk hkn⟩

/-- For parameter zero it is the correspondence of the cap. -/
theorem inDeformedCap_zero_iff (hN : n + 2 ≤ N) {M : Chain A N n} {L : Chain A N (n + 2)} :
    InDeformedCap j n (0 : A) M.member L.member ↔ CapRel j M L := by
  rw [capRel_iff_le hN, InDeformedCap, capShift, zero_smul, sub_zero]

section Lift

variable {D : Type} [CommRing D] [Algebra ℂ D] {p p' : ℕ → D[ε]} {q : D[ε]}
  {M : ℕ → Submodule D[ε] (Fin 2 × Fin N → D[ε])}

/-- **Pairs in the correspondence lift to the deformed correspondence**; above the cap the members
of the lift are the preimages of those of the shorter chain. -/
theorem exists_inDeformedCap (hN : n + 2 ≤ N) (hj : j ≤ n) (hM : IsDeformedChain n p M)
    (hp : ∀ k, ∃ γ, p k = γ * ε) (hq : TrivSqZeroExt.fst q = 0)
    (hp' : ∀ k < j, p' k = p k) (hpj : p' j = q) (hpj' : p' (j + 1) = q)
    (hp'' : ∀ k, j ≤ k → k < n → p' (k + 2) = p k)
    {K : Chain D N n} (hMK : ∀ k ≤ n, IsFlatLift (M k) (K.member k))
    {L : Chain D N (n + 2)} (hKL : CapRel j K L) {c e : Fin 2 × Fin N → D}
    (hb : IsStepBasis L j c e) :
    ∃ L' : ℕ → Submodule D[ε] (Fin 2 × Fin N → D[ε]), IsDeformedChain (n + 2) p' L' ∧
      InDeformedCap j n q M L' ∧ (∀ k ≤ n + 2, IsFlatLift (L' k) (L.member k)) ∧
        ∀ k, j ≤ k → L' (k + 2) = (M k).comap (capShift q) := by
  have hlow : ∀ k ≤ n, M k ≤ LinearMap.range (shift D[ε] N) := fun k hk v hv =>
    (mem_range_shift_iff (show 0 < N by omega)).2 fun b =>
      (hM.isLow eps_mul_eps hp hk hv b _).1 (show k < N - 1 by omega)
  have hcomap : ∀ k, j ≤ k → k ≤ n →
      IsFlatLift ((M k).comap (capShift q)) (L.member (k + 2)) := fun k hk hkn => by
    rw [hKL.2 k hk hkn]
    exact isFlatLift_comap_shift_sub (hMK k hkn) hq (by omega) (hlow k hkn)
      (K.comap_member_le_range hkn (by omega))
  obtain ⟨x, hx, hxe⟩ := (hcomap j le_rfl hj).exists_lift e
    (L.member_mono (show j + 1 ≤ j + 2 by omega) hb.1)
  let P := M j ⊔ span D[ε] {x}
  have hkeep : ∀ k ≤ n, ∀ v ∈ M k, capShift q v ∈ M k := fun k hk v hv => hM.shift_sub_mem hk q hv
  have hP : IsFlatLift P (L.member (j + 1)) := by
    have h := (hMK j hj).sup_span (x := x) (c := c) (by rw [hxe]; exact hb.2.1)
      fun y hy => hb.2.2.1 y (by rw [hKL.1 j le_rfl]; exact hy)
    rwa [hxe, ← hKL.1 j le_rfl, ← hb.member_succ] at h
  let L' : ℕ → Submodule D[ε] (Fin 2 × Fin N → D[ε]) := fun k =>
    if k ≤ j then M k else if k = j + 1 then P else (M (k - 2)).comap (capShift q)
  have e₁ : ∀ k ≤ j, L' k = M k := fun k hk => if_pos hk
  have e₂ : L' (j + 1) = P := (if_neg (by omega)).trans (if_pos rfl)
  have e₃ : ∀ k, j ≤ k → L' (k + 2) = (M k).comap (capShift q) := fun k hk => by
    show (if k + 2 ≤ j then _ else if k + 2 = j + 1 then _ else _) = _
    rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
  have hMc : M j ≤ (M j).comap (capShift q) := fun v hv => hkeep j hj v hv
  have hPc : P ≤ (M j).comap (capShift q) := sup_le hMc ((span_singleton_le_iff_mem _ _).2 hx)
  refine ⟨L', ⟨(e₁ 0 (Nat.zero_le j)).trans hM.1, fun k hk => ?_⟩,
    ⟨fun k hk => ⟨(e₁ k hk).le, (e₁ k hk).ge⟩, fun k hk _ => by
      rw [e₃ k hk]; exact map_comap_le _ _⟩, fun k hk => ?_, e₃⟩
  · rcases lt_trichotomy k j with h | rfl | h
    · rw [e₁ k h.le, e₁ (k + 1) h, hp' k h]
      exact hM.2 k (by omega)
    · rw [e₁ k le_rfl, e₂, hpj]
      exact ⟨le_sup_left, fun v hv => hPc hv⟩
    rcases eq_or_ne k (j + 1) with rfl | hne
    · rw [e₂, show j + 1 + 1 = j + 2 from rfl, e₃ j le_rfl, hpj']
      exact ⟨hPc, fun v hv => le_sup_left (b := span D[ε] {x}) hv⟩
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
    rw [show l + 2 + 1 = l + 1 + 2 by omega, e₃ l (by omega), e₃ (l + 1) (by omega),
      hp'' l (by omega) (by omega)]
    refine ⟨comap_mono (hM.2 l (by omega)).1, fun v hv => ?_⟩
    rw [mem_comap] at hv ⊢
    have h2 := (hM.2 l (by omega)).2 _ hv
    convert h2 using 1
    simp only [capShift_apply, map_sub, map_smul]
  · rcases lt_trichotomy k (j + 1) with h | rfl | h
    · rw [e₁ k (by omega), hKL.1 k (by omega)]
      exact hMK k (by omega)
    · rw [e₂]
      exact hP
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
    rw [e₃ l (by omega)]
    exact hcomap l (by omega) (by omega)

end Lift

end CautisKamnitzer

end
