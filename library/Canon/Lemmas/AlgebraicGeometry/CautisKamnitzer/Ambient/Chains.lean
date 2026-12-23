/-
Chains, frames and relations under a change of the ambient space.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Transfer
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Weight
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Relations

/-!
# Chains in a larger ambient space

For `N ≤ M` the chains of length `n ≤ N` in `A^{2N}` are those in `A^{2M}`.  This identification
respects frames, universal chains, scaling and the relations of caps and crossings.

## Main results

* `CautisKamnitzer.Chain.extend_bijective`
* `CautisKamnitzer.Chain.isFramedBy_extend_iff`, `CautisKamnitzer.Chain.IsUniversalFor.extend`
* `CautisKamnitzer.Chain.capRel_extend_iff`, `CautisKamnitzer.Chain.crossRel_extend_iff`
-/

open Matrix

noncomputable section

namespace CautisKamnitzer

variable {A : Type} [CommRing A] {N M n : ℕ} (h : N ≤ M)

/-- A coordinate of the smaller space as one of the larger. -/
abbrev ambientIndex (p : Fin 2 × Fin N) : Fin 2 × Fin M :=
  Prod.map id (Fin.castLE h) p

theorem coordExtend_ambientIndex (v : Fin 2 × Fin N → A) (p : Fin 2 × Fin N) :
    coordExtend A N M v (ambientIndex h p) = v p :=
  congrFun (coordExtend_funLeft h v) p

theorem isFramed_map_coordExtend_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Submodule A (Fin 2 × Fin N → A)) (s : κ → Fin 2 × Fin N) :
    (S.map (coordExtend A N M)).IsFramed (ambientIndex h ∘ s) ↔ S.IsFramed s := by
  constructor
  · rintro ⟨K, hK, hS⟩
    refine ⟨K.submatrix (ambientIndex h) id, by rw [submatrix_submatrix]; exact hK, ?_⟩
    have key (a : κ → A) : coordExtend A N M (K.submatrix (ambientIndex h) id *ᵥ a) = K *ᵥ a := by
      have hmem : K *ᵥ a ∈ S.map (coordExtend A N M) := hS ▸ ⟨a, rfl⟩
      obtain ⟨v, -, hv⟩ := hmem
      have e : K.submatrix (ambientIndex h) id *ᵥ a = v := funext fun p =>
        (congrFun hv (ambientIndex h p)).symm.trans (coordExtend_ambientIndex h v p)
      rw [e, hv]
    refine Submodule.map_injective_of_injective (coordExtend_injective h) (hS.trans ?_)
    rw [← LinearMap.range_comp]
    exact congrArg LinearMap.range (LinearMap.ext fun a => (key a).symm)
  · rintro ⟨K, hK, hS⟩
    refine ⟨Matrix.of fun p b => coordExtend A N M (fun q => K q b) p,
      Matrix.ext fun a b => ?_, ?_⟩
    · exact (coordExtend_ambientIndex h (fun q => K q b) (s a)).trans
        (congrFun (congrFun hK a) b)
    · rw [hS, ← LinearMap.range_comp]
      refine congrArg LinearMap.range (LinearMap.ext fun a => funext fun p => ?_)
      show coordExtend A N M (K *ᵥ a) p = _
      obtain ⟨c, q⟩ := p
      simp only [Matrix.mulVecLin_apply, coordExtend_apply, Matrix.mulVec, dotProduct,
        Matrix.of_apply]
      split_ifs with hq <;> simp

namespace Chain

theorem member_extend (L : Chain A N n) (k : ℕ) :
    (L.extend h).member k = (L.member k).map (coordExtend A N M) :=
  rfl

/-- **Chains of length at most `N` do not depend on the ambient space.** -/
theorem extend_bijective (hn : n ≤ N) :
    Function.Bijective (Chain.extend (A := A) (n := n) h) :=
  ⟨Chain.extend_injective h, fun L => Chain.exists_extend_eq_of_le h hn L⟩

/-- A frame in the larger space. -/
def Frame.extend (s : Frame N n) : Frame M n :=
  fun i => ambientIndex h ∘ s i

theorem isFramedBy_extend_iff (L : Chain A N n) (s : Frame N n) :
    (L.extend h).IsFramedBy (Frame.extend h s) ↔ L.IsFramedBy s :=
  forall_congr' fun i => isFramed_map_coordExtend_iff h (L.space i) (s i)

/-- **Universal chains stay universal.** -/
theorem IsUniversalFor.extend {R : Type} [CommRing R] [Algebra ℂ R] {U : Chain R N n}
    (hn : n ≤ N) {S : Finset (Frame N n)} {T : Finset (Frame M n)}
    (hT : ∀ t, t ∈ T ↔ ∃ s ∈ S, Frame.extend h s = t) (hU : U.IsUniversalFor S) :
    (U.extend h).IsUniversalFor T := by
  refine ⟨fun t ht => ?_, fun B _ _ L hL => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := (hT t).1 ht
    exact (isFramedBy_extend_iff h U s).2 (hU.1 s hs)
  · obtain ⟨L₀, rfl⟩ := (extend_bijective h hn).2 L
    obtain ⟨φ, hφ, hu⟩ := hU.2 B L₀ fun s hs =>
      (isFramedBy_extend_iff h L₀ s).1 (hL _ ((hT _).2 ⟨s, hs, rfl⟩))
    exact ⟨φ, (map_extend φ.toRingHom h U).trans (congrArg (Chain.extend h) hφ),
      fun ψ hψ => hu ψ (extend_injective h ((map_extend ψ.toRingHom h U).symm.trans hψ))⟩

/-- Extension commutes with scaling. -/
theorem scale_extend {u : Fin 2 × Fin N → Aˣ} {u' : Fin 2 × Fin M → Aˣ} {c c' : Aˣ}
    (hu : IsShiftCompatible u c) (hu' : IsShiftCompatible u' c')
    (huu : ∀ p, u' (ambientIndex h p) = u p) (L : Chain A N n) :
    (L.extend h).scale hu' = (L.scale hu).extend h := by
  refine Chain.ext (funext fun i => ?_)
  show ((L.space i).map (coordExtend A N M)).map (scaleEquiv u').toLinearMap =
    ((L.space i).map (scaleEquiv u).toLinearMap).map (coordExtend A N M)
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (fun f => (L.space i).map f) (LinearMap.ext fun v => funext fun p => ?_)
  obtain ⟨b, j⟩ := p
  show (u' (b, j) : A) * coordExtend A N M v (b, j) = coordExtend A N M (scaleEquiv u v) (b, j)
  rw [coordExtend_apply, coordExtend_apply]
  split_ifs with hj
  · rw [scaleEquiv_apply, ← huu (b, ⟨j, hj⟩)]
    rfl
  · rw [mul_zero]

/-- The preimage under `z` of a member is the same in both spaces. -/
theorem map_comap_shift_member (L : Chain A N n) {k : ℕ} (hk : k ≤ n) (hN : k + 1 ≤ N) :
    ((L.member k).comap (shift A N)).map (coordExtend A N M) =
      ((L.extend h).member k).comap (shift A M) := by
  rw [member_extend]
  refine le_antisymm ?_ fun v hv => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨shift A N v, hv, coordExtend_shift h v⟩
  · obtain ⟨u, hu, e⟩ := hv
    obtain ⟨w, rfl⟩ : v ∈ LinearMap.range (coordExtend A N M) := by
      rw [range_coordExtend h]
      refine mem_ker_shift_pow.2 fun b j hj => ?_
      have h1 := congrFun e (b, ⟨(j : ℕ) - 1, by omega⟩)
      rw [coordExtend_apply, shift_apply_of_lt _ _ _ (show (j : ℕ) - 1 + 1 < M by omega)] at h1
      simp only [Nat.sub_add_cancel (show 1 ≤ (j : ℕ) by omega)] at h1
      refine h1.symm.trans ?_
      split_ifs with hj'
      · exact mem_ker_shift_pow.1 (L.space_le_ker_shift_pow ⟨k, Nat.lt_succ_of_le hk⟩
          (L.member_eq_space (Nat.lt_succ_of_le hk) ▸ hu)) b _ (show k ≤ (j : ℕ) - 1 by omega)
      · rfl
    rw [← coordExtend_shift h] at e
    refine ⟨w, ?_, rfl⟩
    show shift A N w ∈ L.member k
    exact (coordExtend_injective h e).symm ▸ hu

theorem capRel_extend_iff (hn : n + 2 ≤ N) (i : ℕ) (K : Chain A N n) (L : Chain A N (n + 2)) :
    CapRel i (K.extend h) (L.extend h) ↔ CapRel i K L := by
  have inj := Submodule.map_injective_of_injective (coordExtend_injective (A := A) h)
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun k hk => inj (h₁ k hk), fun k hk hkn => inj
      ((h₂ k hk hkn).trans (map_comap_shift_member h K hkn (by omega)).symm)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun k hk => congrArg (fun S => Submodule.map (coordExtend A N M) S) (h₁ k hk),
      fun k hk hkn => (congrArg (fun S => Submodule.map (coordExtend A N M) S) (h₂ k hk hkn)).trans
        (map_comap_shift_member h K hkn (by omega))⟩

theorem crossRel_extend_iff (i : ℕ) (L L' : Chain A N n) :
    CrossRel i (L.extend h) (L'.extend h) ↔ CrossRel i L L' :=
  forall₃_congr fun _ _ _ =>
    (Submodule.map_injective_of_injective (coordExtend_injective (A := A) h)).eq_iff

end Chain

end CautisKamnitzer

end
