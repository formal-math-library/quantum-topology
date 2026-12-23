/-
The rooms of a torus in the plane and in other networks.
-/
import Canon.Lemmas.FerromagneticPoint.Ring
import Canon.Lemmas.FerromagneticPoint.Room
import Canon.Lemmas.FerromagneticPoint.RoomRing

/-!
# The rooms of a torus in the plane and in other networks

The rooms of `exists_room` lie on a large torus, those of `IsRoomRing` in the plane.  Here they are
compared, and the room lemma is transferred to a room in a network.

## Main definitions

* `AdditionalLemmas.RandomBond.planeFace`, `AdditionalLemmas.RandomBond.planeBond`: the place of a face and of
  a bond of a torus in the plane.
* `AdditionalLemmas.RandomBond.planeBonds`, `AdditionalLemmas.RandomBond.planeRoom`: the bonds and the faces
  of a room in the plane.

## Main results

* `AdditionalLemmas.RandomBond.planeBond_image_roomBonds`: the bonds of a room.
* `AdditionalLemmas.RandomBond.sum_noise_room`: the probability that a wall can pass from gate to gate.
-/

open Finset Real
open scoped Classical
open ToricCode (edgeFaces)
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

/-- The bonds of a room: those with a hidden face. -/
def planeBonds (m : ℤ) (g g' : ℤ × ℤ) : Set (ℤ × ℤ × Fin 2) :=
  {e | (planeEnds e).1 ∈ planeCore m g g' ∨ (planeEnds e).2 ∈ planeCore m g g'}

/-- The faces of a room and of its rim. -/
def planeRoom (m : ℤ) (g g' : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {v | (g.1 ≤ v.1 ∧ v.1 ≤ g.1 + m) ∧ g'.2 - m ≤ v.2 ∧ v.2 ≤ g'.2}

/-- The faces at the bonds of a room. -/
theorem planeEnds_mem_planeRoom {m : ℤ} {g g' : ℤ × ℤ} {e : ℤ × ℤ × Fin 2}
    (he : e ∈ planeBonds m g g') :
    (planeEnds e).1 ∈ planeRoom m g g' ∧ (planeEnds e).2 ∈ planeRoom m g g' := by
  obtain ⟨x, y, i⟩ := e
  fin_cases i <;>
    simp only [planeBonds, planeCore, planeRoom, planeEnds, Set.mem_ofPred_eq, Fin.zero_eta,
      Fin.mk_one, if_true, one_ne_zero, if_false] at * <;> omega

section Plane

variable {L : ℕ} {o o' : ℤ}

/-- The place of a face of a large torus in the plane. -/
def planeFace (o o' : ℤ) (v : ZMod L × ZMod L) : ℤ × ℤ :=
  (v.1.val - o, v.2.val - o')

/-- The place of a bond of a large torus in the plane. -/
def planeBond (o o' : ℤ) (e : ZMod L × ZMod L × Fin 2) : ℤ × ℤ × Fin 2 :=
  (e.1.val - o, e.2.1.val - o', e.2.2)

variable [NeZero L]

/-- Different faces have different places. -/
theorem planeFace_injective : Function.Injective (planeFace (L := L) o o') := fun v w h => by
  simp only [planeFace, Prod.mk.injEq] at h
  exact Prod.ext (ZMod.val_injective L (by omega)) (ZMod.val_injective L (by omega))

/-- Different bonds have different places. -/
theorem planeBond_injective : Function.Injective (planeBond (L := L) o o') := fun e f h => by
  simp only [planeBond, Prod.mk.injEq] at h
  exact Prod.ext (ZMod.val_injective L (by omega))
    (Prod.ext (ZMod.val_injective L (by omega)) h.2.2)

/-- The places of the faces at a bond. -/
theorem planeEnds_planeBond (hL : 1 < L) {e : ZMod L × ZMod L × Fin 2}
    (h : 0 < (edgeFaces L e).1.1.val ∧ 0 < (edgeFaces L e).1.2.val) :
    planeEnds (planeBond o o' e) =
      Prod.map (planeFace o o') (planeFace o o') (edgeFaces L e) := by
  have h₁ := val_edgeFaces hL e
  have h₂ := edgeFaces_fst e
  rw [h₂] at h h₁
  dsimp only at h h₁
  refine Prod.ext ?_ ?_
  · rw [Prod.map_fst, h₂]
    rfl
  · rw [Prod.map_snd]
    rcases h₁ with ⟨h₁, h₃, h₄⟩ | ⟨h₁, h₃, h₄⟩
    · refine (if_pos (show (planeBond o o' e).2.2 = 0 from h₁)).trans (Prod.ext ?_ ?_) <;>
        simp only [planeBond, planeFace] <;> omega
    · refine (if_neg (show (planeBond o o' e).2.2 ≠ 0 from h₁ ▸ one_ne_zero)).trans
        (Prod.ext ?_ ?_) <;> simp only [planeBond, planeFace] <;> omega

omit [NeZero L] in
/-- Every place near the origin belongs to a bond. -/
theorem exists_planeBond_eq {e : ℤ × ℤ × Fin 2} (h₁ : 0 ≤ e.1 + o ∧ e.1 + o < L)
    (h₂ : 0 ≤ e.2.1 + o' ∧ e.2.1 + o' < L) :
    ∃ e' : ZMod L × ZMod L × Fin 2, planeBond o o' e' = e := by
  refine ⟨((e.1 + o).toNat, (e.2.1 + o').toNat, e.2.2), ?_⟩
  simp only [planeBond]
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
  exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) rfl)

end Plane

section Flip

variable {V E : Type*} {ends : E → V × V} {L : ℕ} {a : ZMod L} {θ : ZMod L × ZMod L × Fin 2 → E}
  {ρ : ZMod L × ZMod L → V} {S T : Set (ZMod L × ZMod L × Fin 2)}

/-- The faces at the bonds of a reflected set. -/
theorem flipFace_mem_touched (hT : ∀ e ∈ T, flipBond a e ∈ S) {v : ZMod L × ZMod L}
    (hv : v ∈ touched (edgeFaces L) T) : flipFace a v ∈ touched (edgeFaces L) S := by
  obtain ⟨e, he, hv⟩ := hv
  refine ⟨flipBond a e, hT e he, ?_⟩
  rw [edgeFaces_flipBond]
  exact hv.symm.imp (congrArg (flipFace a)) (congrArg (flipFace a))

/-- A reflected frame. -/
theorem IsFrame.comp_flipBond (h : IsFrame (edgeFaces L) ends θ ρ S)
    (hT : ∀ e ∈ T, flipBond a e ∈ S) :
    IsFrame (edgeFaces L) ends (θ ∘ flipBond a) (ρ ∘ flipFace a) T where
  injOn := h.injOn.comp (Function.LeftInverse.injective (flipBond_flipBond a)).injOn hT
  injOn' := h.injOn'.comp (Function.LeftInverse.injective (flipFace_flipFace a)).injOn
    fun _ => flipFace_mem_touched hT
  ends_eq e he := by
    have h₁ := h.ends_eq _ (hT e he)
    rw [edgeFaces_flipBond] at h₁
    exact h₁.symm

/-- The bonds at a reflected set. -/
theorem border_flipBond (U : Set (ZMod L × ZMod L)) (e : ZMod L × ZMod L × Fin 2) :
    border (edgeFaces L) U (flipBond a e) = border (edgeFaces L) (flipFace a ⁻¹' U) e :=
  congrFun (cut_comp_flipBond a (U.indicator 1)) e

end Flip

section Room

variable {L x y j m d d' s : ℕ} {g g' : ℤ × ℤ} {o : ℤ}

/-- The hidden faces of a room. -/
theorem mem_core_iff (hx : x = o + g.1) (hy : y = o + m + g'.2) {v : ZMod L × ZMod L} :
    v ∈ core L x y m ↔ planeFace o (o + m) v ∈ planeCore m g g' := by
  simp only [core, planeCore, planeFace, Set.mem_ofPred_eq]
  omega

/-- The told faces between the gates. -/
theorem mem_cornerArc {v : ZMod L × ZMod L} : v ∈ cornerArc L x y d d' ↔
    v.1.val = x ∧ v.2.val ≤ y ∧ y ≤ v.2.val + d ∨
      v.2.val = y ∧ x ≤ v.1.val ∧ v.1.val ≤ x + d' := by
  simp only [cornerArc, Set.mem_union, mem_box]
  omega

/-- The places of the told faces between the gates. -/
theorem mem_cornerArc_iff (hx : x = o + g.1) (hy : y = o + m + g'.2) (hd : y - d - 1 = o + m + g.2)
    (hd' : x + d' = o + g'.1) {v : ZMod L × ZMod L} :
    v ∈ cornerArc L x y d d' ↔ planeFace o (o + m) v ∈ planeArc g g' := by
  simp only [mem_cornerArc, planeArc, planeFace, Set.mem_ofPred_eq]
  omega

/-- The faces at the bonds near a gap. -/
theorem mem_box_of_mem_rightDisc {e : ZMod L × ZMod L × Fin 2} (he : e ∈ rightDisc L x j s) :
    ((edgeFaces L e).1 ∈ box L x (x + s) (j + 1 - s) (j + s) ∧
      (edgeFaces L e).2 ∈ box L x (x + s) (j + 1 - s) (j + s)) ∧
      (x < (edgeFaces L e).1.1.val ∨ x < (edgeFaces L e).2.1.val) := by
  refine ⟨he.1, ?_⟩
  have h₁ := he.1
  have h₂ : ¬((edgeFaces L e).1.1.val = x ∧ (edgeFaces L e).2.1.val = x) := he.2
  simp only [inside, Set.mem_ofPred_eq, mem_box] at h₁
  omega

/-- A coordinate after a reflection. -/
theorem val_natCast_sub {n : ℕ} {u : ZMod L} (h : u.val ≤ n) (h' : n < L + u.val) [NeZero L] :
    ((n : ZMod L) - u).val = n - u.val := by
  have h₁ : (n : ZMod L) - u = ((n - u.val : ℕ) : ZMod L) := by
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
  rw [h₁, ZMod.val_natCast_of_lt (by omega)]

/-- The told faces near the gap in the left side. -/
theorem mem_cornerArc_left (hd : s ≤ d) (hy : d < y) {v : ZMod L × ZMod L}
    (hv : v ∈ touched (edgeFaces L) (rightDisc L x (y - d - 1) s)) (hvx : v.1.val = x) :
    v ∈ cornerArc L x y d d' ↔ y - d - 1 < v.2.val := by
  obtain ⟨e, he, hv⟩ := hv
  have h := mem_box_of_mem_rightDisc he
  have h₁ : v ∈ box L x (x + s) (y - d - 1 + 1 - s) (y - d - 1 + s) := by
    rcases hv with rfl | rfl
    exacts [h.1.1, h.1.2]
  simp only [mem_cornerArc, mem_box] at *
  omega

/-- The told faces near the gap in the upper side. -/
theorem mem_cornerArc_top [NeZero L] (hL : x + y < L) (hd : s ≤ d') (hy : d' + s < y)
    {v : ZMod L × ZMod L}
    (hv : v ∈ touched (edgeFaces L) (rightDisc L x (y - d' - 1) s)) (hvx : v.1.val = x) :
    flipFace ((x + y : ℕ) : ZMod L) v ∈ cornerArc L x y d d' ↔ y - d' - 1 < v.2.val := by
  obtain ⟨e, he, hv⟩ := hv
  have h := mem_box_of_mem_rightDisc he
  have h₁ : v ∈ box L x (x + s) (y - d' - 1 + 1 - s) (y - d' - 1 + s) := by
    rcases hv with rfl | rfl
    exacts [h.1.1, h.1.2]
  rw [mem_box] at h₁
  have h₂ := val_natCast_sub (n := x + y) (u := v.1) (by omega) (by omega)
  have h₃ := val_natCast_sub (n := x + y) (u := v.2) (by omega) (by omega)
  simp only [mem_cornerArc, flipFace, h₂, h₃]
  omega

end Room

section Image

variable {L x y m : ℕ} {g g' : ℤ × ℤ} {o : ℤ} [NeZero L]

/-- The places of the faces at the bonds of a room. -/
theorem planeEnds_of_mem_roomBonds (hx₀ : 0 < x) (hy₀ : m < y) (hxL : x + m + 2 ≤ L)
    (hyL : y + 2 ≤ L) {e : ZMod L × ZMod L × Fin 2} (he : e ∈ roomBonds L x y m) :
    planeEnds (planeBond o (o + m) e) =
      Prod.map (planeFace o (o + m)) (planeFace o (o + m)) (edgeFaces L e) := by
  have h₁ := (roomBonds_subset hy₀.le hxL hyL he).1
  rw [mem_box] at h₁
  exact planeEnds_planeBond (by omega) (by omega)

/-- The places of the bonds of a room. -/
theorem planeBond_image_roomBonds (hx : x = o + g.1) (hy : y = o + m + g'.2) (hx₀ : 0 < x)
    (hy₀ : m < y) (hxL : x + m + 2 ≤ L) (hyL : y + 2 ≤ L) :
    planeBond o (o + m) '' roomBonds L x y m = planeBonds m g g' := by
  ext e
  refine ⟨?_, fun he => ?_⟩
  · rintro ⟨e, he, rfl⟩
    rw [planeBonds, Set.mem_ofPred_eq, planeEnds_of_mem_roomBonds hx₀ hy₀ hxL hyL he]
    exact he.imp (mem_core_iff hx hy).1 (mem_core_iff hx hy).1
  · have h₁ := (planeEnds_mem_planeRoom he).1
    simp only [planeRoom, planeEnds, Set.mem_ofPred_eq] at h₁
    obtain ⟨e, rfl⟩ := exists_planeBond_eq (L := L) (o := o) (o' := o + m) (e := e) (by omega)
      (by omega)
    simp only [planeBond] at h₁
    refine ⟨e, ?_, rfl⟩
    rw [planeBonds, Set.mem_ofPred_eq, planeEnds_planeBond (by omega) (by
      rw [edgeFaces_fst]
      dsimp only
      omega)] at he
    exact he.imp (mem_core_iff hx hy).2 (mem_core_iff hx hy).2

end Image

/-- **A room of the torus in a network.** -/
theorem isFrame_room {V E : Type*} {ends : E → V × V} {φ : ℤ × ℤ → V} {χ : ℤ × ℤ × Fin 2 → E}
    {L x y M m : ℕ} [NeZero L] {o : ℤ} (h : ∀ e, ends (χ e) = Prod.map φ φ (planeEnds e) ∨
      ends (χ e) = (Prod.map φ φ (planeEnds e)).swap)
    (hφ : Set.InjOn φ {v | (-M ≤ v.1 ∧ v.1 ≤ M + m) ∧ -M - m ≤ v.2 ∧ v.2 ≤ M})
    (hχ : Set.InjOn χ {e | (-M ≤ e.1 ∧ e.1 ≤ M + m) ∧ -M - m ≤ e.2.1 ∧ e.2.1 ≤ M})
    (hx : o - M ≤ x ∧ x ≤ o + M) (hy : o + m - M ≤ y ∧ y ≤ o + m + M) (hx₀ : 0 < x) (hy₀ : m < y)
    (hxL : x + m + 2 ≤ L) (hyL : y + 2 ≤ L) :
    IsFrame (edgeFaces L) ends (χ ∘ planeBond o (o + m)) (φ ∘ planeFace o (o + m))
      (roomBonds L x y m) where
  injOn := by
    refine hχ.comp planeBond_injective.injOn fun e he => ?_
    have h₁ := (roomBonds_subset hy₀.le hxL hyL he).1
    rw [edgeFaces_fst, mem_box] at h₁
    dsimp only at h₁
    simp only [planeBond, Set.mem_ofPred_eq]
    omega
  injOn' := by
    refine hφ.comp planeFace_injective.injOn fun v (hv : v ∈ touched _ _) => ?_
    obtain ⟨e, he, hv⟩ := hv
    have h₁ := roomBonds_subset hy₀.le hxL hyL he
    have h₂ : v ∈ box L x (x + m) (y - m) y := by
      rcases hv with rfl | rfl
      exacts [h₁.1, h₁.2]
    rw [mem_box] at h₂
    simp only [planeFace, Set.mem_ofPred_eq]
    omega
  ends_eq e he := by
    have h₁ := h (planeBond o (o + m) e)
    rwa [planeEnds_of_mem_roomBonds hx₀ hy₀ hxL hyL he] at h₁

/-- **The room lemma in a network.** The probability that a wall can pass from gate to gate. -/
theorem sum_noise_room {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → V × V} {L x y m d d' K k : ℕ} [NeZero L] {θ : ZMod L × ZMod L × Fin 2 → E}
    {ρ : ZMod L × ZMod L → V} {T U : Set V} {P : E → ℝ} {p C C' : ℝ} {ψ : ℕ → ℝ} {a b : ZMod 2}
    (hθ : IsFrame (edgeFaces L) ends θ ρ (roomBonds L x y m)) (hP : ∀ e, 0 < P e ∧ P e < 1)
    (hT : ∀ v ∈ touched (edgeFaces L) (roomBonds L x y m), ρ v ∈ T ↔ v ∈ (core L x y m)ᶜ)
    (hU : ∀ v ∈ touched (edgeFaces L) (roomBonds L x y m), ρ v ∈ U ↔ v ∈ cornerArc L x y d d')
    (hK : 0 < K) (h₁ : rightDisc L x (y - d - 1) (radii K k) ⊆ roomBonds L x y m)
    (h₂ : ∀ e ∈ rightDisc L x (y - d' - 1) (radii K k),
      flipBond (x + y : ℕ) e ∈ roomBonds L x y m) :
    ∑ t with (t ∈ halfGate L x (y - d - 1) p K C (typeSign a • ψ) k id ∧
          t ∈ halfGate L x (y - d' - 1) p K C (typeSign b • ψ) k (flipBond (x + y : ℕ))) ∧
        |log (toldRatio (edgeFaces L) (seen (P ∘ θ) (roomBonds L x y m)) (core L x y m)ᶜ
          (cornerArc L x y d d') t) - (typeSign a + typeSign b) * ψ k| ≤ C', noise (P ∘ θ) t =
      ∑ t with (t ∈ halfGate L x (y - d - 1) p K C (typeSign a • ψ) k θ ∧
          t ∈ halfGate L x (y - d' - 1) p K C (typeSign b • ψ) k (θ ∘ flipBond (x + y : ℕ))) ∧
        |log (toldRatio ends (seen P (θ '' roomBonds L x y m)) T U t) -
          (typeSign a + typeSign b) * ψ k| ≤ C', noise P t := by
  set A : Set (ZMod L × ZMod L × Fin 2 → ZMod 2) :=
    {t | (t ∈ halfGate L x (y - d - 1) p K C (typeSign a • ψ) k id ∧
      t ∈ halfGate L x (y - d' - 1) p K C (typeSign b • ψ) k (flipBond (x + y : ℕ))) ∧
        |log (toldRatio (edgeFaces L) (seen (P ∘ θ) (roomBonds L x y m)) (core L x y m)ᶜ
          (cornerArc L x y d d') t) - (typeSign a + typeSign b) * ψ k| ≤ C'} with hA
  have h₃ : DependsOn (fun t => if t ∈ A then (1 : ℝ) else 0) (roomBonds L x y m) :=
    fun t t' ht => by
    have h₄ : t ∈ halfGate L x (y - d - 1) p K C (typeSign a • ψ) k id ↔
        t' ∈ halfGate L x (y - d - 1) p K C (typeSign a • ψ) k id :=
      iff_of_eq (dependsOn_halfGate hK fun e ⟨e', he', he⟩ => ht e (he ▸ h₁ he'))
    have h₅ : t ∈ halfGate L x (y - d' - 1) p K C (typeSign b • ψ) k (flipBond (x + y : ℕ)) ↔
        t' ∈ halfGate L x (y - d' - 1) p K C (typeSign b • ψ) k (flipBond (x + y : ℕ)) :=
      iff_of_eq (dependsOn_halfGate hK fun e ⟨e', he', he⟩ => ht e (he ▸ h₂ e' he'))
    have h₆ := dependsOn_toldRatio (ends := edgeFaces L) (p := P ∘ θ) (roomBonds L x y m)
      (core L x y m)ᶜ (cornerArc L x y d d') ht
    exact if_congr (by simp only [hA, Set.mem_ofPred_eq, h₄, h₅, h₆]) rfl rfl
  have h₄ := noiseMean_comp_of_injOn (p := P) (p' := P ∘ θ) hθ.injOn (fun _ _ => rfl) h₃
  have h₅ : ∀ t, t ∘ θ ∈ A ↔ (t ∈ halfGate L x (y - d - 1) p K C (typeSign a • ψ) k θ ∧
      t ∈ halfGate L x (y - d' - 1) p K C (typeSign b • ψ) k (θ ∘ flipBond (x + y : ℕ))) ∧
        |log (toldRatio ends (seen P (θ '' roomBonds L x y m)) T U t) -
          (typeSign a + typeSign b) * ψ k| ≤ C' := fun t => by
    rw [← toldRatio_comp (p' := P ∘ θ) hP (fun e => hP (θ e)) hθ.injOn (fun _ _ => rfl) hθ.ends_eq
      hθ.injOn' hT hU]
    exact Iff.rfl
  rw [sum_filter, sum_filter]
  refine .trans (sum_congr rfl fun t _ => ?_) (h₄.symm.trans (sum_congr rfl fun t _ => ?_)) <;>
    rw [mul_ite, mul_one, mul_zero]
  exacts [if_congr Iff.rfl rfl rfl, if_congr (h₅ t) rfl rfl]

end AdditionalLemmas.RandomBond
