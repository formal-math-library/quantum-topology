/-
Blocks of slots of a grid with boxes, and the contraction of a box.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.BoxSystem
import Canon.Lemmas.FloerApplications.KhovanovRank.DualContraction
import Mathlib.Algebra.CharP.Algebra

/-!
# Blocks of slots and the contraction of a box

For a convex set of slots at every line the count of a grid with boxes restricts to a square root
of the potential (`FarFloer.KhovanovRank.BoxGrid.blockMatrix_mul_self`).  With three slots at one
box and an infinitesimal parameter there the square is that infinitesimal, so when the potential
is zero the block of the two smoothings at that box is homotopy equivalent to the block of the
crossing; hence the whole cube of smoothings is equivalent to the grid with all crossings.

## Main declarations

* `FarFloer.KhovanovRank.BoxGrid.blockMatrix`, `FarFloer.KhovanovRank.BoxGrid.cubeSlots`.
* `FarFloer.KhovanovRank.BoxGrid.exists_homotopyEquivalence_box`: one box.
* `FarFloer.KhovanovRank.BoxGrid.exists_homotopyEquivalence_cube`: the cube.
-/

open Finset Function Matrix Grid TrivSqZeroExt

namespace FarFloer.KhovanovRank

/-- The tuples of slots with an allowed slot at every line. -/
abbrev SlotTuple {n : ℕ} (A : Fin n → Finset (Fin 3)) : Type :=
  {σ : Fin n → Fin 3 // ∀ c, σ c ∈ A c}

/-- The dual numbers over a ring of characteristic two have characteristic two. -/
theorem charP_dualNumber (R : Type*) [CommRing R] [CharP R 2] : CharP (DualNumber R) 2 :=
  charP_of_injective_ringHom (f := TrivSqZeroExt.inlHom R R) inl_injective 2

namespace BoxGrid

variable {n : ℕ} {R : Type*} [CommRing R] {ι : Type*} (G : BoxGrid n R ι)

/-- A change of the coefficients. -/
def map {R' : Type*} [CommRing R'] (φ : R →+* R') : BoxGrid n R' ι where
  mid := G.mid
  mid_injective := G.mid_injective
  mid_separated := G.mid_separated
  marks := G.marks
  wt i k := φ (G.wt i k)
  deform := φ G.deform
  cell c j := φ (G.cell c j)

variable [CharP R 2]

/-- The count on the allowed slots. -/
noncomputable def blockMatrix (u : ι → R) (A : Fin n → Finset (Fin 3)) :
    Matrix (Equiv.Perm (Fin n) × SlotTuple A) (Equiv.Perm (Fin n) × SlotTuple A) R :=
  (G.system u).totalMatrix.submatrix (Prod.map id Subtype.val) (Prod.map id Subtype.val)

/-- **Naturality in the coefficients** of the count on the allowed slots. -/
theorem blockMatrix_map {R' : Type*} [CommRing R'] [CharP R' 2] (φ : R →+* R') (u : ι → R)
    (A : Fin n → Finset (Fin 3)) :
    (G.blockMatrix u A).map φ = (G.map φ).blockMatrix (φ ∘ u) A := by
  have hone : (1 : Matrix (Fin 3) (Fin 3) R).map φ = 1 := Matrix.map_one φ (map_zero φ) (map_one φ)
  have hp : ∀ c j, φ (G.plainWeight c j) = (G.map φ).plainWeight c j := fun c j => by
    rw [plainWeight, plainWeight]
    by_cases h : ∃ i, G.mid i = finRotate n c
    · rw [if_pos h, if_pos (show ∃ i, (G.map φ).mid i = finRotate n c from h), map_one]
    · rw [if_neg h, if_neg (show ¬∃ i, (G.map φ).mid i = finRotate n c from h)]
      rfl
  have hbox : ∀ (a b A T u : R) (k : Fin 4),
      (boxUp a b A u k).map φ = boxUp (φ a) (φ b) (φ A) (φ u) k ∧
      (boxDown a b A u k).map φ = boxDown (φ a) (φ b) (φ A) (φ u) k ∧
      (boxConn a b A T u k).map φ = boxConn (φ a) (φ b) (φ A) (φ T) (φ u) k ∧
      φ (boxWeight a b A k) = boxWeight (φ a) (φ b) (φ A) k := by
    intro a b A T u k
    refine ⟨?_, ?_, ?_, by fin_cases k <;> simp [boxWeight]⟩ <;> ext i j <;> fin_cases k <;>
      fin_cases i <;> fin_cases j <;> simp [boxUp, boxDown, boxConn]
  have key : (G.system u).totalMatrix.map φ = ((G.map φ).system (φ ∘ u)).totalMatrix := by
    refine (G.system u).totalMatrix_map _ φ (fun c j => ?_) (fun c j => ?_) (fun c j => ?_)
      fun c j => ?_
    all_goals
      by_cases hm : ∃ i, G.mid i = c
      · obtain ⟨i, rfl⟩ := hm
        have hm' : (G.map φ).mid i = G.mid i := rfl
        conv_rhs => rw [← hm']
        simp only [system, line_mid, conn_mid, boxLine, FourMarks.transport, FourMarks.carried]
        simp only [map, Function.comp_apply]
        first
          | exact (hbox _ _ _ _ _ _).2.2.1
          | (by_cases hj : (G.marks i).row ((G.marks i).next j) = j
             · rw [if_pos hj]
               first
                 | exact (hbox _ _ _ G.deform _ _).1.trans (if_pos hj).symm
                 | exact (hbox _ _ _ G.deform _ _).2.1.trans (if_pos hj).symm
                 | exact (hbox _ _ _ G.deform (u i) _).2.2.2.trans (if_pos hj).symm
             · rw [if_neg hj]
               first
                 | exact hone.trans (if_neg hj).symm
                 | exact (map_one φ).trans (if_neg hj).symm)
      · have h₁ : ∀ i, G.mid i ≠ c := fun i hi => hm ⟨i, hi⟩
        simp only [system, line_of_ne G u h₁, conn_of_ne G u h₁, line_of_ne (G.map φ) _ h₁,
          conn_of_ne (G.map φ) _ h₁, plainLine]
        first
          | exact hone
          | exact hp c j
          | (ext a b; simp [hp, Matrix.one_apply, apply_ite φ])
  simp only [blockMatrix, ← key, Matrix.submatrix_map]

variable [Fintype ι]

/-- **The square of a block**: the potential and the parameters.  The allowed slots at a line
are convex, and all three where the parameter is not zero. -/
theorem blockMatrix_mul_self (hn : 2 ≤ n) (u : ι → R) (A : Fin n → Finset (Fin 3))
    (hA : ∀ c a b k, a ∈ A c → b ∈ A c → a ≤ k → k ≤ b → k ∈ A c)
    (hu : ∀ c, (∀ i, G.mid i = c → u i = 0) ∨ A c = univ) :
    G.blockMatrix u A * G.blockMatrix u A = (G.potential + ∑ i, u i) • 1 := by
  have hsq := (G.system u).totalMatrix_mul_self hn
  rw [system_totalScalar] at hsq
  have hinj : Injective (Prod.map id Subtype.val :
      Equiv.Perm (Fin n) × SlotTuple A → Equiv.Perm (Fin n) × (Fin n → Fin 3)) :=
    injective_id.prodMap Subtype.val_injective
  ext p q
  have h := congrFun (congrFun hsq (Prod.map id Subtype.val p)) (Prod.map id Subtype.val q)
  rw [Matrix.smul_apply, Matrix.one_apply] at h ⊢
  simp only [hinj.eq_iff] at h
  rw [← h, Matrix.mul_apply, Matrix.mul_apply]
  refine sum_of_injOn (Prod.map id Subtype.val) hinj.injOn (by simp) (fun w _ hw => ?_)
    fun z _ => rfl
  obtain ⟨x, σ⟩ := w
  have hσ : ∃ c, σ c ∉ A c := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    exact hw ⟨(x, ⟨σ, hne⟩), by simp, rfl⟩
  obtain ⟨c, hc⟩ := hσ
  rcases hu c with hc0 | hfull
  · by_cases hlo : p.2.1 c ≤ σ c
    · have hhi : q.2.1 c < σ c := lt_of_not_ge fun hge =>
        hc (hA c _ _ _ (p.2.2 c) (q.2.2 c) hlo hge)
      exact mul_eq_zero_of_right _ (G.totalMatrix_apply_eq_zero_of_lt u hc0 hhi)
    · exact mul_eq_zero_of_left
        (G.totalMatrix_apply_eq_zero_of_lt u hc0 (lt_of_not_ge hlo)) _
  · rw [hfull] at hc
    exact absurd (mem_univ _) hc

/-- The potential is natural in the coefficients. -/
theorem potential_map {R' : Type*} [CommRing R'] [CharP R' 2] (φ : R →+* R') (hn : 2 ≤ n) :
    (G.map φ).potential = φ G.potential := by
  classical
  let A : Fin n → Finset (Fin 3) := fun _ => univ
  have h₁ := G.blockMatrix_mul_self hn 0 A (fun c _ _ k _ _ _ _ => mem_univ k) fun c => Or.inr rfl
  have h₂ := (G.map φ).blockMatrix_mul_self hn 0 A (fun c _ _ k _ _ _ _ => mem_univ k)
    fun c => Or.inr rfl
  have h₃ := G.blockMatrix_map φ 0 A
  rw [show (φ ∘ (0 : ι → R)) = 0 from funext fun _ => map_zero φ] at h₃
  rw [← h₃, ← RingHom.mapMatrix_apply, ← map_mul, h₁] at h₂
  have := congrFun (congrFun h₂ (1, ⟨fun _ => 0, fun _ => mem_univ _⟩))
    (1, ⟨fun _ => 0, fun _ => mem_univ _⟩)
  simpa using this.symm

variable [DecidableEq ι]

/-- **One box**: the two smoothings there are equivalent to the crossing, whatever the allowed
slots elsewhere. -/
theorem exists_homotopyEquivalence_box (hn : 2 ≤ n) (hpot : G.potential = 0) (i : ι)
    (A : Fin n → Finset (Fin 3))
    (hA : ∀ c a b k, a ∈ A c → b ∈ A c → a ≤ k → k ≤ b → k ∈ A c) :
    Nonempty (LinearMap.HomotopyEquivalence
      (G.blockMatrix 0 (update A (G.mid i) {0, 1})).vecMulLinear
      (G.blockMatrix 0 (update A (G.mid i) {2})).vecMulLinear) := by
  classical
  have := charP_dualNumber R
  let G' := G.map (inlHom R R)
  let u : ι → DualNumber R := Pi.single i DualNumber.eps
  set c₀ := G.mid i with hc₀
  let F := update A c₀ (univ : Finset (Fin 3))
  have hmem : ∀ (S : Finset (Fin 3)) (σ : SlotTuple (update A c₀ S)), σ.1 c₀ ∈ S := fun S σ => by
    simpa using σ.2 c₀
  have hmono : ∀ (S : Finset (Fin 3)) (σ : Fin n → Fin 3), (∀ c, σ c ∈ update A c₀ S c) →
      ∀ c, σ c ∈ F c := fun S σ h c => by
    by_cases hc : c = c₀
    · subst hc
      simp [F]
    · simpa [F, hc] using h c
  have hback : ∀ (S : Finset (Fin 3)) (σ : SlotTuple F), σ.1 c₀ ∈ S →
      ∀ c, σ.1 c ∈ update A c₀ S c := fun S σ hS c => by
    by_cases hc : c = c₀
    · subst hc
      simpa using hS
    · simpa [F, hc] using σ.2 c
  have hne : ∀ s : Fin 3, s ≠ 2 → s ∈ ({0, 1} : Finset (Fin 3)) := by decide
  let e : (Equiv.Perm (Fin n) × SlotTuple (update A c₀ ({0, 1} : Finset (Fin 3)))) ⊕
      (Equiv.Perm (Fin n) × SlotTuple (update A c₀ ({2} : Finset (Fin 3)))) ≃
      Equiv.Perm (Fin n) × SlotTuple F :=
    { toFun := Sum.elim (fun p => (p.1, ⟨p.2.1, hmono _ _ p.2.2⟩))
        fun p => (p.1, ⟨p.2.1, hmono _ _ p.2.2⟩)
      invFun := fun p =>
        if h : p.2.1 c₀ = 2 then Sum.inr (p.1, ⟨p.2.1, hback _ p.2 (by simp [h])⟩)
        else Sum.inl (p.1, ⟨p.2.1, hback _ p.2 (hne _ h)⟩)
      left_inv := by
        rintro (⟨x, σ⟩ | ⟨x, σ⟩)
        · have : σ.1 c₀ ≠ 2 := fun h => by simpa [h] using hmem _ σ
          simp [this]
        · have : σ.1 c₀ = 2 := by simpa using hmem _ σ
          simp [this]
      right_inv := fun p => by
        by_cases h : p.2.1 c₀ = 2 <;> simp [h] }
  have hu0 : ∀ c, (∀ j, G'.mid j = c → u j = 0) ∨ F c = univ := fun c => by
    by_cases hc : c = c₀
    · exact Or.inr (by simp [F, hc])
    · refine Or.inl fun j hj => Pi.single_eq_of_ne (fun e => hc ?_) _
      rw [← hj, e]
      rfl
  have hF : ∀ c a b k, a ∈ F c → b ∈ F c → a ≤ k → k ≤ b → k ∈ F c := fun c a b k => by
    by_cases hc : c = c₀
    · simp [F, hc]
    · simpa [F, hc] using hA c a b k
  have hD : G'.blockMatrix u F * G'.blockMatrix u F = (DualNumber.eps : DualNumber R) • 1 := by
    rw [G'.blockMatrix_mul_self hn u F hF hu0, G.potential_map _ hn, hpot, map_zero, zero_add,
      sum_pi_single']
    simp
  have hfst : (G'.blockMatrix u F).map fst = G.blockMatrix 0 F := by
    have h := G'.blockMatrix_map (fstHom R R R).toRingHom u F
    have hu : ((fstHom R R R).toRingHom ∘ u) = 0 := funext fun j => by
      rcases eq_or_ne j i with rfl | hj <;> simp [u, *]
    have hG : G'.map (fstHom R R R).toRingHom = G := by
      simp [G', map]
    rw [hu, hG] at h
    exact h
  have hlow : ∀ q p, ((G'.blockMatrix u F) (e (Sum.inr q)) (e (Sum.inl p))).fst = 0 := fun q p => by
    have h := congrFun (congrFun hfst (e (Sum.inr q))) (e (Sum.inl p))
    rw [Matrix.map_apply] at h
    rw [h]
    refine G.totalMatrix_apply_eq_zero_of_lt 0 (c := c₀) (fun _ _ => rfl) ?_
    show p.2.1 c₀ < q.2.1 c₀
    have hq : q.2.1 c₀ = 2 := by simpa using hmem _ q.2
    have hp := hmem _ p.2
    rw [hq]
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with hp | hp <;> simp [hp]
  obtain ⟨H⟩ := exists_homotopyEquivalence_of_mul_self_eq_eps (G'.blockMatrix u F) e hD hlow
  rw [hfst] at H
  exact ⟨H⟩

/-- The slots of the cube resolved at the boxes of `K`, the others showing the crossing. -/
def cubeSlots (K : Finset ι) (c : Fin n) : Finset (Fin 3) :=
  if ∃ i ∈ K, G.mid i = c then {0, 1} else if ∃ i, G.mid i = c then {2} else {0}

/-- **The cube of smoothings** is equivalent to the grid with all crossings. -/
theorem exists_homotopyEquivalence_cube (hn : 2 ≤ n) (hpot : G.potential = 0) (K : Finset ι) :
    Nonempty (LinearMap.HomotopyEquivalence (G.blockMatrix 0 (G.cubeSlots K)).vecMulLinear
      (G.blockMatrix 0 (G.cubeSlots ∅)).vecMulLinear) := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨LinearMap.HomotopyEquivalence.refl _⟩
  | insert i K hi ih =>
    have hA : ∀ c a b k, a ∈ G.cubeSlots K c → b ∈ G.cubeSlots K c → a ≤ k → k ≤ b →
        k ∈ G.cubeSlots K c := fun c a b k => by
      unfold cubeSlots
      split_ifs <;> fin_cases a <;> fin_cases b <;> fin_cases k <;> simp
    have h₁ : update (G.cubeSlots K) (G.mid i) ({0, 1} : Finset (Fin 3)) =
        G.cubeSlots (insert i K) := by
      funext c
      by_cases hc : c = G.mid i
      · subst hc
        simp [cubeSlots]
      · simp [cubeSlots, hc, Ne.symm hc]
    have h₂ : update (G.cubeSlots K) (G.mid i) ({2} : Finset (Fin 3)) = G.cubeSlots K := by
      funext c
      by_cases hc : c = G.mid i
      · subst hc
        have h : ¬∃ j ∈ K, G.mid j = G.mid i := fun ⟨j, hj, e⟩ =>
          hi (G.mid_injective e ▸ hj)
        simp [cubeSlots, h]
      · simp [hc]
    have hbox := G.exists_homotopyEquivalence_box hn hpot i _ hA
    rw [h₁, h₂] at hbox
    exact ⟨hbox.some.trans ih.some⟩

end BoxGrid

end FarFloer.KhovanovRank
