/-
The edges of the resolution of a family are not zero on homology.
-/
import Canon.Lemmas.Dowlin.CircleAlgebra
import Canon.Lemmas.Dowlin.EdgeGauge
import Canon.Lemmas.Dowlin.Family.EdgeHomotopy
import Canon.Lemmas.Dowlin.PairFactorisation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Edges with a null-homotopic slope are not zero on homology

Let a block triangular factorisation have cyclic homology on both diagonal pieces and let a scalar
outside one of the two annihilators be null-homotopic on it.  Then the image of the first
generator under the off-diagonal piece is no boundary.  On an edge of the resolution of a family
whose later blocks have the bits of their crossings the slope of the crossing choice is such a
scalar, as soon as its image in the circle algebra of an end does not vanish at the vector of
ones.

## Main results

* `Dowlin.vecMul_notMem_range_of_nullHomotopy`: the algebra.
* `Dowlin.Family.vecMul_total_notMem_range`: the edges of the resolution at all blocks.
* `Dowlin.notMem_comap_squareIdeal`: nonvanishing in the algebra of the circles.
-/

open MvPolynomial Function Matrix

namespace Dowlin

/-- **An edge with a null-homotopic scalar.**  If the scalar is outside one of the annihilators of
the two cyclic homologies, the image of the generator is no boundary. -/
theorem vecMul_notMem_range_of_nullHomotopy {R α β : Type*} [CommRing R] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {A : Matrix α α R} {F : Matrix α β R} {B : Matrix β β R}
    (hAF : A * F + F * B = 0) {ρ : R}
    (hH : ∃ H, fromBlocks A F 0 B * H + H * fromBlocks A F 0 B =
      ρ • (1 : Matrix (α ⊕ β) (α ⊕ β) R))
    {K K' : Ideal R} {g : α → R} {g' : β → R}
    (hA : LinearMap.IsCyclicHomology (Matrix.vecMulLinear A) ⊥ K g)
    (hB : LinearMap.IsCyclicHomology (Matrix.vecMulLinear B) ⊥ K' g') (hρ : ρ ∉ K ∨ ρ ∉ K') :
    Matrix.vecMul g F ∉ LinearMap.range (Matrix.vecMulLinear B) := by
  intro hg
  obtain ⟨H, hH⟩ := hH
  have hF : ∀ x, Matrix.vecMulLinear A x = 0 →
      Matrix.vecMulLinear F x ∈ LinearMap.range (Matrix.vecMulLinear B) := by
    intro x hx
    obtain ⟨r, hr⟩ := hA.exists_smul x (by simp [hx])
    rw [sup_bot_eq] at hr
    obtain ⟨b, hb⟩ := hr
    rw [show x = r • g + Matrix.vecMulLinear A b by rw [hb]; abel, map_add, map_smul]
    refine add_mem (Submodule.smul_mem _ r hg) ⟨-Matrix.vecMul b F, ?_⟩
    simp only [Matrix.vecMulLinear_apply, Matrix.neg_vecMul, Matrix.vecMul_vecMul]
    rw [eq_neg_of_add_eq_zero_left hAF, Matrix.vecMul_neg]
  have hkill : (∀ x, Matrix.vecMulLinear A x = 0 →
        ρ • x ∈ LinearMap.range (Matrix.vecMulLinear A)) ∧
      ∀ y, Matrix.vecMulLinear B y = 0 → ρ • y ∈ LinearMap.range (Matrix.vecMulLinear B) := by
    refine smul_mem_range_of_cone _ _ (Matrix.vecMulLinear F) hF ρ fun x y hx hxy => ?_
    set z : α ⊕ β → R := Sum.elim x y
    have hz : Matrix.vecMul z (fromBlocks A F 0 B) = 0 := by
      rw [Matrix.vecMul_fromBlocks]
      simp only [Matrix.vecMulLinear_apply] at hx hxy
      refine funext (Sum.rec (fun a => ?_) fun b => ?_) <;>
        simp [z, hx, hxy, Matrix.vecMul_zero]
    have h := congrArg (Matrix.vecMul z) hH
    rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hz, Matrix.zero_vecMul, zero_add,
      ← Matrix.vecMul_vecMul, Matrix.vecMul_smul, Matrix.vecMul_one, Matrix.vecMul_fromBlocks,
      Matrix.vecMul_zero, add_zero] at h
    refine ⟨Matrix.vecMul z H ∘ Sum.inl, Matrix.vecMul z H ∘ Sum.inr, ?_, ?_⟩
    · exact funext fun a => congrFun h (Sum.inl a)
    · exact funext fun b => congrFun h (Sum.inr b)
  rcases hρ with h | h
  · exact h ((hA.smul_mem_iff ρ).1 (Submodule.mem_sup_left
      (hkill.1 g (by simpa using hA.map_mem))))
  · exact h ((hB.smul_mem_iff ρ).1 (Submodule.mem_sup_left
      (hkill.2 g' (by simpa using hB.map_mem))))

/-- A polynomial whose image in the variables of the circles does not vanish at the vector of
ones does not vanish in their algebra. -/
theorem notMem_comap_squareIdeal {K R Pt C : Type*} [Field K] [CommRing R] (arcs : R →+* MvPolynomial Pt K)
    (f : Pt → C) {ρ : R} (hρ : MvPolynomial.eval (fun _ => (1 : K)) (arcs ρ) ≠ 0) :
    ρ ∉ (squareIdeal K C).comap ((rename f).toRingHom.comp arcs) := fun h => hρ (by
  have h' := eval_eq_zero_of_mem (Ideal.mem_comap.1 h) (v := fun _ => (1 : K)) fun _ => one_pow 2
  simpa [eval_rename, Function.comp_def] using h')

namespace Family

variable {R : Type*} [CommRing R] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {γ : Type*} [Preorder γ] [Fintype γ] [DecidableEq γ] (F : Family R m ι) (κ : R)
  (crossing : Fin m → Bool) (e : γ ≃o Fin m)

/-- The state of a slot of the resolution at all blocks, the blocks numbered by `e`. -/
abbrev slotState (x : (Fin m → Fin 3) × ι) : γ → Bool :=
  fun c => cubeVertex crossing m le_rfl x (e c)

/-- The resolution at all blocks between the slots of two states. -/
noncomputable abbrev stateBlock (s t : γ → Bool) :
    Matrix {x : (Fin m → Fin 3) × ι // slotState crossing e x = s}
      {x : (Fin m → Fin 3) × ι // slotState crossing e x = t} R :=
  (F.total κ crossing).submatrix Subtype.val Subtype.val

/-- The slots of an edge are those of its two states. -/
def edgeSlotsEquiv (s : γ → Bool) (c : γ) (hc : s c = false) :
    {x : (Fin m → Fin 3) × ι // slotState crossing e x = s} ⊕
        {x : (Fin m → Fin 3) × ι // slotState crossing e x = update s c true} ≃
      {x : (Fin m → Fin 3) × ι // OnEdge crossing (e c) (s ∘ e.symm) le_rfl x} where
  toFun := Sum.elim
    (fun x => ⟨x.1, fun i _ => by simpa [slotState] using congrFun x.2 (e.symm i)⟩)
    (fun x => ⟨x.1, fun i hi => by
      have h := congrFun x.2 (e.symm i)
      rw [update_of_ne fun h' => hi (by simpa using congrArg e h')] at h
      simpa [slotState] using h⟩)
  invFun x := if h : cubeVertex crossing m le_rfl x.1 (e c) = false then
      .inl ⟨x.1, funext fun k => by
        rcases eq_or_ne k c with rfl | hk
        · exact h.trans hc.symm
        · simpa [slotState] using x.2 (e k) (by simpa using hk)⟩
    else .inr ⟨x.1, funext fun k => by
        rcases eq_or_ne k c with rfl | hk
        · simpa using h
        · simpa [slotState, update_of_ne hk] using x.2 (e k) (by simpa using hk)⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · rw [dif_pos ((congrFun hx c).trans hc)]
    · rw [dif_neg fun h => by simpa using h.symm.trans (congrFun hx c)]
  right_inv x := by
    dsimp only
    split_ifs <;> rfl

/-- **The edges of the resolution at all blocks.**  With cyclic homology at both ends, an edge
whose later crossings have their own bits sends the generator to no boundary if the slope of its
crossing is outside one of the two annihilators. -/
theorem vecMul_total_notMem_range (s : γ → Bool) (c : γ) (hc : s c = false)
    (hs : ∀ i, c < i → s i = crossing (e i)) {K K' : Ideal R}
    {g : {x : (Fin m → Fin 3) × ι // slotState crossing e x = s} → R}
    {g' : {x : (Fin m → Fin 3) × ι // slotState crossing e x = update s c true} → R}
    (hg : LinearMap.IsCyclicHomology (Matrix.vecMulLinear (F.stateBlock κ crossing e s s)) ⊥ K g)
    (hg' : LinearMap.IsCyclicHomology (Matrix.vecMulLinear
      (F.stateBlock κ crossing e (update s c true) (update s c true))) ⊥ K' g')
    (hρ : F.slope (e c) (crossing (e c)) ∉ K ∨ F.slope (e c) (crossing (e c)) ∉ K') :
    Matrix.vecMul g (F.stateBlock κ crossing e s (update s c true)) ∉
      LinearMap.range (Matrix.vecMulLinear
        (F.stateBlock κ crossing e (update s c true) (update s c true))) := by
  obtain ⟨H, hH⟩ := F.exists_nullHomotopy_edge κ crossing (e c) (s ∘ e.symm) fun i hi =>
    (hs (e.symm i) (e.lt_symm_apply.2 hi)).trans (by simp)
  set φ := edgeSlotsEquiv (ι := ι) crossing e s c hc
  set P := (F.total κ crossing).submatrix
    (Subtype.val : {x // OnEdge crossing (e c) (s ∘ e.symm) le_rfl x} → _) Subtype.val with hP
  have hblock : P.submatrix φ φ = fromBlocks (F.stateBlock κ crossing e s s)
      (F.stateBlock κ crossing e s (update s c true)) 0
      (F.stateBlock κ crossing e (update s c true) (update s c true)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases y with ⟨y, hy⟩ | ⟨y, hy⟩
    · rfl
    · rfl
    · refine F.total_eq_zero_of_not_le κ crossing x y fun h => ?_
      have h1 : slotState crossing e x c ≤ slotState crossing e y c := h (e c)
      rw [hx, hy, update_self, hc] at h1
      exact absurd h1 (by decide)
    · rfl
  have hsq : P * P = F.totalOmega κ • 1 := by
    rw [hP, ← submatrix_mul_convex _ (onEdge_convex crossing (e c) (s ∘ e.symm) le_rfl)
      (F.total_eq_zero_of_not_le κ crossing) (F.total_eq_zero_of_not_le κ crossing),
      F.total_mul_self, Matrix.submatrix_smul]
    simp only [Pi.smul_apply]
    rw [submatrix_one _ Subtype.val_injective]
  have hsq' := congrArg (fun M : Matrix _ _ R => M.submatrix φ φ) hsq
  simp only [submatrix_mul _ _ _ φ _ φ.bijective, submatrix_smul, Pi.smul_apply,
    submatrix_one_equiv, hblock, fromBlocks_multiply] at hsq'
  rw [← fromBlocks_one, fromBlocks_smul, smul_zero] at hsq'
  have hAF := (fromBlocks_inj.1 hsq').2.1
  refine vecMul_notMem_range_of_nullHomotopy hAF ⟨H.submatrix φ φ, ?_⟩ hg hg' hρ
  have h := congrArg (fun M : Matrix _ _ R => M.submatrix φ φ) hH
  simp only [submatrix_add, Pi.add_apply, submatrix_mul _ _ _ φ _ φ.bijective, submatrix_smul,
    Pi.smul_apply, submatrix_one_equiv] at h
  rwa [hblock] at h

end Family

end Dowlin
