/-
The reduction of the cone at a block of the family of a grid.
-/
import Canon.Lemmas.Dowlin.BlockShort
import Canon.Lemmas.Dowlin.Family.Retract
import Canon.Lemmas.Dowlin.GridConeMatrix

/-!
# Reduction of the cone at a block

The two explicit maps between the cone at a block and the reduced cone, on two copies of the
states through the block, are natural in the weights, so they commute with the intertwiners of the
other blocks and make the reduced cone a retract of the cone in the sense of families
(`Dowlin.BlockGrid.isRetraction_cone`).  The retracted family has the matrices of
`BlockAlgebra.smoothing` (`Dowlin.BlockGrid.reducedCone_mat`).

## Main declarations

* `Dowlin.BlockGrid.coneInclMatrix`, `Dowlin.BlockGrid.coneProjMatrix`,
  `Dowlin.BlockGrid.isRetraction_cone`.
* `Dowlin.BlockGrid.reducedCone`, `Dowlin.BlockGrid.reducedCone_mat`.
-/

open Finset Function Grid Matrix MvPolynomial

namespace BlockAlgebra.IsShort

variable {R : Type*} [CommRing R] {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] {B : BlockAlgebra R X Y} {N : ℕ} (hB : B.IsShort N) {κ : R} (hκ : 2 * κ = 1)
include hB hκ

/-- The projection is a left inverse of the inclusion, for the interpolated cone. -/
theorem coneProj_comp_coneIncl :
    (B.coneProj N ∘ₗ B.coneShear κ) ∘ₗ (B.coneShear (-κ) ∘ₗ B.coneIncl N) = LinearMap.id :=
  LinearMap.ext fun v => by
    simpa [interpolatedConeEquivalence] using (hB.interpolatedConeEquivalence hκ).invMap_toMap v

/-- The inclusion is a right inverse of the projection up to homotopy. -/
theorem exists_coneIncl_comp_coneProj :
    ∃ h : ((X × Y) × (X × Y)) →ₗ[R] (X × Y) × (X × Y),
      (B.coneShear (-κ) ∘ₗ B.coneIncl N) ∘ₗ (B.coneProj N ∘ₗ B.coneShear κ) - LinearMap.id =
        h ∘ₗ B.interpolatedCone κ + B.interpolatedCone κ ∘ₗ h :=
  ⟨(hB.interpolatedConeEquivalence hκ).homotopy', LinearMap.ext fun v => by
    have h := (hB.interpolatedConeEquivalence hκ).toMap_invMap v
    simp only [interpolatedConeEquivalence, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.id_apply] at h ⊢
    linear_combination (norm := module) h⟩

/-- The interpolated cone between inclusion and projection is the reduced cone. -/
theorem coneProj_comp_interpolatedCone_comp_coneIncl :
    (B.coneProj N ∘ₗ B.coneShear κ) ∘ₗ B.interpolatedCone κ ∘ₗ
      (B.coneShear (-κ) ∘ₗ B.coneIncl N) = B.smoothing :=
  LinearMap.ext fun v => by
    have h := (hB.interpolatedConeEquivalence hκ).invMap_toMap (B.smoothing v)
    rw [← (hB.interpolatedConeEquivalence hκ).toMap_comm] at h
    simpa [interpolatedConeEquivalence] using h

end BlockAlgebra.IsShort

namespace Dowlin

namespace BlockGrid

variable {A : Type} [CommRing A] [Invertible (2 : A)] {n k m : ℕ} (G : BlockGrid A n k)
  {e : Fin k → Fin m} (he : Injective e) (S : SignAssignment n) (j : Fin k) (c : Fin m → Bool)

/-- A change of rings acts on the weights outside a block. -/
theorem comp_offBlock {P P' : Type} [CommRing P] [CommRing P'] (σ : P →+* P')
    (w : Fin n × Fin n → P) (z : Fin n × Fin n) : σ ∘ offBlock w z = offBlock (σ ∘ w) z := by
  funext x
  simp only [Function.comp_apply, offBlock, apply_ite σ, map_one]

/-- The substitution of zero at a block, on the weights. -/
theorem substVar_comp_pushWeight (i : Fin m) :
    (substVar i 0).toRingHom ∘ G.pushWeight e c =
      G.weightAt C G.mid (c ∘ e) ((substVar i 0).toRingHom ∘ X ∘ e) := by
  rw [pushWeight, map_weightAt]
  congr 1
  ext a
  simp

/-- The intertwiner at the block `i` on one copy of the states, seen from the block `j`. -/
noncomputable def otherGauge (i : Fin m) : Equiv.Perm (Fin n) → A :=
  if i = e j then fun _ => 1 else ((G.family S).push e he).gauge i

/-- The weights on the two sides of the substitution at `i` are balanced. -/
theorem otherGauge_balanced (i : Fin m) (r : EmptyRectB n) :
    (substVar i 0).toRingHom
        (cellWeight (offBlock (G.pushWeight e (update c i false)) (G.point j)) r.rect.chain) *
      C (G.otherGauge he S j i r.tgt) =
    C (G.otherGauge he S j i r.src) * cellWeight
        (offBlock ((substVar i 0).toRingHom ∘ G.pushWeight e (update c i true)) (G.point j))
        r.rect.chain := by
  rw [map_cellWeight, comp_offBlock, substVar_comp_pushWeight, substVar_comp_pushWeight]
  by_cases hi : ∃ t, t ≠ j ∧ e t = i
  · obtain ⟨t, ht, rfl⟩ := hi
    have hg : ∀ x, G.otherGauge he S j (e t) x =
        if x (G.point t).1 = (G.point t).2 then G.mid t else 1 := fun x => by
      simp only [otherGauge, if_neg (he.ne ht), Family.push, he.extend_apply]
      rfl
    have hv : (substVar (e t) (0 : MvPolynomial (Fin m) A)).toRingHom ∘ X ∘ e =
        update (X ∘ e) t 0 := by
      funext s
      rcases eq_or_ne s t with rfl | hs
      · simp
      · simp [hs, substVar_X_of_ne (he.ne hs)]
    rw [hv]
    let rest : Fin n × Fin n → MvPolynomial (Fin m) A := (C ∘ G.weight) *
      ∏ s ∈ univ.erase t, cornerWeight (G.point s) (choiceValues (c (e s)) (C (G.mid s)) (X (e s)))
    have hsplit : ∀ b, offBlock (G.weightAt C G.mid (update c (e t) b ∘ e) (update (X ∘ e) t 0))
        (G.point j) = cornerWeight (G.point t) (choiceValues b (C (G.mid t)) 0) *
          offBlock rest (G.point j) := by
      intro b
      funext x
      simp only [offBlock, Pi.mul_apply]
      split_ifs with hx
      · rw [G.cornerWeight_other j ht _ (Or.inl (mem_block_iff.1 hx).1), one_mul]
      · simp only [weightAt, Pi.mul_apply, Finset.prod_apply, rest,
          ← mul_prod_erase univ _ (mem_univ t), Function.comp_apply, update_self]
        rw [prod_congr rfl (g := fun s =>
          cornerWeight (G.point s) (choiceValues (c (e s)) (C (G.mid s)) (X (e s))) x) fun s hs => by
            rw [update_of_ne (he.ne (ne_of_mem_erase hs)), update_of_ne (ne_of_mem_erase hs),
              Function.comp_apply]]
        ring
    rw [hsplit, hsplit, cellWeight_mul, cellWeight_mul, cellWeight_cornerWeight G.two_le,
      cellWeight_cornerWeight G.two_le, hg, hg]
    have hb := congrArg (fun p : ℕ => (C (G.mid t) : MvPolynomial (Fin m) A) ^ p)
      (balance_at_point (G.point t) r)
    simp only [pow_add, pow_ite, pow_one, pow_zero] at hb
    simp only [choiceValues, cond_true, cond_false, add_zero, sub_zero, one_pow, one_mul, mul_one,
      apply_ite C, map_one]
    linear_combination -(cellWeight (offBlock rest (G.point j)) r.rect.chain) * hb
  · push Not at hi
    have hg : ∀ x, G.otherGauge he S j i x = 1 := by
      intro x
      simp only [otherGauge]
      split_ifs with h
      · rfl
      · simp only [Family.push]
        rw [extend_apply' _ _ _ fun ⟨t, ht⟩ => hi t (fun h' => h (by rw [← ht, h'])) ht]
    rw [hg, hg, map_one, mul_one, one_mul]
    congr 1
    refine G.offBlock_weightAt_congr C G.mid j (fun t ht => ?_) fun t _ => rfl
    simp [update_of_ne (hi t ht)]

/-- The matrix of the inclusion of the reduced cone. -/
noncomputable def coneInclMatrix (e : Fin k → Fin m) :
    Matrix (ThroughState (G.point j) ⊕ ThroughState (G.point j))
      (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)) (MvPolynomial (Fin m) A) :=
  coordMatrix (smoothingCoords (G.point j)) (coneCoords (G.point j))
    ((G.pushBlock S j c e).coneShear (-C ⅟2) ∘ₗ
      (G.pushBlock S j c e).coneIncl (Fintype.card (Equiv.Perm (Fin n))))

/-- The matrix of the projection to the reduced cone. -/
noncomputable def coneProjMatrix (e : Fin k → Fin m) :
    Matrix (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n))
      (ThroughState (G.point j) ⊕ ThroughState (G.point j)) (MvPolynomial (Fin m) A) :=
  coordMatrix (coneCoords (G.point j)) (smoothingCoords (G.point j))
    ((G.pushBlock S j c e).coneProj (Fintype.card (Equiv.Perm (Fin n))) ∘ₗ
      (G.pushBlock S j c e).coneShear (C ⅟2))

omit [Invertible (2 : A)] in
/-- Twice the half is one. -/
theorem two_mul_C_invOf_two [Invertible (2 : A)] :
    2 * (C ⅟2 : MvPolynomial (Fin m) A) = 1 := by
  rw [← map_ofNat (C : A →+* MvPolynomial (Fin m) A), ← C_mul, mul_invOf_self, C_1]

/-- A balanced rescaling carries the matrices of the natural maps of two block algebras to each
other. -/
theorem semiconj_coneMatrices {P P' : Type} [CommRing P] [CommRing P'] (σ : P →+* P')
    {z : Fin n × Fin n} (hn : 2 ≤ n) {w : Fin n × Fin n → P} {w' : Fin n × Fin n → P'}
    {g : Equiv.Perm (Fin n) → P'}
    (h : ∀ r : EmptyRectB n, σ (cellWeight (offBlock w z) r.rect.chain) * g r.tgt =
      g r.src * cellWeight (offBlock w' z) r.rect.chain)
    (hrow : ∀ i, i = z.2 ∨ i = predCircle z.2 → σ (rowProd z w i) = rowProd z w' i)
    (hcol : ∀ i, i = z.1 ∨ i = predCircle z.1 → σ (colProd z w i) = colProd z w' i)
    (N : ℕ) (t : P) :
    (diagonal (Sum.elim (fun y : ThroughState z => g y.1) fun y => g y.1) *
        coordMatrix (smoothingCoords z) (coneCoords z)
          ((blockAlgebra z S w' hn).coneShear (σ t) ∘ₗ (blockAlgebra z S w' hn).coneIncl N) =
      (coordMatrix (smoothingCoords z) (coneCoords z)
          ((blockAlgebra z S w hn).coneShear t ∘ₗ (blockAlgebra z S w hn).coneIncl N)).map σ *
        diagonal (Sum.elim g g)) ∧
    (diagonal (Sum.elim g g) *
        coordMatrix (coneCoords z) (smoothingCoords z)
          ((blockAlgebra z S w' hn).coneProj N ∘ₗ (blockAlgebra z S w' hn).coneShear (σ t)) =
      (coordMatrix (coneCoords z) (smoothingCoords z)
          ((blockAlgebra z S w hn).coneProj N ∘ₗ (blockAlgebra z S w hn).coneShear t)).map σ *
        diagonal (Sum.elim (fun y : ThroughState z => g y.1) fun y => g y.1)) := by
  obtain ⟨f, h₁, h₂⟩ : ∃ f : BlockAlgebra.Hom σ (blockAlgebra z S w hn) (blockAlgebra z S w' hn),
      (∀ v, f.onSmoothing (smoothingCoords z v) = smoothingCoords z fun x =>
        σ (v x) * Sum.elim (fun y : ThroughState z => g y.1) (fun y => g y.1) x) ∧
      ∀ v, f.onCone (coneCoords z v) = coneCoords z fun x => σ (v x) * Sum.elim g g x :=
    ⟨blockAlgebraHom σ S z hn h hrow hcol, gaugeMap_smoothingCoords z σ g,
      gaugeMap_coneCoords z σ g⟩
  generalize blockAlgebra z S w hn = B, blockAlgebra z S w' hn = B' at f h₁ h₂ ⊢
  have h₃ : ∀ v, f.onCone ((B.coneShear t ∘ₗ
      B.coneIncl N) v) = (B'.coneShear (σ t) ∘ₗ
        B'.coneIncl N) (f.onSmoothing v) := fun v => by
    rw [LinearMap.comp_apply, f.coneShear, f.coneIncl, LinearMap.comp_apply]
  have h₄ : ∀ v, f.onSmoothing ((B.coneProj N ∘ₗ
      B.coneShear t) v) = (B'.coneProj N ∘ₗ
        B'.coneShear (σ t)) (f.onCone v) := fun v => by
    rw [LinearMap.comp_apply, f.coneProj, f.coneShear, LinearMap.comp_apply]
  have e₁ := coordMatrix_semiconj (smoothingCoords z) (coneCoords z) σ
    (eN := smoothingCoords z) (eN' := coneCoords z) (T := f.onSmoothing) (T' := f.onCone) h₁ h₂ h₃
  have e₂ := coordMatrix_semiconj (coneCoords z) (smoothingCoords z) σ
    (eN := coneCoords z) (eN' := smoothingCoords z) (T := f.onCone) (T' := f.onSmoothing) h₂ h₁ h₄
  exact ⟨e₁, e₂⟩

omit [Invertible (2 : A)] in
/-- A map that a substitution and a rescaling carry to the same one intertwines. -/
theorem intertwine_of_semiconj {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] {i : Fin m} {gι : ι → MvPolynomial (Fin m) A}
    {gι' : ι' → MvPolynomial (Fin m) A} {Mf Mt M' : Matrix ι ι' (MvPolynomial (Fin m) A)}
    (ht : Mt.map (substVar i 0) = M')
    (hf : diagonal gι * M' = Mf.map (substVar i 0) * diagonal gι') :
    diagonal gι * Mt.map (substVar i 0) = Mf.map (substVar i 0) * diagonal gι' := by
  rw [ht, hf]

/-- The inclusion and the projection intertwine. -/
theorem intertwine_coneMatrices (i : Fin m) :
    (diagonal (fun x => (C (Sum.elim (fun y => G.otherGauge he S j i y.1)
        (fun y => G.otherGauge he S j i y.1) x) : MvPolynomial (Fin m) A)) *
      (G.coneInclMatrix S j (update c i true) e).map (substVar i 0) =
    (G.coneInclMatrix S j (update c i false) e).map (substVar i 0) *
      diagonal (fun x => C (Sum.elim (G.otherGauge he S j i) (G.otherGauge he S j i) x))) ∧
    (diagonal (fun x => (C (Sum.elim (G.otherGauge he S j i) (G.otherGauge he S j i) x) :
        MvPolynomial (Fin m) A)) *
      (G.coneProjMatrix S j (update c i true) e).map (substVar i 0) =
    (G.coneProjMatrix S j (update c i false) e).map (substVar i 0) *
      diagonal (fun x => C (Sum.elim (fun y => G.otherGauge he S j i y.1)
        (fun y => G.otherGauge he S j i y.1) x))) := by
  set σ := (substVar i (0 : MvPolynomial (Fin m) A)).toRingHom with hσ
  have hk : σ (C ⅟2) = C ⅟2 := substVar_C _ _ _
  have hk' : σ (-C ⅟2) = -C ⅟2 := by rw [map_neg, hk]
  have hone : ∀ a, σ (C a) = C a := fun a => substVar_C _ _ _
  have hrow : ∀ b a, a = (G.point j).2 ∨ a = predCircle (G.point j).2 →
      σ (rowProd (G.point j) (G.pushWeight e (update c i b)) a) =
        rowProd (G.point j) (σ ∘ G.pushWeight e (update c i true)) a := fun b a ha => by
    have h : a ∈ pointRows (G.point j) := by simpa [pointRows] using ha
    rw [hσ, substVar_comp_pushWeight, pushWeight, G.rowProd_weightAt _ _ _ h,
      G.rowProd_weightAt _ _ _ h, ← hσ, hone]
  have hcol : ∀ b a, a = (G.point j).1 ∨ a = predCircle (G.point j).1 →
      σ (colProd (G.point j) (G.pushWeight e (update c i b)) a) =
        colProd (G.point j) (σ ∘ G.pushWeight e (update c i true)) a := fun b a ha => by
    have h : a ∈ pointCols (G.point j) := by simpa [pointCols] using ha
    rw [hσ, substVar_comp_pushWeight, pushWeight, G.colProd_weightAt _ _ _ h,
      G.colProd_weightAt _ _ _ h, ← hσ, hone]
  have hplain : ∀ r : EmptyRectB n,
      σ (cellWeight (offBlock (G.pushWeight e (update c i true)) (G.point j)) r.rect.chain) * 1 =
        1 * cellWeight (offBlock (σ ∘ G.pushWeight e (update c i true)) (G.point j))
          r.rect.chain := fun r => by
    rw [mul_one, one_mul, map_cellWeight, comp_offBlock]
  have t := fun s => semiconj_coneMatrices S σ G.two_le (g := fun _ => 1) hplain (hrow true)
    (hcol true) (Fintype.card (Equiv.Perm (Fin n))) s
  have f := fun s => semiconj_coneMatrices S σ G.two_le
    (g := fun x => C (G.otherGauge he S j i x)) (G.otherGauge_balanced he S j c i) (hrow false)
    (hcol false) (Fintype.card (Equiv.Perm (Fin n))) s
  simp only [Sum.elim_lam_const_lam_const, diagonal_one, Matrix.one_mul, Matrix.mul_one] at t
  have hc : ∀ {α β : Type} (u : α → A) (v : β → A),
      (fun x => (C (Sum.elim u v x) : MvPolynomial (Fin m) A)) =
        Sum.elim (fun x => C (u x)) fun x => C (v x) := fun u v => Sum.comp_elim C u v
  rw [hc, hc]
  refine ⟨intertwine_of_semiconj ?_ ((f (-C ⅟2)).1), intertwine_of_semiconj ?_ ((f (C ⅟2)).2)⟩
  · exact ((t (-C ⅟2)).1).symm
  · exact ((t (C ⅟2)).2).symm

include he in
/-- The composites of the two matrices are the identity and homotopic to it. -/
theorem exists_homotopy_coneMatrices :
    G.coneInclMatrix S j c e * G.coneProjMatrix S j c e = 1 ∧
      ∃ h, G.coneProjMatrix S j c e * G.coneInclMatrix S j c e - 1 =
        (((G.family S).push e he).cone ⅟2 (e j)).mat c * h +
          h * (((G.family S).push e he).cone ⅟2 (e j)).mat c := by
  have hB := blockAlgebra_isShort (G.point j) S (G.pushWeight e c) G.two_le
  constructor
  · rw [coneInclMatrix, coneProjMatrix, ← coordMatrix_comp, ← coordMatrix_id (smoothingCoords _)]
    exact congrArg _ (hB.coneProj_comp_coneIncl two_mul_C_invOf_two)
  · obtain ⟨h, hh⟩ := hB.exists_coneIncl_comp_coneProj (two_mul_C_invOf_two (A := A) (m := m))
    refine ⟨coordMatrix (coneCoords (G.point j)) (coneCoords (G.point j)) h, ?_⟩
    rw [coneInclMatrix, coneProjMatrix, ← coordMatrix_comp, G.cone_mat_eq_coordMatrix he S j c,
      ← coordMatrix_comp, ← coordMatrix_comp, ← coordMatrix_id (coneCoords _), ← coordMatrix_sub,
      ← coordMatrix_add]
    exact congrArg _ hh

/-- The intertwiners of the reduced cone. -/
noncomputable def reducedGauge (i : Fin m) :
    ThroughState (G.point j) ⊕ ThroughState (G.point j) → A :=
  Sum.elim (fun y => G.otherGauge he S j i y.1) fun y => G.otherGauge he S j i y.1

/-- **The reduced cone is a retract of the cone.** -/
theorem isRetraction_cone :
    Family.IsRetraction (((G.family S).push e he).cone ⅟2 (e j))
      (fun c => G.coneInclMatrix S j c e) (fun c => G.coneProjMatrix S j c e)
      (G.reducedGauge he S j) where
  mul_eq_one c := (G.exists_homotopy_coneMatrices he S j c).1
  exists_homotopy c := (G.exists_homotopy_coneMatrices he S j c).2
  intertwine_incl c i := (G.intertwine_coneMatrices he S j c i).1
  intertwine_proj c i := (G.intertwine_coneMatrices he S j c i).2

/-- **The reduced cone at a block**, a family in the other blocks. -/
noncomputable def reducedCone :
    Family A m (ThroughState (G.point j) ⊕ ThroughState (G.point j)) :=
  (((G.family S).push e he).cone ⅟2 (e j)).retract (G.isRetraction_cone he S j)

/-- **The matrices of the reduced cone.** -/
theorem reducedCone_mat :
    (G.reducedCone he S j).mat c = coordMatrix (smoothingCoords (G.point j))
      (smoothingCoords (G.point j)) (G.pushBlock S j c e).smoothing := by
  show G.coneInclMatrix S j c e * (((G.family S).push e he).cone ⅟2 (e j)).mat c *
    G.coneProjMatrix S j c e = _
  rw [G.cone_mat_eq_coordMatrix he S j c, coneInclMatrix, coneProjMatrix, ← coordMatrix_comp,
    ← coordMatrix_comp]
  exact congrArg _ ((blockAlgebra_isShort (G.point j) S (G.pushWeight e c)
    G.two_le).coneProj_comp_interpolatedCone_comp_coneIncl two_mul_C_invOf_two)

end BlockGrid

end Dowlin
