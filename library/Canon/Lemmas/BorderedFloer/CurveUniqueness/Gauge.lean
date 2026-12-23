/-
Changes of basis between band structures.
-/
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Bands

/-!
# Gauge equivalent band structures

A linear equivalence of the vectors of two band structures that carries crossings to crossings,
keeping the sides of the ends, and commutes with the maps along the arcs gives an isomorphism of
the type D structures.  Rotations, reversals and changes of basis of decorated words, and the
passage from several parallel words to the sum of their local systems, are of this kind.

## Main statements

* `BorderedFloer.CurveUniqueness.Bands.isHomotopyEquivalent_of_gauge`: band structures related by
  such an equivalence are homotopy equivalent.
* `BorderedFloer.CurveUniqueness.δ_mul_δ_of_push`: a matrix whose action squares to zero squares to
  zero.
-/

noncomputable section

namespace BorderedFloer.CurveUniqueness

open TorusAlgebra CurveClassification

variable {G G' : Type*} [Fintype G] [Fintype G'] [DecidableEq G] [DecidableEq G']

omit [Fintype G'] [DecidableEq G'] in
/-- A matrix over the torus algebra is determined by its action on basis vectors. -/
theorem matrix_ext_push {A B : Matrix G G' torusSubalgebra}
    (h : ∀ k a, push A (Pi.single k (Pi.single a 1)) = push B (Pi.single k (Pi.single a 1))) :
    A = B := by
  have key : ∀ (C : Matrix G G' torusSubalgebra) k a l z,
      push C (Pi.single k (Pi.single a 1)) l z = (C a z).1 k l := fun C k a l z => by
    simp [push, Pi.single_apply, ite_apply, Finset.sum_ite_eq']
  refine Matrix.ext fun a z => Subtype.ext (Matrix.ext fun k l => ?_)
  rw [← key A, ← key B, h k a]

omit [DecidableEq G] in
/-- A matrix whose action squares to zero on basis vectors squares to zero. -/
theorem δ_mul_δ_of_push [DecidableEq G] {A : Matrix G G torusSubalgebra}
    (h : ∀ k a, push A (push A (Pi.single k (Pi.single a 1))) = 0) : A * A = 0 :=
  matrix_ext_push fun k a => by
    rw [push_mul, h k a]
    funext l z
    simp [push]

omit [DecidableEq G] [Fintype G'] [DecidableEq G'] in
/-- A matrix acts linearly. -/
theorem push_sum {ι : Type*} (s : Finset ι) (A : Matrix G G' torusSubalgebra)
    (v : ι → Fin 4 → G → ZMod 2) : push A (∑ i ∈ s, v i) = ∑ i ∈ s, push A (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => funext l z; simp [push]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Bands.push_add_right, ih]

omit [DecidableEq G'] in
/-- The identity morphism does nothing to a compatible matrix on its left. -/
theorem idMatrix_mul [DecidableEq G'] {N : TypeD G} {N' : TypeD G'}
    {A : Matrix G G' torusSubalgebra} (hA : N.IsCompatible N' A) : N.idMatrix * A = A :=
  Matrix.ext fun a b => by
    rw [TypeD.idMatrix, Matrix.diagonal_mul, ← hA a b, ← mul_assoc, ← mul_assoc]
    congr 2
    generalize N.idem a = i
    revert i; decide

omit [DecidableEq G'] in
/-- The identity morphism does nothing to a compatible matrix on its right. -/
theorem mul_idMatrix [DecidableEq G'] {N : TypeD G} {N' : TypeD G'}
    {A : Matrix G G' torusSubalgebra} (hA : N.IsCompatible N' A) : A * N'.idMatrix = A :=
  Matrix.ext fun a b => by
    rw [TypeD.idMatrix, Matrix.mul_diagonal, ← hA a b, mul_assoc]
    congr 1
    generalize N'.idem b = i
    revert i; decide

namespace Bands

variable {N : TypeD G} {N' : TypeD G'} (B : Bands N) (B' : Bands N')

/-- The vector with a basis vector as its one part is a basis vector. -/
theorem single_piSingle (x : B.Crossing) (i : Fin (B.dim x)) :
    B.single x (Pi.single i 1) = (Pi.single (B.gen ⟨x, i⟩) 1 : G → ZMod 2) := by
  refine B.ext_part fun y => ?_
  rcases eq_or_ne y x with rfl | hy
  · rw [B.part_single_self]
    funext j
    simp only [part, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Sigma.mk.injEq,
      heq_eq_eq, true_and]
  · rw [B.part_single_ne hy]
    funext j
    simp [part, hy]

/-- The image of a vector with one part at an end: the arc carries it if it goes up. -/
theorem push_single (e : B.End) (u : Fin (B.dim e.1) → ZMod 2) :
    push N.δ (Pi.single (B.side e) (B.single e.1 u)) =
      if B.side e < B.side (B.link e) then
        Pi.single (B.side (B.link e)) (B.single (B.link e).1 (B.transport e (B.link e) u))
      else 0 := by
  funext l
  refine B.ext_part fun c => ?_
  by_cases hc : ∃ d : B.End, d.1 = c ∧ B.side d = l
  · obtain ⟨d, rfl, rfl⟩ := hc
    rw [B.part_push]
    by_cases hd : d = B.link e
    · subst hd
      have hlink : B.side (B.link (B.link e)) = B.side e := by rw [B.link_link]
      rw [hlink]
      split_ifs with hlt
      · rw [Pi.single_eq_same]
        have key : ∀ e', e' = e → B.transport e' (B.link e) (B.part (B.single e.1 u) e'.1) =
            B.transport e (B.link e) u := by
          rintro e' rfl
          rw [B.part_single_self]
        rw [Pi.single_eq_same, B.part_single_self]
        exact key _ (B.link_link e)
      · rfl
    · have hnd : B.link d ≠ e := fun h => hd (by rw [← h, B.link_link])
      have h0 : B.part (Pi.single (M := fun _ : Fin 4 => G → ZMod 2) (B.side e) (B.single e.1 u)
          (B.side (B.link d))) (B.link d).1 = 0 := by
        by_cases hs : B.side (B.link d) = B.side e
        · rw [hs, Pi.single_eq_same]
          exact B.part_single_ne (fun h => hnd (B.eq_of_side_eq h hs)) u
        · rw [Pi.single_eq_of_ne hs]
          rfl
      rw [h0, map_zero, ite_self]
      split_ifs with hlt
      · by_cases hs : B.side d = B.side (B.link e)
        · rw [hs, Pi.single_eq_same]
          exact (B.part_single_ne (fun h => hd (B.eq_of_side_eq h hs)) _).symm
        · rw [Pi.single_eq_of_ne hs]
          rfl
      · rfl
  · have h0 : ∀ w, IsOnSide N.idem l w → B.part w c = 0 := fun w hw =>
      not_not.1 fun h => hc (B.exists_end hw h)
    rw [h0 _ (isOnSide_push _ l)]
    refine (h0 _ ?_).symm
    split_ifs with hlt
    · by_cases hs : l = B.side (B.link e)
      · rw [hs, Pi.single_eq_same]
        exact B.isOnSide_single (B.link e) _
      · rw [Pi.single_eq_of_ne hs]
        exact fun _ h => absurd rfl h
    · exact fun _ h => absurd rfl h

include B in
/-- Gauge equivalent band structures are homotopy equivalent: the linear equivalence `Ψ` carries
the part at the crossing of an end `e` to the crossing of the end `τ e` on the same side and
commutes with the maps along the arcs. -/
theorem isHomotopyEquivalent_of_gauge (Ψ : (G → ZMod 2) ≃ₗ[ZMod 2] (G' → ZMod 2))
    (τ : B.End → B'.End) (hside : ∀ e, B'.side (τ e) = B.side e)
    (hlink : ∀ e, τ (B.link e) = B'.link (τ e))
    (hlocal : ∀ e u, Ψ (B.single e.1 u) =
      B'.single (τ e).1 (B'.part (Ψ (B.single e.1 u)) (τ e).1))
    (htransport : ∀ e u, Ψ (B.single (B.link e).1 (B.transport e (B.link e) u)) =
      B'.single (B'.link (τ e)).1
        (B'.transport (τ e) (B'.link (τ e)) (B'.part (Ψ (B.single e.1 u)) (τ e).1))) :
    N.IsHomotopyEquivalent N' := by
  classical
  -- the matrices of the two directions
  let f : Matrix G G' torusSubalgebra := fun a z =>
    if Ψ (Pi.single a 1) z = 1 then ι (N.idem a) else 0
  let g : Matrix G' G torusSubalgebra := fun z a =>
    if Ψ.symm (Pi.single z 1) a = 1 then ι (N.idem a) else 0
  have hbit : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  have hidem : ∀ a z, Ψ (Pi.single a 1) z ≠ 0 → N'.idem z = N.idem a := by
    intro a z hne
    obtain ⟨⟨x, i⟩, rfl⟩ := B.gen.surjective a
    have ha := B.single_piSingle x i
    have h1 := hlocal (x, false) (Pi.single i 1)
    rw [ha] at h1
    obtain ⟨⟨x', i'⟩, rfl⟩ := B'.gen.surjective z
    obtain rfl : x' = (τ (x, false)).1 := by
      by_contra hx
      rw [h1] at hne
      exact hne (congrFun (B'.part_single_ne hx _) i')
    rw [B'.idem_gen_side (τ (x, false)), hside, ← B.idem_gen x i]
  have hΨ : ∀ (w : G → ZMod 2) z, Ψ w z = ∑ a, w a * Ψ (Pi.single a 1) z := by
    intro w z
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp [map_sum, map_smul, Finset.sum_apply]
  have hΨ' : ∀ (w : G' → ZMod 2) a, Ψ.symm w a = ∑ z, w z * Ψ.symm (Pi.single z 1) a := by
    intro w a
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp [map_sum, map_smul, Finset.sum_apply]
  have hidem' : ∀ z a, Ψ.symm (Pi.single z 1) a ≠ 0 → N'.idem z = N.idem a := by
    -- the part of `Ψ` that keeps the idempotent is all of it
    intro z a hne
    by_contra hbad
    apply hne
    let w : G → ZMod 2 := fun b => if N.idem b = N'.idem z then Ψ.symm (Pi.single z 1) b else 0
    have hw : Ψ w = Pi.single z 1 := by
      funext y
      have h1 := congrFun (Ψ.apply_symm_apply (Pi.single z 1)) y
      rw [hΨ] at h1
      rw [hΨ]
      by_cases hy : N'.idem y = N'.idem z
      · rw [← h1]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : N.idem b = N'.idem z
        · simp only [w, if_pos hb]
        · have : Ψ (Pi.single b 1) y = 0 :=
            not_not.1 fun h => hb ((hidem b y h).symm.trans hy)
          simp [this]
      · have hyz : y ≠ z := fun h => hy (h ▸ rfl)
        rw [Pi.single_eq_of_ne hyz]
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hb : N.idem b = N'.idem z
        · have : Ψ (Pi.single b 1) y = 0 :=
            not_not.1 fun h => hy ((hidem b y h).trans hb)
          simp [this]
        · simp [w, if_neg hb]
    rw [← congrArg Ψ.symm hw, Ψ.symm_apply_apply]
    simp [w, Ne.symm hbad]
  have hf : N.IsCompatible N' f := fun a z => by
    simp only [f]
    rcases hbit (Ψ (Pi.single a 1) z) with h | h
    · simp [h]
    · rw [if_pos h, hidem a z (by simp [h])]
      generalize N.idem a = i
      revert i; decide
  have hg : N'.IsCompatible N g := fun z a => by
    simp only [g]
    rcases hbit (Ψ.symm (Pi.single z 1) a) with h | h
    · simp [h]
    · rw [if_pos h, hidem' z a (by simp [h])]
      generalize N.idem a = i
      revert i; decide
  have hfp : ∀ (v : Fin 4 → G → ZMod 2) l, IsOnSide N.idem l (v l) → push f v l = Ψ (v l) := by
    intro v l hv
    funext z
    rw [hΨ, push, Finset.sum_eq_single l (fun k _ hk => ?_) (by simp)]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rcases hbit (v l a) with h | h
      · simp [h]
      rcases hbit (Ψ (Pi.single a 1) z) with h' | h'
      · simp [f, h']
      · simp only [f, if_pos h', h', coe_ι_apply]
        simp [hv a (by simp [h])]
    · refine Finset.sum_eq_zero fun a _ => ?_
      simp only [f]
      split_ifs with h'
      · simp [coe_ι_apply, hk]
      · simp
  have hd : N.δ * f = f * N'.δ := by
    refine matrix_ext_push fun k a => ?_
    rw [push_mul, push_mul]
    obtain ⟨⟨x, i⟩, rfl⟩ := B.gen.surjective a
    have ha := B.single_piSingle x i
    by_cases hk : sideIdem k = N.idem (B.gen ⟨x, i⟩)
    · have hon : IsOnSide N.idem k (B.single x (Pi.single i 1)) := fun c hc => by
        rw [ha] at hc
        obtain rfl : c = B.gen ⟨x, i⟩ := by
          by_contra h
          exact hc (Pi.single_eq_of_ne h _)
        exact hk.symm
      have hne : B.part (B.single x (Pi.single i 1)) x ≠ 0 := fun h => by
        rw [B.part_single_self] at h
        simpa using congrFun h i
      obtain ⟨e, rfl, rfl⟩ := B.exists_end hon hne
      rw [← ha]
      have h1 : push f (Pi.single (B.side e) (B.single e.1 (Pi.single i 1))) =
          Pi.single (B.side e) (Ψ (B.single e.1 (Pi.single i 1))) := by
        funext l
        rcases eq_or_ne l (B.side e) with rfl | hl
        · rw [hfp _ _ (by rw [Pi.single_eq_same]; exact B.isOnSide_single e _), Pi.single_eq_same,
            Pi.single_eq_same]
        · rw [hfp _ _ (by rw [Pi.single_eq_of_ne hl]; exact fun _ h => absurd rfl h),
            Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl, map_zero]
      rw [h1, hlocal, ← hside, B'.push_single, hside, ← hlink, hside, B.push_single]
      split_ifs with hlt
      · funext l
        rcases eq_or_ne l (B.side (B.link e)) with rfl | hl
        · rw [hfp _ _ (by rw [Pi.single_eq_same]; exact B.isOnSide_single (B.link e) _),
            Pi.single_eq_same, Pi.single_eq_same, htransport, hlink]
        · rw [hfp _ _ (by rw [Pi.single_eq_of_ne hl]; exact fun _ h => absurd rfl h),
            Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl, map_zero]
      · funext l z
        simp [push]
    · -- both actions vanish on a side of the wrong parity
      have h0 : ∀ {H : Type _} [Fintype H] [DecidableEq H] (A : Matrix G H torusSubalgebra),
          (∀ z l, (A (B.gen ⟨x, i⟩) z).1 k l = 0) →
            push A (Pi.single k (Pi.single (B.gen ⟨x, i⟩) 1)) = 0 := by
        intro H _ _ A hA
        funext l z
        simp [push, Pi.single_apply, ite_apply, Finset.sum_ite_eq', hA]
      rw [← push_mul, ← push_mul]
      have hz : ∀ {H : Type _} [Fintype H] [DecidableEq H] (j : H → ZMod 2)
          (A : Matrix G H torusSubalgebra), (∀ b z, ι (N.idem b) * A b z * ι (j z) = A b z) →
          push A (Pi.single k (Pi.single (B.gen ⟨x, i⟩) 1)) = 0 := fun j A hA =>
        h0 A fun z l => by rw [← hA, coe_ι_mul_mul_ι_apply, if_neg fun h => hk h.1]
      rw [hz _ _ (isCompatible_mul isCompatible_δ hf), hz _ _ (isCompatible_mul hf isCompatible_δ)]
  have hfg : f * g = N.idMatrix := by
    refine eq_of_cornerMatrix_eq (isCompatible_mul hf hg) isCompatible_idMatrix ?_
    ext p q
    obtain ⟨⟨a, k⟩, hp⟩ := p
    obtain ⟨⟨b, l⟩, hq⟩ := q
    simp only [cornerMatrix, coe_mul_matrix_apply]
    have h1 : (N.idMatrix a b).1 k l = if k = l then (Pi.single a 1 : G → ZMod 2) b else 0 := by
      rcases eq_or_ne b a with rfl | hab
      · simp [TypeD.idMatrix, coe_ι_apply, ← hp]
      · simp [TypeD.idMatrix, Matrix.diagonal_apply_ne _ hab.symm, Pi.single_eq_of_ne hab]
    rw [h1, ← Ψ.symm_apply_apply (Pi.single a 1), hΨ']
    simp only [f, g]
    have hsum : ∀ y, (∑ m, ((if Ψ (Pi.single a 1) y = 1 then ι (N.idem a) else 0)).1 k m *
        ((if Ψ.symm (Pi.single y 1) b = 1 then ι (N.idem b) else 0)).1 m l) =
        if k = l then Ψ (Pi.single a 1) y * Ψ.symm (Pi.single y 1) b else 0 := by
      intro y
      rcases hbit (Ψ (Pi.single a 1) y) with h | h
      · simp [h]
      rcases hbit (Ψ.symm (Pi.single y 1) b) with h' | h'
      · simp [h, h']
      rw [if_pos h, if_pos h', h, h', Finset.sum_eq_single k (fun m _ hm => by
        simp [coe_ι_apply, hm.symm]) (by simp)]
      by_cases hkl : k = l
      · subst hkl
        have hab : N.idem a = N.idem b :=
          (hidem a y (by simp [h])).symm.trans (hidem' y b (by simp [h']))
        simp [coe_ι_apply, ← hp, hab]
      · simp [coe_ι_apply, hkl]
    simp only [hsum]
    split_ifs <;> simp
  have hgf : g * f = N'.idMatrix := by
    refine eq_of_cornerMatrix_eq (isCompatible_mul hg hf) isCompatible_idMatrix ?_
    ext p q
    obtain ⟨⟨a, k⟩, hp⟩ := p
    obtain ⟨⟨b, l⟩, hq⟩ := q
    simp only [cornerMatrix, coe_mul_matrix_apply]
    have h1 : (N'.idMatrix a b).1 k l = if k = l then (Pi.single a 1 : G' → ZMod 2) b else 0 := by
      rcases eq_or_ne b a with rfl | hab
      · simp [TypeD.idMatrix, coe_ι_apply, ← hp]
      · simp [TypeD.idMatrix, Matrix.diagonal_apply_ne _ hab.symm, Pi.single_eq_of_ne hab]
    rw [h1, ← Ψ.apply_symm_apply (Pi.single a 1), hΨ]
    simp only [f, g]
    have hsum : ∀ y, (∑ m, ((if Ψ.symm (Pi.single a 1) y = 1 then ι (N.idem y) else 0)).1 k m *
        ((if Ψ (Pi.single y 1) b = 1 then ι (N.idem y) else 0)).1 m l) =
        if k = l then Ψ.symm (Pi.single a 1) y * Ψ (Pi.single y 1) b else 0 := by
      intro y
      rcases hbit (Ψ.symm (Pi.single a 1) y) with h | h
      · simp [h]
      rcases hbit (Ψ (Pi.single y 1) b) with h' | h'
      · simp [h, h']
      have hky : sideIdem k = N.idem y := hp.symm.trans (hidem' a y (by simp [h]))
      rw [if_pos h, if_pos h', h, h', Finset.sum_eq_single k (fun m _ hm => by
        simp [coe_ι_apply, hm.symm]) (by simp)]
      by_cases hkl : k = l
      · subst hkl
        simp [coe_ι_apply, hky]
      · simp [coe_ι_apply, hkl]
    simp only [hsum]
    split_ifs <;> simp
  have hdg : N'.δ * g = g * N.δ := by
    calc N'.δ * g = g * f * (N'.δ * g) := by
          rw [hgf, ← Matrix.mul_assoc, idMatrix_mul isCompatible_δ]
      _ = g * (N.δ * f) * g := by rw [hd]; simp only [Matrix.mul_assoc]
      _ = g * N.δ * N.idMatrix := by rw [← hfg]; simp only [Matrix.mul_assoc]
      _ = g * N.δ := mul_idMatrix (isCompatible_mul hg isCompatible_δ)
  refine ⟨f, g, 0, 0, hf, hg, fun a b => by simp, fun a b => by simp, ?_, ?_, ?_, ?_⟩
  · rw [hd]; exact Matrix.ext fun a b => Subtype.ext (Matrix.ext fun k l =>
      CharTwo.add_self_eq_zero _)
  · rw [hdg]; exact Matrix.ext fun a b => Subtype.ext (Matrix.ext fun k l =>
      CharTwo.add_self_eq_zero _)
  · simp [hfg]
  · simp [hgf]

end Bands

end BorderedFloer.CurveUniqueness
