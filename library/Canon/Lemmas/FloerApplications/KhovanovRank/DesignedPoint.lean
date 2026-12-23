/-
Lemmas only: the maps of the weights of a designed grid to its circles and their points.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.CirclePin
import Canon.Lemmas.FloerApplications.KhovanovRank.DesignedRing
import Canon.Lemmas.FloerApplications.KhovanovRank.EdgeGauge

/-!
# The circles and the points of the weights of the designed grid

At a state the weights of the arcs map to the variables of the circles other than the marked one,
plus `T` at the odd arcs (`Grid.BraidGrid.exists_stateMap`).  They also map to polynomials in the
arcs with the same values at all points missing the marked circle
(`Grid.BraidGrid.exists_pointArcs`), so the ideal of these points is the preimage of the
relations of the deformed circles (`Grid.BraidGrid.pointIdeal_eq_comap`).

## Main declarations

* `Grid.BraidGrid.parityBit`, `Grid.BraidGrid.stateCircle`, `Grid.BraidGrid.exists_stateMap`,
  `Grid.BraidGrid.adjoin_arcVar`, `Grid.BraidGrid.X_mem_span_pinMap_arcVar`.
* `Grid.BraidGrid.exists_pointArcs`, `Grid.BraidGrid.pointIdeal_eq_comap`.
-/

open Finset Function MvPolynomial FarFloer.KhovanovRank

namespace Grid

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))
  (p : (Braid.closureDiagram (flipWord w)).Edge)

/-- Whether an arc is odd. -/
noncomputable def parityBit (e : (Braid.closureDiagram (flipWord w)).Edge) : Bool :=
  decide (arcParity w p e = 1)

/-- The parity times a value. -/
theorem arcParity_smul {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (e : (Braid.closureDiagram (flipWord w)).Edge) (a : M) :
    arcParity w p e • a = if parityBit w p e then a else 0 := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h (arcParity w p e) with h | h <;> simp [parityBit, h]

/-- The two positions of a letter differ in parity. -/
theorem parityBit_hi (t : Fin w.length) {d d' : ℕ} (hd : d ≤ w.length) (hd' : d' ≤ w.length) :
    parityBit w p (arcAtHeight w (hi w t) d) = !parityBit w p (arcAtHeight w (lo w t) d') := by
  have h : ∀ z z' : ZMod 2, decide (z + 1 + z' = 1) = !decide (z + z' = 1) := by decide
  simp only [parityBit, arcParity_arcAtHeight w p hd, arcParity_arcAtHeight w p hd']
  rw [show ((hi w t).val : ZMod 2) = (lo w t).val + 1 by simp [lo, hi]]
  exact h _ _

variable (s : (Braid.closureDiagram (flipWord w)).State)

/-- The circle of an arc, `none` for the marked one. -/
noncomputable def stateCircle (e : (Braid.closureDiagram (flipWord w)).Edge) :
    Option {c : (Braid.closureDiagram (flipWord w)).Circle s //
      c ≠ (Braid.closureDiagram (flipWord w)).circleOf s p} := by
  classical exact
    if h : (Braid.closureDiagram (flipWord w)).circleOf s e =
      (Braid.closureDiagram (flipWord w)).circleOf s p then none else some ⟨_, h⟩

/-- The circle of the marked arc. -/
theorem stateCircle_self : stateCircle w p s p = none := by
  simp [stateCircle]

/-- Two arcs have the same circle exactly when they lie on the same circle. -/
theorem stateCircle_eq_iff {e e' : (Braid.closureDiagram (flipWord w)).Edge} :
    stateCircle w p s e = stateCircle w p s e' ↔
      (Braid.closureDiagram (flipWord w)).circleOf s e =
        (Braid.closureDiagram (flipWord w)).circleOf s e' := by
  unfold stateCircle
  split_ifs with h h' h'
  · exact iff_of_true rfl (h.trans h'.symm)
  · exact iff_of_false (by simp) fun e => h' (e.symm.trans h)
  · exact iff_of_false (by simp) fun e => h (e.trans h')
  · simp

/-- Every circle has an arc. -/
theorem stateCircle_surjective : Surjective (stateCircle w p s) := by
  rintro (_ | ⟨c, hc⟩)
  · exact ⟨p, stateCircle_self w p s⟩
  obtain ⟨e, rfl⟩ : ∃ e, (Braid.closureDiagram (flipWord w)).circleOf s e = c :=
    (Braid.closureDiagram (flipWord w)).circleOf_surjective s c
  exact ⟨e, dif_neg hc⟩

/-- **The weights generate.** -/
theorem adjoin_arcVar :
    Algebra.adjoin (ZMod 2) (insert (X none) (Set.range (arcVar w p))) = ⊤ := by
  rw [eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨_ | i, rfl⟩
  · exact Algebra.subset_adjoin (Set.mem_insert _ _)
  · exact Algebra.span_le_adjoin (ZMod 2) _
      (Submodule.span_mono (Set.subset_insert _ _) (X_mem_span_arcVar w p i))

/-- **The map of a state to the variables of its circles.** -/
theorem exists_stateMap :
    ∃ ψ : MvPolynomial (Option (Fin (arcRank w p))) (ZMod 2) →ₐ[ZMod 2]
      MvPolynomial (Option {c : (Braid.closureDiagram (flipWord w)).Circle s //
        c ≠ (Braid.closureDiagram (flipWord w)).circleOf s p}) (ZMod 2),
      ψ (X none) = X none ∧
      (∀ e, ψ (arcVar w p e) = (stateCircle w p s e).elim 0 (fun c => X (some c)) +
        if parityBit w p e then X none else 0) ∧
      (∀ a, (ψ (X a)).IsHomogeneous 1) ∧ Surjective ψ := by
  classical
  obtain ⟨g, hg⟩ := exists_circle_values w p s
    (fun c => if h : c = (Braid.closureDiagram (flipWord w)).circleOf s p then 0 else
      (X (some ⟨c, h⟩) : MvPolynomial (Option {c : (Braid.closureDiagram (flipWord w)).Circle s //
        c ≠ (Braid.closureDiagram (flipWord w)).circleOf s p}) (ZMod 2)))
    (dif_pos rfl) (X none)
  set ψ : MvPolynomial (Option (Fin (arcRank w p))) (ZMod 2) →ₐ[ZMod 2] _ :=
    aeval fun a => a.elim (X none) g with hψ
  have hT : ψ (X none) = X none := by simp [hψ]
  have hval : ∀ e, ψ (arcVar w p e) = (stateCircle w p s e).elim 0 (fun c => X (some c)) +
      if parityBit w p e then X none else 0 := fun e => by
    rw [arcVar, map_sum, ← arcParity_smul]
    simp only [map_smul, hψ, aeval_X, Option.elim_some, hg e]
    unfold stateCircle
    split_ifs <;> rfl
  have hhom : ∀ e, ψ (arcVar w p e) ∈ homogeneousSubmodule _ (ZMod 2) 1 := fun e => by
    rw [hval]
    refine add_mem ?_ ?_
    · rcases stateCircle w p s e with _ | c
      exacts [zero_mem _, isHomogeneous_X _ _]
    · split_ifs
      exacts [isHomogeneous_X _ _, zero_mem _]
  refine ⟨ψ, hT, hval, fun a => ?_, ?_⟩
  · rcases a with _ | i
    · rw [hT]; exact isHomogeneous_X _ _
    · refine (mem_homogeneousSubmodule 1 _).1 ?_
      refine (Submodule.span_le (p := (homogeneousSubmodule _ (ZMod 2) 1).comap ψ.toLinearMap)).2 ?_
        (X_mem_span_arcVar w p i)
      rintro _ ⟨e, rfl⟩
      exact hhom e
  · rw [← AlgHom.range_eq_top, eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
    rintro _ ⟨_ | c, rfl⟩
    · exact ⟨X none, hT⟩
    · obtain ⟨e, he⟩ := stateCircle_surjective w p s (some c)
      refine ⟨arcVar w p e + if parityBit w p e then X none else 0, ?_⟩
      show ψ (arcVar w p e + if parityBit w p e then X none else 0) = _
      rw [map_add, hval, he]
      cases parityBit w p e <;> simp [hT, CharTwo.add_self_eq_zero, add_assoc]

/-- **The weights generate the variables at `T = 0`.** -/
theorem X_mem_span_pinMap_arcVar (i : Fin (arcRank w p)) :
    (X i : MvPolynomial (Fin (arcRank w p)) (ZMod 2)) ∈
      Ideal.span (Set.range fun e => pinMap (ZMod 2) _ (arcVar w p e)) := by
  have h : pinMap (ZMod 2) (Fin (arcRank w p)) (X (some i)) = X i := by simp [pinMap]
  rw [← h]
  refine (Submodule.span_le (p := ((Ideal.span (Set.range fun e =>
    pinMap (ZMod 2) (Fin (arcRank w p)) (arcVar w p e))).restrictScalars (ZMod 2)).comap
      (pinMap (ZMod 2) (Fin (arcRank w p))).toLinearMap)).2 ?_ (X_mem_span_arcVar w p i)
  rintro _ ⟨e, rfl⟩
  exact Ideal.subset_span ⟨e, rfl⟩

/-- **The weights as polynomials in the arcs.** -/
theorem exists_pointArcs :
    ∃ arcs : MvPolynomial (Option (Fin (arcRank w p))) (ZMod 2) →ₐ[ZMod 2]
        MvPolynomial (Braid.closureDiagram (flipWord w)).Edge (Polynomial (ZMod 2)),
      arcs (X none) = C Polynomial.X ∧
      ∀ s ν, ν ((Braid.closureDiagram (flipWord w)).circleOf s p) = false → ∀ e,
        point arcs s ν (arcVar w p e) =
          if (ν ((Braid.closureDiagram (flipWord w)).circleOf s e) ^^ parityBit w p e)
            then Polynomial.X else 0 := by
  classical
  -- values at all points
  let val : (x : Σ s : (Braid.closureDiagram (flipWord w)).State,
      {ν : (Braid.closureDiagram (flipWord w)).Circle s → Bool //
        ν ((Braid.closureDiagram (flipWord w)).circleOf s p) = false}) →
      MvPolynomial (Braid.closureDiagram (flipWord w)).Edge (Polynomial (ZMod 2)) →ₗ[ZMod 2]
        Polynomial (ZMod 2) := fun x =>
    AddMonoidHom.toZModLinearMap 2
      ((pointEval x.2.1).comp
        (rename ((Braid.closureDiagram (flipWord w)).circleOf x.1)).toRingHom).toAddMonoidHom
  let U : (Braid.closureDiagram (flipWord w)).Edge →
      MvPolynomial (Braid.closureDiagram (flipWord w)).Edge (Polynomial (ZMod 2)) :=
    fun e => X e + if parityBit w p e then C Polynomial.X else 0
  have hU : ∀ x e, val x (U e) =
      (if x.2.1 ((Braid.closureDiagram (flipWord w)).circleOf x.1 e) then Polynomial.X else 0) +
        if parityBit w p e then Polynomial.X else 0 := fun x e => by
    show pointEval _ (rename _ (U e)) = _
    simp only [U]
    cases parityBit w p e <;> simp
  -- at every point the values satisfy the relations
  choose g' hg' using fun x : Σ s : (Braid.closureDiagram (flipWord w)).State,
      {ν : (Braid.closureDiagram (flipWord w)).Circle s → Bool //
        ν ((Braid.closureDiagram (flipWord w)).circleOf s p) = false} =>
    exists_circle_values w p x.1
      (fun c => if x.2.1 c then Polynomial.X else (0 : Polynomial (ZMod 2)))
      (by simp [x.2.2]) (Polynomial.X : Polynomial (ZMod 2))
  choose f hf using fun i =>
    Submodule.Quotient.mk_surjective (arcRelations w p) (arcBasis w p i)
  let G : Fin (arcRank w p) →
      MvPolynomial (Braid.closureDiagram (flipWord w)).Edge (Polynomial (ZMod 2)) :=
    fun i => Finsupp.linearCombination (ZMod 2) U (f i)
  have hG : ∀ x i, val x (G i) = g' x i := fun x i => by
    have h := sum_repr_smul w p (g' x) (f i)
    simp only [hf, Module.Basis.repr_self] at h
    rw [Fintype.sum_eq_single i fun j hj => by simp [Ne.symm hj], Finsupp.single_eq_same,
      one_smul] at h
    rw [h, Finsupp.apply_linearCombination]
    congr 2
    funext e
    rw [comp_apply, hU, hg', arcParity_smul]
  refine ⟨aeval fun a => a.elim (C Polynomial.X) G, by simp, fun s ν hν e => ?_⟩
  rw [show point (aeval fun a => a.elim (C Polynomial.X) G) s ν (arcVar w p e) =
    val ⟨s, ν, hν⟩ (aeval (fun a => a.elim (C Polynomial.X) G) (arcVar w p e)) from rfl]
  simp only [arcVar, map_sum, map_smul, aeval_X, Option.elim_some, hG, hg', arcParity_smul]
  have hxor : ∀ a c : Bool, ((if a then Polynomial.X else 0) + if c then Polynomial.X else 0) =
      (if (a ^^ c) then Polynomial.X else (0 : Polynomial (ZMod 2))) := by
    intro a c
    cases a <;> cases c <;> simp [CharTwo.add_self_eq_zero]
  exact hxor _ _

variable {w p s}
  {arcs : MvPolynomial (Option (Fin (arcRank w p))) (ZMod 2) →ₐ[ZMod 2]
    MvPolynomial (Braid.closureDiagram (flipWord w)).Edge (Polynomial (ZMod 2))}
  (hT : arcs (X none) = C Polynomial.X)
  (harc : ∀ s ν, ν ((Braid.closureDiagram (flipWord w)).circleOf s p) = false → ∀ e,
    point arcs s ν (arcVar w p e) =
      if (ν ((Braid.closureDiagram (flipWord w)).circleOf s e) ^^ parityBit w p e)
        then Polynomial.X else 0)
  {ψ : MvPolynomial (Option (Fin (arcRank w p))) (ZMod 2) →ₐ[ZMod 2]
    MvPolynomial (Option {c : (Braid.closureDiagram (flipWord w)).Circle s //
      c ≠ (Braid.closureDiagram (flipWord w)).circleOf s p}) (ZMod 2)}
  (hψT : ψ (X none) = X none)
  (hψ : ∀ e, ψ (arcVar w p e) = (stateCircle w p s e).elim 0 (fun c => X (some c)) +
    if parityBit w p e then X none else 0)

include hT harc hψT hψ in
/-- A point of the arcs is a point of the circles. -/
theorem point_eq_circlePoint (ν : (Braid.closureDiagram (flipWord w)).Circle s → Bool)
    (hν : ν ((Braid.closureDiagram (flipWord w)).circleOf s p) = false)
    (r : MvPolynomial (Option (Fin (arcRank w p))) (ZMod 2)) :
    point arcs s ν r = circlePoint (ZMod 2) (fun c => ν c.1) (ψ r) := by
  have hr : r ∈ Algebra.adjoin (ZMod 2) (insert (X none) (Set.range (arcVar w p))) :=
    adjoin_arcVar w p ▸ trivial
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨e, rfl⟩
    · simp [point, hT, hψT]
    · rw [harc s ν hν, hψ, map_add, apply_ite (circlePoint (ZMod 2) _), map_zero]
      by_cases h : (Braid.closureDiagram (flipWord w)).circleOf s e =
          (Braid.closureDiagram (flipWord w)).circleOf s p
      · cases parityBit w p e <;> simp [stateCircle, h, hν]
      · cases hb : ν ((Braid.closureDiagram (flipWord w)).circleOf s e) <;>
          cases parityBit w p e <;> simp [stateCircle, h, hb, CharTwo.add_self_eq_zero]
  | algebraMap a =>
    exact RingHom.congr_fun (RingHom.ext_zmod ((point arcs s ν).comp (algebraMap (ZMod 2) _))
      (((circlePoint (ZMod 2) _).comp ψ).toRingHom.comp (algebraMap (ZMod 2) _))) a
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, map_mul, hx, hy]

include hT harc hψT hψ in
/-- **The ideal of the points is the preimage of the relations of the circles.** -/
theorem pointIdeal_eq_comap :
    pointIdeal arcs p s = (deformedIdeal (ZMod 2) _).comap ψ := by
  classical
  ext r
  rw [mem_pointIdeal, Ideal.mem_comap, ← circlePoint_eq_zero_iff]
  refine ⟨fun h μ => ?_, fun h ν hν => (point_eq_circlePoint hT harc hψT hψ ν hν r).trans (h _)⟩
  let ν : (Braid.closureDiagram (flipWord w)).Circle s → Bool := fun c =>
    if hc : c = (Braid.closureDiagram (flipWord w)).circleOf s p then false else μ ⟨c, hc⟩
  have hν : ν ((Braid.closureDiagram (flipWord w)).circleOf s p) = false := dif_pos rfl
  rw [show μ = fun c => ν c.1 from funext fun c => by simp [ν, c.2],
    ← point_eq_circlePoint hT harc hψT hψ ν hν r]
  exact h ν hν

end BraidGrid

end Grid
