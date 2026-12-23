import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.BlockSign
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.NaiveClass

/-!
# Products of loops under a multimorphism

The product `b(p₁, …, pᵣ)` of loops in symmetric spectra under a multimorphism `b` is compatible
with suspensions of the factors, up to the order of the coordinates.

## Main results

* `ComplementaryLemmas.Multimorphism.cls_mulRep_stab`: the class of the product of suspensions.
-/

open OnePoint SymmetricSpectrum

noncomputable section

universe u

namespace ComplementaryLemmas

namespace Multimorphism

variable {r : ℕ} {X : Fin r → SymmetricSpectrum.{u}} {Z : SymmetricSpectrum.{u}}
  (b : Multimorphism X Z) {k : Fin r → ℤ}

/-- The product of loops `(t₁, …, tᵣ) ↦ b(p₁(t₁), …, pᵣ(tᵣ))`, with the sums of levels and of
dimensions given by numbers `n` and `d`. -/
def mulRep' (p : ∀ i, LoopRep (X i) (k i)) {n d : ℕ} (hn : ∑ i, (p i).level = n)
    (hd : ∑ i, (p i).dim = d) : LoopRep Z (∑ i, k i) where
  level := n
  dim := d
  dim_eq := by
    subst hn hd
    exact (b.mulRep p).dim_eq
  loop := ⟨⟨fun t => b.map (fun i => (p i).level) n hn fun i =>
      (p i).loop fun a => t (blocks _ hd ⟨i, a⟩), by
    subst hn hd
    exact (b.mulRep p).loop.1.continuous⟩, by
    subst hn hd
    exact (b.mulRep p).loop.2⟩

/-- This is the product of loops. -/
theorem mulRep'_eq (p : ∀ i, LoopRep (X i) (k i)) {n d : ℕ} (hn : ∑ i, (p i).level = n)
    (hd : ∑ i, (p i).dim = d) : b.mulRep' p hn hd = b.mulRep p := by
  subst hn hd
  rfl

/-- The product of suspensions of loops is the suspension of their product, up to the order of the
coordinates. -/
theorem mulRep'_stab_apply (p : ∀ i, LoopRep (X i) (k i)) (m : Fin r → ℕ) {M : ℕ}
    (hM : ∑ i, m i = M) (hn : ∑ i, ((p i).level + m i) = ∑ i, (p i).level + M)
    (hd : ∑ i, ((p i).dim + m i) = ∑ i, (p i).dim + M)
    (t : Fin (∑ i, (p i).dim + M) → unitInterval) :
    (b.mulRep' (fun i => (p i).stab (m i)) hn hd).loop t =
      (((b.mulRep p).stab M).perm (blockInsert (fun i => (p i).level) m rfl hM)).loop
        (t ∘ blockInsert (fun i => (p i).dim) m rfl hM) := by
  set s := blockInsert (fun i => (p i).dim) m rfl hM with hs
  have h₁ : ∀ i a, t (blocks (fun i => (p i).dim + m i) hd ⟨i, Fin.castAdd (m i) a⟩) =
      (t ∘ s) (Fin.castAdd M (finSigmaFinEquiv ⟨i, a⟩)) := fun i a =>
    congrArg t (Fin.ext (blockInsert_castAdd (fun i => (p i).dim) m rfl hM i a).symm)
  have h₂ : ∀ i a, t (blocks (fun i => (p i).dim + m i) hd ⟨i, Fin.natAdd (p i).dim a⟩) =
      (t ∘ s) (Fin.natAdd _ (blocks m hM ⟨i, a⟩)) := fun i a =>
    congrArg t (Fin.ext (blockInsert_natAdd (fun i => (p i).dim) m rfl hM i a).symm)
  by_cases ht : t ∈ Cube.boundary (Fin (∑ i, (p i).dim + M))
  · have ht' : t ∘ s ∈ Cube.boundary (Fin (∑ i, (p i).dim + M)) := by
      obtain ⟨j, hj⟩ := ht
      exact ⟨s.symm j, by simpa using hj⟩
    exact ((b.mulRep' _ hn hd).loop.2 t ht).trans
      ((((b.mulRep p).stab M).perm (blockInsert _ m rfl hM)).loop.2 _ ht').symm
  · obtain ⟨v, hv⟩ : ∃ v : Fin M → ℝ, SymmetricProducts.cubeSphere M
        (fun j => (t ∘ s) (Fin.natAdd _ j)) = (v : sphere M) := by
      induction hx : SymmetricProducts.cubeSphere M fun j => (t ∘ s) (Fin.natAdd _ j) using
        OnePoint.rec with
      | infty =>
        obtain ⟨j, hj⟩ := (SymmetricProducts.cubeSphere_eq_infty_iff _ _).1 hx
        exact absurd ⟨_, hj⟩ ht
      | coe v => exact ⟨v, rfl⟩
    have hv' := (SymmetricProducts.cubeSphere_eq_coe_iff _ _ _).1 hv
    have h₃ : ∀ i, SymmetricProducts.cubeSphere (m i)
        (fun a => t (blocks (fun i => (p i).dim + m i) hd ⟨i, Fin.natAdd (p i).dim a⟩)) =
          ((fun a => v (blocks m hM ⟨i, a⟩) : Fin (m i) → ℝ) : sphere (m i)) := fun i =>
      (SymmetricProducts.cubeSphere_eq_coe_iff _ _ _).2 fun a => by rw [h₂, hv']
    have h₄ : ∀ i, LoopRep.stabLoops (p i).loop (m i)
        (fun a => t (blocks (fun i => (p i).dim + m i) hd ⟨i, a⟩)) =
          iterStructureMap (X i).base (X i).σ (p i).level (m i)
            ((p i).loop fun a => (t ∘ s) (Fin.castAdd M (finSigmaFinEquiv ⟨i, a⟩)))
            ((fun a => v (blocks m hM ⟨i, a⟩) : Fin (m i) → ℝ) : sphere (m i)) := fun i => by
      rw [SymmetricProducts.stabLoops_apply, h₃]
      simp only [h₁]
    have h₅ : LoopRep.stabLoops (b.mulRep p).loop M (t ∘ s) =
        iterStructureMap Z.base Z.σ (∑ i, (p i).level) M
          (b.map (fun i => (p i).level) _ rfl fun i =>
            (p i).loop fun a => (t ∘ s) (Fin.castAdd M (finSigmaFinEquiv ⟨i, a⟩)))
          (v : sphere M) := by
      rw [SymmetricProducts.stabLoops_apply]
      exact congrArg _ hv
    exact (congrArg (b.map (fun i => (p i).level + m i) _ hn) (funext h₄)).trans
      ((b.map_σ (fun i => (p i).level) m _ M rfl hM _ v).trans
        (congrArg (Z.act _ (blockInsert _ m rfl hM)) h₅.symm))

/-- **The product of suspensions**: its class is that of the suspension of the product with the new
level coordinates moved into the blocks, up to the sign of the same move of the coordinates of the
cube. -/
theorem cls_mulRep_stab (p : ∀ i, LoopRep (X i) (k i)) (m : Fin r → ℕ) {M : ℕ}
    (hM : ∑ i, m i = M) :
    (b.mulRep fun i => (p i).stab (m i)).cls =
      ((Equiv.Perm.sign (blockInsert (fun i => (p i).dim) m rfl hM) : ℤˣ) : ℤ) •
        (((b.mulRep p).stab M).perm (blockInsert (fun i => (p i).level) m rfl hM)).cls := by
  have hn : ∑ i, ((p i).level + m i) = ∑ i, (p i).level + M := by
    rw [Finset.sum_add_distrib, hM]
  have hd : ∑ i, ((p i).dim + m i) = ∑ i, (p i).dim + M := by
    rw [Finset.sum_add_distrib, hM]
  rw [← b.mulRep'_eq _ hn hd]
  exact LoopRep.cls_comp_perm (((b.mulRep p).stab M).perm (blockInsert _ m rfl hM))
    (blockInsert (fun i => (p i).dim) m rfl hM) _ (b.mulRep'_stab_apply p m hM hn hd)

/-- Products of homotopic loops are homotopic. -/
theorem mulRep_homotopic {n d : Fin r → ℕ} (hd : ∀ i, (d i : ℤ) = k i + n i)
    {l l' : ∀ i, GenLoop (Fin (d i)) ((X i).X (n i)) ((X i).base (n i))}
    (h : ∀ i, GenLoop.Homotopic (l i) (l' i)) :
    (b.mulRep fun i => ⟨n i, d i, hd i, l i⟩).Homotopic
      (b.mulRep fun i => ⟨n i, d i, hd i, l' i⟩) := by
  let H : ∀ i, ContinuousMap.HomotopyRel (l i).1 (l' i).1 (Cube.boundary _) := fun i => (h i).some
  let c : (Fin (∑ i, d i) → unitInterval) → ∀ i, Fin (d i) → unitInterval :=
    fun t i a => t (finSigmaFinEquiv ⟨i, a⟩)
  have hc : Continuous fun q : unitInterval × (Fin (∑ i, d i) → unitInterval) =>
      fun i => H i (q.1, c q.2 i) :=
    continuous_pi fun i => (H i).continuous.comp (continuous_fst.prodMk
      (continuous_pi fun a => (continuous_apply _).comp continuous_snd))
  refine ⟨(b.mulRep fun i => ⟨n i, d i, hd i, l' i⟩).loop, ⟨{
    toFun := fun q => b.map n _ rfl fun i => H i (q.1, c q.2 i)
    continuous_toFun := (b.kcont_map n _ rfl
      (i := CompHaus.of (ULift.{u} (unitInterval × (Fin (∑ i, d i) → unitInterval))))
      ⟨_, hc.comp continuous_uliftDown⟩).comp continuous_uliftUp
    map_zero_left := fun t => congrArg (b.map n _ rfl) (funext fun i => (H i).apply_zero _)
    map_one_left := fun t => congrArg (b.map n _ rfl) (funext fun i => (H i).apply_one _)
    prop' := fun s t ht => ?_ }⟩, rfl⟩
  obtain ⟨j, hj⟩ := ht
  obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective j
  refine (b.map_base _ _ _ _ i ?_).trans (b.map_base _ _ _ _ i ?_).symm
  · exact ((H i).eq_fst s ⟨a, hj⟩).trans ((l i).2 _ ⟨a, hj⟩)
  · exact (l i).2 _ ⟨a, hj⟩

/-- A product with a concatenation is a concatenation of products. -/
theorem cls_mulRep_transAt {n d : Fin r → ℕ} (hd : ∀ i, (d i : ℤ) = k i + n i)
    (l : ∀ i, GenLoop (Fin (d i)) ((X i).X (n i)) ((X i).base (n i))) (i : Fin r) (c : Fin (d i))
    (p q : GenLoop (Fin (d i)) ((X i).X (n i)) ((X i).base (n i))) :
    (b.mulRep fun j => ⟨n j, d j, hd j, Function.update l i (GenLoop.transAt c p q) j⟩).cls =
      (b.mulRep fun j => ⟨n j, d j, hd j, Function.update l i p j⟩).cls +
        (b.mulRep fun j => ⟨n j, d j, hd j, Function.update l i q j⟩).cls := by
  let P : GenLoop (Fin (d i)) ((X i).X (n i)) ((X i).base (n i)) → LoopRep Z (∑ i, k i) :=
    fun w => b.mulRep fun j => ⟨n j, d j, hd j, Function.update l i w j⟩
  -- the factors of a product at a point
  have hP : ∀ w t, (P w).loop t = b.map n _ rfl (Function.update
      (fun j => l j fun a => t (finSigmaFinEquiv ⟨j, a⟩)) i
        (w fun a => t (finSigmaFinEquiv ⟨i, a⟩))) := fun w t => by
    refine congrArg (b.map n _ rfl) (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
  have hu : ∀ (t : Fin (∑ j, d j) → unitInterval) (v : unitInterval) w,
      (P w).loop (Function.update t (finSigmaFinEquiv ⟨i, c⟩) v) = b.map n _ rfl (Function.update
        (fun j => l j fun a => t (finSigmaFinEquiv ⟨j, a⟩)) i
          (w (Function.update (fun a => t (finSigmaFinEquiv ⟨i, a⟩)) c v))) := fun t v w => by
    rw [hP]
    refine congrArg (b.map n _ rfl) (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact congrArg w (Function.update_comp_eq_of_injective t
        (finSigmaFinEquiv.injective.comp sigma_mk_injective) c v)
    · simp only [Function.update_of_ne hj]
      refine congrArg (l j) (funext fun a => Function.update_of_ne (fun h => hj ?_) _ _)
      exact congrArg Sigma.fst (finSigmaFinEquiv.injective h)
  have e : (P (GenLoop.transAt c p q)).loop =
      GenLoop.transAt (finSigmaFinEquiv ⟨i, c⟩) (P p).loop (P q).loop := by
    refine GenLoop.ext _ _ fun t => ?_
    rw [hP]
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs with h
    · exact (hu _ _ _).symm.trans (if_pos h).symm
    · exact (hu _ _ _).symm.trans (if_neg h).symm
  exact (congrArg (fun w => ((P p).withLoop w).cls) e).trans
    (LoopRep.cls_transAt (P p) (P q).loop (finSigmaFinEquiv ⟨i, c⟩))

end Multimorphism

end ComplementaryLemmas
