/-
The torsion order of a knot from the grid complex with all variables equal.
-/
import Canon.Lemmas.Checks.KnotFloer.TorsionHomotopy
import Canon.Lemmas.Grid.Torsion.BlockNormalForm
import Canon.Lemmas.Grid.Torsion.CollapsedModel
import Canon.Lemmas.Grid.Torsion.FullCollapse
import Canon.Lemmas.KnotFloer.TorsionDistance

/-!
# The torsion order from the grid complex with all variables equal

Setting all variables of the grid complex of a knot equal to `v` gives a complex of free modules
over `F₂[v]` whose homology consists of copies of knot Floer homology.  So the torsion order of
the knot is that of the cokernel of its differential.

## Main results

* `Checks.torsionOrder_eq_cokernel`.
-/

open Grid MonomialGenerators Polynomial

open scoped Manifold

namespace Checks

section Modules

variable {M N : Type*} [AddCommGroup M] [Module (MvPolynomial (Fin 1) (ZMod 2)) M] [AddCommGroup N]
  [Module (ZMod 2)[X] N]

/-- The two forms of the ring `F₂[v]` give the same torsion order. -/
theorem powTorsionOrder_eq_of_addEquiv (e : M ≃+ N)
    (he : ∀ x, e ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • x) =
      (X : (ZMod 2)[X]) • e x) :
    Module.powTorsionOrder (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) M =
      Module.powTorsionOrder (X : (ZMod 2)[X]) N := by
  let φ : MvPolynomial (Fin 1) (ZMod 2) →ₐ[ZMod 2] (ZMod 2)[X] := MvPolynomial.aeval fun _ => X
  let ψ : (ZMod 2)[X] →ₐ[ZMod 2] MvPolynomial (Fin 1) (ZMod 2) := aeval (MvPolynomial.X 0)
  have hφψ : ∀ p, φ (ψ p) = p := AlgHom.congr_fun (Polynomial.algHom_ext (by simp [φ, ψ]) :
    φ.comp ψ = AlgHom.id _ _)
  have hψφ : ∀ q, ψ (φ q) = q := AlgHom.congr_fun (MvPolynomial.algHom_ext (fun i => by
    simp [φ, ψ, Subsingleton.elim i 0]) : ψ.comp φ = AlgHom.id _ _)
  have hsmul : ∀ q x, e (q • x) = φ q • e x := fun q x => by
    induction q using MvPolynomial.induction_on generalizing x with
    | C a => rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;> simp
    | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]
    | mul_X p i hp => rw [Subsingleton.elim i 0, mul_smul, hp, he, map_mul, mul_smul,
        MvPolynomial.aeval_X]
  have htor : ∀ x, x ∈ Submodule.torsion (MvPolynomial (Fin 1) (ZMod 2)) M ↔
      e x ∈ Submodule.torsion (ZMod 2)[X] N := fun x => by
    rw [Submodule.mem_torsion_iff, Submodule.mem_torsion_iff]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨⟨φ q, mem_nonZeroDivisors_of_ne_zero fun h => nonZeroDivisors.ne_zero q.2 ?_⟩, ?_⟩
      · rw [← hψφ q, h, map_zero]
      · rw [Submonoid.smul_def] at hq ⊢
        rw [← hsmul, hq, map_zero]
    · rintro ⟨p, hp⟩
      refine ⟨⟨ψ p, mem_nonZeroDivisors_of_ne_zero fun h => nonZeroDivisors.ne_zero p.2 ?_⟩,
        e.injective ?_⟩
      · rw [← hφψ p, h, map_zero]
      · rw [Submonoid.smul_def] at hp ⊢
        rw [hsmul, hφψ, hp, map_zero]
  have hpow : ∀ (m : ℕ) x, (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ m • x = 0 ↔
      (X : (ZMod 2)[X]) ^ m • e x = 0 := fun m x => by
    rw [← e.map_eq_zero_iff, hsmul, map_pow, MvPolynomial.aeval_X]
  refine le_antisymm (Module.powTorsionOrder_le_of_forall fun m hm x hx => (hpow m x).2 ?_)
    (Module.powTorsionOrder_le_of_forall fun m hm y hy => ?_)
  · exact (Module.powTorsionOrder_le_natCast_iff m).1 hm _ ((htor x).1 hx)
  · obtain ⟨x, rfl⟩ := e.surjective y
    exact (hpow m x).1 ((Module.powTorsionOrder_le_natCast_iff m).1 hm _ ((htor x).2 hy))

/-- The torsion of the homology of a differential is that of its cokernel. -/
theorem powTorsionOrder_endHomology {R V : Type*} [CommRing R] [IsDomain R] [AddCommGroup V]
    [Module R V] [Module.IsTorsionFree R V] {d : V →ₗ[R] V} (hdd : ∀ z, d (d z) = 0) (r : R) :
    Module.powTorsionOrder r (endHomology d) =
      Module.powTorsionOrder r (V ⧸ LinearMap.range d) := by
  refine le_antisymm (Module.powTorsionOrder_le_of_injective
    (Submodule.mapQ _ _ (LinearMap.ker d).subtype le_rfl) ?_)
    (Module.powTorsionOrder_le_of_forall fun m hm => ?_)
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ]
    simp
  · rw [TorsionHomotopy.forall_torsion_quotient_iff]
    rintro p z hp ⟨u, hu⟩
    have hz : d z = 0 := by
      have h := congrArg d hu
      rw [hdd, map_smul] at h
      exact (smul_eq_zero.1 h.symm).resolve_left hp
    have h := (Module.powTorsionOrder_le_natCast_iff m).1 hm (Submodule.Quotient.mk ⟨z, hz⟩)
      ((Submodule.mem_torsion_iff _).2 ⟨⟨p, mem_nonZeroDivisors_of_ne_zero hp⟩, by
        rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact ⟨u, hu⟩⟩)
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h

end Modules

/-- The collapsed homology of all columns is the homology of the complex with all variables
equal. -/
theorem exists_collapsedHomology_addEquiv_totalOp {l : ℕ} (G : Diagram (l + 1)) :
    ∃ Φ : G.collapsedHomology id ≃+ endHomology (G.totalOp 0),
      ∀ x, Φ (G.collapsedVar id x) = (X : (ZMod 2)[X]) • Φ x := by
  let f : (Gens (l + 1) ⧸ Diagram.collapseRel (id : Fin (l + 1) → Fin (l + 1))) →ₗ[ZMod 2]
    States (l + 1) := Submodule.liftQ _ (statesMap (l + 1)) (Diagram.ker_statesMap l).ge
  have hf : ∀ z, f (Submodule.Quotient.mk z) = statesMap (l + 1) z := fun z => rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot]
    exact (Diagram.ker_statesMap l).le
  have hsurj : Function.Surjective f := fun z => by
    obtain ⟨w, rfl⟩ := statesMap_surjective z
    exact ⟨_, hf w⟩
  have hcomm : ∀ w, f (G.collapsedBoundary id w) = G.totalOp 0 (f w) := fun w => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [hf, ← G.statesMap_countOp]
    rfl
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_endHomology (G.collapsedBoundary id) (G.totalOp 0)
    f.toAddMonoidHom (fun w hw => (hcomm w).symm.trans (by rw [hw, map_zero]))
    (fun w => ⟨f w, (hcomm w).symm⟩)
    (fun w _ ⟨q, hq⟩ => by
      obtain ⟨u, rfl⟩ := hsurj q
      exact ⟨u, hinj ((hcomm u).trans hq)⟩)
    (fun q hq => by
      obtain ⟨w, rfl⟩ := hsurj q
      exact ⟨w, hinj ((hcomm w).trans (hq.trans (map_zero f).symm)), 0, by simp⟩)
  refine ⟨Φ, fun x => ?_⟩
  obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨hv, hvar⟩ := G.isInduced_collapsedVar id z hw
  have hker : ∀ z, G.collapsedBoundary id (Submodule.Quotient.mk z) = 0 →
      statesMap (l + 1) z ∈ LinearMap.ker (G.totalOp 0) := fun z hz =>
    (hcomm (Submodule.Quotient.mk z)).symm.trans (by rw [hz, map_zero])
  have h1 : Φ (Submodule.Quotient.mk ⟨Submodule.Quotient.mk z, hw⟩) =
      Submodule.Quotient.mk ⟨statesMap (l + 1) z, hker z hw⟩ := hΦ ⟨_, hw⟩ (hker z hw)
  have h2 : Φ (Submodule.Quotient.mk ⟨Submodule.Quotient.mk (mulVar (ZMod 2) _ 0 z), hv⟩) =
      Submodule.Quotient.mk ⟨statesMap (l + 1) (mulVar (ZMod 2) _ 0 z), hker _ hv⟩ :=
    hΦ ⟨_, hv⟩ (hker _ hv)
  have h3 : (⟨statesMap (l + 1) (mulVar (ZMod 2) _ 0 z), hker _ hv⟩ :
      LinearMap.ker (G.totalOp 0)) = (X : (ZMod 2)[X]) • ⟨statesMap (l + 1) z, hker z hw⟩ :=
    Subtype.ext (statesMap_mulVar _ _)
  rw [h1, ← Submodule.Quotient.mk_smul, ← h3, ← h2]
  exact congrArg Φ hvar

/-- The torsion order of minus grid homology of a knot diagram is that of the cokernel of the
differential with all variables equal. -/
theorem powTorsionOrder_markedMinusHomology_eq {l : ℕ} (G : Diagram (l + 1))
    (hG : ∀ i j, G.next.SameCycle i j) :
    Module.powTorsionOrder (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))
        (G.markedMinusHomology (ZMod 2) (fun _ => 1) ![0]) =
      Module.powTorsionOrder (X : (ZMod 2)[X])
        (States (l + 1) ⧸ LinearMap.range (G.totalOp 0)) := by
  obtain ⟨e, he⟩ := G.exists_pi_equiv_collapsedHomology id Function.injective_id
    fun t => G.comp_eq_comp_iff.2 (hG _ _)
  obtain ⟨g, hg⟩ := G.exists_collapsedHomology_addEquiv fun _ : Fin 1 => 0
  obtain ⟨Φ, hΦ⟩ := exists_collapsedHomology_addEquiv_totalOp G
  rw [show (![0] : Fin 1 → Fin (l + 1)) = fun _ => 0 from
      funext fun i => Matrix.cons_val_fin_one 0 _ i,
    ← powTorsionOrder_endHomology G.totalOp_zero_comp_self,
    ← Module.powTorsionOrder_pi (ι := Fin (2 ^ l))]
  refine powTorsionOrder_eq_of_addEquiv
    ((AddEquiv.piCongrRight fun _ => g).trans (e.toAddEquiv.trans Φ)) fun x => ?_
  have h1 : AddEquiv.piCongrRight (fun _ : Fin (2 ^ l) => g)
      ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • x) =
      fun a => G.collapsedVar _ (g (x a)) := funext fun a => hg (x a)
  rw [AddEquiv.trans_apply, h1, AddEquiv.trans_apply]
  exact (congrArg Φ (he _)).trans (hΦ _)

/-- **The torsion order of a knot is that of the cokernel of the differential** of a grid complex
with all variables equal. -/
theorem torsionOrder_eq_cokernel {n : ℕ} {G : Diagram n} {c : Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : G.PresentsAt ![c] K) :
    KnotFloer.torsionOrder K = Module.powTorsionOrder (X : (ZMod 2)[X])
      (States n ⧸ LinearMap.range (G.totalOp 0)) := by
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by have := c.isLt; omega⟩
  rw [KnotFloer.torsionOrder_eq_of_presentsAt (hK.column 0)]
  refine powTorsionOrder_markedMinusHomology_eq G fun i j => ?_
  obtain ⟨u, hu⟩ := hK.bijective.2 (G.comp i)
  obtain ⟨u', hu'⟩ := hK.bijective.2 (G.comp j)
  exact G.comp_eq_comp_iff.1 (by rw [← hu, ← hu', Subsingleton.elim u u'])

end Checks
