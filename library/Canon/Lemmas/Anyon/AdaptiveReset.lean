/-
Resetting a block of anyons by a measurement and an outcome-dependent correction.
-/
import Canon.Anyon.LineProtocol
import Canon.Lemmas.Anyon.LineProtocol
import Canon.Lemmas.Anyon.LineProtocolUniform
import Canon.Lemmas.Anyon.MeasurementOnly.CurveProjection
import Canon.Lemmas.Anyon.ProtocolProbability

/-!
# An adaptive protocol with several outcomes

A block of anyons of total charge `1` is in a superposition of states that a measurement of two
neighbours tells apart. The protocol that measures, removes the block in the state belonging to
the recorded outcome, and adds the block again in a fixed fusion-tree state implements the
constant map to that state: it halts on one record for each outcome, and the probabilities of
these records add up to one.

## Main results

* `Anyon.insertBlock_zero`: a block put into the empty line is its state.
* `Anyon.isLineImplementable_reset`: the constant map is implementable.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A block put into the empty line is its state. -/
theorem insertBlock_zero (x : C) {k : ℕ} (w : 𝟙_ C ⟶ chargeTensor (List.replicate k x)) :
    insertBlock x 0 0 w =
      w ≫ eqToHom (congrArg (fun N => chargeTensor (List.replicate N x))
        (show k = 0 + (k + 0) by omega)) := by
  have h₀ : ∀ n, (lineSplit x 0 n).inv = (λ_ (chargeTensor (List.replicate n x))).hom ≫
      eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (zero_add n).symm) := fun n =>
    rfl
  have h₁ := appendIso_nil (List.replicate k x)
  have h₂ : (lineSplit x k 0).inv = (ρ_ (chargeTensor (List.replicate k x))).hom := by
    refine Iso.inv_ext ?_
    simp only [lineSplit, Iso.trans_hom, eqToIso.hom]
    refine ((Category.assoc _ _ _).trans ((congrArg (eqToHom _ ≫ ·) h₁).trans ?_))
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  rw [insertBlock, h₀, h₂]
  change (𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv) ≫ (𝟙_ C) ◁ ((λ_ (𝟙_ C)).inv ≫ w ▷ 𝟙_ C ≫
    (ρ_ (chargeTensor (List.replicate k x))).hom) ≫
      (λ_ (chargeTensor (List.replicate k x))).hom ≫ eqToHom _ = _
  monoidal

end Monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

omit [MonoidalCategory C] [IsFusion ℂ C] [IsCStarFusion C] in
/-- The squared norm of a combination of pairwise orthogonal morphisms. -/
private theorem sum_smul_comp_dagger_sum_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {t X : C}
    (f : ι → (t ⟶ X)) (a : ι → ℂ) (hf : ∀ i j, i ≠ j → f i ≫ dagger (f j) = 0) :
    (∑ i, a i • f i) ≫ dagger (∑ i, a i • f i) =
      ∑ i, (a i * starRingEnd ℂ (a i)) • (f i ≫ dagger (f i)) := by
  simp only [map_sum, dagger_smul, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
    Linear.comp_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hf j i hj, smul_zero])
    (fun h => absurd (Finset.mem_univ i) h)]
  rw [smul_smul, mul_comm]

omit [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] in
/-- Composition on the right with a morphism is linear in the state. -/
private theorem applyTotal_smul {X Y : C} (f : X ⟶ Y) (a : ℂ) (Φ : TotalState X) :
    applyTotal f (a • Φ) = a • applyTotal f Φ :=
  funext fun _ => Linear.smul_comp _ _ _ _ _ _

variable [BraidedCategory C]

/-- **A measurement with outcome-dependent correction is implementable.** Blocks of `k` anyons in
the unit states `v c` of total charge `1`, for the charges `c` of `S`, stand among `p + q` others
in the unit state `E`, and the measurement at `i` gives the outcome `c` for certain in the state
`c`. Then the constant map of their superpositions to the block in a fusion-tree state `φ` is
implementable, if that state is one of these superpositions. -/
theorem isLineImplementable_reset (x : C) (p q : ℕ) {k : ℕ} (i : Fin (p + (k + q) - 1))
    (S : Finset (SimpleClass C)) (v : S → (𝟙_ C ⟶ chargeTensor (List.replicate k x)))
    (hv : ∀ c, IsUnitState (v c)) {φ : 𝟙_ C ⟶ chargeTensor (List.replicate k x)}
    (hφ : IsFusionTreeState x φ) (E : TotalState (chargeTensor (List.replicate (p + q) x)))
    (hE : totalNormSq E = 1)
    (hsame : ∀ c : S, insertBlock x p q (v c) ≫
      adjacentProj c.1 i.val (List.replicate (p + (k + q)) x) = insertBlock x p q (v c))
    (hne : ∀ (c : S) (d : SimpleClass C), d ≠ c.1 → insertBlock x p q (v c) ≫
      adjacentProj d i.val (List.replicate (p + (k + q)) x) = 0)
    (hmem : applyTotal (insertBlock x p q φ) E ∈
      Submodule.span ℂ (Set.range fun c : S => applyTotal (insertBlock x p q (v c)) E)) :
    IsLineImplementable x (p + (k + q))
      (Submodule.span ℂ (Set.range fun c : S => applyTotal (insertBlock x p q (v c)) E))
      (fun _ => ⟨applyTotal (insertBlock x p q φ) E, hmem⟩) := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian (k := ℂ) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  let u : SimpleClass C := SimpleClass.unit ℂ C
  let P : AdaptiveProtocol (LineOperation x) (SimpleClass C) := ⟨fun
    | [] => some (.measure _ i)
    | [o] => if h : o ∈ S then some (.remove p q (v ⟨o, h⟩) (hv _)) else none
    | [o, o'] => if o ∈ S ∧ o' = u then some (.create p q φ hφ) else none
    | _ :: _ :: _ :: _ => none⟩
  have hlt : i.val + 1 < (List.replicate (p + (k + q)) x).length := by
    rw [List.length_replicate]; omega
  have hiso : ∀ {w : 𝟙_ C ⟶ chargeTensor (List.replicate k x)}, IsUnitState w →
      totalNormSq (applyTotal (insertBlock x p q w) E) = 1 := fun hw => by
    rw [← hE, totalNormSq_eq_sum, totalNormSq_eq_sum]
    exact Finset.sum_congr rfl fun d _ =>
      stateNormSq_comp_isometry _ (insertBlock_comp_dagger x p q hw)
  have horth : ∀ c d : S, c ≠ d →
      insertBlock x p q (v c) ≫ dagger (insertBlock x p q (v d)) = 0 := fun c d h => by
    rw [← hsame c, Category.assoc, ← dagger_adjacentProj c.1, ← dagger_comp,
      hne d c.1 (fun h' => h (Subtype.ext h')), map_zero, Limits.comp_zero]
  refine ⟨P, fun ψ hψ => ?_⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 ψ.2
  -- the effect of the measurement
  have hmeas : ∀ d, applyTotal (adjacentProj d i.val (List.replicate (p + (k + q)) x)) ψ.1 =
      if h : d ∈ S then a ⟨d, h⟩ • applyTotal (insertBlock x p q (v ⟨d, h⟩)) E else 0 := by
    intro d
    funext e
    rw [← ha]
    simp only [applyTotal, Finset.sum_apply, Pi.smul_apply, Preadditive.sum_comp, Linear.smul_comp,
      Category.assoc]
    by_cases h : d ∈ S
    · rw [dif_pos h, Finset.sum_eq_single (⟨d, h⟩ : S)
        (fun c _ hc => by rw [hne c d fun h' => hc (Subtype.ext h'.symm), Limits.comp_zero,
          smul_zero]) (fun h' => absurd (Finset.mem_univ _) h'), hsame]
      rfl
    · rw [dif_neg h]
      exact Finset.sum_eq_zero fun c _ => by
        rw [hne c d fun h' => h (h'.symm ▸ c.2), Limits.comp_zero, smul_zero]
  have hback : ∀ c : S, applyTotal (dagger (insertBlock x p q (v c)))
      (applyTotal (insertBlock x p q (v c)) E) = E := fun c => funext fun e => by
    simp only [applyTotal, Category.assoc, insertBlock_comp_dagger x p q (hv c), Category.comp_id]
  have zero : ∀ (l : List (SimpleClass C)) (Q : AdaptiveProtocol (LineOperation x)
      (SimpleClass C)), Q.applyHistory LineOperation.effect l (0 : LineState x) = 0 := by
    intro l Q
    simpa using applyHistory_combination (x := x) 0 0 l Q 0 0
  -- only the records `c, 1, 1` halt with non-zero weight
  have hrun : ∀ h, P.next h = none →
      P.applyHistory LineOperation.effect h (Pi.single (p + (k + q)) ψ.1) =
        if hc : ∃ c : S, h = [c.1, u, u] then
          a hc.choose • (Pi.single (p + (k + q)) (applyTotal (insertBlock x p q φ) E) : LineState x)
        else 0 := by
    intro h hh
    match h with
    | [] => simp [P] at hh
    | [o] =>
      have ho : o ∉ S := fun ho => by simp [P, ho] at hh
      rw [dif_neg (by simp)]
      simp [P, AdaptiveProtocol.applyHistory, LineOperation.effect, hmeas, ho]
    | [o, o₁] =>
      rw [dif_neg (by simp)]
      by_cases ho : o ∈ S
      · have ho₁ : o₁ ≠ SimpleClass.unit ℂ C := fun e => by simp [P, u, ho, e] at hh
        simp [P, AdaptiveProtocol.applyHistory, AdaptiveProtocol.afterFirst, LineOperation.effect,
          ho, ho₁]
      · simp [P, AdaptiveProtocol.applyHistory, AdaptiveProtocol.afterFirst, ho]
    | [o, o₁, o₂] =>
      by_cases hsteps : o ∈ S ∧ o₁ = u ∧ o₂ = u
      · obtain ⟨ho, rfl, rfl⟩ := hsteps
        have hex : ∃ c : S, [o, u, u] = [c.1, u, u] := ⟨⟨o, ho⟩, rfl⟩
        rw [dif_pos hex, show hex.choose = ⟨o, ho⟩ from
          Subtype.ext (List.cons.inj hex.choose_spec).1.symm]
        simp [P, u, AdaptiveProtocol.applyHistory, AdaptiveProtocol.afterFirst,
          LineOperation.effect, hmeas, ho, applyTotal_smul, hback, ← Pi.single_smul]
      · rw [dif_neg fun ⟨c, hc⟩ => hsteps (by simp at hc; simp [hc])]
        by_cases ho : o ∈ S
        · by_cases ho₁ : o₁ = SimpleClass.unit ℂ C
          · have ho₂ : o₂ ≠ SimpleClass.unit ℂ C := fun e => hsteps ⟨ho, ho₁, e⟩
            simp [P, u, AdaptiveProtocol.applyHistory, AdaptiveProtocol.afterFirst,
              LineOperation.effect, ho, ho₁, ho₂]
          · simp [P, u, AdaptiveProtocol.applyHistory, AdaptiveProtocol.afterFirst, ho, ho₁]
        · simp [P, AdaptiveProtocol.applyHistory, AdaptiveProtocol.afterFirst, ho]
    | o :: o₁ :: o₂ :: o₃ :: l =>
      rw [dif_neg (by simp)]
      simp only [P, AdaptiveProtocol.applyHistory, AdaptiveProtocol.afterFirst]
      split_ifs <;> simp
  refine ⟨hiso hφ.1, ?_, fun h hh => ?_⟩
  · let emb : S ↪ {h : List (SimpleClass C) // P.next h = none} :=
      ⟨fun c => ⟨[c.1, u, u], rfl⟩, fun c d h => Subtype.ext
        (List.cons.inj (congrArg Subtype.val h)).1⟩
    have hsum := hasSum_sum_of_ne_finset_zero
      (f := fun h : {h : List (SimpleClass C) // P.next h = none} =>
        lineNormSq (P.applyHistory LineOperation.effect h.1 (Pi.single (p + (k + q)) ψ.1)))
      (s := Finset.univ.map emb) (L := SummationFilter.unconditional _) fun h hh => by
        rw [hrun _ h.2, dif_neg fun ⟨c, hc⟩ => hh (Finset.mem_map.2
          ⟨c, Finset.mem_univ c, Subtype.ext hc.symm⟩), lineNormSq_zero]
    convert hsum using 1
    rw [Finset.sum_map]
    have hval : ∀ c : S, lineNormSq (P.applyHistory LineOperation.effect (emb c).1
        (Pi.single (p + (k + q)) ψ.1)) = ‖a c‖ ^ 2 := by
      intro c
      have hex : ∃ d : S, (emb c).1 = [d.1, u, u] := ⟨c, rfl⟩
      rw [hrun _ (emb c).2, dif_pos hex, show hex.choose = c from
        Subtype.ext (List.cons.inj hex.choose_spec).1.symm, ← Pi.single_smul, lineNormSq_single,
        totalNormSq_eq_sum]
      simp only [Pi.smul_apply, stateNormSq_smul, ← Finset.mul_sum]
      rw [← totalNormSq_eq_sum, hiso hφ.1, mul_one]
    simp only [hval]
    refine hψ.symm.trans ?_
    rw [totalNormSq_eq_sum]
    have hsector : ∀ e, stateNormSq (ψ.1 e) = (∑ c, ‖a c‖ ^ 2) * stateNormSq (E e) := by
      intro e
      refine stateNormSq_eq_of_comp_dagger ?_
      rw [← ha, Finset.sum_apply]
      simp only [Pi.smul_apply, applyTotal]
      rw [sum_smul_comp_dagger_sum_smul _ _ fun c d h => by
        rw [dagger_comp, Category.assoc, ← Category.assoc (insertBlock x p q (v c)), horth c d h,
          Limits.zero_comp, Limits.comp_zero]]
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [dagger_comp, Category.assoc, ← Category.assoc (insertBlock x p q (v c)),
        insertBlock_comp_dagger x p q (hv c), Category.id_comp, comp_dagger_self_eq_stateNormSq,
        smul_smul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [hsector, ← Finset.mul_sum]
    rw [← totalNormSq_eq_sum, hE, mul_one]
  · rw [hrun h hh]
    split_ifs with hc
    · exact ⟨_, rfl⟩
    · exact ⟨0, (zero_smul _ _).symm⟩

end Anyon
