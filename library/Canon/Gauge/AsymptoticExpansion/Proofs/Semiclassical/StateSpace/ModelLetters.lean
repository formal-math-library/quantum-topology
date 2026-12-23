/-
The letters of a tuple of loops based by the lower sheet, and those with two colour pairs.
-/
import Canon.Gauge.AsymptoticExpansion.Proofs.Semiclassical.Surgery.SphereMarking.Generators
import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Generators

/-!
# The standard letters of the model

In a tuple of loops `x k` round the holes and `s k` across them the lower loops `y k` with the
inverses of the `s k` are again such a tuple, with `x k` as its lower loops.  Its standard
generators with the pairs exchanged are the letters of the model: letter `i` is the hole
`g - 1 - i`, with `a` the loop round it and `b` the inverse of the loop across it.  For two more
handles the holes `1` and `0` give the colour pairs, the latter turned over so that the product
of the two meridians is the oval over their gap, and the other letters are those of the holes
from the third on, unchanged.

## Main definitions

* `lowerTuple`, `modelLetters`, `colourLetters`.

## Main results

* `isStandardSurfaceGenerators_modelLetters`, `isStandardSurfaceGenerators_colourLetters`.
* `modelLetters_map`: naturality.
-/

noncomputable section

open scoped commutatorElement

namespace ConjectureProofs.Semiclassical

open Canon Canon.CharacterVariety Canon.CharacterVariety.HandlebodyDensity

variable {G H : Type*} [Group G] [Group H] {g : ℕ}

/-- The loops of the lower sheet with those across the holes run backwards. -/
def lowerTuple (P : HandlebodyDensity.Tuple G) : HandlebodyDensity.Tuple G :=
  ⟨P.y, fun k => (P.s k)⁻¹⟩

/-- The letters of a tuple: letter `i` is the hole `g - 1 - i`. -/
def modelLetters (g : ℕ) (P : HandlebodyDensity.Tuple G) : Fin g ⊕ Fin g → G :=
  Sum.elim (fun i => (lowerTuple P).standard g (i.rev, 1))
    fun i => (lowerTuple P).standard g (i.rev, 0)

/-- The letters of the holes from the third on and the colour pairs of the holes `1` and `0`. -/
def colourLetters (g : ℕ) (P : HandlebodyDensity.Tuple G) : Fin (g + 2) ⊕ Fin (g + 2) → G :=
  Sum.elim
    (Fin.append (fun i => modelLetters g ⟨fun k => P.x (k + 2), fun k => P.s (k + 2)⟩ (Sum.inl i))
      ![P.y 1, (P.y 1)⁻¹ * (P.x 0)⁻¹ * P.y 1])
    (Fin.append (fun i => modelLetters g ⟨fun k => P.x (k + 2), fun k => P.s (k + 2)⟩ (Sum.inr i))
      ![(P.y 1)⁻¹ * (P.s 1)⁻¹ * P.y 1, (P.y 1)⁻¹ * P.s 0 * P.y 1])

/-- Homomorphisms commute with the lower tuple. -/
theorem lowerTuple_map (f : G →* H) (P : HandlebodyDensity.Tuple G) :
    lowerTuple (P.map f) = (lowerTuple P).map f := by
  simp only [lowerTuple, Tuple.map, Tuple.mk.injEq]
  exact ⟨Tuple.y_map f P, funext fun k => by simp⟩

/-- The lower tuple of the lower tuple is the tuple. -/
theorem lowerTuple_lowerTuple (P : HandlebodyDensity.Tuple G) :
    lowerTuple (lowerTuple P) = P := by
  have hy : (lowerTuple P).y = P.x := funext fun k => by simp [lowerTuple, Tuple.y, mul_assoc]
  show HandlebodyDensity.Tuple.mk (lowerTuple P).y (fun k => (P.s k)⁻¹⁻¹) = P
  simp [hy]

/-- Homomorphisms commute with the letters. -/
theorem modelLetters_map (f : G →* H) (g : ℕ) (P : HandlebodyDensity.Tuple G) :
    modelLetters g (P.map f) = f ∘ modelLetters g P := by
  funext l
  rcases l with i | i <;>
    simp [modelLetters, lowerTuple_map, Tuple.standard_map]

/-- The first letters are the loops round the holes on the lower sheet. -/
theorem modelLetters_inl (P : HandlebodyDensity.Tuple G) (i : Fin g) :
    modelLetters g P (Sum.inl i) =
      prefixProd P.y i.rev * P.y i.rev * (prefixProd P.y i.rev)⁻¹ := by
  simp [modelLetters, lowerTuple, Tuple.standard]

/-- The second letters are the inverses of the loops across the holes. -/
theorem modelLetters_inr (P : HandlebodyDensity.Tuple G) (i : Fin g) :
    modelLetters g P (Sum.inr i) =
      prefixProd P.y i.rev * (P.s i.rev)⁻¹ * (prefixProd P.y i.rev)⁻¹ := by
  simp [modelLetters, lowerTuple, Tuple.standard]

/-- The generators of the lower tuple only see the first `g` entries. -/
private theorem standard_lowerTuple_congr {P P' : HandlebodyDensity.Tuple G}
    (h : (∀ i < g, P.x i = P'.x i) ∧ ∀ i < g, P.s i = P'.s i) :
    (lowerTuple P).standard g = (lowerTuple P').standard g :=
  Tuple.standard_congr (fun i hi => by simp [lowerTuple, Tuple.y, h.1 i hi, h.2 i hi])
    fun i hi => by simp [lowerTuple, h.2 i hi]

/-- The letters of a tuple with standard generators are standard generators. -/
theorem isStandardSurfaceGenerators_modelLetters {P : HandlebodyDensity.Tuple G}
    (h : IsStandardSurfaceGenerators (fun i => P.standard g (i, 0)) fun i => P.standard g (i, 1)) :
    IsStandardSurfaceGenerators (modelLetters g P ∘ Sum.inl) (modelLetters g P ∘ Sum.inr) := by
  set P₀ := ofStandard g (FreeGroup.of : Fin g × Fin 2 → FreeGroup (Fin g × Fin 2))
  have hP₀ : P₀.standard g = FreeGroup.of := standard_ofStandard g _
  set e := FreeGroup.lift ((lowerTuple P₀).standard g)
  have hpair : ∀ Q : HandlebodyDensity.Tuple G,
      (fun p : Fin g × Fin 2 => ![Q.standard g (p.1, 0), Q.standard g (p.1, 1)] p.2) =
        Q.standard g := fun Q => by
    funext ⟨i, j⟩
    fin_cases j <;> rfl
  have he : Function.Involutive e := fun w => by
    refine DFunLike.congr_fun (FreeGroup.ext_hom (e.comp e) (MonoidHom.id _) fun p => ?_) w
    simp only [MonoidHom.comp_apply, e, FreeGroup.lift_apply_of, MonoidHom.id_apply]
    have h1 := congrFun (Tuple.standard_map e g (lowerTuple P₀)) p
    rw [← lowerTuple_map, ofStandard_map e g] at h1
    have h2 : e ∘ FreeGroup.of = (lowerTuple P₀).standard g := funext fun _ => by simp [e]
    rw [h2, standard_lowerTuple_congr (ofStandard_standard g (lowerTuple P₀)),
      lowerTuple_lowerTuple, hP₀] at h1
    exact h1.symm
  have h' : IsStandardSurfaceGenerators (fun i => (lowerTuple P).standard g (i, 0))
      fun i => (lowerTuple P).standard g (i, 1) := by
    refine isStandardSurfaceGenerators_of_involutive h he ?_ ?_
    · have h0 := Tuple.lift_standard_orientableWord g P₀
      rw [hP₀] at h0
      have h1 : FreeGroup.lift (FreeGroup.of : Fin g × Fin 2 → _)
          (SurfaceWord.orientableWord g) = SurfaceWord.orientableWord g :=
        DFunLike.congr_fun (FreeGroup.ext_hom _ (MonoidHom.id _) fun p => by simp) _
      rw [h1] at h0
      conv_rhs => rw [h0]
      rw [Tuple.lift_standard_orientableWord, mul_inv_rev, inv_inv]
      have hy : (lowerTuple P₀).y = P₀.x :=
        congrArg Tuple.x (lowerTuple_lowerTuple P₀)
      rw [hy]
      rfl
    · rw [hpair, hpair]
      refine FreeGroup.ext_hom _ _ fun p => ?_
      have h1 := congrFun (Tuple.standard_map (FreeGroup.lift (P.standard g)) g (lowerTuple P₀)) p
      have h2 : FreeGroup.lift (P.standard g) ∘ FreeGroup.of = P.standard g :=
        funext fun _ => by simp
      rw [← lowerTuple_map, ofStandard_map, h2,
        standard_lowerTuple_congr (ofStandard_standard g P)] at h1
      simpa [e] using h1
  exact isStandardSurfaceGenerators_exchange h'

/-- Standard generators with the pair at one place turned over. -/
theorem isStandardSurfaceGenerators_turn {a b : Fin g → G} (h : IsStandardSurfaceGenerators a b)
    (i : Fin g) :
    IsStandardSurfaceGenerators (Function.update a i (⁅a i, b i⁆ * (a i)⁻¹))
      (Function.update b i (a i * (b i)⁻¹ * (a i)⁻¹)) := by
  set A := FreeGroup.of (i, (0 : Fin 2))
  set B := FreeGroup.of (i, (1 : Fin 2))
  let t : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2) := FreeGroup.lift fun p =>
    if p.1 = i then ![⁅A, B⁆ * A⁻¹, A * B⁻¹ * A⁻¹] p.2 else FreeGroup.of p
  let t' : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2) := FreeGroup.lift fun p =>
    if p.1 = i then ![B * A⁻¹ * B⁻¹, B * A * B⁻¹ * A⁻¹ * B⁻¹] p.2 else FreeGroup.of p
  let E : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2) := MonoidHom.toMulEquiv t t'
    (FreeGroup.ext_hom _ _ fun ⟨l, j⟩ => by
      by_cases hl : l = i
      · subst hl
        fin_cases j <;> simp [t, t', A, B, commutatorElement_def] <;> group
      · simp [t, t', hl])
    (FreeGroup.ext_hom _ _ fun ⟨l, j⟩ => by
      by_cases hl : l = i
      · subst hl
        fin_cases j <;> simp [t, t', A, B, commutatorElement_def] <;> group
      · simp [t, t', hl])
  have hW : E (SurfaceWord.orientableWord g) = SurfaceWord.orientableWord g := by
    show t _ = _
    simp only [SurfaceWord.orientableWord, map_list_prod, List.map_ofFn, Function.comp_def,
      map_commutatorElement]
    refine congrArg List.prod (List.ofFn_inj.2 (funext fun l => ?_))
    by_cases hl : l = i
    · subst hl
      simp [t, A, B, commutatorElement_def]
      group
    · simp [t, hl]
  set L := FreeGroup.lift fun p : Fin g × Fin 2 => ![a p.1, b p.1] p.2
  set L' := FreeGroup.lift fun p : Fin g × Fin 2 =>
    ![Function.update a i (⁅a i, b i⁆ * (a i)⁻¹) p.1,
      Function.update b i (a i * (b i)⁻¹ * (a i)⁻¹) p.1] p.2
  have hL : L' = L.comp E.toMonoidHom := FreeGroup.ext_hom _ _ fun ⟨l, j⟩ => by
    show _ = L (t (FreeGroup.of (l, j)))
    by_cases hl : l = i
    · subst hl
      fin_cases j <;> simp [L', L, t, A, B, commutatorElement_def]
    · simp [L', L, t, hl]
  refine ⟨?_, ?_⟩
  · show Function.Surjective L'
    rw [hL, MonoidHom.coe_comp]
    exact h.surjective.comp E.surjective
  · show L'.ker = _
    refine Subgroup.map_injective (f := E.toMonoidHom) E.injective ?_
    rw [hL, ← MonoidHom.comap_ker, Subgroup.map_comap_eq_self_of_surjective
        (f := E.toMonoidHom) E.surjective,
      Subgroup.map_normalClosure _ E.toMonoidHom E.surjective, Set.image_singleton, h.ker_eq]
    exact congrArg (fun w => Subgroup.normalClosure {w}) hW.symm

/-- The letters with the colour pairs of a tuple with standard generators are standard
generators. -/
theorem isStandardSurfaceGenerators_colourLetters {P : HandlebodyDensity.Tuple G}
    (h : IsStandardSurfaceGenerators (fun i => P.standard (g + 2) (i, 0))
      fun i => P.standard (g + 2) (i, 1)) :
    IsStandardSurfaceGenerators (colourLetters g P ∘ Sum.inl) (colourLetters g P ∘ Sum.inr) := by
  have h' := isStandardSurfaceGenerators_turn (isStandardSurfaceGenerators_conjugate
    (isStandardSurfaceGenerators_modelLetters h) (prefixProd P.y 2)⁻¹) (Fin.natAdd g 1)
  have hshift : ∀ k, prefixProd P.y (k + 2) = prefixProd P.y 2 *
      prefixProd (fun l => P.y (l + 2)) k := fun k => by
    induction k with
    | zero => exact (mul_one _).symm
    | succ k ih =>
      rw [prefixProd_succ (n := k), show k + 1 + 2 = k + 2 + 1 by omega, prefixProd_succ, ih,
        mul_assoc]
  have hy : (⟨fun k => P.x (k + 2), fun k => P.s (k + 2)⟩ : HandlebodyDensity.Tuple G).y =
      fun k => P.y (k + 2) := rfl
  have hrev : ∀ i : Fin g, ((Fin.castAdd 2 i).rev : ℕ) = (i.rev : ℕ) + 2 := fun i => by
    simp only [Fin.val_rev, Fin.val_castAdd]
    omega
  have hne : ∀ i : Fin g, Fin.castAdd 2 i ≠ Fin.natAdd g (1 : Fin 2) := fun i => by
    simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_one]
    omega
  have h0 : ((Fin.natAdd g (0 : Fin 2)).rev : ℕ) = 1 := by simp [Fin.val_rev]
  have h1 : ((Fin.natAdd g (1 : Fin 2)).rev : ℕ) = 0 := by simp [Fin.val_rev]
  have h01 : Fin.natAdd g (0 : Fin 2) ≠ Fin.natAdd g 1 := by simp [Fin.ext_iff]
  convert h' using 1
  · funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [colourLetters, Function.comp_apply, Sum.elim_inl, Fin.append_left,
        Function.update_of_ne (hne i), modelLetters_inl, hrev, hy]
      rw [hshift i.rev]
      group
    · fin_cases j
      · simp only [colourLetters, Function.comp_apply, Sum.elim_inl, Fin.append_right,
          Fin.zero_eta, Matrix.cons_val_zero, Function.update_of_ne h01, modelLetters_inl, h0,
          prefixProd_succ, prefixProd_zero]
        group
      · simp only [colourLetters, Function.comp_apply, Sum.elim_inl, Fin.append_right,
          Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Function.update_self,
          modelLetters_inl, modelLetters_inr, h1, prefixProd_succ, prefixProd_zero,
          commutatorElement_def, Tuple.y]
        group
  · funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [colourLetters, Function.comp_apply, Sum.elim_inr, Fin.append_left,
        Function.update_of_ne (hne i), modelLetters_inr, hrev, hy]
      rw [hshift i.rev]
      group
    · fin_cases j
      · simp only [colourLetters, Function.comp_apply, Sum.elim_inr, Fin.append_right,
          Fin.zero_eta, Matrix.cons_val_zero, Function.update_of_ne h01, modelLetters_inr, h0,
          prefixProd_succ, prefixProd_zero]
        group
      · simp only [colourLetters, Function.comp_apply, Sum.elim_inr, Fin.append_right,
          Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Function.update_self,
          modelLetters_inl, modelLetters_inr, h1, prefixProd_succ, prefixProd_zero, Tuple.y]
        group

end ConjectureProofs.Semiclassical

end
