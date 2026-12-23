import Canon.Export.Invariant.ColouredClosureValue
import Canon.Lemmas.Dichromatic.CutTrace
import Canon.Lemmas.Dichromatic.SplitUnion
import Canon.Lemmas.ReshetikhinTuraev.ColourSum
import Canon.Lemmas.ReshetikhinTuraev.CutTrace
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# Tests for the value of a coloured braid closure

* the empty braid has value `1` and one strand the dimension of its colour;
* one positive crossing gives the trace of the twist, the full twist the Hopf pairing of the two
  colours;
* conjugate braids have the same values, the colours being carried along the strands, and braids
  side by side have the product of the values;
* a colouring that is not constant on the components of the closure has value `0`;
* on braid words with colours constant on components it is the scalar of the coloured trace used
  for the surgery formula;
* in the semion category a positive crossing of the generator has value `i`, a negative one `-i`,
  the trefoil `-i`, the full twist of the generator with the unit `1`, and a positive crossing of
  the generator beside a strand coloured by the unit `i`.
-/

noncomputable section

universe w v u

namespace Export.ColouredClosureValueSanity

open CategoryTheory MonoidalCategory Limits TensorCat
open ReshetikhinTuraev (Component braidClosureValue.colouredTrace)

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {ι : Type*} {J : ι → C} [HasBiproduct J]

/-- The closure of the empty braid is the empty link. -/
theorem value_empty (hθ : IsTwist θ) (h1 : 𝟙 (𝟙_ C) ≠ 0) (g : Fin 0 → ι) :
    colouredClosureValue k θ J (1 : Braid.BraidGroup 0) g = 1 := by
  have h0 : (BraidRep.rep (⨁ J) 0 (1 : Braid.BraidGroup 0)).hom = 𝟙 _ := by
    rw [map_one]; rfl
  unfold colouredClosureValue
  rw [h0, Category.comp_id]
  exact (congrArg (endScalar k) (ribbonDim_unit θ hθ.app_unit)).trans (endScalar_id k h1)

/-- The closure of one strand is the unknot with framing `0`. -/
theorem value_one_strand (i : ι) :
    colouredClosureValue k θ J (1 : Braid.BraidGroup 1) (fun _ => i) =
      ribbonScalarDim k θ (J i) := by
  have h0 : (BraidRep.rep (⨁ J) 1 (1 : Braid.BraidGroup 1)).hom = 𝟙 _ := by
    rw [map_one]; rfl
  unfold colouredClosureValue ribbonScalarDim
  rw [h0, Category.comp_id]
  congr 1
  change ribbonTrace θ ((biproduct.π J i ≫ biproduct.ι J i) ⊗ₘ 𝟙 (𝟙_ C)) = _
  rw [tensorHom_id, show (biproduct.π J i ≫ biproduct.ι J i) ▷ 𝟙_ C =
    (ρ_ (⨁ J)).hom ≫ (biproduct.π J i ≫ biproduct.ι J i) ≫ (ρ_ (⨁ J)).inv by simp,
    ribbonTrace_comm]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ReshetikhinTuraev.ribbonTrace_π_ι θ J i

/-- A positive kink contributes the twist. -/
theorem value_positive_crossing (hθ : IsTwist θ) (i : ι) :
    colouredClosureValue k θ J (Braid.BraidGroup.σ (n := 2) 0) (fun _ => i) =
      endScalar k (ribbonTrace θ (θ.hom.app (J i))) :=
  congrArg (endScalar k) (ReshetikhinTuraev.ribbonTrace_cut_rep_σ θ J hθ i)

/-- The positive Hopf link has the Hopf pairing of its two colours. -/
theorem value_full_twist (i j : ι) :
    colouredClosureValue k θ J (Braid.BraidGroup.σ (n := 2) 0 * Braid.BraidGroup.σ (n := 2) 0)
        ![i, j] = endScalar k (sPairing θ (J i) (J j)) := by
  unfold colouredClosureValue
  rw [map_mul]
  exact congrArg (endScalar k) (ReshetikhinTuraev.ribbonTrace_cut_rep_σ_mul_σ θ J i j)

/-- Conjugate braids have the same closure: the colours are carried along the strands. -/
theorem value_conj {n : ℕ} (α β : Braid.BraidGroup n) (g : Fin n → ι) :
    colouredClosureValue k θ J (α * β * α⁻¹) g =
      colouredClosureValue k θ J β (g ∘ ⇑(Braid.BraidGroup.toPerm n α)) := by
  have h := ReshetikhinTuraev.tensorPowMap_comp_rep α
    ((fun p => biproduct.π J (g p) ≫ biproduct.ι J (g p)) ∘ ⇑(Braid.BraidGroup.toPerm n α))
  rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one,
    Function.comp_id] at h
  have hinv : (BraidRep.rep (⨁ J) n α).hom ≫ (BraidRep.rep (⨁ J) n α).inv = 𝟙 _ :=
    Iso.hom_inv_id _
  unfold colouredClosureValue
  rw [map_mul, map_mul, map_inv]
  change endScalar k (ribbonTrace θ (_ ≫ (BraidRep.rep (⨁ J) n α).inv ≫
    (BraidRep.rep (⨁ J) n β).hom ≫ (BraidRep.rep (⨁ J) n α).hom)) = _
  rw [← Category.assoc, ← Category.assoc, ribbonTrace_comm, ← Category.assoc, ← Category.assoc,
    ← h, Category.assoc _ _ (BraidRep.rep (⨁ J) n α).inv, hinv, Category.comp_id]
  rfl

open ReshetikhinTuraev Dichromatic in
/-- Two braids side by side have the product of their values. -/
theorem value_splitUnion (hθ : IsTwist θ) (hk : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {a b : ℕ} (w : List (Fin (a - 1) × Bool)) (w' : List (Fin (b - 1) × Bool))
    (g : Fin (b + a) → ι) :
    colouredClosureValue k θ J (Braid.BraidGroup.mk (b + a) (FreeGroup.mk (splitUnion w w'))) g =
      colouredClosureValue k θ J (Braid.BraidGroup.mk a (FreeGroup.mk w)) (g ∘ leftPos b) *
        colouredClosureValue k θ J (Braid.BraidGroup.mk b (FreeGroup.mk w')) (g ∘ rightPos a) := by
  unfold colouredClosureValue
  rw [rep_mk_splitUnion, tensorPowMap_split (⨁ J) a]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [tensorHom_comp_tensorHom_assoc, ribbonTrace_conj, ribbonTrace_tensorHom hθ,
    endScalar_comp hk]
  rfl

/-- A colouring that changes along a component of the closure has value `0`. -/
theorem value_eq_zero [MonoidalPreadditive C] {n : ℕ} (β : Braid.BraidGroup n) (g : Fin n → ι)
    (p : Fin n) (h : g (Braid.BraidGroup.toPerm n β p) ≠ g p) :
    colouredClosureValue k θ J β g = 0 := by
  refine (congrArg (endScalar k) (ReshetikhinTuraev.ribbonTrace_tensorPowMap_comp_rep_eq_zero θ β
    _ (fun q => by simp) p ?_)).trans (endScalar_zero k _)
  rw [Category.assoc, biproduct.ι_π_ne_assoc J h.symm, zero_comp, comp_zero]

/-- On a braid word whose colours are constant on the components it is the coloured trace of the
surgery formula. -/
theorem value_eq_colouredTrace {n : ℕ} (w : List (Fin (n - 1) × Bool)) (col : Component w → ι) :
    colouredClosureValue k θ J (Braid.BraidGroup.mk n (FreeGroup.mk w))
        (fun p => col (Component.mk w p)) =
      endScalar k (braidClosureValue.colouredTrace θ J w col) :=
  rfl

end General

section Semion

open TensorCat.VecG groupCohomology

/-- A positive crossing of the semion has value `i`. -/
theorem semion_positive_crossing :
    colouredClosureValue ℂ (VecG.twist VecG.semion)
        (fun _ : Unit => VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) genTwo)
        (Braid.BraidGroup.σ (n := 2) 0) (fun _ => ()) = Complex.I := by
  refine (value_eq_colouredTrace (n := 2) ℂ [((0 : Fin 1), true)] fun _ => ()).trans ?_
  rw [ReshetikhinTuraev.endScalar_colouredTrace_vecG_const VecG.semion (fun _ : Unit => genTwo) (),
    semion_braid, if_pos ⟨rfl, rfl⟩, ReshetikhinTuraev.sum_sum_linkingMatrix]
  simp [imagUnit]

/-- The unknot with framing `0` coloured by the semion has value `1`. -/
theorem semion_one_strand :
    colouredClosureValue ℂ (VecG.twist VecG.semion)
        (fun _ : Unit => VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) genTwo)
        (1 : Braid.BraidGroup 1) (fun _ => ()) = 1 :=
  (value_one_strand ℂ ()).trans (ribbonScalarDim_twist_single VecG.semion _)

/-- A negative crossing of the semion has value `-i`. -/
theorem semion_negative_crossing :
    colouredClosureValue ℂ (VecG.twist VecG.semion)
        (fun _ : Unit => VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) genTwo)
        (Braid.BraidGroup.σ (n := 2) 0)⁻¹ (fun _ => ()) = -Complex.I := by
  refine (value_eq_colouredTrace (n := 2) ℂ [((0 : Fin 1), false)] fun _ => ()).trans ?_
  rw [ReshetikhinTuraev.endScalar_colouredTrace_vecG_const VecG.semion (fun _ : Unit => genTwo) (),
    semion_braid, if_pos ⟨rfl, rfl⟩, ReshetikhinTuraev.sum_sum_linkingMatrix]
  simp [imagUnit]

/-- The right-handed trefoil with framing `3` coloured by the semion has value `i³ = -i`. -/
theorem semion_trefoil :
    colouredClosureValue ℂ (VecG.twist VecG.semion)
        (fun _ : Unit => VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) genTwo)
        (Braid.BraidGroup.σ (n := 2) 0 * Braid.BraidGroup.σ (n := 2) 0 *
          Braid.BraidGroup.σ (n := 2) 0) (fun _ => ()) = -Complex.I := by
  refine (value_eq_colouredTrace (n := 2) ℂ
    [((0 : Fin 1), true), ((0 : Fin 1), true), ((0 : Fin 1), true)] fun _ => ()).trans ?_
  rw [ReshetikhinTuraev.endScalar_colouredTrace_vecG_const VecG.semion (fun _ : Unit => genTwo) (),
    semion_braid, if_pos ⟨rfl, rfl⟩, ReshetikhinTuraev.sum_sum_linkingMatrix]
  simp [imagUnit]

/-- A full twist of the semion with the unit object has value `1`. -/
theorem semion_full_twist_with_unit :
    colouredClosureValue ℂ (VecG.twist VecG.semion)
        (fun b : Bool => VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)
          (if b then genTwo else 1))
        (Braid.BraidGroup.σ (n := 2) 0 * Braid.BraidGroup.σ (n := 2) 0) ![true, false] = 1 := by
  obtain ⟨e⟩ := nonempty_unit_iso_single (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle VecG.semion)
  rw [value_full_twist]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [sPairing_congr _ (Iso.refl _) e.symm,
    sPairing_unit_right]
  exact ribbonScalarDim_twist_single VecG.semion _

/-- Of three strands with the colours semion, semion and unit the first two cross: the value is
`i`. -/
theorem semion_crossing_beside_unit :
    colouredClosureValue ℂ (VecG.twist VecG.semion)
        (fun b : Bool => VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)
          (if b then genTwo else 1))
        (Braid.BraidGroup.σ (n := 3) 0) ![true, true, false] = Complex.I := by
  refine (value_splitUnion ℂ (VecG.isTwist_twist _) VecG.unit_end (a := 2) (b := 1)
    [((0 : Fin 1), true)] [] ![true, true, false]).trans ?_
  have e : (![true, true, false] : Fin 3 → Bool) ∘ Dichromatic.leftPos (a := 2) 1 =
      fun _ => true := by
    funext p
    fin_cases p <;> rfl
  have e' : (![true, true, false] : Fin 3 → Bool) ∘ Dichromatic.rightPos (b := 1) 2 =
      fun _ => false := by
    funext p
    fin_cases p
    rfl
  rw [e, e']
  refine (congrArg₂ (· * ·) (ReshetikhinTuraev.endScalar_colouredTrace_vecG_const VecG.semion
    (fun b : Bool => if b then genTwo else 1) true (n := 2) [((0 : Fin 1), true)])
    (ReshetikhinTuraev.endScalar_colouredTrace_vecG_const VecG.semion
      (fun b : Bool => if b then genTwo else 1) false (n := 1) [])).trans ?_
  rw [semion_braid, semion_braid, if_pos ⟨rfl, rfl⟩, ReshetikhinTuraev.sum_sum_linkingMatrix,
    ReshetikhinTuraev.sum_sum_linkingMatrix]
  simp [imagUnit]

end Semion

end Export.ColouredClosureValueSanity

end
