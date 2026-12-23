import Canon.Bridge.Proofs.SpinModular.DegreeVanishing
import Canon.Bridge.Proofs.SpinModular.Link.UnitComponent
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedExistence

/-!
# An invertible loop beside a coloured link

A loop coloured by the braiding class of a character `χ` beside a framed link whose components are
coloured by simple classes multiplies the value by its dimension, its twist to the power of its
framing and `χ` of the degrees weighted by the linking numbers with the loop.

## Main results

* `Canon.RibbonValue.value_loops_of_invertible`
* `Canon.SpinModular.value_loops_braidingClass`
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe w v u

namespace Canon.RibbonValue

open SpinModular

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C]
  [HasScalarEnd_o k (𝟙_ C)] {J : C} {a : k}

open scoped Classical in
/-- **An invertible loop beside a coloured link is a scalar.** -/
theorem value_loops_of_invertible (ha0 : a ≠ 0) (ha : (β_ J J).hom = a • 𝟙 (J ⊗ J))
    (hd2 : qdim k J ^ 2 = 1) {L L' : SpatialFramedLink} (i : Fin L.numComponents)
    (e : Fin L'.numComponents ≃ {l : Fin L.numComponents // l ≠ i})
    (hb : ∀ j, L'.toFramedLink.band j = L.toFramedLink.band (e j).1)
    (c : Fin L.numComponents → C) (hi : c i ≅ J) (u : Fin L'.numComponents → k)
    (hu0 : ∀ j, u j ≠ 0)
    (hu : ∀ j, (β_ J (c (e j).1)).hom ≫ (β_ (c (e j).1) J).hom =
      u j • 𝟙 (J ⊗ c (e j).1)) :
    value k (withLoops (emptyGraph C) L.toFramedLink c (disjoint_emptyGraph _)) =
      qdim k J * (a * qdim k J) ^ L.framingNumber i *
        (∏ j, u j ^ L.linkingMatrix i (e j).1) *
          value k (withLoops (emptyGraph C) L'.toFramedLink (fun j => c (e j).1)
            (disjoint_emptyGraph _)) := by
  obtain ⟨d, hd⟩ := L.exists_isNumberedDiagram
  let col : Fin L.numComponents → C := fun l => if l = i then 𝟙_ C else c l
  have hcol : ∀ l, l ≠ i → col l = c l := fun l hl => if_neg hl
  have hunit : value k (withLoops (emptyGraph C) L'.toFramedLink (fun j => c (e j).1)
      (disjoint_emptyGraph _)) =
      value k (withLoops (emptyGraph C) L.toFramedLink col (disjoint_emptyGraph _)) := by
    rw [value_loops_of_iso_unit i e hb col (eqToIso (if_pos rfl))]
    refine congrArg (fun f => value k (withLoops (emptyGraph C) L'.toFramedLink f
      (disjoint_emptyGraph _))) (funext fun j => ?_)
    exact (hcol _ (e j).2).symm
  let u' : Fin L.numComponents → k := fun l => if h : l = i then 1 else u (e.symm ⟨l, h⟩)
  have hu' : ∀ j, u' (e j).1 = u j := fun j => by
    simp only [u', dif_neg (e j).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  rw [hunit, value_loops_eq_eval L hd, value_loops_eq_eval L hd,
    endScalar_eval_update_tensor ha0 ha hd2 i hd col u' ?_ ?_ c
      ⟨hi ≪≫ (ρ_ J).symm ≪≫ whiskerLeftIso J (eqToIso (if_pos rfl).symm)⟩
      fun l hl => ⟨eqToIso (hcol l hl).symm⟩]
  · refine congrArg (fun z : k => qdim k J * (a * qdim k J) ^ L.framingNumber i * z * _) ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), show u' i = 1 from dif_pos rfl, one_zpow,
      one_mul]
    refine (Finset.prod_bij (fun j _ => (e j).1) (fun j _ => ?_) (fun j _ j' _ h => ?_)
      (fun l hl => ?_) fun j _ => ?_).symm
    · simp [(e j).2]
    · exact e.injective (Subtype.ext h)
    · exact ⟨e.symm ⟨l, Finset.ne_of_mem_erase hl⟩, Finset.mem_univ _, by simp⟩
    · rw [hu']
  · intro l
    by_cases h : l = i
    · simp [u', h]
    · simp [u', h, hu0]
  · intro l
    by_cases h : l = i
    · have key : ∀ X : C, X = 𝟙_ C →
          (β_ J X).hom ≫ (β_ X J).hom = (1 : k) • 𝟙 (J ⊗ X) := by
        rintro X rfl
        rw [one_smul]
        simp [braiding_tensorUnit_left, braiding_tensorUnit_right]
      rw [show u' l = 1 from dif_pos h]
      exact key _ (if_pos h)
    · have key : ∀ X : C, X = c (e (e.symm ⟨l, h⟩)).1 →
          (β_ J X).hom ≫ (β_ X J).hom = u (e.symm ⟨l, h⟩) • 𝟙 (J ⊗ X) := by
        rintro X rfl
        exact hu _
      rw [show u' l = u (e.symm ⟨l, h⟩) from dif_neg h]
      exact key _ (by rw [hcol l h, Equiv.apply_symm_apply])

end General

end Canon.RibbonValue

namespace Canon.SpinModular

open RibbonValue

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [Finite (SimpleClass C)]
  [HasScalarEnd_o ℂ (𝟙_ C)]
  {G : Type*} [AddCommGroup G] {deg : SimpleClass C → G} {χ : AddChar G ℂ} {j : SimpleClass C}

open scoped Classical in
/-- **A loop in a braiding class.** -/
theorem value_loops_braidingClass (hS : IsUnit (sMatrix ℂ C)) (h : IsDegree ℂ deg)
    (hj : IsBraidingClass deg χ j) {L L' : SpatialFramedLink} (i : Fin L.numComponents)
    (e : Fin L'.numComponents ≃ {l : Fin L.numComponents // l ≠ i})
    (hb : ∀ l, L'.toFramedLink.band l = L.toFramedLink.band (e l).1)
    (f : Fin L'.numComponents → SimpleClass C) (c : Fin L.numComponents → C) (hi : c i ≅ j.rep)
    (hc : ∀ l, c (e l).1 = (f l).rep) :
    value ℂ (withLoops (emptyGraph C) L.toFramedLink c (disjoint_emptyGraph _)) =
      qdim ℂ j.rep * twistScalar ℂ j.rep ^ L.framingNumber i *
        χ (∑ l, L.linkingMatrix i (e l).1 • deg (f l)) *
          value ℂ (withLoops (emptyGraph C) L'.toFramedLink (fun l => (f l).rep)
            (disjoint_emptyGraph _)) := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory ℂ (C := C)
  have hd0 := qdim_simple_ne_zero (k := ℂ) j.rep
  have hmon : ∀ (l : Fin L'.numComponents) (X : C), X = (f l).rep →
      (β_ j.rep X).hom ≫ (β_ X j.rep).hom = χ (deg (f l)) • 𝟙 (j.rep ⊗ X) := by
    rintro l X rfl
    exact hj.braiding_comp_braiding hS h (f l)
  rw [value_loops_of_invertible (div_ne_zero (twistScalar_ne_zero j.rep) hd0)
      (hj.braiding_self hS h) (hj.qdim_sq hS h) i e hb c hi (fun l => χ (deg (f l)))
      (fun l => (IsUnit.map χ.toMonoidHom (Group.isUnit _)).ne_zero)
      (fun l => hmon l _ (hc l)), div_mul_cancel₀ _ hd0]
  refine congrArg₂ (· * ·)
    (congrArg (fun z : ℂ => qdim ℂ j.rep * twistScalar ℂ j.rep ^ L.framingNumber i * z) ?_)
    (congrArg (fun g => value ℂ (withLoops (emptyGraph C) L'.toFramedLink g
      (disjoint_emptyGraph _))) (funext hc))
  induction (Finset.univ : Finset (Fin L'.numComponents)) using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, AddChar.map_add_eq_mul, ih,
      AddChar.map_zsmul_eq_zpow]

end Canon.SpinModular

end
