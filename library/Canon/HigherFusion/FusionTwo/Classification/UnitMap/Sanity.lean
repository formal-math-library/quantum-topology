import Canon.HigherFusion.FusionTwo.Classification.UnitMap
import Canon.HigherFusion.FusionTwo.Classification.EndUnit.Sanity
import Canon.Lemmas.ShortProofs.HigherFusion.EndMapBraiding

/-!
# Tests for the functors on endomorphisms of units

Induced functors are linear, the identity induces the identity and composites induce composites,
along whatever maps of objects.  Doubling the degrees of lines induces the doubling of the
endomorphisms of the unit, which keeps scalars and composition.  The unit acts on its own
endomorphisms by the identity.  Induced functors are braided: they carry each braiding to the
braiding of the images, so none reverses a braiding that is not symmetric.
-/

namespace HigherFusion.UnitSanity

open CategoryTheory Bicategory MonoidalCategory

universe w u

variable {k : Type w} [Field k] {ι : Type}

/-- A strict functor induces a functor; the identity induces the identity. -/
theorem endMap_id_eq (D : LinearGrayCat.{w, u} k ι) (i : ι) :
    LinearGrayCat.Functor.endMap (LinearGrayCat.Functor.id D) i = 𝟭 (D.EndUnit i) := rfl

/-- `Ω` is functorial: a composite of strict functors, along whatever maps of objects, induces the
composite of the induced functors. -/
theorem endMap_comp_functor {ι ι' ι'' : Type} {D : LinearGrayCat.{w, u} k ι}
    {E : LinearGrayCat.{w, u} k ι'} {F : LinearGrayCat.{w, u} k ι''} {f : ι → ι'} {g : ι' → ι''}
    (Φ : LinearGrayCat.Functor D E f) (Ψ : LinearGrayCat.Functor E F g) (i : ι) :
    (Φ.comp Ψ).endMap i = Φ.endMap i ⋙ Ψ.endMap (f i) :=
  Φ.endMap_comp_eq Ψ i

/-- Induced functors are linear. -/
theorem endMap_linear {ι ι' : Type} {D : LinearGrayCat.{w, u} k ι}
    {E : LinearGrayCat.{w, u} k ι'} {f : ι → ι'} (Φ : LinearGrayCat.Functor D E f) (i : ι)
    {z z' : D.EndUnit i} (r : k) (η θ : z ⟶ z') :
    (Φ.endMap i).map (r • η + θ) = r • (Φ.endMap i).map η + (Φ.endMap i).map θ := by
  have := ((Φ.fn i i).linear (D.unit i) (D.unit i)).1
  have := ((Φ.fn i i).linear (D.unit i) (D.unit i)).2
  have : (Φ.endMap i).Additive := inferInstanceAs
    ((Φ.fn i i).map (D.unit i) (D.unit i) ⋙ LinearTwoCat.castEnd (Φ.obj_unit i)).Additive
  have : (Φ.endMap i).Linear k := inferInstanceAs
    (((Φ.fn i i).map (D.unit i) (D.unit i) ⋙ LinearTwoCat.castEnd (Φ.obj_unit i)).Linear k)
  rw [Functor.map_add, Functor.map_smul]

/-- The unit acts on its own endomorphisms by the identity. -/
theorem actRight_unit (D : LinearGrayCat.{w, u} k ι) (i : ι) (z : D.EndUnit i) :
    HEq ((D.actRight (D.unit i)).obj z) z :=
  (LinearTwoCat.castEnd_obj_heq _ _).trans
    (LinearTwoCat.heq_obj (D.tensor_unit _) (D.tensor_unit _) (D.right_unit _ _) z)

/-- The functor induced by the identity keeps an endomorphism of the unit that is not the
identity. -/
theorem exists_endMap_obj_ne :
    ∃ (D : LinearGrayCat.{0, 0} ℚ (Fin 1)) (z : D.EndUnit 0),
      (LinearGrayCat.Functor.endMap (LinearGrayCat.Functor.id D) 0).obj z = z ∧
        z ≠ 𝟙 (D.unit 0) :=
  ⟨powLines, (⟨1, rfl⟩ : ScalarTwoCat.Arrow (k := ℚ) (A := ℕ) ⟨(1 : PUnit)⟩ ⟨(1 : PUnit)⟩), rfl,
    fun h => one_ne_zero (congrArg (fun q => q.val) h : (1 : ℕ) = 0)⟩

/-- Merging two objects keeps the endomorphisms of the unit of each: the functor along the
constant map of objects induces the identity. -/
theorem endMap_merge (E : LinearGrayCat.{w, u} k (Fin 1)) (i : Fin 2) :
    LinearGrayCat.Functor.endMap
      ((GrayCatSanity.functorReindexEquiv (fun _ : Fin 2 => 0) (E.reindex fun _ => 0) E).symm
        (𝟙 _)) i = 𝟭 (E.EndUnit 0) := rfl

/-! ### A functor that is not the identity -/

/-- Lines graded by the natural numbers with trivial interchange. -/
abbrev natLines : LinearGrayCat.{0, 0} ℚ (Fin 1) :=
  ScalarTwoCat.gray ℚ PUnit ℕ (fun _ _ => 1) (fun _ _ _ => (mul_one 1).symm)
    fun _ _ _ => (mul_one 1).symm

/-- Doubling of degrees, as a strict 2-functor. -/
def doubleFun : LinearTwoFun (ScalarTwoCat.twoCat ℚ PUnit.{1} ℕ)
    (ScalarTwoCat.twoCat ℚ PUnit.{1} ℕ) (fun x => ⟨x.pt⟩) where
  map _ _ := ScalarTwoCat.translate (O' := PUnit.{1}) (A' := ℕ) (fun o => o)
    (nsmulAddMonoidHom (α := ℕ) 2) (RingHom.id ℚ)
  linear _ _ := ⟨{ map_add := rfl }, { map_smul := fun _ _ => rfl }⟩
  map_id _ := rfl
  map_comp _ _ := ScalarTwoCat.Arrow.ext (map_add (nsmulAddMonoidHom (α := ℕ) 2) _ _)
  map_whiskerLeft _ _ _ _ := ScalarTwoCat.cell_ext (by
    erw [ScalarTwoCat.comp_val, ScalarTwoCat.comp_val, ScalarTwoCat.eqToHom_val,
      ScalarTwoCat.eqToHom_val, one_mul, mul_one]
    rfl)
  map_whiskerRight _ _ := ScalarTwoCat.cell_ext (by
    erw [ScalarTwoCat.comp_val, ScalarTwoCat.comp_val, ScalarTwoCat.eqToHom_val,
      ScalarTwoCat.eqToHom_val, one_mul, mul_one]
    rfl)

/-- Doubling of degrees, as a strict functor of lines. -/
def double : LinearGrayCat.Functor natLines natLines where
  obj _ _ x := ⟨x.pt⟩
  fn _ _ := doubleFun
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left _ _ _ := ScalarTwoCat.functor_heq rfl rfl (fun _ => rfl) fun _ => rfl
  fn_right _ _ _ := ScalarTwoCat.functor_heq rfl rfl (fun _ => rfl) fun _ => rfl
  fn_interchange _ _ := ScalarTwoCat.cell_heq rfl rfl (map_add (nsmulAddMonoidHom (α := ℕ) 2) _ _)
    (map_add (nsmulAddMonoidHom (α := ℕ) 2) _ _) rfl

/-- Doubling sends the endomorphism of degree `m` of the unit to that of degree `2 m`; on
2-morphisms it keeps scalars. -/
theorem endMap_double :
    (∀ z : natLines.EndUnit 0, ((double.endMap 0).obj z).val = 2 * z.val) ∧
      ∀ {z z' : natLines.EndUnit 0} (η : z ⟶ z'),
        ((double.endMap 0).map η).val = η.val :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Doubling twice quadruples, and a composite goes to the composite: `Ω` is functorial and
monoidal. -/
theorem endMap_double_comp (z z' : natLines.EndUnit 0) :
    (((double.comp double).endMap 0).obj z).val = 4 * z.val ∧
      ((double.endMap 0).obj (z ≫ z')).val = 2 * z.val + 2 * z'.val ∧
      (double.endMap 0).obj (z ≫ z') = (double.endMap 0).obj z ≫ (double.endMap 0).obj z' :=
  ⟨(Nat.mul_assoc 2 2 _).symm, Nat.mul_add 2 _ _, double.endMap_comp 0 z z'⟩

/-! ### Induced functors are braided -/

/-- An induced functor carries the braiding to the braiding of the images. -/
theorem endMap_map_braiding {D E : LinearGrayCat.{w, u} k ι} (Φ : LinearGrayCat.Functor D E)
    (i : ι) (z z' : D.EndUnit i) :
    (Φ.endMap i).map (β_ z z').hom =
      eqToHom (Φ.endMap_comp i z z') ≫ (β_ ((Φ.endMap i).obj z) ((Φ.endMap i).obj z')).hom ≫
        eqToHom (Φ.endMap_comp i z' z).symm :=
  ShortProofs.HigherFusion.endMap_map_braiding Φ i z z'

open ShortProofs.HigherFusion in
/-- Doubling carries the braiding `1/16` of the generator, which is not symmetric, to the braiding
`1/16` of the doubled degree. -/
theorem endMap_double_braiding :
    let Φ := pullbackFunctor ℚ PUnit.{1} (fun m n : ℕ => Units.mk0 (2 : ℚ) two_ne_zero ^ (m * n))
      (pow_mul_add_left _) (pow_mul_add_right _) (nsmulAddMonoidHom (α := ℕ) 2)
    ∀ z, z.val = 1 →
      ScalarTwoCat.Cell.val ((Φ.endMap 0).map (β_ z z).hom) = (1 / 16 : ℚ) ∧
      ScalarTwoCat.Cell.val (β_ ((Φ.endMap 0).obj z) ((Φ.endMap 0).obj z)).hom = (1 / 16 : ℚ) ∧
      (β_ z z).hom ≫ (β_ z z).hom ≠ 𝟙 (z ⊗ z) :=
  endMap_map_braiding_double

open ShortProofs.HigherFusion in
/-- An induced endofunctor of lines with interchange `2 ^ (m * n)` fixes the generator, and none
goes to the lines with the inverse interchange: the braiding is preserved, not reversed. -/
theorem endMap_preserves_braiding :
    (∀ Φ : LinearGrayCat.Functor (lines (Units.mk0 2 two_ne_zero))
        (lines (Units.mk0 2 two_ne_zero)), ((Φ.endMap 0).obj (lineGen _)).val = 1) ∧
      IsEmpty (LinearGrayCat.Functor (lines (Units.mk0 2 two_ne_zero))
        (lines (Units.mk0 2 two_ne_zero)⁻¹)) :=
  ⟨endMap_lineGen_val, isEmpty_functor_inverse⟩

end HigherFusion.UnitSanity
