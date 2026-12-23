import Canon.CategoryTheory.Monoidal.Tannakian.Gentle
import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SplitClassification
import Canon.Lemmas.ComplementaryLemmas.GentleTannakian.BraidedInverse
import Canon.Lemmas.ComplementaryLemmas.GentleTannakian.Compact
import Canon.Lemmas.ComplementaryLemmas.GentleTannakian.LeftComplete
import Canon.Lemmas.CategoryTheory.ExactPairingBiproduct
import Canon.Lemmas.CategoryTheory.GradedModuleObject
import Canon.Lemmas.CategoryTheory.SplitMonoGraded
import Canon.Topology.Algebra.Module.LinearlyCompact.Sanity
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Tests of gentle Tannakian categories

Vector spaces, with the identity as fibre functor, are a gentle Tannakian category
(`isGentle_vectSetup`). Here `Vect_ℚ` is the derived category of vector spaces with the tensor
product of complexes, which is the usual tensor product in the sense of the definition
(`isUsualTensorProduct_vect`). The direct sum is not, and no category whose unit is zero has a
fibre functor (`not_isZero_unit`).
-/

namespace GentleSanity

universe w u v₁ u₁

open CategoryTheory Limits MonoidalCategory Pretriangulated

section LeftComplete

variable {H : Type u₁} [Category.{v₁} H] [Preadditive H] [HasZeroObject H] [HasShift H ℤ]
  [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H] {t : Triangulated.TStructure H}

/-- Characterisation: a left-complete t-structure is left-separated: an object lying in every
`H^{≤ -n}` is zero. -/
theorem isZero_of_forall_le (h : t.IsLeftComplete) (X : H) (hX : ∀ n : ℕ, t.le (-(n : ℤ)) X) :
    IsZero X := by
  obtain ⟨P, hP, δ, hT⟩ := h.1 X
  have hz : ∀ n : ℕ, IsZero ((t.truncGE (-(n : ℤ))).obj X) := fun n => by
    have : t.IsLE X (-((n + 1 : ℕ) : ℤ)) := ⟨hX (n + 1)⟩
    exact t.isZero_truncGE_obj_of_isLE (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by omega) X
  have hPt : IsZero P.pt := by
    rw [IsZero.iff_id_eq_zero]
    exact Fan.IsLimit.hom_ext hP _ _ fun n => (hz n).eq_of_tgt _ _
  exact Triangle.isZero₁_of_isZero₂₃ _ hT hPt hPt

end LeftComplete

section Setup

variable {e : Type u} [Field e] [HasDerivedCategory.{w} (ModuleCat.{u} e)]
  [MonoidalCategory (DerivedCategory (ModuleCat.{u} e))]
  [SymmetricCategory (DerivedCategory (ModuleCat.{u} e))]
  {H : Type u₁} [Category.{v₁} H] [Preadditive H] [HasZeroObject H] [HasShift H ℤ]
  [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H] [Linear e H]
  [MonoidalCategory H] [SymmetricCategory H] [MonoidalPreadditive H] [MonoidalLinear e H]
  [HasCoproducts.{v₁} H] {t : Triangulated.TStructure H}
  (S : GentleTannakianSetup e H t)

omit [SymmetricCategory (DerivedCategory (ModuleCat.{u} e))] in
/-- Value: the cohomology of the unit of a monoidal structure on `Vect_e` that satisfies the Künneth
formula is `e` in degree zero. -/
theorem nonempty_homology_unit_iso [(ComplementaryLemmas.gradedCohomology e).Monoidal] :
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{u} e) 0).obj (𝟙_ _) ≅
      ModuleCat.of e e) := by
  let i : (GradedObject.eval 0).obj (𝟙_ (GradedObject ℤ (ModuleCat.{u} e))) ≅ ModuleCat.of e e :=
    GradedObject.Monoidal.tensorUnit₀ (C := ModuleCat.{u} e) (I := ℤ)
  exact ⟨(GradedObject.eval 0).mapIso
    (Functor.Monoidal.εIso (ComplementaryLemmas.gradedCohomology e)).symm ≪≫ i⟩

/-- Non-instance: a monoidal structure with zero unit, such as the direct sum, is not the usual
tensor product on `Vect_e`. -/
theorem not_isUsualTensorProduct_of_isZero (h : IsZero (𝟙_ (DerivedCategory (ModuleCat.{u} e)))) :
    ¬ ComplementaryLemmas.IsUsualTensorProduct e := by
  rintro ⟨_, -⟩
  obtain ⟨i⟩ := nonempty_homology_unit_iso (e := e)
  have := ModuleCat.subsingleton_of_isZero ((Functor.map_isZero
    (DerivedCategory.homologyFunctor (ModuleCat.{u} e) 0) h).of_iso i.symm)
  exact not_subsingleton e this

include S in
/-- Characterisation: the unit of a category with a fibre functor is not zero. In particular the
zero category has no fibre functor. -/
theorem not_isZero_unit : ¬ IsZero (𝟙_ H) := fun h =>
  not_isUsualTensorProduct_of_isZero ((S.oblv.map_isZero h).of_iso (Functor.Monoidal.εIso S.oblv))
    S.isUsualTensorProduct

open ZeroObject in
/-- Characterisation: the fibre functor of a gentle Tannakian setup detects zero objects. -/
theorem isZero_of_isZero_oblv (X : H) (hX : IsZero (S.oblv.obj X)) : IsZero X := by
  have h0 : IsZero (S.oblv.obj (0 : H)) := S.oblv.map_isZero (isZero_zero H)
  have : IsIso (S.oblv.map (0 : X ⟶ 0)) :=
    ⟨⟨0, hX.eq_of_src _ _, h0.eq_of_src _ _⟩⟩
  have : IsIso (0 : X ⟶ 0) := isIso_of_reflects_iso _ S.oblv
  exact IsZero.of_iso (isZero_zero H) (asIso (0 : X ⟶ 0))

/-- Characterisation: the fibre functor of a gentle Tannakian setup maps the heart of `H` into
`Vect_e^♥`. -/
theorem oblv_mem_heart (X : H) (hX : t.heart X) :
    DerivedCategory.TStructure.t.heart (S.oblv.obj X) := by
  obtain ⟨h₁, h₂⟩ := (t.mem_heart_iff X).1 hX
  exact (DerivedCategory.TStructure.t.mem_heart_iff _).2
    ⟨⟨S.le_obj 0 X h₁.le⟩, ⟨S.ge_obj 0 X h₂.ge⟩⟩

variable {S}

/-- Characterisation: in a gentle Tannakian category, a dualizable `h` in the heart has all
`Hom(1_H, h[i])` of finite dimension. -/
theorem finiteDimensional_of_hasRightDual (hS : S.IsGentle) (X : H) (hX : t.heart X)
    [HasRightDual X] (i : ℤ) : FiniteDimensional e (𝟙_ H ⟶ X⟦i⟧) :=
  hS.finiteDimensional X hX ((hS.isCompactObject_iff_dualizable X hX).2 ⟨inferInstance⟩) i

/-- Characterisation: in a gentle Tannakian category there is `n` such that for every `h` in the
heart with `oblv_H h` compact, `Hom(1_H, h[i])` is finite-dimensional, and zero for `i > n`. -/
theorem exists_bound_of_isCompactObject_oblv (hS : S.IsGentle) :
    ∃ n : ℕ, ∀ X : H, t.heart X → Preadditive.IsCompactObject (S.oblv.obj X) → ∀ i : ℤ,
      FiniteDimensional e (𝟙_ H ⟶ X⟦i⟧) ∧ ((n : ℤ) < i → Subsingleton (𝟙_ H ⟶ X⟦i⟧)) := by
  obtain ⟨n, hn, -⟩ := hS.amplitude
  refine ⟨n, fun X hX hc i => ⟨hS.finiteDimensional X hX
    ((hS.isCompactObject_iff_oblv X hX).2 hc) i, hn X ?_ i⟩⟩
  exact ((t.mem_heart_iff X).1 hX).1.le

/-- Characterisation: in a gentle Tannakian category, an object of the heart whose image under
`oblv_H` is compact is dualizable. -/
theorem nonempty_hasRightDual_of_oblv (hS : S.IsGentle) (X : H) (hX : t.heart X)
    (hc : Preadditive.IsCompactObject (S.oblv.obj X)) : Nonempty (HasRightDual X) :=
  (hS.isCompactObject_iff_dualizable X hX).1 ((hS.isCompactObject_iff_oblv X hX).2 hc)

end Setup

section Compact

open ZeroObject in
/-- Degenerate: the zero object of a preadditive category is compact (`Hom(0, -) = 0`). -/
theorem isCompactObject_zero {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] :
    Preadditive.IsCompactObject (0 : C) := by
  intro J
  have hz : ∀ Y : C, IsZero ((preadditiveCoyoneda.obj (Opposite.op (0 : C))).obj Y) := fun Y =>
    @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun f g => (isZero_zero C).eq_of_src f g⟩
  exact ⟨fun {K} => ⟨fun {c} _ => ⟨{
    desc := fun s => 0
    fac := fun s j => (hz _).eq_of_src _ _
    uniq := fun s m _ => (hz _).eq_of_src _ _ }⟩⟩⟩

/-- Instance: `ℚ` is a (nonzero) compact object of `ModuleCat ℚ`: `Hom(ℚ, -)` is the forgetful
functor to abelian groups (`f ↦ f 1`), which preserves colimits. -/
theorem isCompactObject_moduleCat_self : Preadditive.IsCompactObject (ModuleCat.of ℚ ℚ) := fun _ =>
  preservesColimitsOfShape_of_natIso (NatIso.ofComponents
    (F := preadditiveCoyoneda.obj (Opposite.op (ModuleCat.of ℚ ℚ)))
    (G := forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat)
    (fun M => AddEquiv.toAddCommGrpIso
      (ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf ℚ ℚ M).toAddEquiv))
    (fun _ => rfl)).symm

/-- Non-instance: the countable direct sum `ℚ^{(ℕ)} = ∐_ℕ ℚ` is not compact in `ModuleCat ℚ`: if
`Hom(ℚ^{(ℕ)}, -)` preserved this coproduct, the identity would factor through a finite subsum.
The germ at `∞` of the diagonal entries `n ↦ (ιₙ ≫ g ≫ pₙ)(1)` vanishes on every `f ≫ ιⱼ` but
is `1` on the identity. -/
theorem not_isCompactObject_sigma :
    ¬ Preadditive.IsCompactObject (∐ fun _ : ℕ => ModuleCat.of ℚ ℚ) := by
  intro h
  set K := Discrete.functor fun _ : ℕ => ModuleCat.of ℚ ℚ
  set X := ∐ fun _ : ℕ => ModuleCat.of ℚ ℚ
  have := h ℕ
  have hc := isColimitOfPreserves (preadditiveCoyoneda.obj (Opposite.op X))
    (colimit.isColimit K)
  let p : ℕ → (X ⟶ ModuleCat.of ℚ ℚ) := fun n =>
    Sigma.desc fun m => if m = n then 𝟙 _ else 0
  have hp : ∀ m n, Sigma.ι (fun _ : ℕ => ModuleCat.of ℚ ℚ) m ≫ p n =
      if m = n then 𝟙 _ else 0 := fun m n => Sigma.ι_desc _ _
  let d : (X ⟶ X) → ℕ → ℚ := fun g n => (Sigma.ι _ n ≫ g ≫ p n).hom (1 : ℚ)
  let φ : (X ⟶ X) →+ Filter.Germ Filter.atTop ℚ :=
    { toFun := fun g => Filter.Germ.ofFun (d g)
      map_zero' := by
        rw [show d 0 = 0 from funext fun n => by simp [d]]
        rfl
      map_add' := fun f g => by
        rw [show d (f + g) = d f + d g from funext fun n => by simp [d]]
        rfl }
  have hd : ∀ (g : X ⟶ ModuleCat.of ℚ ℚ) (j n : ℕ), j < n →
      d (g ≫ Sigma.ι (fun _ : ℕ => ModuleCat.of ℚ ℚ) j) n = 0 := fun g j n hn => by
    change (Sigma.ι _ n ≫ (g ≫ Sigma.ι (fun _ : ℕ => ModuleCat.of ℚ ℚ) j) ≫ p n).hom
      (1 : ℚ) = 0
    rw [Category.assoc, hp, if_neg hn.ne, Limits.comp_zero, Limits.comp_zero]
    rfl
  have key := hc.hom_ext (f := AddCommGrpCat.ofHom φ) (f' := 0) fun ⟨j⟩ => by
    ext f
    change Filter.Germ.ofFun (d (f ≫ Sigma.ι (fun _ : ℕ => ModuleCat.of ℚ ℚ) j)) =
      Filter.Germ.ofFun 0
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [Filter.eventually_gt_atTop j] with n hn
    exact hd f j n hn
  have h1 : Filter.Germ.ofFun (d (𝟙 X)) = Filter.Germ.ofFun (l := Filter.atTop) 0 :=
    congrArg (fun ψ => ψ.hom (𝟙 X)) key
  obtain ⟨n, hn⟩ := (Filter.Germ.coe_eq.1 h1).exists
  change (Sigma.ι _ n ≫ 𝟙 X ≫ p n).hom (1 : ℚ) = 0 at hn
  rw [Category.id_comp, hp, if_pos rfl] at hn
  exact one_ne_zero hn

end Compact

section Adic

/-- The grading of `M` concentrated in degree `0`. -/
def concentrated (M : Type*) [AddCommGroup M] : ℤ → AddSubgroup M :=
  fun n => if n = 0 then ⊤ else ⊥

/-- Degenerate: for `a = 0` every graded module is `a`-adically complete. -/
theorem isGradedAdicComplete_zero {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (ℳ : ℤ → AddSubgroup M) (d : ℤ) : Module.IsGradedAdicComplete ℳ d (0 : A) := by
  intro n t ht
  refine ⟨t, ⟨ht, fun i => by simp⟩, fun m hm => funext fun i => ?_⟩
  simpa using hm.2 i

/-- Non-instance: `ℚ` is not `2`-adically complete over `ℤ` (`lim(ℚ ← ℚ ← ⋯) ≠ 0`). -/
theorem not_isGradedAdicComplete_rat :
    ¬ Module.IsGradedAdicComplete (concentrated ℚ) 0 (2 : ℤ) := by
  intro h
  obtain ⟨m, -, hm⟩ := h 0 0 (by simp [concentrated])
  have h₁ := hm 0 ⟨by simp [concentrated], fun i => by simp⟩
  have h₂ := hm (fun i => (1 / 2 : ℚ) ^ i) ⟨by simp [concentrated], fun i => by
    simp only [Pi.zero_apply, pow_succ]
    rw [zsmul_eq_mul]
    ring⟩
  have := congrFun (h₁.trans h₂.symm) 0
  simp at this

/-- Non-instance: `ℤ` is not `2`-adically complete (`lim¹(ℤ ← ℤ ← ⋯) = ℤ₂/ℤ ≠ 0`): the sequence
`(1, 0, 1, 0, …)` is not of the form `(mᵢ - 2 mᵢ₊₁)`, as `m₀` would be `-1/3`. -/
theorem not_isGradedAdicComplete_int :
    ¬ Module.IsGradedAdicComplete (concentrated ℤ) 0 (2 : ℤ) := by
  intro h
  obtain ⟨m, ⟨-, hm⟩, -⟩ := h 0 (fun i => if i % 2 = 0 then 1 else 0) (by simp [concentrated])
  simp only [smul_eq_mul] at hm
  have key : ∀ j : ℕ, 3 * m 0 + 1 = 4 ^ j * (3 * m (2 * j) + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have a := hm (2 * j)
      have b := hm (2 * j + 1)
      simp only [Nat.mul_mod_right, if_true] at a
      have hb : (2 * j + 1) % 2 = 1 := by omega
      simp only [hb, one_ne_zero, if_false] at b
      rw [ih, pow_succ, show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
      linear_combination (3 * 4 ^ j) * a + (6 * 4 ^ j) * b
  have hlt : ∀ k : ℕ, k < 4 ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  set N := (3 * m 0 + 1).natAbs
  have hN := congrArg Int.natAbs (key N)
  rw [Int.natAbs_mul, Int.natAbs_pow] at hN
  have h1 : 1 ≤ (3 * m (2 * N) + 1).natAbs := by omega
  have := Nat.mul_le_mul_left ((4 : ℤ).natAbs ^ N) h1
  have := hlt N
  simp only [Int.reduceAbs] at *
  omega

/-- Instance: `ℤ/4` is `2`-adically complete (`2` is nilpotent: `mᵢ = tᵢ + 2 tᵢ₊₁`). -/
theorem isGradedAdicComplete_zmod_four :
    Module.IsGradedAdicComplete (concentrated (ZMod 4)) 0 (2 : ZMod 4) := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  intro n t ht
  simp only [mul_zero, sub_zero] at ht ⊢
  refine ⟨fun i => t i + (t (i + 1) + t (i + 1)),
    ⟨fun i => add_mem (ht i) (add_mem (ht _) (ht _)), fun i => ?_⟩, fun m hm => funext fun i => ?_⟩
  · simp only [smul_eq_mul]
    linear_combination (-t (i + 2)) * h4
  · have a := hm.2 i
    have b := hm.2 (i + 1)
    simp only [smul_eq_mul] at a b
    linear_combination a + 2 * b + m (i + 2) * h4

end Adic

section Vect

open RT.Witnesses.Topology.Algebra.Module.LinearlyCompact

/-- Graded vector spaces, with the symmetry `x ⊗ y ↦ (-1) ^ (p * q) • y ⊗ x`. -/
@[instance_reducible]
noncomputable def koszulBraided : BraidedCategory (GradedObject ℤ VectRat) where
  braiding := Koszul.braiding
  braiding_naturality_right _ _ _ f := Koszul.braiding_naturality_right f
  braiding_naturality_left f _ := Koszul.braiding_naturality_left f
  hexagon_forward := Koszul.hexagon_forward
  hexagon_reverse := Koszul.hexagon_reverse

attribute [local instance high] koszulBraided

/-- A graded vector space as a complex with zero differential. -/
noncomputable abbrev zeroDiff : GradedObject ℤ VectRat ⥤ CochainComplex VectRat ℤ :=
  HomologicalComplex.ofGradedObject VectRat (ComplexShape.up ℤ)

theorem zeroDiff_d (X : GradedObject ℤ VectRat) (i j : ℤ) : (zeroDiff.obj X).d i j = 0 := rfl

open HomologicalComplex in
theorem tensor_d (X Y : GradedObject ℤ VectRat) (i j : ℤ) :
    (zeroDiff.obj X ⊗ zeroDiff.obj Y : CochainComplex VectRat ℤ).d i j = 0 := by
  apply mapBifunctor.hom_ext
  intro p q h
  change ιMapBifunctor _ _ _ _ _ _ _ _ ≫ (mapBifunctor _ _ _ _).d i j = _
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
  have h₁ : mapBifunctor.d₁ (zeroDiff.obj X) (zeroDiff.obj Y) (curriedTensor VectRat)
      (ComplexShape.up ℤ) p q j = 0 := by
    by_cases hj : p + 1 + q = j
    · rw [mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl) _ _ hj,
        zeroDiff_d, Functor.map_zero, zero_app, zero_comp, smul_zero]
    · exact mapBifunctor.d₁_eq_zero' _ _ _ _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl)
        _ _ hj
  have h₂ : mapBifunctor.d₂ (zeroDiff.obj X) (zeroDiff.obj Y) (curriedTensor VectRat)
      (ComplexShape.up ℤ) p q j = 0 := by
    by_cases hj : p + (q + 1) = j
    · rw [mapBifunctor.d₂_eq _ _ _ _ _ (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) _ hj,
        zeroDiff_d, Functor.map_zero, zero_comp, smul_zero]
    · exact mapBifunctor.d₂_eq_zero' _ _ _ _ _ (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl)
        _ hj
  rw [h₁, h₂, add_zero, comp_zero]

/-- The unit complex has zero differential. -/
noncomputable def zeroDiffUnit : 𝟙_ (CochainComplex VectRat ℤ) ≅ zeroDiff.obj (𝟙_ _) :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (GradedObject.eval i).mapIso
    (HomologicalComplex.tensorUnitIso VectRat (ComplexShape.up ℤ)).symm) fun i j _ => by
      have h : (𝟙_ (CochainComplex VectRat ℤ)).d i j = 0 :=
        HomologicalComplex.single_obj_d _ _ _ _ _
      rw [zeroDiff_d, comp_zero, h, zero_comp]

/-- A tensor product of complexes with zero differential is the graded tensor product. -/
noncomputable def zeroDiffTensor (X Y : GradedObject ℤ VectRat) :
    zeroDiff.obj X ⊗ zeroDiff.obj Y ≅ zeroDiff.obj (X ⊗ Y) :=
  HomologicalComplex.Hom.isoOfComponents (fun i => Iso.refl _) fun i j _ => by
    rw [zeroDiff_d, comp_zero, tensor_d, zero_comp]

theorem gr_associativity (X Y Z : GradedObject ℤ VectRat) :
    ((zeroDiffTensor X Y).hom.f :
        gr (zeroDiff.obj X ⊗ zeroDiff.obj Y) ⟶ gr (zeroDiff.obj (X ⊗ Y))) ▷ gr (zeroDiff.obj Z) ≫
      ((zeroDiffTensor (X ⊗ Y) Z).hom.f : gr (zeroDiff.obj (X ⊗ Y)) ⊗ gr (zeroDiff.obj Z) ⟶
        gr (zeroDiff.obj ((X ⊗ Y) ⊗ Z))) ≫ (α_ X Y Z).hom =
    (α_ (gr (zeroDiff.obj X)) (gr (zeroDiff.obj Y)) (gr (zeroDiff.obj Z))).hom ≫
      gr (zeroDiff.obj X) ◁ ((zeroDiffTensor Y Z).hom.f :
        gr (zeroDiff.obj Y ⊗ zeroDiff.obj Z) ⟶ gr (zeroDiff.obj (Y ⊗ Z))) ≫
      ((zeroDiffTensor X (Y ⊗ Z)).hom.f : gr (zeroDiff.obj X) ⊗ gr (zeroDiff.obj (Y ⊗ Z)) ⟶
        gr (zeroDiff.obj (X ⊗ Y ⊗ Z))) := by
  change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
    (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ Y ⊗ Z)
  simp

/-- The complexes with zero differential are closed under tensor products, with the sign rule. -/
@[instance_reducible]
noncomputable def zeroDiffBraided : zeroDiff.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := zeroDiffUnit
      μIso := zeroDiffTensor
      μIso_hom_natural_left := fun _ _ => HomologicalComplex.hom_ext _ _ fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => HomologicalComplex.hom_ext _ _ fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun X Y Z => HomologicalComplex.hom_ext _ _ fun n =>
        congrFun (gr_associativity X Y Z) n
      left_unitality := fun X => HomologicalComplex.hom_ext _ _ fun n => by
        rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
        erw [Category.id_comp]
        rfl
      right_unitality := fun X => HomologicalComplex.hom_ext _ _ fun n => by
        rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
        erw [Category.id_comp]
        rfl }
  braided X Y := HomologicalComplex.hom_ext _ _ fun n => (Category.id_comp _).trans
    ((braidingComplex_hom_f (zeroDiff.obj X) (zeroDiff.obj Y) n).symm.trans
      (Category.comp_id _).symm)

attribute [local instance] zeroDiffBraided

variable [HasDerivedCategory.{0} VectRat]

/-- The tensor product of complexes, on the derived category of vector spaces. -/
@[instance_reducible]
noncomputable def vectMonoidal : MonoidalCategory (DerivedCategory VectRat) :=
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal DerivedCategory.Q
    (HomologicalComplex.quasiIso VectRat (ComplexShape.up ℤ)) (Iso.refl _)))

attribute [local instance] vectMonoidal

/-- The symmetry `x ⊗ y ↦ (-1) ^ (p * q) • y ⊗ x` of the tensor product of complexes. -/
@[instance_reducible]
noncomputable def vectSymmetric : SymmetricCategory (DerivedCategory VectRat) :=
  inferInstanceAs (SymmetricCategory (LocalizedMonoidal DerivedCategory.Q
    (HomologicalComplex.quasiIso VectRat (ComplexShape.up ℤ)) (Iso.refl _)))

attribute [local instance] vectSymmetric

/-- The passage from complexes to the derived category respects tensor products. -/
@[instance_reducible]
noncomputable def braidedQ : (DerivedCategory.Q (C := VectRat)).Braided :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory DerivedCategory.Q
    (HomologicalComplex.quasiIso VectRat (ComplexShape.up ℤ)) (Iso.refl _)).Braided

attribute [local instance] braidedQ

/-- The derived category of vector spaces is the category of graded vector spaces. -/
noncomputable def zeroDiffEquiv : GradedObject ℤ VectRat ≌ DerivedCategory VectRat :=
  have := ModuleCat.splitMonoCategory ℚ
  have := DerivedCategory.isEquivalence_ofGradedObject_comp_Q VectRat
  (zeroDiff ⋙ DerivedCategory.Q).asEquivalence

/-- This equivalence respects tensor products and their symmetries. -/
@[instance_reducible]
noncomputable def braidedZeroDiffEquiv : zeroDiffEquiv.functor.Braided :=
  inferInstanceAs (zeroDiff ⋙ DerivedCategory.Q).Braided

attribute [local instance] braidedZeroDiffEquiv

/-- **Künneth formula.** The tensor product of complexes, with its symmetry, is the usual tensor
product on `Vect_ℚ` in the sense of the definition. -/
theorem isUsualTensorProduct_vect : ComplementaryLemmas.IsUsualTensorProduct ℚ :=
  ComplementaryLemmas.GentleTannakian.exists_monoidal_of_comp zeroDiffEquiv
    (ComplementaryLemmas.gradedCohomology ℚ) (DerivedCategory.ofGradedObjectCompGradedHomologyIso VectRat)

/-- Cohomology in all degrees is an equivalence. -/
theorem isEquivalence_gradedCohomology : (ComplementaryLemmas.gradedCohomology ℚ).IsEquivalence := by
  have := ModuleCat.splitMonoCategory ℚ
  exact DerivedCategory.isEquivalence_gradedHomologyFunctor VectRat

omit [HasDerivedCategory.{0} VectRat] in
theorem preservesLimitsOfShape_eval (J : Type) [SmallCategory J] (i : ℤ) :
    PreservesLimitsOfShape J (GradedObject.eval i : GradedObject ℤ VectRat ⥤ VectRat) :=
  ⟨fun {F} => preservesLimit_of_preserves_limit_cone
    (pi.coneOfConeEvalIsLimit fun _ => limit.isLimit _) (limit.isLimit (F ⋙ Pi.eval _ i))⟩

theorem preservesLimitsOfShape_homologyFunctor (J : Type) [SmallCategory J] (i : ℤ) :
    PreservesLimitsOfShape J (DerivedCategory.homologyFunctor VectRat i) :=
  have := isEquivalence_gradedCohomology
  have := preservesLimitsOfShape_eval J i
  inferInstanceAs (PreservesLimitsOfShape J (ComplementaryLemmas.gradedCohomology ℚ ⋙ GradedObject.eval i))

theorem hasLimitsOfShape_vect (J : Type) [SmallCategory J] :
    HasLimitsOfShape J (DerivedCategory VectRat) :=
  have := isEquivalence_gradedCohomology
  have : HasLimitsOfShape J (GradedObject ℤ VectRat) :=
    ⟨fun F => pi.hasLimit_of_hasLimit_comp_eval (F := F)⟩
  Adjunction.hasLimitsOfShape_of_equivalence (ComplementaryLemmas.gradedCohomology ℚ)

attribute [local instance] preservesLimitsOfShape_homologyFunctor hasLimitsOfShape_vect

/-- `Vect_ℚ` is left-complete in its t-structure. -/
theorem isLeftComplete_vect :
    (DerivedCategory.TStructure.t (C := VectRat)).IsLeftComplete :=
  ComplementaryLemmas.LeftComplete.isLeftComplete

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive in
theorem monoidalPreadditive_vect : MonoidalPreadditive (DerivedCategory VectRat) := by
  obtain ⟨_, -⟩ := isUsualTensorProduct_vect
  have := isEquivalence_gradedCohomology
  have := GradedModuleObject.monoidalPreadditive (k := ℚ) (I := ℤ)
  have : (ComplementaryLemmas.gradedCohomology ℚ).Additive :=
    ⟨fun {_ _ f g} => funext fun i => (DerivedCategory.homologyFunctor VectRat i).map_add⟩
  exact monoidalPreadditive_of_faithful (ComplementaryLemmas.gradedCohomology ℚ)

attribute [local instance] monoidalPreadditive_vect

theorem monoidalLinear_vect : MonoidalLinear ℚ (DerivedCategory VectRat) where
  whiskerLeft_smul X _ _ r f := map_rat_smul (tensorLeft X).mapAddHom r f
  smul_whiskerRight r _ _ f X := map_rat_smul (tensorRight X).mapAddHom r f

theorem preservesCoproducts_tensorLeft (J : Type) (X : DerivedCategory VectRat) :
    PreservesColimitsOfShape (Discrete J) (tensorLeft X) := by
  obtain ⟨_, -⟩ := isUsualTensorProduct_vect
  have := isEquivalence_gradedCohomology
  let G := ComplementaryLemmas.gradedCohomology ℚ
  have : PreservesColimitsOfShape (Discrete J) (tensorLeft X ⋙ G) :=
    preservesColimitsOfShape_of_natIso (Functor.Monoidal.commTensorLeft G X)
  exact preservesColimitsOfShape_of_reflects_of_preserves (tensorLeft X) G

theorem hasCoproducts_vect : HasCoproducts.{0} (DerivedCategory VectRat) :=
  DerivedCategory.hasCoproducts_derivedCategory

attribute [local instance] monoidalLinear_vect preservesCoproducts_tensorLeft hasCoproducts_vect

open DerivedCategory

/-- Cohomology in degree `i`. -/
noncomputable abbrev coh (i : ℤ) : DerivedCategory VectRat ⥤ VectRat := homologyFunctor VectRat i

/-- Vector spaces as complexes in degree zero. -/
noncomputable abbrev single₀ : VectRat ⥤ DerivedCategory VectRat := singleFunctor VectRat 0

/-- The generator of the cohomology of the unit. -/
noncomputable def unitClass : (coh 0).obj (𝟙_ (DerivedCategory VectRat)) :=
  ((singleFunctorCompHomologyFunctorIso VectRat 0).inv.app (𝟙_ VectRat)).hom (1 : ℚ)

/-- A map out of the unit is a class in `H⁰`. -/
noncomputable def unitHom (Z : DerivedCategory VectRat) : (𝟙_ _ ⟶ Z) →+ (coh 0).obj Z where
  toFun f := ((coh 0).map f).hom unitClass
  map_zero' := by simp
  map_add' f g := by simp

theorem isZero_coh_unit {i : ℤ} (hi : i ≠ 0) :
    IsZero ((coh i).obj (𝟙_ (DerivedCategory VectRat))) := by
  rcases hi.lt_or_gt with hi | hi
  · exact isZero_of_isGE (single₀.obj (𝟙_ VectRat)) 0 i hi
  · exact isZero_of_isLE (single₀.obj (𝟙_ VectRat)) 0 i hi

theorem bijective_unitHom (Z : DerivedCategory VectRat) : Function.Bijective (unitHom Z) := by
  have := isEquivalence_gradedCohomology
  let G := ComplementaryLemmas.gradedCohomology ℚ
  let e : (coh 0).obj (𝟙_ _) ≅ 𝟙_ VectRat :=
    (singleFunctorCompHomologyFunctorIso VectRat 0).app (𝟙_ VectRat)
  refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => ?_, fun z => ?_⟩
  · refine G.map_injective (funext fun i => ?_)
    by_cases hi : i = 0
    · subst hi
      refine (cancel_epi e.inv).1 ?_
      ext
      exact hf.trans (congrArg (fun t => (e.inv ≫ t).hom 1) ((coh 0).map_zero _ _)).symm
    · exact (isZero_coh_unit hi).eq_of_src _ _
  · let g : G.obj (𝟙_ _) ⟶ G.obj Z := Function.update (fun _ => 0) 0
      (e.hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ z))
    refine ⟨G.preimage g, ?_⟩
    have h : (coh 0).map (G.preimage g) = e.hom ≫ ModuleCat.ofHom
        (LinearMap.toSpanSingleton ℚ _ z) := (congrFun (G.map_preimage g) 0).trans
          (Function.update_self _ _ _)
    change ((coh 0).map (G.preimage g)).hom unitClass = z
    rw [h]
    have h₁ : e.hom.hom unitClass = (1 : ℚ) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.inv_hom_id) (1 : ℚ)
    exact (congrArg (LinearMap.toSpanSingleton ℚ _ z) h₁).trans (one_smul ℚ z)

/-- The unit of `Vect` is compact. -/
theorem isCompactObject_unit : Preadditive.IsCompactObject (𝟙_ (DerivedCategory VectRat)) := by
  intro J
  exact preservesColimitsOfShape_of_natIso (NatIso.ofComponents
    (F := preadditiveCoyoneda.obj (Opposite.op (𝟙_ (DerivedCategory VectRat))))
    (G := coh 0 ⋙ forget₂ VectRat AddCommGrpCat)
    (fun Z => (AddEquiv.ofBijective (unitHom Z) (bijective_unitHom Z)).toAddCommGrpIso)
    (fun f => by
      ext g
      exact congrArg (fun t => t.hom unitClass) ((coh 0).map_comp g f))).symm

/-- Dualizable objects of `Vect` are compact. -/
theorem isCompactObject_of_hasRightDual (X : DerivedCategory VectRat) [HasRightDual X] :
    Preadditive.IsCompactObject X :=
  ComplementaryLemmas.GentleTannakian.isCompactObject_of_hasRightDual isCompactObject_unit
    (fun _ Z => preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Z)) X

/-- A vector space is the coproduct of the lines on a basis. -/
noncomputable def isColimitBasis (V : VectRat) {B : Type} (b : Module.Basis B ℚ V) :
    IsColimit (Cofan.mk V fun j => (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V (b j)) :
      𝟙_ VectRat ⟶ V)) :=
  Cofan.IsColimit.mk _ (fun s => ModuleCat.ofHom (b.constr ℚ fun j => (s.inj j).hom (1 : ℚ)))
    (fun s j => by
      ext
      simp)
    (fun s m hm => by
      ext : 1
      refine b.ext fun j => ?_
      simp [← hm])

omit [HasDerivedCategory.{0} VectRat] in
theorem finite_range_add {V W : VectRat} {f g : V ⟶ W} (hf : Module.Finite ℚ f.hom.range)
    (hg : Module.Finite ℚ g.hom.range) : Module.Finite ℚ (f + g).hom.range := by
  have h : (f + g).hom.range ≤ f.hom.range ⊔ g.hom.range := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact Submodule.finiteDimensional_of_le h

omit [HasDerivedCategory.{0} VectRat] in
/-- The linear maps of finite rank. -/
def finiteRank (V W : VectRat) : AddSubgroup (V ⟶ W) where
  carrier := {f | Module.Finite ℚ f.hom.range}
  zero_mem' := by
    change Module.Finite ℚ (0 : V →ₗ[ℚ] W).range
    rw [LinearMap.range_zero]
    infer_instance
  add_mem' hf hg := finite_range_add hf hg
  neg_mem' {f} hf := by
    change Module.Finite ℚ (-f.hom).range
    rw [LinearMap.range_neg]
    exact hf

theorem preservesCoproducts_single₀ (J : Type) : PreservesColimitsOfShape (Discrete J) single₀ :=
  inferInstanceAs (PreservesColimitsOfShape (Discrete J)
    (HomologicalComplex.single VectRat (ComplexShape.up ℤ) 0 ⋙ Q))

attribute [local instance] preservesCoproducts_single₀

/-- A complex in degree zero is its cohomology there. -/
noncomputable def cohSingle (V : VectRat) : (coh 0).obj (single₀.obj V) ≅ V :=
  (singleFunctorCompHomologyFunctorIso VectRat 0).app V

/-- A vector space is finite-dimensional if it is compact as a complex. -/
theorem finite_of_isCompactObject (V : VectRat) (h : Preadditive.IsCompactObject (single₀.obj V)) :
    Module.Finite ℚ V := by
  have h₁ : 𝟙 (single₀.obj V) ∈ (finiteRank _ _).comap (coh 0).mapAddHom :=
    ComplementaryLemmas.GentleTannakian.mem_of_isCompactObject h
      (isColimitCofanMkObjOfIsColimit single₀ _ _
        (isColimitBasis V (Module.Basis.ofVectorSpace ℚ V))) _ (fun j g => by
      have : Module.Finite ℚ (𝟙_ VectRat) := inferInstanceAs (Module.Finite ℚ ℚ)
      have := Module.Finite.equiv (cohSingle (𝟙_ VectRat)).toLinearEquiv.symm
      let b := Module.Basis.ofVectorSpace ℚ V
      let f := single₀.map (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V (b j)) : 𝟙_ VectRat ⟶ V)
      change Module.Finite ℚ ((coh 0).map (g ≫ f)).hom.range
      rw [Functor.map_comp]
      exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range ((coh 0).map g).hom
        ((coh 0).map f).hom)) (𝟙 _)
  have h₂ : Module.Finite ℚ ((coh 0).map (𝟙 (single₀.obj V))).hom.range := h₁
  rw [CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.range_id] at h₂
  have := Module.Finite.equiv (Submodule.topEquiv (R := ℚ) (M := (coh 0).obj (single₀.obj V)))
  exact Module.Finite.equiv (cohSingle V).toLinearEquiv

/-- Complexes with finite-dimensional cohomology in degree zero alone are dualizable. -/
theorem nonempty_hasRightDual {X : DerivedCategory VectRat} {V : VectRat} (e : X ≅ single₀.obj V)
    [Module.Finite ℚ V] : Nonempty (HasRightDual X) := by
  have : HasFiniteBiproducts (DerivedCategory VectRat) := .of_hasFiniteProducts
  let b := Module.finBasis ℚ V
  let i (j) : 𝟙_ VectRat ⟶ V := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V (b j))
  let p (j) : V ⟶ 𝟙_ VectRat := ModuleCat.ofHom (b.coord j)
  have h (j k) : i j ≫ p k = if j = k then 𝟙 _ else 0 := by
    ext
    change b.coord k ((1 : ℚ) • b j) = _
    rw [one_smul, b.coord_apply, b.repr_self, Finsupp.single_apply]
    split_ifs <;> rfl
  have h' : ∑ j, p j ≫ i j = 𝟙 V := by
    ext v
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
    exact b.sum_repr v
  refine nonempty_hasRightDual_of_decomposition (Z := fun _ => single₀.obj (𝟙_ VectRat))
    (fun _ => ⟨(inferInstance : HasRightDual (𝟙_ (DerivedCategory VectRat)))⟩)
    (fun j => single₀.map (i j) ≫ e.inv)
    (fun j => e.hom ≫ single₀.map (p j)) (fun j => ?_) (fun j k hjk => ?_) ?_
  · rw [Category.assoc, e.inv_hom_id_assoc, ← Functor.map_comp, h, if_pos rfl]
    exact single₀.map_id _
  · rw [Category.assoc, e.inv_hom_id_assoc, ← Functor.map_comp, h, if_neg hjk, Functor.map_zero]
  · have h₂ := congrArg (fun f => e.hom ≫ single₀.map f ≫ e.inv) h'
    simpa [Functor.map_sum, Preadditive.comp_sum, Preadditive.sum_comp] using h₂

omit [HasDerivedCategory.{0} VectRat] in
/-- Isomorphic objects are compact together. -/
theorem isCompactObject_of_iso {C : Type u₁} [Category.{v₁} C] [Preadditive C] {X Y : C} (e : X ≅ Y)
    (h : Preadditive.IsCompactObject X) : Preadditive.IsCompactObject Y := fun J =>
  have := h J
  preservesColimitsOfShape_of_natIso (preadditiveCoyoneda.mapIso e.symm.op)

/-- In the heart of `Vect`, that is for vector spaces, compact means dualizable. -/
theorem isCompactObject_iff_nonempty_hasRightDual (X : DerivedCategory VectRat)
    (hX : TStructure.t.heart X) :
    Preadditive.IsCompactObject X ↔ Nonempty (HasRightDual X) := by
  rw [heart_eq_essImage] at hX
  obtain ⟨V, ⟨e⟩⟩ := hX
  refine ⟨fun h => ?_, fun ⟨_⟩ => isCompactObject_of_hasRightDual X⟩
  have := finite_of_isCompactObject V (isCompactObject_of_iso e.symm h)
  exact nonempty_hasRightDual e.symm

/-- `Vect`, with the identity as fibre functor. -/
noncomputable def vectSetup : GentleTannakianSetup ℚ (DerivedCategory VectRat) TStructure.t where
  isUsualTensorProduct := isUsualTensorProduct_vect
  oblv := 𝟭 _
  le_obj _ _ h := h
  ge_obj _ _ h := h
  isLeftComplete := isLeftComplete_vect
  preservesCoproducts _ := inferInstance
  tensorLeft_preservesCoproducts _ _ := inferInstance

/-- Vector spaces are a gentle Tannakian category. -/
theorem isGentle_vectSetup : vectSetup.IsGentle where
  isCompactObject_iff_oblv _ _ := Iff.rfl
  isCompactObject_iff_dualizable := isCompactObject_iff_nonempty_hasRightDual
  amplitude := by
    refine ⟨0, fun X hX i hi => ?_, fun X hX i hi => ?_⟩
    · have : X.IsLE 0 := ⟨hX⟩
      have : (X⟦i⟧).IsLE (-i) := TStructure.t.isLE_shift X 0 i (-i) (by omega)
      have := ModuleCat.subsingleton_of_isZero (isZero_of_isLE (X⟦i⟧) (-i) 0 (by omega))
      exact (bijective_unitHom _).1.subsingleton
    · have : X.IsGE 0 := ⟨hX⟩
      have : (X⟦i⟧).IsGE (-i) := TStructure.t.isGE_shift X 0 i (-i) (by omega)
      have := ModuleCat.subsingleton_of_isZero (isZero_of_isGE (X⟦i⟧) (-i) 0 (by omega))
      exact (bijective_unitHom _).1.subsingleton
  finiteDimensional X hX h i := by
    rw [heart_eq_essImage] at hX
    obtain ⟨V, ⟨e⟩⟩ := hX
    have := finite_of_isCompactObject V (isCompactObject_of_iso e.symm h)
    have : Module.Finite ℚ ((coh i).obj (single₀.obj V)) := by
      rcases lt_trichotomy i 0 with hi | rfl | hi
      · have := ModuleCat.subsingleton_of_isZero (isZero_of_isGE (single₀.obj V) 0 i hi)
        infer_instance
      · exact Module.Finite.equiv (cohSingle V).toLinearEquiv.symm
      · have := ModuleCat.subsingleton_of_isZero (isZero_of_isLE (single₀.obj V) 0 i hi)
        infer_instance
    have : Module.Finite ℚ ((coh 0).obj (X⟦i⟧)) := Module.Finite.equiv
      (((coh 0).shiftIso i 0 i (add_zero i)).app X ≪≫ (coh i).mapIso e.symm).toLinearEquiv.symm
    exact Module.Finite.of_injective (unitHom _).toRatLinearMap (bijective_unitHom _).1
  generates P _ h h' X := by
    have := h
    let V := toHeart.objPreimage X
    refine P.prop_of_iso (toHeart.objObjPreimageIso X) (P.prop_of_isColimit
      (isColimitOfPreserves toHeart (isColimitBasis V (Module.Basis.ofVectorSpace ℚ V)))
      fun _ => h' _ isCompactObject_unit)

end Vect

end GentleSanity
