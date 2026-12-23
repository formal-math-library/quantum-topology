import Canon.Lemmas.ComplementaryLemmas.Quasicategory.DiscreteGroup
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.Functions
import Canon.Lemmas.ComplementaryLemmas.Spectral.StrictTensorGroup

/-!
# Picard spaces in the theory of functions

In the theory of functions with values in a field `K` the invertible sheaves are the functions
without zeros, and the only line bundle is the constant function one. So the Picard spaces are the
discrete groups of functions with values in the groups `Kˣ` and `1`.

## Main definitions and results

* `ComplementaryLemmas.Spectral.FiniteSets.Functions.isInvertibleSheaf_iff`: the invertible sheaves.
* `ComplementaryLemmas.Spectral.FiniteSets.Functions.isLineBundle_iff`: the line bundles.
* `ComplementaryLemmas.Spectral.FiniteSets.Functions.picardSpaces`: the Picard spaces.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open ComplementaryLemmas.OrderNerve

noncomputable section

namespace ComplementaryLemmas.Spectral.FiniteSets.Functions

/-- The pullback of functions with values in a monoid, on their powers. -/
def powersPullback (A : Type w) [AddCommMonoid A] {T U : Type w} (f : U → T) :
    powers (T → A) ⟶ powers (U → A) where
  app n := ↾fun (a : Fin n → T → A) i x => a i (f x)
  naturality m n g := by
    refine ConcreteCategory.hom_ext _ _ fun (a : Fin m → T → A) => funext fun (j : Fin n) =>
      funext fun x => ?_
    change (∑ i with basedMap g (some i) = some j, a i) (f x) =
      (∑ i with basedMap g (some i) = some j, fun x => a i (f x)) x
    rw [Finset.sum_apply, Finset.sum_apply]

variable {D : Type w} [Category.{w} D] (F : D ⥤ Type w)

/-- The functions on the points with values in a monoid, with their powers. -/
def functionGroups (A : Type w) [AddCommMonoid A] :
    Dᵒᵖ ⥤ FinBasedSet.Skel ⥤ kanComplexNerve.KanCat.{w} where
  obj T := groupPowers (F.obj T.unop → A)
  map f := Functor.whiskerRight (powersPullback A (F.map f.unop)) DerivedGeometry.discreteKanComplex
  map_id T := by
    rw [unop_id, F.map_id]
    rfl
  map_comp f g := by
    rw [unop_comp, F.map_comp]
    exact Functor.whiskerRight_comp (powersPullback A (F.map f.unop))
      (powersPullback A (F.map g.unop)) _

/-- The functions with values in a group are commutative group objects in spaces. -/
theorem isSegalCommGroup_functionGroups (A : Type w) [AddCommGroup A] (X : Dᵒᵖ) :
    IsSegalCommGroup
      (segalNerve.{w, w + 1} ((functionGroups F A).obj X) ≫ CoherentNerve.ofNerve _) :=
  isSegalCommGroup_discreteGroup

variable {F} {K : Type w} [Field K] {H : Subgroup Kˣ}

/-- The functions with values in a group `H` of scalars, as a family. -/
abbrev unitsOf {T : Type w} (t : Fin 1 → T → Additive H) : FieldFunction K T :=
  fun x => ((t 0 x).toMul : Kˣ)

/-- The members of the family are different. -/
theorem unitsOf_injective {T : Type w} : Function.Injective (unitsOf (H := H) (T := T)) :=
  fun s t h => funext fun i => funext fun x => by
    obtain rfl := Subsingleton.elim i 0
    exact congrArg Additive.ofMul (Subtype.ext (Units.ext (congrFun h x)))

/-- The sum of two functions with values in `H` is their product. -/
theorem unitsOf_fold {T : Type w} (a : Fin 2 → T → Additive H) :
    unitsOf ((powers (T → Additive H)).map (FinBasedSet.fold 2) a) =
      unitsOf ((powers (T → Additive H)).map (FinBasedSet.rho 2 0) a) *
        unitsOf ((powers (T → Additive H)).map (FinBasedSet.rho 2 1) a) := by
  rw [powers_map_fold, powers_map_rho, powers_map_rho, Fin.sum_univ_two]
  rfl

section Group

variable (E : ∀ X : (functions K F).dmStacks _⦋0⦌, ((functions K F).qcoh X).Subcomplex)
  (hE : ∀ X {d} (x : (nerve (FieldFunction K (F.obj (nerveEquiv X)))).obj d),
    x ∈ (E X).obj d ↔ ∃ t, x = (constAt (unitsOf (H := H))).app _ t)

include hE

/-- The functions with values in `H` are closed under products. -/
theorem range_tensor_le (X) :
    Subcomplex.range (((E X).ι ⊗ₘ (E X).ι) ≫ (functions K F).tensor X) ≤ E X := by
  rintro d _ ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
  obtain ⟨s, rfl⟩ := (hE X x).1 hx
  obtain ⟨t, rfl⟩ := (hE X y).1 hy
  exact (hE X _).2 ⟨fun i => s i + t i, simplex_ext fun _ => rfl⟩

/-- The functions with values in `H` are closed under pullback. -/
theorem le_preimage_pullback {U X : (functions K F).dmStacks _⦋0⦌} (f : Edge U X) :
    E X ≤ (E U).preimage ((functions K F).pullback f) := by
  rintro d x hx
  obtain ⟨s, rfl⟩ := (hE X x).1 hx
  exact (hE U _).2 ⟨fun i x => s i (pointMap F f x), simplex_ext fun _ => rfl⟩

variable [∀ X, KanComplex (E X : SSet.{w})]

/-- The functions with values in `H` are the space of sheaves with values in `H`. -/
def unitsIso (X : (functions K F).dmStacks _⦋0⦌) :
    (groupPowers (F.obj (nerveEquiv X) → Additive H)).obj (show FinBasedSet.Skel from (1 : ℕ)) ≅
      ⟨E X, inferInstance⟩ :=
  ObjectProperty.isoMk _ (@asIso _ _ _ _ (Subcomplex.lift (constAt (unitsOf (H := H))) (by
      rintro d _ ⟨t, rfl⟩
      exact (hE X _).2 ⟨t, rfl⟩))
    (isIso_lift_constAt unitsOf_injective _ fun hx => (hE X _).1 hx))

/-- **The functions with values in `H`**, as a group of sheaves under the tensor product. -/
def tensorGroup : (functions K F).TensorGroup E :=
  strictTensorGroup (C := functions K F) (𝟙 (nerve D))
    (isSegalCommGroup_functionGroups F (Additive H)) (unitsIso E hE) (range_tensor_le E hE)
    (fun X => nonempty_homotopy_of_eq (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _
      fun (a : Fin 2 → F.obj (nerveEquiv X) → Additive H) =>
        Subtype.ext (simplex_ext fun _ => unitsOf_fold a))))
    (le_preimage_pullback E hE) fun _ => rfl

end Group

/-- If a class of sheaves consists of the functions with values in `H`, then the simplices of its
space are constant. -/
theorem mem_equivalenceCore_iff {T : Type w} {S : (nerve (FieldFunction K T)) _⦋0⦌ → Prop}
    (hS : ∀ L, S L ↔ ∃ t, value L = unitsOf (H := H) t) {d : SimplexCategoryᵒᵖ}
    (x : (nerve (FieldFunction K T)).obj d) :
    x ∈ ((nerve (FieldFunction K T)).equivalenceCore S).obj d ↔
      ∃ t, x = (constAt (unitsOf (H := H))).app _ t := by
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := (hS _).1 (hx.1 (SimplexCategory.const _ _ 0))
    exact ⟨t, simplex_ext fun i => (eq_const hx.2 i).trans ht⟩
  · rintro ⟨t, rfl⟩
    exact ⟨fun _ => (hS _).2 ⟨t, rfl⟩, fun _ => ⟨(Edge.InvStruct.invStructId
      (nerveEquiv.symm (unitsOf t))).ofEq (simplex_ext fun _ => rfl)⟩⟩

variable {X : (functions K F).dmStacks _⦋0⦌}
  (L : (nerve (FieldFunction K (F.obj (nerveEquiv X)))) _⦋0⦌)

/-- The invertible sheaves are the functions without zeros. -/
theorem isInvertibleSheaf_iff : (functions K F).IsInvertibleSheaf X L ↔
    ∃ t, value L = unitsOf (H := (⊤ : Subgroup Kˣ)) t := by
  refine ⟨fun ⟨L', ⟨e⟩⟩ => ?_, fun ⟨t, ht⟩ => ⟨nerveEquiv.symm (inverse (value L)),
    areEquivalent_of_eq (value_ext fun x => ?_)⟩⟩
  · have h (x : F.obj (nerveEquiv X)) : value L x * value L' x = 1 :=
      congrFun (congrArg value (eq_of_iso e)) x
    exact ⟨fun _ x => .ofMul ⟨Units.mkOfMulEqOne _ _ (h x), trivial⟩, rfl⟩
  · refine mul_inv_cancel₀ (a := value L x) ?_
    rw [ht]
    exact Units.ne_zero _

/-- The only line bundle is the constant function one. -/
theorem isLineBundle_iff : (functions K F).IsLineBundle X L ↔
    ∃ t, value L = unitsOf (H := (⊥ : Subgroup Kˣ)) t := by
  refine ⟨fun ⟨U, f, hf, ⟨e⟩⟩ => ⟨fun _ _ => 0, ?_⟩, fun ⟨t, ht⟩ =>
    ⟨X, Edge.id X, isSplitEpi_id X, ?_⟩⟩
  · have : IsSplitEpi (nerve.homEquiv f) := hf
    obtain rfl : L = nerveEquiv.symm 1 :=
      eq_of_pullback_eq (surjective_of_isSplitEpi F (nerve.homEquiv f)) (eq_of_iso e)
    rfl
  · refine areEquivalent_of_eq (value_ext fun x => (congrFun ht _).trans ?_)
    exact congrArg Units.val (Subgroup.mem_bot.1 (t 0 _).toMul.2)

variable (K F) in
/-- **The Picard spaces** of the theory of functions. -/
def picardSpaces : (functions K F).PicardSpaces where
  pic := tensorGroup (functions K F).lineBundles fun _ _ =>
    mem_equivalenceCore_iff isLineBundle_iff
  picNatural := tensorGroup (functions K F).invertibleSheaves fun _ _ =>
    mem_equivalenceCore_iff isInvertibleSheaf_iff

end ComplementaryLemmas.Spectral.FiniteSets.Functions
