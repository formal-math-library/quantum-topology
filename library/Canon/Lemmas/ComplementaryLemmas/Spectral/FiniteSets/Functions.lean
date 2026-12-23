import Canon.Lemmas.ComplementaryLemmas.Quasicategory.OrderNerve
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.Sheaves

/-!
# Functions as sheaves

Let `D` be a category whose objects have sets of points. The functions on the points with values in
a field form a theory of quasi-coherent sheaves on the objects of `D` with the pointwise product as
tensor product. There is one morphism from a function to another one if they agree outside the zeros
of the first, and none otherwise. The étale surjections are the split epimorphisms; for finite sets
and for finite vector spaces these are the surjective maps.

## Main definitions

* `ComplementaryLemmas.Spectral.FiniteSets.Functions.functions`: the theory.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry.Spectral (QCohStacks)
open ComplementaryLemmas.OrderNerve

noncomputable section

namespace ComplementaryLemmas.Spectral.FiniteSets.Functions

/-- The functions on a set with values in a field. -/
def FieldFunction (K T : Type w) : Type w := T → K

variable {K T U : Type w} [Field K]

instance : CommMonoid (FieldFunction K T) := inferInstanceAs (CommMonoid (T → K))

/-- A function lies below another one if they agree outside its zeros. -/
instance : PartialOrder (FieldFunction K T) where
  le a b := ∀ x, a x = b x ∨ a x = 0
  le_refl _ _ := .inl rfl
  le_trans _ _ _ h h' x := (h x).elim (fun e => e ▸ h' x) .inr
  le_antisymm _ _ h h' := funext fun x => (h x).elim id fun e =>
    (h' x).elim Eq.symm fun e' => e.trans e'.symm

instance : IsOrderedMonoid (FieldFunction K T) where
  mul_le_mul_left _ _ h c x := (h x).imp (congrArg (· * c x)) fun e =>
    (congrArg (· * c x) e).trans (zero_mul _)

/-- The function of a vertex. -/
abbrev value (L : (nerve (FieldFunction K T)) _⦋0⦌) : FieldFunction K T := nerveEquiv L

/-- A vertex is determined by the values of its function. -/
theorem value_ext {L M : (nerve (FieldFunction K T)) _⦋0⦌} (h : ∀ x, value L x = value M x) :
    L = M :=
  nerveEquiv.injective (funext h)

/-- The inverse of a function outside its zeros. -/
def inverse (a : FieldFunction K T) : FieldFunction K T := fun x => (a x)⁻¹

/-- A function times its inverse is one outside its zeros. -/
theorem mul_inverse_le_one (a : FieldFunction K T) : a * inverse a ≤ 1 := fun x => by
  by_cases h : a x = 0
  · exact .inr ((congrArg (· * (a x)⁻¹) h).trans (zero_mul _))
  · exact .inl (mul_inv_cancel₀ h)

/-- The pullback of functions, as a map of nerves. -/
def pullback (f : U → T) : nerve (FieldFunction K T) ⟶ nerve (FieldFunction K U) :=
  nerveMap (Monotone.functor (f := fun a x => a (f x)) fun _ _ h x => h (f x))

/-- Functions are determined by their pullbacks along a surjective map. -/
theorem eq_of_pullback_eq {f : U → T} (hf : Function.Surjective f)
    {L M : (nerve (FieldFunction K T)) _⦋0⦌} (h : (pullback f).app _ L = (pullback f).app _ M) :
    L = M :=
  value_ext fun x => by
    obtain ⟨u, rfl⟩ := hf x
    exact congrFun (congrArg value h) u

/-- A morphism between equal functions is an equivalence. -/
theorem isEquivalence_of_eq {L M : (nerve (FieldFunction K T)) _⦋0⦌} (h : L = M) (e : Edge L M) :
    e.IsEquivalence := by
  subst h
  rw [edge_ext e (Edge.id L)]
  exact isIso_homMk_of_invStruct (Edge.InvStruct.invStructId L)

variable {D : Type w} [Category.{w} D] (F : D ⥤ Type w)

/-- The map of points along an edge. -/
abbrev pointMap {U X : (nerve D) _⦋0⦌} (f : Edge U X) :
    F.obj (nerveEquiv U) → F.obj (nerveEquiv X) :=
  F.map (nerve.homEquiv f)

/-- A split epimorphism is surjective on points. -/
theorem surjective_of_isSplitEpi {X Y : D} (f : X ⟶ Y) [IsSplitEpi f] :
    Function.Surjective (F.map f) :=
  (epi_iff_surjective (F.map f)).1 inferInstance

/-- Identities are split epimorphisms. -/
theorem isSplitEpi_id (X : (nerve D) _⦋0⦌) : IsSplitEpi (nerve.homEquiv (Edge.id X)) :=
  (congrArg IsSplitEpi (nerve.homEquiv_id X)).mpr inferInstance

variable (K) in
/-- **The functions with values in a field, as sheaves.** -/
def functions : QCohStacks.{w} where
  dmStacks := nerve D
  qcoh X := nerve (FieldFunction K (F.obj (nerveEquiv X)))
  tensor _ := OrderNerve.mul
  structureSheaf _ := nerveEquiv.symm 1
  tensor_structureSheaf _ _ := areEquivalent_of_eq (simplex_ext fun _ => mul_one _)
  tensor_assoc _ _ _ _ := areEquivalent_of_eq (simplex_ext fun _ => mul_assoc _ _ _)
  tensor_comm _ _ _ := areEquivalent_of_eq (simplex_ext fun _ => mul_comm _ _)
  pullback f := pullback (pointMap F f)
  pullback_structureSheaf _ := areEquivalent_of_eq (value_ext fun _ => rfl)
  pullback_tensor _ _ _ := areEquivalent_of_eq (value_ext fun _ => rfl)
  pullback_comp c L := areEquivalent_of_eq (value_ext fun x =>
    congrArg (value L) (ConcreteCategory.congr_hom
      ((congrArg F.map (nerve.homEquiv_comp c).symm).trans (F.map_comp _ _)) x))
  pullback_id X L := areEquivalent_of_eq (value_ext fun x =>
    congrArg (value L) (ConcreteCategory.congr_hom
      ((congrArg F.map (nerve.homEquiv_id X)).trans (F.map_id _)) x))
  IsEtaleSurjection f := IsSplitEpi (nerve.homEquiv f)
  isEtaleSurjection_id := isSplitEpi_id
  isEtaleSurjection_comp c hf hg := by
    rw [← nerve.homEquiv_comp c]
    infer_instance
  exists_baseChange {U X Y} f g hf :=
    ⟨Y, Edge.id Y, nerve.homEquiv.symm (nerve.homEquiv g ≫ section_ (nerve.homEquiv f)), g,
      isSplitEpi_id Y, ⟨Edge.CompStruct.idComp g⟩,
      (InfinityCat.nonempty_compStruct_iff_homEquiv _ f g).2 (by
        rw [Equiv.apply_symm_apply, Category.assoc, IsSplitEpi.id, Category.comp_id])⟩
  isIso_of_isIso_pullback f hf _ _ e he :=
    isEquivalence_of_eq (eq_of_pullback_eq (surjective_of_isSplitEpi F (nerve.homEquiv f))
      (eq_of_iso (@asIso _ _ _ _ _ he))) e
  dual _ L := nerveEquiv.symm (inverse (value L))
  ev _ L := edge (mul_inverse_le_one (value L))
  isIso_ev _ L h := isEquivalence_of_eq (by
    obtain rfl := eq_of_iso h.some
    exact value_ext fun _ => mul_inv_cancel₀ one_ne_zero) _
  pullback_ev _ _ _ _ := ⟨Iso.refl _, Iso.refl _, hom_ext _ _⟩

end ComplementaryLemmas.Spectral.FiniteSets.Functions
