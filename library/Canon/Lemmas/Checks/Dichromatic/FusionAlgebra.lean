import Canon.Lemmas.Checks.StateSums.Conformed
import Canon.Lemmas.Dichromatic.CrossingValues
import Canon.Lemmas.Dichromatic.CutTrace
import Canon.Lemmas.Dichromatic.ModularValues
import Canon.Lemmas.TensorCat.MugerCenterDim

/-!
# Colours as elements of the fusion algebra

A colour of Bärenz and Barrett is an element of the fusion algebra: a combination of objects, where
isomorphic objects are equal and a direct sum is a sum. `Dichromatic.colourEvaluation` is defined
for combinations of objects. This file proves that only their elements of the fusion algebra matter,
and evaluates the Hopf link.

* `coefficient`: the coefficient of a simple object in a colour.
* `colourEvaluation_eq_sum`: the evaluation of a link in simple colours.
* `colourEvaluation_congr`: colours with the same coefficients have the same evaluation.
* `colourEvaluation_hopf`: **the killing property.** A ring with the Kirby colour round a colour `X`
  cuts it down to its transparent part `X'` and multiplies by the dimension of the category.
* `exists_kirbyDim_eq`: the dimension of the Kirby colour is a positive real number.
* `transparentDim_eq_kirbyDim`: the transparent dimension when all objects are transparent.
* `transparentDim_id_eq_globalDim`: that of the identity functor is the dimension of the symmetric
  centre.
* `linkInvariant_eq_of_iso`: isomorphic functors have the same dichromatic invariant.
-/

universe w v v' u u'

noncomputable section

open CategoryTheory MonoidalCategory Limits CategoryTheory.Semisimple TensorCat
open ReshetikhinTuraev ReshetikhinTuraev.braidClosureValue Dichromatic

namespace Checks.Dichromatic

section FusionAlgebra

variable (k : Type w) [Field k] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]

/-- The coefficient of a simple object in the colour `∑ c i • V i`. -/
def coefficient {I : Type*} [Fintype I] (V : I → D) (c : I → k) (a : SimpleClass D) : k :=
  ∑ i, c i * (Module.finrank k (a.out ⟶ V i) : k)

variable [IsAlgClosed k] [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
  [IsFusion k D] (θ : 𝟭 D ≅ 𝟭 D)

/-- An invariant of a coloured closed braid is the combination of those with simple colours, the
multiplicities in the colours being the coefficients. -/
theorem endScalar_colouredTrace_eq_sum [Fintype (SimpleClass D)]
    [HasBiproduct fun a : SimpleClass D => a.out] {I : Type*} (V : I → D) [HasBiproduct V] {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (col : Component w → I) :
    endScalar k (colouredTrace θ V w col) = ∑ f : Component w → SimpleClass D,
      (∏ x, (Module.finrank k ((f x).out ⟶ V (col x)) : k)) *
        endScalar k (colouredTrace θ (fun a : SimpleClass D => a.out) w f) := by
  classical
  let := IsLocallyFinite.hasKernels k D
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have dec : ∀ i, Decomposition (fun a : SimpleClass D => a.out) (V i) := fun i =>
    (nonempty_decomposition_out k (V i)).some
  have hs : ∀ (a : SimpleClass D) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out := fun a =>
    exists_eq_smul_id_of_surjective_algebraMap
      (IsLocallyFinite.bijective_algebraMap_end k a.out).2
  have hu : Function.Bijective (algebraMap k (End (𝟙_ D))) := IsTensor.unit_end
  rw [colouredTrace_eq_cutTrace, cutTrace_eq_sum_colouredTrace θ (fun a : SimpleClass D => a.out) w
    (fun x => (dec (col x)).idx) _ (fun x j => (dec (col x)).ι j ≫ biproduct.ι V (col x))
    (fun x j => biproduct.π V (col x) ≫ (dec (col x)).π j)
    (fun x j => by simpa using (dec (col x)).ι_π j)
    (fun x i j hij => by simpa using (dec (col x)).ι_π_ne i j hij) fun x => ?_, endScalar_sum hu]
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Nat.cast_smul_eq_nsmul k, endScalar_smul hu, Nat.cast_prod]
    congr 1
    exact Finset.prod_congr rfl fun x _ => congrArg Nat.cast ((dec (col x)).finrank_hom
      SimpleClass.homOrthogonal_out hs SimpleClass.id_out_ne_zero (f x)).symm
  · simp only [Category.assoc]
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc]
    rw [← Preadditive.sum_comp, (dec (col x)).total, Category.id_comp]

open Classical in
/-- **The evaluation in simple colours.** The dotted components carry the first colour, the others
the second one. -/
theorem colourEvaluation_eq_sum [Fintype (SimpleClass D)]
    [HasBiproduct fun a : SimpleClass D => a.out] {I J : Type*} [Fintype I] [Fintype J]
    (V : I ⊕ J → D) [HasBiproduct V] (c : I ⊕ J → k) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (d : Set (Component w)) :
    colourEvaluation k θ V c w d = ∑ f : Component w → SimpleClass D,
      (∏ x, if x ∈ d then coefficient k (V ∘ Sum.inl) (c ∘ Sum.inl) (f x)
        else coefficient k (V ∘ Sum.inr) (c ∘ Sum.inr) (f x)) *
        endScalar k (colouredTrace θ (fun a : SimpleClass D => a.out) w f) := by
  have hg : ∀ x a, (if x ∈ d then coefficient k (V ∘ Sum.inl) (c ∘ Sum.inl) a
      else coefficient k (V ∘ Sum.inr) (c ∘ Sum.inr) a) =
        ∑ i, (if i.isLeft = true ↔ x ∈ d then c i else 0) *
          (Module.finrank k (a.out ⟶ V i) : k) := fun x a => by
    rw [Fintype.sum_sum_type]
    by_cases hx : x ∈ d <;> simp [hx, coefficient]
  simp only [hg, Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm, colourEvaluation]
  refine Finset.sum_congr rfl fun col _ => ?_
  simp only [Finset.prod_mul_distrib, mul_assoc, ← Finset.mul_sum]
  rw [← endScalar_colouredTrace_eq_sum]
  split_ifs with h
  · exact congrArg (· * _) (Finset.prod_congr rfl fun x _ => (if_pos (h x)).symm)
  · obtain ⟨x, hx⟩ := not_forall.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx), zero_mul]

/-- **Colours are elements of the fusion algebra.** Two colours with the same coefficients in the
simple objects have the same evaluation: isomorphic objects may be exchanged, and a direct sum may
be replaced by the sum. -/
theorem colourEvaluation_congr {I J I' J' : Type*} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    {V : I ⊕ J → D} [HasBiproduct V] {c : I ⊕ J → k} {V' : I' ⊕ J' → D} [HasBiproduct V']
    {c' : I' ⊕ J' → k}
    (h : coefficient k (V ∘ Sum.inl) (c ∘ Sum.inl) = coefficient k (V' ∘ Sum.inl) (c' ∘ Sum.inl))
    (h' : coefficient k (V ∘ Sum.inr) (c ∘ Sum.inr) = coefficient k (V' ∘ Sum.inr) (c' ∘ Sum.inr))
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) (d : Set (Component w)) :
    colourEvaluation k θ V c w d = colourEvaluation k θ V' c' w d := by
  have := SimpleClass.finite_of_isFiniteAbelian k D
  have := Fintype.ofFinite (SimpleClass D)
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := D)
  simp only [colourEvaluation_eq_sum, h, h']

omit [BraidedCategory D] [RightRigidCategory D] in
/-- The colour that is a combination of the simple objects has its own coefficients. -/
theorem coefficient_out [Fintype (SimpleClass D)] (c : SimpleClass D → k) :
    coefficient k (fun a : SimpleClass D => a.out) c = c := by
  classical
  let := IsLocallyFinite.hasKernels k D
  funext a
  rw [coefficient, Finset.sum_eq_single a]
  · have h : Module.finrank k (a.out ⟶ a.out) = 1 :=
      (LinearEquiv.ofBijective (Algebra.linearMap k (End a.out))
        (IsLocallyFinite.bijective_algebraMap_end k a.out)).finrank_eq.symm.trans
          (Module.finrank_self k)
    rw [h, Nat.cast_one, mul_one]
  · intro b _ hb
    have : Subsingleton (a.out ⟶ b.out) := SimpleClass.homOrthogonal_out (C := D) (Ne.symm hb)
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ a) h

variable {θ}

/-- **The killing property.** In a Hopf link with the Kirby colour on one component and a colour `X`
on the other, `X` is cut down to its transparent part `X'`: the value is the dimension of the
category times the dimension of `X'`. -/
theorem colourEvaluation_hopf [Fintype (SimpleClass D)] (hD : IsPremodular k θ) {J : Type*}
    [Fintype J] (X : J → D) (c : J → k)
    [HasBiproduct (Sum.elim (fun a : SimpleClass D => a.out) X)] :
    colourEvaluation k θ (Sum.elim (fun a : SimpleClass D => a.out) X)
        (Sum.elim (fun a => ribbonScalarDim k θ a.out) c)
        [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] {Component.mk _ 0} =
      premodularDim k θ *
        ∑ a, transparentPart k (coefficient k X c) a * ribbonScalarDim k θ a.out := by
  classical
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := D)
  let w : List (Fin (2 - 1) × Bool) := [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)]
  let e : Fin 2 ≃ Component w :=
    Equiv.ofBijective (Component.mk _) ⟨by decide, Component.mk_surjective _⟩
  let E : SimpleClass D × SimpleClass D ≃ (Component w → SimpleClass D) :=
    (finTwoArrowEquiv _).symm.trans (e.arrowCongr (Equiv.refl _))
  have hE : ∀ p a, E p (Component.mk w a) = ![p.1, p.2] a := fun p a => by
    change E p (e a) = _
    simp [E]
  change colourEvaluation k θ _ _ w {Component.mk w 0} = _
  rw [colourEvaluation_eq_sum, ← E.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : e 1 ∉ ({Component.mk w 0} : Set (Component w)) := e.injective.ne (by decide)
  trans ∑ a : SimpleClass D, coefficient k X c b * (ribbonScalarDim k θ a.out * sMatrix k θ b a)
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← e.prod_comp, Fin.prod_univ_two, if_pos (show e 0 ∈ {Component.mk w 0} from rfl),
      if_neg h1, colouredTrace_hopfWord, hE, hE, sPairing_symm]
    change coefficient k _ _ (E (a, b) (Component.mk w 0)) *
      coefficient k _ _ (E (a, b) (Component.mk w 1)) * _ = _
    rw [hE, hE, Sum.elim_comp_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_comp_inr,
      coefficient_out]
    change ribbonScalarDim k θ a.out * coefficient k X c b * sMatrix k θ b a = _
    ring
  · rw [← Finset.mul_sum, Checks.StateSums.sum_mul_sMatrix k hD
      (fun X _ => IsLocallyFinite.bijective_algebraMap_end k X) b, transparentPart]
    split_ifs <;> ring

end FusionAlgebra

section Dimensions

/-- **The dimension of the Kirby colour is positive** over the complex numbers. -/
theorem exists_kirbyDim_eq (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C]
    [IsSpherical C] : ∃ r : ℝ, 0 < r ∧ kirbyDim ℂ C = r := by
  rw [HandleCalculus.kirbyDim_eq_globalDim]
  exact isTotallyPositive_globalDim ℂ C _ (minpoly.aeval ℚ _)

/-- If every object of the target is transparent, the transparent part of the image of the Kirby
colour is all of it, and its dimension is that of the Kirby colour. -/
theorem transparentDim_eq_kirbyDim {k : Type w} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] [IsFusion k C] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D] [IsFusion k D] {θ : 𝟭 D ≅ 𝟭 D}
    {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear k] (hθ : IsRibbon θ)
    (hF : letI : PivotalCategoryB D := twistPivotal θ hθ.1; IsPivotalFunctor F)
    (h : ∀ Y : D, mugerCenter D Y) : transparentDim k θ F = kirbyDim k C := by
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have := SimpleClass.finite_of_isFiniteAbelian k D
  have := Fintype.ofFinite (SimpleClass D)
  rw [← HandleCalculus.sum_imageKirbyColour_mul_ribbonScalarDim hθ hF, transparentDim,
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun a _ => by rw [transparentPart, if_pos (h a.out)]

/-- For the identity functor of a ribbon fusion category the transparent part of the Kirby colour
has the dimension of the symmetric centre, the category of the transparent objects. -/
theorem transparentDim_id_eq_globalDim {k : Type w} [Field k] [IsAlgClosed k] {D : Type u}
    [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
    [RightRigidCategory D] {θ : 𝟭 D ≅ 𝟭 D} (hD : IsPremodular k θ) :
    letI : PivotalCategoryB D := twistPivotal θ hD.2.1
    transparentDim k θ (𝟭 D) = globalDim k (mugerCenter D).FullSubcategory := by
  let _ : PivotalCategoryB D := twistPivotal θ hD.2.1
  have := hD.1
  classical
  rw [hD.2.globalDim_mugerCenter_eq_finsum k,
    finsum_subtype_eq_finsum_cond (f := fun a : SimpleClass D => ribbonScalarDim k θ a.out ^ 2)
      fun a => mugerCenter D a.out]
  refine finsum_congr fun a => ?_
  rw [finsum_eq_if, transparentPart, imageKirbyColour_id hD, ite_mul, zero_mul, sq]

end Dimensions

section Functors

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Fintype (SimpleClass C)]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [Fintype (SimpleClass D)] (θ : 𝟭 D ≅ 𝟭 D) {F G : C ⥤ D}
  [HasBiproduct (colour F)] [HasBiproduct (colour G)]

/-- **Isomorphic functors have the same invariant.** The isomorphism need not be monoidal. -/
theorem linkInvariant_eq_of_iso (e : F ≅ G) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (d : Set (Component w)) : linkInvariant k θ F w d = linkInvariant k θ G w d := by
  classical
  have h₁ : imageKirbyColour k F = imageKirbyColour k G := funext fun a => finsum_congr fun b =>
    congrArg (fun m : ℕ => _ * (m : k))
      (Linear.homCongr k (Iso.refl a.out) (e.app b.out)).finrank_eq
  let i : ∀ x, colour F x ≅ colour G x := Sum.rec (fun a => Iso.refl _) fun b => e.app b.out
  have h₂ : ∀ col, colouredTrace θ (colour F) w col = colouredTrace θ (colour G) w col := by
    intro col
    rw [colouredTrace_eq_cutTrace, colouredTrace_eq_cutTrace]
    refine (cutTrace_congr_retract θ w (fun x => colour F (col x)) _ _
      (fun x => biproduct.ι_π_self _ _) (fun x => (i (col x)).hom ≫ biproduct.ι _ (col x))
      (fun x => biproduct.π _ (col x) ≫ (i (col x)).inv) fun x => by simp).trans ?_
    simp
  simp only [linkInvariant, kirbyEvaluation, colourEvaluation, transparentDim, h₁, h₂]

end Functors

end Checks.Dichromatic
