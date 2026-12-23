import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory.Sanity
import Canon.HigherFusion.FusionTwo.LinearModule
import Canon.HigherFusion.FusionTwo.ModuleComposite
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.DirectSum
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Degrees
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Fusion
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectBraided
import Canon.Lemmas.HigherFusion.FusionTwo.ModuleSum.Entries
import Canon.Lemmas.HigherFusion.FusionTwo.ModuleSum.Image
import Canon.Lemmas.HigherFusion.FusionTwo.RegularModule
import Canon.Lemmas.HigherFusion.FusionTwo.TrivialAction
import Canon.Lemmas.Supplements.FusionTwo.FilteredTwoVect

/-!
# Tests of linear and of indecomposable module 2-categories

* **Linearity.** The regular module of a linear 2-category is linear exactly when the tensor
  product is. The regular modules of the finite semisimple complex categories and of graded
  2-vector spaces are linear. With the scalars of the acting 2-category twisted by complex
  conjugation the action is not linear in the first variable; with the scalars of the 2-category
  acted on twisted at skeletal categories it is not linear in the second.
* **Indecomposability.** The regular modules of these examples are indecomposable, though the
  2-category of 2-vector spaces graded by two degrees splits by degree. Skeletal zero categories do
  not split off, as the action does not preserve them. The trivial action on 2-vector spaces graded
  by two degrees is decomposable, and the zero 2-category is not indecomposable. The marked and the
  unmarked 2-vector spaces, with zero 1-morphisms in one direction only, are not a splitting.
* **Direct sums.** The direct sum of two module 2-categories splits into them. When both are nonzero
  it is decomposable, as is everything equivalent to it. A splitting gives the direct sum back, and
  equivalences of module 2-categories preserve splittings and indecomposability.
-/

namespace HigherFusion.LinearModuleSanity

open CategoryTheory Bicategory Limits GradedTwoVect TensorCat FinSemisimpleLinCat Supplements
open scoped Classical

universe w v u

section Linear

variable {k : Type w} [Field k] {C : Type u} [Bicategory.{w, v} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]

/-- The regular module gives back the linearity of a tensor product. -/
theorem regular_isLinear_iff [h₀ : LocallyLinear k C] (MC : MonoidalBicategory C) :
    (ModuleTwoCategory.regular MC).IsLinear k ↔ MC.IsLinear k :=
  ⟨fun h => { toLocallyLinear := h₀
              map₂_add_smul_right := h.map₂_add_smul_right
              map₂_add_smul_left := h.map₂_add_smul_left },
    isLinear_regular k⟩

end Linear

/-- The degrees of graded 2-vector spaces with two summands. -/
abbrev G₂ := Multiplicative (ZMod 2)

/-- Real example: graded 2-vector spaces act linearly on themselves. -/
theorem isLinear_graded :
    (ModuleTwoCategory.regular (untwisted ℂ G₂)).IsLinear ℂ :=
  isLinear_regular ℂ (monoidal_isLinear _ _)

/-- Real example: the finite semisimple complex categories act linearly on themselves. -/
theorem isLinear_complex :
    (ModuleTwoCategory.regular (FinSemisimpleLinCat.Deligne.monoidalBicategory.{0, 0} ℂ)).IsLinear
      ℂ :=
  isLinear_regular ℂ FusionTwoCategorySanity.isFusionTwoCategory_complex.isLinear

/-- Non-example: with conjugate scalars on the acting 2-category the regular action is not
linear. -/
theorem not_isLinear_conjugate_left :
    ¬ @ModuleTwoCategory.IsLinear (GradedTwoVect ℂ G₂) _ (untwisted ℂ G₂) (GradedTwoVect ℂ G₂) _ _
      ℂ _ _ (fun a b => linearComp (starRingEnd ℂ) (a ⟶ b)) _
      (ModuleTwoCategory.regular (untwisted ℂ G₂)) := by
  intro h
  let X : GradedTwoVect ℂ G₂ := ⟨Unit, fun _ => 1⟩
  have h₁ := @ModuleTwoCategory.IsLinear.map₂_add_smul_left (GradedTwoVect ℂ G₂) _
    (untwisted ℂ G₂) (GradedTwoVect ℂ G₂) _ _ ℂ _ _
    (fun a b => linearComp (starRingEnd ℂ) (a ⟶ b)) _ _ h X X X X (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X) 0
    (𝟙 _) (𝟙 _) Complex.I
  have h₂ := congrArg (fun t => GradedTwoVect.Hom₂.mat t ((), ()) ((), ())) h₁
  change ((0 : 𝟙 X ⟶ 𝟙 X) + starRingEnd ℂ Complex.I • 𝟙 (𝟙 X)).mat () () *
      (𝟙 (𝟙 X) : 𝟙 X ⟶ 𝟙 X).mat () () =
    (0 : 𝟙 X ⟶ 𝟙 X).mat () () * (𝟙 (𝟙 X) : 𝟙 X ⟶ 𝟙 X).mat () () +
      Complex.I * ((𝟙 (𝟙 X) : 𝟙 X ⟶ 𝟙 X).mat () () * (𝟙 (𝟙 X) : 𝟙 X ⟶ 𝟙 X).mat () ()) at h₂
  rw [add_mat, smul_mat, zero_mat, id_mat, if_pos rfl] at h₂
  simp [Complex.ext_iff] at h₂
  linarith

section Skeletal

open FinSemisimpleLinCat.Deligne

/-- A Deligne product is never skeletal: the empty sum and a zero summand are two zero
objects. -/
theorem not_skeletal_prodObj (a b : FinSemisimpleLinCat.{0, 0, 0} ℂ) :
    ¬ Skeletal (prodObj a b).carrier := by
  intro h
  have := hasZeroObject_of_hasFiniteBiproducts a.carrier
  have := hasZeroObject_of_hasFiniteBiproducts b.carrier
  obtain ⟨z, hz⟩ := HasZeroObject.zero (C := a.carrier)
  obtain ⟨y, -⟩ := HasZeroObject.zero (C := b.carrier)
  let E : (prodObj a b).carrier := ⟨0, Fin.elim0⟩
  let Z : (prodObj a b).carrier := (DeligneSum.box ℂ a.carrier b.carrier).obj (z, y)
  have hE : IsZero E := (IsZero.iff_id_eq_zero _).2 (funext fun i => Fin.elim0 i)
  have hZ : IsZero Z := by
    have := FusionTwoCategorySanity.boxRight_additive (C := a) (D := b) y
    exact (FusionTwoCategorySanity.boxRight (C := a) (D := b) y).map_isZero hz
  exact absurd (congrArg FinSum.length (h ⟨hE.iso hZ⟩)) (Nat.zero_ne_one)

/-- Non-example: with the scalars of the finite semisimple complex categories twisted at
skeletal categories, the 2-category acting being untwisted, the regular action is not linear. -/
theorem not_isLinear_conjugate_right :
    ¬ @ModuleTwoCategory.IsLinear (FinSemisimpleLinCat.{0, 0, 0} ℂ) _
      (monoidalBicategory.{0, 0} ℂ) (FinSemisimpleLinCat.{0, 0, 0} ℂ) _ _ ℂ _ _ inferInstance
      (twistedLinear (starRingEnd ℂ)) (ModuleTwoCategory.regular (monoidalBicategory.{0, 0} ℂ)) := by
  intro h
  let U := unitCat.{0, 0} ℂ
  have hσ : twistedLinear (starRingEnd ℂ) U U = linearComp (starRingEnd ℂ) (U ⟶ U) :=
    if_pos FusionTwoCategorySanity.skeletal_unitCat
  have hτ : twistedLinear (starRingEnd ℂ) (prodObj U U) (prodObj U U) =
      (inferInstance : Linear ℂ (prodObj U U ⟶ prodObj U U)) := if_neg (not_skeletal_prodObj U U)
  have hsU : ∀ (c : ℂ) (x : (𝟙 U : U ⟶ U) ⟶ 𝟙 U),
      (letI := twistedLinear (starRingEnd ℂ) U U; c • x) = starRingEnd ℂ c • x := fun c x => by
    rw [hσ]
    rfl
  have hsV : ∀ (c : ℂ) {F G : prodObj U U ⟶ prodObj U U} (x : F ⟶ G),
      (letI := twistedLinear (starRingEnd ℂ) (prodObj U U) (prodObj U U); c • x) = c • x :=
    fun c {F G} x => by rw [hτ]
  have h₁ := @ModuleTwoCategory.IsLinear.map₂_add_smul_right (FinSemisimpleLinCat.{0, 0, 0} ℂ) _
    (monoidalBicategory.{0, 0} ℂ) (FinSemisimpleLinCat.{0, 0, 0} ℂ) _ _ ℂ _ _ inferInstance
    (twistedLinear (starRingEnd ℂ)) _ h U U U U (𝟙 U) (𝟙 U) (𝟙 U) (𝟙 U) (𝟙 _) 0 (𝟙 _) Complex.I
  erw [hsU, hsV] at h₁
  have hlin := FusionTwoCategorySanity.isFusionTwoCategory_complex.isLinear
  have h₂ := hlin.map₂_add_smul_right (f := 𝟙 U) (g := 𝟙 U) (f' := 𝟙 U) (g' := 𝟙 U)
    (𝟙 _) 0 (𝟙 _) (starRingEnd ℂ Complex.I)
  have h₃ := (add_right_inj _).1 (h₁.symm.trans h₂)
  have hne : (monoidalBicategory.{0, 0} ℂ).tensorHom₂ (𝟙 (𝟙 U)) (𝟙 (𝟙 U)) ≠ 0 := fun e => by
    have h0 : IsZero ((monoidalBicategory.{0, 0} ℂ).tensorHom (𝟙 U) (𝟙 U)) :=
      (IsZero.iff_id_eq_zero _).2
        (((monoidalBicategory.{0, 0} ℂ).tensor.map₂_id _).symm.trans e)
    have hl : LocallyLinear ℂ (FinSemisimpleLinCat.{0, 0, 0} ℂ) := hlin.toLocallyLinear
    let M := monoidalBicategory.{0, 0} ℂ
    have h0' : IsZero (𝟙 (M.tensorObj U U)) := h0.of_iso (M.tensorIdIso U U).symm
    refine @Simple.not_isZero _ _ _ (𝟙 U)
      FusionTwoCategorySanity.isFusionTwoCategory_complex.simple_unit ?_
    exact (isZero_comp_right ℂ (M.tensorUnit.rInvApp U)
      ((isZero_comp_left ℂ h0' (M.tensorUnit.rApp U)).of_iso (λ_ _).symm)).of_iso
        (M.tensorUnit.rCounitIso U).symm
  exact absurd (smul_left_injective ℂ hne h₃) (by simp [Complex.ext_iff]; norm_num)

end Skeletal

section Indecomposable

/-- Real example: graded 2-vector spaces are indecomposable over themselves. -/
theorem isIndecomposable_graded :
    (ModuleTwoCategory.regular (untwisted ℂ G₂)).IsIndecomposable :=
  haveI := (monoidal_isLinear (k := ℂ) (fun _ : Fin 4 → G₂ => 1)
    (isNormalizedCocycle_one ℂ G₂)).toLocallyLinear
  isIndecomposable_regular ℂ (GradedTwoVect.isFusionTwoCategory _ _)

/-- Real example: the finite semisimple complex categories are indecomposable over themselves. -/
theorem isIndecomposable_complex :
    (ModuleTwoCategory.regular
      (FinSemisimpleLinCat.Deligne.monoidalBicategory.{0, 0} ℂ)).IsIndecomposable :=
  haveI := FusionTwoCategorySanity.isFusionTwoCategory_complex.isLinear.toLocallyLinear
  isIndecomposable_regular ℂ FusionTwoCategorySanity.isFusionTwoCategory_complex

/-- The two parts of a splitting meet in zero objects alone. -/
theorem isZero_of_isSplitting {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C}
    {M : Type u} [Bicategory.{w, v} M] [∀ a b : M, Preadditive (a ⟶ b)]
    {A : ModuleTwoCategory MC M} {P Q : M → Prop} (h : A.IsSplitting P Q) {m : M} (hP : P m)
    (hQ : Q m) : IsZero (𝟙 m) :=
  h.isZero_of_left (𝟙 m) hP hQ

/-- The trivial action on 2-vector spaces with two degrees splits by degree. -/
theorem isSplitting_trivial :
    (trivialAction (GradedTwoVect ℂ Bool)).IsSplitting (IsPure true) (IsPure false) :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun f => isZero_of_isPure (by decide) f,
    fun f => isZero_of_isPure (by decide) f,
    exists_directSum_parts (by decide) fun x => by cases x <;> simp⟩

/-- Non-example: the trivial action on 2-vector spaces with three degrees is not split by the
objects of two of the degrees. The action preserves them and there are only zero 1-morphisms between
them, but a nonzero object of the third degree is no direct sum of such objects. -/
theorem not_isSplitting_two_of_three :
    ¬ (trivialAction (GradedTwoVect ℂ (Fin 3))).IsSplitting (IsPure 0) (IsPure 1) := by
  intro h
  let X : GradedTwoVect ℂ (Fin 3) := ⟨Unit, fun _ => 2⟩
  obtain ⟨p, q, S, hp, hq, ⟨e⟩⟩ := h.exists_directSum X
  have hι {a : GradedTwoVect ℂ (Fin 3)} (ι : a ⟶ S.pt) (hz : IsZero (ι ≫ e.hom)) : IsZero ι :=
    (isZero_comp_left ℂ hz e.inv).of_iso
      ((ρ_ ι).symm ≪≫ whiskerLeftIso ι e.unit ≪≫ (α_ _ _ _).symm)
  have h₁ := hι S.ι₁ (isZero_of_isPure (by decide) _ hp fun _ => rfl)
  have h₂ := hι S.ι₂ (isZero_of_isPure (by decide) _ hq fun _ => rfl)
  have h₃ : IsZero (𝟙 S.pt) := (isZero_comp_right ℂ S.π₂ h₂).of_iso
    (isoOfIsZeroLeft S (isZero_comp_right ℂ S.π₁ h₁)).symm
  have h₄ : IsZero (𝟙 X) := (isZero_comp_right ℂ e.inv (isZero_comp_left ℂ h₃ e.hom)).of_iso
    (e.counit.symm ≪≫ whiskerLeftIso _ (λ_ _).symm)
  exact one_ne_zero (α := ℂ) (by
    simpa [id_mat] using congrArg (fun t => GradedTwoVect.Hom₂.mat t () ())
      ((IsZero.iff_id_eq_zero _).1 h₄))

/-- The action is needed for indecomposability: graded 2-vector spaces split by degree as a
2-category, and their regular module does not preserve the parts. -/
theorem graded_splits_by_degree :
    let t : G₂ := Multiplicative.ofAdd 1
    (∀ {X Y : GradedTwoVect ℂ G₂} (f : X ⟶ Y), IsPure 1 X → IsPure t Y → IsZero f) ∧
      (∀ m : GradedTwoVect ℂ G₂, ∃ (p q : GradedTwoVect ℂ G₂) (S : BinaryDirectSum p q),
        IsPure 1 p ∧ IsPure t q ∧ Nonempty (Bicategory.Equivalence S.pt m)) ∧
      ¬ (ModuleTwoCategory.regular (untwisted ℂ G₂)).IsSplitting (IsPure 1) (IsPure t) := by
  intro t
  have ht : (1 : G₂) ≠ t := by decide
  refine ⟨fun f => isZero_of_isPure ht f, exists_directSum_parts ht (by decide), fun h => ?_⟩
  exact ht (h.act_left ⟨Unit, fun _ => t⟩ (m := ⟨Unit, fun _ => 1⟩) (fun _ => rfl) ((), ())).symm

/-- Non-example: the skeletal zero categories do not split off, neither as the first family nor as
the second. A Deligne product is never skeletal, so the action does not preserve them. -/
theorem not_isSplitting_skeletal :
    let A := ModuleTwoCategory.regular (Deligne.monoidalBicategory.{0, 0} ℂ)
    let Z := fun X : FinSemisimpleLinCat.{0, 0, 0} ℂ => Skeletal X.carrier ∧ IsZero (𝟙 X)
    ¬ A.IsSplitting Z (fun _ => True) ∧ ¬ A.IsSplitting (fun _ => True) Z := by
  intro A Z
  have hZ : Z (zeroCategory ℂ) := ⟨fun _ _ _ => Subsingleton.elim (α := ZeroCat.{0, 0}) _ _,
    isZero_of_forall_isZero _ fun _ => (IsZero.iff_id_eq_zero (C := ZeroCat.{0, 0}) _).2
      (Subsingleton.elim (α := PUnit) _ _)⟩
  exact ⟨fun h => not_skeletal_prodObj _ _ (h.act_left (Deligne.unitCat.{0, 0} ℂ) hZ).1,
    fun h => not_skeletal_prodObj _ _ (h.act_right (Deligne.unitCat.{0, 0} ℂ) hZ).1⟩

/-- Non-example: the 1-morphisms between the two parts have to be zero in both directions. When
the 1-morphisms of 2-vector spaces with marked summands send marked summands to marked ones, every
object is the direct sum of a marked and of an unmarked one, and from marked to unmarked objects
there are only zero 1-morphisms. As there are others the other way, the trivial action does not
split into these parts, in either order. -/
theorem not_isSplitting_filtered :
    let A := trivialAction (FilteredTwoVect ℂ)
    ¬ A.IsSplitting (FilteredTwoVect.IsPure true) (FilteredTwoVect.IsPure false) ∧
      ¬ A.IsSplitting (FilteredTwoVect.IsPure false) (FilteredTwoVect.IsPure true) := by
  intro A
  obtain ⟨X, Y, f, hX, hY, hf⟩ := FilteredTwoVect.exists_not_isZero (k := ℂ)
  exact ⟨fun h => hf (h.isZero_of_right f hX hY), fun h => hf (h.isZero_of_left f hX hY)⟩

/-- Non-example: the trivial action on 2-vector spaces with two degrees is decomposable. -/
theorem not_isIndecomposable_trivial :
    ¬ (trivialAction (GradedTwoVect ℂ Bool)).IsIndecomposable := by
  intro h
  have hne : ∀ g : Bool, ¬ IsZero (𝟙 (⟨Unit, fun _ => g⟩ : GradedTwoVect ℂ Bool)) := fun g hz =>
    one_ne_zero (α := ℂ) (by
      simpa [id_mat] using congrArg (fun t => GradedTwoVect.Hom₂.mat t () ())
        ((IsZero.iff_id_eq_zero _).1 hz))
  rcases h.2 _ _ isSplitting_trivial with h' | h'
  · exact hne true (h' _ fun _ => rfl)
  · exact hne false (h' _ fun _ => rfl)

attribute [local instance] LocallyDiscrete.preadditiveHomPUnit

/-- Non-example: the zero 2-category has the trivial decompositions only and is not
indecomposable. -/
theorem not_isIndecomposable_punit :
    ¬ (ModuleTwoCategory.regular
      (LocallyDiscrete.monoidalBicategory (Discrete PUnit.{1}))).IsIndecomposable :=
  fun h => h.1.elim fun _ hm => hm (LocallyDiscrete.isZero_hom _)

end Indecomposable

/-! ### Direct sums and equivalences of module 2-categories -/

section DirectSum

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : N, Preadditive (a ⟶ b)]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}

attribute [local instance] prodHomPreadditive

section Sum

variable (k : Type w) [Field k] [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [∀ a b : N, Linear k (a ⟶ b)] [HasFiniteDirectSums M]
  [HasFiniteDirectSums N]

include k in
/-- **The direct sum of two module 2-categories splits into them**: the componentwise action on
`M × N` splits into the pairs `(m, 0)` and the pairs `(0, n)`. -/
theorem isSplitting_directSum [A.IsLinear k] [B.IsLinear k] :
    (sumAction A B).IsSplitting (fun x => IsZero (𝟙 x.2)) fun x => IsZero (𝟙 x.1) :=
  isSplitting_sumAction (fun c _ => isZero_actObj k c) (fun c _ => isZero_actObj k c)
    HasFiniteDirectSums.exists_isZero HasFiniteDirectSums.exists_isZero

include k in
/-- **A direct sum of two nonzero module 2-categories is decomposable.** -/
theorem not_isIndecomposable_directSum [A.IsLinear k] [B.IsLinear k]
    (hM : ∃ m : M, ¬IsZero (𝟙 m)) (hN : ∃ n : N, ¬IsZero (𝟙 n)) :
    ¬ (sumAction A B).IsIndecomposable := by
  intro h
  obtain ⟨m, hm⟩ := hM
  obtain ⟨n, hn⟩ := hN
  obtain ⟨z, hz⟩ := HasFiniteDirectSums.exists_isZero (B := M)
  obtain ⟨z', hz'⟩ := HasFiniteDirectSums.exists_isZero (B := N)
  rcases h.2 _ _ (isSplitting_directSum (A := A) (B := B) k) with h' | h'
  · exact hm ((IsZero.iff_id_eq_zero _).2
      (congrArg Prod.fst ((IsZero.iff_id_eq_zero _).1 (h' (m, z') hz'))))
  · exact hn ((IsZero.iff_id_eq_zero _).2
      (congrArg Prod.snd ((IsZero.iff_id_eq_zero _).1 (h' (z, n) hz))))

end Sum

/-- **A splitting gives the direct sum back**: every object is a direct sum of objects of the two
parts, and a 1-morphism between two such sums is a pair of 1-morphisms, one in each part. -/
theorem isEquivalence_of_isSplitting [IsLocallyAdditive M] {P Q : M → Prop}
    (h : A.IsSplitting P Q) {p q p' q' : M} (hp : P p) (hq : Q q) (hp' : P p') (hq' : Q q')
    (S : BinaryDirectSum p q) (S' : BinaryDirectSum p' q') : (diagonalEntries S S').IsEquivalence :=
  isEquivalence_diagonalEntries S S' (fun f => h.isZero_of_left f hp hq') fun f =>
    h.isZero_of_right f hq hp'

section Equivalence

variable [IsLocallyAdditive M] [IsLocallyAdditive N]

/-- **Equivalences of module 2-categories carry splittings to splittings**, a family of objects to
the family of the objects equivalent to their images. -/
theorem isSplitting_of_equivalence (F : ModuleTwoFunctor A B)
    (hF : F.toPseudofunctor.IsBiequivalence) {P Q : M → Prop} (h : A.IsSplitting P Q) :
    B.IsSplitting (fun n => ∃ m, P m ∧ Nonempty (Bicategory.Equivalence (F.obj m) n))
      fun n => ∃ m, Q m ∧ Nonempty (Bicategory.Equivalence (F.obj m) n) :=
  isSplitting_image F hF h

/-- **Equivalent module 2-categories are indecomposable together.** -/
theorem isIndecomposable_iff_of_equivalence (F : ModuleTwoFunctor A B)
    (hF : F.toPseudofunctor.IsBiequivalence) (G : ModuleTwoFunctor B A)
    (hG : G.toPseudofunctor.IsBiequivalence) : A.IsIndecomposable ↔ B.IsIndecomposable :=
  ⟨isIndecomposable_of_equivalence G hG, isIndecomposable_of_equivalence F hF⟩

/-- The two parts of a splitting may be closed under equivalence. -/
theorem isSplitting_closure {P Q : M → Prop} (h : A.IsSplitting P Q) :
    A.IsSplitting (fun n => ∃ m, P m ∧ Nonempty (Bicategory.Equivalence m n))
      fun n => ∃ m, Q m ∧ Nonempty (Bicategory.Equivalence m n) :=
  isSplitting_image (ModuleTwoFunctor.id A) ⟨fun m => ⟨m, ⟨.id m⟩⟩, fun _ _ =>
    Functor.isEquivalence_refl⟩ h

omit [∀ a b : N, Preadditive (a ⟶ b)] [IsLocallyAdditive N] in
/-- Only splittings into families closed under equivalence need to be considered. -/
theorem isIndecomposable_iff_closed : A.IsIndecomposable ↔ (∃ m : M, ¬IsZero (𝟙 m)) ∧
    ∀ P Q : M → Prop, (∀ m n, Nonempty (Bicategory.Equivalence m n) → P m → P n) →
      (∀ m n, Nonempty (Bicategory.Equivalence m n) → Q m → Q n) → A.IsSplitting P Q →
        (∀ m, P m → IsZero (𝟙 m)) ∨ ∀ m, Q m → IsZero (𝟙 m) := by
  refine ⟨fun h => ⟨h.1, fun P Q _ _ => h.2 P Q⟩, fun h => ⟨h.1, fun P Q hPQ => ?_⟩⟩
  have hc (P : M → Prop) (m n : M) : Nonempty (Bicategory.Equivalence m n) →
      (∃ l, P l ∧ Nonempty (Bicategory.Equivalence l m)) →
        ∃ l, P l ∧ Nonempty (Bicategory.Equivalence l n) := by
    rintro ⟨e⟩ ⟨l, hl, ⟨e'⟩⟩
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := Bicategory.IsEquivalence.comp
      (⟨e'.inv, ⟨e'.unit⟩, ⟨e'.counit⟩⟩ : Bicategory.IsEquivalence e'.hom)
      (⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩ : Bicategory.IsEquivalence e.hom)
    exact ⟨l, hl, ⟨.mkOfAdjointifyCounit η ε⟩⟩
  exact (h.2 _ _ (hc P) (hc Q) (isSplitting_closure hPQ)).imp
    (fun h' m hm => h' m ⟨m, hm, ⟨.id m⟩⟩) fun h' m hm => h' m ⟨m, hm, ⟨.id m⟩⟩

end Equivalence

/-- **A module 2-category that is equivalent to a direct sum of two nonzero ones is
decomposable.** -/
theorem not_isIndecomposable_of_equivalence_directSum (k : Type w) [Field k]
    [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
    [∀ a b : N, Linear k (a ⟶ b)] [HasFiniteDirectSums M] [HasFiniteDirectSums N] [A.IsLinear k]
    [B.IsLinear k] (hM : ∃ m : M, ¬IsZero (𝟙 m)) (hN : ∃ n : N, ¬IsZero (𝟙 n))
    {L : Type u₄} [Bicategory.{w₄, v₄} L] [∀ a b : L, Preadditive (a ⟶ b)] [IsLocallyAdditive L]
    {D : ModuleTwoCategory MC L} (F : ModuleTwoFunctor (sumAction A B) D)
    (hF : F.toPseudofunctor.IsBiequivalence) : ¬ D.IsIndecomposable :=
  haveI := isLocallyAdditive_prod (M := M) (N := N)
  fun h => not_isIndecomposable_directSum k hM hN (isIndecomposable_of_equivalence F hF h)

end DirectSum

attribute [local instance] prodHomPreadditive in
/-- Non-example: two copies of the finite semisimple complex categories, acted on by these
categories, are decomposable. -/
theorem not_isIndecomposable_two_copies :
    let R := ModuleTwoCategory.regular (FinSemisimpleLinCat.Deligne.monoidalBicategory.{0, 0} ℂ)
    ¬ (sumAction R R).IsIndecomposable := by
  intro R
  have h := FusionTwoCategorySanity.isFusionTwoCategory_complex
  have := h.isLinear.toLocallyLinear
  have : R.IsLinear ℂ := isLinear_regular ℂ h.isLinear
  have := h.isFiniteSemisimpleTwoCategory.hasFiniteDirectSums
  have hu := @Simple.not_isZero _ _ _ _ h.simple_unit
  exact not_isIndecomposable_directSum ℂ ⟨_, hu⟩ ⟨_, hu⟩

end HigherFusion.LinearModuleSanity
