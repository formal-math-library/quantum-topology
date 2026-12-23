import Canon.DouglasReutter.Delooping
import Canon.Lemmas.Bicategory.GradedWords.PowBichar
import Canon.Lemmas.Bicategory.GradedWords.Prefusion
import Canon.Lemmas.Bicategory.GradedWords.SignBichar
import Canon.Lemmas.Bicategory.GradedWords.Spherical
import Canon.CategoryTheory.Bicategory.Semistrict.Spherical
import Canon.Lemmas.DouglasReutter.DeloopingDual
import Canon.Lemmas.DouglasReutter.WordsConjugate
import Canon.Lemmas.DouglasReutter.TwoObjects
import Canon.Lemmas.DouglasReutter.WordsRibbon

/-!
# Tests for the deloopings of ribbon categories

The notion `DouglasReutter.IsRibbonDelooping` is tested as follows.

* The ribbon structure is forced.  In any pivotal 2-category with one object, identity folds
  and identity cusps, the right-over twist is the braiding of a 1-morphism with itself with one
  strand closed; so an automorphism `θ` of the identity functor that a braided equivalence
  takes to the right-over twists satisfies the balancing axiom and commutes with duals.  This
  is proved without assuming it (`isRibbon_of_delooping_data`).
* The notion only depends on the ribbon category up to equivalence of ribbon categories
  (`isRibbonDelooping_of_equivalence`).
* In a delooping the images of the duals are the chosen adjoints, and the loop closed by them
  is the image of the twist (`endCurl_eq_map_twist`).
* Every delooping is spherical (`isSpherical_of_isRibbonDelooping`).
* Only a category with a bilinear tensor product has a delooping
  (`whiskerLeft_smul_of_isRibbonDelooping`).
* The 2-category of words of finite sets graded by an abelian group `G`, with the interchangers
  of a bicharacter `c`, is a delooping of the category of the words, braided by `c`, with the
  twist `c g g` on the line of `g`; it is spherical, and prefusion for a finite group.
* Rejected: a balanced twist that does not commute with duals; the trivial twist for the
  fermions; the inverse of the twist; and the symmetric category of `ZMod 2`-graded words with
  the parity as twist, which is a ribbon category with the monoidal category and the twist of
  the fermions but another braiding; and the category of words for a bicharacter with imaginary
  values with the scalars acting through their complex conjugates; and the pivotal 2-category of
  vector spaces graded by the group of order two, whose loop category is that of one line but
  which has a second object.
-/

namespace DouglasReutter.DeloopingSanity

open CategoryTheory Bicategory SemistrictMonoidal GradedWords MonoidalOpposite

universe w' w v u v₁ u₁ v₂ u₂

section Consequences

variable {k : Type w'} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] {M : SemistrictMonoidal B} {P : M.PlanarPivotal}
  {θ : 𝟭 C ≅ 𝟭 C} {S : Pivotal P}

omit [Preadditive C] [Linear k C] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] in
/-- One object, identity folds, identity cusps and a faithful braided functor taking `θ` to the
right-over twists already make `θ` a ribbon structure: it is balanced and commutes with
duals. -/
theorem isRibbon_of_delooping_data (hB : Subsingleton B)
    (hi : ∀ A : B, ∃ h : _ = _, S.coev A = eqToHom h)
    (he : ∀ A : B, ∃ h : _ = _, S.ev A = eqToHom h)
    (hC : ∀ A : B, ∃ h : _ = _, (S.cuspC A).hom = eqToHom h)
    (hD : ∀ A : B, ∃ h : _ = _, (S.cuspD A).hom = eqToHom h)
    (F : C ⥤ EndUnit M)
    [@Functor.Braided C _ _ _ (EndUnit M) _ _ M.toGrayMonoid.endUnitBraided F] [F.Faithful]
    (hτ : ∀ X : C, ∃ τ : leftMate M S.dualObj S.coev S.ev S.dualObj_dualObj
          ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit) ⟶
        rightMate M S.dualObj S.coev S.ev ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit),
      IsRightOverTwist M S.dualObj S.coev S.ev S.dualObj_dualObj P S.cuspC S.cuspD
          ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit) τ ∧
        HEq τ (F.map (θ.hom.app X)).unmop) :
    TensorCat.IsRibbon θ :=
  isRibbon_of_rightOverTwist S hi he hC hD hτ

/-- The equivalence of a delooping takes the twist of an object to the braiding of its image
with itself, closed on one strand by the chosen adjunctions. -/
theorem exists_map_twist_eq_curl (h : IsRibbonDelooping k θ S) :
    ∃ F : C ⥤ EndUnit M, F.IsEquivalence ∧
      ∀ X : C, F.map (θ.hom.app X) = endCurl P (F.obj X) := by
  obtain ⟨-, hB, hi, he, hC, hD, -, F, hb, hF, -, -, -, hτ⟩ := h
  exact ⟨F, hF, fun X => map_twist_eq_endCurl S hi he hC hD hτ X⟩

/-- The adjoints carry the twist: in a delooping of `C` the loop of an image, closed by the
chosen unit and counit, is the image of the twist, by the matching of the duals alone. -/
theorem endCurl_eq_map_twist (h : IsRibbonDelooping k θ S) :
    ∃ F : C ⥤ EndUnit M, F.IsEquivalence ∧
      ∀ X : C, Nonempty (F.obj Xᘁ ≅ endDual P (F.obj X)) ∧
        endCurl P (F.obj X) = F.map (θ.hom.app X) := by
  obtain ⟨-, -, -, -, -, -, -, F, hb, hF, hd, -⟩ := h
  refine ⟨F, hF, fun X => ?_⟩
  obtain ⟨e, hu, hc⟩ := hd X
  exact ⟨⟨e⟩, endCurl_eq_of_iso_endDual F X _ e hu hc⟩

/-- A ribbon category that is equivalent, by a linear braided equivalence that takes twist to
twist, to a category with a delooping has the same delooping. -/
theorem isRibbonDelooping_of_equivalence (h : IsRibbonDelooping k θ S) {D : Type u₂}
    [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
    [RightRigidCategory D] {θ' : 𝟭 D ≅ 𝟭 D} (H : D ⥤ C) [H.Braided] [H.IsEquivalence] [H.Additive]
    (hH : ∀ {X Y : D} (r : k) (α : X ⟶ Y), H.map (r • α) = r • H.map α)
    (hθ : ∀ X : D, H.map (θ'.hom.app X) = θ.hom.app (H.obj X)) :
    IsRibbonDelooping k θ' S := by
  let _ : BraidedCategory (EndUnit M) := M.toGrayMonoid.endUnitBraided
  obtain ⟨-, hB, hi, he, hC, hD, hbil, F, hb, hF, -, hadd, hlin, hτ⟩ := h
  have hτ' : ∀ X : D, ∃ τ : leftMate M S.dualObj S.coev S.ev S.dualObj_dualObj
        (((H ⋙ F).obj X).unmop : M.tensorUnit ⟶ M.tensorUnit) ⟶
      rightMate M S.dualObj S.coev S.ev (((H ⋙ F).obj X).unmop : M.tensorUnit ⟶ M.tensorUnit),
      IsRightOverTwist M S.dualObj S.coev S.ev S.dualObj_dualObj P S.cuspC S.cuspD
          (((H ⋙ F).obj X).unmop : M.tensorUnit ⟶ M.tensorUnit) τ ∧
        HEq τ ((H ⋙ F).map (θ'.hom.app X)).unmop := fun X => by
    rw [Functor.comp_map, hθ X]
    exact hτ (H.obj X)
  refine ⟨isRibbon_of_rightOverTwist S hi he hC hD hτ', hB, hi, he, hC, hD, hbil,
    H ⋙ F,
    inferInstance, inferInstance,
    fun X => exists_iso_endDual_of_rightOverTwist S hi he hC hD hτ' X,
    fun α β => ?_, fun r α => ?_, hτ'⟩
  · change (F.map (H.map (α + β))).unmop = _
    rw [H.map_add]
    exact hadd _ _
  change (F.map (H.map (r • α))).unmop = _
  rw [hH]
  exact hlin r _

/-- A delooping of a ribbon category has only one object. -/
theorem eq_of_isRibbonDelooping (h : IsRibbonDelooping k θ S) (A X : B) : A = X :=
  haveI := h.2.1
  Subsingleton.elim A X

/-- The cusps of a delooping of a ribbon category are identity 2-morphisms. -/
theorem cusps_eq_eqToHom (h : IsRibbonDelooping k θ S) (A : B) :
    (∃ e : snake M S.dualObj S.coev S.ev A = 𝟙 A, (S.cuspC A).hom = eqToHom e) ∧
      ∃ e : 𝟙 (S.dualObj A) = dualSnake M S.dualObj S.coev S.ev A,
        (S.cuspD A).hom = eqToHom e :=
  ⟨h.2.2.2.2.1 A, h.2.2.2.2.2.1 A⟩

/-- The folds of a delooping of a ribbon category are identity 1-morphisms. -/
theorem folds_eq_eqToHom (h : IsRibbonDelooping k θ S) (A : B) :
    S.coev A = eqToHom (eq_of_isRibbonDelooping h _ _) ∧
      S.ev A = eqToHom (eq_of_isRibbonDelooping h _ _) := by
  obtain ⟨e, he⟩ := h.2.2.1 A
  obtain ⟨e', he'⟩ := h.2.2.2.1 A
  exact ⟨he, he'⟩

omit [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [Field k] in
/-- With only one object, the unit, the folds and the cusps are identities by the laws of a pivotal
2-category. -/
theorem folds_cusps_eq_eqToHom_of_subsingleton [Subsingleton B] (S : Pivotal P) (A : B) :
    (∃ h : _ = _, S.coev A = eqToHom h) ∧ (∃ h : _ = _, S.ev A = eqToHom h) ∧
      (∃ h : _ = _, (S.cuspC A).hom = eqToHom h) ∧ ∃ h : _ = _, (S.cuspD A).hom = eqToHom h := by
  obtain rfl := Subsingleton.elim A M.tensorUnit
  exact ⟨⟨_, S.coev_unit⟩, ⟨_, S.ev_unit⟩, S.cuspC_unit, S.cuspD_unit⟩

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Bicategory.Strict B] in
/-- If the ribbon category has direct sums, as a fusion category has, each equivalence with the
category of 1-endomorphisms is additive. -/
theorem map_add_of_hasBinaryBiproducts [Limits.HasBinaryBiproducts C] {A : B}
    (F : C ⥤ (EndMonoidal A)ᴹᵒᵖ) [F.IsEquivalence] {X Y : C} (α β : X ⟶ Y) :
    ((F.map (α + β)).unmop : (F.obj X).unmop ⟶ (F.obj Y).unmop) =
      (F.map α).unmop + (F.map β).unmop := by
  let _ : Preadditive (EndMonoidal A) := inferInstanceAs (Preadditive (A ⟶ A))
  have : (F ⋙ (mopEquiv (EndMonoidal A)).inverse).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact (F ⋙ (mopEquiv (EndMonoidal A)).inverse).map_add

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- Right planar traces of equal 2-endomorphisms of a 2-category with one object are equal. -/
theorem rightTrace_eq_of_cellEq [Subsingleton B] {a a' b : B} {f : a ⟶ b} {f' : a' ⟶ b}
    {α : f ⟶ f} {α' : f' ⟶ f'} (h : CellEq α α') : P.rightTrace α = P.rightTrace α' := by
  obtain rfl := Subsingleton.elim a a'
  obtain ⟨h₁, -, h₃⟩ := h
  obtain rfl := eq_of_heq h₁
  rw [eq_of_heq h₃]

/-- The delooping of a ribbon category is spherical: it has only one object, which is its own
dual, so the front and the back trace close the same 2-morphism. -/
theorem isSpherical_of_isRibbonDelooping (h : IsRibbonDelooping k θ S) : S.IsSpherical := by
  obtain ⟨-, hB, -, he, -⟩ := h
  intro A α
  obtain ⟨e₁, h₁⟩ := he (S.dualObj A)
  obtain ⟨e₂, h₂⟩ := he A
  have hf : HEq (S.evDual A) (S.ev A) := by
    refine id_hom_comp_heq (eqToHom_heq_id _ _) ?_
    rw [h₁, h₂]
    exact (eqToHom_heq_id e₁ M.tensorUnit).trans (eqToHom_heq_id e₂ M.tensorUnit).symm
  exact rightTrace_eq_of_cellEq
    (((cellEq_tensorLeft_map _ (CellEq.rfl' α)).trans
      (cellEq_tensorRight_map _ (CellEq.rfl' α)).symm).whiskerRight hf)

/-- The braided category of which a pivotal 2-category is a delooping is equivalent to the
category of the 1-endomorphisms of the unit object. -/
theorem nonempty_equivalence (h : IsRibbonDelooping k θ S) :
    Nonempty (C ≌ (EndMonoidal M.toGrayMonoid.tensorUnit)ᴹᵒᵖ) := by
  obtain ⟨F, -, hF, -⟩ := h.2.2.2.2.2.2.2
  exact ⟨F.asEquivalence⟩

/-- Every category of 1-morphisms of a delooping of `C` is equivalent to `C`, whatever its two
objects: there are no others. -/
theorem nonempty_equivalence_hom (h : IsRibbonDelooping k θ S) (A X : B) :
    Nonempty (C ≌ (A ⟶ X)) := by
  have := h.2.1
  obtain rfl := Subsingleton.elim A M.tensorUnit
  obtain rfl := Subsingleton.elim X M.tensorUnit
  obtain ⟨e⟩ := nonempty_equivalence h
  exact ⟨e.trans (MonoidalOpposite.mopEquiv _).symm⟩

/-- A category with a delooping is a linear monoidal category: tensoring with an object
commutes with the scalars. -/
theorem whiskerLeft_smul_of_isRibbonDelooping (h : IsRibbonDelooping k θ S) (X : C) {Y Z : C}
    (r : k) (α : Y ⟶ Z) : MonoidalCategoryStruct.whiskerLeft X (r • α) =
      r • MonoidalCategoryStruct.whiskerLeft X α := by
  let _ : BraidedCategory (EndUnit M) := M.toGrayMonoid.endUnitBraided
  obtain ⟨-, -, -, -, -, -, hbil, F, hb, hF, -, -, hlin, -⟩ := h
  obtain ⟨hL, hR⟩ := hbil
  refine F.map_injective ?_
  rw [Functor.Monoidal.map_whiskerLeft]
  apply Quiver.Hom.unmop_inj
  change _ ≫ (Bicategory.whiskerRight (F.map (r • α)).unmop (F.obj X).unmop) ≫ _ = _
  rw [hlin, hlin, Functor.Monoidal.map_whiskerLeft]
  have h0 : ((0 : (F.obj Y).unmop ⟶ (F.obj Z).unmop)) ▷ (F.obj X).unmop = 0 := by
    have := hR _ _ _ (F.obj Y).unmop (F.obj Z).unmop (F.obj X).unmop (1 : k) 0 0
    simpa using this
  have h1 : (r • (F.map α).unmop) ▷ (F.obj X).unmop = r • ((F.map α).unmop ▷ (F.obj X).unmop) := by
    have := hR _ _ _ (F.obj Y).unmop (F.obj Z).unmop (F.obj X).unmop r (F.map α).unmop 0
    simpa [h0] using this
  erw [h1]
  change _ = r • (_ ≫ _ ≫ _)
  rw [Linear.smul_comp, Linear.comp_smul]
  rfl

end Consequences

section Words

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k] (c : Bichar G k)

/-- The 2-category of words with its pivotal structure is a delooping of the category of the
words, braided by the interchangers, with the twist of the bicharacter. -/
theorem isRibbonDelooping_pivotal :
    @IsRibbonDelooping k _ (EndMonoidal (semistrict c).tensorUnit) _ _ _ _
      (wordsBraided c) (wordsRigid c) _ _ _ _ _ _ _ (twistIso c) (pivotal c) := by
  have hl := locallyLinear_deloop G k
  refine ⟨isRibbon_twistIso c, subsingleton_deloop, fun A => ⟨rfl, rfl⟩, fun A => ⟨rfl, rfl⟩,
    fun A => ⟨hom_eq_of_letters_eq rfl, rfl⟩, fun A => ⟨hom_eq_of_letters_eq rfl, rfl⟩,
    ⟨fun _ _ _ f _ _ r η η' => by rw [hl.whiskerLeft_add, hl.whiskerLeft_smul],
      fun _ _ _ _ _ g r η η' => by rw [hl.add_whiskerRight, hl.smul_whiskerRight]⟩, ?_⟩
  let _ : BraidedCategory (EndMonoidal (semistrict c).tensorUnit) := wordsBraided c
  let _ : RightRigidCategory (EndMonoidal (semistrict c).tensorUnit) := wordsRigid c
  have := subsingleton_deloop (G := G) (k := k)
  exact ⟨mopFunctor _, inferInstance, (mopEquiv _).isEquivalence_functor,
    fun X => exists_iso_endDual_of_rightOverTwist (pivotal c) (fun _ => ⟨rfl, rfl⟩)
      (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨hom_eq_of_letters_eq rfl, rfl⟩)
      (fun _ => ⟨hom_eq_of_letters_eq rfl, rfl⟩) (θ := twistIso c) (F := mopFunctor _)
      (fun X => exists_isRightOverTwist_heq_twist c X) X,
    fun α β => rfl, fun r α => rfl, fun X => exists_isRightOverTwist_heq_twist c X⟩

/-- The twist of the line of an element `g` is the scalar `c g g`. -/
theorem twistIso_hom_app_line (g : G) :
    (twistIso c).hom.app (line g : Word G k) = c g g • 𝟙 (line g : Word G k) :=
  twist_hom_eq_smul c _ fun y hy => by
    rw [mem_Ix_line.1 hy, deg_singleton]

/-- The twist of the line of a sum is the product of the twists of the lines of the summands
and of the double braiding: the ribbon identity. -/
theorem twistIso_hom_app_line_add (g h : G) :
    (twistIso c).hom.app (line (g + h) : Word G k) =
      (c g g * c h h * (c g h * c h g)) • 𝟙 (line (g + h) : Word G k) := by
  rw [twistIso_hom_app_line, c.map_add_left, c.map_add_right, c.map_add_right]
  congr 1
  ring

/-- The 2-category of words over a finite group is a spherical prefusion 2-category and a
delooping of its category of words with the twist of the bicharacter: as the source says, the
delooping of a braided fusion category is a prefusion 2-category, and that of a ribbon
category is a pivotal 2-category, which is spherical. -/
theorem isPrefusion_isSpherical_isRibbonDelooping_pivotal [Fintype G] :
    (semistrict c).IsPrefusion k ∧ (pivotal c).IsSpherical ∧
      @IsRibbonDelooping k _ (EndMonoidal (semistrict c).tensorUnit) _ _ _ _
        (wordsBraided c) (wordsRigid c) _ _ _ _ _ _ _ (twistIso c) (pivotal c) :=
  ⟨isPrefusion c, isSpherical c, isRibbonDelooping_pivotal c⟩

/-- The twist of the trivial bicharacter, the symmetric braiding, is the identity. -/
theorem twistIso_trivial : twistIso (Bichar.trivial G k) = Iso.refl _ :=
  Iso.ext (NatTrans.ext (funext fun X => diag_one X))

/-- The 2-category of words for the trivial bicharacter is a delooping of the category of the
words, with its symmetric braiding, for the trivial twist. -/
theorem isRibbonDelooping_refl_trivial :
    @IsRibbonDelooping k _ (EndMonoidal (semistrict (Bichar.trivial G k)).tensorUnit) _ _ _ _
      (wordsBraided (Bichar.trivial G k)) (wordsRigid (Bichar.trivial G k)) _ _ _ _ _ _ _
      (Iso.refl _) (pivotal (Bichar.trivial G k)) := by
  rw [← twistIso_trivial]
  exact isRibbonDelooping_pivotal (Bichar.trivial G k)

/-- The twist of the fermion line is `-1`. -/
theorem twistIso_hom_app_fermion :
    (twistIso (signBichar k)).hom.app (line 1 : Word (ZMod 2) k) =
      -𝟙 (line 1 : Word (ZMod 2) k) := by
  rw [twistIso_hom_app_line, signBichar_one_one, neg_smul, one_smul]

/-- The 2-category of words for the sign bicharacter of the group of order two, over a field
in which `2 ≠ 0`, is not a delooping of a braided category with the trivial twist: the
right-over twist of the fermion line is `-1`. -/
theorem not_isRibbonDelooping_refl_sign {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (h2 : (2 : k) ≠ 0) :
    ¬IsRibbonDelooping k (Iso.refl (𝟭 C)) (pivotal (signBichar k)) := by
  rintro ⟨-, -, -, -, -, -, -, F, -, hF, -, -, -, hτ⟩
  have hE : F.EssSurj := hF.essSurj
  let L : EndMonoidal (semistrict (signBichar k)).tensorUnit := (line 1 : Word (ZMod 2) k)
  obtain ⟨x, hx, hx'⟩ := exists_mem_Ix_of_iso_line (g := (1 : ZMod 2))
    (F.objObjPreimageIso (mop L)).unmop
  obtain ⟨τ, hτ₁, hτ₂⟩ := hτ (F.objPreimage (mop L))
  refine not_heq_id_of_isRightOverTwist (signBichar k) _ hτ₁ hx ?_ ?_
  · rw [hx', signBichar_one_one]
    intro h
    apply h2
    rw [← one_add_one_eq_two]
    nth_rewrite 1 [← h]
    exact neg_add_cancel 1
  · rw [Iso.refl_hom, NatTrans.id_app, F.map_id] at hτ₂
    exact hτ₂

/-- The twist of the line of `1` for the bicharacter of the integers with the values
`2 ^ (m * n)` is `2`. -/
theorem twistIso_hom_app_powBichar_two :
    (twistIso (powBichar (2 : ℚ) two_ne_zero)).hom.app (line 1 : Word ℤ ℚ) =
      (2 : ℚ) • 𝟙 (line 1 : Word ℤ ℚ) := by
  rw [twistIso_hom_app_line, powBichar_two_one_one]

/-- The 2-category of words for the bicharacter of the integers with the values `2 ^ (m * n)`
is not a delooping of the category of the words for the inverse of the twist: the notion tells
the right-over twist from its inverse. -/
theorem not_isRibbonDelooping_symm_twistIso :
    ¬@IsRibbonDelooping ℚ _ (EndMonoidal (semistrict (powBichar (2 : ℚ) two_ne_zero)).tensorUnit)
      _ _ _ _ (wordsBraided (powBichar (2 : ℚ) two_ne_zero))
      (wordsRigid (powBichar (2 : ℚ) two_ne_zero)) _ _ _ _ _ _ _
      (twistIso (powBichar (2 : ℚ) two_ne_zero)).symm
      (pivotal (powBichar (2 : ℚ) two_ne_zero)) := by
  rintro ⟨-, -, -, -, -, -, -, F, -, hF, -, -, hlin, hτ⟩
  exact not_exists_functor_twist_inv (powBichar (2 : ℚ) two_ne_zero) (g := 1)
    (fun g' => by rw [powBichar_two_one_one]; exact powBichar_two_inv_ne g') ⟨F, hF, hlin, hτ⟩

/-- The automorphism of the identity functor with the value `2 ^ n` on the line of `n`. -/
def powTwoIso :
    𝟭 (EndMonoidal (semistrict (Bichar.trivial ℤ ℚ)).tensorUnit) ≅
      𝟭 (EndMonoidal (semistrict (Bichar.trivial ℤ ℚ)).tensorUnit) :=
  degreeIso (Bichar.trivial ℤ ℚ) (fun n => (2 : ℚ) ^ n) fun n => zpow_ne_zero n two_ne_zero

/-- A balanced automorphism that does not commute with duals, the values `2 ^ n` for the
trivial braiding of the words over the integers, has no delooping at all. -/
theorem isTwist_and_not_isRibbonDelooping_powTwoIso :
    @TensorCat.IsTwist _ _ _ (wordsBraided (Bichar.trivial ℤ ℚ)) powTwoIso ∧
      ∀ {B : Type} [Bicategory.{0, 0} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
        [∀ a b : B, Linear ℚ (a ⟶ b)] {M : SemistrictMonoidal B} {P : M.PlanarPivotal}
        (S : Pivotal P),
        ¬@IsRibbonDelooping ℚ _ (EndMonoidal (semistrict (Bichar.trivial ℤ ℚ)).tensorUnit) _ _ _ _
          (wordsBraided (Bichar.trivial ℤ ℚ)) (wordsRigid (Bichar.trivial ℤ ℚ)) _ _ _ _ _ _ _
          powTwoIso S := by
  refine ⟨isTwist_degreeIso _ _ (fun g h => zpow_add₀ two_ne_zero g h), ?_⟩
  intro B _ _ _ _ M P S h
  refine not_isRibbon_degreeIso (Bichar.trivial ℤ ℚ) (fun n => (2 : ℚ) ^ n) _ (g := 1) ?_ h.1
  norm_num

/-- The category of `ZMod 2`-graded words with the symmetric braiding and the parity as twist
is a ribbon category, and its monoidal category and twist are those of the fermions, but the
delooping of the fermions is not a delooping of it: the equivalence must respect the
braidings. -/
theorem isRibbon_and_not_isRibbonDelooping_parity (h2 : (2 : k) ≠ 0) :
    @TensorCat.IsRibbon _ _ _ (wordsBraided (Bichar.trivial (ZMod 2) k))
        (wordsRigid (Bichar.trivial (ZMod 2) k)) (twistIso (signBichar k)) ∧
      ¬@IsRibbonDelooping k _ (EndMonoidal (semistrict (Bichar.trivial (ZMod 2) k)).tensorUnit)
        _ _ _ _ (wordsBraided (Bichar.trivial (ZMod 2) k))
        (wordsRigid (Bichar.trivial (ZMod 2) k)) _ _ _ _ _ _ _
        (twistIso (signBichar k)) (pivotal (signBichar k)) := by
  refine ⟨isRibbon_twistIso_trivial _ fun g h => ?_, ?_⟩
  · rcases zmod_two_eq_zero_or_one g with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one h with rfl | rfl <;>
      simp [signBichar_one_one, Bichar.map_zero_left, Bichar.map_zero_right]
  let _ : BraidedCategory (EndMonoidal (semistrict (signBichar k)).tensorUnit) :=
    wordsBraided (Bichar.trivial (ZMod 2) k)
  rintro ⟨-, -, -, -, -, -, -, F, hb, hF, -, -, hlin, hτ⟩
  let L : EndMonoidal (semistrict (signBichar k)).tensorUnit := (line 1 : Word (ZMod 2) k)
  have hL : (𝟙 L : L ⟶ L) ≠ 0 := fun h => by
    have h' := congrFun (congrFun (congrArg Hom.toFun h) [(1, 0)]) [(1, 0)]
    rw [id_toFun, if_pos ⟨rfl, mem_Ix_line.2 rfl⟩] at h'
    exact one_ne_zero h'
  obtain ⟨x, hx⟩ := exists_mem_Ix_map (signBichar k) hlin hL
  have h1 := value_eq_of_map_twist_eq_smul (signBichar k) hlin hτ
    (twistIso_hom_app_line (signBichar k) 1) hx
  have hβ : (β_ L L).hom = (1 : k) • 𝟙 _ :=
    (endUnitBraiding_inv_eq_swap (Bichar.trivial (ZMod 2) k) L L).trans
      (swap_line_self (Bichar.trivial (ZMod 2) k) 1)
  have h3 := value_eq_of_braiding_eq_smul (signBichar k) hlin hβ hx
  rw [h1, signBichar_one_one] at h3
  apply h2
  rw [← one_add_one_eq_two]
  nth_rewrite 1 [← h3]
  exact neg_add_cancel 1

/-- The equivalence must be linear over `k`: the 2-category of words for the bicharacter of the
integers with the values `I ^ (m * n)` is not a delooping of its own category of words when a
scalar acts there as its complex conjugate, for then the twist of the line of `1` is `-I` times
the identity, and that is the right-over twist of no word. -/
theorem not_isRibbonDelooping_conjLinear :
    ¬@IsRibbonDelooping ℂ _ (EndMonoidal (semistrict (powBichar Complex.I Complex.I_ne_zero)).tensorUnit)
      _ _ (conjLinear _) _ (wordsBraided (powBichar Complex.I Complex.I_ne_zero))
      (wordsRigid (powBichar Complex.I Complex.I_ne_zero)) _ _ _ _ _ _ _
      (twistIso (powBichar Complex.I Complex.I_ne_zero))
      (pivotal (powBichar Complex.I Complex.I_ne_zero)) := by
  let c := powBichar Complex.I Complex.I_ne_zero
  let L : EndMonoidal (semistrict c).tensorUnit := (line 1 : Word ℤ ℂ)
  have hL : (𝟙 L : L ⟶ L) ≠ 0 := fun h => by
    have h' := congrFun (congrFun (congrArg Hom.toFun h) [(1, 0)]) [(1, 0)]
    rw [id_toFun, if_pos ⟨rfl, mem_Ix_line.2 rfl⟩] at h'
    exact one_ne_zero h'
  have hθ := twistIso_hom_app_line c (1 : ℤ)
  rintro ⟨-, -, -, -, -, -, -, F, -, hF, -, -, hlin, hτ⟩
  let _ : Linear ℂ (EndMonoidal (semistrict c).tensorUnit) := conjLinear _
  have : F.Faithful := hF.faithful
  obtain ⟨x, hx⟩ := exists_mem_Ix_map c hlin hL
  have h1 := value_eq_of_map_twist_eq_smul c hlin hτ (r := -Complex.I) ?_ hx
  · exact powBichar_I_ne_neg_I _ h1
  · refine hθ.trans ?_
    change c 1 1 • 𝟙 (line 1 : Word ℤ ℂ) = (starRingEnd ℂ) (-Complex.I) • 𝟙 (line 1 : Word ℤ ℂ)
    simp [c, powBichar_apply]

end Words

section TwoObjects

open ActionDeloop DouglasReutter.TwoObjects

/-- The 2-category of vector spaces graded by the group of order two, with identity folds and
cusps, is not a delooping of the category of 1-endomorphisms of its unit object, although that
category is the loop category: a delooping has no second object. -/
theorem not_isRibbonDelooping_twoObjects :
    ¬@IsRibbonDelooping ℚ _ TwoEnd _ _ _ _ twoBraided (endRightRigid (onePlanar twoData)) _ _ _ _
      _ _ _ (Iso.refl _) (onePivotal twoData) := by
  let _ : BraidedCategory TwoEnd := twoBraided
  let _ : RightRigidCategory TwoEnd := endRightRigid (onePlanar twoData)
  intro h
  exact absurd (congrArg Obj.as (eq_of_isRibbonDelooping h ⟨1⟩ ⟨Multiplicative.ofAdd 1⟩))
    (by decide)

end TwoObjects

end DouglasReutter.DeloopingSanity
