import Canon.TensorCat.Nilpotent
import Canon.Lemmas.TensorCat.CyclicallyNilpotentEquivalence
import Canon.Lemmas.TensorCat.GradingTransport

/-!
# Cyclically nilpotent categories and chains of subcategories

`TensorCat.IsCyclicallyNilpotent k C` is an inductive proposition.  Remark 4.14.16 of Etingof,
Gelaki, Nikshych and Ostrik, *Tensor categories*, describes the same categories by a sequence
`Vec = C₀ ⊂ C₁ ⊂ … ⊂ Cₙ = C` of tensor subcategories of `C`, each `Cᵢ₊₁` with a faithful grading by
a cyclic group whose trivial component is `Cᵢ`.  `isCyclicallyNilpotent_iff_hasCyclicChain` proves
that the two descriptions agree.
-/

namespace Checks.CyclicChain

open CategoryTheory MonoidalCategory TensorCat

universe w v u

/-- `C` has a sequence of full monoidal subcategories `P 0`, …, `P n`, the first tensor equivalent
to the vector spaces and the last all of `C`, such that each `P (i + 1)` has a faithful grading by
a cyclic group whose trivial component is `P i`. -/
def HasCyclicChain (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : Prop :=
  ∃ (n : ℕ) (P : ℕ → ObjectProperty C) (_ : ∀ i, (P i).IsMonoidal),
    IsTensorEquivalent k (P 0).FullSubcategory (FGModuleCat.{w} k) ∧ (∀ X, P n X) ∧
    ∀ i < n, ∃ (G : Type u) (_ : Group G) (_ : IsCyclic G)
      (γ : Grading G (P (i + 1)).FullSubcategory), γ.IsFaithful ∧
        ∀ X, P i X ↔ ∃ hX : P (i + 1) X, γ.component 1 ⟨X, hX⟩

section Image

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D] (J : D ⥤ C)

/-- The objects of `C` that are isomorphic to the image of an object of the class `Q`. -/
def image (Q : ObjectProperty D) : ObjectProperty C :=
  fun X => ∃ Y, Q Y ∧ Nonempty (J.obj Y ≅ X)

variable [MonoidalCategory C] [MonoidalCategory D] [J.Monoidal]

/-- The image of a monoidal class of objects under a monoidal functor is a monoidal class. -/
instance isMonoidal_image (Q : ObjectProperty D) [Q.IsMonoidal] : (image J Q).IsMonoidal where
  prop_unit := ⟨𝟙_ D, Q.prop_unit, ⟨(Functor.Monoidal.εIso J).symm⟩⟩
  prop_tensor := by
    rintro X X' ⟨Y, hY, ⟨e⟩⟩ ⟨Y', hY', ⟨e'⟩⟩
    exact ⟨Y ⊗ Y', ObjectProperty.prop_tensor hY hY',
      ⟨(Functor.Monoidal.μIso J Y Y').symm ≪≫ (e ⊗ᵢ e')⟩⟩

/-- A faithful grading of a class `Q'` of objects of `D` with trivial component `Q` gives a
faithful grading of the image of `Q'` under a fully faithful monoidal functor, with the image of `Q`
as trivial component. -/
theorem exists_grading_image [Preadditive C] [Preadditive D] [J.Additive] [J.Full] [J.Faithful]
    {G : Type u} [Group G] (Q Q' : ObjectProperty D) [Q'.IsMonoidal]
    (γ : Grading G Q'.FullSubcategory) (hγ : γ.IsFaithful)
    (hQ : ∀ Y, Q Y ↔ ∃ hY : Q' Y, γ.component 1 ⟨Y, hY⟩) :
    ∃ γ' : Grading G (image J Q').FullSubcategory, γ'.IsFaithful ∧
      ∀ X, image J Q X ↔ ∃ hX : image J Q' X, γ'.component 1 ⟨X, hX⟩ := by
  have hI : ∀ Y : Q'.FullSubcategory, image J Q' ((Q'.ι ⋙ J).obj Y) := fun Y =>
    ⟨Y.obj, Y.property, ⟨Iso.refl _⟩⟩
  let E : Q'.FullSubcategory ⥤ (image J Q').FullSubcategory := (image J Q').lift (Q'.ι ⋙ J) hI
  let _ : E.Monoidal := SubcategoryLift.monoidal _ _ hI
  have : E.Additive := SubcategoryLift.additive _ _ hI
  have : E.EssSurj := ⟨fun X => by
    obtain ⟨Y, hY, ⟨e⟩⟩ := X.property
    exact ⟨⟨Y, hY⟩, ⟨(image J Q').isoMk e⟩⟩⟩
  refine ⟨γ.map E, (γ.map_isFaithful_iff E).2 hγ, fun X => ⟨?_, ?_⟩⟩
  · rintro ⟨Y, hY, ⟨e⟩⟩
    obtain ⟨hY', h1⟩ := (hQ Y).1 hY
    exact ⟨⟨Y, hY', ⟨e⟩⟩, ⟨Y, hY'⟩, h1, ⟨(image J Q').isoMk e⟩⟩
  · rintro ⟨hX, Y, h1, ⟨e⟩⟩
    exact ⟨Y.obj, (hQ _).2 ⟨Y.property, h1⟩, ⟨(image J Q').ι.mapIso e⟩⟩

end Image

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A category is tensor equivalent to its full subcategory on a monoidal class that contains
every object. -/
theorem isTensorEquivalent_of_forall (P : ObjectProperty C) [P.IsMonoidal] (hP : ∀ X, P X) :
    IsTensorEquivalent k C P.FullSubcategory :=
  SubcategoryLift.isTensorEquivalent P (𝟭 C) hP fun Y _ => ⟨Y, ⟨Iso.refl _⟩⟩

/-- A faithful grading of `C` is one of its full subcategory on a monoidal class that contains every
object. -/
theorem exists_grading_of_forall {G : Type u} [Group G] (γ : Grading G C) (hγ : γ.IsFaithful)
    (P : ObjectProperty C) [P.IsMonoidal] (hP : ∀ X, P X) :
    ∃ γ' : Grading G P.FullSubcategory, γ'.IsFaithful ∧
      ∀ X hX, γ'.component 1 ⟨X, hX⟩ ↔ γ.component 1 X := by
  let E : C ⥤ P.FullSubcategory := P.lift (𝟭 C) hP
  let _ : E.Monoidal := SubcategoryLift.monoidal P (𝟭 C) hP
  have : E.Additive := SubcategoryLift.additive P (𝟭 C) hP
  have : E.EssSurj := ⟨fun X => ⟨X.obj, ⟨P.isoMk (Iso.refl _)⟩⟩⟩
  have := γ.isClosedUnderIsomorphisms 1
  refine ⟨γ.map E, (γ.map_isFaithful_iff E).2 hγ, fun X hX => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨Y, hY, ⟨e⟩⟩
    exact (γ.component 1).prop_of_iso (P.ι.mapIso e) hY
  · exact ⟨X, h, ⟨P.isoMk (Iso.refl _)⟩⟩

/-- A cyclically nilpotent category has a chain of subcategories. -/
theorem hasCyclicChain (h : IsCyclicallyNilpotent k C) : HasCyclicChain k C := by
  induction h with
  | vec C h =>
    have hM : (⊤ : ObjectProperty C).IsMonoidal :=
      { prop_unit := trivial, prop_tensor := fun _ _ _ _ => trivial }
    exact ⟨0, fun _ => ⊤, fun _ => hM,
      ((isTensorEquivalent_of_forall ⊤ fun _ => trivial).symm).trans_vec h,
      fun _ => trivial, by simp⟩
  | extension C D G γ hγ hD _ ih =>
    obtain ⟨n, P, hM, h0, hn, hs⟩ := ih
    obtain ⟨F, hF, hT, hE⟩ := hD
    have := hT.additive
    have := hT.linear
    let J : D ⥤ C := F ⋙ (γ.component 1).ι
    have hM0 : (⊤ : ObjectProperty C).IsMonoidal :=
      { prop_unit := trivial, prop_tensor := fun _ _ _ _ => trivial }
    let P' : ℕ → ObjectProperty C := fun i => if i ≤ n then image J (P i) else ⊤
    have hP : ∀ i ≤ n, P' i = image J (P i) := fun i hi => if_pos hi
    have hP' : P' (n + 1) = ⊤ := if_neg (by omega)
    have hI : ∀ i, (P' i).IsMonoidal := fun i => by
      by_cases hi : i ≤ n
      · rw [hP i hi]
        infer_instance
      · rw [show P' i = ⊤ from if_neg hi]
        exact hM0
    refine ⟨n + 1, P', hI, ?_, fun X => ?_, fun i hi => ?_⟩
    · have key : ∀ (Q : ObjectProperty C) (_ : Q.IsMonoidal), Q = image J (P 0) →
          IsTensorEquivalent k Q.FullSubcategory (FGModuleCat.{w} k) := by
        rintro _ _ rfl
        exact (SubcategoryLift.isTensorEquivalent (image J (P 0)) ((P 0).ι ⋙ J)
          (fun Y => ⟨Y.obj, Y.property, ⟨Iso.refl _⟩⟩)
          (fun X ⟨Y, hY, e⟩ => ⟨⟨Y, hY⟩, e⟩)).symm.trans_vec h0
      exact key _ _ (hP 0 (Nat.zero_le n))
    · rw [hP']
      trivial
    · have key : ∀ (Q Q' : ObjectProperty C) (_ : Q'.IsMonoidal), Q = P' i → Q' = P' (i + 1) →
          ∃ (G : Type u) (_ : Group G) (_ : IsCyclic G) (γ : Grading G Q'.FullSubcategory),
            γ.IsFaithful ∧ ∀ X, Q X ↔ ∃ hX : Q' X, γ.component 1 ⟨X, hX⟩ := by
        intro Q Q' _ hQ hQ'
        obtain hi' | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
        · rw [hP i (by omega)] at hQ
          rw [hP (i + 1) (by omega)] at hQ'
          subst hQ hQ'
          obtain ⟨G, _, _, γ', hγ', hi'⟩ := hs i hi'
          obtain ⟨γ'', h''⟩ := exists_grading_image J (P i) (P (i + 1)) γ' hγ' hi'
          exact ⟨G, inferInstance, inferInstance, γ'', h''⟩
        · rw [hP i le_rfl] at hQ
          rw [hP'] at hQ'
          subst hQ hQ'
          obtain ⟨γ', hγ', h1⟩ := exists_grading_of_forall γ hγ ⊤ fun _ => trivial
          have := γ.isClosedUnderIsomorphisms 1
          refine ⟨G, inferInstance, inferInstance, γ', hγ', fun X => ⟨?_, ?_⟩⟩
          · rintro ⟨Y, -, ⟨e⟩⟩
            exact ⟨trivial, (h1 X _).2 ((γ.component 1).prop_of_iso e (F.obj Y).property)⟩
          · rintro ⟨hX, hX1⟩
            exact ⟨F.objPreimage ⟨X, (h1 X hX).1 hX1⟩, hn _,
              ⟨(γ.component 1).ι.mapIso (F.objObjPreimageIso _)⟩⟩
      exact key _ _ _ rfl rfl

/-- **Remark 4.14.16.** A category is cyclically nilpotent exactly if it has a sequence of tensor
subcategories from the vector spaces to itself, each with a faithful grading by a cyclic group whose
trivial component is the previous one. -/
theorem isCyclicallyNilpotent_iff_hasCyclicChain :
    IsCyclicallyNilpotent k C ↔ HasCyclicChain k C := by
  refine ⟨hasCyclicChain, ?_⟩
  rintro ⟨n, P, hM, h0, hn, hs⟩
  have key : ∀ i ≤ n, IsCyclicallyNilpotent k (P i).FullSubcategory := by
    intro i
    induction i with
    | zero => exact fun _ => .vec _ h0
    | succ i ih =>
      intro hi
      obtain ⟨G, _, _, γ, hγ, h1⟩ := hs i hi
      refine .extension _ (P i).FullSubcategory G γ hγ ?_ (ih (by omega))
      have hle : ∀ X : (P i).FullSubcategory, P (i + 1) ((P i).ι.obj X) := fun X =>
        ((h1 X.obj).1 X.property).1
      let E : (P i).FullSubcategory ⥤ (P (i + 1)).FullSubcategory := (P (i + 1)).lift (P i).ι hle
      let _ : E.Monoidal := SubcategoryLift.monoidal _ _ hle
      have : E.Additive := SubcategoryLift.additive _ _ hle
      have : E.Linear k := SubcategoryLift.linear _ _ hle
      exact SubcategoryLift.isTensorEquivalent (γ.component 1) E
        (fun X => ((h1 X.obj).1 X.property).2)
        (fun Y hY => ⟨⟨Y.obj, (h1 Y.obj).2 ⟨Y.property, hY⟩⟩, ⟨Iso.refl _⟩⟩)
  exact IsCyclicallyNilpotent.of_isTensorEquivalent k (key n le_rfl)
    (isTensorEquivalent_of_forall (P n) hn).symm

end Checks.CyclicChain
