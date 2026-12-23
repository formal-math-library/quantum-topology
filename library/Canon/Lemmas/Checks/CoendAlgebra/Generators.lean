/-
Generators of Deligne–Kelly products of locally presentable categories.
-/
import Canon.Lemmas.PrTensor.CompactGenerators
import Canon.Lemmas.PrTensor.DeligneKellyGenerators

/-!
# Generators of Deligne–Kelly products

`Canon.Lemmas.PrTensor.DeligneKellyEnoughProjectives` shows that the objects `c ⊠ d` of two
generating families of compact projective objects generate a Deligne–Kelly product. Here the
generators need not be projective or compact.

* `isLocallyPresentable_colimitsClosure`: a full subcategory of a locally presentable category that
  a small family generates under colimits is locally presentable.
* `colimitsClosure_deligneKelly`: if the objects `G i` generate `M` and the objects `H j` generate
  `N` under colimits, then the objects `G i ⊠ H j` generate the Deligne–Kelly product.
* `exists_compact_generators`: compact generators of a locally finitely presentable category.
-/

universe u

namespace Checks.InternalEnd

open CategoryTheory CategoryTheory.Limits Opposite PrTensor PrTensorLemmas

/-- The objects of a small family in a locally presentable category are `κ`-presentable for one
regular cardinal `κ`. -/
theorem exists_isCardinalPresentable {E : Type (u + 1)} [Category.{u} E]
    [IsLocallyPresentable.{u} E] {ι : Type u} (G : ι → E) :
    ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular), ∀ i, IsCardinalPresentable (G i) κ := by
  have h : ∀ i, ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular), IsCardinalPresentable (G i) κ :=
    fun i => (inferInstance : IsPresentable.{u} (G i)).exists_cardinal
  choose c hc hG using h
  obtain ⟨κ, h₁, h₂⟩ := HasCardinalLT.exists_regular_cardinal_forall.{u} fun i => (c i).ord.ToType
  have : Fact κ.IsRegular := ⟨h₁⟩
  refine ⟨κ, this, fun i => ?_⟩
  have := hG i
  exact isCardinalPresentable_of_le (G i) (κ := c i)
    (le_of_lt (by simpa [hasCardinalLT_iff_cardinal_mk_lt] using h₂ i))

/-- The full subcategory generated under small colimits by a small family of objects of a locally
presentable category is locally presentable. -/
theorem isLocallyPresentable_colimitsClosure {E : Type (u + 1)} [Category.{u} E]
    [IsLocallyPresentable.{u} E] {ι : Type u} (G : ι → E) :
    IsLocallyPresentable.{u} ((ObjectProperty.ofObj G).colimitsClosure
      (fun J : Cat.{u, u} => (J : Type u))).FullSubcategory := by
  have := hasColimits_of_isLocallyPresentable ‹IsLocallyPresentable.{u} E›
  have := hasColimits_colimitsClosure G
  have := preservesColimits_colimitsClosure_ι G
  obtain ⟨κ, _, hκ⟩ := exists_isCardinalPresentable G
  let P := (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u))
  let G' : ι → P.FullSubcategory := fun i =>
    ⟨G i, ObjectProperty.colimitsClosure.of_mem _ (ObjectProperty.ofObj_apply _ i)⟩
  have hG' : ∀ i, IsCardinalPresentable (G' i) κ := fun i =>
    Functor.isCardinalAccessible_of_natIso (F := P.ι ⋙ coyoneda.obj (op (G i)))
      (NatIso.ofComponents (fun x => Equiv.toIso
        { toFun := fun f => (ObjectProperty.homMk f : G' i ⟶ x)
          invFun := fun f : G' i ⟶ x => f.hom
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }) fun _ => rfl) κ
  have htop : (ObjectProperty.ofObj G').colimitsClosure
      (fun J : Cat.{u, u} => (J : Type u)) = ⊤ := by
    refine top_unique fun ⟨a, ha⟩ _ => ?_
    induction ha with
    | of_mem a ha =>
      obtain ⟨i⟩ := ha
      exact ObjectProperty.colimitsClosure.of_mem _ (ObjectProperty.ofObj_apply _ i)
    | @of_isoClosure X Y e h ih =>
      exact ObjectProperty.prop_of_iso _ (P.isoMk e : (⟨X, h⟩ : P.FullSubcategory) ≅ ⟨Y, _⟩)
        (ih trivial)
    | @of_colimitPresentation X J pres h ih =>
      exact ObjectProperty.colimitsClosure.of_colimitPresentation
        { diag := P.lift pres.diag h
          ι := { app := fun j => ObjectProperty.homMk (pres.ι.app j)
                 naturality := fun i j f => ObjectProperty.hom_ext _ (pres.ι.naturality f) }
          isColimit := isColimitOfReflects P.ι pres.isColimit } fun j => ih j trivial
  refine ⟨κ, ‹_›, (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ κ).2
    ⟨ObjectProperty.ofObj G', inferInstance,
      isStrongGenerator_of_colimitsClosure_eq_top _ htop, ?_⟩⟩
  rintro _ ⟨i⟩
  exact hG' i

open Cardinal in
attribute [local instance] fact_isRegular_aleph0 in
/-- Every locally finitely presentable category has a small family of compact objects from which all
others arise by small colimits. -/
theorem exists_compact_generators (E : Type (u + 1)) [Category.{u} E]
    [IsLocallyFinitelyPresentable.{u} E] :
    ∃ (ι : Type u) (G : ι → E), (∀ i, IsFinitelyPresentable.{u} (G i)) ∧
      (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤ := by
  obtain ⟨Q, _, hQ⟩ := HasCardinalFilteredGenerator.exists_small_generator E ℵ₀
  let G : Shrink.{u} (Subtype Q) → E := fun i => ((equivShrink _).symm i).1
  refine ⟨_, G, fun i => hQ.le_isCardinalPresentable _ ((equivShrink _).symm i).2,
    top_unique fun X _ => ?_⟩
  obtain ⟨J, _, _, ⟨p⟩⟩ := hQ.exists_colimitsOfShape X
  refine ObjectProperty.colimitsClosure.of_colimitPresentation (a := Cat.of J)
    p.toColimitPresentation fun j => ObjectProperty.colimitsClosure.of_mem _ ?_
  have h := ObjectProperty.ofObj_apply G (equivShrink _ ⟨_, p.prop_diag_obj j⟩)
  simpa [G] using h

variable {k : Type u} [Field k]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

/-- A replete full subcategory of a Deligne–Kelly product that is locally presentable, is closed
under small colimits and contains the objects `m ⊠ n` contains every object. -/
theorem prop_of_isDeligneKellyProduct {T : M ⥤ N ⥤ P} (hT : IsDeligneKellyProduct k T)
    (R : ObjectProperty P) [R.IsClosedUnderIsomorphisms]
    [IsLocallyPresentable.{u} R.FullSubcategory] [PreservesColimitsOfSize.{u, u} R.ι]
    (hR : ∀ m n, R ((T.obj m).obj n)) (x : P) : R x := by
  obtain ⟨hT₁, hT₂⟩ := hT.isCocontinuousBilinear
  have := hasColimits_of_isLocallyPresentable ‹IsLocallyPresentable.{u} R.FullSubcategory›
  let T₀ : M ⥤ N ⥤ R.FullSubcategory :=
    { obj := fun m => R.lift (T.obj m) (hR m)
      map := fun f =>
        { app := fun n => ObjectProperty.homMk ((T.map f).app n)
          naturality := fun _ _ g => ObjectProperty.hom_ext _ ((T.map f).naturality g) }
      map_id := fun m => by ext n; exact congrArg (fun t => t.app n) (T.map_id m)
      map_comp := fun f g => by ext n; exact congrArg (fun t => t.app n) (T.map_comp f g) }
  have hT₀ : IsCocontinuousBilinear k T₀ :=
    ⟨fun m => isCocontinuousLinear_of_comp_ι k _ (T₀.obj m) (hT₁ m),
      fun n => isCocontinuousLinear_of_comp_ι k _ (T₀.flip.obj n) (hT₂ n)⟩
  have := hT.isEquivalence R.FullSubcategory
  let F := postcompBilinear k R.FullSubcategory T hT.isCocontinuousBilinear
  let X : (cocontinuousBilinear k M N R.FullSubcategory).FullSubcategory := ⟨T₀, hT₀⟩
  let e := (ObjectProperty.ι _).mapIso (F.objObjPreimageIso X)
  let θ (m : M) (n : N) : (F.objPreimage X).obj.obj ((T.obj m).obj n) ≅ (T₀.obj m).obj n :=
    (e.app m).app n
  have hι : IsCocontinuousLinear k R.ι := ⟨inferInstance, ⟨fun _ _ => rfl⟩, inferInstance⟩
  have := hT.isLocallyPresentable
  obtain ⟨i⟩ := hT.nonempty_iso ((F.objPreimage X).property.comp k hι) (isCocontinuousLinear_id k)
    (fun m n => R.ι.mapIso (θ m n)) fun {m m' n n'} f g => by
      have h₁ : (F.objPreimage X).obj.map ((T.obj m').map g) ≫ (θ m' n').hom =
        (θ m' n).hom ≫ (T₀.obj m').map g := (e.hom.app m').naturality g
      have h₂ : (F.objPreimage X).obj.map ((T.map f).app n) ≫ (θ m' n).hom =
        (θ m n).hom ≫ (T₀.map f).app n := congrArg (fun t => t.app n) (e.hom.naturality f)
      exact congrArg R.ι.map (show (F.objPreimage X).obj.map ((T.map f).app n ≫ (T.obj m').map g) ≫
          (θ m' n').hom = (θ m n).hom ≫ (T₀.map f).app n ≫ (T₀.obj m').map g by
        rw [Functor.map_comp, Category.assoc, h₁, reassoc_of% h₂])
  exact R.prop_of_iso (i.app x) ((F.objPreimage X).obj.obj x).property

/-- The objects `G i ⊠ H j` of two generating families generate a Deligne–Kelly product under small
colimits. -/
theorem colimitsClosure_deligneKelly {T : M ⥤ N ⥤ P} (hT : IsDeligneKellyProduct k T) {ι κ : Type u}
    (G : ι → M) (H : κ → N)
    (hG : (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤)
    (hH : (ObjectProperty.ofObj H).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤) :
    (ObjectProperty.ofObj fun p : ι × κ => (T.obj (G p.1)).obj (H p.2)).colimitsClosure
      (fun J : Cat.{u, u} => (J : Type u)) = ⊤ := by
  have := hT.isLocallyPresentable
  have := hasColimits_of_isLocallyPresentable hT.isLocallyPresentable
  have := isLocallyPresentable_colimitsClosure fun p : ι × κ => (T.obj (G p.1)).obj (H p.2)
  have := preservesColimits_colimitsClosure_ι fun p : ι × κ => (T.obj (G p.1)).obj (H p.2)
  exact top_unique fun x _ => prop_of_isDeligneKellyProduct hT _
    (colimitsClosure_bifunctor T (fun m => (hT.isCocontinuousBilinear.1 m).2.2)
      (fun n => (hT.isCocontinuousBilinear.2 n).2.2) G H hG hH) x

end Checks.InternalEnd
