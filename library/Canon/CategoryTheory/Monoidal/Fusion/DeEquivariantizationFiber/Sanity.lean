import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationFiber
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationMonoidal.Sanity
import Canon.CategoryTheory.Monoidal.ModLinear
import Canon.Lemmas.CategoryTheory.FiberCategory.ThinExample
import Canon.Lemmas.CategoryTheory.DeEquivariantization.Uniqueness
import Canon.Lemmas.CategoryTheory.DeEquivariantization.RepExample

/-!
# Tests for the de-equivariantization with its action of `G`

The tensor product over `A`: for a monoidal structure on the `A`-modules that is the tensor
product over `A` (`IsRelativeTensor`), each projection `M ⊗ N ⟶ M ⊗_A N` is a split epimorphism,
it is an isomorphism where the two actions of `A` on `M ⊗ N` agree, and `M ⊗_A N` is also the
coequalizer `(M ⊗ N) ⊗_{A ⊗ A} A` of the source. Two such structures have isomorphic tensor
products, by the one isomorphism of modules that commutes with the projections, and the identity
functor from one to the other is monoidal; so nothing depends on the structure chosen by
`tensorCategory`. Where `D` is linear over the field with a bilinear tensor product, so is the
tensor product over `A`.

The action: `g` acts on a module `M` by keeping its underlying object and letting `A` act
through right translation by `g⁻¹`; on the regular algebra, right translation by `g` sends a
function `f` to `x ↦ f (x * g)`. The monoidal structure of a translation that lies over the
identities is unique. The de-equivariantization acts by these functors, with the identities as
comparisons; the unit element acts by a functor isomorphic to the identity, and where `D` is
linear the functors are linear.

Examples: the finite-dimensional complex representations of the group of order two and of the
symmetric group on three letters, as tensor categories over themselves. For the group of order
two the unit object and `A ⊗_A A` have dimension `2`, and the generator changes the action of
`A` on the regular module. For the symmetric group, acting by one transposition and then by
another is not acting by their product in the opposite order.

What fails: on the chain `0 < 1 < 2` under the maximum, a second product on the modules with lax
projections from the maximum is not the tensor product over the algebra, and is not isomorphic
to the product of the de-equivariantization.

The monoidal category `CategoryTheory.BraidedCategory.CentralFunctor.deEquivariantization`,
defined for central functors in the other convention for the braiding of the centre, is the one
on which the action acts, up to the identity functor.
-/

noncomputable section

universe v₁ u₁ u

open CategoryTheory MonoidalCategory CategoryTheory.Limits Functor.LaxMonoidal
attribute [local instance] Rep.regularAlgebraMonObj

namespace CategoryTheory.CentralFunctor

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (T : CentralFunctor (Rep.FinDim k G) D)

section Regular

/-- A map out of an algebra `A` that is linear for an action `s` of `A` on `Y` is the action on
its value at the unit. -/
theorem eq_unit_smul {A Y : D} [MonObj A] (g : A ⟶ Y) (s : A ⊗ Y ⟶ Y)
    (h : MonObj.mul (X := A) ≫ g = A ◁ g ≫ s) :
    g = (ρ_ A).inv ≫ A ◁ (MonObj.one (X := A) ≫ g) ≫ s := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← h, MonObj.mul_one_assoc,
    Iso.inv_hom_id_assoc]

/-- A morphism of modules out of the regular module is determined by its value on the unit. -/
theorem regular_hom_ext {A : D} [MonObj A] {X : Mod D A} (f f' : Mod.regular A ⟶ X)
    (e : MonObj.one (X := A) ≫ f.hom = MonObj.one (X := A) ≫ f'.hom) : f = f' :=
  Mod.hom_ext _ _ ((eq_unit_smul (A := A) (Y := X.X) f.hom _ f.isModHom.smul_hom).trans
    ((congrArg (fun x => (ρ_ A).inv ≫ A ◁ x ≫ ModObj.smul (M := A) (X := X.X)) e).trans
      (eq_unit_smul (A := A) (Y := X.X) f'.hom _ f'.isModHom.smul_hom).symm))

/-- A map between quotients of `X`, under the quotient maps, is linear for actions of `A` that
the quotient maps intertwine with one action on `X`. -/
theorem smul_comp_of_epi {A X P P' : D} (q : X ⟶ P) (q' : X ⟶ P') (e : P ⟶ P')
    (a : A ⊗ X ⟶ X) (s : A ⊗ P ⟶ P) (s' : A ⊗ P' ⟶ P') [Epi (A ◁ q)]
    (hq : A ◁ q ≫ s = a ≫ q) (hq' : A ◁ q' ≫ s' = a ≫ q') (he : q ≫ e = q') :
    s ≫ e = A ◁ e ≫ s' :=
  (cancel_epi (A ◁ q)).1 (by
    rw [reassoc_of% hq, he, ← hq', ← he, MonoidalCategory.whiskerLeft_comp, Category.assoc])

/-- The inverse of a linear isomorphism is linear. -/
theorem smul_comp_inv {A P P' : D} (e : P ≅ P') (s : A ⊗ P ⟶ P) (s' : A ⊗ P' ⟶ P')
    (h : s ≫ e.hom = A ◁ e.hom ≫ s') : s' ≫ e.inv = A ◁ e.inv ≫ s := by
  rw [Iso.comp_inv_eq, Category.assoc, h, whiskerLeft_inv_hom_assoc]

/-- Whiskering a split epimorphism on the left gives an epimorphism. -/
theorem epi_whiskerLeft_of_isSplitEpi (A : D) {X Y : D} (q : X ⟶ Y) [IsSplitEpi q] :
    Epi (A ◁ q) :=
  ⟨fun a b hab => by
    have h1 := congrArg (fun x => A ◁ section_ q ≫ x) hab
    simpa only [← MonoidalCategory.whiskerLeft_comp_assoc, IsSplitEpi.id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp] using h1⟩

/-- Two endomorphisms of an algebra `A` through which `A` acts on itself in the same way are
equal. -/
theorem eq_of_whiskerRight_comp_mul {A : D} [MonObj A] (r r' : A ⟶ A)
    (h : r ▷ A ≫ MonObj.mul (X := A) = r' ▷ A ≫ MonObj.mul (X := A)) : r = r' := by
  have h1 : ∀ t : A ⟶ A,
      (ρ_ A).inv ≫ A ◁ MonObj.one (X := A) ≫ t ▷ A ≫ MonObj.mul (X := A) = t := fun t => by
    rw [whisker_exchange_assoc, MonObj.mul_one, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [← h1 r, h, h1 r']

end Regular

section Translation

/-- The module `M` translated by `g` has the underlying object of `M`. -/
theorem translationFunctor_obj_X (g : G) (M : Mod D T.regularAlgebra.X) :
    ((T.translationFunctor g).obj M).X = M.X :=
  rfl

/-- On the module `M` translated by `g`, the algebra `A` acts through the automorphism induced
by right translation by `g⁻¹`. -/
theorem translationFunctor_obj_smul (g : G) (M : Mod D T.regularAlgebra.X) :
    ModObj.smul (M := T.regularAlgebra.X) (X := ((T.translationFunctor g).obj M).X) =
      (T.regularTranslation g⁻¹).hom ▷ M.X ≫ ModObj.smul (M := T.regularAlgebra.X) (X := M.X) :=
  rfl

/-- A translation does not change the underlying morphism of a morphism of modules. -/
theorem translationFunctor_map_hom (g : G) {M N : Mod D T.regularAlgebra.X} (f : M ⟶ N) :
    ((T.translationFunctor g).map f).hom = f.hom :=
  rfl

/-- The comparison from acting by `h` and then by `g` to acting by `g * h` is the identity on
underlying objects. -/
theorem translationComp_hom_app_hom (g h : G) (M : Mod D T.regularAlgebra.X) :
    ((T.translationComp g h).hom.app M).hom = 𝟙 M.X :=
  rfl

/-- The automorphisms of `A` induced by right translations compose as the translations do: by
`g` and then by `h` is by `h * g`. -/
theorem regularTranslation_comp (g h : G) :
    T.regularTranslation g ≫ T.regularTranslation h = T.regularTranslation (h * g) :=
  ((T.toFunctor ⋙ Center.forget D).mapMon.map_comp _ _).symm.trans
    (congrArg (T.toFunctor ⋙ Center.forget D).mapMon.map
      (Rep.FinDim.regularAlgebraTranslation_comp k G g h))

/-- Right translation by the unit element induces the identity of `A`. -/
theorem regularTranslation_one : T.regularTranslation (1 : G) = 𝟙 _ :=
  (congrArg (T.toFunctor ⋙ Center.forget D).mapMon.map
    (Rep.FinDim.regularAlgebraTranslation_one k G)).trans
    ((T.toFunctor ⋙ Center.forget D).mapMon.map_id _)

/-- The regular module translated by `g` is isomorphic to the regular module, by the
automorphism of `A` induced by right translation by `g⁻¹`. -/
theorem exists_regular_iso_translationFunctor_obj (g : G) :
    ∃ e : Mod.regular T.regularAlgebra.X ≅
        (T.translationFunctor g).obj (Mod.regular T.regularAlgebra.X),
      e.hom.hom = (T.regularTranslation g⁻¹).hom :=
  ⟨CentralCommAlgebra.comapRegularIso (𝔸 := 𝔸 T) (T.translationIso g), rfl⟩

/-- The unit element acts by a functor isomorphic to the identity, by the identities of the
underlying objects. -/
theorem exists_translationFunctor_one_iso :
    ∃ e : T.translationFunctor (1 : G) ≅ 𝟭 (Mod D T.regularAlgebra.X),
      ∀ M : Mod D T.regularAlgebra.X, (e.hom.app M).hom = 𝟙 M.X := by
  have h1 : (T.regularTranslation (1 : G)⁻¹).hom = 𝟙 T.regularAlgebra.X := by
    rw [inv_one, T.regularTranslation_one]
    rfl
  have key : ∀ M : Mod D T.regularAlgebra.X,
      ModObj.smul (M := T.regularAlgebra.X) (X := ((T.translationFunctor (1 : G)).obj M).X) =
        ModObj.smul (M := T.regularAlgebra.X) (X := M.X) := fun M =>
    (congrArg (fun x => x ▷ M.X ≫ ModObj.smul (M := T.regularAlgebra.X) (X := M.X)) h1).trans
      ((congrArg (· ≫ ModObj.smul (M := T.regularAlgebra.X) (X := M.X))
        (id_whiskerRight T.regularAlgebra.X M.X)).trans (Category.id_comp _))
  refine ⟨NatIso.ofComponents (fun M =>
    { hom := Mod.Hom.mk' (𝟙 M.X) ((Category.comp_id _).trans ((key M).trans
        ((Category.id_comp _).symm.trans (congrArg (· ≫ ModObj.smul (M := T.regularAlgebra.X)
          (X := M.X)) (MonoidalCategory.whiskerLeft_id T.regularAlgebra.X M.X).symm))))
      inv := Mod.Hom.mk' (𝟙 M.X) ((Category.comp_id _).trans ((key M).symm.trans
        ((Category.id_comp _).symm.trans (congrArg (· ≫ ModObj.smul (M := T.regularAlgebra.X)
          (X := ((T.translationFunctor (1 : G)).obj M).X))
            (MonoidalCategory.whiskerLeft_id T.regularAlgebra.X M.X).symm))))
      hom_inv_id := Mod.hom_ext _ _ (Category.comp_id _)
      inv_hom_id := Mod.hom_ext _ _ (Category.comp_id _) })
    (fun _ => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)),
    fun _ => rfl⟩

/-- The automorphism of `A` induced by a right translation commutes with the half-braiding. -/
theorem regularTranslation_braiding (g : G) (X : D) :
    (T.regularTranslation g).hom ▷ X ≫ (T.regularBraiding X).hom =
      (T.regularBraiding X).hom ≫ X ◁ (T.regularTranslation g).hom :=
  (T.toFunctor.map (Rep.FinDim.regularAlgebraTranslation k G g).hom).comm X

end Translation

section RegularAlgebra

variable (k G)

/-- Right translation by `g` sends a function `f` on the group to `x ↦ f (x * g)`. -/
theorem _root_.Rep.FinDim.regularAlgebraTranslation_apply (g : G) (f : G → k) (x : G) :
    (Rep.FinDim.regularAlgebraTranslation k G g).hom.hom.hom f x = f (x * g) :=
  rfl

/-- The object underlying the regular algebra of the finite-dimensional representations is the
representation underlying `Rep.regularAlgebra`, the functions on the group with left
translations. -/
theorem _root_.Rep.FinDim.regularAlgebraMon_X_obj :
    (Rep.FinDim.regularAlgebraMon k G).X.obj = (Rep.regularAlgebra k G).X :=
  rfl

/-- The product of the regular algebra of the finite-dimensional representations is the product
of `Rep.regularAlgebra`, the pointwise product of functions. -/
theorem _root_.Rep.FinDim.regularAlgebraMon_mul_hom :
    (MonObj.mul (X := (Rep.FinDim.regularAlgebraMon k G).X)).hom =
      MonObj.mul (X := (Rep.regularAlgebra k G).X) :=
  rfl

/-- The unit of the regular algebra of the finite-dimensional representations is the unit of
`Rep.regularAlgebra`, the constant functions. -/
theorem _root_.Rep.FinDim.regularAlgebraMon_one_hom :
    (MonObj.one (X := (Rep.FinDim.regularAlgebraMon k G).X)).hom =
      MonObj.one (X := (Rep.regularAlgebra k G).X) :=
  rfl

end RegularAlgebra

section RelativeTensor

variable {T} {m : MonoidalCategory (Mod D T.regularAlgebra.X)}
  {L : (Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal}

/-- A monoidal structure that is the tensor product over `A`, as the data of the library's
`CentralCommAlgebra.TargetData` for the image of the regular algebra in the centre. -/
def IsRelativeTensor.targetData (h : T.IsRelativeTensor m L) : (𝔸 T).TargetData m where
  mu := μ (Mod.forget (D := D) T.regularAlgebra.X)
  eps := ε (Mod.forget (D := D) T.regularAlgebra.X)
  μ_natural_left := μ_natural_left (Mod.forget (D := D) T.regularAlgebra.X)
  μ_natural_right := μ_natural_right (Mod.forget (D := D) T.regularAlgebra.X)
  associativity := associativity (Mod.forget (D := D) T.regularAlgebra.X)
  left_unitality := left_unitality (Mod.forget (D := D) T.regularAlgebra.X)
  right_unitality := right_unitality (Mod.forget (D := D) T.regularAlgebra.X)
  unitIso := h.1.choose
  one_unitIso := h.1.choose_spec.symm
  condition M N := (h.2.2 M N).choose
  isColimit M N := (h.2.2 M N).choose_spec.some
  smul_μ := h.2.1

/-- Where the right action of `A` on `M` and the action of `A` on `N` give the same map
`(M ⊗ A) ⊗ N ⟶ M ⊗ N`, the projection `M ⊗ N ⟶ M ⊗_A N` is an isomorphism. -/
theorem isIso_μ_of_isRelativeTensor (h : T.IsRelativeTensor m L)
    {M N : Mod D T.regularAlgebra.X}
    (hMN : T.regularRightAction M ▷ N.X =
      (α_ M.X T.regularAlgebra.X N.X).hom ≫
        M.X ◁ ModObj.smul (M := T.regularAlgebra.X) (X := N.X)) :
    IsIso (μ (Mod.forget (D := D) T.regularAlgebra.X) M N) :=
  h.targetData.isIso_mu_of_pair_eq hMN

/-- The projection `M ⊗ N ⟶ M ⊗_A N` is an epimorphism. -/
theorem IsRelativeTensor.epi_μ (h : T.IsRelativeTensor m L) (M N : Mod D T.regularAlgebra.X) :
    Epi (μ (Mod.forget (D := D) T.regularAlgebra.X) M N) :=
  let ⟨w, ⟨hc⟩⟩ := h.2.2 M N
  (Cofork.IsColimit.epi hc : Epi (Cofork.ofπ _ w).π)

/-- In an idempotent complete `D`, the projection `M ⊗ N ⟶ M ⊗_A N` is a split epimorphism:
the regular algebra is separable. -/
theorem IsRelativeTensor.isSplitEpi_μ [IsIdempotentComplete D] (h : T.IsRelativeTensor m L)
    (M N : Mod D T.regularAlgebra.X) :
    IsSplitEpi (μ (Mod.forget (D := D) T.regularAlgebra.X) M N) :=
  T.isSplitEpi_mu h.targetData M N

/-- The product of the source: `M ⊗_A N`, with the map `(M ⊗ N) ⊗ A ⟶ M ⊗_A N` that follows the
projection by the right action of `A`, is the coequalizer `(M ⊗ N) ⊗_{A ⊗ A} A` of the action
of `A ⊗ A` on `M ⊗ N` and its action on `A` through the product. -/
theorem IsRelativeTensor.printedAgreement (h : T.IsRelativeTensor m L) :
    (𝔸 T).PrintedAgreement h.targetData :=
  h.targetData.printedAgreement

/-- The unit object of a tensor product over `A` is isomorphic to the regular module. -/
theorem IsRelativeTensor.nonempty_regular_iso_unit (h : T.IsRelativeTensor m L) :
    Nonempty (Mod.regular T.regularAlgebra.X ≅ 𝟙_ (Mod D T.regularAlgebra.X)) :=
  ⟨h.1.choose⟩

/-- A morphism of modules out of the unit object of a tensor product over `A` is determined by
its value on the unit of the lax structure. -/
theorem IsRelativeTensor.unit_hom_ext (h : T.IsRelativeTensor m L) {X : Mod D T.regularAlgebra.X}
    (φ ψ : 𝟙_ (Mod D T.regularAlgebra.X) ⟶ X)
    (e : ε (Mod.forget (D := D) T.regularAlgebra.X) ≫ φ.hom =
      ε (Mod.forget (D := D) T.regularAlgebra.X) ≫ ψ.hom) : φ = ψ := by
  obtain ⟨u, hu⟩ := h.1
  exact (cancel_epi u.hom).1 (regular_hom_ext _ _
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.hom) hu.symm).trans
      (e.trans ((congrArg (· ≫ ψ.hom) hu).trans (Category.assoc _ _ _))))))

/-- The monoidal structure of a translation that lies over the identities of the underlying
objects is unique. -/
theorem IsTranslationMonoidal.unique (h : T.IsRelativeTensor m L) {g : G}
    {s s' : (T.translationFunctor g).Monoidal} (hs : T.IsTranslationMonoidal m L g s)
    (hs' : T.IsTranslationMonoidal m L g s') : s = s' := by
  refine Functor.Monoidal.toLaxMonoidal_injective _ (Functor.LaxMonoidal.ext ?_ ?_)
  · exact h.unit_hom_ext _ _ (hs.1.trans hs'.1.symm)
  · funext M N
    have := h.epi_μ ((T.translationFunctor g).obj M) ((T.translationFunctor g).obj N)
    exact Mod.hom_ext _ _ ((cancel_epi (μ (Mod.forget (D := D) T.regularAlgebra.X)
      ((T.translationFunctor g).obj M) ((T.translationFunctor g).obj N))).1
        ((hs.2 M N).trans (hs'.2 M N).symm))

/-- Where the tensor product of `D` is additive in each variable, so is a tensor product over
`A`. -/
theorem IsRelativeTensor.monoidalPreadditive [Preadditive D] [MonoidalPreadditive D]
    (h : T.IsRelativeTensor m L) : MonoidalPreadditive (Mod D T.regularAlgebra.X) where
  whiskerLeft_zero {M N N'} := by
    have := h.epi_μ M N
    refine (Mod.forget_faithful (D := D) (A := T.regularAlgebra.X)).map_injective
      ((cancel_epi (μ (Mod.forget (D := D) T.regularAlgebra.X) M N)).1 ?_)
    rw [← μ_natural_right]
    simp only [Functor.map_zero, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp,
      Limits.comp_zero]
  zero_whiskerRight {M N N'} := by
    have := h.epi_μ N M
    refine (Mod.forget_faithful (D := D) (A := T.regularAlgebra.X)).map_injective
      ((cancel_epi (μ (Mod.forget (D := D) T.regularAlgebra.X) N M)).1 ?_)
    rw [← μ_natural_left]
    simp only [Functor.map_zero, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
      Limits.comp_zero]
  whiskerLeft_add {M N N'} f g := by
    have := h.epi_μ M N
    refine (Mod.forget_faithful (D := D) (A := T.regularAlgebra.X)).map_injective
      ((cancel_epi (μ (Mod.forget (D := D) T.regularAlgebra.X) M N)).1 ?_)
    rw [← μ_natural_right]
    simp only [Functor.map_add, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
      Preadditive.comp_add, μ_natural_right]
  add_whiskerRight {M N N'} f g := by
    have := h.epi_μ N M
    refine (Mod.forget_faithful (D := D) (A := T.regularAlgebra.X)).map_injective
      ((cancel_epi (μ (Mod.forget (D := D) T.regularAlgebra.X) N M)).1 ?_)
    rw [← μ_natural_left]
    simp only [Functor.map_add, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
      Preadditive.comp_add, μ_natural_left]

/-- Where `D` is linear over the field with a bilinear tensor product, a tensor product over `A`
is bilinear. -/
theorem IsRelativeTensor.monoidalLinear [Preadditive D] [MonoidalPreadditive D] [Linear k D]
    [MonoidalLinear k D] (h : T.IsRelativeTensor m L) :
    haveI := h.monoidalPreadditive
    MonoidalLinear k (Mod D T.regularAlgebra.X) :=
  haveI := h.monoidalPreadditive
  { whiskerLeft_smul := fun M {N N'} r f => by
      have := h.epi_μ M N
      refine (Mod.forget_faithful (D := D) (A := T.regularAlgebra.X)).map_injective
        ((cancel_epi (μ (Mod.forget (D := D) T.regularAlgebra.X) M N)).1 ?_)
      rw [← μ_natural_right]
      simp only [Functor.map_smul, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
        Linear.comp_smul, μ_natural_right]
    smul_whiskerRight := fun r {N N'} f M => by
      have := h.epi_μ N M
      refine (Mod.forget_faithful (D := D) (A := T.regularAlgebra.X)).map_injective
        ((cancel_epi (μ (Mod.forget (D := D) T.regularAlgebra.X) N M)).1 ?_)
      rw [← μ_natural_left]
      simp only [Functor.map_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
        Linear.comp_smul, μ_natural_left] }

end RelativeTensor

section Unique

variable {T} [IsIdempotentComplete D] {m m' : MonoidalCategory (Mod D T.regularAlgebra.X)}
  {L : @Functor.LaxMonoidal _ _ m _ _ _ (Mod.forget (D := D) T.regularAlgebra.X)}
  {L' : @Functor.LaxMonoidal _ _ m' _ _ _ (Mod.forget (D := D) T.regularAlgebra.X)}

/-- Two monoidal structures that are the tensor product over `A` have isomorphic tensor
products: there is an isomorphism of modules from `M ⊗_A N` in the first to `M ⊗_A N` in the
second that commutes with the projections from `M ⊗ N`. -/
theorem IsRelativeTensor.exists_iso (h : T.IsRelativeTensor m L) (h' : T.IsRelativeTensor m' L')
    (M N : Mod D T.regularAlgebra.X) :
    ∃ e : @MonoidalCategoryStruct.tensorObj _ _ m.toMonoidalCategoryStruct M N ≅
        @MonoidalCategoryStruct.tensorObj _ _ m'.toMonoidalCategoryStruct M N,
      @μ _ _ m _ _ _ (Mod.forget (D := D) T.regularAlgebra.X) L M N ≫ e.hom.hom =
        @μ _ _ m' _ _ _ (Mod.forget (D := D) T.regularAlgebra.X) L' M N := by
  obtain ⟨w, ⟨hc⟩⟩ := h.2.2 M N
  obtain ⟨w', ⟨hc'⟩⟩ := h'.2.2 M N
  have hπ : @μ _ _ m _ _ _ (Mod.forget (D := D) T.regularAlgebra.X) L M N ≫
        (hc.coconePointUniqueUpToIso hc').hom =
      @μ _ _ m' _ _ _ (Mod.forget (D := D) T.regularAlgebra.X) L' M N :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hc hc' WalkingParallelPair.one
  have hs := h.isSplitEpi_μ M N
  have hepi := epi_whiskerLeft_of_isSplitEpi T.regularAlgebra.X
    (@μ _ _ m _ _ _ (Mod.forget (D := D) T.regularAlgebra.X) L M N)
  have lin := smul_comp_of_epi
    (@μ _ _ m _ _ _ (Mod.forget (D := D) T.regularAlgebra.X) L M N)
    (@μ _ _ m' _ _ _ (Mod.forget (D := D) T.regularAlgebra.X) L' M N)
    (hc.coconePointUniqueUpToIso hc').hom
    ((α_ T.regularAlgebra.X M.X N.X).inv ≫
      ModObj.smul (M := T.regularAlgebra.X) (X := M.X) ▷ N.X)
    (ModObj.smul (M := T.regularAlgebra.X)
      (X := (@MonoidalCategoryStruct.tensorObj _ _ m.toMonoidalCategoryStruct M N).X))
    (ModObj.smul (M := T.regularAlgebra.X)
      (X := (@MonoidalCategoryStruct.tensorObj _ _ m'.toMonoidalCategoryStruct M N).X))
    ((h.2.1 M N).trans (Category.assoc _ _ _).symm)
    ((h'.2.1 M N).trans (Category.assoc _ _ _).symm) hπ
  exact ⟨{  hom := Mod.Hom.mk' (hc.coconePointUniqueUpToIso hc').hom lin
            inv := Mod.Hom.mk' (hc.coconePointUniqueUpToIso hc').inv
              (smul_comp_inv (hc.coconePointUniqueUpToIso hc') _ _ lin)
            hom_inv_id := Mod.hom_ext _ _ (hc.coconePointUniqueUpToIso hc').hom_inv_id
            inv_hom_id := Mod.hom_ext _ _ (hc.coconePointUniqueUpToIso hc').inv_hom_id }, hπ⟩

omit [IsIdempotentComplete D] in
/-- The isomorphism between the tensor products of two such structures is unique: two maps out
of `M ⊗_A N` that agree after the projection from `M ⊗ N` are equal. -/
theorem IsRelativeTensor.hom_ext (h : T.IsRelativeTensor m L) {M N X : Mod D T.regularAlgebra.X}
    (φ ψ : @MonoidalCategoryStruct.tensorObj _ _ m.toMonoidalCategoryStruct M N ⟶ X)
    (e : @μ _ _ m _ _ _ (Mod.forget (D := D) T.regularAlgebra.X) L M N ≫ φ.hom =
      @μ _ _ m _ _ _ (Mod.forget (D := D) T.regularAlgebra.X) L M N ≫ ψ.hom) : φ = ψ :=
  Mod.hom_ext _ _ ((h.epi_μ M N).left_cancellation _ _ e)

/-- Two monoidal structures that are the tensor product over `A` agree up to the identity
functor: the identity functor from the first to the second is monoidal, and its structure maps
commute with the projections. -/
theorem IsRelativeTensor.exists_monoidal_id (h : T.IsRelativeTensor m L)
    (h' : T.IsRelativeTensor m' L') :
    ∃ φ : @Functor.Monoidal (Mod D T.regularAlgebra.X) _ m (Mod D T.regularAlgebra.X) _ m'
        (𝟭 (Mod D T.regularAlgebra.X)),
      L'.ε ≫ φ.ε.hom = L.ε ∧ ∀ M N, L'.μ M N ≫ (φ.μ M N).hom = L.μ M N := by
  obtain ⟨u, hu⟩ := h.1
  obtain ⟨u', hu'⟩ := h'.1
  have hfaith : (Mod.forget (D := D) T.regularAlgebra.X).Faithful :=
    ⟨fun h => Mod.hom_ext _ _ h⟩
  choose e he using fun X Y => h'.exists_iso h X Y
  have h2 : u'.hom.hom ≫ (u'.inv ≫ u.hom).hom = u.hom.hom := by
    rw [← Mod.comp_hom', Iso.hom_inv_id_assoc]
  have h3 : L'.ε ≫ (u'.symm ≪≫ u).hom.hom = L.ε :=
    (congrArg (· ≫ (u'.inv ≫ u.hom).hom) hu').trans
      ((Category.assoc _ _ _).trans
        ((congrArg (MonObj.one (X := T.regularAlgebra.X) ≫ ·) h2).trans hu.symm))
  obtain ⟨φ, h4, h5⟩ := @Functor.exists_monoidal_of_laxMonoidal_comp
    (Mod D T.regularAlgebra.X) _ m (Mod D T.regularAlgebra.X) _ m' D _ _ (𝟭 _)
    (Mod.forget (D := D) T.regularAlgebra.X) hfaith L' L (fun X Y => h'.isSplitEpi_μ X Y) e he
    (u'.symm ≪≫ u) h3
  exact ⟨φ, (congrArg (fun f => L'.ε ≫ Mod.Hom.hom f) h4).trans h3,
    fun M N => (congrArg (fun f => L'.μ M N ≫ Mod.Hom.hom f) (h5 M N)).trans (he M N)⟩

end Unique

section Named

/-- The monoidal structure of the category on which an action of a group acts. -/
@[reducible]
def actedMonoidal {H : Type*} [Group H] {C : Type*} [Category C] {m : MonoidalCategory C}
    (_ : @TensorCat.GroupAction H _ C _ m) : MonoidalCategory C :=
  m

variable {A : D} [MonObj A]

/-- The tensor product of two modules in a monoidal structure `m` on the modules over `A`. -/
abbrev tensorIn (m : MonoidalCategory (Mod D A)) (M N : Mod D A) : Mod D A :=
  @MonoidalCategoryStruct.tensorObj _ _ m.toMonoidalCategoryStruct M N

/-- The unit object of a monoidal structure `m` on the modules over `A`. -/
abbrev unitIn (m : MonoidalCategory (Mod D A)) : Mod D A :=
  @MonoidalCategoryStruct.tensorUnit _ _ m.toMonoidalCategoryStruct

/-- The projection from the tensor product in `D` of two modules to their tensor product in
`m`, for a lax monoidal structure `L` on the forgetful functor. -/
abbrev projectionIn (m : MonoidalCategory (Mod D A))
    (L : @Functor.LaxMonoidal _ _ m _ _ _ (Mod.forget (D := D) A)) (M N : Mod D A) :
    M.X ⊗ N.X ⟶ (tensorIn m M N).X :=
  @μ _ _ m _ _ _ (Mod.forget (D := D) A) L M N

/-- The action of the algebra `A` on a module. -/
abbrev smulOf (M : Mod D A) : A ⊗ M.X ⟶ M.X :=
  ModObj.smul (M := A) (X := M.X)

/-- The monoidal structures on the identity functor of the modules over `A`, from the monoidal
structure `m` to the monoidal structure `m'`. -/
abbrev IdMonoidal (m m' : MonoidalCategory (Mod D A)) : Type _ :=
  @Functor.Monoidal (Mod D A) _ m (Mod D A) _ m' (𝟭 (Mod D A))

/-- The tensor product of the monoidal structure `m` on the modules over `A` is additive in each
variable. -/
abbrev IsAdditiveIn [Preadditive D] [MonoidalPreadditive D] (m : MonoidalCategory (Mod D A)) :
    Prop :=
  @MonoidalPreadditive (Mod D A) _ _ m

/-- The tensor product of the monoidal structure `m` on the modules over `A` is linear over `R`
in each variable. -/
abbrev IsLinearIn (R : Type*) [Semiring R] [Preadditive D] [MonoidalPreadditive D] [Linear R D]
    [MonoidalLinear R D] (m : MonoidalCategory (Mod D A)) (h : IsAdditiveIn m) : Prop :=
  @MonoidalLinear R _ (Mod D A) _ _ _ m h

/-- The action of `A ⊗ A` on `M ⊗ N` from the right: the first factor is moved across `N` by the
half-braiding and acts on `M`, the second acts on `N`. -/
abbrev pairRightAction (M N : Mod D T.regularAlgebra.X) :
    (M.X ⊗ N.X) ⊗ (T.regularAlgebra.X ⊗ T.regularAlgebra.X) ⟶ M.X ⊗ N.X :=
  (α_ _ _ _).hom ≫ M.X ◁ (α_ _ _ _).inv ≫
    M.X ◁ ((T.regularBraiding N.X).inv ▷ T.regularAlgebra.X) ≫ M.X ◁ (α_ _ _ _).hom ≫
      (α_ _ _ _).inv ≫ (T.regularRightAction M ⊗ₘ T.regularRightAction N)

/-- The first map of the pair of `(M ⊗ N) ⊗_{A ⊗ A} A`: `A ⊗ A` acts on `M ⊗ N` from the
right. -/
abbrev printedLeft (M N : Mod D T.regularAlgebra.X) :
    ((M.X ⊗ N.X) ⊗ (T.regularAlgebra.X ⊗ T.regularAlgebra.X)) ⊗ T.regularAlgebra.X ⟶
      (M.X ⊗ N.X) ⊗ T.regularAlgebra.X :=
  T.pairRightAction M N ▷ T.regularAlgebra.X

/-- The second map of the pair of `(M ⊗ N) ⊗_{A ⊗ A} A`: `A ⊗ A` acts on `A` from the left,
through the product. -/
abbrev printedRight (M N : Mod D T.regularAlgebra.X) :
    ((M.X ⊗ N.X) ⊗ (T.regularAlgebra.X ⊗ T.regularAlgebra.X)) ⊗ T.regularAlgebra.X ⟶
      (M.X ⊗ N.X) ⊗ T.regularAlgebra.X :=
  (α_ (M.X ⊗ N.X) (T.regularAlgebra.X ⊗ T.regularAlgebra.X) T.regularAlgebra.X).hom ≫
    (M.X ⊗ N.X) ◁ (MonObj.mul (X := T.regularAlgebra.X) ▷ T.regularAlgebra.X ≫
      MonObj.mul (X := T.regularAlgebra.X))

/-- The map from `(M ⊗ N) ⊗ A` to the tensor product of `M` and `N` in `m`: the projection of
`L` on the first factor, then the right action of `A`. -/
abbrev printedProjection (m : MonoidalCategory (Mod D T.regularAlgebra.X))
    (L : @Functor.LaxMonoidal _ _ m _ _ _ (Mod.forget (D := D) T.regularAlgebra.X))
    (M N : Mod D T.regularAlgebra.X) :
    (M.X ⊗ N.X) ⊗ T.regularAlgebra.X ⟶ (tensorIn m M N).X :=
  projectionIn m L M N ▷ T.regularAlgebra.X ≫ T.regularRightAction (tensorIn m M N)

end Named

attribute [local instance] tensorCategory tensorProjection translationMonoidal

section Chosen

variable [IsIdempotentComplete D]

/-- The monoidal structure on which the de-equivariantization acts is the tensor product over
`A`, with the projections `tensorProjection`. -/
theorem deEquivAction_isRelativeTensor :
    T.IsRelativeTensor (actedMonoidal T.deEquivAction) T.tensorProjection :=
  T.tensorCategory_spec.1

/-- The unit object of the de-equivariantization is the regular module `A`. -/
theorem deEquivAction_nonempty_regular_iso_unit :
    Nonempty (Mod.regular T.regularAlgebra.X ≅ unitIn (actedMonoidal T.deEquivAction)) :=
  T.deEquivAction_isRelativeTensor.nonempty_regular_iso_unit

/-- In the de-equivariantization each projection `M ⊗ N ⟶ M ⊗_A N` is a split epimorphism. -/
theorem deEquivAction_isSplitEpi_projection (M N : Mod D T.regularAlgebra.X) :
    IsSplitEpi (projectionIn (actedMonoidal T.deEquivAction) T.tensorProjection M N) :=
  T.deEquivAction_isRelativeTensor.isSplitEpi_μ M N

/-- In the de-equivariantization the projection `M ⊗ N ⟶ M ⊗_A N` is an isomorphism where the
right action of `A` on `M` and the action of `A` on `N` give the same map
`(M ⊗ A) ⊗ N ⟶ M ⊗ N`. -/
theorem deEquivAction_isIso_projection {M N : Mod D T.regularAlgebra.X}
    (hMN : T.regularRightAction M ▷ N.X =
      (α_ M.X T.regularAlgebra.X N.X).hom ≫ M.X ◁ smulOf N) :
    IsIso (projectionIn (actedMonoidal T.deEquivAction) T.tensorProjection M N) :=
  isIso_μ_of_isRelativeTensor T.deEquivAction_isRelativeTensor hMN

/-- The product of the de-equivariantization is the product of the source: `M ⊗_A N`, with the
map from `(M ⊗ N) ⊗ A` that follows the projection by the right action of `A`, is the
coequalizer `(M ⊗ N) ⊗_{A ⊗ A} A` of the action of `A ⊗ A` on `M ⊗ N` and its action on `A`
through the product. -/
theorem deEquivAction_isColimit_printed (M N : Mod D T.regularAlgebra.X) :
    ∃ w : T.printedLeft M N ≫
          T.printedProjection (actedMonoidal T.deEquivAction) T.tensorProjection M N =
        T.printedRight M N ≫
          T.printedProjection (actedMonoidal T.deEquivAction) T.tensorProjection M N,
      Nonempty (IsColimit (Cofork.ofπ
        (T.printedProjection (actedMonoidal T.deEquivAction) T.tensorProjection M N) w)) :=
  T.deEquivAction_isRelativeTensor.printedAgreement M N

/-- The tensor product of the de-equivariantization does not depend on the choice of
`tensorCategory`: for every monoidal structure on the `A`-modules that is the tensor product
over `A`, the two tensor products of `M` and `N` are isomorphic as modules, compatibly with the
projections from `M ⊗ N`. -/
theorem deEquivAction_exists_tensor_iso {m' : MonoidalCategory (Mod D T.regularAlgebra.X)}
    {L' : @Functor.LaxMonoidal _ _ m' _ _ _ (Mod.forget (D := D) T.regularAlgebra.X)}
    (h' : T.IsRelativeTensor m' L') (M N : Mod D T.regularAlgebra.X) :
    ∃ e : tensorIn (actedMonoidal T.deEquivAction) M N ≅ tensorIn m' M N,
      projectionIn (actedMonoidal T.deEquivAction) T.tensorProjection M N ≫ e.hom.hom =
        projectionIn m' L' M N :=
  T.deEquivAction_isRelativeTensor.exists_iso h' M N

/-- Two morphisms of modules out of a tensor product of the de-equivariantization that agree
after the projection from `M ⊗ N` are equal. -/
theorem deEquivAction_tensor_hom_ext {M N X : Mod D T.regularAlgebra.X}
    (φ ψ : tensorIn (actedMonoidal T.deEquivAction) M N ⟶ X)
    (e : projectionIn (actedMonoidal T.deEquivAction) T.tensorProjection M N ≫ φ.hom =
      projectionIn (actedMonoidal T.deEquivAction) T.tensorProjection M N ≫ ψ.hom) : φ = ψ :=
  T.deEquivAction_isRelativeTensor.hom_ext φ ψ e

/-- The monoidal category of the de-equivariantization does not depend on the choice of
`tensorCategory`: the identity functor from it to the `A`-modules with any monoidal structure
that is the tensor product over `A` is monoidal. -/
theorem deEquivAction_nonempty_monoidal_id {m' : MonoidalCategory (Mod D T.regularAlgebra.X)}
    {L' : @Functor.LaxMonoidal _ _ m' _ _ _ (Mod.forget (D := D) T.regularAlgebra.X)}
    (h' : T.IsRelativeTensor m' L') :
    Nonempty (IdMonoidal (actedMonoidal T.deEquivAction) m') :=
  let ⟨φ, _⟩ := T.deEquivAction_isRelativeTensor.exists_monoidal_id h'
  ⟨φ⟩

/-- The functor by which `g` acts in the de-equivariantization is the translation functor:
restriction of scalars along right translation by `g⁻¹`. -/
theorem deEquivAction_F (g : G) : T.deEquivAction.F g = T.translationFunctor g :=
  rfl

/-- In the de-equivariantization, `g` sends a module `M` to a module with the same underlying
object. -/
theorem deEquivAction_F_obj_X (g : G) (M : Mod D T.regularAlgebra.X) :
    ((T.deEquivAction.F g).obj M).X = M.X :=
  rfl

/-- In the de-equivariantization, `g` sends a module `M` to the object underlying `M` on which
`A` acts through right translation by `g⁻¹`. -/
theorem deEquivAction_F_obj_smul (g : G) (M : Mod D T.regularAlgebra.X) :
    smulOf ((T.deEquivAction.F g).obj M) = (T.regularTranslation g⁻¹).hom ▷ M.X ≫ smulOf M :=
  rfl

/-- In the de-equivariantization, `g` does not change the underlying morphism of a morphism of
modules. -/
theorem deEquivAction_F_map_hom (g : G) {M N : Mod D T.regularAlgebra.X} (f : M ⟶ N) :
    ((T.deEquivAction.F g).map f).hom = f.hom :=
  rfl

/-- In the de-equivariantization, the comparison from acting by `h` and then by `g` to acting
by `g * h` is the identity on underlying objects. -/
theorem deEquivAction_γ_hom_app_hom (g h : G) (M : Mod D T.regularAlgebra.X) :
    ((T.deEquivAction.γ g h).hom.app M).hom = 𝟙 M.X :=
  rfl

/-- In the de-equivariantization, the tensor comparison of the functor by which `g` acts lies
over the identity of `M ⊗ N`: after the projection of the translated modules it is the
projection of `M` and `N`. -/
theorem deEquivAction_projection_comp_μ (g : G) (M N : Mod D T.regularAlgebra.X) :
    projectionIn (actedMonoidal T.deEquivAction) T.tensorProjection
        ((T.deEquivAction.F g).obj M) ((T.deEquivAction.F g).obj N) ≫
        (μ (T.deEquivAction.F g) M N).hom =
      projectionIn (actedMonoidal T.deEquivAction) T.tensorProjection M N :=
  (T.tensorCategory_spec.2.1 g).2 M N

/-- In the de-equivariantization, the unit comparison of the functor by which `g` acts lies
over the identity: after the unit of the projections it is the unit of the projections. -/
theorem deEquivAction_ε_comp_ε (g : G) :
    ε (Mod.forget (D := D) T.regularAlgebra.X) ≫ (ε (T.deEquivAction.F g)).hom =
      ε (Mod.forget (D := D) T.regularAlgebra.X) :=
  (T.tensorCategory_spec.2.1 g).1

/-- The monoidal structures of the functors of the de-equivariantization do not depend on a
choice: each is the only monoidal structure on the translation functor that lies over the
identities of the underlying objects. -/
theorem deEquivAction_monoidal_unique (g : G) (s : (T.translationFunctor g).Monoidal)
    (hs : T.IsTranslationMonoidal (actedMonoidal T.deEquivAction) T.tensorProjection g s) :
    s = T.deEquivAction.monoidal g :=
  IsTranslationMonoidal.unique T.deEquivAction_isRelativeTensor hs (T.tensorCategory_spec.2.1 g)

/-- In the de-equivariantization the unit element acts by a functor isomorphic to the identity,
by the identities of the underlying objects. -/
theorem deEquivAction_F_one_iso :
    ∃ e : T.deEquivAction.F (1 : G) ≅ 𝟭 (Mod D T.regularAlgebra.X),
      ∀ M : Mod D T.regularAlgebra.X, (e.hom.app M).hom = 𝟙 M.X :=
  T.exists_translationFunctor_one_iso

/-- In the de-equivariantization, `g` sends the regular module to a module isomorphic to it, by
the automorphism of `A` induced by right translation by `g⁻¹`. -/
theorem deEquivAction_F_obj_regular_iso (g : G) :
    ∃ e : Mod.regular T.regularAlgebra.X ≅
        (T.deEquivAction.F g).obj (Mod.regular T.regularAlgebra.X),
      e.hom.hom = (T.regularTranslation g⁻¹).hom :=
  T.exists_regular_iso_translationFunctor_obj g

end Chosen

section Linear

variable [IsIdempotentComplete D] [Preadditive D] [MonoidalPreadditive D]

/-- Where `D` is preadditive with an additive tensor product, the functors by which the group
acts in the de-equivariantization are additive. -/
theorem deEquivAction_F_additive (g : G) : (T.deEquivAction.F g).Additive :=
  ⟨rfl⟩

/-- Where `D` is linear over the field with a bilinear tensor product, as in the source, the
functors by which the group acts in the de-equivariantization are linear. -/
theorem deEquivAction_F_linear [Linear k D] [MonoidalLinear k D] (g : G) :
    (T.deEquivAction.F g).Linear k :=
  ⟨fun _ _ => rfl⟩

/-- Where `D` is preadditive with an additive tensor product, the tensor product of the
de-equivariantization is additive in each variable. -/
theorem deEquivAction_isAdditiveIn : IsAdditiveIn (actedMonoidal T.deEquivAction) :=
  T.deEquivAction_isRelativeTensor.monoidalPreadditive

/-- Where `D` is linear over the field with a bilinear tensor product, as in the source, the
tensor product of the de-equivariantization is bilinear. -/
theorem deEquivAction_isLinearIn [Linear k D] [MonoidalLinear k D] :
    IsLinearIn k (actedMonoidal T.deEquivAction) T.deEquivAction_isAdditiveIn :=
  T.deEquivAction_isRelativeTensor.monoidalLinear

end Linear

section Example

open DeEquivariantizationMonoidalSanity

/-- For the finite-dimensional representations of `G` over themselves, the automorphism of `A`
induced by right translation by `g` sends a function `f` on the group to `x ↦ f (x * g)`. -/
theorem repCentralFunctor_regularTranslation_apply (g : G) (f : G → k) (x : G) :
    ((repCentralFunctor k G).regularTranslation g).hom.hom.hom f x = f (x * g) :=
  rfl

/-- For the finite-dimensional representations of `G` over themselves, different elements of
the group induce different automorphisms of `A`. -/
theorem repCentralFunctor_regularTranslation_injective {g h : G}
    (e : ((repCentralFunctor k G).regularTranslation g).hom =
      ((repCentralFunctor k G).regularTranslation h).hom) : g = h := by
  classical
  have h1 := congrArg (fun φ : (repCentralFunctor k G).regularAlgebra.X ⟶
    (repCentralFunctor k G).regularAlgebra.X => φ.hom.hom (Pi.single g (1 : k)) 1) e
  change (Pi.single g (1 : k) : G → k) (1 * g) = (Pi.single g (1 : k) : G → k) (1 * h) at h1
  rw [one_mul, one_mul, Pi.single_eq_same] at h1
  by_contra hne
  rw [Pi.single_eq_of_ne (Ne.symm hne)] at h1
  exact one_ne_zero h1

/-- For the finite-dimensional representations of `G` over themselves, the de-equivariantization
sends the regular module to a module isomorphic to it by `f ↦ (x ↦ f (x * g⁻¹))`. -/
theorem deEquivAction_repCentralFunctor_F_obj_regular_iso (g : G) :
    ∃ e : Mod.regular (repCentralFunctor k G).regularAlgebra.X ≅
        ((repCentralFunctor k G).deEquivAction.F g).obj
          (Mod.regular (repCentralFunctor k G).regularAlgebra.X),
      ∀ (f : G → k) (x : G), (e.hom.hom.hom.hom f : G → k) x = f (x * g⁻¹) :=
  let ⟨e, he⟩ := (repCentralFunctor k G).deEquivAction_F_obj_regular_iso g
  ⟨e, fun f x => (congrArg (fun φ : (repCentralFunctor k G).regularAlgebra.X ⟶
    (repCentralFunctor k G).regularAlgebra.X => (φ.hom.hom f : G → k) x) he).trans
      (repCentralFunctor_regularTranslation_apply g⁻¹ f x)⟩

/-- The de-equivariantization of the finite-dimensional complex representations of the group of
order two, a tensor category over itself by the embedding in its centre. -/
def deEquivActionZ2 :
    @TensorCat.GroupAction Z2 _ (Mod (Rep.FinDim ℂ Z2) (repCentralFunctor ℂ Z2).regularAlgebra.X) _
      (repCentralFunctor ℂ Z2).tensorCategory :=
  (repCentralFunctor ℂ Z2).deEquivAction

/-- For the group of order two, the unit object of the de-equivariantization, the regular
module of functions on the group, has dimension `2`. -/
theorem deEquivActionZ2_finrank_unit :
    Module.finrank ℂ (unitIn (actedMonoidal deEquivActionZ2)).X.obj.V = 2 := by
  obtain ⟨u⟩ := (repCentralFunctor ℂ Z2).deEquivAction_nonempty_regular_iso_unit
  exact (Rep.FinDim.finrank_eq_of_iso
    ((Mod.forget (D := Rep.FinDim ℂ Z2) (repCentralFunctor ℂ Z2).regularAlgebra.X).mapIso
      u)).symm.trans ((Rep.FinDim.finrank_regularAlgebra ℂ Z2).trans (by decide))

/-- For the group of order two, the tensor product over `A` of the regular module with itself
has dimension `2`, while their tensor product has dimension `4`. -/
theorem deEquivActionZ2_finrank_tensor_regular :
    Module.finrank ℂ (tensorIn (actedMonoidal deEquivActionZ2)
      (Mod.regular (repCentralFunctor ℂ Z2).regularAlgebra.X)
      (Mod.regular (repCentralFunctor ℂ Z2).regularAlgebra.X)).X.obj.V = 2 := by
  obtain ⟨u⟩ := (repCentralFunctor ℂ Z2).deEquivAction_nonempty_regular_iso_unit
  exact (Rep.FinDim.finrank_eq_of_iso
    ((Mod.forget (D := Rep.FinDim ℂ Z2) (repCentralFunctor ℂ Z2).regularAlgebra.X).mapIso
      (whiskerLeftIso (Mod.regular (repCentralFunctor ℂ Z2).regularAlgebra.X) u ≪≫
        ρ_ (Mod.regular (repCentralFunctor ℂ Z2).regularAlgebra.X)))).trans
    ((Rep.FinDim.finrank_regularAlgebra ℂ Z2).trans (by decide))

/-- For the group of order two, the generator changes the action of `A` on the regular
module. -/
theorem deEquivActionZ2_F_obj_regular_smul_ne :
    smulOf ((deEquivActionZ2.F (Multiplicative.ofAdd 1)).obj
        (Mod.regular (repCentralFunctor ℂ Z2).regularAlgebra.X)) ≠
      smulOf (Mod.regular (repCentralFunctor ℂ Z2).regularAlgebra.X) := fun h => by
  have h' : ((repCentralFunctor ℂ Z2).regularTranslation (Multiplicative.ofAdd 1 : Z2)⁻¹).hom ▷
        (repCentralFunctor ℂ Z2).regularAlgebra.X ≫
          MonObj.mul (X := (repCentralFunctor ℂ Z2).regularAlgebra.X) =
      ((repCentralFunctor ℂ Z2).regularTranslation (1 : Z2)).hom ▷
        (repCentralFunctor ℂ Z2).regularAlgebra.X ≫
          MonObj.mul (X := (repCentralFunctor ℂ Z2).regularAlgebra.X) := by
    rw [regularTranslation_one]
    exact h.trans ((congrArg (· ≫ MonObj.mul (X := (repCentralFunctor ℂ Z2).regularAlgebra.X))
      (id_whiskerRight _ _)).trans (Category.id_comp _)).symm
  exact absurd (repCentralFunctor_regularTranslation_injective
    (eq_of_whiskerRight_comp_mul _ _ h')) (by decide)

/-- The de-equivariantization of the finite-dimensional complex representations of the
symmetric group on three letters, a tensor category over itself by the embedding in its
centre. -/
def deEquivActionS3 :
    @TensorCat.GroupAction (Equiv.Perm (Fin 3)) _
      (Mod (Rep.FinDim ℂ (Equiv.Perm (Fin 3)))
        (repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularAlgebra.X) _
      (repCentralFunctor ℂ (Equiv.Perm (Fin 3))).tensorCategory :=
  (repCentralFunctor ℂ (Equiv.Perm (Fin 3))).deEquivAction

/-- For the symmetric group on three letters, acting on the regular module by one transposition
and then by another is not acting by their product in the opposite order: the two modules have
different actions of `A`. -/
theorem deEquivActionS3_F_obj_F_obj_ne :
    (deEquivActionS3.F (Equiv.swap (0 : Fin 3) 1)).obj
        ((deEquivActionS3.F (Equiv.swap (1 : Fin 3) 2)).obj
          (Mod.regular (repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularAlgebra.X)) ≠
      (deEquivActionS3.F (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1)).obj
        (Mod.regular (repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularAlgebra.X) := fun h => by
  have h2 := congr_arg_heq
    (fun M : Mod (Rep.FinDim ℂ (Equiv.Perm (Fin 3)))
      (repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularAlgebra.X => smulOf M) h
  have h3 : ((repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularTranslation
          (Equiv.swap (0 : Fin 3) 1)⁻¹).hom ▷
        (repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularAlgebra.X ≫
        ((repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularTranslation
          (Equiv.swap (1 : Fin 3) 2)⁻¹).hom ▷
        (repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularAlgebra.X ≫
          MonObj.mul (X := (repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularAlgebra.X) =
      ((repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularTranslation
          (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1)⁻¹).hom ▷
        (repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularAlgebra.X ≫
          MonObj.mul (X := (repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularAlgebra.X) :=
    @eq_of_heq ((repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularAlgebra.X ⊗
        (repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularAlgebra.X ⟶
      (repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularAlgebra.X) _ _ h2
  have h' : ((repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularTranslation
          ((Equiv.swap (1 : Fin 3) 2)⁻¹ * (Equiv.swap (0 : Fin 3) 1)⁻¹)).hom ▷
        (repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularAlgebra.X ≫
          MonObj.mul (X := (repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularAlgebra.X) =
      ((repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularTranslation
          (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1)⁻¹).hom ▷
        (repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularAlgebra.X ≫
          MonObj.mul (X := (repCentralFunctor ℂ (Equiv.Perm (Fin 3))).regularAlgebra.X) := by
    rw [← regularTranslation_comp]
    exact (comp_whiskerRight_assoc _ _ _ _).trans h3
  exact absurd (repCentralFunctor_regularTranslation_injective
    (eq_of_whiskerRight_comp_mul _ _ h')) (by decide)

end Example

section NonExample

open ThinExample

/-- What fails: on the chain `0 < 1 < 2` under the maximum, a tensor category over the
representations of the trivial group whose algebra is the unit `0`, the second product `star`
on the modules has the regular module as unit and projections `x ⊔ y ≤ star x y` that make the
forgetful functor lax monoidal, but it is not the tensor product over the algebra: the two
actions on `1 ⊗ 1` agree and the projection `1 ⊔ 1 ≤ 2` is not an isomorphism. -/
theorem not_isRelativeTensor_starMonoidal :
    ¬ thinCentral.IsRelativeTensor (starMonoidal (Rep.FinDim.regularAlgebraMon ℚ PUnit.{1}))
      (starLax (Rep.FinDim.regularAlgebraMon ℚ PUnit.{1})) := fun h =>
  not_isIso_starLax_μ _ (isIso_μ_of_isRelativeTensor h (Subsingleton.elim _ _))

/-- On the chain, the maximum as product on the modules is the tensor product over the
algebra. -/
theorem isRelativeTensor_supMonoidal :
    thinCentral.IsRelativeTensor (supMonoidal (Rep.FinDim.regularAlgebraMon ℚ PUnit.{1}))
      (supLax (Rep.FinDim.regularAlgebraMon ℚ PUnit.{1})) :=
  ⟨⟨starUnitIso _, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _,
    fun _ _ => ⟨Subsingleton.elim _ _, ⟨Cofork.IsColimit.mk _ (fun s => s.π)
      (fun _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)⟩⟩⟩

/-- What fails: on the chain, the second product `star` of the middle element with itself is
not isomorphic to its product in the de-equivariantization of the chain, which is the
maximum. -/
theorem not_nonempty_star_iso_deEquivAction_tensor :
    ¬ Nonempty (tensorIn (starMonoidal (Rep.FinDim.regularAlgebraMon ℚ PUnit.{1}))
        (thinMod (Rep.FinDim.regularAlgebraMon ℚ PUnit.{1}) (1 : Fin 3))
        (thinMod (Rep.FinDim.regularAlgebraMon ℚ PUnit.{1}) (1 : Fin 3)) ≅
      tensorIn (actedMonoidal thinCentral.deEquivAction)
        (thinMod (Rep.FinDim.regularAlgebraMon ℚ PUnit.{1}) (1 : Fin 3))
        (thinMod (Rep.FinDim.regularAlgebraMon ℚ PUnit.{1}) (1 : Fin 3))) := fun ⟨e⟩ =>
  let ⟨e', _⟩ := thinCentral.deEquivAction_exists_tensor_iso isRelativeTensor_supMonoidal
    (thinMod (Rep.FinDim.regularAlgebraMon ℚ PUnit.{1}) (1 : Fin 3))
    (thinMod (Rep.FinDim.regularAlgebraMon ℚ PUnit.{1}) (1 : Fin 3))
  not_nonempty_star_iso_sup _ ⟨e ≪≫ e'⟩

end NonExample

section Link

variable (S : BraidedCategory.CentralFunctor (Rep.FinDim k G) D) [IsIdempotentComplete D]

/-- The monoidal category `BraidedCategory.CentralFunctor.deEquivariantization` of a central
functor in the convention of Mathlib's braiding of the centre is a tensor product over `A` for
the same functor in the reverse convention. -/
theorem exists_isRelativeTensor_deEquivariantization :
    ∃ L : @Functor.LaxMonoidal _ _ S.deEquivariantization _ _ _
        (Mod.forget (D := D) S.reverse.regularAlgebra.X),
      S.reverse.IsRelativeTensor S.deEquivariantization L :=
  let ⟨L, u, hd⟩ := Classical.choose_spec S.exists_isRelativeTensor
  ⟨L, ⟨u, hd.1.symm⟩, fun M N => (hd.2 M N).2, fun M N => (hd.2 M N).1⟩

/-- The de-equivariantization acts on the monoidal category
`BraidedCategory.CentralFunctor.deEquivariantization`, up to the identity functor: the identity
functor from the category on which it acts is monoidal. -/
theorem deEquivAction_reverse_nonempty_monoidal_id :
    Nonempty (IdMonoidal (A := S.reverse.regularAlgebra.X)
      (actedMonoidal S.reverse.deEquivAction) S.deEquivariantization) :=
  let ⟨_, hL⟩ := exists_isRelativeTensor_deEquivariantization S
  S.reverse.deEquivAction_nonempty_monoidal_id hL

end Link

end CategoryTheory.CentralFunctor

end
