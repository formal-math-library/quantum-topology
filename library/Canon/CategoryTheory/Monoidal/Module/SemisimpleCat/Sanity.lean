import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat.Linear
import Canon.Lemmas.Bimod.TensorPseudofunctorEquivalence
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.RightForm
import Canon.Lemmas.TensorCat.RightModuleCategory
import Canon.Lemmas.HigherFusion.Suspension.Inclusion
import Canon.Lemmas.TensorCat.DualNumberModules
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Lines
import Canon.TensorCat.RightModuleCategory
import Canon.Lemmas.TensorCat.VecFusion
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Canon.Lemmas.HigherFusion.ModulesOverVect

/-!
# Tests for the 2-category of finite semisimple module categories

A multifusion category acting on itself is an object, and over a multifusion category the objects
are the finite semisimple module categories in the sense of Etingof–Gelaki–Nikshych–Ostrik, all of
them categories of modules over separable algebras. So the finite-dimensional vector spaces
give one; the category of all vector spaces is not one. Every linear module functor between two
objects is a 1-morphism, right exactness being automatic, every 1-morphism is additive, linear
and exact, and the compositions and structure isomorphisms are those of functors and natural
transformations. Over the monoidal opposite of a semisimple finite tensor category the objects are
its left module categories `TensorCat.SemisimpleModuleCat`.
-/

namespace CategoryTheory.SemisimpleModuleCatSanity

universe w v₁ u₁ v u

open MonoidalCategory MonoidalRightAction Functor.LaxRightLinear Limits

section Regular

variable (k : Type w) [Field k] (A : Type u₁) [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

variable [TensorCat.IsMultifusion k A]

/-- A multifusion category as a module category over itself. -/
def regular : SemisimpleModuleCat.{v₁, u₁} k A where
  carrier := A
  isLinearRightAction := TensorCat.isLinearRightAction_self k A

end Regular

/-- Finite-dimensional vector spaces form an object over themselves, with a simple object. -/
theorem exists_fgModuleCat (k : Type) [Field k] :
    ∃ M : SemisimpleModuleCat.{0, 1} k (FGModuleCat.{0} k),
      Nonempty (M.carrier ≌ FGModuleCat.{0} k) ∧ ∃ S : M.carrier, Simple S := by
  have := TensorCat.fgModuleCat_isMultifusion (k := k)
  refine ⟨regular k (FGModuleCat k), ⟨Equivalence.refl⟩, ?_⟩
  obtain ⟨n, S, hS, hrep⟩ := TensorCat.IsMultifusion.finite_simples (k := k) (C := FGModuleCat k)
  obtain ⟨m, T, b, hT, hb, ⟨e⟩⟩ :=
    TensorCat.IsSemisimple.isSemisimpleObject (𝟙_ (FGModuleCat k))
  rcases m with _ | m
  · have : IsZero b.pt := by
      refine (IsZero.iff_id_eq_zero _).2 ?_
      exact hb.some.isLimit.hom_ext fun j => j.as.elim0
    have h := (IsZero.iff_id_eq_zero _).1 (IsZero.of_iso this e)
    exact absurd (congrArg (fun f => f.hom.hom (1 : k)) h) (by simp)
  · exact ⟨T 0, hT 0⟩

/-- Vector spaces graded by the group of order two act on themselves, as an object with two simple
objects that are not isomorphic. -/
theorem exists_vecG_two :
    ∃ M : SemisimpleModuleCat.{0, 1} ℚ (TensorCat.VecG ℚ
        (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ)),
      ∃ S T : M.carrier, Simple S ∧ Simple T ∧ ¬ Nonempty (S ≅ T) := by
  have h := TensorCat.VecG.isFusion (k := ℚ)
    (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ))
  let ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ := 1
  suffices ∃ S T : TensorCat.VecG ℚ ω, Simple S ∧ Simple T ∧ ¬ Nonempty (S ≅ T) from
    ⟨regular ℚ _, this⟩
  refine ⟨TensorCat.VecG.single ℚ ω (Multiplicative.ofAdd 0),
    TensorCat.VecG.single ℚ ω (Multiplicative.ofAdd 1), TensorCat.VecG.single_simple _,
    TensorCat.VecG.single_simple _, fun ⟨e⟩ => ?_⟩
  have hne : Multiplicative.ofAdd (0 : ZMod 2) ≠ Multiplicative.ofAdd 1 := by decide
  have : Simple (TensorCat.VecG.single ℚ ω (Multiplicative.ofAdd 0)) :=
    TensorCat.VecG.single_simple _
  exact id_nonzero (TensorCat.VecG.single ℚ ω (Multiplicative.ofAdd 0))
    (e.hom_inv_id.symm.trans
      (by rw [TensorCat.VecG.single_hom_eq_zero hne e.hom, Limits.zero_comp]))

/-- The finitely generated modules over the dual numbers, which are finite abelian but not
semisimple, are no object. -/
theorem not_exists_dualNumber (A : Type u₁) [Category.{v₁} A] [Preadditive A] [Linear ℚ A]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear ℚ A] :
    ¬ ∃ (M : SemisimpleModuleCat.{v, u} ℚ A),
      Nonempty (FGModuleCat.{0} (DualNumber ℚ) ≌ M.carrier) := by
  rintro ⟨M, ⟨e⟩⟩
  exact TensorCat.not_projective_epsObj ℚ ((Equivalence.map_projective_iff e _).1
    (TensorCat.projective_of_isSemisimple_of_isLocallyFinite ℚ _))

/-- The category of all vector spaces is no object, whatever acts. -/
theorem not_exists_moduleCat (A : Type u₁) [Category.{v₁} A] [Preadditive A] [Linear ℚ A]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear ℚ A] :
    ¬ ∃ (M : SemisimpleModuleCat.{v, u} ℚ A) (e : ModuleCat.{0} ℚ ⥤ M.carrier),
      e.Full ∧ e.Faithful ∧ ∃ _ : e.Additive, e.Linear ℚ := by
  rintro ⟨M, e, hf, hff, ha, hl⟩
  let V := ModuleCat.of ℚ (ℕ →₀ ℚ)
  have h : Module.Finite ℚ (V ⟶ V) := by
    have := TensorCat.IsLocallyFinite.finite_hom (k := ℚ) (e.obj V) (e.obj V)
    exact Module.Finite.of_injective (e.mapLinearMap ℚ) e.map_injective
  have h' : Module.Finite ℚ (ℕ →₀ ℚ) := by
    have : Module.Finite ℚ ((ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ)) :=
      Module.Finite.equiv (ModuleCat.homLinearEquiv (M := V) (N := V) (S := ℚ))
    refine Module.Finite.of_injective
      (LinearMap.smulRightₗ (M₂ := ℕ →₀ ℚ) (Finsupp.lapply (0 : ℕ))) fun v w hvw => ?_
    simpa using congrArg (fun f : (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) => f (Finsupp.single 0 1)) hvw
  exact Set.infinite_univ (α := ℕ) (Set.finite_univ_iff.2
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))))

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {L M N P : SemisimpleModuleCat.{v, u} k A}

/-- Every object of the underlying category is projective, so every short exact sequence in it
splits. -/
theorem projective_carrier (M : SemisimpleModuleCat.{v, u} k A) (X : M.carrier) : Projective X :=
  TensorCat.projective_of_isSemisimple_of_isLocallyFinite k X

/-- There are only finitely many simple objects up to isomorphism. -/
theorem exists_finite_simples (M : SemisimpleModuleCat.{v, u} k A) :
    ∃ (n : ℕ) (S : Fin n → M.carrier), ∀ X : M.carrier, Simple X →
      ∃ i, Nonempty (X ≅ S i) := by
  obtain ⟨n, S, -, h⟩ :=
    TensorCat.IsFiniteAbelian.finite_simples (k := k) (C := M.carrier)
  exact ⟨n, S, h⟩

/-- Of the semisimple right module categories with finite-dimensional morphism spaces, the objects
are those with finitely many simple objects: the other conditions on a finite abelian category hold
by themselves. -/
theorem exists_equivalence_iff (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalRightAction A C] [IsLinearRightAction k A C] [TensorCat.IsLocallyFinite k C]
    [TensorCat.IsSemisimple C] :
    (∃ M : SemisimpleModuleCat.{v, u} k A, Nonempty (M.carrier ≌ C)) ↔
      ∃ (n : ℕ) (S : Fin n → C), (∀ i, Simple (S i)) ∧
        ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  refine ⟨fun ⟨M, ⟨e⟩⟩ => ?_, fun h => ?_⟩
  · obtain ⟨n, S, hs, hS⟩ := TensorCat.IsFiniteAbelian.finite_simples (k := k) (C := M.carrier)
    refine ⟨n, fun i => e.functor.obj (S i), fun i => ?_, fun X hX => ?_⟩
    · have := hs i
      exact simple_obj e.functor (S i)
    · obtain ⟨i, ⟨f⟩⟩ := hS (e.inverse.obj X) (simple_obj e.inverse X)
      exact ⟨i, ⟨(e.counitIso.app X).symm ≪≫ e.functor.mapIso f⟩⟩
  · have hp (X : C) : Projective X := TensorCat.projective_of_isSemisimple_of_isLocallyFinite k X
    have : TensorCat.IsFiniteAbelian k C :=
      { enoughProjectives := ⟨fun X => ⟨⟨X, 𝟙 X⟩⟩⟩
        finite_simples := h }
    exact ⟨{ carrier := C }, ⟨Equivalence.refl⟩⟩

/-- The category has a generator: one object with a nonzero morphism to every nonzero object, so
that, all objects being projective, it is a category of finite-dimensional modules over an
algebra. -/
theorem exists_generator (M : SemisimpleModuleCat.{v, u} k A) :
    ∃ g : M.carrier, ∀ X : M.carrier, ¬ IsZero X → ∃ f : g ⟶ X, f ≠ 0 := by
  obtain ⟨h, -⟩ := (TensorCat.IsFiniteAbelian.toIsLocallyFinite (k := k) (C := M.carrier)).abelian
  obtain ⟨n, S, -, hS⟩ :=
    TensorCat.IsFiniteAbelian.finite_simples (k := k) (C := M.carrier)
  have : HasFiniteBiproducts M.carrier :=
    HasFiniteBiproducts.of_hasFiniteProducts
  refine ⟨⨁ S, fun X hX => ?_⟩
  obtain ⟨m, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject X
  rcases m with _ | m
  · exact absurd (IsZero.of_iso ((IsZero.iff_id_eq_zero _).2
      (hb.isLimit.hom_ext fun j => j.as.elim0)) e) hX
  · obtain ⟨i, ⟨ei⟩⟩ := hS (T 0) (hT 0)
    refine ⟨biproduct.π S i ≫ ei.inv ≫ b.ι 0 ≫ e.inv, fun h0 => ?_⟩
    have h1 : biproduct.ι S i ≫ (biproduct.π S i ≫ ei.inv ≫ b.ι 0 ≫ e.inv) ≫ e.hom ≫ b.π 0 =
        ei.inv := by
      simp
    rw [h0, zero_comp, comp_zero] at h1
    have := hT 0
    exact id_nonzero (T 0) (by rw [← ei.hom_inv_id, ← h1, comp_zero])

/-- The ground field acts through the unit of `A` as on the category itself. -/
theorem smul_unit (M : SemisimpleModuleCat.{v, u} k A) (m : M.carrier) (c : k) :
    (m ⊴ᵣ (c • 𝟙 (𝟙_ A))) ≫ (ρᵣ m).hom = c • (ρᵣ m).hom := by
  rw [IsLinearRightAction.actionHomRight_smul, MonoidalRightAction.actionHomRight_id,
    Linear.smul_comp, Category.id_comp]

/-- Acting by a zero object gives a zero object. -/
theorem isZero_actionObj (M : SemisimpleModuleCat.{v, u} k A) (m : M.carrier) (a : A)
    (ha : IsZero a) : IsZero (m ⊙ᵣ a) := by
  have h0 : m ⊴ᵣ (0 : a ⟶ a) = 0 := by
    have h := IsLinearRightAction.actionHomRight_add (k := k) (A := A) m (0 : a ⟶ a) 0
    simpa using h
  rw [IsZero.iff_id_eq_zero, ← h0, ← (IsZero.iff_id_eq_zero a).1 ha,
    MonoidalRightAction.actionHomRight_id]

/-- The action commutes with every scalar in each variable. -/
theorem smul_action (M : SemisimpleModuleCat.{v, u} k A) (c : k) {m m' : M.carrier} (f : m ⟶ m')
    {a a' : A} (g : a ⟶ a') :
    (c • f) ⊵ᵣ a = c • (f ⊵ᵣ a) ∧ m ⊴ᵣ (c • g) = c • (m ⊴ᵣ g) :=
  ⟨IsLinearRightAction.smul_actionHomLeft c f a, IsLinearRightAction.actionHomRight_smul c m g⟩

/-- Every linear module functor is a 1-morphism. -/
theorem exists_hom_of_linear (F : M.carrier ⥤ N.carrier) [F.RightLinear A] [F.Additive]
    [F.Linear k] : ∃ f : M ⟶ N, ∃ e : f.functor ≅ F, NatTrans.IsRightLinear A e.hom :=
  ⟨({ functor := F
      isRightExactLinear := ⟨inferInstance, inferInstance,
        TensorCat.preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k F⟩ } :
      RightModuleFunctor k A M.carrier N.carrier), Iso.refl F,
    fun (m : M.carrier) (a : A) => by
    change 𝟙 (F.obj m) ⊵ᵣ a ≫ μᵣ F m a = μᵣ F m a ≫ 𝟙 _
    simp⟩

/-- A 1-morphism is additive and linear and preserves finite limits and colimits. -/
theorem exact_of_hom (f : M ⟶ N) :
    ∃ _ : f.functor.Additive, f.functor.Linear k ∧ PreservesFiniteLimits f.functor ∧
      PreservesFiniteColimits f.functor := by
  obtain ⟨_, h, _⟩ := f.isRightExactLinear
  exact ⟨inferInstance, h,
    TensorCat.preservesFiniteLimits_of_isSemisimple_of_isLocallyFinite k _, inferInstance⟩

/-- A 1-morphism commutes with the action. -/
theorem nonempty_obj_action_iso (f : M ⟶ N) (m : M.carrier) (a : A) :
    Nonempty (f.functor.obj m ⊙ᵣ a ≅ f.functor.obj (m ⊙ᵣ a)) :=
  ⟨Functor.RightLinear.μᵣIso f.functor m a⟩

/-- Composition is composition of functors, the first written applied first. -/
theorem comp_obj (f : L ⟶ M) (g : M ⟶ N) (x : L.carrier) :
    (f ≫ g).functor.obj x = g.functor.obj (f.functor.obj x) := rfl

/-- The identity is the identity functor. -/
theorem id_obj (x : L.carrier) : (𝟙 L : L ⟶ L).functor.obj x = x := rfl

/-- The lineator of a composite is that of the second functor followed by the image of that of the
first. -/
theorem comp_μᵣ (f : L ⟶ M) (g : M ⟶ N) (x : L.carrier) (a : A) :
    μᵣ (f ≫ g).functor x a =
      μᵣ g.functor (f.functor.obj x) a ≫ g.functor.map (μᵣ f.functor x a) := rfl

/-- A 2-morphism is a module transformation, and every one is a 2-morphism. -/
theorem existsUnique_two_morphism {f g : M ⟶ N} (t : f.functor ⟶ g.functor) :
    (∀ (m : M.carrier) (a : A),
        t.app m ⊵ᵣ a ≫ μᵣ g.functor m a = μᵣ f.functor m a ≫ t.app (m ⊙ᵣ a)) ↔
      ∃! η : f ⟶ g, η.1 = t :=
  ⟨fun h => ⟨⟨t, h⟩, rfl, fun _ h' => Subtype.ext h'⟩, fun ⟨η, h, _⟩ => h ▸ η.2⟩

/-- Every 1-morphism has a zero endomorphism, which absorbs all others: `Mod(A)` is a linear
2-category and not only a (2,1)-category. -/
theorem exists_zero_two_morphism (f : M ⟶ N) :
    ∃ z : f ⟶ f, ∀ θ : f ⟶ f, z ≫ θ = z ∧ θ ≫ z = z :=
  ⟨⟨0, SemisimpleModuleCat.isRightLinear_zero f f⟩, fun θ =>
    ⟨Subtype.ext (Limits.zero_comp (f := θ.1)), Subtype.ext (Limits.comp_zero (f := θ.1))⟩⟩

/-- Whiskering on the two sides is that of natural transformations. -/
theorem whisker_app {f f' : L ⟶ M} {g g' : M ⟶ N} (s : f ⟶ f') (t : g ⟶ g') (x : L.carrier) :
    (Bicategory.whiskerLeft f t).1.app x = t.1.app (f.functor.obj x) ∧
      (Bicategory.whiskerRight s g).1.app x = g.functor.map (s.1.app x) :=
  ⟨rfl, rfl⟩

/-- The structure isomorphisms are identities on objects. -/
theorem structure_app (f : L ⟶ M) (g : M ⟶ N) (h : N ⟶ P) (x : L.carrier) :
    (Bicategory.associator f g h).hom.1.app x = 𝟙 _ ∧
      (Bicategory.leftUnitor f).hom.1.app x = 𝟙 _ ∧
        (Bicategory.rightUnitor f).hom.1.app x = 𝟙 _ :=
  ⟨rfl, rfl, rfl⟩

/-- When a module category is generated by an object with only scalar endomorphisms, a module
transformation of the identity is a scalar, so the only idempotents among them are the identity
and zero, which absorbs every other one. On the representations of the group of order two the
projection to the invariants, a natural endomorphism of the identity, is no such scalar. -/
theorem idempotent_end_id (M : SemisimpleModuleCat.{v, u} k A) (m₀ : M.carrier)
    (hend : ∀ f : m₀ ⟶ m₀, ∃ c : k, f = c • 𝟙 m₀)
    (hgen : ∀ X : M.carrier, ∃ a : A, Nonempty (X ≅ m₀ ⊙ᵣ a))
    (η : 𝟙 M ⟶ 𝟙 M) (hη : η ≫ η = η) :
    η = 𝟙 (𝟙 M) ∨ ∀ θ : 𝟙 M ⟶ 𝟙 M, η ≫ θ = η := by
  obtain ⟨c, hc⟩ := hend (η.1.app m₀)
  have hX (X : M.carrier) : η.1.app X = c • 𝟙 X := by
    obtain ⟨a, ⟨e⟩⟩ := hgen X
    have h : η.1.app m₀ ⊵ᵣ a = η.1.app (m₀ ⊙ᵣ a) :=
      (Category.comp_id _).symm.trans ((η.2 m₀ a).trans (Category.id_comp _))
    rw [hc] at h
    erw [IsLinearRightAction.smul_actionHomLeft, MonoidalRightAction.id_actionHomLeft] at h
    have hn : e.hom ≫ η.1.app (m₀ ⊙ᵣ a) = η.1.app X ≫ e.hom := η.1.naturality e.hom
    rw [← h] at hn
    refine (cancel_mono e.hom).1 (hn.symm.trans ?_)
    change e.hom ≫ (c • 𝟙 (m₀ ⊙ᵣ a)) = (c • 𝟙 X) ≫ e.hom
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  have hi : η.1.app m₀ ≫ η.1.app m₀ = η.1.app m₀ :=
    congrArg (fun t : 𝟙 M ⟶ 𝟙 M => t.1.app m₀) hη
  rw [hc] at hi
  erw [Linear.smul_comp, Category.id_comp, smul_smul] at hi
  by_cases h0 : 𝟙 m₀ = (0 : m₀ ⟶ m₀)
  · left
    refine Subtype.ext (NatTrans.ext (funext fun X => ?_))
    obtain ⟨a, ⟨e⟩⟩ := hgen X
    have hz : 𝟙 X = 0 := by
      rw [← e.hom_inv_id, ← Category.comp_id e.hom, Category.assoc,
        ← MonoidalRightAction.id_actionHomLeft a m₀, h0]
      have : (0 : m₀ ⟶ m₀) ⊵ᵣ a = 0 := by
        simpa using IsLinearRightAction.smul_actionHomLeft (A := A) (0 : k) (𝟙 m₀) a
      rw [this, zero_comp, comp_zero]
    change η.1.app X = 𝟙 X
    rw [hX X, hz, smul_zero]
  · have hcc : c * c = c := by
      by_contra hne
      exact h0 ((smul_eq_zero.1 (by rw [sub_smul, hi, sub_self] :
        (c * c - c) • 𝟙 m₀ = 0)).resolve_left (sub_ne_zero.2 hne))
    by_cases hc0 : c = 0
    · right
      intro θ
      refine Subtype.ext (NatTrans.ext (funext fun X => ?_))
      change η.1.app X ≫ θ.1.app X = η.1.app X
      rw [hX X, hc0, zero_smul, zero_comp]
    · left
      refine Subtype.ext (NatTrans.ext (funext fun X => ?_))
      change η.1.app X = 𝟙 X
      rw [hX X, (mul_eq_left₀ hc0).1 hcc, one_smul]

section RegularHom

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A] [TensorCat.IsFiniteAbelian k A]
  [TensorCat.IsSemisimple A]

/-- The module endofunctors of `A` acting on itself are, up to isomorphism, the `x ⊗ -`, and the
transformations between two of these are the morphisms of `A`: the delooping of `A` is the full
sub-bicategory of `Mod(A)` on the regular object, as in the source. -/
theorem endo_regular :
    (∀ F : TensorCat.Suspension.regular k A ⟶ TensorCat.Suspension.regular k A,
        ∃ x : A, Nonempty (HigherFusion.Suspension.mulLeftHom k x ≅ F)) ∧
      (∀ x a : A, (HigherFusion.Suspension.mulLeftHom k x).functor.obj a = x ⊗ a) ∧
        ∀ x y : A, Nonempty ((x ⟶ y) ≃
          (HigherFusion.Suspension.mulLeftHom k x ⟶ HigherFusion.Suspension.mulLeftHom k y)) :=
  ⟨fun F => ⟨_, ⟨HigherFusion.Suspension.mulLeftValueIso k F⟩⟩, fun _ _ => rfl, fun x y =>
    ⟨Equiv.ofBijective _ (HigherFusion.Suspension.bijective_mulLeftMap k x y)⟩⟩

end RegularHom

section Multifusion

/-- Over a multifusion category the objects are, in the source's sense, module categories: the
action is exact in the variable of `A`. Conversely a finite semisimple module category in that
sense is an object. -/
theorem objects_of_isMultifusion [TensorCat.IsMultifusion k A] :
    (∀ M : SemisimpleModuleCat.{v, u} k A, TensorCat.IsRightModuleCategory k A M.carrier) ∧
      ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalRightAction A C],
        TensorCat.IsRightModuleCategory k A C → TensorCat.IsFiniteAbelian k C →
          TensorCat.IsSemisimple C → ∃ M : SemisimpleModuleCat.{v, u} k A, M.carrier = C := by
  refine ⟨fun M => ?_, fun C _ _ _ _ h _ _ => ?_⟩
  · have := TensorCat.IsFiniteAbelian.toIsLocallyFinite (k := k) (C := M.carrier)
    have hadd (m : M.carrier) : (MonoidalRightAction.actionLeft A m).Additive :=
      ⟨fun {_ _ f g} => IsLinearRightAction.actionHomRight_add (k := k) (A := A) m f g⟩
    have hlin (m : M.carrier) : (MonoidalRightAction.actionLeft A m).Linear k :=
      ⟨fun f r => IsLinearRightAction.actionHomRight_smul r m f⟩
    exact
      { toIsLocallyFinite := inferInstance
        toIsLinearRightAction := inferInstance
        preservesFiniteLimits_actionLeft := fun m => by
          have := hadd m
          have := hlin m
          exact TensorCat.preservesFiniteLimits_of_isSemisimple_of_isLocallyFinite k _
        preservesFiniteColimits_actionLeft := fun m => by
          have := hadd m
          have := hlin m
          exact TensorCat.preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _ }
  · have := h.toIsLinearRightAction
    exact ⟨{ carrier := C }, rfl⟩

/-- Over a multifusion category in characteristic zero every object is equivalent in `Mod(A)`
to the category of left modules over a separable algebra of `A`, with `A` tensoring on the right,
as in Douglas–Reutter's Proposition 1.3.13. -/
theorem exists_equivalence_leftMod {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [MonoidalPreadditive A] [MonoidalLinear k A] [TensorCat.IsMultifusion k A]
    (M : SemisimpleModuleCat.{v, max u v} k A) :
    ∃ (P : Bicategory.SeparableMonad (Bicategory.MonoidalDelooping A))
      (N : SemisimpleModuleCat.{v, max u v} k A),
      N.carrier = Mod A P.algebra.X ∧ Nonempty (Bicategory.Equivalence N M) := by
  obtain ⟨P, e⟩ := Bicategory.SeparableMonad.exists_leftModObj_equivalence k M
  exact ⟨P, _, rfl, e⟩

/-- Over vector spaces the objects are all finite semisimple linear categories, the 1-morphisms all
linear functors and the 2-morphisms all natural transformations: `Mod(Vect)` is the 2-category of
2-vector spaces. -/
theorem mod_fgModuleCat (k : Type w) [Field k] :
    (∀ (C : Type (w + 1)) [Category.{w} C] [Preadditive C] [Linear k C]
      [TensorCat.IsFiniteAbelian k C] [TensorCat.IsSemisimple C],
      ∃ (M : SemisimpleModuleCat.{w, w + 1} k (FGModuleCat.{w} k)) (e : M.carrier ≌ C)
        (_ : e.functor.Additive), e.functor.Linear k) ∧
      ∀ M N : SemisimpleModuleCat.{w, w + 1} k (FGModuleCat.{w} k),
        (∀ (F : M.carrier ⥤ N.carrier) [F.Additive] [F.Linear k], ∃ f : M ⟶ N, f.functor = F) ∧
          ∀ (f g : M ⟶ N) (t : f.functor ⟶ g.functor), ∃! η : f ⟶ g, η.1 = t :=
  ⟨fun C => SemisimpleModuleCat.exists_carrier_eq C, fun _ _ =>
    ⟨fun F => SemisimpleModuleCat.exists_functor_eq F, fun _ _ t =>
      ⟨⟨t, SemisimpleModuleCat.isRightLinear_natTrans t⟩, rfl, fun _ h => Subtype.ext h⟩⟩⟩

end Multifusion

/-- Over the monoidal opposite of a semisimple finite tensor category `C` the objects are the left
module categories over `C` of `TensorCat.SemisimpleModuleCat`, with `m ⊙ᵣ x = x ⊙ₗ m`. -/
theorem exists_equiv_leftModuleCat {k : Type w} [Field k] (C : TensorCat.FinTensorCat.{w, v, u} k)
    [TensorCat.IsSemisimple C.carrier] :
    ∃ e : TensorCat.SemisimpleModuleCat k C ≃ SemisimpleModuleCat.{v, u} k C.mop.carrier,
      ∀ M : TensorCat.SemisimpleModuleCat k C, ∃ E : (e M).carrier ≌ M.carrier,
        ∀ (m : (e M).carrier) (x : C.carrier),
          E.functor.obj (MonoidalRightAction.actionObj (C := C.mop.carrier) m (.mop x)) =
            MonoidalLeftAction.actionObj x (E.functor.obj m) :=
  ⟨TensorCat.SemisimpleModuleCat.equivRight, fun _ => ⟨Equivalence.refl, fun _ _ => rfl⟩⟩

end CategoryTheory.SemisimpleModuleCatSanity
