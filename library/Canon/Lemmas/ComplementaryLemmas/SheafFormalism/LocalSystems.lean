import Canon.AlgebraicGeometry.IndCoh.DerivedFiberProduct
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Sites.Grothendieck
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Module

/-!
# Local systems of rational vector spaces on small categories

They form a sheaf formalism with inverse and direct images. Families of vector spaces indexed by the
two characters of the group `{1, -1}` are the representations of this group, through the universal
line bundle on the product of the two spaces.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace ComplementaryLemmas.LocalSystems


/-- Local systems: the spaces are small categories, `D(X)` is the category of functors from `X` to
rational vector spaces with the tensor product of values, and inverse images are compositions. -/
noncomputable abbrev localSystemModel : SheafFormalism.{0, 1, 0, 1} Cat.{0, 0} where
  D X := X ⥤ ModuleCat.{0} ℚ
  pull f := (Functor.whiskeringLeft _ _ _).obj f.toFunctor
  braidedPull f := { braided := fun _ _ ↦ by ext; simp; rfl }
  push f := f.toFunctor.ran
  adj f := f.toFunctor.ranAdjunction _
  pullId _ := Iso.refl _
  pullComp w := eqToIso (by subst w; rfl)
  isMonoidal_pullId _ := ⟨rfl, fun _ _ ↦ by ext; simp⟩
  isMonoidal_pullComp w := by subst w; exact ⟨rfl, fun _ _ ↦ by ext; simp⟩
  pullComp_id_comp _ _ := by simp
  pullComp_comp_id _ _ := by simp
  pullComp_assoc w₁ w₂ w₃ w₄ A := by subst w₁ w₂ w₃; simp

/-- The topology on small categories in which a sieve covers `X` when it contains all points of
`X`. -/
def pointTopology : GrothendieckTopology Cat.{0, 0} where
  sieves X := {S | ∀ x : X, S (Functor.toCatHom ((Functor.const (Discrete PUnit)).obj x) :
    Cat.of (Discrete PUnit) ⟶ X)}
  top_mem' _ _ := trivial
  pullback_stable' X Y S f hS y := by
    have h : (Functor.toCatHom ((Functor.const (Discrete PUnit)).obj y) :
        Cat.of (Discrete PUnit) ⟶ Y) ≫ f =
          Functor.toCatHom ((Functor.const (Discrete PUnit)).obj (f.toFunctor.obj y)) :=
      Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact f.toFunctor.map_id y)
    exact (congrArg (fun g ↦ S g) h).mpr (hS (f.toFunctor.obj y))
  transitive' X S hS R hR x := by
    have := hR (hS x) ⟨⟨⟩⟩
    exact this

section Pushforward

variable {J : Type}


/-- A map in the second factor, over an object of the first. -/
def vert (j : J) {B : Type} [Category.{0} B] {y y' : B} (f : y ⟶ y') :
    ((⟨j⟩ : Discrete J), y) ⟶ (⟨j⟩, y') :=
  (𝟙 _, f)

/-- Identities in the second factor. -/
@[simp]
lemma vert_id (j : J) {B : Type} [Category.{0} B] (y : B) : vert j (𝟙 y) = 𝟙 _ :=
  rfl

/-- Compositions in the second factor. -/
@[simp]
lemma vert_comp (j : J) {B : Type} [Category.{0} B] {y y' y'' : B} (f : y ⟶ y') (g : y' ⟶ y'') :
    vert j (f ≫ g) = vert j f ≫ vert j g := by
  simp [vert]

variable (J) [Fintype J] [DecidableEq J] (B : Type) [Category.{0} B]

/-- The direct image along a projection with finite discrete fibres: the product over the fibre. -/
@[simps]
noncomputable def fibreProduct : (Discrete J × B ⥤ ModuleCat.{0} ℚ) ⥤ (B ⥤ ModuleCat.{0} ℚ) where
  obj N :=
    { obj y := ModuleCat.of ℚ (∀ j : J, N.obj (⟨j⟩, y))
      map {y y'} f := ModuleCat.ofHom (LinearMap.pi fun j =>
        (N.map (vert j f)).hom ∘ₗ LinearMap.proj j)
      map_id y := by
        refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => ?_)
        simp
      map_comp {y y' y''} f g := by
        refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => ?_)
        rw [ModuleCat.hom_comp]
        simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
          ModuleCat.hom_ofHom]
        rw [vert_comp, Functor.map_comp]
        rfl }
  map {N N'} φ :=
    { app y := ModuleCat.ofHom (LinearMap.pi fun j => (φ.app (⟨j⟩, y)).hom ∘ₗ LinearMap.proj j)
      naturality {y y'} f := by
        refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => ?_)
        simp }

/-- The inverse image along the second projection. -/
abbrev pullSnd : (B ⥤ ModuleCat.{0} ℚ) ⥤ (Discrete J × B ⥤ ModuleCat.{0} ℚ) :=
  (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.snd (Discrete J) B)

/-- The inverse image along a projection with finite discrete fibres is left adjoint to the direct
image. -/
noncomputable def pullAdjFibreProduct : pullSnd J B ⊣ fibreProduct J B :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app M :=
            { app y := ModuleCat.ofHom (LinearMap.pi fun _ => LinearMap.id)
              naturality {y y'} f := by
                refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => ?_)
                rfl }
          naturality {M M'} φ := by
            ext y v
            rfl }
      counit :=
        { app N :=
            { app x := ModuleCat.ofHom (LinearMap.proj x.1.as)
              naturality := by
                rintro ⟨⟨a⟩, y⟩ ⟨⟨a'⟩, y'⟩ ⟨e, f⟩
                obtain rfl : a = a' := Discrete.eq_of_hom e
                obtain rfl : e = 𝟙 _ := Subsingleton.elim _ _
                refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
                rfl }
          naturality {N N'} φ := by
            ext x v
            rfl }
      left_triangle := by
        ext M x v
        rfl
      right_triangle := by
        ext N y v
        rfl }

/-- The inverse image along a projection with finite discrete fibres is right adjoint to the direct
image. -/
noncomputable def fibreProductAdjPull : fibreProduct J B ⊣ pullSnd J B :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app N :=
            { app x := ModuleCat.ofHom (LinearMap.single ℚ (fun j => N.obj (⟨j⟩, x.2)) x.1.as)
              naturality := by
                rintro ⟨⟨a⟩, y⟩ ⟨⟨a'⟩, y'⟩ ⟨e, f⟩
                obtain rfl : a = a' := Discrete.eq_of_hom e
                obtain rfl : e = 𝟙 _ := Subsingleton.elim _ _
                refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => ?_)
                change Pi.single (M := fun j => N.obj (⟨j⟩, y')) a ((N.map (vert a f)).hom v) j =
                  (N.map (vert j f)).hom (Pi.single (M := fun j => N.obj (⟨j⟩, y)) a v j)
                exact (Pi.apply_single (fun j w => (N.map (vert j f)).hom w)
                  (fun j => map_zero _) a v j).symm }
          naturality {N N'} φ := by
            ext x v
            funext j
            change Pi.single (M := fun j => N'.obj (⟨j⟩, x.2)) x.1.as ((φ.app x).hom v) j =
              (φ.app (⟨j⟩, x.2)).hom (Pi.single (M := fun j => N.obj (⟨j⟩, x.2)) x.1.as v j)
            exact (Pi.apply_single (fun j w => (φ.app (⟨j⟩, x.2)).hom w)
              (fun j => map_zero _) x.1.as v j).symm }
      counit :=
        { app M :=
            { app y := (ConcreteCategory.ofHom (∑ j : J, LinearMap.proj j) :
                ModuleCat.of ℚ (J → M.obj y) ⟶ M.obj y)
              naturality {y y'} f := by
                refine ModuleCat.hom_ext (LinearMap.ext fun (v : J → M.obj y) => ?_)
                change (∑ j : J, LinearMap.proj j : (J → M.obj y') →ₗ[ℚ] M.obj y')
                    (fun j => (M.map f).hom (v j)) =
                  (M.map f).hom ((∑ j : J, LinearMap.proj j : (J → M.obj y) →ₗ[ℚ] M.obj y) v)
                rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
                rfl }
          naturality {M M'} φ := by
            refine NatTrans.ext (funext fun y =>
              ModuleCat.hom_ext (LinearMap.ext fun (v : J → M.obj y) => ?_))
            change (∑ j : J, LinearMap.proj j : (J → M'.obj y) →ₗ[ℚ] M'.obj y)
                (fun j => (φ.app y).hom (v j)) =
              (φ.app y).hom ((∑ j : J, LinearMap.proj j : (J → M.obj y) →ₗ[ℚ] M.obj y) v)
            rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
            rfl }
      left_triangle := by
        ext N y v
        change (∑ j : J, LinearMap.proj j :
            (J → (∀ i : J, N.obj (⟨i⟩, y))) →ₗ[ℚ] (∀ i : J, N.obj (⟨i⟩, y)))
          (fun j => Pi.single (M := fun i => N.obj (⟨i⟩, y)) j (v j)) = v
        rw [LinearMap.sum_apply]
        exact Finset.univ_sum_single v
      right_triangle := by
        refine NatTrans.ext (funext fun M => NatTrans.ext (funext fun x =>
          ModuleCat.hom_ext (LinearMap.ext fun (v : M.obj x.2) => ?_)))
        change (∑ j : J, LinearMap.proj j : (J → M.obj x.2) →ₗ[ℚ] M.obj x.2)
          (Pi.single (M := fun _ => M.obj x.2) x.1.as v) = v
        rw [LinearMap.sum_apply]
        simp }

/-- The direct image along a projection with finite discrete fibres is the product over the
fibre. -/
noncomputable def pushSndIso :
    localSystemModel.push (snd (Cat.of (Discrete J)) (Cat.of B)) ≅ fibreProduct J B :=
  (localSystemModel.adj (snd (Cat.of (Discrete J)) (Cat.of B))).rightAdjointUniq
    (pullAdjFibreProduct J B)

/-- The direct image along a projection with finite discrete fibres preserves filtered colimits. -/
lemma continuous_pushSnd :
    PreservesFilteredColimits (localSystemModel.push (snd (Cat.of (Discrete J)) (Cat.of B))) := by
  have : (localSystemModel.push (snd (Cat.of (Discrete J)) (Cat.of B))).IsLeftAdjoint :=
    ⟨_, ⟨(fibreProductAdjPull J B).ofNatIsoLeft (pushSndIso J B).symm⟩⟩
  infer_instance

end Pushforward

section TwoPoints

/-- The vector space `ℚ` at one of two points. -/
noncomputable def skyscraper (b : Bool) : Discrete Bool ⥤ ModuleCat.{0} ℚ :=
  Discrete.functor fun c ↦ ModuleCat.of ℚ (PLift (c = b) → ℚ)

/-- Vector spaces on two points are not equivalent to vector spaces on one point: between nonzero
vector spaces there are nonzero maps. -/
theorem not_isEquivalence (E : (Discrete Bool ⥤ ModuleCat.{0} ℚ) ⥤
    (Discrete PUnit.{1} ⥤ ModuleCat.{0} ℚ)) : ¬ E.IsEquivalence := by
  intro hE
  have hV (b : Bool) : Nontrivial ((E.obj (skyscraper b)).obj ⟨⟨⟩⟩) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h₁ : E.map (𝟙 (skyscraper b)) = E.map 0 :=
      NatTrans.ext (funext fun ⟨⟨⟩⟩ ↦
        ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _))
    have h₂ := congr((($(E.map_injective h₁)).app ⟨b⟩).hom
      (show PLift (b = b) → ℚ from fun _ ↦ 1))
    exact one_ne_zero (α := ℚ) (congrFun h₂ ⟨rfl⟩)
  obtain ⟨v, hv⟩ := exists_ne (0 : (E.obj (skyscraper true)).obj ⟨⟨⟩⟩)
  obtain ⟨w, hw⟩ := exists_ne (0 : (E.obj (skyscraper false)).obj ⟨⟨⟩⟩)
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℚ v).1 hv)
  let g : E.obj (skyscraper true) ⟶ E.obj (skyscraper false) :=
    Discrete.natTrans fun ⟨⟨⟩⟩ ↦ ModuleCat.ofHom (φ.smulRight w)
  obtain ⟨f, hf⟩ := E.map_surjective g
  obtain ⟨f', hf'⟩ := E.map_surjective (0 : E.obj (skyscraper true) ⟶ E.obj (skyscraper false))
  have h : f = f' := NatTrans.ext (funext fun ⟨c⟩ ↦ ModuleCat.hom_ext (LinearMap.ext fun u ↦ by
    cases c
    · have : u = 0 := funext fun (h : PLift (false = true)) ↦ absurd h.down Bool.false_ne_true
      rw [this, map_zero, map_zero]
    · exact funext fun (h : PLift (true = false)) ↦ absurd h.down.symm Bool.false_ne_true))
  have h₁ := congr((($(hf.symm.trans ((congrArg E.map h).trans hf'))).app ⟨⟨⟩⟩).hom v)
  exact smul_ne_zero hφ hw h₁

end TwoPoints

section Cartier

/-- The two characters of the group `{1, -1}`. -/
def chi : Bool → ℤˣ → ℚ
  | false, _ => 1
  | true, u => ((u : ℤ) : ℚ)

/-- Characters at the unit. -/
@[simp]
lemma chi_one (a : Bool) : chi a 1 = 1 := by
  cases a <;> simp [chi]

/-- Characters are multiplicative. -/
lemma chi_mul (a : Bool) (u v : ℤˣ) : chi a (u * v) = chi a u * chi a v := by
  cases a <;> simp [chi]

/-- The values of the characters have square one. -/
@[simp]
lemma chi_mul_self (a : Bool) (u : ℤˣ) : chi a u * chi a u = 1 := by
  rw [← chi_mul, Int.units_mul_self, chi_one]

/-- The discrete space of the two characters. -/
abbrev Y₁ : Cat.{0, 0} := Cat.of (Discrete Bool)

/-- The classifying space of the group `{1, -1}`. -/
abbrev Y₂ : Cat.{0, 0} := Cat.of (SingleObj ℤˣ)

/-- The universal line bundle: at a character `a` the group `{1, -1}` acts through `a`. -/
noncomputable def dualityKernel : Discrete Bool × SingleObj ℤˣ ⥤ ModuleCat.{0} ℚ where
  obj _ := ModuleCat.of ℚ ℚ
  map {x _} g := ModuleCat.ofHom (chi x.1.as g.2 • LinearMap.id)
  map_id x := by
    refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
    change chi x.1.as 1 • r = r
    simp
  map_comp := by
    rintro ⟨⟨a⟩, x⟩ ⟨⟨b⟩, y⟩ ⟨⟨c⟩, z⟩ ⟨e, g⟩ ⟨e', h⟩
    obtain rfl : a = b := Discrete.eq_of_hom e
    obtain rfl : a = c := Discrete.eq_of_hom e'
    refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
    change chi a ((show ℤˣ from h) * (show ℤˣ from g)) • r =
      chi a (show ℤˣ from h) • chi a (show ℤˣ from g) • r
    rw [chi_mul, mul_smul]

/-- The universal line bundle is its own inverse. -/
noncomputable def dualityKernelSquare :
    (show localSystemModel.D (Y₁ ⊗ Y₂) from dualityKernel) ⊗ dualityKernel ≅
      𝟙_ (localSystemModel.D (Y₁ ⊗ Y₂)) :=
  NatIso.ofComponents (fun _ => λ_ (𝟙_ (ModuleCat.{0} ℚ))) fun {x _} g => by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun (r s : ℚ) => ?_)
    change (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom.hom
        ((chi x.1.as g.2 • r) ⊗ₜ[ℚ] (chi x.1.as g.2 • s : ℚ)) =
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom.hom (r ⊗ₜ[ℚ] (s : ℚ))
    rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
    simp only [smul_eq_mul]
    rw [mul_mul_mul_comm]
    exact (congrArg (· * (r * s)) (chi_mul_self _ _)).trans (one_mul _)

/-- A local system with one-dimensional values is trivial on every point. -/
theorem exists_cover_of_iso {X : Cat.{0, 0}} (L : X ⥤ ModuleCat.{0} ℚ)
    (e : ∀ x, L.obj x ≅ ModuleCat.of ℚ ℚ) : ∃ S ∈ pointTopology X, ∀ ⦃U : Cat.{0, 0}⦄ (f : U ⟶ X),
      S f → Nonempty ((localSystemModel.pull f).obj L ≅ 𝟙_ (localSystemModel.D U)) := by
  refine ⟨.ofArrows (fun _ : X ↦ Cat.of (Discrete PUnit)) fun x ↦
    Functor.toCatHom ((Functor.const (Discrete PUnit)).obj x), fun x ↦ Sieve.ofArrows_mk _ _ x, ?_⟩
  rintro U f ⟨_, g, _, ⟨x⟩, rfl⟩
  exact ⟨NatIso.ofComponents (fun _ ↦ e x) fun u ↦ by
    change L.map (𝟙 x) ≫ (e x).hom = (e x).hom ≫ 𝟙 _
    rw [L.map_id, Category.id_comp, Category.comp_id]⟩

/-- A family of vector spaces indexed by the characters gives a representation of the group
`{1, -1}`. -/
noncomputable def gradedToRep :
    (Discrete Bool ⥤ ModuleCat.{0} ℚ) ⥤ (SingleObj ℤˣ ⥤ ModuleCat.{0} ℚ) where
  obj M :=
    { obj _ := ModuleCat.of ℚ (∀ b : Bool, M.obj ⟨b⟩)
      map u := ModuleCat.ofHom (LinearMap.pi fun b => chi b u • LinearMap.proj b)
      map_id _ := by
        refine ModuleCat.hom_ext (LinearMap.ext fun (v : ∀ b : Bool, M.obj ⟨b⟩) =>
          funext fun b => ?_)
        change chi b 1 • v b = v b
        simp
      map_comp u w := by
        refine ModuleCat.hom_ext (LinearMap.ext fun (v : ∀ b : Bool, M.obj ⟨b⟩) =>
          funext fun b => ?_)
        change chi b ((show ℤˣ from w) * (show ℤˣ from u)) • v b =
          chi b (show ℤˣ from w) • chi b (show ℤˣ from u) • v b
        rw [chi_mul, mul_smul] }
  map {M N} φ :=
    { app _ := ModuleCat.ofHom (LinearMap.pi fun b => (φ.app ⟨b⟩).hom ∘ₗ LinearMap.proj b)
      naturality _ _ u := by
        refine ModuleCat.hom_ext (LinearMap.ext fun (v : ∀ b : Bool, M.obj ⟨b⟩) =>
          funext fun b => ?_)
        change (φ.app ⟨b⟩).hom (chi b u • v b) = chi b u • (φ.app ⟨b⟩).hom (v b)
        exact map_smul _ _ _ }

/-- A scalar in the first factor of a tensor product. -/
lemma lid_map_smul (X : Type) [AddCommGroup X] [Module ℚ X] (c : ℚ) (t : TensorProduct ℚ ℚ X) :
    TensorProduct.lid ℚ X (TensorProduct.map (c • LinearMap.id) LinearMap.id t) =
      c • TensorProduct.lid ℚ X t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => simp [mul_smul]
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]

/-- A linear map in the second factor of a tensor product. -/
lemma lid_lTensor {X X' : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup X'] [Module ℚ X']
    (f : X →ₗ[ℚ] X') (t : TensorProduct ℚ ℚ X) :
    TensorProduct.lid ℚ X' (LinearMap.lTensor ℚ f t) = f (TensorProduct.lid ℚ X t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The Fourier–Mukai functor of the universal line bundle, with the direct image given by
products. -/
noncomputable abbrev fmExplicit :
    (Discrete Bool ⥤ ModuleCat.{0} ℚ) ⥤ (SingleObj ℤˣ ⥤ ModuleCat.{0} ℚ) :=
  (localSystemModel.pull (fst Y₁ Y₂) ⋙
    (curriedTensor (localSystemModel.D (Y₁ ⊗ Y₂))).obj dualityKernel) ⋙
      fibreProduct Bool (SingleObj ℤˣ)

/-- A functor on a discrete category sends endomorphisms to identities. -/
lemma map_discrete_self (M : Discrete Bool ⥤ ModuleCat.{0} ℚ) (b : Bool)
    (f : (⟨b⟩ : Discrete Bool) ⟶ ⟨b⟩) : M.map f = 𝟙 _ := by
  rw [Subsingleton.elim f (𝟙 _), M.map_id]

/-- The Fourier–Mukai functor of the universal line bundle sends a family of vector spaces to its
sum, on which the group acts by the characters. -/
noncomputable def fmExplicitIso : fmExplicit ≅ gradedToRep :=
  NatIso.ofComponents (fun (M : Discrete Bool ⥤ ModuleCat.{0} ℚ) => NatIso.ofComponents
    (fun (_ : SingleObj ℤˣ) =>
      (LinearEquiv.piCongrRight fun b : Bool => TensorProduct.lid ℚ (M.obj ⟨b⟩)).toModuleIso)
    (fun {_ _ : SingleObj ℤˣ} u => by
      refine ModuleCat.hom_ext (LinearMap.ext
        fun (v : ∀ b : Bool, TensorProduct ℚ ℚ (M.obj ⟨b⟩)) => funext fun b => ?_)
      change TensorProduct.lid ℚ (M.obj ⟨b⟩) ((dualityKernel.map (vert b u) ⊗ₘ
          M.map ((CartesianMonoidalCategory.fst Y₁ Y₂).toFunctor.map (vert b u))).hom (v b)) =
        chi b u • TensorProduct.lid ℚ (M.obj ⟨b⟩) (v b)
      erw [map_discrete_self]
      exact lid_map_smul (M.obj ⟨b⟩) (chi b u) (v b)))
    (fun {M M'} φ => by
      refine NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext
        fun (v : ∀ b : Bool, TensorProduct ℚ ℚ (M.obj ⟨b⟩)) => funext fun b => ?_))
      change TensorProduct.lid ℚ (M'.obj ⟨b⟩) (LinearMap.lTensor ℚ (φ.app ⟨b⟩).hom (v b)) =
        (φ.app ⟨b⟩).hom (TensorProduct.lid ℚ (M.obj ⟨b⟩) (v b))
      exact lid_lTensor _ _)

/-- Two characters differ at `-1`. -/
lemma chi_neg_one_sub_ne {b c : Bool} (h : b ≠ c) : chi b (-1) - chi c (-1) ≠ 0 := by
  cases b <;> cases c <;> simp_all [chi]
  norm_num

/-- A map of families is determined by the map of representations. -/
instance : gradedToRep.Faithful where
  map_injective {M N} φ ψ h := by
    refine NatTrans.ext (funext fun ⟨b⟩ => ModuleCat.hom_ext (LinearMap.ext fun m => ?_))
    have := congr((($h).app (SingleObj.star ℤˣ)).hom
      (Pi.single (M := fun c : Bool => M.obj ⟨c⟩) b m) b)
    change (φ.app ⟨b⟩).hom (Pi.single (M := fun c : Bool => M.obj ⟨c⟩) b m b) =
      (ψ.app ⟨b⟩).hom (Pi.single (M := fun c : Bool => M.obj ⟨c⟩) b m b) at this
    simpa using this

/-- An equivariant map has no component from one character to another. -/
lemma apply_single_of_comm {X Y : Bool → Type} [∀ b, AddCommGroup (X b)] [∀ b, Module ℚ (X b)]
    [∀ b, AddCommGroup (Y b)] [∀ b, Module ℚ (Y b)] (f : (∀ b, X b) →ₗ[ℚ] (∀ b, Y b))
    (hf : ∀ v, f (fun c => chi c (-1) • v c) = fun c => chi c (-1) • f v c)
    {b c : Bool} (h : b ≠ c) (m : X b) : f (Pi.single b m) c = 0 := by
  have key := congr_fun (hf (Pi.single b m)) c
  have hs : (fun c' => chi c' (-1) • Pi.single (M := X) b m c') =
      chi b (-1) • Pi.single (M := X) b m := by
    funext c'
    by_cases hc : c' = b
    · subst hc
      simp
    · simp [Pi.single_eq_of_ne hc]
  rw [hs, map_smul, Pi.smul_apply, ← sub_eq_zero, ← sub_smul] at key
  exact (smul_eq_zero.mp key).resolve_left (chi_neg_one_sub_ne h)

/-- An equivariant map is given by its components. -/
lemma apply_single_self_of_comm {X Y : Bool → Type} [∀ b, AddCommGroup (X b)]
    [∀ b, Module ℚ (X b)] [∀ b, AddCommGroup (Y b)] [∀ b, Module ℚ (Y b)]
    (f : (∀ b, X b) →ₗ[ℚ] (∀ b, Y b))
    (hf : ∀ v, f (fun c => chi c (-1) • v c) = fun c => chi c (-1) • f v c)
    (v : ∀ b, X b) (c : Bool) : f (Pi.single c (v c)) c = f v c := by
  conv_rhs => rw [← Finset.univ_sum_single v, map_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single c]
  · intro b _ hb
    exact apply_single_of_comm f hf hb _
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- A map of representations is equivariant for `-1`. -/
lemma gradedToRep_comm {M N : Discrete Bool ⥤ ModuleCat.{0} ℚ}
    (ψ : gradedToRep.obj M ⟶ gradedToRep.obj N) (v : ∀ b : Bool, M.obj ⟨b⟩) :
    (show (∀ b : Bool, M.obj ⟨b⟩) →ₗ[ℚ] (∀ b : Bool, N.obj ⟨b⟩) from
      (ψ.app (SingleObj.star ℤˣ)).hom) (fun c => chi c (-1) • v c) =
    fun c => chi c (-1) • (show (∀ b : Bool, M.obj ⟨b⟩) →ₗ[ℚ] (∀ b : Bool, N.obj ⟨b⟩) from
      (ψ.app (SingleObj.star ℤˣ)).hom) v c :=
  congr(($(ψ.naturality (show SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ from (-1 : ℤˣ)))).hom v)

/-- A map of representations comes from a map of families. -/
instance : gradedToRep.Full where
  map_surjective {M N} ψ := by
    refine ⟨Discrete.natTrans fun ⟨b⟩ => ModuleCat.ofHom (LinearMap.proj b ∘ₗ
      (ψ.app (SingleObj.star ℤˣ)).hom ∘ₗ LinearMap.single ℚ (fun c : Bool => M.obj ⟨c⟩) b), ?_⟩
    refine NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext
      fun (v : ∀ c : Bool, M.obj ⟨c⟩) => funext fun c => ?_))
    exact apply_single_self_of_comm _ (gradedToRep_comm ψ) v c

section EssSurj

variable (R : SingleObj ℤˣ ⥤ ModuleCat.{0} ℚ)

/-- The action of `-1`. -/
noncomputable def sigma : R.obj (SingleObj.star ℤˣ) →ₗ[ℚ] R.obj (SingleObj.star ℤˣ) :=
  (R.map (show SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ from (-1 : ℤˣ))).hom

/-- The action of `-1` has square one. -/
lemma sigma_sigma (w : R.obj (SingleObj.star ℤˣ)) : sigma R (sigma R w) = w := by
  have h : (show SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ from (-1 : ℤˣ)) ≫
      (show SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ from (-1 : ℤˣ)) = 𝟙 _ := by
    rw [SingleObj.comp_as_mul, SingleObj.id_as_one]
    exact Int.units_mul_self _
  have h2 := congr((R.map $h).hom w)
  rw [R.map_comp, R.map_id] at h2
  exact h2

/-- The part of a representation on which the group acts by a character. -/
noncomputable def eigen (b : Bool) : Submodule ℚ (R.obj (SingleObj.star ℤˣ)) :=
  LinearMap.ker (sigma R - chi b (-1) • LinearMap.id)

/-- The elements on which `-1` acts by a character. -/
lemma mem_eigen {b : Bool} {w : R.obj (SingleObj.star ℤˣ)} :
    w ∈ eigen R b ↔ sigma R w = chi b (-1) • w := by
  simp [eigen, sub_eq_zero]

/-- The parts of a representation, as a family. -/
noncomputable def eigenGraded : Discrete Bool ⥤ ModuleCat.{0} ℚ :=
  Discrete.functor fun b => ModuleCat.of ℚ (eigen R b)

/-- The projection to a part. -/
lemma half_mem_eigen (b : Bool) (w : R.obj (SingleObj.star ℤˣ)) :
    (1 / 2 : ℚ) • (w + chi b (-1) • sigma R w) ∈ eigen R b := by
  rw [mem_eigen]
  have hc := chi_mul_self b (-1)
  simp only [map_smul, map_add, sigma_sigma, smul_add, smul_smul]
  rw [show chi b (-1) * (1 / 2 * chi b (-1)) = 1 / 2 by rw [mul_left_comm, hc, mul_one],
    add_comm, mul_comm (1 / 2 : ℚ)]

/-- A representation is the sum of its parts. -/
noncomputable def eigenEquiv : (∀ b : Bool, eigen R b) ≃ₗ[ℚ] R.obj (SingleObj.star ℤˣ) :=
  LinearEquiv.ofLinearMap (∑ b : Bool, (eigen R b).subtype ∘ₗ LinearMap.proj b)
    (LinearMap.pi fun b => LinearMap.codRestrict (eigen R b)
      ((1 / 2 : ℚ) • (LinearMap.id + chi b (-1) • sigma R)) (half_mem_eigen R b))
    (by
      refine LinearMap.ext fun w => ?_
      simp only [LinearMap.comp_apply, Fintype.sum_bool,
        LinearMap.proj_apply, LinearMap.pi_apply, Submodule.subtype_apply,
        LinearMap.codRestrict_apply, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.id_apply]
      simp only [chi, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      module)
    (by
      refine LinearMap.ext fun v => funext fun b => Subtype.ext ?_
      have ht := (mem_eigen R).mp (v true).2
      have hf := (mem_eigen R).mp (v false).2
      simp only [chi, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at ht hf
      simp only [LinearMap.comp_apply, Fintype.sum_bool,
        LinearMap.proj_apply, LinearMap.pi_apply, Submodule.subtype_apply,
        LinearMap.codRestrict_apply, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.id_apply, map_add, Submodule.coe_add, ht, hf]
      cases b <;> simp only [chi, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] <;>
        module)

/-- A representation comes from the family of its parts. -/
noncomputable def gradedToRepEigenIso : gradedToRep.obj (eigenGraded R) ≅ R :=
  NatIso.ofComponents (fun _ => (eigenEquiv R).toModuleIso) fun {x y} u => by
    refine ModuleCat.hom_ext (LinearMap.ext fun (v : ∀ b : Bool, eigen R b) => ?_)
    change ∑ b : Bool, ((chi b u • v b : eigen R b) : R.obj (SingleObj.star ℤˣ)) =
      (R.map u).hom (∑ b : Bool, (v b : R.obj (SingleObj.star ℤˣ)))
    obtain hu | hu := Int.units_eq_one_or (show ℤˣ from u)
    · have : u = 𝟙 _ := hu.trans (SingleObj.id_as_one ℤˣ _).symm
      subst this
      rw [R.map_id]
      simp [SingleObj.id_as_one]
    · have : u = (show SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ from (-1 : ℤˣ)) := hu
      subst this
      change _ = sigma R _
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [(mem_eigen R).mp (v b).2]
      rfl

end EssSurj

/-- Every representation comes from a family. -/
instance : gradedToRep.EssSurj where
  mem_essImage R := ⟨eigenGraded R, ⟨gradedToRepEigenIso R⟩⟩

/-- Families of vector spaces indexed by the characters are the representations of `{1, -1}`. -/
instance : gradedToRep.IsEquivalence where

end Cartier

end ComplementaryLemmas.LocalSystems
