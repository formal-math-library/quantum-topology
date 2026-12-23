import Canon.AlgebraicGeometry.Prestack.DGScheme
import Canon.AlgebraicGeometry.Prestack.Scheme.Sanity
import Canon.AlgebraicGeometry.Prestack.Stack.Sanity
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.CategoryTheory.Monoidal.Internal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

namespace AlgebraicGeometry.ConnectiveCommAlgebraModel

universe u

open CategoryTheory Limits Opposite
open scoped TensorProduct

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k)

/-- `pt = Spec k` has exactly one point over every `A`.
Catalogue: rt-not-notation-categories-schemes-prestacks. -/
theorem pt_obj_unique (A : M.Alg) : Subsingleton (M.pt.obj A) ∧ Nonempty (M.pt.obj A) :=
  ⟨⟨fun a b => M.isInitial_one.hom_ext a b⟩, ⟨M.isInitial_one.to A⟩⟩

/-- Sanity (non-instance): `Spec ℚ[ε]`, `|ε| = -1`, is not in `Sch^aff` (it is `1`-coconnective,
so eventually coconnective, but not classical).
Catalogue: rt-not-notation-categories-schemes-prestacks. -/
theorem not_exists_schAff_ratDualNumbersDegOne :
    ¬ ∃ S : sqZeroModelRat.SchAff, S.obj = sqZeroModelRat.spec ratDualNumbersDegOne := by
  rintro ⟨⟨S, hS⟩, h⟩
  change S = _ at h
  subst h
  exact not_isCoconnective_zero_ratDualNumbersDegOne hS

/-- Sanity (characterisation): `cl(Spec A) = Spec(τ^{≥0} A)` on classical affines, by the
adjunction `τ^{≥0} ⊣ ι`.
Catalogue: rt-not-underlying-classical-scheme-stack-notation-cl-z. -/
theorem nonempty_classicalTruncation_coyoneda_iso (A : M.Alg) :
    Nonempty (M.classicalRestriction (coyoneda.obj (op A)) ≅ coyoneda.obj (op ((M.τ 0).obj A))) :=
  ⟨NatIso.ofComponents (fun B => ((M.adj 0).homEquiv A B).symm.toIso) fun {B B'} g => by
    ext f
    exact (M.adj 0).homEquiv_naturality_right_symm f g⟩

/-- Sanity (degenerate): `cl pt` is a point over every classical affine.
Catalogue: rt-not-underlying-classical-scheme-stack-notation-cl-z. -/
theorem subsingleton_classicalTruncation_pt (B : M.Coconn 0) :
    Subsingleton ((M.classicalRestriction M.pt).obj B) :=
  ⟨fun a b => M.isInitial_one.hom_ext a b⟩

/-- `Γ(Spec A, O) = H^0(A)`: evaluation at `𝟙 A` is a bijection.
Catalogue: rt-def-ring-regular-functions. -/
theorem regularFunctions_coyoneda_bijective (A : M.Alg) :
    Function.Bijective fun s : M.regularFunctions (coyoneda.obj (op A)) => s.1 A (𝟙 A) := by
  refine ⟨fun s t h => Subtype.ext (funext fun B => funext fun g => ?_), fun r => ?_⟩
  · have hs : s.1 B (𝟙 A ≫ g) = (M.H0.map g).right.hom (s.1 A (𝟙 A)) := s.2 g (𝟙 A)
    have ht : t.1 B (𝟙 A ≫ g) = (M.H0.map g).right.hom (t.1 A (𝟙 A)) := t.2 g (𝟙 A)
    rw [Category.id_comp] at hs ht
    rw [hs, ht]
    exact congrArg _ h
  · refine ⟨⟨fun B g => (M.H0.map g).right.hom r, ?_⟩, ?_⟩
    · intro B B' h g
      simp
    · simp

/-- Sanity (degenerate): the empty prestack has the zero ring of functions.
Catalogue: rt-def-ring-regular-functions. -/
theorem subsingleton_regularFunctions_const_empty :
    Subsingleton (M.regularFunctions ((Functor.const M.Alg).obj PEmpty.{u + 1})) :=
  ⟨fun _ _ => Subtype.ext (funext fun _ => funext fun x => x.elim)⟩

/-- `pt → pt` is the identity. -/
theorem toPt_pt : M.toPt M.pt = 𝟙 M.pt := by
  ext A x
  exact M.isInitial_one.hom_ext _ _

variable {M} {G : M.Alg ⥤ GrpCat.{u}}

/-- The trivial action of `G` on `Y`. -/
def trivialAction (G : M.Alg ⥤ GrpCat.{u}) (Y : M.Alg ⥤ Type u) : M.PrestackAction G Y where
  smul _ _ y := y
  one_smul _ _ := rfl
  mul_smul _ _ _ _ := rfl
  map_smul _ _ _ := rfl

/-- `G` acting on itself by left multiplication (the trivial `G`-torsor). -/
def leftMul (G : M.Alg ⥤ GrpCat.{u}) : M.PrestackAction G (G ⋙ forget GrpCat) where
  smul A g h := @HMul.hMul (G.obj A) (G.obj A) (G.obj A) _ g h
  one_smul _ _ := one_mul _
  mul_smul _ _ _ _ := mul_assoc _ _ _
  map_smul φ g h := map_mul (G.map φ).hom g h

section MonObjBridge

open MonoidalCategory MonObj
open scoped MonoidalLeftAction

/-- A group prestack `G` as a monoid object of `M.Alg ⥤ Type u` (pointwise monoidal
structure `Monoidal.functorCategoryMonoidal`, which is the cartesian one), through
`Mon (C ⥤ D) ≌ C ⥤ Mon D` and `GrpCat ⥤ Grp (Type u) ⥤ Mon (Type u)`. Its carrier is
`G ⋙ forget GrpCat` on objects, definitionally. -/
noncomputable def monOfGrp (G : M.Alg ⥤ GrpCat.{u}) : Mon (M.Alg ⥤ Type u) :=
  (Monoidal.monFunctorCategoryEquivalence M.Alg (Type u)).inverse.obj
    (G ⋙ GrpTypeEquivalenceGrp.inverse ⋙ Grp.forget₂Mon (Type u))

/-- The carrier of `monOfGrp G` at `A` is the group `G(A)`. -/
theorem monOfGrp_X_obj (G : M.Alg ⥤ GrpCat.{u}) (A : M.Alg) :
    (monOfGrp G).X.obj A = (G ⋙ forget GrpCat).obj A := rfl

/-- The monoidal structure on `M.Alg ⥤ Type u` that `ModObj` below uses (self-action
`MonoidalLeftAction.selfLeftAction` of `Monoidal.functorCategoryMonoidal`) is the one underlying
Mathlib's cartesian structure `Functor.cartesianMonoidalCategory`. -/
theorem cartesianMonoidalCategory_toMonoidalCategory_eq :
    (Functor.cartesianMonoidalCategory (J := M.Alg) (C := Type u)).toMonoidalCategory =
      Monoidal.functorCategoryMonoidal := rfl

/-- An action of `G` on `Y` is a module object over the monoid object
`monOfGrp G` in the cartesian monoidal category `M.Alg ⥤ Type u` acting on itself; `smul` is
the component of `γ : (monOfGrp G).X ⊗ Y ⟶ Y` at `(g, y)`.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
noncomputable def prestackActionEquivModObj (G : M.Alg ⥤ GrpCat.{u}) (Y : M.Alg ⥤ Type u) :
    M.PrestackAction G Y ≃ ModObj (monOfGrp G).X Y where
  toFun a :=
    { smul :=
        { app A := TypeCat.ofHom fun p => a.smul A p.1 p.2
          naturality _ _ φ := by
            ext p
            exact (a.map_smul φ p.1 p.2).symm }
      one_smul := by
        ext A ⟨_, y⟩
        exact a.one_smul A y
      mul_smul := by
        ext A ⟨⟨g, h⟩, y⟩
        exact a.mul_smul A g h y }
  invFun m :=
    { smul A g y := (m.smul.app A) (show ((monOfGrp G).X ⊙ₗ Y).obj A from (g, y))
      one_smul A y := by
        have := congr_app m.one_smul A
        exact ConcreteCategory.congr_hom this
          (show (𝟙_ (M.Alg ⥤ Type u) ⊙ₗ Y).obj A from (PUnit.unit, y))
      mul_smul A g h y := by
        have := congr_app m.mul_smul A
        exact ConcreteCategory.congr_hom this
          (show (((monOfGrp G).X ⊗ (monOfGrp G).X) ⊙ₗ Y).obj A from ((g, h), y))
      map_smul {A B} φ g y := by
        have := m.smul.naturality φ
        exact (ConcreteCategory.congr_hom this
          (show ((monOfGrp G).X ⊙ₗ Y).obj A from (g, y))).symm }
  left_inv _ := rfl
  right_inv m := by
    apply ModObj.ext
    ext A ⟨g, y⟩
    rfl

end MonObjBridge

/-- Sanity (degenerate): for the trivial action the orbit prestack is `Y`.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
theorem nonempty_orbits_trivialAction_equiv (Y : M.Alg ⥤ Type u) (A : M.Alg) :
    Nonempty ((trivialAction G Y).orbits.obj A ≃ Y.obj A) :=
  ⟨{ toFun := Quot.lift id fun _ _ ⟨_, h⟩ => h.symm
     invFun := Quot.mk _
     left_inv := Quot.ind fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- Sanity (characterisation): the associated bundle is an fppf stack.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
theorem isStackFor_associatedBundle [Reflective (ObjectProperty.ι (M.IsStackFor M.ppf))]
    {S Y : M.Alg ⥤ Type u} (P : M.PrincipalBundle G S) (aY : M.PrestackAction G Y) :
    M.IsStackFor M.ppf (associatedBundle P aY) :=
  ((reflector (ObjectProperty.ι (M.IsStackFor M.ppf))).obj (P.action.prod aY).orbits).property

/-- Sanity (characterisation): for `K` acting trivially on `Y`, `(F × Y)/K ≃ (F/K) × Y`,
`[(f, y)] ↦ ([f], y)`: the diagonal action moves the `F`-coordinate, so `[(g • f, y)] = [(f, y)]`.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
theorem nonempty_orbits_prod_trivialAction_equiv {F : M.Alg ⥤ Type u}
    (aF : M.PrestackAction G F) (Y : M.Alg ⥤ Type u) (A : M.Alg) :
    Nonempty ((aF.prod (trivialAction G Y)).orbits.obj A ≃ aF.orbits.obj A × Y.obj A) := by
  refine ⟨{ toFun := Quot.lift (fun p : F.obj A × Y.obj A => (Quot.mk _ p.1, p.2))
              fun p p' ⟨g, h⟩ => ?_
            invFun := fun q => Quot.lift (fun f => Quot.mk _ (f, q.2))
              (fun f f' ⟨g, h⟩ => Quot.sound ⟨g, by rw [h]; rfl⟩) q.1
            left_inv := Quot.ind fun _ => rfl
            right_inv := fun ⟨q, y⟩ => ?_ }⟩
  · subst h
    exact Prod.ext (Quot.sound ⟨g, rfl⟩) rfl
  · induction q using Quot.ind
    rfl

/-- Degenerate case: for the trivial action every regular function is invariant.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
theorem invariantFunctions_trivialAction (X : M.Alg ⥤ Type u) :
    invariantFunctions (trivialAction G X) = M.regularFunctions X := by
  ext s
  exact ⟨And.left, fun h => ⟨h, fun _ _ _ => rfl⟩⟩

/-- Characterisation: an invariant function on `G` (left multiplication) is constant on
each `G(A)`: `f(g) = f(1)`.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
theorem invariantFunctions_leftMul_apply {s : ∀ A : M.Alg, (G ⋙ forget GrpCat).obj A →
    (M.H0.obj A).right} (hs : s ∈ invariantFunctions (leftMul G)) (A : M.Alg) (g : G.obj A) :
    s A g = s A (1 : G.obj A) := by
  simpa [leftMul] using hs.2 A g (1 : G.obj A)

/-- Sanity (characterisation): the points `X(A) → Hom(O(X)^G, H^0(A))` of `X → X//G` are
constant on `G(A)`-orbits.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
theorem toGitQuotient_smul {X : M.Alg ⥤ Type u} (a : M.PrestackAction G X) (A : M.Alg)
    (g : G.obj A) (x : X.obj A) : toGitQuotient a A (a.smul A g x) = toGitQuotient a A x :=
  RingHom.ext fun s => s.2.2 A g x

/-- The points of `X → X//G` are natural in `A`:
`(f ↦ f(φ x)) = H^0(φ) ∘ (f ↦ f(x))`.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
theorem toGitQuotient_map {X : M.Alg ⥤ Type u} (a : M.PrestackAction G X) {A B : M.Alg}
    (φ : A ⟶ B) (x : X.obj A) :
    toGitQuotient a B (X.map φ x) = (M.H0.map φ).right.hom.comp (toGitQuotient a A x) :=
  RingHom.ext fun s => s.2.1 φ x

/-- Sanity: `Γ(X/G, O) = O(X)^G` on the orbit prestack `A ↦ X(A)/G(A)`: pulling back
along `X → X/G` identifies regular functions on the orbits with invariant regular functions.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
theorem nonempty_regularFunctions_orbits_ringEquiv {X : M.Alg ⥤ Type u}
    (a : M.PrestackAction G X) : Nonempty (M.regularFunctions a.orbits ≃+* invariantFunctions a) :=
  ⟨{ toFun := fun s => ⟨fun A x => s.1 A (Quot.mk _ x), fun _ _ g x => s.2 g (Quot.mk _ x),
        fun A g x => (congrArg (s.1 A) (Quot.sound ⟨g, rfl⟩)).symm⟩
     invFun := fun t => ⟨fun A => Quot.lift (t.1 A) fun x _ ⟨g, h⟩ => by
          rw [h]
          exact (t.2.2 A g x).symm,
        fun _ _ g q => by
          induction q using Quot.ind
          exact t.2.1 g _⟩
     left_inv := fun s => Subtype.ext (funext fun A => funext fun q => by
        induction q using Quot.ind
        rfl)
     right_inv := fun _ => rfl
     map_mul' := fun _ _ => rfl
     map_add' := fun _ _ => rfl }⟩

/-- Characterisation: `Γ(X//G, O) = O(X)^G`.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
theorem nonempty_gitQuotient_Γ {X : M.Alg ⥤ Type u} (a : M.PrestackAction G X) :
    Nonempty (Γ(gitQuotient a, ⊤) ≅ CommRingCat.of (invariantFunctions a)) :=
  ⟨Scheme.ΓSpecIso _⟩

/-- Sanity (characterisation): the torsor fields of a principal bundle: `g ↦ g • f` is a
bijection from `G(A)` onto the fibre of `π` through `f`.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
theorem PrincipalBundle.bijective_smul {S : M.Alg ⥤ Type u} (P : M.PrincipalBundle G S)
    (A : M.Alg) (f : P.F.obj A) :
    Function.Bijective fun g : G.obj A =>
      (⟨P.action.smul A g f, P.π_smul A g f⟩ : {f' // P.π.app A f' = P.π.app A f}) := by
  refine ⟨fun g h hgh => ?_, fun ⟨f', hf'⟩ => ?_⟩
  · obtain ⟨_, -, hu⟩ := P.existsUnique_smul A f (P.action.smul A h f) (P.π_smul A h f).symm
    exact (hu g (congrArg Subtype.val hgh)).trans (hu h rfl).symm
  · obtain ⟨g, hg, -⟩ := P.existsUnique_smul A f f' hf'.symm
    exact ⟨g, Subtype.ext hg⟩

/-- Over a stack, the total space of a principal bundle is a stack.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
theorem PrincipalBundle.isStackFor {S : M.Alg ⥤ Type u} (P : M.PrincipalBundle G S)
    (hS : M.IsStackFor M.ppf S) : M.IsStackFor M.ppf P.F := by
  intro T ι Si c hc
  have hS' := (Presieve.isSheafFor_arrows_iff _ _).1 (hS T ι Si c hc)
  rw [Presieve.isSheafFor_arrows_iff]
  intro f hf
  have hπ {A B : M.Alg} (g : A ⟶ B) (x : P.F.obj A) :
      P.π.app B (P.F.map g x) = S.map g (P.π.app A x) :=
    ConcreteCategory.congr_hom (P.π.naturality g) x
  obtain ⟨s, hs, hu⟩ := hS' (fun i => P.π.app _ (f i)) fun i j Z a b h =>
    (hπ a.unop (f i)).symm.trans ((congrArg (P.π.app _) (hf i j Z a b h)).trans (hπ b.unop (f j)))
  obtain ⟨t, ⟨-, ht⟩, hu'⟩ := P.existsUnique_glue T.unop s c f hc (fun i => (hs i).symm) hf
  exact ⟨t, ht, fun t' ht' => hu' t' ⟨hu _ fun i =>
    (hπ (c i).unop t').symm.trans (congrArg (P.π.app _) (ht' i)), ht'⟩⟩

/-- Sanity: a principal bundle for the trivial group is its base. Without descent for the
lifts, the points of two points that land in one of them would be another one.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
theorem PrincipalBundle.isIso_π {S : M.Alg ⥤ Type u} (P : M.PrincipalBundle G S)
    (hG : ∀ A, Subsingleton (G.obj A)) : IsIso P.π := by
  have hinj (A : M.Alg) : Function.Injective (P.π.app A) := fun f f' h => by
    obtain ⟨g, hg, -⟩ := P.existsUnique_smul A f f' h
    rw [← hg, Subsingleton.elim g 1, P.action.one_smul]
  have hπ {A B : M.Alg} (g : A ⟶ B) (x : P.F.obj A) :
      P.π.app B (P.F.map g x) = S.map g (P.π.app A x) :=
    ConcreteCategory.congr_hom (P.π.naturality g) x
  refine (NatTrans.isIso_iff_isIso_app _).2 fun A => (isIso_iff_bijective _).2 ⟨hinj A, fun s => ?_⟩
  obtain ⟨ι, Si, c, hc, h⟩ := P.isLocallySurjective A s
  choose f hf using h
  obtain ⟨t, ⟨ht, -⟩, -⟩ := P.existsUnique_glue A s c f hc hf fun i j Z a b h => hinj _ <| by
    have h' : (c i).unop ≫ a.unop = (c j).unop ≫ b.unop := congrArg Quiver.Hom.unop h
    change P.π.app _ (P.F.map a.unop (f i)) = P.π.app _ (P.F.map b.unop (f j))
    rw [hπ, hπ, hf, hf, ← Functor.map_comp_apply, ← Functor.map_comp_apply, h']
  exact ⟨t, ht⟩

/-- Over the graded square-zero algebras over `ℚ` every principal bundle for a trivial group is its
base. -/
theorem PrincipalBundle.exists_model_isIso_π : ∃ M : ConnectiveCommAlgebraModel.{0} ℚ,
    ∀ {G : M.Alg ⥤ GrpCat} {S : M.Alg ⥤ Type} (P : M.PrincipalBundle G S),
      (∀ A, Subsingleton (G.obj A)) → IsIso P.π :=
  ⟨sqZeroModelRat, fun P hG => P.isIso_π hG⟩

/-- `(G × Y)/G ≃ Y`, `[(g, y)] ↦ g⁻¹ • y`, at one `A`. -/
def orbitsProdLeftMulEquiv {Y : M.Alg ⥤ Type u} (a : M.PrestackAction G Y) (A : M.Alg) :
    ((leftMul G).prod a).orbits.obj A ≃ Y.obj A where
  toFun := Quot.lift (fun p : G.obj A × Y.obj A => a.smul A p.1⁻¹ p.2)
    fun (p p' : G.obj A × Y.obj A) (hp : ∃ h : G.obj A, p' = (h * p.1, a.smul A h p.2)) => by
      obtain ⟨h, rfl⟩ := hp
      show a.smul A p.1⁻¹ p.2 = a.smul A (h * p.1)⁻¹ (a.smul A h p.2)
      rw [← a.mul_smul, mul_inv_rev, inv_mul_cancel_right]
  invFun y := Quot.mk _ ((1 : G.obj A), y)
  left_inv := Quot.ind fun p : G.obj A × Y.obj A => Quot.sound ⟨p.1,
    show p = (p.1 * 1, a.smul A p.1 (a.smul A p.1⁻¹ p.2)) by
      rw [← a.mul_smul, mul_inv_cancel, a.one_smul, mul_one]⟩
  right_inv y := show a.smul A (1 : G.obj A)⁻¹ y = y by rw [inv_one, a.one_smul]

/-- `(G × Y)/G ≅ Y` as prestacks (`G ×^G Y = Y` before sheafification). -/
def orbitsProdLeftMulIso {Y : M.Alg ⥤ Type u} (a : M.PrestackAction G Y) :
    ((leftMul G).prod a).orbits ≅ Y :=
  NatIso.ofComponents (fun A => (orbitsProdLeftMulEquiv a A).toIso) fun {A B} φ => by
    ext q
    induction q using Quot.ind with
    | mk p =>
      show a.smul B ((G.map φ).hom p.1)⁻¹ (Y.map φ p.2) = Y.map φ (a.smul A p.1⁻¹ p.2)
      rw [a.map_smul, map_inv]

/-- `G/G ≅ pt` before sheafification (one orbit over every `A`). -/
def orbitsLeftMulIso : (leftMul G).orbits ≅ M.pt :=
  NatIso.ofComponents (fun A => Equiv.toIso
    { toFun := fun _ => M.isInitial_one.to A
      invFun := fun _ => Quot.mk _ (1 : G.obj A)
      left_inv := Quot.ind fun g => Quot.sound ⟨g, (mul_one g).symm⟩
      right_inv := fun _ => M.isInitial_one.hom_ext _ _ }) fun _ => by
    ext
    exact M.isInitial_one.hom_ext _ _

/-- Characterisation: the projection `Y ×^K F_K → S` restricts along the sheafification
unit to `[(f, y)] ↦ π(f)`.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
theorem unit_comp_associatedBundle_proj [Reflective (ObjectProperty.ι (M.IsStackFor M.ppf))]
    {S Y : M.Alg ⥤ Type u} (P : M.PrincipalBundle G S) (aY : M.PrestackAction G Y)
    (hS : M.IsStackFor M.ppf S) :
    (reflectorAdjunction (ObjectProperty.ι (M.IsStackFor M.ppf))).unit.app _ ≫
      associatedBundle.proj P aY hS = P.orbitsProj aY := by
  have := (reflectorAdjunction (ObjectProperty.ι (M.IsStackFor M.ppf))).homEquiv_unit _ _
    (((reflectorAdjunction (ObjectProperty.ι (M.IsStackFor M.ppf))).homEquiv _ ⟨S, hS⟩).symm
      (P.orbitsProj aY))
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-- On `H⁰`, `X → X//G` is `H⁰(X//G) ≅ O(X)^G ⊂ H⁰(A)`.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
theorem H0_map_gitQuotientIncl {A₀ : M.Coconn 0}
    (a : M.PrestackAction G (coyoneda.obj (M.spec ((M.ι 0).obj A₀)))) :
    letI := M.isEquivalence_H0_coconn_zero
    M.H0.map (gitQuotientIncl a) =
      ((M.ι 0 ⋙ M.H0).asEquivalence.counitIso.app (affineInvariantsAlg a)).hom ≫
        affineInvariantsι a :=
  letI := M.isEquivalence_H0_coconn_zero
  (M.ι 0 ⋙ M.H0).map_preimage _

/-- Sanity: `O(X//G) = O(X)^G`: `X → X//G` induces an injection
`H⁰(X//G) → H⁰(X) = O(X)` whose image is the invariants.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
theorem H0_map_gitQuotientIncl_injective_range {A₀ : M.Coconn 0}
    (a : M.PrestackAction G (coyoneda.obj (M.spec ((M.ι 0).obj A₀)))) :
    Function.Injective (M.H0.map (gitQuotientIncl a)).right.hom ∧
      Set.range (M.H0.map (gitQuotientIncl a)).right.hom = affineInvariants a := by
  have := M.isEquivalence_H0_coconn_zero
  let e := (M.ι 0 ⋙ M.H0).asEquivalence.counitIso.app (affineInvariantsAlg a)
  have h : (M.H0.map (gitQuotientIncl a)).right.hom =
      (affineInvariants a).subtype.comp e.hom.right.hom := by
    rw [H0_map_gitQuotientIncl]
    rfl
  have he : Function.Bijective e.hom.right.hom :=
    (ConcreteCategory.bijective_of_isIso ((Under.forget _).map e.hom))
  rw [h]
  refine ⟨Subtype.val_injective.comp he.1, ?_⟩
  ext r
  refine ⟨fun ⟨y, hy⟩ => hy ▸ (e.hom.right.hom y).2, fun hr => ?_⟩
  obtain ⟨y, hy⟩ := he.2 ⟨r, hr⟩
  exact ⟨y, congrArg Subtype.val hy⟩

/-- For graded square-zero algebras `O(X)^G → O(X)` is constant on orbits, so the
map `X/G → X//G` of `orbitsToGitQuotientAffine` exists for every action on a classical affine.
Catalogue: rt-not-notation-stack-theoretic-quotient-versus-git-quotient. -/
theorem sqZero_gitQuotientIncl_comp_smul {G : (sqZero k).Alg ⥤ GrpCat.{u}}
    {A₀ : (sqZero k).Coconn 0}
    (a : (sqZero k).PrestackAction G (coyoneda.obj ((sqZero k).spec (((sqZero k).ι 0).obj A₀))))
    (B : (sqZero k).Alg) (g : G.obj B) (x : ((sqZero k).ι 0).obj A₀ ⟶ B) :
    gitQuotientIncl a ≫ a.smul B g x = gitQuotientIncl a ≫ x := by
  refine SqZero.hom_ext (Under.UnderMorphism.ext (CommRingCat.hom_ext (RingHom.ext fun r => ?_)))
    fun j => AddMonoidHom.ext fun m => ?_
  · have hmem : ((sqZero k).H0.map (gitQuotientIncl a)).right.hom r ∈ affineInvariants a := by
      have := (H0_map_gitQuotientIncl_injective_range a).2
      rw [← SetLike.mem_coe, ← this]
      exact ⟨r, rfl⟩
    exact hmem B g x
  · have : Subsingleton (SqZero.Obj.M (((sqZero k).ι 0).obj (gitQuotientAlg a)) j) :=
      (gitQuotientAlg a).2 j (Nat.zero_le j)
    rw [Subsingleton.elim m 0, map_zero, map_zero]

/-- `G ×^G Y = Y` before sheafification: `(G × Y)/G ≃ Y`, `[(g, y)] ↦ g⁻¹ • y`.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
theorem nonempty_orbits_prod_leftMul_equiv {Y : M.Alg ⥤ Type u} (a : M.PrestackAction G Y)
    (A : M.Alg) : Nonempty (((leftMul G).prod a).orbits.obj A ≃ Y.obj A) :=
  ⟨orbitsProdLeftMulEquiv a A⟩

end AlgebraicGeometry.ConnectiveCommAlgebraModel

namespace AlgebraicGeometry.DGSchemeSanity

universe u

open CategoryTheory Limits Opposite ConnectiveCommAlgebraModel Polynomial
open scoped TensorProduct

variable {k : Type u} [Field k]

/-- An element of `T ⊗ T`, for a finite product `T` of algebras, vanishes if its components
do. -/
theorem tensor_pi_eq_zero {R : Type u} [CommRing R] {ι : Type u} [Finite ι] (S : ι → Type u)
    [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] (z : (∀ i, S i) ⊗[R] (∀ i, S i))
    (h : ∀ i j, TensorProduct.map (LinearMap.proj (R := R) (φ := S) i)
      (LinearMap.proj (R := R) (φ := S) j) z = 0) : z = 0 := by
  classical
  cases nonempty_fintype ι
  have e : (LinearMap.id : (∀ i, S i) →ₗ[R] ∀ i, S i) =
      ∑ i, (LinearMap.single R S i).comp (LinearMap.proj (R := R) (φ := S) i) := by
    ext x i
    simp [Finset.sum_apply]
  have key : z = TensorProduct.mapBilinear (.id R) (∀ i, S i) (∀ i, S i) (∀ i, S i) (∀ i, S i)
      LinearMap.id LinearMap.id z := by
    rw [TensorProduct.mapBilinear_apply, TensorProduct.map_id, LinearMap.id_apply]
  rw [key]
  conv_lhs => rw [e]
  simp only [map_sum, LinearMap.sum_apply, TensorProduct.mapBilinear_apply, TensorProduct.map_comp,
    LinearMap.comp_apply, h, map_zero, Finset.sum_const_zero]

/-- Descent of elements along a finite family of flat maps that covers the spectrum. -/
theorem existsUnique_algebraMap_eq {R : Type u} [CommRing R] {ι : Type u} [Finite ι]
    (S : ι → Type u) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] [∀ i, Module.Flat R (S i)]
    (hs : ∀ p : PrimeSpectrum R, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (S i))))
    (x : ∀ i, S i) (hx : ∀ i j, x i ⊗ₜ[R] (1 : S j) = 1 ⊗ₜ[R] x j) :
    ∃! r : R, ∀ i, algebraMap R (S i) r = x i := by
  classical
  cases nonempty_fintype ι
  have : Module.Flat R (∀ i, S i) :=
    Module.Flat.of_linearEquiv (DFinsupp.linearEquivFunOnFintype (R := R) (M := S)).symm
  have : Module.FaithfullyFlat R (∀ i, S i) := by
    refine Module.FaithfullyFlat.of_comap_surjective fun p => ?_
    obtain ⟨i, q, rfl⟩ := hs p
    exact ⟨PrimeSpectrum.comap (Pi.evalRingHom S i) q, rfl⟩
  have h0 : Algebra.TensorProduct.includeLeftSubRight R (∀ i, S i) x = 0 :=
    tensor_pi_eq_zero S _ fun i j => by
      rw [Algebra.TensorProduct.includeLeftSubRight_apply, map_sub, TensorProduct.map_tmul,
        TensorProduct.map_tmul]
      exact sub_eq_zero.2 (hx i j)
  obtain ⟨r, hr⟩ := (Algebra.IsEffective.of_faithfullyFlat R (∀ i, S i) x).1 h0
  refine ⟨r, fun i => congrFun hr i, fun r' hr' => ?_⟩
  exact FaithfulSMul.algebraMap_injective R (∀ i, S i) ((funext hr').trans hr.symm)

/-- Functions on the classical truncation glue along ppf coverings. -/
theorem existsUnique_H0_map_eq (M : ConnectiveCommAlgebraModel k) {S : M.AffineScheme} {ι : Type u}
    {Si : ι → M.AffineScheme} {c : ∀ i, Si i ⟶ S} (hc : M.IsCovering M.ppf c)
    (x : ∀ i, (M.H0.obj (Si i).unop).right)
    (hx : ∀ i j (B : M.Alg) (a : (Si i).unop ⟶ B) (b : (Si j).unop ⟶ B),
      (c i).unop ≫ a = (c j).unop ≫ b →
        (M.H0.map a).right.hom (x i) = (M.H0.map b).right.hom (x j)) :
    ∃! r : (M.H0.obj S.unop).right, ∀ i, (M.H0.map (c i).unop).right.hom r = x i := by
  let _ (i : ι) : Algebra (M.H0.obj S.unop).right (M.H0.obj (Si i).unop).right :=
    (M.H0.map (c i).unop).right.hom.toAlgebra
  have := hc.1
  have (i : ι) : Module.Flat (M.H0.obj S.unop).right (M.H0.obj (Si i).unop).right :=
    (hc.2.1 i).1.1
  refine existsUnique_algebraMap_eq (fun i => (M.H0.obj (Si i).unop).right) (fun p => hc.2.2 p) x
    fun i j => ?_
  have := M.isEquivalence_H0_coconn_zero
  let T := (M.H0.obj (Si i).unop).right ⊗[(M.H0.obj S.unop).right] (M.H0.obj (Si j).unop).right
  let u : (M.H0.obj (Si i).unop).right ⟶ CommRingCat.of T :=
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let v : (M.H0.obj (Si j).unop).right ⟶ CommRingCat.of T :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := (M.H0.obj S.unop).right)
      (A := (M.H0.obj (Si i).unop).right)).toRingHom
  have huv : (M.H0.map (c i).unop).right ≫ u = (M.H0.map (c j).unop).right ≫ v := by
    ext r
    exact (Algebra.TensorProduct.algebraMap_apply r).symm.trans
      ((Algebra.TensorProduct.includeRight (R := (M.H0.obj S.unop).right)
        (A := (M.H0.obj (Si i).unop).right)).commutes r).symm
  let C : Under (CommRingCat.of k) :=
    Under.mk ((M.H0.obj S.unop).hom ≫ (M.H0.map (c i).unop).right ≫ u)
  let u' : M.H0.obj (Si i).unop ⟶ C := Under.homMk u (by
    simp only [C, Under.mk_hom, ← Category.assoc, Under.w])
  let v' : M.H0.obj (Si j).unop ⟶ C := Under.homMk v (by
    simp only [C, Under.mk_hom, huv, ← Category.assoc, Under.w])
  let B := (M.ι 0 ⋙ M.H0).objPreimage C
  let eB := (M.ι 0 ⋙ M.H0).objObjPreimageIso C
  obtain ⟨a, ha⟩ := (M.bijective_H0_map_ι_zero (Si i).unop B).2 (u' ≫ eB.inv)
  obtain ⟨b, hb⟩ := (M.bijective_H0_map_ι_zero (Si j).unop B).2 (v' ≫ eB.inv)
  have hab : (c i).unop ≫ a = (c j).unop ≫ b := by
    refine (M.bijective_H0_map_ι_zero S.unop B).1 ?_
    simp only [Functor.map_comp, ha, hb, ← Category.assoc]
    congr 1
    ext1
    exact huv
  have h := hx i j _ a b hab
  have ha' : M.H0.map a ≫ eB.hom = u' := by
    rw [show M.H0.map a = u' ≫ eB.inv from ha, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hb' : M.H0.map b ≫ eB.hom = v' := by
    rw [show M.H0.map b = v' ≫ eB.inv from hb, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h1 := congrArg eB.hom.right.hom h
  have h2 : u'.right.hom (x i) = v'.right.hom (x j) := by
    rw [← ha', ← hb']
    exact h1
  exact h2

/-- The multiplicative group `𝔾_m`, `A ↦ H⁰(A)ˣ`, as a group prestack. -/
noncomputable def gm (M : ConnectiveCommAlgebraModel k) : M.Alg ⥤ GrpCat.{u} where
  obj A := GrpCat.of (M.H0.obj A).rightˣ
  map f := GrpCat.ofHom (Units.map (M.H0.map f).right.hom.toMonoidHom)
  map_id _ := by
    ext
    simp
  map_comp _ _ := by
    ext
    simp

/-- `𝔾_m` is a stack for the fppf topology. -/
theorem isStackFor_gm (M : ConnectiveCommAlgebraModel k) :
    M.IsStackFor M.ppf (gm M ⋙ forget GrpCat) := by
  intro S ι Si c hc
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  let y (i : ι) : (M.H0.obj (Si i).unop).rightˣ := x i
  have hy (i j : ι) (B : M.Alg) (a : (Si i).unop ⟶ B) (b : (Si j).unop ⟶ B)
      (h : (c i).unop ≫ a = (c j).unop ≫ b) :
      Units.map (M.H0.map a).right.hom.toMonoidHom (y i) =
        Units.map (M.H0.map b).right.hom.toMonoidHom (y j) :=
    hx i j (op B) a.op b.op (Quiver.Hom.unop_inj h)
  obtain ⟨r, hr, hu⟩ := existsUnique_H0_map_eq M hc (fun i => (y i : (M.H0.obj (Si i).unop).right))
    fun i j B a b h => congrArg Units.val (hy i j B a b h)
  obtain ⟨r', hr', -⟩ := existsUnique_H0_map_eq M hc
    (fun i => ((y i)⁻¹ : (M.H0.obj (Si i).unop).rightˣ))
    fun i j B a b h => congrArg Units.val
      (((map_inv _ (y i)).trans (congrArg _ (hy i j B a b h))).trans (map_inv _ (y j)).symm)
  have h1 : r * r' = 1 := (existsUnique_H0_map_eq M hc (fun _ => 1) fun i j B a b _ =>
    (map_one _).trans (map_one _).symm).unique
      (fun i => by rw [map_mul, hr, hr', Units.mul_inv]) fun i => map_one _
  refine ⟨Units.mkOfMulEqOne r r' h1, fun i => Units.ext (hr i), fun t ht => Units.ext (hu _ ?_)⟩
  exact fun i => congrArg (Units.val (α := (M.H0.obj (Si i).unop).right)) (ht i)

/-- The lifts of a point along a map of stacks satisfy descent. -/
theorem existsUnique_glue_of_isStackFor {M : ConnectiveCommAlgebraModel k} {F S : M.Alg ⥤ Type u}
    (π : F ⟶ S) (hF : M.IsStackFor M.ppf F) (hS : M.IsStackFor M.ppf S) (A : M.Alg) (s : S.obj A)
    {ι : Type u} {Si : ι → M.AffineScheme} (c : ∀ i, Si i ⟶ M.spec A)
    (f : ∀ i, F.obj (Si i).unop) (hc : M.IsCovering M.ppf c)
    (hf : ∀ i, π.app _ (f i) = S.map (c i).unop s)
    (h : Presieve.Arrows.Compatible (unopUnop M.Alg ⋙ F) c f) :
    ∃! f' : F.obj A, π.app A f' = s ∧ ∀ i, F.map (c i).unop f' = f i := by
  obtain ⟨t, ht, hu⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 (hF _ ι Si c hc) f h
  refine ⟨t, ⟨?_, ht⟩, fun t' ht' => hu t' ht'.2⟩
  have hsep := ((Presieve.isSheafFor_arrows_iff _ _).1 (hS _ ι Si c hc)
    (fun i => S.map (c i).unop s) fun i j Z a b h => by
      have h' : (c i).unop ≫ a.unop = (c j).unop ≫ b.unop := congrArg Quiver.Hom.unop h
      change S.map a.unop (S.map (c i).unop s) = S.map b.unop (S.map (c j).unop s)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, h'])
  refine hsep.unique (fun i => ?_) fun i => rfl
  have hi : F.map (c i).unop t = f i := ht i
  rw [← hf, ← hi]
  exact (ConcreteCategory.congr_hom (π.naturality (c i).unop) t).symm

/-- `𝔾_m` acting on itself by left multiplication, for graded square-zero `ℚ`-algebras: the trivial
`𝔾_m`-torsor (Frenkel–Gaitsgory §0.10: `K` acting on the trivial torsor `F_K = K`). -/
noncomputable def gmLeftMul :
    sqZeroModelRat.PrestackAction (gm sqZeroModelRat) (gm sqZeroModelRat ⋙ forget GrpCat) :=
  leftMul (gm sqZeroModelRat)

/-- The identity of an affine scheme is a ppf covering (one member, itself). -/
theorem isCovering_ppf_id {M : ConnectiveCommAlgebraModel k} (S : M.AffineScheme) :
    M.IsCovering M.ppf (fun _ : PUnit.{u + 1} => 𝟙 S) := by
  have e : (M.H0.map (𝟙 S).unop).right = 𝟙 _ := by
    simp only [unop_id, CategoryTheory.Functor.map_id, Under.id_right]
  refine ⟨inferInstance, fun _ => ⟨M.isFlatHom_id _, ?_⟩, fun x => ⟨PUnit.unit, ?_⟩⟩
  · rw [e, Spec.map_id]
    infer_instance
  · rw [e, Spec.map_id]
    exact ⟨x, rfl⟩

/-- The trivial `G`-torsor `G → pt`, `G` acting on itself by left multiplication, for a
stack `G`. -/
def trivialTorsor {M : ConnectiveCommAlgebraModel k} (G : M.Alg ⥤ GrpCat.{u})
    (hG : M.IsStackFor M.ppf (G ⋙ forget GrpCat)) : M.PrincipalBundle G M.pt where
  F := G ⋙ forget GrpCat
  π := M.toPt _
  action := leftMul G
  π_smul _ _ _ := rfl
  existsUnique_smul A f f' _ := by
    refine ⟨@HMul.hMul (G.obj A) (G.obj A) (G.obj A) _ f' f⁻¹, ?_, fun g hg => ?_⟩
    · exact inv_mul_cancel_right (G := G.obj A) f' f
    · exact eq_mul_inv_of_mul_eq (G := G.obj A) hg
  isLocallySurjective A s := ⟨PUnit, fun _ => M.spec A, fun _ => 𝟙 _, isCovering_ppf_id _,
    fun _ => ⟨(1 : G.obj A), M.isInitial_one.hom_ext _ _⟩⟩
  existsUnique_glue A s _ _ c f hc _ h := by
    obtain ⟨t, ht, hu⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 (hG _ _ _ c hc) f h
    exact ⟨t, ⟨M.isInitial_one.hom_ext _ _, ht⟩, fun t' ht' => hu t' ht'.2⟩

/-- Sanity (degenerate): the trivial `𝔾_m`-torsor over `pt`.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
theorem nonempty_principalBundle_gm (M : ConnectiveCommAlgebraModel k) :
    Nonempty (M.PrincipalBundle (gm M) M.pt) :=
  ⟨trivialTorsor (gm M) (isStackFor_gm M)⟩

/-- `G ×^G Y = Y`: the bundle associated to the trivial torsor `G → pt` is the
fppf sheafification of `Y`, naturally in `A`.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
theorem nonempty_associatedBundle_trivialTorsor_iso {M : ConnectiveCommAlgebraModel k}
    {G : M.Alg ⥤ GrpCat.{u}} [Reflective (ObjectProperty.ι (M.IsStackFor M.ppf))]
    (hG : M.IsStackFor M.ppf (G ⋙ forget GrpCat)) {Y : M.Alg ⥤ Type u}
    (aY : M.PrestackAction G Y) :
    Nonempty (associatedBundle (trivialTorsor G hG) aY ≅ M.fppfSheafify.obj Y) :=
  ⟨M.fppfSheafify.mapIso (orbitsProdLeftMulIso aY)⟩

/-- Sanity (degenerate): the projection of a bundle associated to the trivial torsor over `pt` is
the structure map to `pt`.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
theorem associatedBundle_proj_trivialTorsor {M : ConnectiveCommAlgebraModel k}
    {G : M.Alg ⥤ GrpCat.{u}} [Reflective (ObjectProperty.ι (M.IsStackFor M.ppf))]
    (hG : M.IsStackFor M.ppf (G ⋙ forget GrpCat)) {Y : M.Alg ⥤ Type u}
    (aY : M.PrestackAction G Y) (hS : M.IsStackFor M.ppf M.pt) :
    associatedBundle.proj (trivialTorsor G hG) aY hS = M.toPt _ := by
  ext A x
  exact M.isInitial_one.hom_ext _ _

/-- Over `ℚ`, no principal `𝔾_m`-bundle over `pt` has total space `pt`: over
`A = ℚ` the fibre is one point, fixed by both `1` and `-1` in `𝔾_m(ℚ) = ℚˣ`, against the uniqueness
in `existsUnique_smul`.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
theorem principalBundle_gm_pt_F_ne_pt (M : ConnectiveCommAlgebraModel ℚ) :
    ∀ P : M.PrincipalBundle (gm M) M.pt, P.F ≠ M.pt := by
  intro P h
  have e : P.F.obj M.one = M.pt.obj M.one := congrArg (fun F => F.obj M.one) h
  have hs : Subsingleton (P.F.obj M.one) := e ▸ ⟨fun a b => M.isInitial_one.hom_ext a b⟩
  let f : P.F.obj M.one := cast e.symm (M.isInitial_one.to M.one)
  obtain ⟨_, -, hu⟩ := P.existsUnique_smul M.one f f rfl
  let m : (gm M).obj M.one := (-1 : (M.H0.obj M.one).rightˣ)
  have h1 := (hu 1 (Subsingleton.elim _ _)).trans (hu m (Subsingleton.elim _ _)).symm
  have h2 : (1 : (M.H0.obj M.one).right) = -1 :=
    congrArg (fun g : (M.H0.obj M.one).rightˣ => (g : (M.H0.obj M.one).right)) h1
  have := M.isIso_H0_one
  have h3 : (1 : ℚ) = -1 := by
    simpa using congrArg (inv (M.H0.obj M.one).hom).hom h2
  norm_num at h3

/-- `μ₂ ⊂ 𝔾_m`, `A ↦ {t ∈ H⁰(A)ˣ | t² = 1}`. -/
noncomputable def muTwo (M : ConnectiveCommAlgebraModel k) : M.Alg ⥤ GrpCat.{u} where
  obj A := GrpCat.of (rootsOfUnity 2 (M.H0.obj A).right)
  map f := GrpCat.ofHom (restrictRootsOfUnity (M.H0.map f).right.hom 2)
  map_id _ := by
    ext
    simp
  map_comp _ _ := by
    ext
    simp

/-- An `A`-point of `𝔾_m` as a unit of `H⁰(A)`. -/
abbrev unitOf {M : ConnectiveCommAlgebraModel k} {A : M.Alg} (t : (gm M).obj A) :
    (M.H0.obj A).rightˣ := t

/-- An `A`-point of `μ₂` as a root of unity of `H⁰(A)`. -/
abbrev rootOf {M : ConnectiveCommAlgebraModel k} {A : M.Alg} (g : (muTwo M).obj A) :
    rootsOfUnity 2 (M.H0.obj A).right := g

/-- The squaring map `𝔾_m → 𝔾_m`, `t ↦ t²`. -/
noncomputable def gmSquare (M : ConnectiveCommAlgebraModel k) :
    gm M ⋙ forget GrpCat ⟶ gm M ⋙ forget GrpCat where
  app A := TypeCat.ofHom fun t : (gm M).obj A => (unitOf t ^ 2 : (M.H0.obj A).rightˣ)
  naturality _ _ f := by
    ext t
    exact (map_pow (Units.map (M.H0.map f).right.hom.toMonoidHom) (unitOf t) 2).symm

/-- `μ₂` acting on `𝔾_m` by multiplication. -/
noncomputable def muTwoMul (M : ConnectiveCommAlgebraModel k) :
    M.PrestackAction (muTwo M) (gm M ⋙ forget GrpCat) where
  smul A g t := show (M.H0.obj A).rightˣ from (rootOf g : (M.H0.obj A).rightˣ) * unitOf t
  one_smul A t := one_mul (M := (M.H0.obj A).rightˣ) t
  mul_smul A _ _ t := mul_assoc (G := (M.H0.obj A).rightˣ) _ _ t
  map_smul f _ _ := map_mul (Units.map (M.H0.map f).right.hom.toMonoidHom) _ _

/-- The base change of a graded square-zero algebra along a map out of its part of degree
zero. -/
noncomputable def baseChange (A : SqZero.Obj k) {S : CommRingCat.{u}} (f : A.R.right ⟶ S) :
    SqZero.Obj k :=
  letI := f.hom.toAlgebra
  ⟨Under.mk (A.R.hom ≫ f), fun j => ModuleCat.of S (S ⊗[A.R.right] A.M j)⟩

/-- The map from a graded square-zero algebra to its base change. -/
noncomputable def toBaseChange (A : SqZero.Obj k) {S : CommRingCat.{u}} (f : A.R.right ⟶ S) :
    A ⟶ baseChange A f :=
  letI := f.hom.toAlgebra
  ⟨Under.homMk f rfl, fun j => (TensorProduct.mk A.R.right S (A.M j) 1).toAddMonoidHom,
    fun j r m => by
      change (1 : S) ⊗ₜ[A.R.right] (r • m) = (f.hom r * 1) ⊗ₜ[A.R.right] m
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
      rfl⟩

/-- The base change along a flat map is flat. -/
theorem isFlatHom_toBaseChange (A : SqZero.Obj k) {S : CommRingCat.{u}} (f : A.R.right ⟶ S)
    (hf : f.hom.Flat) : (sqZero k).IsFlatHom (A := A) (toBaseChange A f) := by
  let _ : Algebra A.R.right (baseChange A f).R.right := f.hom.toAlgebra
  have h (i : ℕ) (z : (baseChange A f).R.right ⊗[A.R.right] A.M i) :
      baseChangeMap (N' := (baseChange A f).M i) ((toBaseChange A f).g i)
        ((toBaseChange A f).g_smul i) z = z := by
    induction z using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul s m =>
      exact congrArg (fun x : (baseChange A f).R.right => x ⊗ₜ[A.R.right] m) (mul_one s)
    | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)
  exact ⟨hf, fun i => ⟨fun x y hxy => (h i x).symm.trans (hxy.trans (h i y)), fun y => ⟨y, h i y⟩⟩⟩

/-- `R[y]/(y² − s)`, the ring of square roots of a unit `s` of `R`. -/
noncomputable abbrev kummerRing {R : Type u} [CommRing R] (s : Rˣ) : Type u :=
  AdjoinRoot (X ^ 2 - C (s : R))

/-- `A → A[y]/(y² − s)`, dual to the double cover `Spec A[√s] → Spec A`. -/
noncomputable def kummerMap (A : SqZero.Obj k) (s : A.R.rightˣ) :
    A ⟶ baseChange A (S := CommRingCat.of (kummerRing s))
      (CommRingCat.ofHom (algebraMap A.R.right (kummerRing s))) :=
  toBaseChange A _

/-- `√s² = s` in `R[y]/(y² − s)`. -/
theorem kummer_root_sq {R : Type u} [CommRing R] (s : Rˣ) :
    AdjoinRoot.root (X ^ 2 - C (s : R)) ^ 2 = AdjoinRoot.of (X ^ 2 - C (s : R)) (s : R) := by
  have := AdjoinRoot.eval₂_root (X ^ 2 - C (s : R))
  rwa [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at this

/-- `Spec A[y]/(y² − s) → Spec A` is a ppf covering: free of rank `2` (so flat and
surjective on spectra) and of finite presentation. -/
theorem isCovering_ppf_kummerMap (A : SqZero.Obj k) (s : A.R.rightˣ) :
    (sqZero k).IsCovering (S := (sqZero k).spec A) (sqZero k).ppf
      (fun _ : PUnit.{u + 1} => Quiver.Hom.op (kummerMap A s)) := by
  let b := (AdjoinRoot.powerBasis' (monic_X_pow_sub_C (s : A.R.right) two_ne_zero)).basis
  have : Module.Free A.R.right (kummerRing s) := Module.Free.of_basis b
  refine ⟨inferInstance, fun _ => ⟨isFlatHom_toBaseChange A _ ?_, ?_⟩, fun x => ⟨PUnit.unit, ?_⟩⟩
  · rw [CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    infer_instance
  · change LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom
      (algebraMap A.R.right (kummerRing s))))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation), CommRingCat.hom_ofHom,
      RingHom.finitePresentation_algebraMap]
    infer_instance
  · have : Nontrivial A.R.right := PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨x⟩
    have : Nonempty (Fin (AdjoinRoot.powerBasis'
        (monic_X_pow_sub_C (s : A.R.right) two_ne_zero)).dim) :=
      ⟨⟨0, show 0 < (X ^ 2 - C (s : A.R.right)).natDegree by
        rw [natDegree_X_pow_sub_C]; norm_num⟩⟩
    have : Nontrivial (kummerRing s) := b.repr.toEquiv.nontrivial
    have hs : Function.Surjective
        (PrimeSpectrum.comap (algebraMap A.R.right (kummerRing s))) :=
      PrimeSpectrum.comap_surjective_of_faithfullyFlat
    obtain ⟨y, hy⟩ := hs x
    exact ⟨y, hy⟩

/-- The root `√s` of `y² − s`, a unit of `R[y]/(y² − s)`. -/
noncomputable def kummerRoot {R : Type u} [CommRing R] (s : Rˣ) : (kummerRing s)ˣ :=
  Units.mkOfMulEqOne (AdjoinRoot.root _) (AdjoinRoot.root _ * AdjoinRoot.of _ ((s⁻¹ : Rˣ) : R)) (by
    rw [← mul_assoc, ← sq, kummer_root_sq, ← map_mul, Units.mul_inv, map_one])

/-- The Kummer `μ₂`-torsor `𝔾_m → 𝔾_m`, `t ↦ t²`, for graded square-zero algebras: `μ₂` acts on
the total space by multiplication, and a unit `s` has a square root on the ppf (double) cover
`Spec A[y]/(y² − s) → Spec A`, not on `Spec A` itself. -/
noncomputable def kummerTorsor (k : Type u) [Field k] :
    (sqZero k).PrincipalBundle (muTwo (sqZero k)) (gm (sqZero k) ⋙ forget GrpCat) where
  F := gm (sqZero k) ⋙ forget GrpCat
  π := gmSquare (sqZero k)
  action := muTwoMul (sqZero k)
  π_smul A g t := by
    change ((rootOf g : ((sqZero k).H0.obj A).rightˣ) * unitOf t) ^ 2 = unitOf t ^ 2
    rw [mul_pow, (mem_rootsOfUnity 2 _).1 g.2, one_mul]
  existsUnique_smul A t t' h := by
    have h' : unitOf t ^ 2 = unitOf t' ^ 2 := h
    refine ⟨⟨unitOf t' * (unitOf t)⁻¹, ?_⟩, ?_, ?_⟩
    · rw [mem_rootsOfUnity, mul_pow, inv_pow, ← h', mul_inv_cancel]
    · change unitOf t' * (unitOf t)⁻¹ * unitOf t = unitOf t'
      exact inv_mul_cancel_right _ _
    · intro g hg
      have hg' : (rootOf g : ((sqZero k).H0.obj A).rightˣ) * unitOf t = unitOf t' := hg
      exact Subtype.ext (eq_mul_inv_of_mul_eq hg')
  isLocallySurjective A s := ⟨PUnit, fun _ => _, fun _ => (kummerMap A (unitOf s)).op,
    isCovering_ppf_kummerMap A (unitOf s),
    fun _ => ⟨kummerRoot (unitOf s), Units.ext (kummer_root_sq (unitOf s))⟩⟩
  existsUnique_glue A s _ _ c f := existsUnique_glue_of_isStackFor (gmSquare (sqZero k))
    (isStackFor_gm _) (isStackFor_gm _) A s c f

/-- For graded square-zero algebras the Kummer `μ₂`-torsor is a principal bundle
over `𝔾_m`.
Catalogue: rt-not-notation-fiber-products-versus-associated-bundles. -/
theorem nonempty_principalBundle_kummer :
    Nonempty ((sqZero k).PrincipalBundle (muTwo (sqZero k)) (gm (sqZero k) ⋙ forget GrpCat)) :=
  ⟨kummerTorsor k⟩

end AlgebraicGeometry.DGSchemeSanity
