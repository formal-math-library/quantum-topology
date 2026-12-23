import Canon.AlgebraicGeometry.Group.Torsor
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.FieldTheory.IsSepClosed

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite MonObj

noncomputable section

/-- A right `G`-torsor (principal homogeneous space): a nonempty right `G`-set `X` on which `G`
acts simply transitively, i.e. for all `x, y` there is a unique `g` with `x g = y`.
Original citation: Poonen, Rational Points on Varieties, Definition 5.12.1.
See more: Freed, Differential geometry (lecture notes), Definition 1.4; Stacks Project, Tag 03AH.
Original citation: Milne, Lectures on Étale Cohomology, §11.
See more: Wikipedia, Principal homogeneous space; Freed, Differential geometry (lecture notes),
Definition 7.32.
See more: Frenkel, Langlands correspondence for loop groups, p. 91, prose.
Catalogue: nt-def-torsor-principal-homogeneous-space. -/
def MulAction.IsRightTorsor (G X : Type*) [Group G] [MulAction Gᵐᵒᵖ X] : Prop :=
  Nonempty X ∧ ∀ x y : X, ∃! g : G, MulOpposite.op g • x = y

namespace CategoryTheory

variable {C : Type*} [Category C] [CartesianMonoidalCategory C]

/-- The trivial torsor: a monoid object `M` with its right action on itself, `(x, g) ↦ x g`.
Original citation: Poonen, Rational Points on Varieties, §5.12.2.
See more: Calmès, Fasel, Groupes classiques, arXiv:1401.1992, Exemple 2.2.2.3; Freed, Differential
geometry (lecture notes), Definition 1.4; Edixhoven, van der Geer, Moonen, Abelian Varieties,
(11.35).
Catalogue: nt-con-trivial-torsor. -/
@[instance_reducible]
def RightActObj.regular (M : C) [MonObj M] : RightActObj M M where
  act := μ
  act_one x := by rw [← Hom.mul_def, _root_.mul_one]
  act_mul x g h := by simp only [← Hom.mul_def, _root_.mul_assoc]

variable {G T : C} [GrpObj G]

/-- The left action of the inverse torsor `T⁻¹`: `g · t = t g⁻¹`, from a right `G`-action.
Original citation: Poonen, Rational Points on Varieties, §5.12.5.1.
See more: Gille, Introduction to reductive group schemes over rings, §15.2; Stacks Project, Tag 0497.
Catalogue: nt-con-inverse-torsor-2. -/
@[instance_reducible]
def RightActObj.toModObjInv [RightActObj G T] : ModObj G T where
  smul := lift (snd G T) (fst G T)⁻¹ ≫ RightActObj.act
  one_smul := by
    change η ▷ T ≫ lift (snd G T) (fst G T)⁻¹ ≫ RightActObj.act = (λ_ T).hom
    rw [comp_lift_assoc, whiskerRight_snd, GrpObj.comp_inv, whiskerRight_fst,
      toUnit_unique (fst _ _) (toUnit _), ← Hom.one_def, inv_one, RightActObj.act_one,
      leftUnitor_hom]
  mul_smul := by
    change μ ▷ T ≫ lift (snd G T) (fst G T)⁻¹ ≫ RightActObj.act =
      (α_ G G T).hom ≫ G ◁ (lift (snd G T) (fst G T)⁻¹ ≫ RightActObj.act) ≫
        lift (snd G T) (fst G T)⁻¹ ≫ RightActObj.act
    simp only [comp_lift_assoc, whiskerRight_snd, whiskerLeft_snd, GrpObj.comp_inv,
      whiskerRight_fst, whiskerLeft_fst, MonObj.mul_eq_mul, MonObj.comp_mul, mul_inv_rev,
      RightActObj.act_mul, associator_hom_fst, associator_hom_snd_fst, associator_hom_snd_snd]

/-- The right action of the inverse torsor `T⁻¹`: `t · g = g⁻¹ t`, from a left `G`-action.
Original citation: Poonen, Rational Points on Varieties, §5.12.5.1.
See more: Gille, Introduction to reductive group schemes over rings, §15.2; Stacks Project, Tag 0497.
Catalogue: nt-con-inverse-torsor-2. -/
@[instance_reducible]
def ModObj.toRightActObjInv [ModObj G T] : RightActObj G T where
  act := lift (snd T G)⁻¹ (fst T G) ≫ γ[G, T]
  act_one x := by
    rw [comp_lift_assoc, GrpObj.comp_inv, lift_snd, lift_fst, inv_one, ← Hom.smul_def,
      MulAction.one_smul]
  act_mul x g h := by
    simp only [comp_lift_assoc, GrpObj.comp_inv, lift_snd, lift_fst]
    simp only [← Hom.smul_def, mul_inv_rev, SemigroupAction.mul_smul]

end CategoryTheory

namespace AlgebraicGeometry

/-- `Spec L` over `Spec k`, for a `k`-algebra `L`; its morphisms to `X` are the points `X(L)`.
Original citation: Poonen, Rational Points on Varieties, Remark 5.12.13.
See more: Stacks Project, Tag 01J5.
Catalogue: nt-con-cocycle-associated-to-a-torsor. -/
def specOver (k L : Type u) [CommRing k] [CommRing L] [Algebra k L] : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k L)))

/-- The action of `σ ∈ Aut_k(L)` on `Spec L` over `Spec k`, `Spec(σ)`; on `L`-points of a
`k`-scheme, `σ x = Spec(σ) ≫ x`, so that `(σ τ) x = σ (τ x)`.
Original citation: Poonen, Rational Points on Varieties, Remark 5.12.13.
See more: Stacks Project, Tag 01J5.
Catalogue: nt-con-cocycle-associated-to-a-torsor. -/
def galoisAct {k L : Type u} [CommRing k] [CommRing L] [Algebra k L]
    (σ : L ≃ₐ[k] L) : specOver k L ⟶ specOver k L :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) <| (Spec.map_comp _ _).symm.trans <|
    congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => σ.commutes x))

namespace Scheme

variable {S : Scheme.{u}}

/-- A homogeneous space of a group `G` over `k`: a right `G`-scheme `X` with a point
`x ∈ X(k_s)` whose orbit map `G_{k_s} → X_{k_s}`, `g ↦ x g`, is surjective.
Original citation: Poonen, Rational Points on Varieties, Remark 5.12.7.
See more: Borovoi, Gornitskii, Taking quotient by a unipotent group induces a homotopy equivalence,
arXiv:2105.04441, §3.1; Timashev, Homogeneous spaces and equivariant embeddings, arXiv:math/0602228,
Definition 1.1; Goren, Algebraic groups: Part II.
Catalogue: nt-def-homogeneous-space-2. -/
def IsHomogeneousSpace {k : Type u} [Field k] (G X : Over (Spec (.of k))) [GrpObj G]
    [RightActObj G X] : Prop :=
  ∃ x : specOver k (SeparableClosure k) ⟶ X,
    Surjective (lift (lift (snd G _ ≫ x) (fst G _) ≫ RightActObj.act) (snd G _)).left

/-- The cocycle `σ ↦ g_σ` of a `G`-torsor `P` over `k` at `x ∈ P(L)`, `σ x = x g_σ`: the second
component of the inverse of the shear `(x, g) ↦ (x, x g)` at `(x, σ x)`. For `L = k_s` it is a
1-cocycle `Gal(k_s/k) → G(k_s)` representing `[P] ∈ H¹(k, G)`.
Original citation: Poonen, Rational Points on Varieties, Remark 5.12.13.
See more: Stacks Project, Tag 01J5.
Catalogue: nt-con-cocycle-associated-to-a-torsor. -/
def IsTorsor.cocycle {k L : Type u} [CommRing k] [CommRing L] [Algebra k L]
    (G : Over (Spec (.of k))) {P : Over (Spec (.of k))} [GrpObj G] [RightActObj G P]
    [h : IsTorsor G P]
    (x : specOver k L ⟶ P) (σ : L ≃ₐ[k] L) : specOver k L ⟶ G :=
  haveI := h.isIso_shear
  lift x (galoisAct σ ≫ x) ≫ inv (lift (fst P G) RightActObj.act) ≫ snd P G

/-- A `G`-`H`-bitorsor: a left `G`-action and a right `H`-action on `T` that commute, making `T`
a left `G`-torsor (the shear `(g, t) ↦ (g t, t)` is an isomorphism) and a right `H`-torsor.
Original citation: Poonen, Rational Points on Varieties, §5.12.5.1.
See more: Tonini, Stacks of ramified Galois covers, arXiv:1307.1116, §2.3, Definition 2.3.1.
Catalogue: nt-def-bitorsor. -/
class IsBitorsor (G H T : Over S) [GrpObj G] [GrpObj H] [ModObj G T] [RightActObj H T] :
    Prop where
  smul_act {U : Over S} (g : U ⟶ G) (t : U ⟶ T) (h : U ⟶ H) :
    lift (g • t) h ≫ RightActObj.act = g • (lift t h ≫ RightActObj.act)
  isIso_leftSMul : IsIso (ModObj.leftSMul G T)
  isTorsor : IsTorsor H T

variable (G X P : Over S) [GrpObj G] [RightActObj G X] [ModObj G P]

/-- The presheaf `U ↦ (X(U) × P(U)) / ∼`, `(x, g t) ∼ (x g, t)`, on schemes over `S`: the
quotient of `X ×_S P` by `g : (x, t) ↦ (x g, g⁻¹ t)` before sheafification.
Original citation: Poonen, Rational Points on Varieties, §6.5.6.3.
See more: Calmès, Fasel, Groupes classiques, arXiv:1401.1992, Définition 2.2.2.9; Tu, Computing the
Gysin map using fixed points, arXiv:1507.00283; Timashev, Homogeneous spaces and equivariant
embeddings, arXiv:math/0602228, Definition 2.1.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.13, unnumbered.
See more: Heinloth, Uniformization of G-bundles, §Notations, unnumbered.
Catalogue: nt-con-contracted-product. -/
def contractedProductPresheaf : (Over S)ᵒᵖ ⥤ Type u where
  obj U := Quot fun p q : (U.unop ⟶ X) × (U.unop ⟶ P) =>
    ∃ g : U.unop ⟶ G, q.1 = lift p.1 g ≫ RightActObj.act ∧ p.2 = g • q.2
  map f := TypeCat.ofHom <| Quot.map (fun p => (f.unop ≫ p.1, f.unop ≫ p.2))
    fun p q ⟨g, h₁, h₂⟩ => ⟨f.unop ≫ g, by rw [h₁, comp_lift_assoc],
      by rw [h₂, ModObj.comp_smul]⟩
  map_id U := by
    ext ⟨x⟩; exact congrArg (Quot.mk _) (Prod.ext (Category.id_comp x.1) (Category.id_comp x.2))
  map_comp f g := by
    ext ⟨x⟩
    exact congrArg (Quot.mk _) (Prod.ext (Category.assoc g.unop f.unop x.1)
      (Category.assoc g.unop f.unop x.2))

/-- The contracted product `X ×^G P`: an `S`-scheme with a locally injective and locally surjective
(fppf) map from the quotient presheaf, i.e. representing the fppf quotient of `X ×_S P` by `G`.
Original citation: Poonen, Rational Points on Varieties, §6.5.6.3.
See more: Calmès, Fasel, Groupes classiques, arXiv:1401.1992, Définition 2.2.2.9; Tu, Computing the
Gysin map using fixed points, arXiv:1507.00283; Timashev, Homogeneous spaces and equivariant
embeddings, arXiv:math/0602228, Definition 2.1.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.13, unnumbered.
See more: Heinloth, Uniformization of G-bundles, §Notations, unnumbered.
Catalogue: nt-con-contracted-product. -/
structure ContractedProduct where
  /-- The scheme `X ×^G P` over `S`. -/
  obj : Over S
  /-- The quotient map `[x, t] ↦ x ×^G t`. -/
  π : contractedProductPresheaf G X P ⟶ yoneda.obj obj
  isLocallyInjective : Presheaf.IsLocallyInjective (fppfTopology.over S) π
  isLocallySurjective : Presheaf.IsLocallySurjective (fppfTopology.over S) π

variable (T : Over S) [RightActObj G T]

/-- `G`-equivariant endomorphisms of `T_U` over `U`, as maps `ψ : T ×_S U ⟶ T` with
`ψ(t g, u) = ψ(t, u) g`; the elements of `G^τ(U)` are the invertible ones.
Original citation: Poonen, Rational Points on Varieties, §6.5.6.1.
See more: Česnavičius, Problems about torsors over regular rings, arXiv:2201.06424, §1.2.1; Freed,
Differential geometry (lecture notes), Definition 8.2.
Catalogue: nt-con-inner-twist. -/
def EquivariantEnd (U : Over S) : Type u :=
  {ψ : T ⊗ U ⟶ T // ∀ {V : Over S} (t : V ⟶ T) (u : V ⟶ U) (g : V ⟶ G),
    lift (lift t g ≫ RightActObj.act) u ≫ ψ = lift (lift t u ≫ ψ) g ≫ RightActObj.act}

/-- Composition of equivariant endomorphisms, `(ψ₁ ψ₂)(t, u) = ψ₁(ψ₂(t, u), u)`.
Original citation: Poonen, Rational Points on Varieties, §6.5.6.1.
See more: Česnavičius, Problems about torsors over regular rings, arXiv:2201.06424, §1.2.1; Freed,
Differential geometry (lecture notes), Definition 8.2.
Catalogue: nt-con-inner-twist. -/
instance (U : Over S) : Monoid (EquivariantEnd G T U) where
  mul ψ₁ ψ₂ := ⟨lift ψ₂.1 (snd T U) ≫ ψ₁.1, fun t u g => by
    simp only [comp_lift_assoc, lift_snd]; rw [ψ₂.2, ψ₁.2]⟩
  one := ⟨fst T U, fun t u g => by simp only [lift_fst]⟩
  mul_assoc a b c := Subtype.ext (by
    change lift c.1 (snd T U) ≫ lift b.1 (snd T U) ≫ a.1 = lift (lift c.1 (snd T U) ≫ b.1)
      (snd T U) ≫ a.1
    rw [comp_lift_assoc, lift_snd])
  one_mul a := Subtype.ext (lift_fst a.1 (snd T U))
  mul_one a := Subtype.ext ((congrArg (· ≫ a.1) lift_fst_snd).trans (Category.id_comp a.1))

/-- The inner twist `G^τ` of `G` by the class `τ` of a right `G`-torsor `T`: the presheaf of
groups `U ↦ Aut_G(T_U)` of `G`-equivariant automorphisms of `T ×_S U` over `U`, with base change
`ψ ↦ ψ ∘ (T ×_S f)` along `f : U' ⟶ U`.
Original citation: Poonen, Rational Points on Varieties, §6.5.6.1.
See more: Česnavičius, Problems about torsors over regular rings, arXiv:2201.06424, §1.2.1; Freed,
Differential geometry (lecture notes), Definition 8.2.
Catalogue: nt-con-inner-twist. -/
def innerTwist : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj U := GrpCat.of (EquivariantEnd G T U.unop)ˣ
  map f := GrpCat.ofHom <| Units.map
    { toFun ψ := ⟨T ◁ f.unop ≫ ψ.1, fun t u g => by
        simpa only [lift_whiskerLeft_assoc] using ψ.2 t _ g⟩
      map_one' := Subtype.ext (whiskerLeft_fst T f.unop)
      map_mul' a b := Subtype.ext (by
        change T ◁ f.unop ≫ lift b.1 (snd _ _) ≫ a.1 =
          lift (T ◁ f.unop ≫ b.1) (snd _ _) ≫ T ◁ f.unop ≫ a.1
        simp only [comp_lift_assoc, whiskerLeft_snd, lift_whiskerLeft_assoc]) }
  map_id U := GrpCat.ext fun ψ => Units.ext (Subtype.ext (by
    change T ◁ 𝟙 _ ≫ ψ.1.1 = ψ.1.1; rw [whiskerLeft_id, Category.id_comp]))
  map_comp f g := GrpCat.ext fun ψ => Units.ext (Subtype.ext (by
    change T ◁ (g.unop ≫ f.unop) ≫ ψ.1.1 = T ◁ g.unop ≫ T ◁ f.unop ≫ ψ.1.1
    rw [whiskerLeft_comp, Category.assoc]))

/-- The inner twist `G^τ` as a group scheme: an `S`-scheme with a group structure whose functor of
points `U ↦ (U ⟶ G^τ)` is isomorphic, as a presheaf of groups, to `innerTwist G T`, i.e. a group
scheme representing `U ↦ Aut_G(T_U)`.
Original citation: Poonen, Rational Points on Varieties, §6.5.6.1.
See more: Česnavičius, Problems about torsors over regular rings, arXiv:2201.06424, §1.2.1; Gille,
Introduction to reductive group schemes over rings.
Catalogue: nt-con-inner-twist. -/
structure InnerTwist where
  /-- The group scheme `G^τ` over `S`. -/
  obj : Over S
  /-- The group structure of `G^τ`. -/
  [grpObj : GrpObj obj]
  /-- `G^τ(U) ≅ Aut_G(T ×_S U)` as groups, naturally in `U`. -/
  iso : yonedaGrpObj obj ≅ innerTwist G T

attribute [instance] InnerTwist.grpObj

variable {G T} in
/-- The tautological left action of `G^τ` on `T`: `g ∈ G^τ(U)` acts on `t ∈ T(U)` by the
automorphism `ψ_g` of `T_U` that `c.iso` attaches to it, `g · t = ψ_g(t)`. As a morphism it is
`(g, t) ↦ ψ(t, g)` for the automorphism `ψ` attached to the identity point of `G^τ`; it commutes
with the right `G`-action, making `T` a `G^τ`-`G`-bitorsor when `T` is a `G`-torsor.
Original citation: Poonen, Rational Points on Varieties, §6.5.6.1.
See more: Česnavičius, Problems about torsors over regular rings, arXiv:2201.06424, §1.2.1; Gille,
Introduction to reductive group schemes over rings.
Catalogue: nt-con-inner-twist. -/
@[instance_reducible]
def InnerTwist.modObj (c : InnerTwist G T) : ModObj c.obj T :=
  let φ {U : Over S} (g : U ⟶ c.obj) : T ⊗ U ⟶ T :=
    ((c.iso.hom.app (op U)).hom (g : (yonedaGrpObj c.obj).obj (op U))).1.1
  have hφ {U : Over S} (g : U ⟶ c.obj) (t : U ⟶ T) :
      lift g t ≫ (β_ c.obj T).hom ≫ φ (𝟙 c.obj) = lift t (𝟙 U) ≫ φ g := by
    have h := congrArg
      (fun f => (GrpCat.Hom.hom f) (𝟙 c.obj : (yonedaGrpObj c.obj).obj (op c.obj)))
      (c.iso.hom.naturality g.op)
    simp only [GrpCat.hom_comp, MonoidHom.coe_comp] at h
    rw [show φ g = T ◁ g ≫ φ (𝟙 c.obj) from
      congrArg (fun u : (EquivariantEnd G T U)ˣ => u.1.1) h, lift_whiskerLeft_assoc,
      Category.id_comp, lift_braiding_hom_assoc]
  have hw {V W : Over S} (h : V ⟶ W) : h ▷ T = lift (fst V T ≫ h) (snd V T) := by
    rw [← lift_whiskerRight, lift_fst_snd, Category.id_comp]
  { smul := (β_ c.obj T).hom ≫ φ (𝟙 c.obj)
    one_smul := by
      change η ▷ T ≫ (β_ c.obj T).hom ≫ φ (𝟙 c.obj) = (λ_ T).hom
      rw [hw, hφ, toUnit_unique (fst _ _) (toUnit _), ← Hom.one_def,
        show φ (1 : 𝟙_ (Over S) ⊗ T ⟶ c.obj) = fst T _ from
          congrArg (fun u : (EquivariantEnd G T _)ˣ => u.1.1)
            (c.iso.hom.app (op _)).hom.map_one, lift_fst, leftUnitor_hom]
    mul_smul := by
      change μ ▷ T ≫ (β_ c.obj T).hom ≫ φ (𝟙 c.obj) = (α_ c.obj c.obj T).hom ≫
        c.obj ◁ ((β_ c.obj T).hom ≫ φ (𝟙 c.obj)) ≫ (β_ c.obj T).hom ≫ φ (𝟙 c.obj)
      have ha : (α_ c.obj c.obj T).hom ≫ snd _ _ = lift (fst _ _ ≫ snd _ _) (snd _ _) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, associator_hom_snd_fst, lift_fst]
        · simp only [Category.assoc, associator_hom_snd_snd, lift_snd]
      have hr : (α_ c.obj c.obj T).hom ≫ c.obj ◁ ((β_ c.obj T).hom ≫ φ (𝟙 c.obj)) =
          lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫
            (β_ c.obj T).hom ≫ φ (𝟙 c.obj)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerLeft_fst, associator_hom_fst, lift_fst]
        · simp only [Category.assoc, whiskerLeft_snd, lift_snd]
          rw [reassoc_of% ha]
      rw [reassoc_of% hr, hφ, hφ, hw, hφ,
        show fst (c.obj ⊗ c.obj) T ≫ μ = (fst _ _ ≫ fst _ _) * (fst _ _ ≫ snd _ _) from by
          rw [Hom.mul_def, ← comp_lift_assoc, lift_fst_snd, Category.id_comp]]
      rw [show φ ((fst _ _ ≫ fst c.obj c.obj) * (fst (c.obj ⊗ c.obj) T ≫ snd _ _)) = _ from
        congrArg (fun u : (EquivariantEnd G T _)ˣ => u.1.1)
          ((c.iso.hom.app (op _)).hom.map_mul (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _))]
      change lift _ _ ≫ lift (φ (fst _ _ ≫ snd _ _)) (snd _ _) ≫ φ (fst _ _ ≫ fst _ _) = _
      rw [comp_lift_assoc, lift_snd] }

end Scheme

end AlgebraicGeometry
