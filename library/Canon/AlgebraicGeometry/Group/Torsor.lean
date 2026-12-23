import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.GroupTheory.SemidirectProduct

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped MonObj

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- A right action of a monoid object `M` on `X`: a morphism `X ⊗ M ⟶ X`, `(x, g) ↦ x g`, with
`x 1 = x` and `x (g h) = (x g) h` on `T`-points for every `T`. In `Over S` this is a right
`Λ`-scheme: an action `X ×_S Λ ⟶ X` over `S` with the unit and associativity diagrams commuting.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 51, prose.
Original citation: Poonen, Rational Points on Varieties, p. 118.
See more: Vistoli, Notes on Grothendieck topologies, fibered categories and descent theory,
arXiv:math/0412512, Definition 2.15 and Proposition 2.16; Schwede–Shipley, Algebras and modules in
monoidal model categories, arXiv:math/9801082; Malkiewich, Spectra and stable homotopy theory.
Catalogue: ht-def-group-scheme-action. -/
class RightActObj (M : C) [MonObj M] (X : C) where
  /-- The action morphism `(x, g) ↦ x g`. -/
  act : X ⊗ M ⟶ X
  /-- The unit acts trivially: `x 1 = x`. -/
  act_one {T : C} (x : T ⟶ X) : lift x 1 ≫ act = x
  /-- Associativity: `x (g h) = (x g) h`. -/
  act_mul {T : C} (x : T ⟶ X) (g h : T ⟶ M) : lift x (g * h) ≫ act = lift (lift x g ≫ act) h ≫ act

/-- The restriction of a right `N`-action on `X` along a monoid morphism `f : M ⟶ N`,
`x g = x f(g)`: the right-action analogue of Mathlib's `Mod.comap`. It restricts an action of
`Λ = Λ₀ ⋉ H` to actions of `Λ₀` and of `H`, along `RightMulDistribModObj.inl` and `inr`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.14, p. 58.
Catalogue: ht-con-semidirect-product-of-groups. -/
@[instance_reducible]
def RightActObj.comap {M N X : C} [MonObj M] [MonObj N] (f : M ⟶ N) [IsMonHom f]
    [RightActObj N X] : RightActObj M X where
  act := lift (fst X M) (snd X M ≫ f) ≫ RightActObj.act
  act_one x := by
    simp only [comp_lift_assoc, lift_fst, lift_snd_assoc, MonObj.one_comp, RightActObj.act_one]
  act_mul x g h := by
    simp only [comp_lift_assoc, lift_fst, lift_snd_assoc, MonObj.mul_comp, RightActObj.act_mul]

/-- A right action of a group object `H` on a group object `N` by group automorphisms:
`(g g')^u = g^u g'^u`. This is the datum of the semidirect product in Goerss (Remark 3.14, p. 58).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.14, p. 58.
Catalogue: ht-con-semidirect-product-of-groups. -/
class RightMulDistribModObj (H N : C) [GrpObj H] [GrpObj N] extends RightActObj H N where
  /-- Each `u` acts by a group homomorphism. -/
  mul_act {T : C} (g g' : T ⟶ N) (u : T ⟶ H) :
    lift (g * g') u ≫ act = (lift g u ≫ act) * (lift g' u ≫ act)

namespace RightMulDistribModObj

variable (H N : C) [GrpObj H] [GrpObj N] [RightMulDistribModObj H N]

/-- On `T`-points, `u ↦ (g ↦ g^{u⁻¹})`: the right action as a left action by automorphisms.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.14, p. 58.
Catalogue: ht-con-semidirect-product-of-groups. -/
def toMulAut (T : C) : (T ⟶ H) →* MulAut (T ⟶ N) where
  toFun u :=
    { toFun g := lift g u⁻¹ ≫ RightActObj.act
      invFun g := lift g u ≫ RightActObj.act
      left_inv g := by simp only [← RightActObj.act_mul, inv_mul_cancel, RightActObj.act_one]
      right_inv g := by simp only [← RightActObj.act_mul, mul_inv_cancel, RightActObj.act_one]
      map_mul' g g' := mul_act g g' u⁻¹ }
  map_one' := MulEquiv.ext fun g => by
    change lift g 1⁻¹ ≫ RightActObj.act = g
    rw [inv_one, RightActObj.act_one]
  map_mul' u u' := MulEquiv.ext fun g => by
    change lift g (u * u')⁻¹ ≫ RightActObj.act =
      lift (lift g u'⁻¹ ≫ RightActObj.act) u⁻¹ ≫ RightActObj.act
    rw [mul_inv_rev, RightActObj.act_mul]

/-- The presheaf of groups `T ↦ N(T) ⋊ H(T)` of the semidirect product.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.14, p. 58.
Catalogue: ht-con-semidirect-product-of-groups. -/
def semidirectProductFunctor : Cᵒᵖ ⥤ GrpCat.{v} where
  obj T := GrpCat.of ((T.unop ⟶ N) ⋊[toMulAut H N T.unop] (T.unop ⟶ H))
  map f := GrpCat.ofHom (SemidirectProduct.map ((yonedaGrpObj N).map f).hom
    ((yonedaGrpObj H).map f).hom fun u => MonoidHom.ext fun g => by
      change f.unop ≫ lift g u⁻¹ ≫ RightActObj.act =
        lift (f.unop ≫ g) (f.unop ≫ u)⁻¹ ≫ RightActObj.act
      rw [comp_lift_assoc, GrpObj.comp_inv])
  map_id T := by ext x <;> exact Category.id_comp _
  map_comp f g := by
    ext x
    exacts [Category.assoc g.unop f.unop x.left, Category.assoc g.unop f.unop x.right]

/-- `N ⊗ H` represents `T ↦ N(T) ⋊ H(T)`, by `p ↦ (p ≫ fst, p ≫ snd)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.14, p. 58.
Catalogue: ht-con-semidirect-product-of-groups. -/
def semidirectProductRepresentableBy :
    (semidirectProductFunctor H N ⋙ forget _).RepresentableBy (N ⊗ H) where
  homEquiv {T} :=
    { toFun p := (⟨p ≫ fst N H, p ≫ snd N H⟩ : (T ⟶ N) ⋊[toMulAut H N T] (T ⟶ H))
      invFun x := lift x.left x.right
      left_inv p := by simp only [lift_comp_fst_snd]
      right_inv x := SemidirectProduct.ext (lift_fst _ _) (lift_snd _ _) }
  homEquiv_comp f g := SemidirectProduct.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The semidirect product group scheme `Λ₀ ⋉ H` (Goerss), on `N ⊗ H = Λ₀ ×_S H`: its `T`-points
are `Λ₀(T) ⋊ H(T)` with `(g, u) (g', u') = (g g'^{u⁻¹}, u u')`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.14, p. 58.
Catalogue: ht-con-semidirect-product-of-groups. -/
def semidirectProduct : Grp C :=
  letI := GrpObj.ofRepresentableBy (N ⊗ H) _ (semidirectProductRepresentableBy H N)
  ⟨N ⊗ H⟩

/-- The inclusion `Λ₀ ⟶ Λ₀ ⋉ H`, `g ↦ (g, 1)`, a morphism of group objects: on `T`-points it is
Mathlib's `SemidirectProduct.inl`. Its image is the normal subgroup `Λ₀` (INFORMAL CONSEQUENCE).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.14, p. 58.
Catalogue: ht-con-semidirect-product-of-groups. -/
def inl : Grp.mk N ⟶ semidirectProduct H N :=
  yonedaGrpFullyFaithful.preimage <|
    { app _ := GrpCat.ofHom SemidirectProduct.inl
      naturality _ _ f := by
        ext g
        exact SemidirectProduct.ext rfl (MonObj.comp_one (M := H) f.unop).symm } ≫
    (yonedaGrpObjIsoOfRepresentableBy _ _ (semidirectProductRepresentableBy H N)).inv

/-- The inclusion `H ⟶ Λ₀ ⋉ H`, `u ↦ (1, u)`, a morphism of group objects splitting `rightHom`:
on `T`-points it is Mathlib's `SemidirectProduct.inr`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.14, p. 58.
Catalogue: ht-con-semidirect-product-of-groups. -/
def inr : Grp.mk H ⟶ semidirectProduct H N :=
  yonedaGrpFullyFaithful.preimage <|
    { app _ := GrpCat.ofHom SemidirectProduct.inr
      naturality _ _ f := by
        ext g
        exact SemidirectProduct.ext (MonObj.comp_one (M := N) f.unop).symm rfl } ≫
    (yonedaGrpObjIsoOfRepresentableBy _ _ (semidirectProductRepresentableBy H N)).inv

/-- The projection `Λ₀ ⋉ H ⟶ H`, `(g, u) ↦ u`, a morphism of group objects with kernel `Λ₀`: on
`T`-points it is Mathlib's `SemidirectProduct.rightHom`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.14, p. 58.
Catalogue: ht-con-semidirect-product-of-groups. -/
def rightHom : semidirectProduct H N ⟶ Grp.mk H :=
  yonedaGrpFullyFaithful.preimage <|
    (yonedaGrpObjIsoOfRepresentableBy _ _ (semidirectProductRepresentableBy H N)).hom ≫
    { app _ := GrpCat.ofHom SemidirectProduct.rightHom
      naturality _ _ _ := rfl }

end RightMulDistribModObj

/-- The twisted action `x * g = x (g^u)` on a right `Λ₀`-object `P`, for a global point
`u : 𝟙_ ⟶ H` of a group acting on `Λ₀`; on a `Λ₀`-torsor this is the torsor `P^u`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.14, p. 59.
Catalogue: ht-con-twisted-torsor-p-u-and-conjugation-isomorphism-by-an-h-point. -/
@[instance_reducible]
def RightActObj.twist {Λ₀ H P : C} [GrpObj Λ₀] [GrpObj H] [RightMulDistribModObj H Λ₀]
    [RightActObj Λ₀ P] (u : 𝟙_ C ⟶ H) : RightActObj Λ₀ P where
  act := lift (fst P Λ₀) (lift (snd P Λ₀) (toUnit _ ≫ u) ≫ RightActObj.act) ≫ RightActObj.act
  act_one {T} x := by
    have h := RightMulDistribModObj.mul_act (1 : T ⟶ Λ₀) 1 (toUnit T ≫ u)
    rw [mul_one, eq_comm, mul_eq_left] at h
    simp only [comp_lift_assoc, lift_fst, lift_snd, comp_toUnit_assoc, h, RightActObj.act_one]
  act_mul x g h := by
    simp only [comp_lift_assoc, lift_fst, lift_snd, comp_toUnit_assoc,
      RightMulDistribModObj.mul_act, RightActObj.act_mul]

/-- `α^u : P^u ⟶ X`, `x ↦ α(x) u⁻¹`, for `α : P ⟶ X` into a right `Λ₀ ⋉ H`-object `X` and a
global point `u` of `H`, where `H` acts on `X` by restriction along `inr`. When `α` is a map of
`Λ₀`-objects, `α^u` is one from `P^u` (`RightActObj.twist u`).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.14, p. 59.
Catalogue: ht-con-twisted-torsor-p-u-and-conjugation-isomorphism-by-an-h-point. -/
def RightActObj.twistHom {Λ₀ H P X : C} [GrpObj Λ₀] [GrpObj H] [RightMulDistribModObj H Λ₀]
    [RightActObj (RightMulDistribModObj.semidirectProduct H Λ₀).X X] (α : P ⟶ X)
    (u : 𝟙_ C ⟶ H) : P ⟶ X :=
  letI := RightActObj.comap (RightMulDistribModObj.inr H Λ₀).hom.hom (X := X)
  lift α (toUnit P ≫ u⁻¹) ≫ RightActObj.act (M := H)

end CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- A group scheme `Λ` over `S` is affine over `S` if its structure map `Λ → S` is an affine
morphism; then `q_* O_Λ` is a sheaf of Hopf algebras, and over `S = Spec A`, `Λ = Spec Γ`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 53, prose.
Catalogue: ht-def-affine-group-scheme. -/
class IsAffineGroupScheme (Λ : Over S) [GrpObj Λ] : Prop where
  isAffineHom : IsAffineHom Λ.hom

/-- A `Λ`-torsor: a right `Λ`-scheme `P → S` that is fpqc-locally isomorphic to `Λ`, i.e. the
shear map `P ×_S Λ ⟶ P ×_S P`, `(x, g) ↦ (x, x g)`, is an isomorphism and the maps `T → S`
lifting to `P` form an fpqc covering sieve.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 51, prose.
Original citation: Arthur, Ellwood, Kottwitz, Harmonic analysis, the trace formula and Shimura varieties.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, §18.9, unnumbered.
Catalogue: ht-def-torsor-for-a-group-scheme. -/
class IsTorsor (Λ : Over S) [GrpObj Λ] (P : Over S) [RightActObj Λ P] : Prop where
  isIso_shear : IsIso (lift (fst P Λ) (RightActObj.act (M := Λ) (X := P)))
  generate_mem_fpqcTopology : Sieve.generate (Presieve.singleton P.hom) ∈ fpqcTopology S

variable {Λ₁ Λ₂ : Over S} [GrpObj Λ₁] [GrpObj Λ₂] (φ : Λ₁ ⟶ Λ₂) [IsMonHom φ]
  (P : Over S) [RightActObj Λ₁ P]

/-- The presheaf `T ↦ (P(T) × Λ₂(T)) / ∼`, `(x b, a) ∼ (x, φ(b) a)`, on schemes over `S`, whose
fpqc sheafification is `P ×^{Λ₁} Λ₂`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 53, prose.
Catalogue: ht-con-induced-torsor-extension-of-structure-group. -/
def inducedPresheaf : (Over S)ᵒᵖ ⥤ Type u where
  obj T := Quot fun p q : (T.unop ⟶ P) × (T.unop ⟶ Λ₂) =>
    ∃ b : T.unop ⟶ Λ₁, p.1 = lift q.1 b ≫ RightActObj.act ∧ q.2 = (b ≫ φ) * p.2
  map f := TypeCat.ofHom <| Quot.map (fun p => (f.unop ≫ p.1, f.unop ≫ p.2))
    fun p q ⟨b, h₁, h₂⟩ => ⟨f.unop ≫ b, by rw [h₁, comp_lift_assoc],
      by rw [h₂, MonObj.comp_mul, Category.assoc]⟩
  map_id T := by
    ext ⟨x⟩; exact congrArg (Quot.mk _) (Prod.ext (Category.id_comp x.1) (Category.id_comp x.2))
  map_comp f g := by
    ext ⟨x⟩
    exact congrArg (Quot.mk _) (Prod.ext (Category.assoc g.unop f.unop x.1)
      (Category.assoc g.unop f.unop x.2))

/-- The class `[x, a]` of `(x, a) ∈ P(T) × Λ₂(T)` in `(P(T) × Λ₂(T)) / ∼`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 53, prose.
Catalogue: ht-con-induced-torsor-extension-of-structure-group. -/
def inducedPresheaf.mk {T : Over S} (x : T ⟶ P) (a : T ⟶ Λ₂) : (inducedPresheaf φ P).obj (op T) :=
  Quot.mk _ (x, a)

/-- The torsor `P ×^{Λ₁} Λ₂` induced along `φ : Λ₁ → Λ₂` from a `Λ₁`-torsor `P`: a `Λ₂`-torsor
`Q` with `incl : P ⟶ Q`, `incl (x b) = (incl x) φ(b)`, so that `[x, a] ↦ (incl x) a`
(`InducedTorsor.fromInducedPresheaf`) exhibits `Q` as the sheafification of `inducedPresheaf φ P`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 53, prose.
Catalogue: ht-con-induced-torsor-extension-of-structure-group. -/
structure InducedTorsor [IsTorsor Λ₁ P] where
  /-- The total space `P ×^{Λ₁} Λ₂`. -/
  obj : Over S
  /-- The right `Λ₂`-action on the total space. -/
  [rightModObj : RightActObj Λ₂ obj]
  isTorsor : IsTorsor Λ₂ obj
  /-- The map `x ↦ [x, 1]`. -/
  incl : P ⟶ obj
  act_comp {T : Over S} (x : T ⟶ P) (b : T ⟶ Λ₁) :
    (lift x b ≫ RightActObj.act) ≫ incl = lift (x ≫ incl) (b ≫ φ) ≫ RightActObj.act

attribute [instance] InducedTorsor.rightModObj

variable {φ P} in
/-- The comparison `inducedPresheaf φ P ⟶ Q`, `[x, a] ↦ (incl x) a`, from the quotient presheaf to
the functor of points of an induced torsor `Q`; `Q` is its fpqc sheafification.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 53, prose.
Catalogue: ht-con-induced-torsor-extension-of-structure-group. -/
noncomputable def InducedTorsor.fromInducedPresheaf [IsTorsor Λ₁ P] (Q : InducedTorsor φ P) :
    inducedPresheaf φ P ⟶ yoneda.obj Q.obj where
  app _ := TypeCat.ofHom <| Quot.lift (fun p => lift (p.1 ≫ Q.incl) p.2 ≫ RightActObj.act)
    fun p q ⟨b, h₁, h₂⟩ => by
      change lift (p.1 ≫ Q.incl) p.2 ≫ _ = lift (q.1 ≫ Q.incl) q.2 ≫ _
      rw [h₁, Q.act_comp, h₂, RightActObj.act_mul]
  naturality _ _ f := by
    ext ⟨x⟩
    change lift ((f.unop ≫ x.1) ≫ Q.incl) (f.unop ≫ x.2) ≫ _ =
      f.unop ≫ lift (x.1 ≫ Q.incl) x.2 ≫ _
    rw [comp_lift_assoc, Category.assoc]

section Twist

open RightMulDistribModObj

variable {Λ₀ H : Over S} [GrpObj Λ₀] [GrpObj H] [RightMulDistribModObj H Λ₀] [RightActObj Λ₀ P]
  (u : 𝟙_ (Over S) ⟶ H)

/-- Goerss's conjugation isomorphism `φ_u : P ×^{Λ₀} Λ ≅ P^u ×^{Λ₀} Λ`, `[x, λ] ↦ [x, u λ]`, for
`Λ = Λ₀ ⋉ H`, between the quotient presheaves induced along `inl : Λ₀ ⟶ Λ` from `P` and from
`P^u` (`RightActObj.twist u`). It is well defined since `u g = g^{u⁻¹} u` and `x * g^{u⁻¹} = x g`;
its inverse is `[x, λ] ↦ [x, u⁻¹ λ]`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 3.14, p. 59.
Catalogue: ht-con-twisted-torsor-p-u-and-conjugation-isomorphism-by-an-h-point. -/
noncomputable def inducedPresheafTwistIso :
    inducedPresheaf (inl H Λ₀).hom.hom P ≅
      letI := RightActObj.twist (Λ₀ := Λ₀) (P := P) u
      inducedPresheaf (inl H Λ₀).hom.hom P :=
  have inr_mul_inl {T : Over S} (v : T ⟶ H) (g : T ⟶ Λ₀) :
      v ≫ (inr H Λ₀).hom.hom * g ≫ (inl H Λ₀).hom.hom =
        (lift g v⁻¹ ≫ RightActObj.act) ≫ (inl H Λ₀).hom.hom * v ≫ (inr H Λ₀).hom.hom := by
    have hm (p q : T ⟶ (semidirectProduct H Λ₀).X) :
        (semidirectProductRepresentableBy H Λ₀).homEquiv (p * q) =
          (semidirectProductRepresentableBy H Λ₀).homEquiv p *
            (semidirectProductRepresentableBy H Λ₀).homEquiv q :=
      ((yonedaGrpObjIsoOfRepresentableBy _ _ (semidirectProductRepresentableBy H Λ₀)).hom.app
        (op T)).hom.map_mul p q
    apply (semidirectProductRepresentableBy H Λ₀).homEquiv.injective
    rw [hm, hm]
    refine SemidirectProduct.ext ?_ ?_
    · change (v ≫ lift 1 (𝟙 H)) ≫ fst Λ₀ H *
          (toMulAut H Λ₀ T ((v ≫ lift 1 (𝟙 H)) ≫ snd Λ₀ H)) ((g ≫ lift (𝟙 Λ₀) 1) ≫ fst Λ₀ H) =
        ((lift g v⁻¹ ≫ RightActObj.act) ≫ lift (𝟙 Λ₀) 1) ≫ fst Λ₀ H *
          (toMulAut H Λ₀ T (((lift g v⁻¹ ≫ RightActObj.act) ≫ lift (𝟙 Λ₀) 1) ≫ snd Λ₀ H))
            ((v ≫ lift 1 (𝟙 H)) ≫ fst Λ₀ H)
      simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id, MonObj.comp_one, one_mul,
        map_one, mul_one]
      rfl
    · change (v ≫ lift 1 (𝟙 H)) ≫ snd Λ₀ H * (g ≫ lift (𝟙 Λ₀) 1) ≫ snd Λ₀ H =
        ((lift g v⁻¹ ≫ RightActObj.act) ≫ lift (𝟙 Λ₀) 1) ≫ snd Λ₀ H *
          (v ≫ lift 1 (𝟙 H)) ≫ snd Λ₀ H
      simp only [Category.assoc, lift_snd, Category.comp_id, MonObj.comp_one, one_mul, mul_one]
  NatIso.ofComponents (fun T => Equiv.toIso
    { toFun := Quot.map (fun p => (p.1, (toUnit _ ≫ u) ≫ (inr H Λ₀).hom.hom * p.2))
        fun p q ⟨b, h₁, h₂⟩ => ⟨lift b (toUnit _ ≫ u)⁻¹ ≫ RightActObj.act, by
          show p.1 = lift q.1 _ ≫ lift (fst P Λ₀)
            (lift (snd P Λ₀) (toUnit _ ≫ u) ≫ RightActObj.act) ≫ RightActObj.act
          simp only [comp_lift_assoc, lift_fst, lift_snd, comp_toUnit_assoc,
            ← RightActObj.act_mul, inv_mul_cancel, RightActObj.act_one, h₁],
          by rw [h₂, ← mul_assoc, inr_mul_inl, mul_assoc]⟩
      invFun := Quot.map (fun p => (p.1, (toUnit _ ≫ u)⁻¹ ≫ (inr H Λ₀).hom.hom * p.2))
        fun p q ⟨b, h₁, h₂⟩ => ⟨lift b (toUnit _ ≫ u) ≫ RightActObj.act, by
          have h : p.1 = lift q.1 b ≫ lift (fst P Λ₀)
            (lift (snd P Λ₀) (toUnit _ ≫ u) ≫ RightActObj.act) ≫ RightActObj.act := h₁
          simpa only [comp_lift_assoc, lift_fst, lift_snd, comp_toUnit_assoc] using h,
          by rw [h₂, ← mul_assoc, inr_mul_inl, inv_inv, mul_assoc]⟩
      left_inv := by
        rintro ⟨x⟩
        exact congrArg (Quot.mk _) (Prod.ext rfl (by
          change _ * (_ * x.2) = x.2
          rw [GrpObj.inv_comp, inv_mul_cancel_left]))
      right_inv := by
        rintro ⟨x⟩
        exact congrArg (Quot.mk _) (Prod.ext rfl (by
          change _ * (_ * x.2) = x.2
          rw [GrpObj.inv_comp, mul_inv_cancel_left])) }) fun f => by
    ext ⟨x⟩
    exact congrArg (Quot.mk _) (Prod.ext rfl (by
      change _ * (f.unop ≫ x.2) = f.unop ≫ (_ * x.2)
      simp only [MonObj.comp_mul, Category.assoc, comp_toUnit_assoc]))

end Twist

end AlgebraicGeometry.Scheme
