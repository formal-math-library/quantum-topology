import Canon.AlgebraicGeometry.AffineGrassmannian.FunctorOfPoints
import Canon.AlgebraicGeometry.RanSpace.Basic
import Canon.AlgebraicGeometry.RanSpace.HorizontalSection
import Canon.AlgebraicGeometry.Stack.BunG

noncomputable section

universe u

open CategoryTheory Limits
open Opposite AlgebraicGeometry.Prestack

namespace AlgebraicGeometry

namespace AffineGrassmannian

variable (R : Type*) [CommRing R] (A : Type*) [CommRing A] [HopfAlgebra R A]

/-- The theta divisor `Θ = Gr^{≥θ}` inside `Gr_G(R)`. It is defined as everything outside the big
cell `Gr^0 = L⁻G · e`, the opposite Schubert cell attached to `λ = 0`; thus `Gr = Gr^0 ⊔ Θ`. When
`G` is simple and simply connected and `θ` denotes the short dominant coweight, this recovers
Zhu's `Gr^{≥θ}`, which has codimension one.
See more: zhu-intro-affine-grassmannians, §2.4, prose.
Catalogue: rt-def-divisor. -/
def thetaDivisor : Set (AffineGrassmannian R A R) :=
  (Set.range fun n : NegativeLoopGroup R A R =>
    (QuotientGroup.mk (NegativeLoopGroup.toLoopGroup R A n) : AffineGrassmannian R A R))ᶜ

end AffineGrassmannian

namespace Scheme.Torsor

section Trivial

open scoped MonObj
open CartesianMonoidalCategory
open MonoidalCategory

variable {𝒞 : Type*} [Category 𝒞] [CartesianMonoidalCategory 𝒞]
variable (K T : 𝒞) [GrpObj K]

/-- The action of `K` on `K ⊗ T` that multiplies the `K`-coordinate from the left and
leaves `T` alone.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
abbrev leftModObj : ModObj K (K ⊗ T) where
  smul := (α_ K K T).inv ≫ μ ▷ T
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc, Iso.hom_inv_id_assoc, one_mul, leftUnitor_hom,
        selfLeftAction_actionObj, selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso,
        MonObj.one_eq_one, MonObj.mul_eq_mul, MonObj.comp_one, MonObj.comp_mul,
        whiskerRight_tensor, whiskerRight_fst, whiskerRight_snd, whiskerRight_fst_assoc,
        associator_inv_snd, associator_inv_fst_snd]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc, Iso.hom_inv_id_assoc, mul_assoc,
        selfLeftAction_actionObj, selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
        selfLeftAction_actionAssocIso, MonObj.mul_eq_mul, MonObj.comp_mul,
        whiskerRight_tensor, whiskerRight_fst, whiskerRight_snd, whiskerRight_fst_assoc,
        whiskerLeft_comp, whiskerLeft_fst, whiskerLeft_snd_assoc,
        associator_inv_snd, associator_inv_fst_fst, associator_inv_fst_snd,
        associator_inv_fst_fst_assoc, associator_hom_fst, associator_hom_snd_fst,
        associator_hom_snd_snd_assoc]

attribute [local instance] Scheme.Torsor.leftModObj

/-- The formula defining the left action on `K ⊗ T`.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
lemma left_smul :
    ModObj.smul (M := K) (X := K ⊗ T) =
      (α_ K K T).inv ≫ μ ▷ T :=
  rfl

/-- Acting by `K` does not change the `T`-coordinate.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
lemma left_smul_snd :
    ModObj.smul (M := K) (X := K ⊗ T) ≫ snd K T =
      snd K (K ⊗ T) ≫ snd K T := by
  change ((α_ K K T).inv ≫ μ[K] ▷ T) ≫ snd K T = snd K (K ⊗ T) ≫ snd K T
  rw [Category.assoc, whiskerRight_snd, associator_inv_snd]

/-- `(g, h, t) ↦ ((g h, t), (h, t))` is invertible, so the left action is simply
transitive on the fibres over `T`.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
lemma isIso_left_shear [HasPullbacks 𝒞] : IsIso
    (pullback.lift (ModObj.smul (M := K) (X := K ⊗ T))
      (snd K (K ⊗ T)) (left_smul_snd K T)) := by
  -- the inverse sends `((a, t), (b, t))` to `(a b⁻¹, b, t)`
  refine ⟨⟨lift ((pullback.fst (snd K T) (snd K T) ≫ fst K T) *
      (pullback.snd (snd K T) (snd K T) ≫ fst K T)⁻¹) (pullback.snd _ _), ?_, ?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.id_comp, Category.assoc, GrpObj.comp_inv, MonObj.comp_mul,
        lift_fst, lift_snd, pullback.lift_snd, pullback.lift_fst_assoc,
        pullback.lift_snd_assoc]
    -- what remains is `(g h) h⁻¹ = g`
    simp only [left_smul, selfLeftAction_actionObj, Category.assoc, MonObj.mul_eq_mul,
      MonObj.comp_mul, whiskerRight_fst, associator_inv_fst_snd, associator_inv_fst_fst,
      mul_inv_cancel_right]
  · apply pullback.hom_ext <;>
      simp only [Category.id_comp, Category.assoc, lift_snd, pullback.lift_fst,
        pullback.lift_snd]
    -- what remains is `(a b⁻¹) b = a`, together with the agreement of the `T`-coordinates
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [left_smul, selfLeftAction_actionObj, Category.assoc, MonObj.mul_eq_mul,
        MonObj.comp_mul, whiskerRight_fst, whiskerRight_snd, associator_inv_snd,
        associator_inv_fst_fst, associator_inv_fst_snd, lift_fst, lift_snd_assoc,
        pullback.condition, inv_mul_cancel_right]

variable {Z₀ : Scheme.{u}} (𝓚 V : Over Z₀) [GrpObj 𝓚]

/-- The projection `𝓚 ×_{Z₀} V → V` is surjective, being split by the unit of `𝓚`.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
lemma surjective_snd :
    Surjective (snd 𝓚 V).left := by
  have split : lift (toUnit V ≫ η[𝓚]) (𝟙 V) ≫ snd 𝓚 V = 𝟙 V := by
    rw [lift_snd]
  have split_left :
      (lift (toUnit V ≫ η[𝓚]) (𝟙 V)).left ≫ (snd 𝓚 V).left = 𝟙 V.left := by
    rw [← Over.comp_left, split, Over.id_left]
  have : Surjective ((lift (toUnit V ≫ η[𝓚]) (𝟙 V)).left ≫ (snd 𝓚 V).left) := by
    rw [split_left]
    infer_instance
  exact Surjective.of_comp (lift (toUnit V ≫ η[𝓚]) (𝟙 V)).left _

variable [Flat 𝓚.hom] [LocallyOfFinitePresentation 𝓚.hom]

/-- For `𝓚` flat and locally of finite presentation, the projection
`E⁰ = 𝓚 ×_{Z₀} V → V` is a `𝓚`-torsor, the trivial one.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
def trivial : Scheme.Torsor 𝓚 V where
  tot := 𝓚 ⊗ V
  proj := snd 𝓚 V
  smul_proj := left_smul_snd 𝓚 V
  isIso_act := isIso_left_shear 𝓚 V
  flat := by
    rw [Over.snd_left]
    infer_instance
  surjective := surjective_snd 𝓚 V
  locallyOfFinitePresentation := by
    rw [Over.snd_left]
    infer_instance

/-- The map `V → 𝓚 ×_{Z₀} V` into the trivial torsor given by the unit of `𝓚`.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
def unitSection : V.left ⟶ (trivial 𝓚 V).tot.left :=
  (lift (toUnit V ≫ η[𝓚]) (𝟙 V)).left

/-- `unitSection` splits the projection of the trivial torsor.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
lemma unitSection_proj :
    unitSection 𝓚 V ≫ (trivial 𝓚 V).proj.left = 𝟙 V.left := by
  have retract :
      (lift (toUnit V ≫ η[𝓚]) (𝟙 V)).left ≫ (snd 𝓚 V).left = 𝟙 V.left :=
    calc (lift (toUnit V ≫ η[𝓚]) (𝟙 V)).left ≫ (snd 𝓚 V).left
        = (lift (toUnit V ≫ η[𝓚]) (𝟙 V) ≫ snd 𝓚 V).left := by rw [Over.comp_left]
      _ = (𝟙 V : V ⟶ V).left := by rw [lift_snd]
      _ = 𝟙 V.left := by rw [Over.id_left]
  exact retract

end Trivial

end Scheme.Torsor

variable {X : Scheme.{u}} {B : Scheme.{u}}
variable (p : X ⟶ B) (𝒢 : Over X)
variable [GrpObj 𝒢]

/-- `f ×_B id : V ×_B X → U ×_B X`, regarded as a morphism of `X`-schemes.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
def ranBaseChangeOver {U V : AffineOver B} (f : V ⟶ U) :
    Over.mk (pullback.snd V.hom p) ⟶ Over.mk (pullback.snd U.hom p) :=
  Over.homMk (ranBaseChange p f)
    ((pullback.lift_snd _ _ _).trans <| Category.comp_id _)

/-- Base change along the identity of `U` is the identity of `U ×_B X`.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
lemma ranBaseChange_id (U : AffineOver B) : ranBaseChange p (𝟙 U) = 𝟙 _ := by
  apply pullback.hom_ext
  all_goals
    simp only [ranBaseChange, CostructuredArrow.id_left, CategoryTheory.Functor.map_id,
      pullback.map_id, Category.id_comp]

/-- Base change along a composite `f ≫ g` is the composite of the two base changes.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
lemma ranBaseChange_comp {U V W : AffineOver B} (f : W ⟶ V) (g : V ⟶ U) :
    ranBaseChange p (f ≫ g) =
      ranBaseChange p f ≫ ranBaseChange p g := by
  have toCurve : ∀ {T T' : AffineOver B} (r : T' ⟶ T),
      ranBaseChange p r ≫ pullback.snd T.hom p = pullback.snd T'.hom p :=
    fun r => Over.w (ranBaseChangeOver p r)
  have toTest : ∀ {T T' : AffineOver B} (r : T' ⟶ T),
      ranBaseChange p r ≫ pullback.fst T.hom p =
        pullback.fst T'.hom p ≫ AffineScheme.forgetToScheme.map r.left :=
    fun r => pullback.lift_fst _ _ _
  symm
  apply pullback.hom_ext
  · rw [Category.assoc, toTest, reassoc_of% (toTest f), toTest,
      ← AffineScheme.forgetToScheme.map_comp]
    rfl
  · rw [Category.assoc, toCurve, toCurve, toCurve]

/-- `ranBaseChangeOver` sends identities to identities.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
lemma ranBaseChangeOver_id (U : AffineOver B) : ranBaseChangeOver p (𝟙 U) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  exact ranBaseChange_id p U

/-- `ranBaseChangeOver` sends composites to composites.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
lemma ranBaseChangeOver_comp {U V W : AffineOver B} (f : W ⟶ V) (g : V ⟶ U) :
    ranBaseChangeOver p (f ≫ g) =
      ranBaseChangeOver p f ≫ ranBaseChangeOver p g := by
  apply Over.OverMorphism.ext
  exact ranBaseChange_comp p f g

/-- The `U`-points of the Ran Grassmannian, `Gr_{𝒢,Ran}(U) = Gr(G)_X(∞)(U)`, where `p : X → B` is
separated. Such a point is a triple `(x, P, t)`: an element `x` of `Ran(X)(U)`, a `𝒢`-bundle `P`
over `U ×_B X`, and a trivialisation `t` of `P` away from the graph, on `U ×_B X − Γ_x`. The map
`q_Ran` to the Ran space is the field `pts`.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
See more: fgkv-geometric-whittaker, §7.2, unnumbered (following Beilinson–Drinfeld).
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni,
rt-def-beilinson-drinfeld-grassmannian. -/
structure RanGrassmannian [IsSeparated p] (U : AffineOver B) where
  /-- The underlying point `x = q_Ran(x, P, t)` of the Ran space. -/
  pts : (ranPoints p).obj (op U)
  /-- The bundle `P`, a `𝒢`-torsor over `U ×_B X`. -/
  torsor : Scheme.Torsor 𝒢 (Over.mk (pullback.snd U.hom p))
  /-- The trivialisation `t`, given as a section of `P` on the open `U ×_B X − Γ_x`. -/
  triv :
    (ratDomain pts).toScheme ⟶ torsor.tot.left
  triv_proj :
    triv ≫ torsor.proj.left = (ratDomain pts).ι

namespace RanGrassmannian

variable [IsSeparated p]

/-- Morphisms `(x', P', t') → (x, P, t)` in `Gr_{𝒢,Ran}` lying over some `g : V ⟶ U`, with `p`
separated. The data is an equivariant map `P' → P` covering `g ×_B id` whose square is cartesian,
that is, an identification `P' ≅ (g ×_B id)^* P`. One requires `x' = g^* x`, and that `t'` be
compatible with `t` along `g ×_B id`.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
See more: fgkv-geometric-whittaker, §7.2, unnumbered (following Beilinson–Drinfeld).
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni,
rt-def-beilinson-drinfeld-grassmannian. -/
@[ext]
structure Hom {U V : AffineOver B}
    (ξ : RanGrassmannian p 𝒢 V) (ζ : RanGrassmannian p 𝒢 U) where
  /-- The underlying morphism `g : V ⟶ U` of affine `B`-schemes. -/
  base : V ⟶ U
  /-- The morphism `P' → P` between the total spaces of the bundles. -/
  tot : ξ.torsor.tot ⟶ ζ.torsor.tot
  [isModHom : IsModHom 𝒢 tot]
  isPullback :
    IsPullback tot ξ.torsor.proj ζ.torsor.proj (ranBaseChangeOver p base)
  pts_eq : (ranPoints p).map base.op ζ.pts = ξ.pts
  triv_comp :
    ∃ r : (ratDomain ξ.pts).toScheme ⟶ (ratDomain ζ.pts).toScheme,
      r ≫ (ratDomain ζ.pts).ι = (ratDomain ξ.pts).ι ≫ ranBaseChange p base ∧
        ξ.triv ≫ tot.left = r ≫ ζ.triv

attribute [instance] Hom.isModHom

variable {p 𝒢}

/-- The identity of a point `(x, P, t)`, lying over the identity of `U`.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni,
rt-def-beilinson-drinfeld-grassmannian. -/
def Hom.id {U : AffineOver B} (ξ : RanGrassmannian p 𝒢 U) :
    Hom p 𝒢 ξ ξ where
  base := 𝟙 U
  tot := 𝟙 _
  isPullback := by
    rw [ranBaseChangeOver_id]
    exact IsPullback.id_horiz _
  pts_eq := by
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  triv_comp := by
    refine ⟨𝟙 _, ?_, ?_⟩
    · rw [ranBaseChange_id, Category.id_comp, Category.comp_id]
    · rw [Over.id_left, Category.comp_id, Category.id_comp]

/-- Composition in `Gr_{𝒢,Ran}`: both the maps of test objects and the maps of bundles are
composed.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni,
rt-def-beilinson-drinfeld-grassmannian. -/
def Hom.comp {U V W : AffineOver B}
    {ξ : RanGrassmannian p 𝒢 W} {ζ : RanGrassmannian p 𝒢 V} {θ : RanGrassmannian p 𝒢 U}
    (φ : Hom p 𝒢 ξ ζ) (ψ : Hom p 𝒢 ζ θ) :
    Hom p 𝒢 ξ θ where
  base := φ.base ≫ ψ.base
  tot := φ.tot ≫ ψ.tot
  isPullback := by
    rw [ranBaseChangeOver_comp]
    exact φ.isPullback.paste_horiz ψ.isPullback
  pts_eq := by
    rw [op_comp, Functor.map_comp_apply, ψ.pts_eq]
    exact φ.pts_eq
  triv_comp := by
    obtain ⟨r, hr, hr'⟩ := φ.triv_comp
    obtain ⟨s, hs, hs'⟩ := ψ.triv_comp
    refine ⟨r ≫ s, ?_, ?_⟩
    · rw [ranBaseChange_comp, Category.assoc, hs, reassoc_of% hr]
    · rw [Over.comp_left, reassoc_of% hr', hs', Category.assoc]

variable (p 𝒢)

/-- The objects of `Gr_{𝒢,Ran}` viewed as a category fibred over affine `B`-schemes: a test object
`S` together with an element of `Gr_{𝒢,Ran}(S)`.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni,
rt-def-beilinson-drinfeld-grassmannian. -/
structure Total where
  /-- The affine `B`-scheme `S` over which the point lives. -/
  base : AffineOver B
  /-- The triple `(x, P, t)` in `Gr_{𝒢,Ran}(S)`. -/
  pt : RanGrassmannian p 𝒢 base

/-- The category structure on the total space of `Gr_{𝒢,Ran}`; it is fibred in groupoids over the
affine `B`-schemes.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni,
rt-def-beilinson-drinfeld-grassmannian. -/
instance :
    Category (Total p 𝒢) where
  Hom a b := Hom p 𝒢 a.pt b.pt
  id a := Hom.id a.pt
  comp f g := Hom.comp f g
  id_comp _ := by
    refine Hom.ext ?_ ?_
    · exact Category.id_comp _
    · exact Category.id_comp _
  comp_id _ := by
    refine Hom.ext ?_ ?_
    · exact Category.comp_id _
    · exact Category.comp_id _
  assoc _ _ _ := by
    refine Hom.ext ?_ ?_
    · exact Category.assoc _ _ _
    · exact Category.assoc _ _ _

variable [Flat 𝒢.hom] [LocallyOfFinitePresentation 𝒢.hom]

/-- The section `e_Ran : Ran → Gr_{𝒢,Ran}` sending `y` to `(y, E⁰, e)`. Here `E⁰` is the trivial
torsor, trivialised over `T ×_B X − Γ_y` by restricting its unit section; the group `𝒢 → X` is
assumed flat and locally of finite presentation.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
def unit {T : AffineOver B} (y : (ranPoints p).obj (op T)) :
    RanGrassmannian p 𝒢 T where
  pts := y
  torsor := Scheme.Torsor.trivial 𝒢 (Over.mk (pullback.snd T.hom p))
  triv := (ratDomain y).ι ≫ Scheme.Torsor.unitSection 𝒢 (Over.mk (pullback.snd T.hom p))
  triv_proj := by
    have hsec := Scheme.Torsor.unitSection_proj 𝒢 (Over.mk (pullback.snd T.hom p))
    rw [Category.assoc, hsec]
    exact Category.comp_id _

open scoped MonObj in
open MonoidalCategory CartesianMonoidalCategory in
/-- Naturality of `e_Ran`. For `h : T' ⟶ T` and `p` separated, this is the morphism
`e_Ran(h^*y) → e_Ran(y)` lying over `h`, given on trivial torsors `E⁰_{T'} → E⁰_T` by
`𝒢 ◁ (h ×_B id)`. As in `ratRestrict`, the map `h ×_B id` sends `T' ×_B X − Γ_{h^*y}` into
`T ×_B X − Γ_y`, and it is compatible with the two unit sections.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
def unitMap {T T' : AffineOver B} (h : T' ⟶ T) (y : (ranPoints p).obj (op T)) :
    Hom p 𝒢 (unit p 𝒢 ((ranPoints p).map h.op y)) (unit p 𝒢 y) where
  base := h
  tot := 𝒢 ◁ ranBaseChangeOver p h
  isModHom := by
    -- Left multiplication on the first factor commutes with any map of the second factor.
    have equivariant : ∀ {V V' : Over X} (f : V' ⟶ V),
        ((α_ 𝒢 𝒢 V').inv ≫ μ ▷ V') ≫ 𝒢 ◁ f = (𝒢 ◁ 𝒢 ◁ f) ≫ (α_ 𝒢 𝒢 V).inv ≫ μ ▷ V := by
      intro V V' f
      rw [Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc]
    exact ⟨equivariant _⟩
  isPullback := by
    -- A product projection is stable under base change along any map of the second factor.
    have cartesian : ∀ {V V' : Over X} (f : V' ⟶ V),
        IsPullback (𝒢 ◁ f) (snd 𝒢 V') (snd 𝒢 V) f := by
      intro V V' f
      have square : 𝒢 ◁ f ≫ snd 𝒢 V = snd 𝒢 V' ≫ f := whiskerLeft_snd _ _
      refine ⟨⟨square⟩, ⟨PullbackCone.IsLimit.mk square
        (fun c => lift (c.fst ≫ fst 𝒢 _) c.snd) (fun c => ?_) (fun c => lift_snd _ _)
        (fun c m hfst hsnd => ?_)⟩⟩
      · apply CartesianMonoidalCategory.hom_ext <;>
          simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd, lift_fst,
            lift_snd_assoc, c.condition]
      · have hm : m ≫ fst 𝒢 V' = c.fst ≫ fst 𝒢 V := by
          rw [← hfst, Category.assoc, whiskerLeft_fst]
        apply CartesianMonoidalCategory.hom_ext <;>
          simp only [lift_fst, lift_snd, hm, hsnd]
    exact cartesian _
  pts_eq := rfl
  triv_comp := by
    -- The unit sections are intertwined by the base change of trivial torsors.
    have hunit : lift (toUnit _ ≫ η[𝒢]) (𝟙 _) ≫ 𝒢 ◁ ranBaseChangeOver p h =
        ranBaseChangeOver p h ≫ lift (toUnit _ ≫ η[𝒢]) (𝟙 _) := by
      simp only [lift_whiskerLeft, comp_lift, comp_toUnit_assoc, Category.id_comp,
        Category.comp_id]
    -- The restriction of `h ×_B id` to the complements of the graphs.
    let r := (ratRestrict p (Over.mk ((ratDomain y).ι ≫ pullback.fst T.hom p ≫ T.hom)) h
      ⟨y, 𝟙 _, Category.id_comp _⟩).2.1
    have hr : r ≫ (ratDomain y).ι = (ratDomain ((ranPoints p).map h.op y)).ι ≫
        ranBaseChange p h := by
      change ((ranBaseChange p h).resLE _ _ _ ≫ 𝟙 _) ≫ _ = _
      rw [Category.comp_id]
      exact Scheme.Hom.resLE_comp_ι ..
    refine ⟨r, hr, ?_⟩
    change (ratDomain _).ι ≫
        (lift (toUnit (Over.mk (pullback.snd T'.hom p)) ≫ η[𝒢]) (𝟙 _)).left ≫
        (𝒢 ◁ ranBaseChangeOver p h).left =
      r ≫ (ratDomain y).ι ≫ (lift (toUnit (Over.mk (pullback.snd T.hom p)) ≫ η[𝒢]) (𝟙 _)).left
    rw [← Over.comp_left, hunit, Over.comp_left, reassoc_of% hr]
    rfl

end RanGrassmannian

/-- The `T`-points of `Gr(G)_X(k)` lying over a split point of `X^{(k),rss}`, with `p` separated:
those `(x, P, t)` in `Gr(G)_X(∞)` for which `x` consists of exactly `k` members whose graphs are
pairwise disjoint. The map `δ_k` is `toRan`. The source requires `k ≥ 1`; here `Gr(G)_X(0)` is empty.
See more: fgkv-geometric-whittaker, §7.2, unnumbered (following Beilinson–Drinfeld).
Catalogue: rt-def-beilinson-drinfeld-grassmannian. -/
structure ConfGrassmannian [IsSeparated p] (k : ℕ) (T : AffineOver B) where
  /-- The image `δ_k(x, P, t)` in `Gr(G)_X(∞)`. -/
  toRan : RanGrassmannian p 𝒢 T
  ncard_pts : toRan.pts.1.ncard = k
  disjoint : ∀ y ∈ toRan.pts.1, ∀ y' ∈ toRan.pts.1, y ≠ y' →
    ∀ s : AffineScheme.forgetToScheme.obj T.left, ranGraph y s ≠ ranGraph y' s

/-- Morphisms of `Gr(G)_X(k)` over `g : T' ⟶ T`. Since `δ_k` is fully faithful, they are the
morphisms between the images in `Gr(G)_X(∞)`.
See more: fgkv-geometric-whittaker, §7.2, unnumbered (following Beilinson–Drinfeld).
Catalogue: rt-def-beilinson-drinfeld-grassmannian. -/
abbrev ConfGrassmannian.Hom [IsSeparated p] {k : ℕ} {T T' : AffineOver B}
    (ξ : ConfGrassmannian p 𝒢 k T') (ζ : ConfGrassmannian p 𝒢 k T) : Type u :=
  RanGrassmannian.Hom p 𝒢 ξ.toRan ζ.toRan

/-- The fibre product `Gr_{𝒢,X^J} = X^J ×_{Ran(X), q_Ran} Gr_{𝒢,Ran}` on `T`-points, where `p` is
separated and `J` is a non-empty finite set: a family `(x_j) ∈ X^J(T)` together with a point of
`Gr_{𝒢,Ran}` whose image under `q_Ran` is `Δ_J(x_j) = {x_j}`.
See more: zhu-intro-affine-grassmannians, p. 46, prose, unnumbered.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
def PowGrassmannian [IsSeparated p]
    (J : Type) [Finite J] [Nonempty J] (T : AffineOver B) :=
  {w : (pointsOverPow p J).obj (op T) × RanGrassmannian p 𝒢 T //
    (powToRanPoints p J).app (op T) w.1 = w.2.pts}

/-- The ideal `⋂_{a ∈ z} I_{Γ_a}` of `Γ_z ⊆ S ×_B X`; its powers cut out the formal disc `D̂_z`. -/
def ranGraphIdeal {T : AffineOver B} (w : (ranPoints p).obj (op T)) :
    (pullback T.hom p).IdealSheafData :=
  ⨅ y ∈ w.1, (ranGraph y).ker

/-- A trivialisation of `P` on the formal disc `D̂_z` (`p` separated): compatible sections of `P`
over the infinitesimal neighbourhoods `V(I_{Γ_z}^n)`, `n ∈ ℕ`. -/
structure RanGrassmannian.FormalTrivialization [IsSeparated p] {T : AffineOver B}
    (E : Scheme.Torsor 𝒢 (Over.mk (pullback.snd T.hom p))) (w : (ranPoints p).obj (op T)) where
  /-- The `m`-th section, defined on `V(I_{Γ_w}^m)`. -/
  triv (m : ℕ) : (ranGraphIdeal p w ^ m).subscheme ⟶ E.tot.left
  triv_proj (m : ℕ) : triv m ≫ E.proj.left = (ranGraphIdeal p w ^ m).subschemeι
  triv_compat (m : ℕ) :
    Scheme.IdealSheafData.inclusion
        (Scheme.IdealSheafData.le_def.2 fun V => by
          simp only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]; exact
            Ideal.pow_le_pow_right (by omega)) ≫
      triv (m + 1) = triv m

/-- A variant of the affine Grassmannian with level structure, over the Ran space without the de Rham
step: for `f : Z → Ran` and `p` separated, a point `z ∈ Z(S)`, a point `(x, P, t)` of `Gr_{𝒢,Ran}`
with `f z ⊆ x`, and a trivialisation of `P` on the formal disc `D̂_{f z}`. The members of `x` are maps
`S → X` here. The space of the source, where they are maps `S_red → X`, is
`AlgebraicGeometry.DeRhamLevelGrassmannian`.
See also: glc-ii-kac-moody-fle, B.2.7. -/
structure LevelGrassmannian [IsSeparated p] {W : (AffineOver B)ᵒᵖ ⥤ Type u}
    (φ : W ⟶ ranPoints p) (T : AffineOver B) where
  /-- The `T`-point `z` of `W`. -/
  z : W.obj (op T)
  /-- The point `(x, P, t)` of `Gr_{𝒢,Ran}` above `x ∈ Ran(T)`. -/
  toRan : RanGrassmannian p 𝒢 T
  subset : (φ.app (op T) z).1 ⊆ toRan.pts.1
  /-- The trivialisation of `P` on `D̂_{φ z}`, i.e. the level structure. -/
  level : RanGrassmannian.FormalTrivialization p 𝒢 toRan.torsor (φ.app (op T) z)

/-- A morphism of `LevelGrassmannian` over `g : S' ⟶ S`: a morphism of the underlying points of
`Gr_{𝒢,Ran}` with `z' = g^* z`, whose `g ×_B id` carries each `V(I_{Γ_{f z'}}^n)` into
`V(I_{Γ_{f z}}^n)` and the level sections of `P'` into those of `P`. -/
@[ext]
structure LevelGrassmannian.Hom [IsSeparated p] {W : (AffineOver B)ᵒᵖ ⥤ Type u}
    {φ : W ⟶ ranPoints p} {T T' : AffineOver B}
    (ξ : LevelGrassmannian p 𝒢 φ T') (ζ : LevelGrassmannian p 𝒢 φ T) where
  /-- The morphism induced between the points of `Gr_{𝒢,Ran}`. -/
  toHom : RanGrassmannian.Hom p 𝒢 ξ.toRan ζ.toRan
  z_comp : W.map toHom.base.op ζ.z = ξ.z
  level_comp (m : ℕ) : ∃ r : (ranGraphIdeal p (φ.app (op T') ξ.z) ^ m).subscheme ⟶
      (ranGraphIdeal p (φ.app (op T) ζ.z) ^ m).subscheme,
    r ≫ (ranGraphIdeal p (φ.app (op T) ζ.z) ^ m).subschemeι =
        (ranGraphIdeal p (φ.app (op T') ξ.z) ^ m).subschemeι ≫ ranBaseChange p toHom.base ∧
      ξ.level.triv m ≫ toHom.tot.left = r ≫ ζ.level.triv m

namespace RanDiskData

variable {K S : Type u} [CommRing K] [CommRing S] [Algebra K S] {t : CurveCoordinate K S}
variable (disk : RanDiskData t) (E : DAlgCat t) (y : RanPoints (S →ₐ[K] K))

/-- A finite stage `Spec Q → L_∇(E)_y` of the space of horizontal loops at `y ∈ Ran(K)`. It is
given by a natural injective map from `Q`-points to loops over `y` that is a closed embedding: for
any loop `σ`, the locus where `σ` lifts to `Spec Q` is the vanishing locus of some ideal `J`.
See more: glc-ii-kac-moody-fle, §F.2.1.
Catalogue: rt-con-finite-stage-approximation-sect-punctured-section-space. -/
structure HorizontalLoopStage (Q : Type u) [CommRing Q] [Algebra K Q] where
  /-- The effect of `Spec Q → L_∇(E)_y` on points with values in `L`. -/
  toLoops (L : Type u) [CommRing L] [Algebra K L] : (Q →ₐ[K] L) → disk.horizontalLoops E L
  toLoops_fst (L : Type u) [CommRing L] [Algebra K L] (χ : Q →ₐ[K] L) :
    (toLoops L χ).1 = ranMap (Algebra.ofId K L) y
  toLoops_comp {L L' : Type u} [CommRing L] [Algebra K L] [CommRing L'] [Algebra K L']
    (h : L →ₐ[K] L') (χ : Q →ₐ[K] L) : toLoops L' (h.comp χ) =
      ⟨ranMap h (toLoops L χ).1,
        (disk.puncturedDiskMap h (toLoops L χ).1).mapSections E (toLoops L χ).2⟩
  injective (L : Type u) [CommRing L] [Algebra K L] : Function.Injective (toLoops L)
  isClosed (L : Type u) [CommRing L] [Algebra K L] (σ : disk.horizontalLoops E L)
    (hσ : σ.1 = ranMap (Algebra.ofId K L) y) : ∃ J : Ideal L, ∀ (L' : Type u) [CommRing L']
      [Algebra K L'] (h : L →ₐ[K] L'), (∃ ψ, toLoops L' ψ =
        ⟨ranMap h σ.1, (disk.puncturedDiskMap h σ.1).mapSections E σ.2⟩) ↔ ∀ r ∈ J, h r = 0

variable {disk E y} in
/-- The `L`-points of `Sect_∇(X−y,E)′ = Spec Q ×_{L_∇(E)_y} Sect_∇(X−y,E)`: pairs of an `L`-point
of the finite stage and a horizontal section of `E` on `X_L − y`, such that the section restricts on
`D_y − y` to the loop attached to the point.
See more: glc-ii-kac-moody-fle, §F.2.1.
Catalogue: rt-con-finite-stage-approximation-sect-punctured-section-space. -/
def SectPrime {Q : Type u} [CommRing Q] [Algebra K Q]
    (stage : HorizontalLoopStage disk E y Q) (L : Type u) [CommRing L] [Algebra K L] : Type u :=
  {w : (Q →ₐ[K] L) × disk.sectionsGen E L // stage.toLoops L w.1 = disk.restrict E L w.2}

end RanDiskData

end AlgebraicGeometry
