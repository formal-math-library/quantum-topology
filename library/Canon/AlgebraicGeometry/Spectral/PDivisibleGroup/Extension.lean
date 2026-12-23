import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.Etale
import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.Deformation
import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.ExtensionOfScalars
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Sites.SheafOfTypes
import Mathlib.GroupTheory.Torsion
import Mathlib.Topology.Instances.AddCircle.Defs

universe u

open CategoryTheory Opposite ComplementaryLemmas
open CommAlgCat (restrictScalars)

noncomputable section

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} (R₀ : R.Pi0Ring) (p : ℕ)
  [Fact p.Prime]

namespace PDivisibleGroupCat

/-- A composable pair `G₁ → G → G₂` of p-divisible groups over `R` is a short exact sequence.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 6.2.1.
Catalogue: ht-con-the-subcategory-m-ex-bt-r-of-short-exact-sequences-of-p-divi. -/
def IsShortExactSequence : ObjectProperty (ComposableArrows (PDivisibleGroupCat R₀ p) 2) :=
  fun S => IsShortExact R₀ p (S.map' 0 1) (S.map' 1 2)

/-- `M^ex_BT(R)`: short exact sequences of p-divisible groups over `R` and their equivalences.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 6.2.1.
Catalogue: ht-con-the-subcategory-m-ex-bt-r-of-short-exact-sequences-of-p-divi. -/
abbrev ShortExactSequenceGroupoid : Type (u + 1) :=
  Core (IsShortExactSequence R₀ p).FullSubcategory

/-- The map `M^ex_BT(R) → BT^p(R)^≃ × BT^p(R)^≃`, `(G₁ → G → G₂) ↦ (G₁, G₂)`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 6.2.6.
Catalogue: ht-con-space-of-extensions-of-p-divisible-groups. -/
def endpoints : ShortExactSequenceGroupoid R₀ p ⥤
    Core (PDivisibleGroupCat R₀ p) × Core (PDivisibleGroupCat R₀ p) :=
  (Functor.core ((IsShortExactSequence R₀ p).ι ⋙ (evaluation _ _).obj 0)).prod'
    (Functor.core ((IsShortExactSequence R₀ p).ι ⋙ (evaluation _ _).obj 2))

/-- `Ext(G₂, G₁) = M^ex_BT(R) ×_{BT^≃ × BT^≃} {(G₁, G₂)}`, the space of extensions of `G₂` by `G₁`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 6.2.6.
Catalogue: ht-con-space-of-extensions-of-p-divisible-groups. -/
abbrev Extension (G₂ G₁ : PDivisibleGroupCat R₀ p) : Type (u + 1) :=
  CostructuredArrow (endpoints R₀ p) (⟨G₁⟩, ⟨G₂⟩)

end PDivisibleGroupCat

/-- A torsor under `H` over `Spec A` for the finite flat topology: a finite-flat sheaf `X → Spec A`
with a fibrewise simply transitive `H`-action, with a point after a finite flat surjection.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 6.2.7.
Catalogue: ht-con-classifying-functor-bg-p-k-of-g-p-k-torsors. -/
structure FiniteFlatTorsor {k : Type u} [CommRing k] (H : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u})
    (A : CommAlgCat.{u} k) where
  /-- The sheaf `X`. -/ X : CommAlgCat.{u} k ⥤ Type u
  /-- `X → Spec A`. -/ π : X ⟶ coyoneda.obj (op A)
  /-- The action. -/ vadd (B : CommAlgCat.{u} k) : H.obj B → X.obj B → X.obj B
  zero_vadd (B) (x : X.obj B) : vadd B 0 x = x
  add_vadd (B) (g h : H.obj B) (x : X.obj B) : vadd B (g + h) x = vadd B g (vadd B h x)
  map_vadd {B B'} (f : B ⟶ B') (g : H.obj B) (x : X.obj B) :
    X.map f (vadd B g x) = vadd B' ((H.map f).hom g) (X.map f x)
  π_vadd (B) (g : H.obj B) (x : X.obj B) : π.app B (vadd B g x) = π.app B x
  existsUnique_vadd (B) (x y : X.obj B) : π.app B x = π.app B y → ∃! g, vadd B g x = y
  exists_point : ∃ (C : CommAlgCat.{u} k) (f : A ⟶ C), f.hom.toRingHom.IsFiniteFlatSurjection ∧
    ∃ x : X.obj C, π.app C x = f
  isSheaf : Presieve.IsSheaf (CommAlgCat.finiteFlatTopology k) (unopUnop _ ⋙ X)

/-- A map of torsors: an equivariant map of sheaves over `Spec A`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 6.2.7.
Catalogue: ht-con-classifying-functor-bg-p-k-of-g-p-k-torsors. -/
@[ext] structure FiniteFlatTorsor.Hom {k : Type u} [CommRing k]
    {H : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}} {A : CommAlgCat.{u} k} (T T' : FiniteFlatTorsor H A)
    where
  /-- The map. -/ φ : T.X ⟶ T'.X
  comm : φ ≫ T'.π = T.π
  map_vadd (B) (g : H.obj B) (x : T.X.obj B) : φ.app B (T.vadd B g x) = T'.vadd B g (φ.app B x)

/-- The groupoid of torsors under `H` over `Spec A`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 6.2.7.
Catalogue: ht-con-classifying-functor-bg-p-k-of-g-p-k-torsors. -/
instance {k : Type u} [CommRing k] (H : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u})
    (A : CommAlgCat.{u} k) : Category (FiniteFlatTorsor H A) where
  Hom := FiniteFlatTorsor.Hom
  id T := ⟨𝟙 _, Category.id_comp _, fun _ _ _ => rfl⟩
  comp f g := ⟨f.φ ≫ g.φ, by rw [Category.assoc, g.comm, f.comm], fun B h x => by
    change g.φ.app B (f.φ.app B _) = _; rw [f.map_vadd, g.map_vadd]; rfl⟩
  id_comp f := FiniteFlatTorsor.Hom.ext (Category.id_comp _)
  comp_id f := FiniteFlatTorsor.Hom.ext (Category.comp_id _)
  assoc f g h := FiniteFlatTorsor.Hom.ext (Category.assoc _ _ _)

namespace PDivisibleGroupCat

/-- `Ω^∞ BG[p^k](A)`: the groupoid of `G[p^k]`-torsors over `Spec A` for the finite flat topology.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 6.2.7.
Catalogue: ht-con-classifying-functor-bg-p-k-of-g-p-k-torsors. -/
abbrev ClassifyingPPow (G : PDivisibleGroupCat R₀ p) (k : ℕ) (A : CommAlgCat.{u} R₀.ring) :=
  FiniteFlatTorsor (pPowTorsion R₀ G.obj p k) A

/-- `Ω^∞ BG(A) = colim_k Ω^∞ BG[p^k](A)`: the groupoid of `G`-torsors over `Spec A` for the finite
flat topology (every one is induced from a `G[p^k]`-torsor, `G(B ⊗_A B)` being `p`-power torsion).
See more: Lurie, Elliptic Cohomology II: Orientations, p. 259, prose (following Notation 6.2.7).
Catalogue: ht-con-classifying-functor-bg-of-a-p-divisible-group-as-a-colimit-a. -/
abbrev Classifying (G : PDivisibleGroupCat R₀ p) (A : CommAlgCat.{u} R₀.ring) :=
  FiniteFlatTorsor G.obj A

end PDivisibleGroupCat

/-- `ℤ[1/p] ⊆ ℚ`, the preimage of the `p`-primary part of `ℚ/ℤ`.
See more: Lurie, Elliptic Cohomology II: Orientations, Construction 6.2.9.
Catalogue: ht-con-the-map-g-from-points-of-g-to-extensions-of-q-p-z-p-by-g-and. -/
abbrev ZInvP : AddSubgroup ℚ :=
  (AddCommGroup.primaryComponent (AddCircle (1 : ℚ)) p).comap (QuotientAddGroup.mk' _)

/-- `ℚ_p/ℤ_p = ℤ[1/p]/ℤ`, the `p`-primary part of `ℚ/ℤ`, and the projection `ℤ[1/p] → ℚ_p/ℤ_p`.
See more: Lurie, Elliptic Cohomology II: Orientations, Construction 6.2.9.
Catalogue: ht-con-the-map-g-from-points-of-g-to-extensions-of-q-p-z-p-by-g-and. -/
abbrev zInvPToQpZp : ZInvP p →+ AddCommGroup.primaryComponent (AddCircle (1 : ℚ)) p :=
  AddMonoidHom.addSubgroupComap _ _

/-- `1 ∈ ℤ[1/p]`.
See more: Lurie, Elliptic Cohomology II: Orientations, Construction 6.2.9.
Catalogue: ht-con-the-map-g-from-points-of-g-to-extensions-of-q-p-z-p-by-g-and. -/
def ZInvP.one : ZInvP p :=
  ⟨1, by
    rw [AddSubgroup.mem_comap, QuotientAddGroup.mk'_apply,
      (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples 1)]
    exact zero_mem _⟩

namespace PDivisibleGroupCat

variable {R₀ p}

/-- `ρ_G : Ω^∞G(R) → Ext(ℚ_p/ℤ_p, G)`, `q ↦ (0 → G →ι G_q →π ℚ_p/ℤ_p → 0)` (`hQ`: the constant
`ℚ_p/ℤ_p` is p-divisible). `G_q` is recorded with a map `λ : ℤ[1/p] → G_q` of extensions from
`0 → ℤ → ℤ[1/p] → ℚ_p/ℤ_p → 0`: `λ(1) = ι(q)` and `π ∘ λ` the projection. This exhibits `G_q` as
the pushout along `q : ℤ → G`, the fibre of `ℚ_p/ℤ_p → Σℤ →q ΣG` (the boundary-map construction).
See more: Lurie, Elliptic Cohomology II: Orientations, Construction 6.2.9.
Catalogue: ht-con-the-map-g-from-points-of-g-to-extensions-of-q-p-z-p-by-g-and. -/
structure ExtensionMap (G : PDivisibleGroupCat R₀ p)
    (hQ : IsClassicalPDivisibleGroup R₀ p
      (constantSheaf R₀ (ULift.{u} (AddCommGroup.primaryComponent (AddCircle (1 : ℚ)) p)))) where
  /-- `q ↦ G_q`. -/ ext : G.obj.obj (CommAlgCat.of R₀.ring R₀.ring) → Extension R₀ p ⟨_, hQ⟩ G
  /-- `λ : ℤ[1/p] → G_q`. -/
  lift (q) : constantSheaf R₀ (ULift.{u} (ZInvP p)) ⟶ ((ext q).left.of.obj.obj 1).obj
  lift_one (q) : (lift q).app _ (LocallyConstant.const _ (ULift.up (ZInvP.one p))) =
    (((ext q).hom.1.iso.inv ≫ (ext q).left.of.obj.map' 0 1).hom.app _) q
  lift_proj (q) (A : CommAlgCat.{u} R₀.ring)
    (c : LocallyConstant (PrimeSpectrum A) (ULift (ZInvP p))) :
    ((((ext q).left.of.obj.map' 1 2 ≫ (ext q).hom.2.iso.hom).hom.app A) ((lift q).app A c)) =
      c.map fun x => ULift.up (zInvPToQpZp p x.down)

/-- The points `A ↦ Hom(H|_A, µ|_A)` of the Cartier dual: families of group maps
`H(B) → µ(B)` indexed by `a : A → B`, natural in `(B, a)`.
See more: Lurie, Elliptic Cohomology II: Orientations, Corollary 6.2.5, unnumbered clause.
Catalogue: ht-def-ordinary-p-divisible-group. -/
def cartierDualPoints {k : Type u} [CommRing k] (H μ : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) :
    CommAlgCat.{u} k ⥤ Type (u + 1) where
  obj A := {φ : ∀ B : CommAlgCat.{u} k, (A ⟶ B) → (H.obj B →+ μ.obj B) //
    ∀ (B B' : CommAlgCat.{u} k) (a : A ⟶ B) (g : B ⟶ B') (x : H.obj B),
      (μ.map g).hom (φ B a x) = φ B' (a ≫ g) ((H.map g).hom x)}
  map f := TypeCat.ofHom fun φ =>
    ⟨fun B a => φ.1 B (f ≫ a), fun B B' a g x => by rw [φ.2, Category.assoc]⟩
  map_id A := ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext (funext fun B => funext fun a => by
    simp only [Category.id_comp, Subtype.coe_eta, TypeCat.ofHom_apply, id_apply])
  map_comp f g := ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext (funext fun B => funext fun a =>
    by simp only [Category.assoc, TypeCat.ofHom_apply, comp_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk])

/-- The Cartier dual of `G` is étale: `D(G[p]) = Hom(G[p], µ_p)` is corepresented by an étale
algebra (condition (3) of EC2 Proposition 2.5.2 for `G^∨`, as `(G^∨)[p] = D(G[p])`).
See more: Lurie, Elliptic Cohomology II: Orientations, Corollary 6.2.5, unnumbered clause.
Catalogue: ht-def-ordinary-p-divisible-group. -/
def HasEtaleCartierDual (G : PDivisibleGroupCat R₀ p) : Prop :=
  ∃ B : CommAlgCat.{u} R₀.ring, Algebra.Etale R₀.ring B ∧
    Nonempty (cartierDualPoints (torsion R₀ G.obj (ULift.{u} (ZMod p)))
        (EInfinityRingSpace.rootsOfUnity R₀ p) ≅
      coyoneda.obj (op B) ⋙ uliftFunctor.{u + 1})

end PDivisibleGroupCat

end EInfinityRingSpace

namespace AdicEInfinityRing

open EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} {R₀ : Type u} [CommRing R₀]

/-- A `σ₀`-tagging `(I, μ, α)` of a sequence `σ` over an adic `A`: an ideal of definition `I`,
`μ : R₀ → π₀A/I` and an isomorphism of sequences `α : (σ₀)_{π₀A/I} ≅ σ_{π₀A/I}`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 6.2.1.
Catalogue: ht-con-deformation-functor-def-0-written-b-0-of-a-short-exact-seque. -/
structure SequenceTagging (A : AdicEInfinityRing P)
    (σ₀ : ComposableArrows (CommAlgCat.{u} R₀ ⥤ AddCommGrpCat.{u}) 2)
    (σ : ComposableArrows (CommAlgCat.{u} A.pi0.ring ⥤ AddCommGrpCat.{u}) 2) where
  /-- `I`. -/ I : Ideal A.pi0.ring
  isIdealOfDefinition : IsIdealOfDefinition I
  /-- `μ`. -/ μ : R₀ →+* A.pi0.ring ⧸ I
  /-- `α`. -/ α : σ₀ ⋙ (Functor.whiskeringLeft _ _ _).obj (restrictScalars μ) ≅
    σ ⋙ (Functor.whiskeringLeft _ _ _).obj (restrictScalars (Ideal.Quotient.mk I))

namespace SequenceTagging

variable {A : AdicEInfinityRing P} {σ₀ : ComposableArrows (CommAlgCat.{u} R₀ ⥤ AddCommGrpCat.{u}) 2}
  {σ : ComposableArrows (CommAlgCat.{u} A.pi0.ring ⥤ AddCommGrpCat.{u}) 2}

/-- The `i`-th component `(I, μ, α_i)`, a `σ₀(i)`-tagging of `σ(i)`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 6.2.1.
Catalogue: ht-con-deformation-functor-def-0-written-b-0-of-a-short-exact-seque. -/
def component (t : SequenceTagging A σ₀ σ) (i : Fin 3) : Tagging A (σ₀.obj i) (σ.obj i) :=
  ⟨t.I, t.isIdealOfDefinition, t.μ, t.α.app i⟩

/-- `t ~ t'` in the colimit over ideals of definition: each component is identified.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 6.2.1.
Catalogue: ht-con-deformation-functor-def-0-written-b-0-of-a-short-exact-seque. -/
def Rel (t t' : SequenceTagging A σ₀ σ) : Prop :=
  ∀ i, Tagging.Rel (t.component i) (t'.component i)

/-- The image of a `σ₀`-tagging `(I, μ, α)` of `σ` over `A` under extension of scalars along
`φ : π₀A → π₀A'`: the `σ₀`-tagging `(J, q ∘ μ, α_{π₀A'/J})` of `σ_{A'} = Res_φ ∘ σ`, `J` an ideal
of definition of `π₀A'` containing `φ(I)` and `q : π₀A/I → π₀A'/J` induced by `φ`; its components
are `Tagging.map` of the components.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 6.2.1.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 3.1.5 (Functoriality).
Catalogue: ht-con-deformation-functor-def-0-written-b-0-of-a-short-exact-seque. -/
def map {A' : AdicEInfinityRing P} (t : SequenceTagging A σ₀ σ) (φ : A.pi0.ring →+* A'.pi0.ring)
    (J : Ideal A'.pi0.ring) (hJ : IsIdealOfDefinition J) (h : t.I.map φ ≤ J) :
    SequenceTagging A' σ₀ (σ ⋙ (Functor.whiskeringLeft _ _ _).obj (restrictScalars φ)) where
  I := J
  isIdealOfDefinition := hJ
  μ := (Ideal.quotientMap J φ (Ideal.map_le_iff_le_comap.1 h)).comp t.μ
  α := Functor.isoWhiskerLeft σ₀ ((Functor.whiskeringLeft _ _ _).mapIso
      (CommAlgCat.restrictScalarsCompIso t.μ _ _ fun _ => rfl).symm) ≪≫
    Functor.isoWhiskerRight t.α ((Functor.whiskeringLeft _ _ _).obj
      (restrictScalars (Ideal.quotientMap J φ (Ideal.map_le_iff_le_comap.1 h)))) ≪≫
    Functor.isoWhiskerLeft σ ((Functor.whiskeringLeft _ _ _).mapIso
      (CommAlgCat.restrictScalarsCompIso (Ideal.Quotient.mk t.I) _
        ((Ideal.Quotient.mk J).comp φ) fun _ => Ideal.quotientMap_mk)) ≪≫
    Functor.isoWhiskerLeft σ ((Functor.whiskeringLeft _ _ _).mapIso
      (CommAlgCat.restrictScalarsCompIso φ (Ideal.Quotient.mk J) _ fun _ => rfl).symm)

end SequenceTagging

variable (p : ℕ) [Fact p.Prime] (A : AdicEInfinityRing P)
  (σ₀ : PDivisibleGroupCat.ShortExactSequenceGroupoid (discretePi0 P R₀) p)

/-- `Def_σ₀(A) = colim_I M^ex_BT(A) ×_{M^ex_BT(π₀A/I)} Hom(R₀, π₀A/I)`, objects: a short exact
sequence `σ` over `A` with a class of `σ₀`-taggings.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 6.2.1.
Catalogue: ht-con-deformation-functor-def-0-written-b-0-of-a-short-exact-seque. -/
def ShortExactSequenceDeformation :=
  Σ σ : PDivisibleGroupCat.ShortExactSequenceGroupoid A.pi0 p,
    Quot (SequenceTagging.Rel (A := A) (σ₀ := σ₀.of.obj ⋙ ObjectProperty.ι _)
      (σ := σ.of.obj ⋙ ObjectProperty.ι _))

namespace ShortExactSequenceDeformation

variable {p A σ₀}

/-- The `i`-th term of a deformation of `σ₀`, a deformation of `σ₀(i)`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 6.2.1.
Catalogue: ht-con-deformation-functor-def-0-written-b-0-of-a-short-exact-seque. -/
def term (X : ShortExactSequenceDeformation p A σ₀) (i : Fin 3) :
    ClassicalDeformation p A (σ₀.of.obj.obj i) :=
  ⟨X.1.of.obj.obj i, Quot.map (·.component i) (fun _ _ h => h i) X.2⟩

/-- `Def_σ₀(A)` as a groupoid: a map is an isomorphism of sequences whose components are maps of
the deformations of the terms.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 6.2.1.
Catalogue: ht-con-deformation-functor-def-0-written-b-0-of-a-short-exact-seque. -/
instance : Category (ShortExactSequenceDeformation p A σ₀) where
  Hom X Y := {β : X.1 ⟶ Y.1 // ∀ i, ∃ h : X.term i ⟶ Y.term i, h.1 = β.iso.hom.hom.app i}
  id X := ⟨𝟙 X.1, fun i => ⟨𝟙 _, rfl⟩⟩
  comp f g := ⟨f.1 ≫ g.1, fun i => by
    obtain ⟨h, hh⟩ := f.2 i
    obtain ⟨h', hh'⟩ := g.2 i
    exact ⟨h ≫ h', congrArg₂ (· ≫ ·) hh hh'⟩⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (σ₀ A) in
/-- `Def_σ₀ → Def_{σ₀(i)}`, taking the `i`-th term (`i = 1`: the middle term of Prop. 6.2.2;
`i = 0`: the sub-object).
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 6.2.1.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 6.2.3.
Catalogue: ht-con-deformation-functor-def-0-written-b-0-of-a-short-exact-seque. -/
def termFunctor (i : Fin 3) :
    ShortExactSequenceDeformation p A σ₀ ⥤ ClassicalDeformation p A (σ₀.of.obj.obj i) where
  obj X := X.term i
  map f := (f.2 i).choose
  map_id X := Subtype.ext ((𝟙 X : X ⟶ X).2 i).choose_spec
  map_comp f g := Subtype.ext ((((f ≫ g).2 i).choose_spec).trans
    (congrArg₂ (· ≫ ·) (f.2 i).choose_spec.symm (g.2 i).choose_spec.symm))

variable (σ₀ A) in
/-- The forgetful functor `Def_{G₀} → Def_{G₁'}` for `σ₀ : 0 → G₁' → G₀ → G₂' → 0`: a quasi-inverse
of the middle-term equivalence `Def_σ₀ ≃ Def_{G₀}` (Prop. 6.2.2, `G₂'` étale) followed by the
sub-object functor.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 6.2.3.
Catalogue: ht-con-forgetful-functor-from-deformations-of-g-0-to-deformations-o. -/
def forgetToSub [(termFunctor A σ₀ 1).IsEquivalence] :
    ClassicalDeformation p A (σ₀.of.obj.obj 1) ⥤
      ClassicalDeformation p A (σ₀.of.obj.obj 0) :=
  (termFunctor A σ₀ 1).inv ⋙ termFunctor A σ₀ 0

end ShortExactSequenceDeformation

end AdicEInfinityRing

namespace EInfinityRingSpace.PDivisibleGroupCat

variable {P : Operad.EInfinityPair.{u}} (p : ℕ) [Fact p.Prime] {R₀ : Type u} [CommRing R₀]

/-- `G₀` over a Noetherian F-finite `F_p`-algebra `R₀` is *ordinary*: at every residue field `κ`,
`(G₀)_κ` sits in a short exact sequence `0 → G₁ → (G₀)_κ → G₂ → 0`, `G₂` étale, `(G₁)^∨` étale.
F-finite: `R₀` is a finite module over its `p`-th powers.
See more: Lurie, Elliptic Cohomology II: Orientations, Corollary 6.2.5, unnumbered clause.
Catalogue: ht-def-ordinary-p-divisible-group. -/
def IsOrdinary (G₀ : PDivisibleGroupCat (discretePi0 P R₀) p) : Prop :=
  IsNoetherianRing R₀ ∧ (p : R₀) = 0 ∧
  (∃ s : Finset R₀, ∀ x : R₀, ∃ c : R₀ → R₀, x = s.sum fun i => c i ^ p * i) ∧
  ∀ x : PrimeSpectrum R₀, ∃ (G G₁ G₂ : PDivisibleGroupCat (discretePi0 P x.asIdeal.ResidueField) p)
    (f : G₁ ⟶ G) (g : G ⟶ G₂),
    Nonempty (G.obj ≅ restrictScalars (algebraMap R₀ x.asIdeal.ResidueField) ⋙ G₀.obj) ∧
    IsShortExact _ p f g ∧ IsEtale _ p G₂ ∧ HasEtaleCartierDual G₁

end EInfinityRingSpace.PDivisibleGroupCat
