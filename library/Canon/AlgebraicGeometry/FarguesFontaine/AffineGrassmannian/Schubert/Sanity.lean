import Canon.AlgebraicGeometry.FarguesFontaine.AffineGrassmannian.Schubert
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.WithTerminal.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.CategoryTheory.Sites.Over

universe u v w

open CategoryTheory Opposite PeriodSheaf TopologicalSpace
open scoped TensorProduct

namespace AlgebraicGroup.SchubertSanity

section Torsor

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (𝒢 : Cᵒᵖ ⥤ GrpCat.{w})

/-- The trivial torsor: a presheaf of groups `𝒢` whose underlying presheaf of sets is a sheaf,
acting on itself by left translation, is a torsor under `𝒢`. -/
theorem nonempty_torsor_of_isSheaf (h : Presheaf.IsSheaf J (𝒢 ⋙ forget GrpCat)) :
    Nonempty (PresheafOfGroups.SheafTorsor J 𝒢) := by
  let inst : ∀ U, MulAction (𝒢.obj U) ((𝒢 ⋙ forget GrpCat).obj U) := fun U =>
    Monoid.toMulAction (𝒢.obj U)
  refine ⟨{ obj := 𝒢 ⋙ forget GrpCat
            isSheaf := h
            mulAction := inst
            map_smul := fun f g q => map_mul (𝒢.map f).hom g q
            isPretransitive := fun _ => ⟨fun q q' => ⟨q' * q⁻¹, inv_mul_cancel_right q' q⟩⟩
            eq_one_of_smul_eq := fun g q hq => mul_eq_right.1 hq
            locallyNonempty := fun X => ?_ }⟩
  have h1 : (Sieve.generate fun Y (_ : Y ⟶ X) => Nonempty ((𝒢 ⋙ forget GrpCat).obj (op Y)))
      (𝟙 X) := ⟨X, 𝟙 X, 𝟙 X, ⟨(1 : 𝒢.obj (op X))⟩, Category.id_comp _⟩
  rw [(Sieve.id_mem_iff_eq_top).1 h1]
  exact J.top_mem X

/-- The trivial `ℤ/2`-torsor over the one-point site. -/
theorem nonempty_sheafTorsor_punit :
    Nonempty (PresheafOfGroups.SheafTorsor (⊥ : GrothendieckTopology (Discrete PUnit.{1}))
      ((Functor.const _).obj (GrpCat.of (Multiplicative (ZMod 2))))) :=
  nonempty_torsor_of_isSheaf _ _ (Presheaf.isSheaf_bot _)

/-- Any two sections of a torsor over `U` differ by a unique element of `𝒢(U)`: a torsor is
not merely a homogeneous space, whose points may have stabilisers. -/
theorem existsUnique_smul_eq (P : PresheafOfGroups.SheafTorsor J 𝒢) {U : Cᵒᵖ}
    (q q' : P.obj.obj U) : ∃! g : 𝒢.obj U, g • q = q' := by
  obtain ⟨g, hg⟩ := (P.isPretransitive U).exists_smul_eq q q'
  refine ⟨g, hg, fun g' hg' => ?_⟩
  have h : (g⁻¹ * g') • q = q := by rw [mul_smul, hg', ← hg, inv_smul_smul]
  exact (inv_mul_eq_one.1 (P.eq_one_of_smul_eq _ _ h)).symm

/-- For the trivial topology, in which only the maximal sieves cover, a torsor has a section
over every object; the empty sheaf is not a torsor. -/
theorem nonempty_of_bot (P : PresheafOfGroups.SheafTorsor (⊥ : GrothendieckTopology C) 𝒢)
    (X : C) : Nonempty (P.obj.obj (op X)) := by
  have h := P.locallyNonempty X
  rw [GrothendieckTopology.bot_covering] at h
  obtain ⟨Y, a, _, ⟨q⟩, -⟩ := (Sieve.id_mem_iff_eq_top).2 h
  exact ⟨P.obj.map a.op q⟩

/-- The sheaf condition at work: over an object that the empty sieve covers (the empty open set
of a space, for one), a torsor has at most one section, the unique gluing of the empty family. A
presheaf with simply transitive actions that is not a sheaf fails this: the constant presheaf
`ℤ/2` acting on itself, on the one-point category with every sieve covering. -/
theorem subsingleton_of_bot_mem (P : PresheafOfGroups.SheafTorsor J 𝒢) (X : C)
    (hX : (⊥ : Sieve X) ∈ J X) : Subsingleton (P.obj.obj (op X)) := by
  have h := (isSheaf_iff_isSheaf_of_type J P.obj).1 P.isSheaf ⊥ hX
  let x : Presieve.FamilyOfElements P.obj (⊥ : Sieve X).arrows := fun _ _ hf => False.elim hf
  obtain ⟨t, -, ht⟩ := h x (fun _ _ _ _ _ _ _ hf => False.elim hf)
  refine ⟨fun a b => ?_⟩
  rw [ht a (fun _ _ hf => False.elim hf), ht b (fun _ _ hf => False.elim hf)]

/-- The sections of a torsor over `U`, if there is one, are in bijection with `𝒢(U)`: the
group acts simply transitively. -/
theorem nonempty_equiv_of_section (P : PresheafOfGroups.SheafTorsor J 𝒢) {U : Cᵒᵖ}
    (q : P.obj.obj U) : Nonempty (𝒢.obj U ≃ P.obj.obj U) :=
  ⟨Equiv.ofBijective (fun g : 𝒢.obj U => g • q) ⟨fun g g' h => by
      have h2 : (g'⁻¹ * g) • q = q := by
        rw [mul_smul]
        exact inv_smul_eq_iff.2 h
      exact (inv_mul_eq_one.1 (P.eq_one_of_smul_eq _ _ h2)).symm,
    fun q' => (P.isPretransitive U).exists_smul_eq q q'⟩⟩

/-- Over the point, with the constant group `ℤ/2`, a torsor has exactly two sections: a set
with a simply transitive action of `ℤ/2` that is not empty. -/
theorem card_sections_punit
    (P : PresheafOfGroups.SheafTorsor (⊥ : GrothendieckTopology (Discrete PUnit.{1}))
      ((Functor.const _).obj (GrpCat.of (Multiplicative (ZMod 2))))) (X : Discrete PUnit.{1}) :
    Nat.card (P.obj.obj (op X)) = 2 := by
  obtain ⟨q⟩ := nonempty_of_bot _ P X
  obtain ⟨e⟩ := nonempty_equiv_of_section _ _ P q
  rw [← Nat.card_congr e]
  change Nat.card (Multiplicative (ZMod 2)) = 2
  rw [Nat.card_eq_fintype_card]
  rfl

/-- Not a torsor: the sheaf with one section over the point. The group `ℤ/2` can only act
trivially on it, transitively but not freely, so no torsor under `ℤ/2` has it as its sheaf. -/
theorem isEmpty_iso_const_punit
    (P : PresheafOfGroups.SheafTorsor (⊥ : GrothendieckTopology (Discrete PUnit.{1}))
      ((Functor.const _).obj (GrpCat.of (Multiplicative (ZMod 2))))) :
    IsEmpty (P.obj ≅ (Functor.const _).obj PUnit.{1}) := by
  refine ⟨fun e => ?_⟩
  have h := card_sections_punit P ⟨⟨⟩⟩
  rw [Nat.card_congr (e.app (op ⟨⟨⟩⟩)).toEquiv] at h
  simp at h

/-- Not a torsor: the empty sheaf over the point, on which every group acts freely and
transitively, has no section, locally or not. -/
theorem isEmpty_iso_const_pempty
    (P : PresheafOfGroups.SheafTorsor (⊥ : GrothendieckTopology (Discrete PUnit.{1}))
      ((Functor.const _).obj (GrpCat.of (Multiplicative (ZMod 2))))) :
    IsEmpty (P.obj ≅ (Functor.const _).obj PEmpty.{1}) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨q⟩ := nonempty_of_bot _ P ⟨⟨⟩⟩
  exact PEmpty.elim (e.hom.app (op ⟨⟨⟩⟩) q)

/-- No torsor at all: for the topology on the point in which the empty sieve covers, a sheaf
has exactly one section over the point, the gluing of the empty family, and `ℤ/2` does not act
simply transitively on a set with one element. The constant presheaf `ℤ/2`, with two sections,
is not a sheaf there. -/
theorem isEmpty_sheafTorsor_top_punit :
    IsEmpty (PresheafOfGroups.SheafTorsor (⊤ : GrothendieckTopology (Discrete PUnit.{1}))
      ((Functor.const _).obj (GrpCat.of (Multiplicative (ZMod 2))))) := by
  refine ⟨fun P => ?_⟩
  have hs := subsingleton_of_bot_mem _ _ P ⟨⟨⟩⟩ trivial
  have h := (isSheaf_iff_isSheaf_of_type _ P.obj).1 P.isSheaf
    (⊥ : Sieve (⟨⟨⟩⟩ : Discrete PUnit.{1})) trivial
  obtain ⟨q, -, -⟩ := h (fun _ _ hf => False.elim hf) (fun _ _ _ _ _ _ _ hf => False.elim hf)
  obtain ⟨e⟩ := nonempty_equiv_of_section _ _ P q
  have h01 : Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd (1 : ZMod 2) :=
    e.injective (Subsingleton.elim _ _)
  exact absurd h01 (by decide)

end Torsor

noncomputable section TorsorModel

variable (X : TopCat.{0}) (T : Type) [TopologicalSpace T] [Group T] [IsTopologicalGroup T]

/-- The sheaf of groups `U ↦ C(U, T)` of continuous `T`-valued functions on `X`. -/
def continuousGroupPresheaf : (Opens X)ᵒᵖ ⥤ GrpCat.{0} where
  obj U := GrpCat.of C(U.unop, T)
  map i := GrpCat.ofHom (ContinuousMap.compMonoidHom' ((Opens.toTopCat X).map i.unop).hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The underlying presheaf of sets of `continuousGroupPresheaf` is `presheafToTop`. -/
def continuousGroupPresheafIso :
    continuousGroupPresheaf X T ⋙ forget GrpCat ≅ TopCat.presheafToTop X (TopCat.of T) :=
  NatIso.ofComponents
    (fun _ => Equiv.toIso
      { toFun := fun f => TopCat.ofHom f
        invFun := fun f => f.hom
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    (fun _ => rfl)

theorem continuousGroupPresheaf_isSheaf :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (continuousGroupPresheaf X T ⋙ forget GrpCat) :=
  (Presheaf.isSheaf_of_iso_iff (continuousGroupPresheafIso X T)).2
    (TopCat.sheafToTop (X := X) (TopCat.of T)).2

/-- The trivial torsor under the sheaf of groups `U ↦ C(U, T)` on a space `X`: the sheaf
itself, acting by left translation. -/
def trivialTorsor :
    PresheafOfGroups.SheafTorsor (Opens.grothendieckTopology X) (continuousGroupPresheaf X T) :=
  letI inst : ∀ U, MulAction ((continuousGroupPresheaf X T).obj U)
      ((continuousGroupPresheaf X T ⋙ forget GrpCat).obj U) := fun U =>
    Monoid.toMulAction ((continuousGroupPresheaf X T).obj U)
  { obj := continuousGroupPresheaf X T ⋙ forget GrpCat
    isSheaf := continuousGroupPresheaf_isSheaf X T
    mulAction := inst
    map_smul := fun f g q => map_mul ((continuousGroupPresheaf X T).map f).hom g q
    isPretransitive := fun _ => ⟨fun q q' => ⟨q' * q⁻¹, inv_mul_cancel_right q' q⟩⟩
    eq_one_of_smul_eq := fun g q hq => mul_eq_right.1 hq
    locallyNonempty := fun V => by
      have h1 : (Sieve.generate fun Y (_ : Y ⟶ V) =>
          Nonempty ((continuousGroupPresheaf X T ⋙ forget GrpCat).obj (op Y))) (𝟙 V) :=
        ⟨V, 𝟙 V, 𝟙 V, ⟨(1 : C(V, T))⟩, Category.id_comp _⟩
      rw [(Sieve.id_mem_iff_eq_top).1 h1]
      exact (Opens.grothendieckTopology X).top_mem V }

/-- The trivial `𝔾_m(𝒪)`-torsor on the real line: the site of open subsets of `ℝ`, the sheaf of
groups `U ↦ C(U, ℝˣ)` of invertible continuous functions, acting on itself by multiplication. -/
def realGmTorsor :
    PresheafOfGroups.SheafTorsor (Opens.grothendieckTopology (TopCat.of ℝ))
      (continuousGroupPresheaf (TopCat.of ℝ) ℝˣ) :=
  trivialTorsor (TopCat.of ℝ) ℝˣ

end TorsorModel

section GaloisTorsor

/-- The site of a quadratic Galois covering: the category with a terminal object `star`, the
base, and one further object, the covering, whose endomorphisms are the two elements of the
Galois group `ℤ/2`. -/
abbrev GaloisSite : Type := WithTerminal (SingleObj (Multiplicative (ZMod 2)))

/-- The covering object of the site of a quadratic Galois covering. -/
abbrev galoisCover : GaloisSite := WithTerminal.of (SingleObj.star (Multiplicative (ZMod 2)))

/-- The constant presheaf of groups `ℤ/2` on the site of a quadratic Galois covering. -/
abbrev galoisGroup : GaloisSiteᵒᵖ ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of (Multiplicative (ZMod 2)))

/-- The group `ℤ/2` acts on the maps to the covering object by composition with the
automorphisms of the covering. -/
@[instance_reducible]
def galoisAction (U : GaloisSiteᵒᵖ) :
    MulAction (galoisGroup.obj U) ((yoneda.obj galoisCover).obj U) where
  smul g f := f ≫ (show galoisCover ⟶ galoisCover from g)
  one_smul f := Category.comp_id f
  mul_smul g h f := by
    change f ≫ (show galoisCover ⟶ galoisCover from h) ≫
      (show galoisCover ⟶ galoisCover from g) = (f ≫ _) ≫ _
    exact (Category.assoc _ _ _).symm

/-- On the covering object, only the maximal sieve is dense. -/
theorem eq_top_of_mem_dense_of {a : SingleObj (Multiplicative (ZMod 2))}
    (S : Sieve (WithTerminal.of a : GaloisSite)) (hS : S ∈ GrothendieckTopology.dense _) :
    S = ⊤ := by
  obtain ⟨Z, g, hg⟩ := GrothendieckTopology.dense_covering.1 hS (𝟙 _)
  cases Z with
  | star => exact g.elim
  | of b =>
    rw [← Sieve.id_mem_iff_eq_top]
    let g' : Multiplicative (ZMod 2) := g
    let gi : Multiplicative (ZMod 2) := g'⁻¹
    have h := S.downward_closed hg (show (WithTerminal.of a : GaloisSite) ⟶ WithTerminal.of b
      from gi)
    have h2 : (show (WithTerminal.of a : GaloisSite) ⟶ WithTerminal.of b from gi) ≫ g ≫ 𝟙 _ =
        𝟙 _ := by
      rw [Category.comp_id]
      exact mul_inv_cancel g'
    rwa [h2] at h

/-- The covering object maps to every object of the site. -/
def fromGaloisCover : ∀ Z : GaloisSite, galoisCover ⟶ Z
  | WithTerminal.star => default
  | WithTerminal.of _ => 𝟙 galoisCover

/-- A dense sieve on the base contains the covering map. -/
theorem mem_of_mem_dense_star (S : Sieve (WithTerminal.star : GaloisSite))
    (hS : S ∈ GrothendieckTopology.dense _) (p : galoisCover ⟶ WithTerminal.star) : S p := by
  obtain ⟨Z, g, hg⟩ := GrothendieckTopology.dense_covering.1 hS (𝟙 _)
  have h := S.downward_closed hg (fromGaloisCover Z)
  rwa [Subsingleton.elim (fromGaloisCover Z ≫ g ≫ 𝟙 _) p] at h

/-- The presheaf of maps to the covering object is a sheaf for the dense topology: a compatible
family on a dense sieve of the base would have a member at the covering map that the
nontrivial automorphism of the covering fixes, and there is none. -/
theorem isSheaf_yoneda_galoisCover :
    Presheaf.IsSheaf (GrothendieckTopology.dense : GrothendieckTopology GaloisSite)
      (yoneda.obj galoisCover) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS
  cases X with
  | of a =>
    rw [eq_top_of_mem_dense_of S hS]
    exact Presieve.isSheafFor_top _
  | star =>
    intro x hx
    exfalso
    have hp := mem_of_mem_dense_star S hS default
    have h := hx (show galoisCover ⟶ galoisCover from Multiplicative.ofAdd (1 : ZMod 2))
      (𝟙 galoisCover) hp hp (Subsingleton.elim _ _)
    have h' : (show galoisCover ⟶ galoisCover from Multiplicative.ofAdd (1 : ZMod 2)) ≫
        x default hp = 𝟙 galoisCover ≫ x default hp := h
    rw [Category.id_comp] at h'
    exact absurd (mul_eq_left.1 (show (show Multiplicative (ZMod 2) from x default hp) *
      Multiplicative.ofAdd (1 : ZMod 2) = x default hp from h')) (by decide)

/-- The torsor of a quadratic Galois covering: on the site with a base and a covering whose
automorphism group is `ℤ/2`, with the dense topology, in which the covering map covers the
base, the sheaf of maps to the covering object is a torsor under the constant group `ℤ/2`,
acting by the automorphisms of the covering. It is the torsor of the covering `Spec ℂ → Spec ℝ`
under `ℤ/2`. -/
def galoisTorsor :
    PresheafOfGroups.SheafTorsor (GrothendieckTopology.dense : GrothendieckTopology GaloisSite)
      galoisGroup :=
  letI inst : ∀ U, MulAction (galoisGroup.obj U) ((yoneda.obj galoisCover).obj U) := galoisAction
  { obj := yoneda.obj galoisCover
    isSheaf := isSheaf_yoneda_galoisCover
    mulAction := inst
    map_smul := fun f g q => (Category.assoc f.unop q _).symm
    isPretransitive := fun U => by
      obtain ⟨X⟩ := U
      cases X with
      | star => exact ⟨fun q => q.elim⟩
      | of a =>
        refine ⟨fun q q' => ⟨(show Multiplicative (ZMod 2) from q') *
          (show Multiplicative (ZMod 2) from q)⁻¹, ?_⟩⟩
        exact inv_mul_cancel_right (show Multiplicative (ZMod 2) from q') q
    eq_one_of_smul_eq := fun {U} g q h => by
      obtain ⟨X⟩ := U
      cases X with
      | star => exact q.elim
      | of a =>
        exact mul_eq_right.1 (show (show Multiplicative (ZMod 2) from g) *
          (show Multiplicative (ZMod 2) from q) = q from h)
    locallyNonempty := fun X => by
      rw [GrothendieckTopology.dense_covering]
      intro Y f
      exact ⟨galoisCover, fromGaloisCover Y, galoisCover, 𝟙 _, fromGaloisCover Y ≫ f,
        ⟨𝟙 galoisCover⟩, Category.id_comp _⟩ }

/-- The torsor of a quadratic Galois covering has a section over the covering. -/
theorem nonempty_galoisTorsor_cover : Nonempty (galoisTorsor.obj.obj (op galoisCover)) :=
  ⟨𝟙 galoisCover⟩

/-- The torsor of a quadratic Galois covering has no section over the base, although it has
one over the covering, which covers the base: it is not trivial. Local nonemptiness does not
give a global section. -/
theorem isEmpty_galoisTorsor_star : IsEmpty (galoisTorsor.obj.obj (op WithTerminal.star)) :=
  ⟨fun q => PEmpty.elim q⟩

/-- The constant presheaf of groups `ℤ/2` on the site of a quadratic Galois covering is a sheaf
for the dense topology. -/
theorem isSheaf_galoisGroup :
    Presheaf.IsSheaf (GrothendieckTopology.dense : GrothendieckTopology GaloisSite)
      (galoisGroup ⋙ forget GrpCat) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS
  cases X with
  | of a =>
    rw [eq_top_of_mem_dense_of S hS]
    exact Presieve.isSheafFor_top _
  | star =>
    intro x hx
    let p : galoisCover ⟶ (WithTerminal.star : GaloisSite) := default
    have hp : S p := mem_of_mem_dense_star S hS p
    exact ⟨(x p hp : (galoisGroup ⋙ forget GrpCat).obj (op galoisCover)), fun Y f hf =>
      (hx (fromGaloisCover Y) (𝟙 galoisCover) hf hp (Subsingleton.elim _ _)).symm,
      fun t ht => ht p hp⟩

/-- A torsor need not have a global section: under the constant group `ℤ/2` on the site of a
quadratic Galois covering, with the dense topology, some torsor has no section over the base.
Being locally nonempty is weaker than having a section over every object. -/
theorem exists_sheafTorsor_isEmpty_star :
    ∃ P : PresheafOfGroups.SheafTorsor
      (GrothendieckTopology.dense : GrothendieckTopology GaloisSite) galoisGroup,
      IsEmpty (P.obj.obj (op WithTerminal.star)) :=
  ⟨galoisTorsor, isEmpty_galoisTorsor_star⟩

/-- Not a torsor: for the trivial topology on the same site the covering map no longer covers
the base, and the sheaf of maps to the covering object, on whose sections `ℤ/2` still acts
simply transitively, is the sheaf of no torsor: it has no section locally on the base. -/
theorem isEmpty_iso_yoneda_galoisCover_bot
    (P : PresheafOfGroups.SheafTorsor (⊥ : GrothendieckTopology GaloisSite) galoisGroup) :
    IsEmpty (P.obj ≅ yoneda.obj galoisCover) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨q⟩ := nonempty_of_bot _ P WithTerminal.star
  exact PEmpty.elim (e.hom.app (op WithTerminal.star) q)

/-- The torsor of a quadratic Galois covering is not isomorphic, even as a sheaf, to the trivial
torsor, the group `ℤ/2` acting on itself, which has two sections over the base. -/
theorem isEmpty_iso_galoisTorsor_galoisGroup :
    IsEmpty (galoisTorsor.obj ≅ galoisGroup ⋙ forget GrpCat) :=
  ⟨fun e => PEmpty.elim (e.inv.app (op WithTerminal.star) (1 : Multiplicative (ZMod 2)))⟩

end GaloisTorsor

section LoopGroup

variable {k : Type u} [Field k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
  {A C : Type u} [CommRing A] [CommRing C] [Algebra k A] (θ : A →+* C) (ξ : A)

/-- `Gr_G = LG / L⁺G`: the affine Grassmannian is the quotient of the loop group by the image
of the positive loop group. Catches `LG` or `L⁺G` evaluated on the wrong period ring.
Catalogue: nt-def-loop-group-2. -/
theorem bdRAffineGrassmannian_eq_quotient :
    BdRAffineGrassmannian G θ ξ = (loopGroup G θ ξ ⧸
      ((G.map (bdRPlusToBdR k θ ξ)).hom : positiveLoopGroup G θ →* loopGroup G θ ξ).range) :=
  rfl

/-- The image of `L⁺G` is the stabiliser of the base point of `Gr_G` under `LG`. Catches `LG` or
`L⁺G` evaluated on the wrong period ring.
Catalogue: nt-def-loop-group-2. -/
theorem smul_mk_one_eq_iff (g : loopGroup G θ ξ) :
    g • (QuotientGroup.mk 1 : BdRAffineGrassmannian G θ ξ) = QuotientGroup.mk 1 ↔
      g ∈ ((G.map (bdRPlusToBdR k θ ξ)).hom : positiveLoopGroup G θ →* loopGroup G θ ξ).range := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]

variable {θ ξ} {A' C' : Type u} [CommRing A'] [CommRing C'] [Algebra k A'] {θ' : A' →+* C'}
  {ξ' : A'}

/-- Functoriality in `U`: a map `B_dR⁺(U) → B_dR⁺(U')` with `ξ ↦ ξ'` commutes with `L⁺G → LG`.
Catches `L⁺G` taken as constant loops `G(k)` or `LG` not built on `B_dR`.
Catalogue: nt-def-loop-group-2. -/
theorem map_bdRPlusToBdR (f : BdRPlus θ →ₐ[k] BdRPlus θ')
    (hf : f (algebraMap A _ ξ) = algebraMap A' _ ξ') (h : positiveLoopGroup G θ) :
    ((G.map (CommAlgCat.ofHom (bdRMap f hf))).hom ((G.map (bdRPlusToBdR k θ ξ)).hom h) :
      loopGroup G θ' ξ') =
        (G.map (bdRPlusToBdR k θ' ξ')).hom ((G.map (CommAlgCat.ofHom f)).hom h) := by
  have key : bdRPlusToBdR k θ ξ ≫ CommAlgCat.ofHom (bdRMap f hf) =
      CommAlgCat.ofHom f ≫ bdRPlusToBdR k θ' ξ' := by
    ext x
    simp [bdRMap, IsLocalization.Away.mapₐ, IsLocalization.Away.map, IsLocalization.map_eq]
  have := congrArg (fun φ => (G.map φ).hom h) key
  simpa [Functor.map_comp] using this

end LoopGroup

section Bruhat

/-- The positive coroot `e₀ - e₁` of `GL₂`. -/
abbrev gl2Coroot : Fin 2 → ℤ := ![1, -1]

/-- The dominant cocharacters `(a, b)`, `a ≥ b`, of `GL₂`. -/
abbrev gl2Dominant : Set (Fin 2 → ℤ) := {v | v 1 ≤ v 0}

/-- `0 ≤ α` for the positive coroot `α`. Catches the reversed order (`µ' - µ` in place of
`µ - µ'`). Catalogue: nt-def-schubert-variety. -/
theorem bruhatLE_zero_coroot : BruhatLE {gl2Coroot} 0 gl2Coroot := by
  rw [BruhatLE, sub_zero]
  exact AddSubmonoid.subset_closure rfl

/-- `α ≰ 0`: the order is not symmetric. Catches the reversed order and integer (rather than
nonnegative) combinations of coroots. Catalogue: nt-def-schubert-variety. -/
theorem not_bruhatLE_coroot_zero : ¬ BruhatLE {gl2Coroot} gl2Coroot 0 := by
  intro h
  obtain ⟨n, hn⟩ := AddSubmonoid.mem_closure_singleton.1 h
  have h0 := congrFun hn 0
  simp at h0

/-- The minuscule `µ = (1, 0)` of `GL₂` is minimal: the only dominant `µ' ≤ µ` is `µ`. Catches the
reversed order. Catalogue: nt-def-schubert-variety. -/
theorem eq_of_bruhatLE_minuscule {μ' : Fin 2 → ℤ} (hd : μ' ∈ gl2Dominant)
    (h : BruhatLE {gl2Coroot} μ' ![1, 0]) : μ' = ![1, 0] := by
  obtain ⟨n, hn⟩ := AddSubmonoid.mem_closure_singleton.1 h
  have h0 := congrFun hn 0
  have h1 := congrFun hn 1
  simp at h0 h1 hd
  funext i
  fin_cases i <;> simp <;> omega

end Bruhat

section Demazure

variable {A C : Type u} [CommRing A] [CommRing C] (θ : A →+* C) (ξ : A)

/-- Degenerate case `µ = 0`: the Demazure resolution is a point (the chain is `M₀ = B_dR⁺ⁿ`).
Catches a definition without `M₀ = B_dR⁺(U)ⁿ` (chains could start at any lattice).
Catalogue: nt-con-demazure-resolution. -/
theorem demazureResolution_zero (n : ℕ) :
    Nonempty (DemazureResolution θ ξ n fun _ => 0) ∧
      Subsingleton (DemazureResolution θ ξ n fun _ => 0) := by
  have hK : (Finset.univ.sup fun _ : Fin n => (0 : ℕ)) = 0 := by simp
  have hE : ∀ i : Fin (Finset.univ.sup fun _ : Fin n => (0 : ℕ)), False := fun i => by
    have h2 : (i : ℕ) < 0 := lt_of_lt_of_eq i.2 hK
    omega
  refine ⟨⟨{ lattice := fun _ => ⊤
             lattice_zero := rfl
             lattice_succ_le := fun i => (hE i).elim
             isTorsionBy := fun i => (hE i).elim
             finite_projective_rank := fun i => (hE i).elim }⟩, ⟨?_⟩⟩
  rintro ⟨L, hL, h1, h2, h3⟩ ⟨L', hL', h1', h2', h3'⟩
  have hLL : L = L' := by
    funext i
    have h2 : (i : ℕ) < 1 := lt_of_lt_of_eq i.2 (by rw [hK])
    have hi : i = 0 := Fin.ext (by simp; omega)
    rw [hi, hL, hL']
  subst hLL
  rfl

/-- Degenerate inhabitant: `µ = 0` for `GL₂` over `θ = id_ℤ`, `ξ = 0` (a point). Catches a
definition no concrete object satisfies.
Catalogue: nt-con-demazure-resolution. -/
theorem nonempty_demazureResolution_int :
    Nonempty (DemazureResolution (RingHom.id ℤ) (0 : ℤ) 2 fun _ => 0) :=
  (demazureResolution_zero _ _ 2).1

/-- Non-instance: for `GL₁` and `µ = (1)`, when `B_dR⁺/ξ ≠ 0` the chain cannot end with
`M₁ = M₀`: the graded piece must have rank `#{j | k_j > 0} = 1`. Catches an off-by-one rank.
Catalogue: nt-con-demazure-resolution. -/
theorem demazureResolution_last_ne_top
    [Nontrivial (BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ})]
    (c : DemazureResolution θ ξ 1 fun _ => 1) : c.lattice (Fin.last _) ≠ ⊤ := by
  intro htop
  have hK : (Finset.univ.sup fun _ : Fin 1 => (1 : ℕ)) = 1 := by simp
  obtain ⟨p⟩ := PrimeSpectrum.nonempty_iff_nontrivial.2
    (inferInstance : Nontrivial (BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ}))
  have key : ∀ i : Fin (Finset.univ.sup fun _ : Fin 1 => (1 : ℕ)),
      c.lattice i.succ = ⊤ → False := by
    intro i hs
    have hi0 : (i : ℕ) = 0 := by
      have h2 : (i : ℕ) < 1 := lt_of_lt_of_eq i.2 hK
      omega
    have : Subsingleton (c.lattice i.castSucc ⧸
        (c.lattice i.succ).comap (c.lattice i.castSucc).subtype) := by
      rw [hs, Submodule.comap_top]
      simp
    let _ := (c.isTorsionBy i).module
    have h := (c.finite_projective_rank i).2.2 p
    rw [Module.rankAtStalk_eq_zero_of_subsingleton] at h
    simp [hi0] at h
  exact key ⟨0, by rw [hK]; omega⟩ (by
    rw [show (⟨0, _⟩ : Fin (Finset.univ.sup fun _ : Fin 1 => (1 : ℕ))).succ = Fin.last _ from
      Fin.ext (by simp)]
    exact htop)

end Demazure

noncomputable section DemazureModel

variable {A C : Type u} [CommRing A] [CommRing C] (θ : A →+* C) (ξ : A)

/-- The lattice `M₁ = ξ B_dR⁺ ⊕ B_dR⁺ ⊆ (B_dR⁺)²`. -/
def minusculeLattice : Submodule (BdRPlus θ) (Fin 2 → BdRPlus θ) :=
  Submodule.comap (LinearMap.proj (R := BdRPlus θ) (φ := fun _ : Fin 2 => BdRPlus θ) 0)
    (Ideal.span {algebraMap A (BdRPlus θ) ξ})

/-- The graded piece `M₀ / M₁` of the minuscule chain. -/
abbrev minusculeQuot : Type u :=
  ↥(⊤ : Submodule (BdRPlus θ) (Fin 2 → BdRPlus θ)) ⧸
    (minusculeLattice θ ξ).comap (⊤ : Submodule (BdRPlus θ) (Fin 2 → BdRPlus θ)).subtype

/-- `M₀ ⧸ M₁ ≅ B_dR⁺ ⧸ ξ` by the first coordinate, `B_dR⁺`-linearly. -/
def minusculeQuotEquiv :
    minusculeQuot θ ξ ≃ₗ[BdRPlus θ] BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ} := by
  let I := Ideal.span {algebraMap A (BdRPlus θ) ξ}
  let φ : ↥(⊤ : Submodule (BdRPlus θ) (Fin 2 → BdRPlus θ)) →ₗ[BdRPlus θ] BdRPlus θ ⧸ I :=
    I.mkQ ∘ₗ LinearMap.proj 0 ∘ₗ (⊤ : Submodule (BdRPlus θ) (Fin 2 → BdRPlus θ)).subtype
  have hker : (minusculeLattice θ ξ).comap
      (⊤ : Submodule (BdRPlus θ) (Fin 2 → BdRPlus θ)).subtype = LinearMap.ker φ := by
    ext v
    simp [φ, minusculeLattice, I, Ideal.Quotient.eq_zero_iff_mem]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨b, rfl⟩ := I.mkQ_surjective y
    exact ⟨⟨Pi.single 0 b, trivial⟩, by simp [φ]⟩
  exact (Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hsurj)

/-- The same isomorphism, linear over `B_dR⁺ ⧸ ξ` for any torsion-module structure. -/
def minusculeQuotEquivQuot
    (hM : Module.IsTorsionBySet (BdRPlus θ) (minusculeQuot θ ξ)
      ↑(Ideal.span {algebraMap A (BdRPlus θ) ξ})) :
    letI := hM.module
    minusculeQuot θ ξ ≃ₗ[BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ}]
      BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ} :=
  letI := hM.module
  { minusculeQuotEquiv θ ξ with
    map_smul' := fun r q => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [hM.mk_smul]
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_coe,
        map_smul, RingHom.id_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        Algebra.algebraMap_self] }

theorem minusculeQuot_isTorsionBySet :
    Module.IsTorsionBySet (BdRPlus θ) (minusculeQuot θ ξ)
      ↑(Ideal.span {algebraMap A (BdRPlus θ) ξ}) := by
  intro q a
  induction q using Submodule.Quotient.induction_on with
  | H v =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    simp only [minusculeLattice, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.coe_smul, LinearMap.coe_proj, Function.eval, Pi.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ a.2

theorem sup_minuscule : (Finset.univ.sup ![1, 0] : ℕ) = 1 := rfl

/-- The minuscule point of the Demazure resolution for `GL₂`, `µ = (1, 0)`, at any `(θ, ξ)`:
`M₁ = ξ B_dR⁺ ⊕ B_dR⁺ ⊆ M₀ = (B_dR⁺)²`, whose graded piece is `B_dR⁺/ξ`, free of rank one. -/
def minusculeDemazure : DemazureResolution θ ξ 2 ![1, 0] where
  lattice i := if (i : ℕ) = 0 then ⊤ else minusculeLattice θ ξ
  lattice_zero := rfl
  lattice_succ_le i := by
    obtain ⟨_ | j, hj⟩ := i
    · exact le_top
    · exact absurd hj (by rw [sup_minuscule]; omega)
  isTorsionBy i := by
    obtain ⟨_ | j, hj⟩ := i
    · exact minusculeQuot_isTorsionBySet θ ξ
    · exact absurd hj (by rw [sup_minuscule]; omega)
  finite_projective_rank i := by
    obtain ⟨_ | j, hj⟩ := i
    · show letI := (minusculeQuot_isTorsionBySet θ ξ).module
        Module.Finite (BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ})
            (minusculeQuot θ ξ) ∧
          Module.Projective (BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ})
            (minusculeQuot θ ξ) ∧
          ∀ p : PrimeSpectrum (BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ}),
            Module.rankAtStalk (minusculeQuot θ ξ) p =
              (Finset.univ.filter fun j : Fin 2 => 0 < (![1, 0] : Fin 2 → ℕ) j).card
      let _ := (minusculeQuot_isTorsionBySet θ ξ).module
      let e := minusculeQuotEquivQuot θ ξ (minusculeQuot_isTorsionBySet θ ξ)
      refine ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm, fun p => ?_⟩
      have : Nontrivial (BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ}) :=
        PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨p⟩
      rw [Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_self]
      rfl
    · exact absurd hj (by rw [sup_minuscule]; omega)

/-- `θ = ev₀ : ℚ[X] → ℚ`, the equal-characteristic analogue of Fontaine's `θ`. -/
abbrev evalZero : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom 0

/-- `B_dR⁺/ξ` is nonzero at `θ = ev₀`, `ξ = X` (it maps onto `ℚ[X]/(X) = ℚ`), so the rank
condition of `rationalMinusculeDemazure` is not vacuous. -/
instance nontrivial_bdRPlus_quot_X :
    Nontrivial (BdRPlus evalZero ⧸
      Ideal.span {algebraMap (Polynomial ℚ) (BdRPlus evalZero) Polynomial.X}) := by
  let I := RingHom.ker evalZero
  have hX : Polynomial.X ∈ I := by simp [I]
  have hI : I ≠ ⊤ := fun h => by
    have : (1 : Polynomial ℚ) ∈ I := h ▸ trivial
    simp [I] at this
  have : Nontrivial (Polynomial ℚ ⧸ I ^ 1) := by
    rw [pow_one]; exact Ideal.Quotient.nontrivial_iff.2 hI
  let ev := (AdicCompletion.evalₐ I 1).toRingHom
  have hker : Ideal.span {algebraMap (Polynomial ℚ) (BdRPlus evalZero) Polynomial.X} ≤
      RingHom.ker ev := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      Ideal.Quotient.algebraMap_eq, pow_one, Ideal.Quotient.eq_zero_iff_mem]
    exact hX
  exact RingHom.domain_nontrivial (Ideal.Quotient.lift _ ev hker)

/-- The Demazure resolution for `GL₂`, `µ = (1, 0)` (minuscule), at `θ = ev₀ : ℚ[X] → ℚ`,
`ξ = X` (so `B_dR⁺ = ℚ⟦X⟧`): the chain `M₁ = X ℚ⟦X⟧ ⊕ ℚ⟦X⟧ ⊆ M₀ = ℚ⟦X⟧²`, a minuscule
modification with graded piece `ℚ⟦X⟧/X = ℚ` of rank one.
Catalogue: nt-con-demazure-resolution. -/
def rationalMinusculeDemazure : DemazureResolution evalZero Polynomial.X 2 ![1, 0] :=
  minusculeDemazure evalZero Polynomial.X

/-- `rationalMinusculeDemazure` under a short name: the `GL₂`, `µ = (1, 0)`
chain `X ℚ⟦X⟧ ⊕ ℚ⟦X⟧ ⊆ ℚ⟦X⟧²` at `θ = ev₀`, `ξ = X`.
Catalogue: nt-con-demazure-resolution. -/
def minusculeDemazureQ : DemazureResolution evalZero Polynomial.X 2 ![1, 0] :=
  rationalMinusculeDemazure

/-- The chain of `rationalMinusculeDemazure` ends at a proper sublattice: `M₁ ≠ M₀`. -/
theorem rationalMinusculeDemazure_lattice_one_ne_top :
    rationalMinusculeDemazure.lattice 1 ≠ ⊤ := by
  intro h
  have hmem : (Pi.single 0 1 : Fin 2 → BdRPlus evalZero) ∈ minusculeLattice evalZero
      Polynomial.X := by
    have := h ▸ (Submodule.mem_top : (Pi.single 0 1 : Fin 2 → BdRPlus evalZero) ∈ ⊤)
    exact this
  have h1 : (1 : BdRPlus evalZero) ∈
      Ideal.span {algebraMap (Polynomial ℚ) (BdRPlus evalZero) Polynomial.X} := by
    simpa [minusculeLattice] using hmem
  exact one_ne_zero ((Ideal.Quotient.eq_zero_iff_mem).2 h1)

end DemazureModel

noncomputable section DemazureMinuscule

variable {A C : Type u} [CommRing A] [CommRing C] (θ : A →+* C) (ξ : A) (m : ℕ)

/-- The ideal `(ξ)` of `B_dR⁺`. -/
abbrev xiIdeal : Ideal (BdRPlus θ) := Ideal.span {algebraMap A (BdRPlus θ) ξ}

/-- Reduction mod `ξ`, `(B_dR⁺)ᵐ → (B_dR⁺/ξ)ᵐ`. -/
def reduceMod : (Fin m → BdRPlus θ) →ₗ[BdRPlus θ] (Fin m → BdRPlus θ ⧸ xiIdeal θ ξ) :=
  LinearMap.pi fun i => (xiIdeal θ ξ).mkQ ∘ₗ LinearMap.proj i

theorem reduceMod_apply (v : Fin m → BdRPlus θ) (i : Fin m) :
    reduceMod θ ξ m v i = Ideal.Quotient.mk _ (v i) := rfl

theorem reduceMod_surjective : Function.Surjective (reduceMod θ ξ m) := by
  intro w
  choose v hv using fun i => Ideal.Quotient.mk_surjective (w i)
  exact ⟨v, funext fun i => hv i⟩

variable {θ ξ m}

/-- The lattice `M₁ = π⁻¹ N` of a submodule `N ⊆ (B_dR⁺/ξ)ᵐ`. -/
def latticeOf (N : Submodule (BdRPlus θ ⧸ xiIdeal θ ξ) (Fin m → BdRPlus θ ⧸ xiIdeal θ ξ)) :
    Submodule (BdRPlus θ) (Fin m → BdRPlus θ) :=
  (N.restrictScalars (BdRPlus θ)).comap (reduceMod θ ξ m)

/-- The reduction `π(M)` of a lattice. -/
def reductionOf (M : Submodule (BdRPlus θ) (Fin m → BdRPlus θ)) :
    Submodule (BdRPlus θ ⧸ xiIdeal θ ξ) (Fin m → BdRPlus θ ⧸ xiIdeal θ ξ) where
  carrier := reduceMod θ ξ m '' M
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, M.add_mem ha hb, map_add _ _ _⟩
  zero_mem' := ⟨0, M.zero_mem, map_zero _⟩
  smul_mem' := by
    rintro r _ ⟨a, ha, rfl⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
    refine ⟨b • a, M.smul_mem b ha, funext fun i => ?_⟩
    simp [reduceMod_apply]

theorem reductionOf_latticeOf (N : Submodule (BdRPlus θ ⧸ xiIdeal θ ξ)
    (Fin m → BdRPlus θ ⧸ xiIdeal θ ξ)) : reductionOf (latticeOf N) = N := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · intro hw
    obtain ⟨v, rfl⟩ := reduceMod_surjective θ ξ m w
    exact ⟨v, hw, rfl⟩

theorem latticeOf_reductionOf (M : Submodule (BdRPlus θ) (Fin m → BdRPlus θ))
    (hM : LinearMap.ker (reduceMod θ ξ m) ≤ M) : latticeOf (reductionOf (ξ := ξ) M) = M := by
  ext v
  constructor
  · rintro ⟨w, hw, he⟩
    have : v - w ∈ LinearMap.ker (reduceMod θ ξ m) := by
      rw [LinearMap.mem_ker, map_sub, he, sub_self]
    simpa using M.add_mem (hM this) hw
  · intro hv
    exact ⟨v, hv, rfl⟩

/-- Kernel of reduction lies in `M` when `M₀ / M` is `ξ`-torsion. -/
theorem ker_reduceMod_le (M : Submodule (BdRPlus θ) (Fin m → BdRPlus θ))
    (hT : Module.IsTorsionBySet (BdRPlus θ)
      (↥(⊤ : Submodule (BdRPlus θ) (Fin m → BdRPlus θ)) ⧸
        M.comap (⊤ : Submodule (BdRPlus θ) (Fin m → BdRPlus θ)).subtype) ↑(xiIdeal θ ξ)) :
    LinearMap.ker (reduceMod θ ξ m) ≤ M := by
  intro w hw
  have hw' : ∀ i, w i ∈ xiIdeal θ ξ := fun i => by
    have := congrFun hw i
    rwa [reduceMod_apply, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem] at this
  choose c hc using fun i => Ideal.mem_span_singleton'.1 (hw' i)
  have h := @hT (Submodule.Quotient.mk ⟨c, trivial⟩)
    ⟨algebraMap A (BdRPlus θ) ξ, Ideal.mem_span_singleton_self _⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
  have : w = algebraMap A (BdRPlus θ) ξ • c := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, hc i]
  rw [this]
  exact h

theorem isTorsionBySet_latticeOf (N : Submodule (BdRPlus θ ⧸ xiIdeal θ ξ)
    (Fin m → BdRPlus θ ⧸ xiIdeal θ ξ)) :
    Module.IsTorsionBySet (BdRPlus θ)
      (↥(⊤ : Submodule (BdRPlus θ) (Fin m → BdRPlus θ)) ⧸
        (latticeOf N).comap (⊤ : Submodule (BdRPlus θ) (Fin m → BdRPlus θ)).subtype)
      ↑(xiIdeal θ ξ) := by
  intro q a
  induction q using Submodule.Quotient.induction_on with
  | H v =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    show reduceMod θ ξ m (a.1 • v.1) ∈ N
    have : reduceMod θ ξ m (a.1 • v.1) = 0 := funext fun i => by
      rw [reduceMod_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ a.2
    rw [this]
    exact N.zero_mem

/-- `M₀ / π⁻¹N ≅ (B_dR⁺/ξ)ᵐ / N`, `B_dR⁺`-linearly. -/
def quotEquiv (N : Submodule (BdRPlus θ ⧸ xiIdeal θ ξ) (Fin m → BdRPlus θ ⧸ xiIdeal θ ξ)) :
    (↥(⊤ : Submodule (BdRPlus θ) (Fin m → BdRPlus θ)) ⧸
        (latticeOf N).comap (⊤ : Submodule (BdRPlus θ) (Fin m → BdRPlus θ)).subtype) ≃ₗ[BdRPlus θ]
      (Fin m → BdRPlus θ ⧸ xiIdeal θ ξ) ⧸ N := by
  let φ : ↥(⊤ : Submodule (BdRPlus θ) (Fin m → BdRPlus θ)) →ₗ[BdRPlus θ]
      (Fin m → BdRPlus θ ⧸ xiIdeal θ ξ) ⧸ N :=
    { toFun := fun v => Submodule.Quotient.mk (reduceMod θ ξ m v.1)
      map_add' := fun v w => by simp
      map_smul' := fun r v => by
        rw [Submodule.coe_smul, map_smul, Submodule.Quotient.mk_smul]
        rfl }
  have hker : (latticeOf N).comap (⊤ : Submodule (BdRPlus θ) (Fin m → BdRPlus θ)).subtype =
      LinearMap.ker φ := by
    ext v
    simp [φ, latticeOf, Submodule.Quotient.mk_eq_zero]
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨v, rfl⟩ := reduceMod_surjective θ ξ m w
    exact ⟨⟨v, trivial⟩, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hsurj)

/-- The same, linear over `B_dR⁺/ξ` for any torsion-module structure. -/
def quotEquivQuot (N : Submodule (BdRPlus θ ⧸ xiIdeal θ ξ) (Fin m → BdRPlus θ ⧸ xiIdeal θ ξ))
    (hT : Module.IsTorsionBySet (BdRPlus θ)
      (↥(⊤ : Submodule (BdRPlus θ) (Fin m → BdRPlus θ)) ⧸
        (latticeOf N).comap (⊤ : Submodule (BdRPlus θ) (Fin m → BdRPlus θ)).subtype)
      ↑(xiIdeal θ ξ)) :
    letI := hT.module
    (↥(⊤ : Submodule (BdRPlus θ) (Fin m → BdRPlus θ)) ⧸
        (latticeOf N).comap (⊤ : Submodule (BdRPlus θ) (Fin m → BdRPlus θ)).subtype)
      ≃ₗ[BdRPlus θ ⧸ xiIdeal θ ξ] (Fin m → BdRPlus θ ⧸ xiIdeal θ ξ) ⧸ N :=
  letI := hT.module
  { quotEquiv N with
    map_smul' := fun r q => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [hT.mk_smul]
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_coe,
        map_smul, RingHom.id_apply]
      obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (quotEquiv N q)
      rw [← hw, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul]
      congr 1 }

variable {V : Type u} [AddCommGroup V] [Module (BdRPlus θ) V]

/-- The graded-piece condition of `DemazureResolution`: `P / Q` finite projective over `B_dR⁺/ξ`
of rank `r` at every prime. -/
def GoodPiece (P Q : Submodule (BdRPlus θ) V)
    (hT : Module.IsTorsionBySet (BdRPlus θ) (↥P ⧸ Q.comap P.subtype) ↑(xiIdeal θ ξ)) (r : ℕ) :
    Prop :=
  letI := hT.module
  Module.Finite (BdRPlus θ ⧸ xiIdeal θ ξ) (↥P ⧸ Q.comap P.subtype) ∧
    Module.Projective (BdRPlus θ ⧸ xiIdeal θ ξ) (↥P ⧸ Q.comap P.subtype) ∧
    ∀ p : PrimeSpectrum (BdRPlus θ ⧸ xiIdeal θ ξ), Module.rankAtStalk (↥P ⧸ Q.comap P.subtype) p = r

theorem isTorsionBySet_congr {P Q P' Q' : Submodule (BdRPlus θ) V} (hP : P = P') (hQ : Q = Q')
    (hT : Module.IsTorsionBySet (BdRPlus θ) (↥P ⧸ Q.comap P.subtype) ↑(xiIdeal θ ξ)) :
    Module.IsTorsionBySet (BdRPlus θ) (↥P' ⧸ Q'.comap P'.subtype) ↑(xiIdeal θ ξ) := by
  subst hP hQ
  exact hT

theorem goodPiece_congr {P Q P' Q' : Submodule (BdRPlus θ) V} (hP : P = P') (hQ : Q = Q')
    {r r' : ℕ} (hr : r = r')
    (hT : Module.IsTorsionBySet (BdRPlus θ) (↥P ⧸ Q.comap P.subtype) ↑(xiIdeal θ ξ))
    (hT' : Module.IsTorsionBySet (BdRPlus θ) (↥P' ⧸ Q'.comap P'.subtype) ↑(xiIdeal θ ξ)) :
    GoodPiece P Q hT r → GoodPiece P' Q' hT' r' := by
  subst hP hQ hr
  exact id

theorem goodPiece_latticeOf_iff
    (N : Submodule (BdRPlus θ ⧸ xiIdeal θ ξ) (Fin m → BdRPlus θ ⧸ xiIdeal θ ξ))
    (hT : Module.IsTorsionBySet (BdRPlus θ)
      (↥(⊤ : Submodule (BdRPlus θ) (Fin m → BdRPlus θ)) ⧸
        (latticeOf N).comap (⊤ : Submodule (BdRPlus θ) (Fin m → BdRPlus θ)).subtype)
      ↑(xiIdeal θ ξ)) :
    GoodPiece ⊤ (latticeOf N) hT 1 ↔
      Module.Projective (BdRPlus θ ⧸ xiIdeal θ ξ) ((Fin m → BdRPlus θ ⧸ xiIdeal θ ξ) ⧸ N) ∧
        ∀ p : PrimeSpectrum (BdRPlus θ ⧸ xiIdeal θ ξ),
          Module.rankAtStalk ((Fin m → BdRPlus θ ⧸ xiIdeal θ ξ) ⧸ N) p = 1 := by
  let _ := hT.module
  let e := quotEquivQuot N hT
  constructor
  · rintro ⟨-, hP, hr⟩
    exact ⟨Module.Projective.of_equiv e,
      fun p => (congrFun (Module.rankAtStalk_eq_of_equiv e) p).symm.trans (hr p)⟩
  · rintro ⟨hP, hr⟩
    exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm,
      fun p => (congrFun (Module.rankAtStalk_eq_of_equiv e) p).trans (hr p)⟩

theorem sup_single (n : ℕ) : Finset.univ.sup (Pi.single 0 1 : Fin (n + 1) → ℕ) = 1 := by
  refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.le_sup_of_le (Finset.mem_univ 0) ?_)
  · rcases eq_or_ne j 0 with rfl | hj <;> simp [*]
  · simp

theorem card_single (n : ℕ) :
    (Finset.univ.filter fun j => (0 : ℕ) < (Pi.single 0 1 : Fin (n + 1) → ℕ) j).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨0, Finset.ext fun j => ?_⟩
  rcases eq_or_ne j 0 with rfl | hj <;> simp [*]

theorem demazureResolution_ext {n : ℕ} {μ : Fin n → ℕ} {c c' : DemazureResolution θ ξ n μ}
    (h : c.lattice = c'.lattice) : c = c' := by
  cases c
  cases c'
  subst h
  rfl

variable (θ ξ) in
/-- The lattice side of Lemma 19.3.3: for `µ = (1, 0, …, 0)` a point `M₁ ⊆ M₀ = B_dR⁺ⁿ⁺¹` of the
Demazure resolution is the same as its reduction `N = M₁ / ξ M₀ ⊆ (B_dR⁺/ξ)ⁿ⁺¹` with projective
quotient of rank one everywhere (`M₁ = π⁻¹ N`). -/
def demazureMinusculeEquiv (n : ℕ) :
    DemazureResolution θ ξ (n + 1) (Pi.single 0 1) ≃
      {N : Submodule (BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ})
          (Fin (n + 1) → BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ}) //
        Module.Projective (BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ})
            ((Fin (n + 1) → BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ}) ⧸ N) ∧
          ∀ p : PrimeSpectrum (BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ}),
            Module.rankAtStalk
            ((Fin (n + 1) → BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ}) ⧸ N) p = 1} where
  toFun c :=
    let i0 : Fin (Finset.univ.sup (Pi.single 0 1 : Fin (n + 1) → ℕ)) :=
      ⟨0, by rw [sup_single]; omega⟩
    let i1 : Fin (Finset.univ.sup (Pi.single 0 1 : Fin (n + 1) → ℕ) + 1) :=
      ⟨1, by rw [sup_single]; omega⟩
    have hP : c.lattice i0.castSucc = ⊤ :=
      (congrArg c.lattice (Fin.ext (by simp [i0]))).trans c.lattice_zero
    have hQ : c.lattice i0.succ = c.lattice i1 := congrArg c.lattice (Fin.ext rfl)
    have hT := isTorsionBySet_congr hP hQ (c.isTorsionBy i0)
    have hM := latticeOf_reductionOf _ (ker_reduceMod_le _ hT)
    ⟨reductionOf (c.lattice i1), (goodPiece_latticeOf_iff _ (isTorsionBySet_congr rfl hM.symm hT)).1
      (goodPiece_congr hP (hQ.trans hM.symm) (card_single n) (c.isTorsionBy i0) _
        (c.finite_projective_rank i0))⟩
  invFun N :=
    { lattice := fun j => if (j : ℕ) = 0 then ⊤ else latticeOf N.1
      lattice_zero := if_pos (by simp)
      lattice_succ_le := fun i => by
        obtain ⟨_ | j, hj⟩ := i
        · exact le_top
        · exact absurd hj (by rw [sup_single]; omega)
      isTorsionBy := fun i => by
        obtain ⟨_ | j, hj⟩ := i
        · exact isTorsionBySet_latticeOf N.1
        · exact absurd hj (by rw [sup_single]; omega)
      finite_projective_rank := fun i => by
        obtain ⟨_ | j, hj⟩ := i
        · exact goodPiece_congr rfl rfl (card_single n).symm _ _
            ((goodPiece_latticeOf_iff N.1 (isTorsionBySet_latticeOf N.1)).2 N.2)
        · exact absurd hj (by rw [sup_single]; omega) }
  left_inv c := by
    apply demazureResolution_ext
    funext j
    obtain ⟨_ | _ | j, hj⟩ := j
    · exact c.lattice_zero.symm
    · exact latticeOf_reductionOf _ (ker_reduceMod_le _ (isTorsionBySet_congr
        ((congrArg c.lattice (Fin.ext (by simp))).trans c.lattice_zero)
        (congrArg c.lattice (Fin.ext rfl))
        (c.isTorsionBy ⟨0, by rw [sup_single]; omega⟩)))
    · exact absurd hj (by rw [sup_single]; omega)
  right_inv N := Subtype.ext (reductionOf_latticeOf N.1)

/-- Test (Lemma 19.3.3, lattice side): for `µ = (1, 0, …, 0)` the Demazure resolution for
`GL_{n+1}` is the Grassmannian of rank-one projective quotients of `(B_dR⁺/ξ)ⁿ⁺¹`, i.e. `ℙⁿ`, the
source's `Gr^µ`. Catches a wrong rank (rank `0` pieces), a chain not starting at `B_dR⁺ⁿ⁺¹`
(`M₀` free) and a missing `ξ M₀ ⊆ M₁` (then `M₁` is not determined by its reduction).
Catalogue: nt-con-demazure-resolution. -/
theorem test_demazure_minuscule (n : ℕ) :
    Nonempty (DemazureResolution θ ξ (n + 1) (Pi.single 0 1) ≃
      {N : Submodule (BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ})
          (Fin (n + 1) → BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ}) //
        Module.Projective (BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ})
            ((Fin (n + 1) → BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ}) ⧸ N) ∧
          ∀ p : PrimeSpectrum (BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ}),
            Module.rankAtStalk
            ((Fin (n + 1) → BdRPlus θ ⧸ Ideal.span {algebraMap A (BdRPlus θ) ξ}) ⧸ N) p = 1}) :=
  ⟨demazureMinusculeEquiv θ ξ n⟩

end DemazureMinuscule

noncomputable section LoopGroupGm

/-- `𝔾_m = Res_{k/k} 𝔾_m` as a group functor `A ↦ (k ⊗_k A)ˣ`. -/
abbrev gm (k : Type u) [Field k] : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat

/-- `k ⊗_k -` is naturally the identity. -/
theorem lid_map {k R S : Type u} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (x : k ⊗[k] R) :
    Algebra.TensorProduct.lid k S (Algebra.TensorProduct.map (AlgHom.id k k) f x) =
      f (Algebra.TensorProduct.lid k R x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `𝔾_m` preserves injective maps. -/
theorem gm_map_injective {k : Type u} [Field k] {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (hf : Function.Injective f.hom) : Function.Injective ((gm k).map f).hom := by
  intro u v h
  have h' : Algebra.TensorProduct.map (AlgHom.id k k) f.hom u.val =
      Algebra.TensorProduct.map (AlgHom.id k k) f.hom v.val := congrArg Units.val h
  apply Units.ext
  apply (Algebra.TensorProduct.lid k R).injective
  apply hf
  rw [← lid_map, ← lid_map, h']

variable {k : Type u} [Field k] {A C : Type u} [CommRing A] [CommRing C] [Algebra k A]

/-- For `G = 𝔾_m` and `ξ` a nonzerodivisor of `B_dR⁺(U)`, `L⁺G(U) → LG(U)` is injective
(`B_dR⁺ ⊆ B_dR⁺[1/ξ]`). Catches `LG` or `L⁺G` on the wrong period ring and a map
`L⁺G → LG` that is not `G(B_dR⁺ → B_dR)`.
Catalogue: nt-def-loop-group-2. -/
theorem positiveLoopGroup_gm_injective (θ : A →+* C) (ξ : A)
    (hξ : algebraMap A (BdRPlus θ) ξ ∈ nonZeroDivisors (BdRPlus θ)) :
    Function.Injective ((((gm k).map (bdRPlusToBdR k θ ξ)).hom :
      positiveLoopGroup (gm k) θ → loopGroup (gm k) θ ξ)) := by
  apply gm_map_injective
  exact IsLocalization.injective (M := Submonoid.powers (algebraMap A (BdRPlus θ) ξ)) (BdR θ ξ)
    (Submonoid.powers_le.2 hξ)

/-- `ξ = X` is a nonzerodivisor of `B_dR⁺ = ℚ⟦X⟧` at `θ = ev₀`. -/
theorem X_mem_nonZeroDivisors :
    algebraMap (Polynomial ℚ) (BdRPlus evalZero) Polynomial.X ∈
      nonZeroDivisors (BdRPlus evalZero) := by
  have hI : RingHom.ker evalZero = Ideal.span {Polynomial.X} := by
    rw [Polynomial.ker_evalRingHom, map_zero, sub_zero]
  have hpow : ∀ n, RingHom.ker evalZero ^ n = Ideal.span {Polynomial.X ^ n} := fun n => by
    rw [hI, Ideal.span_singleton_pow]
  rw [mem_nonZeroDivisors_iff_right]
  intro a ha
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ a
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [AdicCompletion.evalₐ_mk, map_zero, Ideal.Quotient.eq_zero_iff_mem]
  have h1 := congrArg (AdicCompletion.evalₐ (RingHom.ker evalZero) (n + 1)) ha
  rw [map_mul, map_zero, AdicCompletion.evalₐ_mk, AlgHom.commutes, Ideal.Quotient.algebraMap_eq,
    ← map_mul, Ideal.Quotient.eq_zero_iff_mem, hpow, Ideal.mem_span_singleton, pow_succ] at h1
  have h2 : s.val (n + 1) ∈ RingHom.ker evalZero ^ n := by
    rw [hpow, Ideal.mem_span_singleton]
    exact (mul_dvd_mul_iff_right Polynomial.X_ne_zero).1 h1
  have h3 := AdicCompletion.AdicCauchySequence.mk_eq_mk (I := RingHom.ker evalZero)
    (Nat.le_succ n) s
  rw [Submodule.Quotient.eq, smul_eq_mul, Ideal.mul_top] at h3
  simpa using sub_mem h2 h3

/-- `LG ≠ L⁺G` by value: for `G = 𝔾_m` at `θ = ev₀ : ℚ[X] → ℚ`, `ξ = X` (`B_dR⁺ = ℚ⟦X⟧`), the
point `ξ ∈ LG(U) = ℚ((X))ˣ` is not in the image of `L⁺G(U) = ℚ⟦X⟧ˣ`. Catches `LG = L⁺G`, under
which `Gr_G` would be a point.
Catalogue: nt-def-loop-group-2. -/
theorem xiUnit_not_mem_range :
    (xiUnit ℚ evalZero Polynomial.X : loopGroup (gm ℚ) evalZero Polynomial.X) ∉
      Set.range (((gm ℚ).map (bdRPlusToBdR ℚ evalZero Polynomial.X)).hom :
        positiveLoopGroup (gm ℚ) evalZero → loopGroup (gm ℚ) evalZero Polynomial.X) := by
  rintro ⟨u, hu⟩
  set ξ' := algebraMap (Polynomial ℚ) (BdRPlus evalZero) Polynomial.X
  have hval : Algebra.TensorProduct.map (AlgHom.id ℚ ℚ)
      (bdRPlusToBdR ℚ evalZero Polynomial.X).hom u.val =
      (xiUnit ℚ evalZero Polynomial.X).val := congrArg Units.val hu
  have hb := congrArg (Algebra.TensorProduct.lid ℚ (BdR evalZero Polynomial.X)) hval
  rw [lid_map] at hb
  have hx : Algebra.TensorProduct.lid ℚ (BdR evalZero Polynomial.X)
      (xiUnit ℚ evalZero Polynomial.X).val = algebraMap _ (BdR evalZero Polynomial.X) ξ' := by
    simp [xiUnit, ξ']
  rw [hx] at hb
  have hinj : Function.Injective (algebraMap (BdRPlus evalZero) (BdR evalZero Polynomial.X)) :=
    IsLocalization.injective (M := Submonoid.powers ξ') (BdR evalZero Polynomial.X)
      (Submonoid.powers_le.2 X_mem_nonZeroDivisors)
  have heq : Algebra.TensorProduct.lid ℚ (BdRPlus evalZero) u.val = ξ' := hinj hb
  have hunit : IsUnit ξ' := heq ▸ (u.isUnit.map (Algebra.TensorProduct.lid ℚ (BdRPlus evalZero)))
  exact (Ideal.Quotient.nontrivial_iff.1 inferInstance) (Ideal.span_singleton_eq_top.2 hunit)

end LoopGroupGm

section Convolution

variable {k : Type u} [Field k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
  {A C : Type u} [CommRing A] [CommRing C] [Algebra k A] (θ : A →+* C) (ξ : A)

/-- Degenerate case `m = 0`: the convolution Grassmannian is a point. Catches a carrier that is
not a quotient of `LGᵐ`. Catalogue: nt-def-convolution-affine-grassmannian. -/
theorem subsingleton_convolution_zero :
    Subsingleton (ConvolutionAffineGrassmannian G θ ξ 0) :=
  ⟨by rintro ⟨a⟩ ⟨b⟩; exact congrArg _ (Subsingleton.elim a b)⟩

/-- `m = 1`: the convolution Grassmannian is `Gr_G`, by `(g₁) ↦ g₁ L⁺G`. Catches the opposite
(left) action `g ↦ h g`, which gives `L⁺G \ LG`.
Catalogue: nt-def-convolution-affine-grassmannian. -/
theorem exists_equiv_convolution_one :
    ∃ e : ConvolutionAffineGrassmannian G θ ξ 1 ≃ BdRAffineGrassmannian G θ ξ,
      ∀ g, e (Quot.mk _ g) = QuotientGroup.mk (g 0) := by
  refine ⟨{ toFun := Quot.lift
              (fun g => (QuotientGroup.mk (g 0) : BdRAffineGrassmannian G θ ξ)) ?_
            invFun := fun y => Quotient.liftOn' y (fun a => Quot.mk _ fun _ => a) ?_
            left_inv := ?_
            right_inv := ?_ }, fun _ => rfl⟩
  · rintro g g' ⟨h, hh⟩
    show (QuotientGroup.mk (g 0) : BdRAffineGrassmannian G θ ξ) = QuotientGroup.mk (g' 0)
    rw [hh 0, QuotientGroup.eq]
    exact ⟨h 0, by simp⟩
  · intro a b hab
    obtain ⟨h0, hh0⟩ := QuotientGroup.leftRel_apply.1 hab
    exact Quot.sound ⟨fun _ => h0, fun i => by fin_cases i; simp [hh0]⟩
  · rintro ⟨g⟩
    show Quot.mk _ (fun _ => g 0) = Quot.mk _ g
    exact congrArg _ (funext fun i => by fin_cases i; rfl)
  · intro y
    induction y using QuotientGroup.induction_on
    rfl

/-- `m = 2`: the convolution map `(g₁, g₂) ↦ g₁ g₂ L⁺G` to `Gr_G` is well defined. Catches the
untwisted action `gᵢ ↦ gᵢ hᵢ` (the product `Gr_G²`) and the opposite action.
Catalogue: nt-def-convolution-affine-grassmannian. -/
theorem exists_convolution_map_two :
    ∃ F : ConvolutionAffineGrassmannian G θ ξ 2 → BdRAffineGrassmannian G θ ξ,
      ∀ g, F (Quot.mk _ g) = QuotientGroup.mk (g 0 * g 1) := by
  refine ⟨Quot.lift (fun g => (QuotientGroup.mk (g 0 * g 1) : BdRAffineGrassmannian G θ ξ)) ?_,
    fun _ => rfl⟩
  rintro g g' ⟨h, hh⟩
  show (QuotientGroup.mk (g 0 * g 1) : BdRAffineGrassmannian G θ ξ) =
    QuotientGroup.mk (g' 0 * g' 1)
  have e1 : (Fin.castSucc (1 : Fin 2) : Fin 3) = Fin.succ 0 := rfl
  rw [hh 0, hh 1, QuotientGroup.eq, e1, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
  refine ⟨h 1, ?_⟩
  simp only [map_one, inv_one, one_mul]
  group

end Convolution

section OfBase

/-- At the positive coroots of a base `b`, `BruhatLE` is the dominance order of `b`
(`RootPairing.Base.DominanceLE`). Catches a Bruhat order not built from `Φ`-combinations.
Catalogue: nt-def-schubert-variety. -/
theorem dominanceLE_iff_bruhatLE {ιP R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ιP R M N} (b : P.Base)
    (m l : N) : b.DominanceLE m l ↔ BruhatLE (P.coroot '' {i | b.IsPos i}) m l :=
  Iff.rfl

/-- `µ' ≤ µ` iff `µ - µ'` is a finitely supported `ℕ`-combination of the elements of `Φ`.
Catches an order with integer (rather than nonnegative) coefficients.
Catalogue: nt-def-schubert-variety. -/
theorem bruhatLE_iff_exists_finsupp {Λ : Type*} [AddCommGroup Λ] (Φ : Set Λ) (μ' μ : Λ) :
    BruhatLE Φ μ' μ ↔ ∃ n : Φ →₀ ℕ, μ - μ' = n.sum fun α c => c • (α : Λ) := by
  have h := AddSubmonoid.mem_closure_range_iff (f := (Subtype.val : Φ → Λ)) (x := μ - μ')
  rwa [Subtype.range_coe] at h

variable {k : Type u} [Field k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})

/-- An additive `ι : Λ → Hom(𝔾_m, G)` sends `0` to the trivial cocharacter. -/
theorem cocharacter_zero_app {Λ : Type*} [AddCommGroup Λ]
    (ι : Λ → (AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G))
    (hι : ∀ (μ ν : Λ) (S : CommAlgCat.{u} k) t,
      ((ι (μ + ν)).app S).hom t = ((ι μ).app S).hom t * ((ι ν).app S).hom t)
    (S : CommAlgCat.{u} k) (t : (AlgebraicTorus.weilRestrictionGm (F := k) k ⋙
      forget₂ CommGrpCat GrpCat).obj S) : ((ι 0).app S).hom t = 1 := by
  have h := hι 0 0 S t
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- An additive `ι : Λ → Hom(𝔾_m, G)` sends `-µ` to the inverse cocharacter. -/
theorem cocharacter_neg_app {Λ : Type*} [AddCommGroup Λ]
    (ι : Λ → (AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G))
    (hι : ∀ (μ ν : Λ) (S : CommAlgCat.{u} k) t,
      ((ι (μ + ν)).app S).hom t = ((ι μ).app S).hom t * ((ι ν).app S).hom t)
    (μ : Λ) (S : CommAlgCat.{u} k) (t : (AlgebraicTorus.weilRestrictionGm (F := k) k ⋙
      forget₂ CommGrpCat GrpCat).obj S) : ((ι (-μ)).app S).hom t = (((ι μ).app S).hom t)⁻¹ := by
  have h := hι μ (-μ) S t
  rw [add_neg_cancel, cocharacter_zero_app G ι hι] at h
  exact eq_inv_of_mul_eq_one_right h.symm

variable {A C : Type u} [CommRing A] [CommRing C] [Algebra k A] (θ : A →+* C) (ξ : A)

/-- The sign dictionary: for additive `ι`, the cell of `ι µ` (Caraiani–Scholze's
`L⁺G µ(ξ)⁻¹ L⁺G`) is the orbit of `ι(-µ)(ξ)`, the source's cell of `-µ`. Catches a cell that
drops the inverse.
Catalogue: nt-def-schubert-variety. -/
theorem schubertCell_eq_range_neg {Λ : Type*} [AddCommGroup Λ]
    (ι : Λ → (AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G))
    (hι : ∀ (μ ν : Λ) (S : CommAlgCat.{u} k) t,
      ((ι (μ + ν)).app S).hom t = ((ι μ).app S).hom t * ((ι ν).app S).hom t) (μ : Λ) :
    schubertCell G θ ξ (ι μ) = Set.range fun h : G.obj (CommAlgCat.of k (BdRPlus θ)) =>
      (QuotientGroup.mk ((G.map (bdRPlusToBdR k θ ξ)).hom h *
        ((ι (-μ)).app (CommAlgCat.of k (BdR θ ξ))).hom (xiUnit k θ ξ)) :
          BdRAffineGrassmannian G θ ξ) := by
  rw [schubertCell]
  congr 1
  funext h
  have e := cocharacter_neg_app G ι hι μ (CommAlgCat.of k (BdR θ ξ)) (xiUnit k θ ξ)
  rw [e]

end OfBase

section DemazureOfKer

variable {A C : Type u} [CommRing A] [CommRing C] {θ : A →+* C} {ξ : A}

/-- The lattice lemma: `ξⁱ B_dR⁺(U)ⁿ ⊆ Mᵢ` along every chain (from `ξ Mᵢ ⊆ Mᵢ₊₁`). Catches a
torsion clause on the wrong ideal.
Catalogue: nt-con-demazure-resolution. -/
theorem pow_smul_mem_lattice {n : ℕ} {μ : Fin n → ℕ} (c : DemazureResolution θ ξ n μ) :
    ∀ (i : ℕ) (hi : i < Finset.univ.sup μ + 1) (v : Fin n → BdRPlus θ),
      (algebraMap A (BdRPlus θ) ξ) ^ i • v ∈ c.lattice ⟨i, hi⟩
  | 0, _, v => by
    rw [show (⟨0, _⟩ : Fin (Finset.univ.sup μ + 1)) = 0 from rfl, c.lattice_zero]
    exact Submodule.mem_top
  | i + 1, hi, v => by
    have hv := pow_smul_mem_lattice c i (by omega) v
    let j : Fin (Finset.univ.sup μ) := ⟨i, by omega⟩
    have ht := @c.isTorsionBy j (Submodule.Quotient.mk ⟨_, hv⟩)
      ⟨algebraMap A (BdRPlus θ) ξ, Ideal.mem_span_singleton_self _⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at ht
    rw [pow_succ', mul_smul]
    exact ht

/-- `B_dR⁺/ξ` is nonzero at `θ = ev₀` for every generator `ξ` of `ker θ`. -/
theorem nontrivial_bdRPlus_quot_of_ker (ξ : Polynomial ℚ)
    (hξ : Ideal.span {ξ} = RingHom.ker evalZero) :
    Nontrivial (BdRPlus evalZero ⧸
      Ideal.span {algebraMap (Polynomial ℚ) (BdRPlus evalZero) ξ}) := by
  have hX : Ideal.span {ξ} = Ideal.span {Polynomial.X} := by
    rw [hξ, Polynomial.ker_evalRingHom, map_zero, sub_zero]
  have h : Ideal.span {algebraMap (Polynomial ℚ) (BdRPlus evalZero) ξ} =
      Ideal.span {algebraMap (Polynomial ℚ) (BdRPlus evalZero) Polynomial.X} := by
    rw [← Set.image_singleton, ← Ideal.map_span, hX, Ideal.map_span, Set.image_singleton]
  rw [h]
  infer_instance

/-- For `r` a non-zero-divisor, `(R/r)ᵏ` has projective dimension `< 2` over `R`
(`0 → Rᵏ → Rᵏ → (R/r)ᵏ → 0`). -/
theorem hasProjectiveDimensionLT_two_pi_quot {R : Type u} [CommRing R] {r : R}
    (hr : r ∈ nonZeroDivisors R) (k : ℕ) :
    HasProjectiveDimensionLT (ModuleCat.of R (Fin k → R ⧸ Ideal.span {r})) 2 := by
  let f : (Fin k → R) →ₗ[R] (Fin k → R) := r • LinearMap.id
  let g : (Fin k → R) →ₗ[R] (Fin k → R ⧸ Ideal.span {r}) :=
    LinearMap.compLeft (Submodule.mkQ (Ideal.span {r})) (Fin k)
  have hfg : g ∘ₗ f = 0 := LinearMap.ext fun x => funext fun i =>
    (Submodule.Quotient.mk_eq_zero _).2
      (Ideal.mul_mem_right (x i) _ (Ideal.mem_span_singleton_self r))
  let S : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (ModuleCat.hom_ext hfg)
  have hS : S.ShortExact := by
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      have hy : ∀ i, ∃ a, a * r = x i := fun i =>
        Ideal.mem_span_singleton'.1 ((Submodule.Quotient.mk_eq_zero _).1 (congr_fun hx i))
      choose y hy using hy
      exact ⟨y, funext fun i => (mul_comm r (y i)).trans (hy i)⟩
    · rw [ModuleCat.mono_iff_injective]
      intro x y hxy
      funext i
      have h := congr_fun hxy i
      change r * x i = r * y i at h
      rw [← sub_eq_zero, ← mul_sub, mul_comm] at h
      exact sub_eq_zero.1 (mem_nonZeroDivisors_iff_right.1 hr _ h)
    · rw [ModuleCat.epi_iff_surjective]
      intro x
      choose y hy using fun i => Submodule.Quotient.mk_surjective _ (x i)
      exact ⟨y, funext hy⟩
  have h₁ : HasProjectiveDimensionLT S.X₁ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.1 inferInstance
  have h₂ : HasProjectiveDimensionLT S.X₂ 2 :=
    hasProjectiveDimensionLT_of_ge _ 1 2 (by omega)
  exact hS.hasProjectiveDimensionLT_X₃ 1 h₁ h₂

/-- For `r` a non-zero-divisor, `N ≤ M` with `M` finite projective and `M / N` finite projective
over `R/r`: `N` is finite projective (projective dimension of `M / N` is `< 2`). -/
theorem lattice_finite_projective_of_quot {R V : Type u} [CommRing R] [AddCommGroup V]
    [Module R V] {r : R} (hr : r ∈ nonZeroDivisors R) {M N : Submodule R V} (hNM : N ≤ M)
    (h : Module.IsTorsionBySet R (M ⧸ N.comap M.subtype) ↑(Ideal.span {r}))
    (hMf : Module.Finite R M) (hMp : Module.Projective R M)
    (hfin : letI := h.module; Module.Finite (R ⧸ Ideal.span {r}) (M ⧸ N.comap M.subtype))
    (hproj : letI := h.module;
      Module.Projective (R ⧸ Ideal.span {r}) (M ⧸ N.comap M.subtype)) :
    Module.Finite R N ∧ Module.Projective R N := by
  let := h.module
  have hQ : HasProjectiveDimensionLT (ModuleCat.of R (M ⧸ N.comap M.subtype)) 2 := by
    obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' (R ⧸ Ideal.span {r}) (M ⧸ N.comap M.subtype)
    obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
    have := hasProjectiveDimensionLT_two_pi_quot hr k
    exact Retract.hasProjectiveDimensionLT
      { i := ModuleCat.ofHom (s.restrictScalars R), r := ModuleCat.ofHom (p.restrictScalars R),
        retract := ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.congr_fun hs x) } 2
  let S : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (ModuleCat.ofHom (N.comap M.subtype).subtype)
      (ModuleCat.ofHom (N.comap M.subtype).mkQ)
      (ModuleCat.hom_ext (LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).2 x.2))
  have hS : S.ShortExact := by
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      exact ⟨⟨x, (Submodule.Quotient.mk_eq_zero _).1 hx⟩, rfl⟩
    · rw [ModuleCat.mono_iff_injective]
      exact Subtype.val_injective
    · rw [ModuleCat.epi_iff_surjective]
      exact Submodule.mkQ_surjective _
  have hX₂ : Projective S.X₂ := (IsProjective.iff_projective (R := R) M).1 hMp
  have hN' : Module.Projective R (N.comap M.subtype) :=
    (IsProjective.iff_projective _).2 (projective_iff_hasProjectiveDimensionLT_one.2
      ((hS.hasProjectiveDimensionLT_X₃_iff 0 hX₂).1 hQ))
  let e : N.comap M.subtype ≃ₗ[R] N := Submodule.comapSubtypeEquivOfLe hNM
  refine ⟨?_, Module.Projective.of_equiv e⟩
  have : Module.FinitePresentation R (R ⧸ Ideal.span {r}) :=
    Module.finitePresentation_of_surjective (Submodule.mkQ (Ideal.span {r}))
      (Submodule.mkQ_surjective _)
      (by rw [Submodule.ker_mkQ]; exact ⟨{r}, by rw [Finset.coe_singleton]⟩)
  have : Module.FinitePresentation (R ⧸ Ideal.span {r}) (M ⧸ N.comap M.subtype) :=
    Module.finitePresentation_of_projective _ _
  have : Module.FinitePresentation R (M ⧸ N.comap M.subtype) :=
    Module.FinitePresentation.trans R _ (R ⧸ Ideal.span {r})
  have hfg := Module.FinitePresentation.fg_ker (N.comap M.subtype).mkQ
    (Submodule.mkQ_surjective _)
  rw [Submodule.ker_mkQ] at hfg
  have : Module.Finite R (N.comap M.subtype) := Module.Finite.iff_fg.2 hfg
  exact Module.Finite.equiv e

/-- A nonzero `ξ` with `ξ² = 0` generating `ker θ` has image in `B_dR⁺(U)` that is not a
non-zero-divisor (`B_dR⁺(U) → A/(ker θ)² = A` keeps `ξ`). -/
theorem algebraMap_notMem_nonZeroDivisors_of_mul_self {θ : A →+* C} {ξ : A}
    (hξ : Ideal.span {ξ} = RingHom.ker θ) (hne : ξ ≠ 0) (hsq : ξ * ξ = 0) :
    algebraMap A (BdRPlus θ) ξ ∉ nonZeroDivisors (BdRPlus θ) := by
  intro hreg
  have h0 : algebraMap A (BdRPlus θ) ξ = 0 :=
    mem_nonZeroDivisors_iff_right.1 hreg _ (by rw [← map_mul, hsq, map_zero])
  have h2 := congr_arg (AdicCompletion.evalₐ (RingHom.ker θ) 2) h0
  rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    AdicCompletion.evalₐ_of, map_zero, Ideal.Quotient.eq_zero_iff_mem, ← hξ,
    Ideal.span_singleton_pow, pow_two, hsq, Ideal.mem_span_singleton, zero_dvd_iff] at h2
  exact hne h2

/-- `X ≠ 0` in `ℚ[X]/(X²)`. -/
theorem mk_X_ne_zero_dualNumbers :
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ 2 : Polynomial ℚ)}) Polynomial.X ≠ 0 := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro h
  have h1 := h 1 (by norm_num)
  rw [Polynomial.coeff_X_one] at h1
  exact one_ne_zero h1

/-- `X · X = 0` in `ℚ[X]/(X²)`. -/
theorem mk_X_mul_self_dualNumbers :
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X ^ 2 : Polynomial ℚ)}) Polynomial.X *
      Ideal.Quotient.mk _ Polynomial.X = 0 := by
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← pow_two]
  exact Ideal.mem_span_singleton_self _

/-- Each `Mᵢ` of a chain is finite projective over `B_dR⁺(U)` when the image of `ξ` is a
non-zero-divisor (induction on `i`, from `M₀ = B_dR⁺(U)ⁿ`). -/
theorem demazureLattice_finite_projective {n : ℕ} {μ : Fin n → ℕ}
    (c : DemazureResolution θ ξ n μ)
    (hreg : algebraMap A (BdRPlus θ) ξ ∈ nonZeroDivisors (BdRPlus θ)) :
    ∀ (i : ℕ) (hi : i < Finset.univ.sup μ + 1),
      Module.Finite (BdRPlus θ) (c.lattice ⟨i, hi⟩) ∧
        Module.Projective (BdRPlus θ) (c.lattice ⟨i, hi⟩)
  | 0, hi => by
    rw [show (⟨0, hi⟩ : Fin (Finset.univ.sup μ + 1)) = 0 from rfl, c.lattice_zero]
    exact ⟨Module.Finite.equiv Submodule.topEquiv.symm,
      Module.Projective.of_equiv Submodule.topEquiv.symm⟩
  | i + 1, hi => by
    have ih := demazureLattice_finite_projective c hreg i (by omega)
    let j : Fin (Finset.univ.sup μ) := ⟨i, by omega⟩
    exact lattice_finite_projective_of_quot hreg (c.lattice_succ_le j) (c.isTorsionBy j) ih.1
      ih.2 (c.finite_projective_rank j).1 (c.finite_projective_rank j).2.1

/-- Probe (the tie of `ξ` to `θ`): for `GL₁`, `µ = (1)`, at `θ = ev₀ : ℚ[X] → ℚ` and every
generator `ξ` of `ker θ`, no chain ends at `M₁ = M₀`. False for a free `ξ`: at `ξ = 1` the
chain `M₁ = M₀ = ⊤` is one.
Catalogue: nt-con-demazure-resolution. -/
theorem demazureResolutionOfKer_last_ne_top :
    ∀ (ξ : Polynomial ℚ) hξ hreg hθ
      (c : DemazureResolutionOfKer (Polynomial.evalRingHom (0 : ℚ)) ξ hξ hreg hθ 1 fun _ => 1),
      c.toDemazureResolution.lattice (Fin.last _) ≠ ⊤ := by
  intro ξ hξ _ _ c
  have := nontrivial_bdRPlus_quot_of_ker ξ hξ
  exact demazureResolution_last_ne_top _ _ c.toDemazureResolution

/-- The lattice lemma under the tie: when the image of `ξ` in `B_dR⁺(U)` is a non-zero-divisor,
each `Mᵢ` of a Demazure chain is a finite projective `B_dR⁺(U)`-module containing
`ξⁱ B_dR⁺(U)ⁿ`, so a lattice. False without the non-zero-divisor: at `A = ℚ[X]/(X²)`,
`θ = ev₀`, `ξ = X` the chain `M₁ = ξ B_dR⁺ ⊆ M₀` has `M₁ ≅ ℚ`, not projective.
Catalogue: nt-con-demazure-resolution. -/
theorem demazureResolutionOfKer_lattice_finite_projective {hξ : Ideal.span {ξ} = RingHom.ker θ}
    {hreg : algebraMap A (BdRPlus θ) ξ ∈ nonZeroDivisors (BdRPlus θ)}
    {hθ : Function.Surjective θ} {n : ℕ} {μ : Fin n → ℕ}
    (c : DemazureResolutionOfKer θ ξ hξ hreg hθ n μ) (i : Fin (Finset.univ.sup μ + 1)) :
    Module.Finite (BdRPlus θ) (c.toDemazureResolution.lattice i) ∧
      Module.Projective (BdRPlus θ) (c.toDemazureResolution.lattice i) ∧
      ∀ v : Fin n → BdRPlus θ,
        (algebraMap A (BdRPlus θ) ξ) ^ (i : ℕ) • v ∈ c.toDemazureResolution.lattice i :=
  ⟨(demazureLattice_finite_projective c.toDemazureResolution hreg i i.2).1,
    (demazureLattice_finite_projective c.toDemazureResolution hreg i i.2).2,
    pow_smul_mem_lattice c.toDemazureResolution i i.2⟩

/-- Probe (the non-zero-divisor clause of the tie): at `A = ℚ[X]/(X²)` and `ξ = X`, for every
`θ : A → ℚ` there is no Demazure chain for `GL₁`, `µ = (1)`: the image of `ξ` in `B_dR⁺` is
nonzero with square zero. False without the clause: at `θ = ev₀` the chain `M₁ = ξ B_dR⁺ ⊆ M₀`
is one.
Catalogue: nt-con-demazure-resolution. -/
theorem demazureResolutionOfKer_isEmpty_dualNumbers :
    ∀ (θ : Polynomial ℚ ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial ℚ)} →+* ℚ) hξ hreg hθ,
      IsEmpty (DemazureResolutionOfKer θ (Ideal.Quotient.mk _ Polynomial.X) hξ hreg hθ 1
        fun _ => 1) := by
  intro θ hξ hreg _
  exact ⟨fun _ => algebraMap_notMem_nonZeroDivisors_of_mul_self hξ mk_X_ne_zero_dualNumbers
    mk_X_mul_self_dualNumbers hreg⟩

/-- The Demazure resolution for `GL₂`, `µ = (1, 0)`, at `θ = ev₀ : ℚ[X] → ℚ` (onto) and its
generator `ξ = X` of `ker θ` (a non-zero-divisor of `ℚ⟦X⟧`): the chain `X ℚ⟦X⟧ ⊕ ℚ⟦X⟧ ⊆ ℚ⟦X⟧²`
of `minusculeDemazureQ`.
Catalogue: nt-con-demazure-resolution. -/
noncomputable def minusculeDemazureOfKer : DemazureResolutionOfKer evalZero Polynomial.X
    (by rw [Polynomial.ker_evalRingHom, map_zero, sub_zero]) X_mem_nonZeroDivisors
    (fun c => ⟨Polynomial.C c, Polynomial.eval_C⟩) 2 ![1, 0] :=
  ⟨minusculeDemazureQ⟩

end DemazureOfKer

end AlgebraicGroup.SchubertSanity

namespace CategoryTheory.PresheafOfGroups.SheafTorsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {𝒢 : Cᵒᵖ ⥤ GrpCat.{w}}

/-- For `𝒢` a `J`-sheaf of groups and `Q` a `J`-sheaf with an action of `𝒢` compatible with
restriction, the fields `isPretransitive`, `eq_one_of_smul_eq` and `locallyNonempty` of
`SheafTorsor` hold iff every `X` has a covering sieve on whose members `Y` the restriction of `Q`
to `Over Y` is `𝒢`-equivariantly isomorphic to `𝒢` restricted to `Over Y`, acting on itself by
left translation. The forward way needs no sheaf condition; the backward way glues the local
translations with the sheaf condition on `𝒢` and compares sections with that on `Q`. -/
theorem iff_locallyIsoSelf (h𝒢 : Presheaf.IsSheaf J (𝒢 ⋙ forget GrpCat))
    (Q : Cᵒᵖ ⥤ Type w) (hQ : Presheaf.IsSheaf J Q) [∀ U, MulAction (𝒢.obj U) (Q.obj U)]
    (map_smul : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (g : 𝒢.obj U) (q : Q.obj U),
      Q.map f (g • q) = (𝒢.map f).hom g • Q.map f q) :
    ((∀ U, MulAction.IsPretransitive (𝒢.obj U) (Q.obj U)) ∧
      (∀ (U : Cᵒᵖ) (g : 𝒢.obj U) (q : Q.obj U), g • q = q → g = 1) ∧
      ∀ X : C, Sieve.generate (fun Y _ => Nonempty (Q.obj (op Y))) ∈ J X) ↔
    ∀ X : C, ∃ S ∈ J X, ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f →
      ∃ e : (Over.forget Y).op ⋙ 𝒢 ⋙ forget GrpCat ≅ (Over.forget Y).op ⋙ Q,
        ∀ (Z : (Over Y)ᵒᵖ) (g a : 𝒢.obj (op (unop Z).left)),
          e.hom.app Z (g * a) = g • (id (e.hom.app Z a) : Q.obj (op (unop Z).left)) := by
  rw [isSheaf_iff_isSheaf_of_type] at h𝒢 hQ
  constructor
  · rintro ⟨htr, hfree, hne⟩ X
    refine ⟨_, hne X, fun Y f hf => ?_⟩
    obtain ⟨Y', a, b, ⟨q₀⟩, -⟩ := hf
    let q : Q.obj (op Y) := Q.map a.op q₀
    have hbij : ∀ Z : (Over Y)ᵒᵖ, Function.Bijective
        (fun g : 𝒢.obj (op (unop Z).left) => g • Q.map (unop Z).hom.op q) := by
      intro Z
      refine ⟨fun g g' hg => ?_, fun p => (htr _).exists_smul_eq _ p⟩
      have h : (g'⁻¹ * g) • Q.map (unop Z).hom.op q = Q.map (unop Z).hom.op q := by
        rw [mul_smul]
        exact inv_smul_eq_iff.2 hg
      exact (inv_mul_eq_one.1 (hfree _ _ _ h)).symm
    refine ⟨NatIso.ofComponents (fun Z => Equiv.toIso (Equiv.ofBijective _ (hbij Z))) ?_,
      fun Z g a => by exact mul_smul g a (Q.map (unop Z).hom.op q)⟩
    intro Z Z' φ
    ext (g : 𝒢.obj (op (unop Z).left))
    change (𝒢.map φ.unop.left.op).hom g • Q.map (unop Z').hom.op q =
      Q.map φ.unop.left.op (g • Q.map (unop Z).hom.op q)
    rw [map_smul, ← Functor.map_comp_apply Q (unop Z).hom.op φ.unop.left.op, ← op_comp,
      Over.w]
  · intro H
    have loc : ∀ {Y : C}
        (e : (Over.forget Y).op ⋙ 𝒢 ⋙ forget GrpCat ≅ (Over.forget Y).op ⋙ Q),
        (∀ (Z : (Over Y)ᵒᵖ) (g a : 𝒢.obj (op (unop Z).left)),
          e.hom.app Z (g * a) = g • (id (e.hom.app Z a) : Q.obj (op (unop Z).left))) →
        Nonempty (Q.obj (op Y)) ∧
          ∀ q q' : Q.obj (op Y), ∃! g : 𝒢.obj (op Y), g • q = q' := by
      intro Y e he
      let Z₀ : (Over Y)ᵒᵖ := op (Over.mk (𝟙 Y))
      let E : 𝒢.obj (op Y) → Q.obj (op Y) := e.hom.app Z₀
      have hE : ∀ q : Q.obj (op Y), ∃ a : 𝒢.obj (op Y), E a = q := fun q =>
        ⟨e.inv.app Z₀ q, Iso.inv_hom_id_app_apply e Z₀ q⟩
      have hE' : ∀ a a' : 𝒢.obj (op Y), E a = E a' → a = a' := fun a a' h =>
        (e.app Z₀).toEquiv.injective h
      have heq : ∀ g a : 𝒢.obj (op Y), E (g * a) = g • E a := fun g a => he Z₀ g a
      refine ⟨⟨E 1⟩, fun q q' => ?_⟩
      obtain ⟨a, rfl⟩ := hE q
      obtain ⟨a', rfl⟩ := hE q'
      refine ⟨a' * a⁻¹, ?_, fun g hg => ?_⟩
      · change (a' * a⁻¹) • E a = E a'
        rw [← heq, inv_mul_cancel_right]
      · have hg : g • E a = E a' := hg
        rw [← heq] at hg
        rw [← hE' _ _ hg, mul_inv_cancel_right]
    refine ⟨fun U => ⟨fun q q' => ?_⟩, fun U g q hgq => ?_, fun X => ?_⟩
    · obtain ⟨X⟩ := U
      obtain ⟨S, hS, hSe⟩ := H X
      have hu : ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → ∃! g : 𝒢.obj (op Y),
          g • Q.map f.op q = Q.map f.op q' := fun Y f hf => by
        obtain ⟨e, he⟩ := hSe f hf
        exact (loc e he).2 _ _
      let y : ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → 𝒢.obj (op Y) :=
        fun Y f hf => (hu f hf).exists.choose
      have hy : ∀ ⦃Y : C⦄ (f : Y ⟶ X) (hf : S f), y f hf • Q.map f.op q = Q.map f.op q' :=
        fun Y f hf => (hu f hf).exists.choose_spec
      let x : Presieve.FamilyOfElements (𝒢 ⋙ forget GrpCat) S.arrows := y
      have hc : x.Compatible := by
        rw [Presieve.compatible_iff_sieveCompatible]
        intro Y Z f g hf
        refine (hu (g ≫ f) (S.downward_closed hf g)).unique (hy _ (S.downward_closed hf g)) ?_
        change (𝒢.map g.op).hom (y f hf) • Q.map (g ≫ f).op q = Q.map (g ≫ f).op q'
        rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ← map_smul, hy f hf]
      obtain ⟨t, ht, -⟩ := h𝒢 S hS x hc
      refine ⟨t, (hQ S hS).isSeparatedFor.ext fun Y f hf => ?_⟩
      rw [map_smul, ← hy f hf]
      congr 1
      exact ht f hf
    · obtain ⟨X⟩ := U
      obtain ⟨S, hS, hSe⟩ := H X
      refine (h𝒢 S hS).isSeparatedFor.ext fun Y f hf => ?_
      obtain ⟨e, he⟩ := hSe f hf
      change (𝒢.map f.op).hom g = (𝒢.map f.op).hom 1
      rw [map_one]
      obtain ⟨-, huq⟩ := loc e he
      refine (huq (Q.map f.op q) (Q.map f.op q)).unique ?_ (one_smul _ _)
      rw [← map_smul, hgq]
    · obtain ⟨S, hS, hSe⟩ := H X
      refine J.superset_covering (fun Y f hf => ?_) hS
      obtain ⟨e, he⟩ := hSe f hf
      exact Sieve.le_generate _ _ f (loc e he).1

/-- Every torsor under a `J`-sheaf of groups `𝒢` is `J`-locally `𝒢`-equivariantly isomorphic to
`𝒢` acting on itself by left translation: on the members `Y` of a covering sieve of each `X`, the
restriction of `P` to `Over Y` is that of `𝒢`. This is the source's wording of a cohomological
torsor. -/
theorem locallyIsoSelf (h𝒢 : Presheaf.IsSheaf J (𝒢 ⋙ forget GrpCat)) (P : SheafTorsor J 𝒢)
    (X : C) : ∃ S ∈ J X, ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f →
      ∃ e : (Over.forget Y).op ⋙ 𝒢 ⋙ forget GrpCat ≅ (Over.forget Y).op ⋙ P.obj,
        ∀ (Z : (Over Y)ᵒᵖ) (g a : 𝒢.obj (op (unop Z).left)),
          e.hom.app Z (g * a) = g • (id (e.hom.app Z a) : P.obj.obj (op (unop Z).left)) :=
  (iff_locallyIsoSelf h𝒢 P.obj P.isSheaf P.map_smul).1
    ⟨P.isPretransitive, fun _ => P.eq_one_of_smul_eq, P.locallyNonempty⟩ X

/-- Conversely, a `J`-sheaf `Q` with an action of the `J`-sheaf of groups `𝒢` compatible with
restriction that is `J`-locally `𝒢`-equivariantly isomorphic to `𝒢` acting on itself by left
translation is a torsor: the action is simply transitive on the sections over every object,
also where `Q` has no global trivialisation, and `Q` is locally nonempty. -/
def ofLocallyIsoSelf (h𝒢 : Presheaf.IsSheaf J (𝒢 ⋙ forget GrpCat)) (Q : Cᵒᵖ ⥤ Type w)
    (hQ : Presheaf.IsSheaf J Q) [inst : ∀ U, MulAction (𝒢.obj U) (Q.obj U)]
    (map_smul : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (g : 𝒢.obj U) (q : Q.obj U),
      Q.map f (g • q) = (𝒢.map f).hom g • Q.map f q)
    (H : ∀ X : C, ∃ S ∈ J X, ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f →
      ∃ e : (Over.forget Y).op ⋙ 𝒢 ⋙ forget GrpCat ≅ (Over.forget Y).op ⋙ Q,
        ∀ (Z : (Over Y)ᵒᵖ) (g a : 𝒢.obj (op (unop Z).left)),
          e.hom.app Z (g * a) = g • (id (e.hom.app Z a) : Q.obj (op (unop Z).left))) :
    SheafTorsor J 𝒢 where
  obj := Q
  isSheaf := hQ
  mulAction := inst
  map_smul := map_smul
  isPretransitive := ((iff_locallyIsoSelf h𝒢 Q hQ map_smul).2 H).1
  eq_one_of_smul_eq := fun g q => ((iff_locallyIsoSelf h𝒢 Q hQ map_smul).2 H).2.1 _ g q
  locallyNonempty := ((iff_locallyIsoSelf h𝒢 Q hQ map_smul).2 H).2.2

end CategoryTheory.PresheafOfGroups.SheafTorsor
