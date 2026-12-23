/-
2-morphisms of the bordism bicategory given by diffeomorphisms.
-/
import Canon.Bordism.Unoriented.Companion
import Canon.Bordism.Unoriented.TensorFunctor
import Canon.Lemmas.Bordism.Unoriented.CylinderSegments
import Canon.Lemmas.Bordism.Unoriented.TwoSideRelabel

/-!
# Squares of diffeomorphisms in the bordism bicategory

A diffeomorphism of closed manifolds gives a bordism, the cylinder with one end read through it,
and a diffeomorphism of bordisms over diffeomorphisms of their ends gives an invertible
2-morphism, the class of a mapping cylinder.  The first assignment carries composites and
disjoint unions to those of bordisms, up to such classes.

## Main definitions

* `Unoriented.CobBicat.companionComp φ ψ`: its compatibility with composition.
* `Unoriented.CobBicat.companionSum φ ψ`: its compatibility with disjoint union.
* `Unoriented.CobBicat.squareCell e h`: the 2-morphism of a diffeomorphism of bordisms over
  diffeomorphisms of their ends.
-/

open scoped ContDiff
open CategoryTheory Bicategory
open Set Function

namespace Unoriented

noncomputable section

open Unoriented.BordismB Unoriented.BordismB.TwoBordism

namespace CobBicat

variable {m : ℕ} {X X' X'' Y Y' Y'' Z Z' : CobBicat m}

open scoped Manifold in
/-- The diffeomorphisms between the manifolds of two bordisms. -/
abbrev CoreDiffeo (f : X ⟶ Y) (g : X' ⟶ Y') : Type :=
  (BordismB.carrier f) ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ (BordismB.carrier g)

/-- Relabelling the outgoing end along a diffeomorphism, as a functor between hom-categories. -/
def relOut (g : Tight Y Y') : (X ⟶ Y) ⥤ (X ⟶ Y') where
  obj f := BordismB.relabelOut f g
  map η := Class.relabelOut η g
  map_id f := Class.relabelOut_id f g
  map_comp η θ := Class.relabelOut_vcomp η θ g

/-- Relabelling the incoming end along a diffeomorphism, as a functor between hom-categories. -/
def relIn (e : Tight X' X) : (X ⟶ Y) ⥤ (X' ⟶ Y) where
  obj f := BordismB.relabelIn f e
  map η := Class.relabelIn η e
  map_id f := Class.relabelIn_id f e
  map_comp η θ := Class.relabelIn_vcomp η θ e

/-- The 2-isomorphism of an isomorphism of bordisms: the class of its mapping cylinder. -/
def mapCyl {f g : X ⟶ Y} (p : CollarDiffeo f g) : f ≅ g where
  hom := Class.ofDiffeo p
  inv := Class.ofDiffeo p.symm
  hom_inv_id := Class.vcomp_ofDiffeo_symm p
  inv_hom_id := Class.vcomp_ofDiffeo_symm' p

/-- Composing with the 1-morphism of a diffeomorphism on the right is relabelling the outgoing
end: the relabelled right unitor. -/
def outUnit (g : Tight Y Y') (f : X ⟶ Y) : f ≫ companion g ≅ (relOut g).obj f :=
  (relOut g).mapIso (ρ_ f)

/-- The isomorphism `p` from the composite of the bordisms of `φ` and `ψ` onto the bordism of
`φ.trans ψ` *carries segments to segments*: it sends the segment over a point `x` of `X` in the
first cylinder, and the segment over `φ x` in the second, into the segment over `x`. -/
def IsCompanionComp (φ : Tight X Y) (ψ : Tight Y Z)
    (p : CollarDiffeo (glue (companion φ) (companion ψ)) (companion (φ.trans ψ))) : Prop :=
  (∀ c, (cylinderDiffeomorph X (p (glueL (companion φ) (companion ψ) c))).2 =
      (cylinderDiffeomorph X c).2) ∧
    ∀ c, φ (cylinderDiffeomorph X (p (glueR (companion φ) (companion ψ) c))).2 =
      (cylinderDiffeomorph Y c).2

/-- The squeeze of the second cylinder into the outgoing collar of the first, read through `ψ` at
the outgoing end, carries segments to segments. -/
theorem isCompanionComp_squeezeOut (φ : Tight X Y) (ψ : Tight Y Z) :
    IsCompanionComp φ ψ ((squeezeOut (companion φ)).relabelOut ψ) := by
  obtain ⟨σ, β, T, h₁, h₂, h₃⟩ := isSqueezeOut_squeezeOut (companion φ)
  refine ⟨fun c => ?_, fun c => ?_⟩
  · by_cases hc : c ∈ (companion φ).outCollar '' {q | q.1.1 0 < T}
    · obtain ⟨⟨t, y⟩, -, rfl⟩ := hc
      refine Eq.trans (congrArg (fun z => (cylinderDiffeomorph X z).2) (h₂ t y)) ?_
      rfl
    · exact congrArg (fun z => (cylinderDiffeomorph X z).2) (h₃ c hc)
  · exact (congrArg (fun z => φ (cylinderDiffeomorph X z).2) (h₁ _ _)).trans
      (φ.apply_symm_apply _)

/-- All isomorphisms which carry segments to segments have the same class of mapping cylinders. -/
theorem IsCompanionComp.ofDiffeo_eq {φ : Tight X Y} {ψ : Tight Y Z}
    {p p' : CollarDiffeo (glue (companion φ) (companion ψ)) (companion (φ.trans ψ))}
    (h : IsCompanionComp φ ψ p) (h' : IsCompanionComp φ ψ p') :
    Class.ofDiffeo p' = Class.ofDiffeo p :=
  ofDiffeo_eq_of_segments p p' fun c => by
    rcases glue_cases (companion φ) (companion ψ) c with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact (h'.1 w).trans (h.1 w).symm
    · exact φ.injective ((h'.2 w).trans (h.2 w).symm)

/-- **The bordism of a composite of diffeomorphisms** is the composite of their bordisms, up to a
canonical invertible 2-morphism: the class of the mapping cylinder of an isomorphism of the two
stacked cylinders with one cylinder which carries segments to segments.  Such isomorphisms exist,
the squeeze of the second cylinder into the outgoing collar of the first being one, and all of
them have the same class (`Unoriented.CobBicat.IsCompanionComp.ofDiffeo_eq`).

See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: `φ.trans ψ` and `f ≫ g` are both `φ`, `f` first. -/
def companionComp (φ : Tight X Y) (ψ : Tight Y Z) :
    companion φ ≫ companion ψ ≅ companion (φ.trans ψ) :=
  mapCyl (X := X) (Y := Z)
    (Classical.choose (⟨_, isCompanionComp_squeezeOut φ ψ⟩ : ∃ p, IsCompanionComp φ ψ p))

/-- The comparison with a composite is the class of the squeeze. -/
theorem companionComp_eq_squeeze (φ : Tight X Y) (ψ : Tight Y Z) :
    companionComp φ ψ = mapCyl (X := X) (Y := Z) ((squeezeOut (companion φ)).relabelOut ψ) :=
  Iso.ext ((isCompanionComp_squeezeOut φ ψ).ofDiffeo_eq
    (Classical.choose_spec (⟨_, isCompanionComp_squeezeOut φ ψ⟩ : ∃ p, IsCompanionComp φ ψ p)))

/-- The cylinder over `X` read into the cylinder over `Y` with incoming end read through `φ`. -/
def companionDiffeo (φ : Tight X Y) :
    CollarDiffeo (BordismB.ofDiffeo φ) ((BordismB.cylinder Y).relabelIn φ) where
  toDiffeomorph := cylinderCongrDiffeomorph φ
  inCollar := ⟨1, one_pos, fun _ _ => rfl⟩
  outCollar := ⟨1, one_pos, fun p _ => Prod.ext rfl (φ.apply_symm_apply p.2)⟩

/-- The 1-morphism of `φ` is also the identity of `Y` with incoming end read through `φ`. -/
def companionCylinder (φ : Tight X Y) : companion φ ≅ (relIn φ).obj (𝟙 Y) :=
  mapCyl (companionDiffeo φ)

/-- Composing with the 1-morphism of a diffeomorphism on the left is relabelling the incoming
end. -/
def inUnit (φ : Tight X' X) (g : X ⟶ Y) : companion φ ≫ g ≅ (relIn φ).obj g :=
  whiskerRightIso (companionCylinder φ) g ≪≫ (relIn φ).mapIso (λ_ g)

/-- The 2-isomorphism of a square of diffeomorphisms: an isomorphism `p` from `f` onto `g` which
carries the incoming end through `φ` and the outgoing end through `ψ`. -/
def cell (φ : Tight X X') (ψ : Tight Y Y') {f : X ⟶ Y} {g : X' ⟶ Y'}
    (p : CollarDiffeo (BordismB.relabelOut f ψ) (BordismB.relabelIn g φ)) :
    f ≫ companion ψ ≅ companion φ ≫ g :=
  outUnit ψ f ≪≫ mapCyl (X := X) (Y := Y') p ≪≫ (inUnit φ g).symm

open scoped Manifold in
/-- The map `p` between the manifolds of two bordisms lies over `φ` and `ψ`: it is a
diffeomorphism which carries the collars along them. -/
def IsCellMap {f : X ⟶ Y} {g : X' ⟶ Y'} (φ : Tight X X') (ψ : Tight Y Y')
    (p : BordismB.carrier f → BordismB.carrier g) : Prop :=
  ∃ e : (BordismB.carrier f) ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ (BordismB.carrier g),
    (∀ x, e x = p x) ∧ BordismB.IsOver φ ψ e

theorem IsCellMap.exists_collarDiffeo {f : X ⟶ Y} {g : X' ⟶ Y'} {φ : Tight X X'}
    {ψ : Tight Y Y'} {p : BordismB.carrier f → BordismB.carrier g} (h : IsCellMap φ ψ p) :
    ∃ e : CollarDiffeo (BordismB.relabelOut f ψ) (BordismB.relabelIn g φ), ∀ x, e x = p x := by
  obtain ⟨e, he, ε, hε, hi, ho⟩ := h
  exact ⟨⟨e, ⟨ε, hε, hi⟩, ⟨ε, hε, fun q hq => (ho (q.1, ψ.symm q.2) hq).trans
    (congrArg (fun y => g.outCollar (q.1, y)) (ψ.apply_symm_apply q.2))⟩⟩, he⟩

/-- The isomorphism of relabelled bordisms of a map over two diffeomorphisms. -/
def squareDiffeo {f : X ⟶ Y} {g : X' ⟶ Y'} {φ : Tight X X'} {ψ : Tight Y Y'}
    {p : BordismB.carrier f → BordismB.carrier g} (h : IsCellMap φ ψ p) :
    CollarDiffeo (BordismB.relabelOut f ψ) (BordismB.relabelIn g φ) :=
  h.exists_collarDiffeo.choose

theorem squareDiffeo_apply {f : X ⟶ Y} {g : X' ⟶ Y'} {φ : Tight X X'} {ψ : Tight Y Y'}
    {p : BordismB.carrier f → BordismB.carrier g} (h : IsCellMap φ ψ p)
    (x : BordismB.carrier f) : squareDiffeo h x = p x :=
  h.exists_collarDiffeo.choose_spec x

open scoped Manifold in
/-- A diffeomorphism over two diffeomorphisms of the ends is a map of a square. -/
theorem isCellMap_of_isOver {f : X ⟶ Y} {g : X' ⟶ Y'} {φ : Tight X X'} {ψ : Tight Y Y'}
    {e : (BordismB.carrier f) ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ (BordismB.carrier g)}
    (h : BordismB.IsOver φ ψ e) : IsCellMap φ ψ e :=
  ⟨e, fun _ => rfl, h⟩

open scoped Manifold in
/-- **The 2-morphism of a diffeomorphism of bordisms.**  Let `e` be a diffeomorphism from the
manifold of `f : X ⟶ Y` onto that of `g : X' ⟶ Y'` which carries the collars at the two ends
through the diffeomorphisms `φ : X ≃ X'` and `ψ : Y ≃ Y'`.  It gives the invertible 2-morphism
from `f` followed by the bordism of `ψ` to the bordism of `φ` followed by `g`: the class of the
mapping cylinder of `e`, conjugated by the squeezes which absorb the two bordisms of
diffeomorphisms into `f` and into `g`.

See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: the squeezes are those of the unitors of `Unoriented.CobBicat.bicategory`. -/
def squareCell {φ : Tight X X'} {ψ : Tight Y Y'} {f : X ⟶ Y} {g : X' ⟶ Y'} (e : CoreDiffeo f g)
    (h : BordismB.IsOver φ ψ e) : f ≫ companion ψ ≅ companion φ ≫ g :=
  cell φ ψ (squareDiffeo (isCellMap_of_isOver h))

open scoped Manifold in
/-- The disjoint union of two diffeomorphisms. -/
abbrev Tight.sum (φ : Tight X X') (ψ : Tight Y Y') : Tight (X.sum Y) (X'.sum Y') :=
  Diffeomorph.sumCongr φ ψ

/-- The disjoint union of two cylinders read through diffeomorphisms is the cylinder over the
disjoint union, read through the disjoint union of the diffeomorphisms. -/
def companionSumDiffeo (φ : Tight X X') (ψ : Tight Y Y') :
    CollarDiffeo ((BordismB.ofDiffeo φ).sum (BordismB.ofDiffeo ψ))
      (BordismB.ofDiffeo (φ.sum ψ)) where
  toDiffeomorph := (cylinderSumIso X Y).toDiffeomorph
  inCollar := ⟨1, one_pos, fun ⟨_, x⟩ _ => by rcases x with x | x <;> rfl⟩
  outCollar := ⟨1, one_pos, fun ⟨_, x⟩ _ => by rcases x with x | x <;> rfl⟩

/-- The disjoint union of two 1-morphisms, as a 1-morphism. -/
abbrev homSum (f : X ⟶ X') (g : Y ⟶ Y') : X.sum Y ⟶ X'.sum Y' :=
  BordismB.sum f g

/-- The isomorphism `p` from the disjoint union of the bordisms of `φ` and `ψ` onto the bordism of
`φ.sum ψ` *carries segments to segments*: it sends the segment over a point of `X` or of `Y` into
the segment over the same point of `X ⊔ Y`. -/
def IsCompanionSum (φ : Tight X X') (ψ : Tight Y Y')
    (p : CollarDiffeo (homSum (companion φ) (companion ψ)) (companion (φ.sum ψ))) : Prop :=
  (∀ c, (cylinderDiffeomorph (ClosedManifold.sum X Y) (p (Sum.inl c))).2 =
      Sum.inl (cylinderDiffeomorph X c).2) ∧
    ∀ c, (cylinderDiffeomorph (ClosedManifold.sum X Y) (p (Sum.inr c))).2 =
      Sum.inr (cylinderDiffeomorph Y c).2

/-- The evident isomorphism of the cylinders carries segments to segments. -/
theorem isCompanionSum_companionSumDiffeo (φ : Tight X X') (ψ : Tight Y Y') :
    IsCompanionSum φ ψ (companionSumDiffeo φ ψ) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- All isomorphisms which carry segments to segments have the same class of mapping cylinders. -/
theorem IsCompanionSum.ofDiffeo_eq {φ : Tight X X'} {ψ : Tight Y Y'}
    {p p' : CollarDiffeo (homSum (companion φ) (companion ψ)) (companion (φ.sum ψ))}
    (h : IsCompanionSum φ ψ p) (h' : IsCompanionSum φ ψ p') :
    Class.ofDiffeo p' = Class.ofDiffeo p :=
  ofDiffeo_eq_of_segments p p' fun c => by
    rcases c with w | w
    · exact (h'.1 w).trans (h.1 w).symm
    · exact (h'.2 w).trans (h.2 w).symm

/-- **The bordism of a disjoint union of diffeomorphisms** is the disjoint union of their
bordisms, up to the invertible 2-morphism of an isomorphism `([0, 1] × X) ⊔ ([0, 1] × Y) ≅
[0, 1] × (X ⊔ Y)` which carries segments to segments; all of them have the same class
(`Unoriented.CobBicat.IsCompanionSum.ofDiffeo_eq`).

See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: disjoint unions are sum types, as in `Unoriented.CobBicat.tensor`. -/
def companionSum (φ : Tight X X') (ψ : Tight Y Y') :
    homSum (companion φ) (companion ψ) ≅ companion (φ.sum ψ) :=
  mapCyl (Classical.choose
    (⟨_, isCompanionSum_companionSumDiffeo φ ψ⟩ : ∃ p, IsCompanionSum φ ψ p))

/-- The comparison with a disjoint union is the class of the evident isomorphism. -/
theorem companionSum_eq_mapCyl (φ : Tight X X') (ψ : Tight Y Y') :
    companionSum φ ψ = mapCyl (companionSumDiffeo φ ψ) :=
  Iso.ext ((isCompanionSum_companionSumDiffeo φ ψ).ofDiffeo_eq
    (Classical.choose_spec
      (⟨_, isCompanionSum_companionSumDiffeo φ ψ⟩ : ∃ p, IsCompanionSum φ ψ p)))

/-- The 2-morphism of the comparison with a disjoint union, as a class. -/
theorem companionSum_hom (φ : Tight X X') (ψ : Tight Y Y') :
    (companionSum φ ψ).hom = Class.ofDiffeo (companionSumDiffeo φ ψ) :=
  congrArg Iso.hom (companionSum_eq_mapCyl φ ψ)

end CobBicat

end

end Unoriented
