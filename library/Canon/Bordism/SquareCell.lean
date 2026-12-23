/-
2-morphisms of the oriented bordism bicategory given by diffeomorphisms.
-/
import Canon.Bordism.Companion
import Canon.Bordism.TensorFunctor
import Canon.Lemmas.Bordism.Oriented.CylinderSegments
import Canon.Lemmas.Bordism.Oriented.TwoSideRelabel

/-!
# Squares of diffeomorphisms in the oriented bordism bicategory

A diffeomorphism of bordisms over diffeomorphisms of their ends gives an invertible 2-morphism,
the class of a mapping cylinder, and the passage from diffeomorphisms to bordisms carries
composites and disjoint unions to those of bordisms up to such classes (Schommer-Pries, after
Proposition 3.13).

## Main definitions

* `Oriented.CobBicat.companionComp φ ψ`: the compatibility with composition.
* `Oriented.CobBicat.companionSum φ ψ`: the compatibility with disjoint union.
* `Oriented.CobBicat.cell φ ψ p`: the 2-morphism of an isomorphism of relabelled bordisms.
* `Oriented.CobBicat.squareCell e h`: the 2-morphism of a diffeomorphism of bordisms over
  diffeomorphisms of their ends.
-/

open scoped ContDiff
open CategoryTheory Bicategory
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

open scoped Manifold in
/-- The product of the segment with an orientation-preserving diffeomorphism preserves the
orientations of the cylinders. -/
theorem preserves_cylinderCongrDiffeomorph (φ : ClosedOrientedManifold.OrientedDiffeo M N) :
    (cylinder M).orientation.Preserves (cylinder N).orientation
      (cylinderCongrDiffeomorph φ.1) :=
  ((preserves_cylinderDiffeomorph M).diffeomorph_trans (Manifold.Orientation.Preserves.prodMap
    (Manifold.Orientation.preserves_diffeomorph_refl _) φ.2
    ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).mdifferentiable (by simp))
    (φ.1.mdifferentiable (by simp)))).diffeomorph_trans (preserves_cylinderDiffeomorph_symm N)

end BordismB

namespace Oriented

open BordismB BordismB.TwoBordism

namespace CobBicat

variable {m : ℕ} {X X' X'' Y Y' Y'' Z Z' : CobBicat m}

/-- Composing with the 1-morphism of a diffeomorphism on the right is relabelling the outgoing
end: the cylinder is pushed into the outgoing collar of `f`. -/
def outUnit (g : Tight Y Y') (f : X ⟶ Y) : f ≫ companion g ≅ BordismB.readOut f g :=
  mapCyl (X := X) (Y := Y') ((rightUnitDiffeo f 1 one_pos).relabelOut g)

/-- The cylinder over `X` read into the cylinder over `Y` with incoming end read through `φ`. -/
def companionDiffeo (φ : Tight X Y) :
    CollarDiffeo (BordismB.ofDiffeo φ.1 φ.2) (BordismB.readIn (BordismB.cylinder Y) φ) :=
  ⟨cylinderCongrDiffeomorph φ.1, preserves_cylinderCongrDiffeomorph φ,
    ⟨1, one_pos, fun _ _ => rfl⟩,
    ⟨1, one_pos, fun p _ => Prod.ext rfl (φ.apply_symm_apply p.2)⟩⟩

/-- The 1-morphism of `φ` is also the identity of `Y` with incoming end read through `φ`. -/
def companionCylinder (φ : Tight X Y) : companion φ ≅ BordismB.readIn (BordismB.cylinder Y) φ :=
  mapCyl (companionDiffeo φ)

/-- Composing with the 1-morphism of a diffeomorphism on the left is relabelling the incoming
end: the cylinder is pushed into the incoming collar of `g`. -/
def inUnit (φ : Tight X' X) (g : X ⟶ Y) : companion φ ≫ g ≅ BordismB.readIn g φ :=
  whiskerRightIso (companionCylinder φ) g ≪≫
    mapCyl (X := X') (Y := Y) ((leftUnitDiffeo g 1 one_pos).relabelIn φ)

/-- An isomorphism `p` from the composite of the bordisms of `φ` and `ψ` onto that of
`φ.trans ψ` *respects the segments* when the segment over `x` in the first cylinder, and the one
over `φ x` in the second, land in the segment over `x`. -/
def IsCompanionComp (φ : Tight X Y) (ψ : Tight Y Z)
    (p : CollarDiffeo (glue (companion φ) (companion ψ)) (companion (φ.trans ψ))) : Prop :=
  (∀ c, (cylinderDiffeomorph X.as (p (glueL (companion φ) (companion ψ) c))).2 =
      (cylinderDiffeomorph X.as c).2) ∧
    ∀ c, φ.1 (cylinderDiffeomorph X.as (p (glueR (companion φ) (companion ψ) c))).2 =
      (cylinderDiffeomorph Y.as c).2

/-- Squeezing the second cylinder into the outgoing collar of the first respects the segments. -/
theorem isCompanionComp_squeeze (φ : Tight X Y) (ψ : Tight Y Z) :
    IsCompanionComp φ ψ ((rightUnitDiffeo (companion φ) 1 one_pos).relabelOut ψ) := by
  obtain ⟨σ, β, h₁, h₂, h₃⟩ :=
    exists_rightUnitDiffeo_form (M := X.as) (N := Y.as) (companion φ) one_pos
  refine ⟨fun c => ?_, fun c => ?_⟩
  · by_cases hc : c ∈ (companion φ).outCollar '' {q | q.1.1 0 < 1}
    · obtain ⟨⟨t, y⟩, -, rfl⟩ := hc
      exact (congrArg (fun z => (cylinderDiffeomorph X.as z).2) (h₂ t y)).trans rfl
    · exact congrArg (fun z => (cylinderDiffeomorph X.as z).2) (h₃ c hc)
  · exact (congrArg (fun z => φ.1 (cylinderDiffeomorph X.as z).2) (h₁ _)).trans
      (φ.apply_symm_apply _)

/-- Isomorphisms which respect the segments all have one class of mapping cylinders. -/
theorem IsCompanionComp.ofDiffeo_eq {φ : Tight X Y} {ψ : Tight Y Z}
    {p p' : CollarDiffeo (glue (companion φ) (companion ψ)) (companion (φ.trans ψ))}
    (h : IsCompanionComp φ ψ p) (h' : IsCompanionComp φ ψ p') :
    Class.ofDiffeo p' = Class.ofDiffeo p :=
  ofDiffeo_eq_of_segments p p' fun c => by
    rcases glue_cases (companion φ) (companion ψ) c with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact (h'.1 w).trans (h.1 w).symm
    · exact φ.1.injective ((h'.2 w).trans (h.2 w).symm)

/-- **The bordism of a composite of diffeomorphisms** is the composite of their bordisms, up to a
canonical invertible 2-morphism: the class of the mapping cylinder of any isomorphism of the two
stacked cylinders with one cylinder which respects the segments.  There is one, the squeeze of
the cylinder of `ψ` into the outgoing collar of that of `φ`, and all give the same class
(`Oriented.CobBicat.IsCompanionComp.ofDiffeo_eq`).

See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: `φ.trans ψ` and `f ≫ g` both put `φ`, `f` first. -/
def companionComp (φ : Tight X Y) (ψ : Tight Y Z) :
    companion φ ≫ companion ψ ≅ companion (φ.trans ψ) :=
  mapCyl (X := X) (Y := Z)
    (Classical.choose (⟨_, isCompanionComp_squeeze φ ψ⟩ : ∃ p, IsCompanionComp φ ψ p))

/-- The comparison with a composite is given by every isomorphism which respects the segments. -/
theorem IsCompanionComp.companionComp_eq {φ : Tight X Y} {ψ : Tight Y Z}
    {p : CollarDiffeo (glue (companion φ) (companion ψ)) (companion (φ.trans ψ))}
    (h : IsCompanionComp φ ψ p) : companionComp φ ψ = mapCyl (X := X) (Y := Z) p :=
  Iso.ext (h.ofDiffeo_eq (Classical.choose_spec
    (⟨_, isCompanionComp_squeeze φ ψ⟩ : ∃ p, IsCompanionComp φ ψ p)))

/-- The comparison with a composite is the squeeze which absorbs the cylinder of `ψ`. -/
theorem companionComp_eq_outUnit (φ : Tight X Y) (ψ : Tight Y Z) :
    companionComp φ ψ = outUnit ψ (companion φ) :=
  (isCompanionComp_squeeze φ ψ).companionComp_eq

/-- The comparison with a composite, as a class of mapping cylinders. -/
theorem companionComp_hom (φ : Tight X Y) (ψ : Tight Y Z) :
    (companionComp φ ψ).hom = (outUnit ψ (companion φ)).hom :=
  congrArg Iso.hom (companionComp_eq_outUnit φ ψ)

/-- **The 2-morphism of an isomorphism of bordisms over diffeomorphisms of their ends.**  An
isomorphism `p` from `f`, with its outgoing end read through `ψ`, onto `g`, with its incoming end
read through `φ`, gives the invertible 2-morphism `f ≫ companion ψ ≅ companion φ ≫ g`: absorb the
cylinder of `ψ` into the outgoing collar of `f`, follow the mapping cylinder of `p`, and expand
the cylinder of `φ` out of the incoming collar of `g`.

See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: the squeezes are those of the unitors of `Oriented.CobBicat.bicategory`; `f ≫ g` is `f` followed by `g`. -/
def cell (φ : Tight X X') (ψ : Tight Y Y') {f : X ⟶ Y} {g : X' ⟶ Y'}
    (p : CollarDiffeo (BordismB.readOut f ψ) (BordismB.readIn g φ)) :
    f ≫ companion ψ ≅ companion φ ≫ g :=
  outUnit ψ f ≪≫ mapCyl (X := X) (Y := Y') p ≪≫ (inUnit φ g).symm

open scoped Manifold in
/-- The map `p` between the manifolds of two bordisms lies over `φ` and `ψ`: it is a
diffeomorphism which carries the collars along them. -/
def IsCellMap {f : X ⟶ Y} {g : X' ⟶ Y'} (φ : Tight X X') (ψ : Tight Y Y')
    (p : BordismB.carrier f → BordismB.carrier g) : Prop :=
  ∃ e : (BordismB.carrier f) ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ (BordismB.carrier g),
    (∀ x, e x = p x) ∧ BordismB.IsOver φ.1 ψ.1 e

/-- A map over two diffeomorphisms of the ends is the map of one and only one isomorphism of
the relabelled bordisms. -/
theorem IsCellMap.existsUnique_collarDiffeo {f : X ⟶ Y} {g : X' ⟶ Y'} {φ : Tight X X'}
    {ψ : Tight Y Y'} {p : BordismB.carrier f → BordismB.carrier g} (h : IsCellMap φ ψ p) :
    ∃! e : CollarDiffeo (BordismB.readOut f ψ) (BordismB.readIn g φ), ∀ x, e x = p x := by
  obtain ⟨e, he, hpres, ε, hε, hi, ho⟩ := h
  refine ⟨⟨e, hpres, ⟨ε, hε, hi⟩, ⟨ε, hε, fun q hq => (ho (q.1, ψ.symm.1 q.2) hq).trans
    (congrArg (fun y => g.outCollar (q.1, y)) (ψ.apply_symm_apply q.2))⟩⟩, he, fun e' he' => CollarDiffeo.ext fun x => (he' x).trans (he x).symm⟩

/-- The isomorphism of relabelled bordisms of a map over two diffeomorphisms. -/
def squareDiffeo {f : X ⟶ Y} {g : X' ⟶ Y'} {φ : Tight X X'} {ψ : Tight Y Y'}
    {p : BordismB.carrier f → BordismB.carrier g} (h : IsCellMap φ ψ p) :
    CollarDiffeo (BordismB.readOut f ψ) (BordismB.readIn g φ) :=
  h.existsUnique_collarDiffeo.choose

theorem squareDiffeo_apply {f : X ⟶ Y} {g : X' ⟶ Y'} {φ : Tight X X'} {ψ : Tight Y Y'}
    {p : BordismB.carrier f → BordismB.carrier g} (h : IsCellMap φ ψ p)
    (x : BordismB.carrier f) : squareDiffeo h x = p x :=
  h.existsUnique_collarDiffeo.choose_spec.1 x

open scoped Manifold in
/-- A diffeomorphism over two diffeomorphisms of the ends is a map of a square. -/
theorem isCellMap_of_isOver {f : X ⟶ Y} {g : X' ⟶ Y'} {φ : Tight X X'} {ψ : Tight Y Y'}
    {e : (BordismB.carrier f) ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ (BordismB.carrier g)}
    (h : BordismB.IsOver φ.1 ψ.1 e) : IsCellMap φ ψ e :=
  ⟨e, fun _ => rfl, h⟩

open scoped Manifold in
/-- The diffeomorphisms between the manifolds of two bordisms. -/
abbrev CoreDiffeo (f : X ⟶ Y) (g : X' ⟶ Y') : Type :=
  (BordismB.carrier f) ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ (BordismB.carrier g)

open scoped Manifold in
/-- **The 2-morphism of a diffeomorphism of bordisms.**  Let `e` be an orientation-preserving
diffeomorphism from the manifold of `f : X ⟶ Y` onto that of `g : X' ⟶ Y'` which carries the
collars at the two ends through the diffeomorphisms `φ : X ≃ X'` and `ψ : Y ≃ Y'`.  It gives the
invertible 2-morphism from `f` followed by the bordism of `ψ` to the bordism of `φ` followed by
`g`: the class of the mapping cylinder of `e`, conjugated by the squeezes which absorb the two
bordisms of diffeomorphisms into `f` and into `g`.

See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: the passage is the remark after Proposition 3.13 on turning isomorphisms of 1-bordisms into 2-cells (here over diffeomorphisms of the ends, as there for 1-cells), not the square morphisms of §3.1.3; the squeezes are those of the unitors of `Oriented.CobBicat.bicategory`. -/
def squareCell {φ : Tight X X'} {ψ : Tight Y Y'} {f : X ⟶ Y} {g : X' ⟶ Y'} (e : CoreDiffeo f g)
    (h : BordismB.IsOver φ.1 ψ.1 e) : f ≫ companion ψ ≅ companion φ ≫ g :=
  cell φ ψ (squareDiffeo (isCellMap_of_isOver h))

open scoped Manifold in
/-- The disjoint union of two diffeomorphisms. -/
abbrev Tight.sum (φ : Tight X X') (ψ : Tight Y Y') : Tight (X.sum Y) (X'.sum Y') :=
  ⟨ClosedOrientedManifold.sumCongr (M := X.as) (N := X'.as) (M' := Y.as) (N' := Y'.as) φ.1 ψ.1,
    ClosedOrientedManifold.preserves_sumCongr φ.2 ψ.2⟩

/-- The disjoint union of two cylinders read through diffeomorphisms is the cylinder over the
disjoint union, read through the disjoint union of the diffeomorphisms. -/
def companionSumDiffeo (φ : Tight X X') (ψ : Tight Y Y') :
    CollarDiffeo ((BordismB.ofDiffeo φ.1 φ.2).sum (BordismB.ofDiffeo ψ.1 ψ.2))
      (BordismB.ofDiffeo (φ.sum ψ).1 (φ.sum ψ).2) :=
  ⟨(cylinderSumIso X.as Y.as).toDiffeomorph, (cylinderSumIso X.as Y.as).preserves,
    ⟨1, one_pos, fun ⟨_, x⟩ _ => by rcases x with x | x <;> rfl⟩,
    ⟨1, one_pos, fun ⟨_, x⟩ _ => by rcases x with x | x <;> rfl⟩⟩

/-- The disjoint union of two 1-morphisms, as a 1-morphism. -/
abbrev homSum (f : X ⟶ X') (g : Y ⟶ Y') : X.sum Y ⟶ X'.sum Y' :=
  BordismB.sum f g

/-- An isomorphism `p` from the disjoint union of the bordisms of `φ` and `ψ` onto that of
`φ.sum ψ` *respects the segments* when each segment lands in the segment over the same point of
`X ⊔ Y`. -/
def IsCompanionSum (φ : Tight X X') (ψ : Tight Y Y')
    (p : CollarDiffeo (homSum (companion φ) (companion ψ)) (companion (φ.sum ψ))) : Prop :=
  (∀ c, (cylinderDiffeomorph (ClosedOrientedManifold.sum X Y) (p (Sum.inl c))).2 =
      Sum.inl (cylinderDiffeomorph X.as c).2) ∧
    ∀ c, (cylinderDiffeomorph (ClosedOrientedManifold.sum X Y) (p (Sum.inr c))).2 =
      Sum.inr (cylinderDiffeomorph Y.as c).2

/-- The evident isomorphism of the cylinders respects the segments. -/
theorem isCompanionSum_companionSumDiffeo (φ : Tight X X') (ψ : Tight Y Y') :
    IsCompanionSum φ ψ (companionSumDiffeo φ ψ) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Isomorphisms which respect the segments all have one class of mapping cylinders. -/
theorem IsCompanionSum.ofDiffeo_eq {φ : Tight X X'} {ψ : Tight Y Y'}
    {p p' : CollarDiffeo (homSum (companion φ) (companion ψ)) (companion (φ.sum ψ))}
    (h : IsCompanionSum φ ψ p) (h' : IsCompanionSum φ ψ p') :
    Class.ofDiffeo p' = Class.ofDiffeo p :=
  ofDiffeo_eq_of_segments p p' fun c => by
    rcases c with w | w
    · exact (h'.1 w).trans (h.1 w).symm
    · exact (h'.2 w).trans (h.2 w).symm

/-- **The bordism of a disjoint union of diffeomorphisms** is the disjoint union of their bordisms,
up to the invertible 2-morphism of an isomorphism `([0, 1] × X) ⊔ ([0, 1] × Y) ≅ [0, 1] × (X ⊔ Y)`
which respects the segments; all of these have the same class
(`Oriented.CobBicat.IsCompanionSum.ofDiffeo_eq`).

See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: disjoint unions are sum types, as in `Oriented.CobBicat.tensor`. -/
def companionSum (φ : Tight X X') (ψ : Tight Y Y') :
    homSum (companion φ) (companion ψ) ≅ companion (φ.sum ψ) :=
  mapCyl (Classical.choose
    (⟨_, isCompanionSum_companionSumDiffeo φ ψ⟩ : ∃ p, IsCompanionSum φ ψ p))

/-- The comparison with a disjoint union is given by every isomorphism which respects the
segments. -/
theorem IsCompanionSum.companionSum_eq {φ : Tight X X'} {ψ : Tight Y Y'}
    {p : CollarDiffeo (homSum (companion φ) (companion ψ)) (companion (φ.sum ψ))}
    (h : IsCompanionSum φ ψ p) : companionSum φ ψ = mapCyl p :=
  Iso.ext (h.ofDiffeo_eq (Classical.choose_spec
    (⟨_, isCompanionSum_companionSumDiffeo φ ψ⟩ : ∃ p, IsCompanionSum φ ψ p)))

/-- The comparison with a disjoint union is the class of the evident isomorphism. -/
theorem companionSum_eq_mapCyl (φ : Tight X X') (ψ : Tight Y Y') :
    companionSum φ ψ = mapCyl (companionSumDiffeo φ ψ) :=
  (isCompanionSum_companionSumDiffeo φ ψ).companionSum_eq

/-- The comparison with a disjoint union, as the class of the evident isomorphism. -/
theorem companionSum_hom (φ : Tight X X') (ψ : Tight Y Y') :
    (companionSum φ ψ).hom = Class.ofDiffeo (companionSumDiffeo φ ψ) :=
  congrArg Iso.hom (companionSum_eq_mapCyl φ ψ)

end CobBicat

end Oriented
