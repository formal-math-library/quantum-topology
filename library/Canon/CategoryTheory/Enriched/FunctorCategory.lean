import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Enriched.Opposite
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-!
# Functor categories and coends in the enriched setting

Let `V` be a braided monoidal category, and let `D` and `M` be `V`-categories. We introduce:

* `enrichedEnd F G`, the object of `V`-natural transformations from `F : D → M` to `G : D → M`,
  given as a universal wedge whose projections are `enrichedEnd.π F G d`;
* `EnrichedFunctorCategory`, the `V`-category structure on `V`-functors `D → M` having those
  objects as its hom-objects, together with the underlying ordinary category;
* `EnrichedTensorProduct`, the tensor product of a pair of `V`-categories;
* for closed `V`, the cowedges `EnrichedCowedge G F` from a weight `G : Dᵒᵖ → V` and a diagram
  `F : D → M`, what it means for one to be universal in the enriched sense, and the coend
  `enrichedCoend G F` obtained by choosing a universal one.

Where the code writes a script letter such as `𝒱` or `ℱ`, the comments use the corresponding
plain letter.

We compose in diagrammatic order: `eComp V x y z : (x ⟶[V] y) ⊗ (y ⟶[V] z) ⟶ (x ⟶[V] z)`.

For background see E. Riehl, *Categorical homotopy theory*, chapter 7, and G. M. Kelly,
*Basic concepts of enriched category theory*, chapters 2 and 3.
-/

universe w u u₁ u₂ u₃

open Opposite CategoryTheory MonoidalCategory

namespace CategoryTheory

/-! ### Natural transformations as an object of `V` -/

section End

variable {𝒱 : Type u} [Category.{w} 𝒱]
  [MonoidalCategory 𝒱] [BraidedCategory 𝒱]
variable {D : Type w} [EnrichedCategory 𝒱 D]
variable {M : Type u₁} [EnrichedCategory 𝒱 M]
variable (F G : EnrichedFunctor 𝒱 D M)

/-- The presheaf on `V` whose value at `A` is the set of `A`-graded natural transformations from
`F` to `G`: families of maps `A ⟶ M(F d, G d)`, natural in `d`. These are the `V`-wedges with
vertex `A`. -/
abbrev EnrichedFunctor.wedgePresheaf : 𝒱ᵒᵖ ⥤ Type w := enrichedNatTransYoneda F G

/-- Existence of the enriched end of the objects `F d ⟶[V] G d`. It says that the presheaf of
graded natural transformations from `F` to `G` is representable; in other words, there is an
object of `V` with a natural family of maps to these hom-objects through which every other such
family factors uniquely.

See more: Loregian, Coend calculus, arXiv:1501.02503v6, Definition 4.3.9; Proposition 4.3.4, (4.58);
Schwede, Global homotopy theory, arXiv:1802.09382
Original citation: Riehl (2014), Categorical homotopy theory, p.102.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Definition 4.3.9; Proposition 4.3.4, (4.58);
Schwede, Global homotopy theory, arXiv:1802.09382
Convention: an object `A` is moved past a hom-object of `D` by `β_ A _` and not by its inverse. -/
abbrev HasEnrichedEnd : Prop := (F.wedgePresheaf G).IsRepresentable

/-- The end `∫_d M(F d, G d)` in `V`, defined as a representing object for the presheaf of graded
natural transformations from `F` to `G`.

See more: Loregian, Coend calculus, arXiv:1501.02503v6, Definition 4.3.9; Proposition 4.3.4, (4.58);
Schwede, Global homotopy theory, arXiv:1802.09382
Original citation: Riehl (2014), Categorical homotopy theory, p.102.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Definition 4.3.9; Proposition 4.3.4, (4.58);
Schwede, Global homotopy theory, arXiv:1802.09382 -/
noncomputable abbrev enrichedEnd [HasEnrichedEnd F G] : 𝒱 := (F.wedgePresheaf G).reprX

/-- The map from the enriched end to the hom-object at `d`, which is the `d`-component of the
universal wedge.

See more: Loregian, Coend calculus, arXiv:1501.02503v6, Definition 4.3.9; Proposition 4.3.4, (4.58);
Schwede, Global homotopy theory, arXiv:1802.09382
Original citation: Riehl (2014), Categorical homotopy theory, p.102.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Definition 4.3.9; Proposition 4.3.4, (4.58);
Schwede, Global homotopy theory, arXiv:1802.09382 -/
noncomputable def enrichedEnd.π [HasEnrichedEnd F G] (d : D) :
    enrichedEnd F G ⟶ (F.obj d ⟶[𝒱] G.obj d) := (F.wedgePresheaf G).reprx.app d

end End

/-! ### The `V`-category of `V`-functors -/

section FunctorCategory

variable (V : Type u) [Category.{w} V]
  [MonoidalCategory V] [BraidedCategory V]
variable (D : Type w) [EnrichedCategory V D]
variable (M : Type u₁) [EnrichedCategory V M]

/-- The functor `V`-category `M^D`, with `V`-functors `D → M` as objects and enriched ends as
hom-objects. The data are a composition and identities on the ends, required to project at every
`d` to the composition and identities of `M`, and to satisfy the laws of a `V`-category. A map
into an end is known once its projections are, so this structure is unique if it exists.

See more: Loregian, Coend calculus, arXiv:1501.02503v6, Definition 4.3.9; Proposition 4.3.4, (4.58);
Schwede, Global homotopy theory, arXiv:1802.09382
Original citation: Riehl (2014), Categorical homotopy theory, p.102.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Definition 4.3.9; Proposition 4.3.4, (4.58);
Schwede, Global homotopy theory, arXiv:1802.09382 -/
structure EnrichedFunctorCategory
    [∀ ℱ 𝒢 : EnrichedFunctor V D M, HasEnrichedEnd ℱ 𝒢] where
  /-- The composition maps between the ends. -/
  comp : ∀ F G H : EnrichedFunctor V D M,
    enrichedEnd F G ⊗ enrichedEnd G H ⟶ enrichedEnd F H
  /-- At each object, composition projects to the composition of `M`. -/
  comp_π : ∀ (ℱ 𝒢 ℋ : EnrichedFunctor V D M) (x : D),
    comp ℱ 𝒢 ℋ ≫ enrichedEnd.π ℱ ℋ x = (enrichedEnd.π ℱ 𝒢 x ⊗ₘ enrichedEnd.π 𝒢 ℋ x) ≫
      eComp V (ℱ.obj x) (𝒢.obj x) (ℋ.obj x)
  /-- The identity elements of the ends. -/
  id : ∀ F : EnrichedFunctor V D M,
    𝟙_ V ⟶ enrichedEnd F F
  /-- At each object, the identity of `F` projects to the identity of its value there. -/
  id_π : ∀ (ℱ : EnrichedFunctor V D M) (x : D),
    id ℱ ≫ enrichedEnd.π ℱ ℱ x = eId V (ℱ.obj x)
  /-- Identities are neutral on the left. -/
  id_comp : ∀ ℱ 𝒢 : EnrichedFunctor V D M, (λ_ (enrichedEnd ℱ 𝒢)).inv ≫
    id ℱ ▷ enrichedEnd ℱ 𝒢 ≫ comp ℱ ℱ 𝒢 = 𝟙 (enrichedEnd ℱ 𝒢)
  /-- Identities are neutral on the right. -/
  comp_id : ∀ F 𝒢 : EnrichedFunctor V D M, (ρ_ (enrichedEnd F 𝒢)).inv ≫
    enrichedEnd F 𝒢 ◁ id 𝒢 ≫ comp F 𝒢 𝒢 = 𝟙 (enrichedEnd F 𝒢)
  /-- Composition is associative. -/
  assoc : ∀ ℱ 𝒢 ℋ 𝒦 : EnrichedFunctor V D M,
    (α_ (enrichedEnd ℱ 𝒢) (enrichedEnd 𝒢 ℋ) (enrichedEnd ℋ 𝒦)).inv ≫ comp ℱ 𝒢 ℋ ▷
      enrichedEnd ℋ 𝒦 ≫ comp ℱ ℋ 𝒦 = enrichedEnd ℱ 𝒢 ◁ comp 𝒢 ℋ 𝒦 ≫ comp ℱ 𝒢 𝒦

variable {V} {D} {M}
variable [hEnd : ∀ ℱ 𝒢 : EnrichedFunctor V D M, HasEnrichedEnd ℱ 𝒢]

/-- The type of objects of `M^D`: an object is a `V`-functor `D → M`.

See more: Loregian, Coend calculus, arXiv:1501.02503v6, Definition 4.3.9; Proposition 4.3.4, (4.58);
Schwede, Global homotopy theory, arXiv:1802.09382
Original citation: Riehl (2014), Categorical homotopy theory, p.102.
See more: Loregian, Coend calculus, arXiv:1501.02503v6, Definition 4.3.9; Proposition 4.3.4, (4.58);
Schwede, Global homotopy theory, arXiv:1802.09382 -/
@[nolint unusedArguments]
def EnrichedFunctorCategory.Obj
    (_T : EnrichedFunctorCategory V D M) : Type (max w u₁) := EnrichedFunctor V D M

variable (T : EnrichedFunctorCategory V D M)

/-- The `V`-enrichment carried by the objects of `M^D`. -/
noncomputable instance EnrichedFunctorCategory.enrichedCategory : EnrichedCategory V T.Obj :=
  { Hom := fun X Y => @enrichedEnd V _ _ _ D _ M _ X Y (hEnd X Y)
    id := T.id
    comp := T.comp
    id_comp := T.id_comp
    comp_id := T.comp_id
    assoc := T.assoc }

/-- The ordinary category underlying `M^D`. Its objects are `V`-functors, and its morphisms from
`F` to `G` are the maps `𝟙 ⟶ ∫_d M(F d, G d)`. -/
abbrev EnrichedFunctorCategory.Underlying :=
  ForgetEnrichment V T.Obj

end FunctorCategory

/-! ### The tensor product of enriched categories -/

section Tensor

variable (𝒱 : Type u) [Category.{w} 𝒱] [MonoidalCategory 𝒱]

/-- The product of a `V`-category and a `W`-category, as a category enriched in `V × W`. Its
hom-objects, identities and composition are all computed coordinatewise. -/
instance EnrichedCategory.prod
    (𝒲 : Type u₂) [Category.{w} 𝒲] [MonoidalCategory 𝒲]
    (C : Type u₁) [EnrichedCategory 𝒱 C]
    (E : Type u₃) [EnrichedCategory 𝒲 E] :
    EnrichedCategory (𝒱 × 𝒲) (C × E) where
  Hom p q := (p.1 ⟶[𝒱] q.1, p.2 ⟶[𝒲] q.2)
  id p := (eId 𝒱 p.1, eId 𝒲 p.2)
  comp p q r := (eComp 𝒱 p.1 q.1 r.1, eComp 𝒲 p.2 q.2 r.2)
  id_comp p q := Prod.ext (e_id_comp 𝒱 p.1 q.1) (e_id_comp 𝒲 p.2 q.2)
  comp_id p q := Prod.ext (e_comp_id 𝒱 p.1 q.1) (e_comp_id 𝒲 p.2 q.2)
  assoc p q r s := Prod.ext (e_assoc 𝒱 p.1 q.1 r.1 s.1) (e_assoc 𝒲 p.2 q.2 r.2 s.2)

/-- The tensor product of `V`-categories `C` and `E`. An object is a pair of objects, a hom-object
is the tensor product of the two hom-objects, and composition is formed with the help of the
middle interchange in `V`. -/
abbrev EnrichedTensorProduct [BraidedCategory 𝒱]
    (𝒞 : Type u₁) [EnrichedCategory 𝒱 𝒞]
    (ℰ : Type u₃) [EnrichedCategory 𝒱 ℰ] := TransportEnrichment
  (MonoidalCategory.tensor 𝒱) (𝒞 × ℰ)

end Tensor

/-! ### Coends in the enriched sense -/

section Coend

open scoped MonoidalClosed

variable {V : Type u} [Category.{w} V]
  [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
variable {D : Type u₂} [EnrichedCategory V D]
variable {M : Type u₁} [EnrichedCategory V M]
variable (G : EnrichedFunctor V Dᵒᵖ V)

/-- For a contravariant `V`-functor `G` from `D` to `V`, the action `D(d, d') ⊗ G d' ⟶ G d`,
obtained from `D(d, d') ⟶ [G d', G d]` by evaluation. The inverse braiding is the right one here:
`Dᵒᵖ` composes by `β_` followed by the composition of `D`, and the inverse is what makes the
action associative. -/
abbrev EnrichedFunctor.contraAction (x y : D) : (x ⟶[V] y) ⊗ G.obj (op y) ⟶ G.obj (op x) :=
  G.map (op y) (op x) ▷ G.obj (op y) ≫ (β_ _ _).inv ≫
    (ihom.ev (G.obj (op y))).app (G.obj (op x))

variable (F : EnrichedFunctor V D M)

/-- A cowedge from the weight `G` and the diagram `F` to an object `pt` of `M`. It consists of
legs `G d ⟶ M(F d, pt)` such that two maps out of `D(d, d') ⊗ G d'` coincide: the one that acts on
`G` and applies the leg at `d`, and the one that acts on `F` and composes with the leg at `d'`.

If `M` is tensored, legs correspond to maps `G d ⊗ F d ⟶ pt`, and cowedges to coforks of the pair
`∐_{d,d'} D(d, d') ⊗ (G d' ⊗ F d) ⇉ ∐_d G d ⊗ F d`. The coequalizer of that pair is the functor
tensor product `G ⊗_D F`.

See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 11.1, (11.2), and prose after Remark 11.3; Loregian, Coend calculus, arXiv:1501.02503v6
Original citation: Riehl (2014), Categorical homotopy theory, p.106.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 11.1, (11.2), and prose after Remark 11.3; Loregian, Coend calculus, arXiv:1501.02503v6
Convention: `D(d, d')` is moved past `G d'` by the inverse of `β_ (G d') D(d, d')`, as the opposite `Dᵒᵖ` composes after `β_`; for a symmetric `V` this is the symmetry. -/
structure EnrichedCowedge where
  /-- The vertex of the cowedge. -/
  (pt : M)
  /-- The components of the cowedge. -/
  ι : ∀ d : D, G.obj (op d) ⟶ (F.obj d ⟶[V] pt)
  /-- The legs do not distinguish the action of `D` on `G` from its action on `F`. -/
  condition : ∀ x y : D,
    G.contraAction x y ≫ ι x = (F.map x y ⊗ₘ ι y) ≫
      eComp V (F.obj x) (F.obj y) pt

variable {G F}

/-- Universality of a cowedge in the enriched sense: `M(pt, m)` represents the parametrized
cowedges to `m`. Explicitly, given an object `A` of `V` and a compatible family
`G d ⊗ A ⟶ M(F d, m)`, there is a unique map `A ⟶ M(pt, m)` inducing it. -/
def EnrichedCowedge.IsUniversal (t : EnrichedCowedge G F) : Prop :=
  ∀ (n : M) (B : V) (ψ : ∀ x : D, G.obj (op x) ⊗ B ⟶ (F.obj x ⟶[V] n)),
    (∀ x y : D, (α_ _ _ _).inv ≫ G.contraAction x y ▷ B ≫ ψ x =
        (F.map x y ⊗ₘ ψ y) ≫ eComp V (F.obj x) (F.obj y) n) →
      ∃! k : B ⟶ (t.pt ⟶[V] n), ∀ x : D,
        (t.ι x ⊗ₘ k) ≫ eComp V (F.obj x) t.pt n = ψ x

/-- Taking the parameter to be `𝟙_ V` in the universal property shows that a universal cowedge is
initial among cowedges, with respect to morphisms of the underlying category of `M`. -/
theorem EnrichedCowedge.IsUniversal.underlying
    {c : EnrichedCowedge G F} (ht : c.IsUniversal) (s : EnrichedCowedge G F) :
    ∃! k : 𝟙_ V ⟶ (c.pt ⟶[V] s.pt), ∀ x : D,
      c.ι x ≫ (ρ_ _).inv ≫ _ ◁ k ≫ eComp V (F.obj x) c.pt s.pt = s.ι x := by
  -- Composing a leg with `k` amounts to tensoring the two, up to the right unitor.
  have leg_comp : ∀ (k : 𝟙_ V ⟶ (c.pt ⟶[V] s.pt)) (x : D),
      c.ι x ≫ (ρ_ _).inv ≫ (F.obj x ⟶[V] c.pt) ◁ k ≫ eComp V (F.obj x) c.pt s.pt =
        (ρ_ (G.obj (op x))).inv ≫ (c.ι x ⊗ₘ k) ≫ eComp V (F.obj x) c.pt s.pt := by
    intro k x
    rw [rightUnitor_inv_naturality_assoc, tensorHom_def, Category.assoc]
  -- The legs of `s`, precomposed with right unitors, form a family with parameter `𝟙_ V`.
  have family : ∀ x y : D,
      (α_ _ _ _).inv ≫ G.contraAction x y ▷ 𝟙_ V ≫ (ρ_ (G.obj (op x))).hom ≫ s.ι x =
        (F.map x y ⊗ₘ ((ρ_ (G.obj (op y))).hom ≫ s.ι y)) ≫
          eComp V (F.obj x) (F.obj y) s.pt := by
    intro x y
    rw [← whiskerLeft_comp_tensorHom_assoc, ← s.condition x y, rightUnitor_naturality_assoc,
      rightUnitor_tensor_hom, Category.assoc, Iso.inv_hom_id_assoc]
  obtain ⟨k, hk, unique⟩ :=
    ht s.pt (𝟙_ V) (fun x => (ρ_ (G.obj (op x))).hom ≫ s.ι x) family
  refine ⟨k, fun x => ?_, fun l hl => unique l fun x => ?_⟩
  · exact (leg_comp k x).trans ((Iso.inv_comp_eq (ρ_ (G.obj (op x)))).2 (hk x))
  · exact (Iso.inv_comp_eq (ρ_ (G.obj (op x)))).1 ((leg_comp l x).symm.trans (hl x))

variable (G F)

/-- The enriched coend of a weight and a diagram exists when they admit a cowedge that is
universal in the enriched sense. For `M` tensored and cotensored, this amounts to the existence of
the coequalizer defining `G ⊗_D F`.

See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 11.1, (11.2), and prose after Remark 11.3; Loregian, Coend calculus, arXiv:1501.02503v6
Original citation: Riehl (2014), Categorical homotopy theory, p.106.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 11.1, (11.2), and prose after Remark 11.3; Loregian, Coend calculus, arXiv:1501.02503v6
Original citation: Riehl (2014), Categorical homotopy theory, p.107.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §11,
prose after Remark 11.3; Riehl, Inductive presentations of generalized Reedy categories, Definition
2.7
Convention: coends have the enriched universal property (7.6.3); (7.6.1) when `M` is cotensored. -/
class HasEnrichedCoend : Prop where
  /-- Some cowedge is universal. -/
  exists_isUniversal :
    ∃ t : EnrichedCowedge G F, t.IsUniversal

/-- A choice of universal cowedge from `G` and `F`. The choice is harmless: between two universal
cowedges there is a unique isomorphism, in the underlying category of `M`, compatible with the
legs. -/
noncomputable def enrichedCoendCowedge
    [hCoend : HasEnrichedCoend G F] : EnrichedCowedge G F :=
  Classical.choose hCoend.exists_isUniversal

/-- The enriched coend `∫^d G d ⊗ F d`, namely the vertex of the chosen universal cowedge. It
agrees with the coequalizer `G ⊗_D F` whenever `M` is tensored and cotensored over `V` and that
coequalizer exists.

See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 11.1, (11.2), and prose after Remark 11.3; Loregian, Coend calculus, arXiv:1501.02503v6
Original citation: Riehl (2014), Categorical homotopy theory, p.106.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 11.1, (11.2), and prose after Remark 11.3; Loregian, Coend calculus, arXiv:1501.02503v6
Original citation: Riehl (2014), Categorical homotopy theory, p.107.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §11,
prose after Remark 11.3; Riehl, Inductive presentations of generalized Reedy categories, Definition
2.7
Convention: coends have the enriched universal property (7.6.3); (7.6.1) when `M` is cotensored. -/
noncomputable abbrev enrichedCoend [HasEnrichedCoend G F] : M := (enrichedCoendCowedge G F).pt

end Coend

end CategoryTheory
