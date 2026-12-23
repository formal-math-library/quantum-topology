import Canon.AlgebraicTopology.Quasicategory.Shape.LocallyConstant
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Enriched.FunctorCategory
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sheaves.Stalks

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  Enriched.FunctorCategory

namespace TopCat.Presheaf

variable {X : TopCat.{u}}

variable (X) in
/-- The Bousfield–Kan weight `W_R : V ↦ N{W ∈ R | V ≤ W}` of a family `R` of opens of `X`.
See more: Lurie, Higher Algebra, Definition A.4.4.
Catalogue: ht-def-shape-equivalence-2. -/
noncomputable def sieveWeight (R : Set (Opens X)) : X.Presheaf SSet.{u} where
  obj V := nerve (ObjectProperty.FullSubcategory fun W : Opens X => W ∈ R ∧ V.unop ≤ W)
  map h := nerveMap (ObjectProperty.ιOfLE fun _ hW => ⟨hW.1, (leOfHom h.unop).trans hW.2⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction `Map(W_{R'}, F) ⟶ Map(W_R, F)` along the inclusion of weights, for `R ⊆ R'`.
See more: Lurie, Higher Algebra, Definition A.4.4.
Catalogue: ht-def-shape-equivalence-2. -/
noncomputable def descentMap (F : X.Presheaf SSet.{u}) {R R' : Set (Opens X)} (h : R ⊆ R') :
    enrichedHom SSet.{u} (sieveWeight X R') F ⟶ enrichedHom SSet.{u} (sieveWeight X R) F :=
  (λ_ _).inv ≫ (homEquiv SSet.{u}
    { app _ := nerveMap (ObjectProperty.ιOfLE fun _ hW => ⟨h hW.1, hW.2⟩) } ▷ _) ≫
    enrichedComp SSet.{u} _ _ F

/-- A presheaf of spaces `F` on `X` is a sheaf (an object of `Shv(X)`): it is objectwise Kan and,
for every sieve `R` covering `U` (`⋃ R = U`), `Map(W_{↓U}, F) ⟶ Map(W_R, F)` is a weak equivalence.
See more: Lurie, Higher Algebra, Definition A.4.4.
Catalogue: ht-def-shape-equivalence-2. -/
def IsHomotopySheaf (F : X.Presheaf SSet.{u}) : Prop :=
  (∀ U, SSet.KanComplex (F.obj U)) ∧ ∀ (U : Opens X) (R : Set (Opens X)) (hR : R ⊆ Set.Iic U),
    IsLowerSet R → ⋃ V ∈ R, (V : Set X) = U → SSet.IsWeakEquivalence (descentMap F hR)

/-- A constant sheaf `π^* K` at a Kan complex `K`: a sheaf `C` with `K → Γ(X, C)` such that
`Map(C, G) → Map(K, Γ(X, G))` is a weak equivalence for every sheaf `G` (`π^* ⊣ π_*`).
See more: Lurie, Higher Algebra, Definition A.4.4.
Catalogue: ht-def-shape-equivalence-2. -/
structure ConstantSheaf (X : TopCat.{u}) (K : SSet.{u}) where
  /-- The sheaf `π^* K`. -/
  sheaf : X.Presheaf SSet.{u}
  /-- `π^* K` is a sheaf. -/
  isHomotopySheaf : IsHomotopySheaf sheaf
  /-- The unit `K → π_* π^* K = Γ(X, π^* K)`. -/
  unit : K ⟶ sheaf.obj (op ⊤)
  /-- The universal property of `π^* ⊣ π_*` at `K`. -/
  isUniversal : ∀ G : X.Presheaf SSet.{u}, IsHomotopySheaf G → SSet.IsWeakEquivalence
    (enrichedHomπ SSet.{u} sheaf G (op ⊤) ≫ eHomWhiskerRight SSet.{u} unit (G.obj (op ⊤)))

/-- A presheaf of spaces `A` is projectively cofibrant: every map `A ⟶ Q` lifts along every
objectwise trivial fibration `p : P ⟶ Q` (each `p_U` has the right lifting property with respect
to monomorphisms). For such `A` and objectwise Kan `F`, `Map(A, F)` is the derived mapping space.
See more: Lurie, Higher Topos Theory, Proposition A.2.8.2.
Catalogue: ht-def-foliated-sheaf-on-x-r. -/
def IsProjectivelyCofibrant (A : X.Presheaf SSet.{u}) : Prop :=
  ∀ ⦃P Q : X.Presheaf SSet.{u}⦄ (p : P ⟶ Q),
    (∀ U, (MorphismProperty.monomorphisms SSet.{u}).rlp (p.app U)) →
      ∀ a : A ⟶ Q, ∃ b : A ⟶ P, b ≫ p = a

/-- A sheaf `F` is hypercomplete: `F` is a sheaf and, for every ∞-connective map `g : A ⟶ B` of
projectively cofibrant sheaves (a weak equivalence on every stalk), `Map(B, F) ⟶ Map(A, F)` is a
weak equivalence. Every map of sheaves is one of cofibrant sheaves up to equivalence.
See more: Lurie, Higher Algebra, Definition A.2.4.
Catalogue: ht-def-foliated-sheaf-on-x-r. -/
def IsHypercomplete (F : X.Presheaf SSet.{u}) : Prop :=
  IsHomotopySheaf F ∧
  ∀ (A B : X.Presheaf SSet.{u}) (g : A ⟶ B), IsHomotopySheaf A → IsHomotopySheaf B →
    IsProjectivelyCofibrant A → IsProjectivelyCofibrant B →
    (∀ x : X, SSet.IsWeakEquivalence ((stalkFunctor SSet.{u} x).map g)) →
      SSet.IsWeakEquivalence ((λ_ _).inv ≫ homEquiv SSet.{u} g ▷ _ ≫ enrichedComp SSet.{u} A B F)

/-- The inclusion `i_x : ℝ → X × ℝ`, `r ↦ (x, r)`, of the fibre over `x`.
See more: Lurie, Higher Algebra, Definition A.2.4.
Catalogue: ht-def-foliated-sheaf-on-x-r. -/
def fiberInclusion (X : TopCat.{0}) (x : X) : TopCat.of ℝ ⟶ TopCat.of (X × ℝ) :=
  TopCat.ofHom ⟨fun r => (x, r), by fun_prop⟩

/-- A sheaf `F` on `X × ℝ` is foliated: it is hypercomplete (in particular a sheaf) and, for every
`x`, `F|{x}×ℝ` is constant: through a projectively cofibrant replacement `q : F' ⟶ F` (objectwise a
trivial fibration), some `F' → i_{x*} π^* K` makes every `Map(π^* K, H) → Map(F', i_{x*} H)` an
equivalence.
See more: Lurie, Higher Algebra, Definition A.2.4.
Catalogue: ht-def-foliated-sheaf-on-x-r. -/
def IsFoliated {X : TopCat.{0}} (F : (TopCat.of (X × ℝ)).Presheaf SSet.{0}) : Prop :=
  IsHypercomplete F ∧ ∀ x : X, ∃ (K : SSet.{0}) (_ : SSet.KanComplex K)
    (c : ConstantSheaf (TopCat.of ℝ) K) (F' : (TopCat.of (X × ℝ)).Presheaf SSet.{0}) (q : F' ⟶ F)
    (_ : IsProjectivelyCofibrant F')
    (_ : ∀ U, (MorphismProperty.monomorphisms SSet.{0}).rlp (q.app U))
    (ε : F' ⟶ (pushforward SSet.{0} (fiberInclusion X x)).obj c.sheaf),
    ∀ H : (TopCat.of ℝ).Presheaf SSet.{0}, IsHomotopySheaf H → SSet.IsWeakEquivalence
      (precompEnrichedHom SSet.{0} c.sheaf H (Opens.map (fiberInclusion X x)).op ≫ (λ_ _).inv ≫
        homEquiv SSet.{0} ε ▷ _ ≫ enrichedComp SSet.{0} _ _ _)

variable (X) in
/-- The poset of twisted arrows `V ⊆ U` of opens of `X`: the pairs `(op U, V)` with `V ≤ U`, a full
subcategory of `U(X)ᵒᵖ × U(X)`. A wide pair `V ⊆ U` maps to the narrower `V ⊆ V` and `U ⊆ U`.
See more: Lurie, Higher Algebra, Remark A.3.8.
Catalogue: ht-con-colimit-preserving-functor-f-shv-x-s-extending-u-sing-u. -/
abbrev TwistedOpens : Type u :=
  ObjectProperty.FullSubcategory fun p : (Opens X)ᵒᵖ × Opens X => p.2 ≤ p.1.unop

/-- The colimit-preserving `F : P(U(X)) → S` with `F(j U) ≃ Sing U`: the homotopy coend
`∫^U G(U) × U`, i.e. `Sing` of the homotopy colimit of `(V ⊆ U) ↦ |G(U)| × V`, whose spans
`|G(V)| × V ← |G(U)| × V → |G(U)| × U` glue the diagonal terms. Applied to sheaves it is
`F : Shv(X) → S`.
See more: Lurie, Higher Algebra, Remark A.3.8.
Catalogue: ht-con-colimit-preserving-functor-f-shv-x-s-extending-u-sing-u. -/
noncomputable def singularExtension (G : X.Presheaf SSet.{u}) : SSet.{u} :=
  toSSet.obj (TopCat.hocolim.{u, u} (ObjectProperty.ι _ ⋙
    (G ⋙ SSet.toTop).prod (Opens.toTopCat X) ⋙ tensor TopCat.{u} : TwistedOpens X ⥤ TopCat.{u}))

variable (X) in
/-- The colimit-preserving functor `F : P(U(X)) → S` of Remark A.3.8, on objects
`singularExtension`; on a map `τ : G ⟶ G'` it is `Sing` of the map of homotopy coends induced by
`|τ_U| × V : |G(U)| × V ⟶ |G'(U)| × V`. Restricted to sheaves it is `F : Shv(X) → S`.
See more: Lurie, Higher Algebra, Remark A.3.8.
Catalogue: ht-con-colimit-preserving-functor-f-shv-x-s-extending-u-sing-u. -/
noncomputable def singularExtensionFunctor : X.Presheaf SSet.{u} ⥤ SSet.{u} where
  obj := singularExtension
  map τ := toSSet.map (coend.map (Functor.whiskerLeft _ (Functor.whiskerLeft _
    ((Functor.whiskeringLeft _ _ _).map (Functor.whiskerLeft (ObjectProperty.ι _)
      (Functor.whiskerRight (NatTrans.prod (Functor.whiskerRight τ SSet.toTop) (𝟙 _))
        (tensor TopCat.{u})))))))
  map_id G := by
    dsimp only [singularExtension, TopCat.hocolim, TopCat.coendTensor]
    rw [← toSSet.map_id, ← coend.map_id]; congr 2; ext j k : 4
    simp only [Functor.whiskeringLeft, Functor.comp_obj, ObjectProperty.ι_obj, Functor.prod_obj,
      tensor_obj, Functor.flip_obj_obj, curriedTensor_obj_obj, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, tensor_map, NatTrans.prod_app_fst, NatTrans.prod_app_snd,
      NatTrans.id_app, tensorHom_id, Functor.whiskerLeft_twice, NatTrans.comp_app,
      Functor.associator_inv_app, Functor.flip_obj_map, curriedTensor_map_app,
      Functor.associator_hom_app, Category.comp_id, Category.id_comp]
    rw [NatTrans.id_app]
    simp only [CategoryTheory.Functor.map_id, id_whiskerRight]
  map_comp _ _ := by
    dsimp only [singularExtension, TopCat.hocolim, TopCat.coendTensor]
    rw [← toSSet.map_comp, coend.map_comp]; congr 2; ext j k : 4
    simp only [Functor.whiskeringLeft, Functor.comp_obj, ObjectProperty.ι_obj, Functor.prod_obj,
      tensor_obj, Functor.flip_obj_obj, curriedTensor_obj_obj, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, tensor_map, NatTrans.prod_app_fst, comp_app, Functor.map_comp,
      NatTrans.prod_app_snd, NatTrans.id_app, Functor.whiskerLeft_twice, NatTrans.comp_app,
      Functor.associator_inv_app, Functor.flip_obj_map, curriedTensor_map_app, ← tensorHom_id,
      associator_conjugation, id_tensorHom, whiskerLeft_id, Functor.associator_hom_app,
      Category.comp_id, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc]

end TopCat.Presheaf

namespace CategoryTheory.EnrichedFunctor

variable {X : Type v} [EnrichedCategory SSet.{w} X] {Y : Type*} [EnrichedCategory SSet.{w} Y]

/-- A geometric morphism `f^* : X → Y` of ∞-topoi is a shape equivalence: with `π^* : S → X` and
final `t`, `π_* π^* → π_* f_* f^* π^*` is an equivalence, i.e. every `f^*` on mapping spaces
`Map(t, π^* K) → Map(f^* t, f^* π^* K)`, `K` Kan, is a weak equivalence.
See more: Lurie, Higher Algebra, Definition A.4.2.
Catalogue: ht-def-shape-equivalence. -/
def IsShapeEquivalence (f : EnrichedFunctor SSet.{w} X Y) (π : EnrichedFunctor SSet.{w} SSet.{w} X)
    {t : X} (_ht : ∀ d : X, SSet.IsWeakEquivalence (toUnit (d ⟶[SSet.{w}] t))) : Prop :=
  ∀ (K : SSet.{w}) [SSet.KanComplex K], SSet.IsWeakEquivalence (f.map t (π.obj K))

end CategoryTheory.EnrichedFunctor

namespace TopCat

/-- A continuous map `f : X → Y` is a shape equivalence: `f^* : Shv(Y) → Shv(X)` is one, i.e. for
every Kan `K` and constant sheaves `π^*_Y K`, `π^*_X K`, every comparison `π^*_Y K → f_* π^*_X K`
under `K` is a weak equivalence on global sections `Γ(Y, π^*_Y K) → Γ(X, π^*_X K)`.
See more: Lurie, Higher Algebra, Definition A.4.4.
Catalogue: ht-def-shape-equivalence-2. -/
def IsShapeEquivalence {X Y : TopCat.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (K : SSet.{u}) [SSet.KanComplex K] (cY : Presheaf.ConstantSheaf Y K)
    (cX : Presheaf.ConstantSheaf X K)
    (φ : cY.sheaf ⟶ (Presheaf.pushforward SSet.{u} f).obj cX.sheaf),
    cY.unit ≫ φ.app (op ⊤) = cX.unit ≫ cX.sheaf.map (homOfLE le_top).op →
      SSet.IsWeakEquivalence (φ.app (op ⊤))

/-- A space `X` has singular shape: the counit `|Sing X| → X` is a shape equivalence.
See more: Lurie, Higher Algebra, Definition A.4.9.
Catalogue: ht-def-singular-shape. -/
def HasSingularShape (X : TopCat.{u}) : Prop :=
  IsShapeEquivalence (sSetTopAdj.counit.app X)

end TopCat
