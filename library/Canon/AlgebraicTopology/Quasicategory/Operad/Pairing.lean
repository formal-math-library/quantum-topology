import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule
import Canon.AlgebraicTopology.SimplicialSet.CategoryOfSimplices
import Canon.CategoryTheory.Comma.Final

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite SimplicialCategory

noncomputable section

namespace SimplexCategory

/-- The second summand `⦋n⦌ ⟶ ⦋n⦌ᵒᵖ ⋆ ⦋n⦌ = edgewise ⦋n⦌`, natural in `⦋n⦌`.
See more: Lurie, Higher Algebra, Construction 5.2.1.1.
See more: Lurie, Higher Algebra, Construction 5.2.1.9.
Catalogue: ht-con-duality-functor-of-a-representable-pairing. -/
def edgewiseInr : 𝟭 SimplexCategory ⟶ edgewise where
  app n := AugmentedSimplexCategory.inr' n n
  naturality n m f := (congrArg WithInitial.down (AugmentedSimplexCategory.inr_comp_tensorHom
    (show WithInitial.of (rev.obj n) ⟶ .of (rev.obj m) from rev.map f)
    (show WithInitial.of n ⟶ .of m from f))).symm

/-- The first summand `⦋n⦌ᵒᵖ ⟶ ⦋n⦌ᵒᵖ ⋆ ⦋n⦌ = edgewise ⦋n⦌`, natural in `⦋n⦌` (from `rev`).
See more: Lurie, Higher Algebra, Construction 5.2.1.1.
See more: Lurie, Higher Algebra, Construction 5.2.1.9.
Catalogue: ht-con-duality-functor-of-a-representable-pairing. -/
def edgewiseInl : rev ⟶ edgewise where
  app n := AugmentedSimplexCategory.inl' (rev.obj n) n
  naturality n m f := (congrArg WithInitial.down (AugmentedSimplexCategory.inl_comp_tensorHom
    (show WithInitial.of (rev.obj n) ⟶ .of (rev.obj m) from rev.map f)
    (show WithInitial.of n ⟶ .of m from f))).symm

end SimplexCategory

namespace SSet

/-- `sd_e X ⟶ X`: an `n`-simplex `⦋n⦌ᵒᵖ ⋆ ⦋n⦌ → X` restricted to the second summand. On vertices
it sends an edge `a → b` of `X` to its target `b`.
See more: Lurie, Higher Algebra, Construction 5.2.1.1.
See more: Lurie, Higher Algebra, Construction 5.2.1.9.
Catalogue: ht-con-duality-functor-of-a-representable-pairing. -/
def edgewiseSubdivision.toSelf (X : SSet.{u}) : edgewiseSubdivision.obj X ⟶ X :=
  Functor.whiskerRight (NatTrans.op SimplexCategory.edgewiseInr) X

/-- `sd_e X ⟶ Xᵒᵖ`: an `n`-simplex `⦋n⦌ᵒᵖ ⋆ ⦋n⦌ → X` restricted to the first summand. On vertices
it sends an edge `a → b` of `X` to its source `a`. `sd_e X → Xᵒᵖ × X` is a left fibration (the
twisted arrows of Segal); Lurie's `TwArr(X) → X × Xᵒᵖ` is its opposite.
See more: Lurie, Higher Algebra, Construction 5.2.1.1.
See more: Lurie, Higher Algebra, Construction 5.2.1.9.
Catalogue: ht-con-duality-functor-of-a-representable-pairing. -/
def edgewiseSubdivision.toOp (X : SSet.{u}) : edgewiseSubdivision.obj X ⟶ X.op :=
  Functor.whiskerRight (NatTrans.op SimplexCategory.edgewiseInl) X

/-- The comma of `F : Cᵒᵖ ⟶ D` in opposite form, `sd_e D ×_D Cᵒᵖ`: its vertices over
`(D, C) ∈ Dᵒᵖ × Cᵒᵖ` (legs `pullback.fst ≫ toOp D` and `pullback.snd`) are the edges `D → F C` of
`D`. It is the left fibration opposite to the right fibration over `C × D` classifying
`(C, D) ↦ Map_D(D, F C)`.
See more: Lurie, Higher Algebra, Construction 5.2.1.9.
See more: Lurie, DAG X: Formal moduli problems, Construction 3.1.3.
Catalogue: ht-con-duality-functor-of-a-representable-pairing. -/
abbrev dualityComma {C D : SSet.{u}} (F : C.op ⟶ D) : SSet.{u} :=
  pullback (edgewiseSubdivision.toSelf D) F

/-- The span shape `C ← M → D`, made small in universe `u`.
See more: Lurie, Higher Algebra, Definition 5.2.1.5.
See more: Lurie, DAG X: Formal moduli problems, Definition 3.1.1.
Catalogue: ht-def-pairing-of-categories. -/
abbrev PairingShape : Type u := AsSmall.{u} WalkingSpan

/-- A span `C ← M → D` of quasi-categories is a *pairing* if `λ = (λ_C, λ_D) : M → C × D` is a
right fibration: it lifts against every horn `Λ[n + 1, k + 1] ⊆ Δ[n + 1]`.
See more: Lurie, Higher Algebra, Definition 5.2.1.5.
See more: Lurie, DAG X: Formal moduli problems, Definition 3.1.1.
Catalogue: ht-def-pairing-of-categories. -/
def IsPairing (F : DiagramCategory QCat.KanCore.{u} PairingShape.{u}) : Prop :=
  rightHornInclusions.rlp (lift (F.map (AsSmall.up.map WalkingSpan.Hom.fst)).hom
    (F.map (AsSmall.up.map WalkingSpan.Hom.snd)).hom)

/-- Pairings of ∞-categories; as a full subcategory of spans, the simplicial category `CPair_Δ`.
See more: Lurie, Higher Algebra, Definition 5.2.1.5.
See more: Lurie, DAG X: Formal moduli problems, Definition 3.1.1.
Catalogue: ht-def-pairing-of-categories. -/
abbrev Pairing : Type (u + 1) := ObjectProperty.FullSubcategory IsPairing.{u}

namespace Pairing

variable (P : Pairing.{u})

/-- The total ∞-category `M` of a pairing.
See more: Lurie, Higher Algebra, Definition 5.2.1.5.
See more: Lurie, DAG X: Formal moduli problems, Definition 3.1.1.
Catalogue: ht-def-pairing-of-categories. -/
abbrev total : SSet.{u} := (P.obj.obj (AsSmall.up.obj WalkingSpan.zero)).obj

/-- The ∞-category `C` of a pairing.
See more: Lurie, Higher Algebra, Definition 5.2.1.5.
See more: Lurie, DAG X: Formal moduli problems, Definition 3.1.1.
Catalogue: ht-def-pairing-of-categories. -/
abbrev left : SSet.{u} := (P.obj.obj (AsSmall.up.obj WalkingSpan.left)).obj

/-- The ∞-category `D` of a pairing.
See more: Lurie, Higher Algebra, Definition 5.2.1.5.
See more: Lurie, DAG X: Formal moduli problems, Definition 3.1.1.
Catalogue: ht-def-pairing-of-categories. -/
abbrev right : SSet.{u} := (P.obj.obj (AsSmall.up.obj WalkingSpan.right)).obj

/-- The leg `λ_C : M → C`.
See more: Lurie, Higher Algebra, Definition 5.2.1.5.
See more: Lurie, DAG X: Formal moduli problems, Definition 3.1.1.
Catalogue: ht-def-pairing-of-categories. -/
abbrev projLeft : P.total ⟶ P.left := (P.obj.map (AsSmall.up.map WalkingSpan.Hom.fst)).hom

/-- The leg `λ_D : M → D`.
See more: Lurie, Higher Algebra, Definition 5.2.1.5.
See more: Lurie, DAG X: Formal moduli problems, Definition 3.1.1.
Catalogue: ht-def-pairing-of-categories. -/
abbrev projRight : P.total ⟶ P.right := (P.obj.map (AsSmall.up.map WalkingSpan.Hom.snd)).hom

/-- The swapped pairing `D ← M → C`, a pairing of `D` with `C` (`(λ_D, λ_C)` is `λ` followed by the
symmetry of `C × D`).
See more: Lurie, Higher Algebra, Construction 5.2.1.9.
See more: Lurie, DAG X: Formal moduli problems, Construction 3.1.3.
Catalogue: ht-con-duality-functor-of-a-representable-pairing. -/
def swap : Pairing.{u} :=
  ⟨(AsSmall.down ⋙ span (AsSmall.up.map WalkingSpan.Hom.snd) (AsSmall.up.map WalkingSpan.Hom.fst))
      ⋙ P.obj, by
    have h : lift P.projRight P.projLeft = lift P.projLeft P.projRight ≫ (β_ _ _).hom :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp only [lift_fst, lift_braiding_hom])
        (by simp only [lift_snd, lift_braiding_hom])
    change MorphismProperty.rlp _ (lift P.projRight P.projLeft)
    rw [h]
    exact MorphismProperty.comp_mem _ _ _ P.property (MorphismProperty.rlp_of_isIso _ _)⟩

end Pairing

/-- A vertex `m` of `M` is *final in its `p`-fibre*: it is a final vertex of `M ×_C {p(m)}`. For
`p = λ_C` these are the left universal objects, for `p = λ_D` the right universal objects.
Here `p` is an arbitrary map of simplicial sets; the printed notion is the case `p = P.projLeft`
or `p = P.projRight` of a `Pairing` `P`, the only cases the declarations of this module take.
Final is `SSet.IsHomTerminal`: for every vertex `w` of the fibre, the mapping space
`homSpace _ w m'` of edges from `w` to `m'` is a trivial fibration over `Δ⁰`.
Not claimed: that the fibre of an arbitrary `p` is a quasi-category (for the legs of a pairing it
is one), or agreement with another form of final object.
See more: Lurie, Higher Algebra, Definition 5.2.1.8.
See more: Lurie, DAG X: Formal moduli problems, Definition 3.1.2.
Catalogue: ht-def-left-right-universal-objects-and-representable-pairings-of-i. -/
def IsFinalInFiber {M C : SSet.{u}} (p : M ⟶ C) (m : M _⦋0⦌) : Prop :=
  ∃ m' : (fiber p (p.app _ m)) _⦋0⦌, (pullback.fst _ _ : fiber p _ ⟶ M).app _ m' = m ∧
    IsHomTerminal (fiber p (p.app _ m)) m'

namespace Pairing

variable (P : Pairing.{u})

/-- `M_L`: the full subcategory of `M` on the left universal objects.
See more: Lurie, Higher Algebra, Definition 5.2.1.8.
See more: Lurie, DAG X: Formal moduli problems, Definition 3.1.2.
Catalogue: ht-def-left-right-universal-objects-and-representable-pairings-of-i. -/
def leftUniversal : P.total.Subcomplex := fullSubcomplex _ (IsFinalInFiber P.projLeft)

/-- `M_R`: the full subcategory of `M` on the right universal objects.
See more: Lurie, Higher Algebra, Definition 5.2.1.8.
See more: Lurie, DAG X: Formal moduli problems, Definition 3.1.2.
Catalogue: ht-def-left-right-universal-objects-and-representable-pairings-of-i. -/
def rightUniversal : P.total.Subcomplex := fullSubcomplex _ (IsFinalInFiber P.projRight)

/-- `λ` is *left representable*: over every object of `C` lies a left universal object.
See more: Lurie, Higher Algebra, Definition 5.2.1.8.
See more: Lurie, DAG X: Formal moduli problems, Definition 3.1.2.
Catalogue: ht-def-left-right-universal-objects-and-representable-pairings-of-i. -/
def IsLeftRepresentable : Prop :=
  ∀ c : P.left _⦋0⦌, ∃ m, P.projLeft.app _ m = c ∧ IsFinalInFiber P.projLeft m

/-- `λ` is *right representable*: over every object of `D` lies a right universal object.
See more: Lurie, Higher Algebra, Definition 5.2.1.8.
See more: Lurie, DAG X: Formal moduli problems, Definition 3.1.2.
Catalogue: ht-def-left-right-universal-objects-and-representable-pairings-of-i. -/
def IsRightRepresentable : Prop :=
  ∀ d : P.right _⦋0⦌, ∃ m, P.projRight.app _ m = d ∧ IsFinalInFiber P.projRight m

/-- The functor `γ : M → M'` of a morphism of pairings `(α, β, γ)`.
See more: Lurie, Higher Algebra, Construction 5.2.1.14.
See more: Lurie, DAG X: Formal moduli problems, Construction 4.2.7.
Catalogue: ht-con-category-cpair-of-pairings-of-categories. -/
abbrev totalMap {P Q : Pairing.{u}} (f : P ⟶ Q) : P.total ⟶ Q.total :=
  (f.hom.app (AsSmall.up.obj WalkingSpan.zero)).hom

/-- A morphism of pairings is *right representable* if `γ` preserves right universal objects.
See more: Lurie, Higher Algebra, Variant 5.2.1.16.
See more: Lurie, DAG X: Formal moduli problems, Construction 4.2.7, unnumbered definition within,
p. 108.
Catalogue: ht-def-category-of-right-representable-pairings-cpairr. -/
def IsRightRepresentableHom {P Q : Pairing.{u}} (f : P ⟶ Q) : Prop :=
  ∀ m, IsFinalInFiber P.projRight m → IsFinalInFiber Q.projRight ((totalMap f).app _ m)

/-- A morphism of pairings is *left representable* if `γ` preserves left universal objects.
See more: Lurie, Higher Algebra, Variant 5.2.1.16.
See more: Lurie, DAG X: Formal moduli problems, Construction 4.2.7, unnumbered definition within,
p. 108.
Catalogue: ht-def-category-of-right-representable-pairings-cpairr. -/
def IsLeftRepresentableHom {P Q : Pairing.{u}} (f : P ⟶ Q) : Prop :=
  ∀ m, IsFinalInFiber P.projLeft m → IsFinalInFiber Q.projLeft ((totalMap f).app _ m)

/-- The *duality functor* `D_λ : Cᵒᵖ → D` of a left representable pairing: a left universal
object `u_C` over each `(C, D_λ C)`, and an equivalence of left fibrations over `Cᵒᵖ × Dᵒᵖ` between
`Mᵒᵖ` and the comma `sd_e D ×_D Cᵒᵖ` of `D_λ`, given as a span of trivial fibrations over the base
(by Ken Brown's lemma every such equivalence is one). So `M ×_{C×D} {(C, D)} ≃ Map_D(D, D_λ C)`
naturally, which pins `D_λ` up to natural equivalence. For a right representable pairing,
`D'_λ : Dᵒᵖ → C` is `P.swap.DualityFunctor`.
See more: Lurie, Higher Algebra, Construction 5.2.1.9.
See more: Lurie, DAG X: Formal moduli problems, Construction 3.1.3.
Catalogue: ht-con-duality-functor-of-a-representable-pairing. -/
structure DualityFunctor where
  /-- The functor `D_λ : Cᵒᵖ → D`. -/
  toFun : P.left.op ⟶ P.right
  /-- The left universal object `u_C` over `(C, D_λ C)`. -/
  univ : P.left _⦋0⦌ → P.total _⦋0⦌
  univ_final (c : P.left _⦋0⦌) : IsFinalInFiber P.projLeft (univ c)
  projLeft_univ (c : P.left _⦋0⦌) : P.projLeft.app _ (univ c) = c
  projRight_univ (c : P.left _⦋0⦌) :
    P.projRight.app _ (univ c) = toFun.app _ (opObjEquiv.symm c)
  /-- The apex `W` of the span `Mᵒᵖ ← W → sd_e D ×_D Cᵒᵖ`. -/
  apex : SSet.{u}
  /-- `W → Mᵒᵖ`. -/
  toTotal : apex ⟶ P.total.op
  /-- `W → sd_e D ×_D Cᵒᵖ`. -/
  toComma : apex ⟶ dualityComma toFun
  toTotal_mem : trivialFibrations toTotal
  toComma_mem : trivialFibrations toComma
  toTotal_left : toTotal ≫ opFunctor.map P.projLeft = toComma ≫ pullback.snd _ _
  toTotal_right : toTotal ≫ opFunctor.map P.projRight =
    toComma ≫ pullback.fst _ _ ≫ edgewiseSubdivision.toOp P.right

/-- `λ` is *weakly reduced*: `M` has an object that is initial and whose images in `C` and `D`
are initial.
See more: Lurie, Higher Algebra, Definition 5.2.4.1.
Catalogue: ht-def-weakly-reduced-pairing-of-categories. -/
def IsWeaklyReduced : Prop :=
  ∃ m, IsHomInitial P.total m ∧ IsHomInitial P.left (P.projLeft.app _ m) ∧
    IsHomInitial P.right (P.projRight.app _ m)

/-- `λ` is *reduced*: `C`, `D` have initial objects `1_C`, `1_D`, and `M ×_D {1_D} → C`,
`M ×_C {1_C} → D` are trivial Kan fibrations.
See more: Lurie, Higher Algebra, Definition 5.2.4.1.
Catalogue: ht-def-reduced-pairing-of-categories. -/
def IsReduced : Prop :=
  ∃ c d, IsHomInitial P.left c ∧ IsHomInitial P.right d ∧
    trivialFibrations (pullback.fst P.projRight (const (X := Δ[0]) d) ≫ P.projLeft) ∧
    trivialFibrations (pullback.fst P.projLeft (const (X := Δ[0]) c) ≫ P.projRight)

/-- A morphism of weakly reduced pairings is *reduced* if `γ` preserves initial objects.
Weak reducedness of `P` and `Q` is not assumed here (`cPairWRed` asks it of both ends), so the
predicate holds vacuously when `P.total` has no initial object.
Not claimed: that `α` and `β` then preserve initial objects (the print's parenthesis).
See more: Lurie, Higher Algebra, Definition 5.2.4.3.
Catalogue: ht-con-categories-cpair-wred-and-cpair-red-of-weakly-reduced-and-re. -/
def IsReducedHom {P Q : Pairing.{u}} (f : P ⟶ Q) : Prop :=
  ∀ m, IsHomInitial P.total m → IsHomInitial Q.total ((totalMap f).app _ m)

end Pairing

/-- `CPair`: the simplicial nerve of the simplicial category `CPair_Δ` of pairings.
See more: Lurie, Higher Algebra, Construction 5.2.1.14.
See more: Lurie, DAG X: Formal moduli problems, Construction 4.2.7.
Catalogue: ht-con-category-cpair-of-pairings-of-categories. -/
abbrev cPair : SSet.{u + 1} := SimplicialNerve Pairing.{u}

/-- The morphism of pairings `s(0) → s(1)` underlying an edge `s` of `CPair`.
See more: Lurie, Higher Algebra, Construction 5.2.1.14.
See more: Lurie, DAG X: Formal moduli problems, Construction 4.2.7.
Catalogue: ht-con-category-cpair-of-pairings-of-categories. -/
def cPair.edgeHom (s : cPair.{u} _⦋1⦌) : s.obj ⟨⟨0⟩⟩ ⟶ s.obj ⟨⟨1⟩⟩ :=
  (SimplicialCategory.homEquiv' _ _).symm ((s.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app _
    (SimplicialCategory.homEquiv' _ _
      { I := Set.univ, left := trivial, right := trivial
        left_le := fun k _ => show (0 : Fin 2) ≤ k.down from Fin.zero_le _
        le_right := fun k _ => show k.down ≤ 1 from Fin.le_last _ }))

/-- `CPairR`: right representable pairings and right representable morphisms.
See more: Lurie, Higher Algebra, Variant 5.2.1.16.
See more: Lurie, DAG X: Formal moduli problems, Construction 4.2.7, unnumbered definition within,
p. 108.
Catalogue: ht-def-category-of-right-representable-pairings-cpairr. -/
def cPairR : cPair.{u}.Subcomplex := Subcomplex.largestWith _ 1 fun s =>
  (s.obj ⟨⟨0⟩⟩).IsRightRepresentable ∧ (s.obj ⟨⟨1⟩⟩).IsRightRepresentable ∧
    Pairing.IsRightRepresentableHom (cPair.edgeHom s)

/-- `CPairL`: left representable pairings and left representable morphisms.
See more: Lurie, Higher Algebra, Variant 5.2.1.16.
See more: Lurie, DAG X: Formal moduli problems, Construction 4.2.7, unnumbered definition within,
p. 108.
Catalogue: ht-def-category-of-right-representable-pairings-cpairr. -/
def cPairL : cPair.{u}.Subcomplex := Subcomplex.largestWith _ 1 fun s =>
  (s.obj ⟨⟨0⟩⟩).IsLeftRepresentable ∧ (s.obj ⟨⟨1⟩⟩).IsLeftRepresentable ∧
    Pairing.IsLeftRepresentableHom (cPair.edgeHom s)

/-- `CPair^wred`: weakly reduced pairings and reduced morphisms.
See more: Lurie, Higher Algebra, Definition 5.2.4.3.
Catalogue: ht-con-categories-cpair-wred-and-cpair-red-of-weakly-reduced-and-re. -/
def cPairWRed : cPair.{u}.Subcomplex := Subcomplex.largestWith _ 1 fun s =>
  (s.obj ⟨⟨0⟩⟩).IsWeaklyReduced ∧ (s.obj ⟨⟨1⟩⟩).IsWeaklyReduced ∧
    Pairing.IsReducedHom (cPair.edgeHom s)

/-- `CPair^red`: the full subcategory of `CPair^wred` on the reduced pairings.
See more: Lurie, Higher Algebra, Definition 5.2.4.3.
Catalogue: ht-con-categories-cpair-wred-and-cpair-red-of-weakly-reduced-and-re. -/
def cPairRed : cPair.{u}.Subcomplex :=
  cPairWRed ⊓ fullSubcomplex _ fun v => (v.obj ⟨⟨0⟩⟩).IsReduced

section Reduction

variable {M C D : SSet.{u}} (pC : M ⟶ C) (pD : M ⟶ D)

/-- `C⋆` (with `p = λ_D`, `E = D`) or `D⋆` (with `p = λ_C`, `E = C`): the full subcomplex of
`M` on the objects whose image under `p` is initial.
See more: Lurie, Higher Algebra, Construction 5.2.4.12.
Catalogue: ht-con-reduction-of-a-weakly-reduced-pairing-of-categories. -/
def reductionFactor {E : SSet.{u}} (p : M ⟶ E) : M.Subcomplex :=
  fullSubcomplex M fun m => IsHomInitial E (p.app _ m)

/-- `C ×_{Fun(Δ¹, C)} Fun(Δ¹, M)`: edges of `M` whose image under `p` is degenerate.
See more: Lurie, Higher Algebra, Construction 5.2.4.12.
Catalogue: ht-con-reduction-of-a-weakly-reduced-pairing-of-categories. -/
abbrev verticalArrows {E : SSet.{u}} (p : M ⟶ E) : SSet.{u} :=
  pullback ((ihom Δ[1]).map p) (curry (snd Δ[1] E))

/-- Evaluation of a vertical arrow at the vertex `i` of `Δ¹`: its source for `i = 0`, its target
for `i = 1`. An auxiliary device, not named in the print: it evaluates an arrow of `M` whose
`p`-image is degenerate; `i = 1` gives the fibre product over `Fun({1}, M)` and `γ`, `i = 0` the
forgetful functors `λ⋆_C`, `λ⋆_D`.
See more: Lurie, Higher Algebra, Construction 5.2.4.12.
Catalogue: ht-con-reduction-of-a-weakly-reduced-pairing-of-categories. -/
abbrev verticalArrows.ev {E : SSet.{u}} (p : M ⟶ E) (i : Fin 2) : verticalArrows p ⟶ M :=
  pullback.fst _ _ ≫ evalAt M (stdSimplex.obj₀Equiv.symm i)

/-- `C →α M ←β D` with `λ_C(α)`, `λ_D(β)` degenerate, a common target, `C ∈ C⋆`, `D ∈ D⋆`: `M⋆`.
See more: Lurie, Higher Algebra, Construction 5.2.4.12.
Catalogue: ht-con-reduction-of-a-weakly-reduced-pairing-of-categories. -/
def reductionTotal : (pullback (verticalArrows.ev pC 1) (verticalArrows.ev pD 1)).Subcomplex :=
  fullSubcomplex _ fun x =>
    IsHomInitial D (pD.app _ ((pullback.fst _ _ ≫ verticalArrows.ev pC 0).app _ x)) ∧
      IsHomInitial C (pC.app _ ((pullback.snd _ _ ≫ verticalArrows.ev pD 0).app _ x))

/-- `λ⋆ = λ⋆_C × λ⋆_D : M⋆ → C⋆ × D⋆`, `(C → M ← D) ↦ (C, D)`.
See more: Lurie, Higher Algebra, Construction 5.2.4.12.
Catalogue: ht-con-reduction-of-a-weakly-reduced-pairing-of-categories. -/
def reductionProj : (reductionTotal pC pD).toSSet ⟶
    (reductionFactor pD).toSSet ⊗ (reductionFactor pC).toSSet :=
  lift (Subcomplex.lift ((reductionTotal pC pD).ι ≫ pullback.fst _ _ ≫ verticalArrows.ev pC 0)
      (by rintro n _ ⟨x, rfl⟩ f; rw [← NatTrans.naturality_apply]; exact (x.2 f).1))
    (Subcomplex.lift ((reductionTotal pC pD).ι ≫ pullback.snd _ _ ≫ verticalArrows.ev pD 0)
      (by rintro n _ ⟨x, rfl⟩ f; rw [← NatTrans.naturality_apply]; exact (x.2 f).2))

/-- `γ : M⋆ → M`, `(C → M ← D) ↦ M`.
See more: Lurie, Higher Algebra, Construction 5.2.4.12.
Catalogue: ht-con-reduction-of-a-weakly-reduced-pairing-of-categories. -/
def reductionToTotal : (reductionTotal pC pD).toSSet ⟶ M :=
  (reductionTotal pC pD).ι ≫ pullback.fst _ _ ≫ verticalArrows.ev pC 1

end Reduction

/-- The map of join slices `X_{x/} → Y_{g(x)/}` induced by `g : X ⟶ Y`.
See more: Lurie, Higher Algebra, Notation 5.2.4.14.
Catalogue: ht-not-reduced-pairing-associated-to-a-pointed-pairing. -/
def underSliceMap {X Y : SSet.{u}} (g : X ⟶ Y) (x : X _⦋0⦌) :
    underSlice x ⟶ underSlice (g.app _ x) where
  app _ := ↾fun f => ⟨f.1 ≫ g,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) f.2).trans (const_comp _ _))⟩
  naturality _ _ _ := by ext f; exact Subtype.ext (Category.assoc _ _ _)

/-- The reduced pairing associated to the pointed pairing `(λ, 1_M)`: `λ⋆` of the coslice
pairing `M_{1_M/} → C_{1_C/} × D_{1_D/}`.
See more: Lurie, Higher Algebra, Notation 5.2.4.14.
Catalogue: ht-not-reduced-pairing-associated-to-a-pointed-pairing. -/
def Pairing.pointedReduction (P : Pairing.{u}) (m : P.total _⦋0⦌) :=
  reductionProj (underSliceMap P.projLeft m) (underSliceMap P.projRight m)

end SSet
