import Canon.LanglandsStatement.DetRatio
import Canon.LanglandsStatement.RootedGlobalChain
import Canon.LanglandsStatement.SemilinearTransfer

/-!
# Maps from chains with roots on the curve to chains with roots on discs

A run of steps on the discs under a chain on the curve has a cut just before it and one just after
it.  Given an identification `χ` of the ratio of a line `L` at these cuts with the relative
determinant of the run, a map of chains with roots is a map of chains with, for every run, a map
from the ratio of the roots at its two cuts to the root of the run that squares to `χ` and takes
composites to products.  On one step this is the map from the Hecke stack with two roots to its
local version with one.

## Main definitions

* `LanglandsStatement.RootedColourChain k H X`: chains with roots on discs, over operations with a
  colour as output.
* `LanglandsStatement.RootedCrossChain χ A B`: the maps to them from a chain with roots on the
  curve.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands
open scoped TensorProduct

namespace LanglandsStatement

/-- A node without punctured labels that restricts to another is that node: a colour in one set
only would reach a punctured label. -/
theorem GlobalNode.eq_of_le {ρ : ModuleOperation.{w}} {n n' : GlobalNode ρ} (h : n ≤ n')
    (hn' : n'.punctured = ∅) : n = n' := by
  refine GlobalNode.ext (Set.ext fun a => ?_) ((Set.subset_empty_iff.1 (hn' ▸ h.1)).trans hn'.symm)
  by_contra ha
  have hact : a ∈ ModuleOperation.actingInputs ρ := by
    by_contra hn
    exact ha (iff_of_false (fun hm => hn (n.inputs_subset hm)) fun hm => hn (n'.inputs_subset hm))
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hact.1
  have := h.2 a ha (l 0) ⟨l, hl, 0, rfl⟩
  rw [hn'] at this
  exact this

namespace RootedGlobalChain

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}

/-- The root at a cut, over the algebra of the chain. -/
abbrev rootModule (A : RootedGlobalChain.{u, w} L) (c : GlobalCut A.chain.operation) :
    ModuleCat.{u} A.chain.algebra :=
  A.root c

/-- The line at a cut, over the algebra of the chain. -/
abbrev lineModule (A : RootedGlobalChain.{u, w} L) (c : GlobalCut A.chain.operation) :
    ModuleCat.{u} A.chain.algebra :=
  L.module (A.chain.cutBundle c.1 c.2)

/-- The roots at equal cuts are the same. -/
def rootCast (A : RootedGlobalChain.{u, w} L) {c c' : GlobalCut A.chain.operation} (e : c = c') :
    A.rootModule c →ₗ[A.chain.algebra] A.rootModule c' :=
  Eq.rec (motive := fun c' _ => A.rootModule c →ₗ[A.chain.algebra] A.rootModule c')
    LinearMap.id e

@[simp]
theorem rootCast_rfl (A : RootedGlobalChain.{u, w} L) {c : GlobalCut A.chain.operation}
    (e : c = c) : A.rootCast e = LinearMap.id :=
  rfl

theorem rootCast_rootCast (A : RootedGlobalChain.{u, w} L) {c c' c'' : GlobalCut A.chain.operation}
    (e : c = c') (e' : c' = c'') (x : A.rootModule c) :
    A.rootCast e' (A.rootCast e x) = A.rootCast (e.trans e') x := by
  subst e e'
  rfl

/-- Maps that agree through the identifications of their cuts agree through any others. -/
theorem rootCast_congr (A : RootedGlobalChain.{u, w} L)
    {a b a' b' p q : GlobalCut A.chain.operation}
    {u : A.rootModule a →ₗ[A.chain.algebra] A.rootModule b}
    {u' : A.rootModule a' →ₗ[A.chain.algebra] A.rootModule b'} {eb : a = a'} {ea : b = b'}
    (h : ∀ x, u' (A.rootCast eb x) = A.rootCast ea (u x)) (i : p = a) (i' : p = a') (j : b = q)
    (j' : b' = q) (x : A.rootModule p) :
    A.rootCast j' (u' (A.rootCast i' x)) = A.rootCast j (u (A.rootCast i x)) := by
  subst eb ea i j
  exact h x

instance (A : RootedGlobalChain.{u, w} L) (c : GlobalCut A.chain.operation) :
    Module.Invertible A.chain.algebra (A.rootModule c) :=
  A.invertible c

instance (A : RootedGlobalChain.{u, w} L) (c : GlobalCut A.chain.operation) :
    Module.Invertible A.chain.algebra (A.lineModule c) :=
  L.invertible (A.chain.cutBundle c.1 c.2)

/-- The map of the line along the map of bundles at cuts. -/
def lineMap {A A' : RootedGlobalChain.{u, w} L} (g : GlobalChain.Hom A'.chain A.chain)
    {D : GlobalCut A'.chain.operation} {c : GlobalCut A.chain.operation}
    (h : D.1 ≤ c.1.lift g.operation) :
    A'.lineModule D →ₛₗ[g.map.hom.toRingHom] A.lineModule c where
  toFun := L.map (GlobalChain.cutMap g h)
  map_add' := map_add _
  map_smul' r x := L.map_smul (GlobalChain.cutMap g h) r x

theorem span_range_lineMap {A A' : RootedGlobalChain.{u, w} L}
    (g : GlobalChain.Hom A'.chain A.chain)
    {D : GlobalCut A'.chain.operation} {c : GlobalCut A.chain.operation}
    (h : D.1 ≤ c.1.lift g.operation) :
    Submodule.span A.chain.algebra (Set.range (lineMap g h)) = ⊤ :=
  L.span_range_map (GlobalChain.cutMap g h)

variable {A A' A'' : RootedGlobalChain.{u, w} L}

/-- The map of the roots of a morphism at a cut and its lift. -/
def Hom.rootMap (g : Hom A' A) {D : GlobalCut A'.chain.operation}
    {c : GlobalCut A.chain.operation} (e : D = c.lift g.chain.operation) :
    A'.rootModule D →ₛₗ[g.chain.map.hom.toRingHom] A.rootModule c where
  toFun := (g.root e).root
  map_add' := map_add _
  map_smul' r x := by
    refine ((g.root e).root_smul r x).trans ?_
    exact congrArg
      (fun φ : A'.chain.cutBundle D.1 D.2 ⟶ A.chain.cutBundle c.1 c.2 =>
        φ.map.hom r • (show A.rootModule c from (g.root e).root x)) (g.root_point e)

theorem Hom.span_range_rootMap (g : Hom A' A) {D : GlobalCut A'.chain.operation}
    {c : GlobalCut A.chain.operation} (e : D = c.lift g.chain.operation) :
    Submodule.span A.chain.algebra (Set.range (g.rootMap e)) = ⊤ :=
  (g.root e).span_range_root

theorem Hom.rootMap_rootCast (g : Hom A' A) {D D' : GlobalCut A'.chain.operation}
    {c c' : GlobalCut A.chain.operation} (a : D = D') (b : c = c')
    (e : D = c.lift g.chain.operation) (e' : D' = c'.lift g.chain.operation)
    (x : A'.rootModule D) :
    A.rootCast b (g.rootMap e x) = g.rootMap e' (A'.rootCast a x) := by
  subst a b
  rfl

theorem Hom.square_rootMap (g : Hom A' A) {D : GlobalCut A'.chain.operation}
    {c : GlobalCut A.chain.operation} (e : D = c.lift g.chain.operation)
    (h : D.1 ≤ c.1.lift g.chain.operation) (x y : A'.rootModule D) :
    lineMap g.chain h (A'.square D x y) = A.square c (g.rootMap e x) (g.rootMap e y) :=
  (DFunLike.congr_fun (congrArg L.map (g.root_point e)) _).symm.trans
    ((g.root e).map_square x y)

theorem castPoint_root {D c : GlobalCut A.chain.operation} (e : D = c) (x : A.rootModule D) :
    (castPoint e).root x = A.rootCast e x := by
  subst e
  rfl

theorem rootMap_id {D c : GlobalCut A.chain.operation}
    (e : D = c.lift (Hom.id A).chain.operation) (x : A.rootModule D) :
    (Hom.id A).rootMap e x = A.rootCast (eq_of_eq_lift_id e) x :=
  castPoint_root (eq_of_eq_lift_id e) x

theorem rootMap_comp (f : Hom A'' A') (g : Hom A' A) {D : GlobalCut A''.chain.operation}
    {E : GlobalCut A'.chain.operation} {c : GlobalCut A.chain.operation}
    (h : D = c.lift (Hom.comp f g).chain.operation) (h₁ : D = E.lift f.chain.operation)
    (h₂ : E = c.lift g.chain.operation) (x : A''.rootModule D) :
    (Hom.comp f g).rootMap h x = g.rootMap h₂ (f.rootMap h₁ x) :=
  congrArg (fun m : A''.rootPoint D ⟶ A.rootPoint c => m.root x) (Hom.comp_root f g h h₁ h₂)

end RootedGlobalChain

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

variable (k H X) in
/-- A chain with roots on discs over an operation of Hecke actions with a colour as output. -/
structure RootedColourChain : Type (max (u + 1) w) where
  /-- The operation. -/
  operation : ColourOperation.{w}
  /-- The chain with roots. -/
  point : RootedChainPoint.{u, w} k H X
  operation_eq : point.chain.operation = ColourOperation.toFactorisation.obj operation

namespace RootedColourChain

/-- The chain under a chain with roots. -/
abbrev colourChain (B : RootedColourChain.{u, w} k H X) : ColourChain.{u, w} X (hopfGroup k H) :=
  ⟨B.operation, B.point.chain, B.operation_eq⟩

/-- The root of a run, over the algebra of the chain under the point. -/
abbrev rootModule (B : RootedColourChain.{u, w} k H X) (D : RootSet B.colourChain.chain.operation) :
    ModuleCat.{u} B.colourChain.chain.algebra :=
  B.point.root D

/-- The square of the root of a run, for the chain under the point. -/
@[reducible] def square (B : RootedColourChain.{u, w} k H X)
    (D : RootSet B.colourChain.chain.operation) :
    B.colourChain.chain.SquareMap D (B.rootModule D) := by
  with_reducible exact B.point.square D

/-- A morphism: a map of the operations and one of the chains with roots over it. -/
structure Hom (B C : RootedColourChain.{u, w} k H X) where
  /-- The map of operations. -/
  operation : B.operation ⟶ C.operation
  /-- The map of chains with roots. -/
  point : B.point ⟶ C.point
  operation_eq : eqToHom B.operation_eq.symm ≫
    ChainPoint.Hom.operation (RootedChainPoint.Hom.chain point) ≫ eqToHom C.operation_eq =
      ColourOperation.toFactorisation.map operation

/-- The morphism of chains under a morphism of chains with roots. -/
abbrev Hom.colourChain {B C : RootedColourChain.{u, w} k H X} (f : Hom B C) :
    B.colourChain ⟶ C.colourChain :=
  ⟨f.operation, RootedChainPoint.Hom.chain f.point, f.operation_eq⟩

theorem Hom.ext' {B C : RootedColourChain.{u, w} k H X} {f g : Hom B C}
    (h : f.operation = g.operation) (h' : f.point = g.point) : f = g := by
  cases f; cases g; cases h; cases h'; rfl

/-- The category of chains with roots on discs over operations with a colour as output: the maps are
those of operations and of chains with roots over them.  `X` is any proper scheme over any field and
the group any affine algebraic group; in the source `X` is a smooth projective curve over an
algebraically closed field of characteristic zero and the group is reductive.

See more: gaitsgory-outline-gl2 p.34 ; glc-i-construction-functor p.9
Convention: the local Hecke spaces of all such operations at once, with square roots of the relative determinants. -/
instance category : Category (RootedColourChain.{u, w} k H X) where
  Hom := Hom
  id B := ⟨𝟙 _, 𝟙 _, (𝟙 B.colourChain : B.colourChain ⟶ B.colourChain).operation_eq⟩
  comp f g := ⟨f.operation ≫ g.operation, f.point ≫ g.point,
    (f.colourChain ≫ g.colourChain).operation_eq⟩
  id_comp _ := Hom.ext' (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext' (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext' (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- Forgetting the roots of an identity. -/
theorem colourChain_id (B : RootedColourChain.{u, w} k H X) :
    Hom.colourChain (𝟙 B : B ⟶ B) = 𝟙 B.colourChain :=
  rfl

/-- Forgetting the roots of a composite. -/
theorem colourChain_comp {B C D : RootedColourChain.{u, w} k H X} (h : B ⟶ C) (h' : C ⟶ D) :
    Hom.colourChain (h ≫ h') = Hom.colourChain h ≫ Hom.colourChain h' :=
  rfl

variable (k H X) in
/-- Forgetting the roots. -/
def toColourChain : RootedColourChain.{u, w} k H X ⥤ ColourChain.{u, w} X (hopfGroup k H) where
  obj B := B.colourChain
  map {_ _} (f : Hom _ _) := f.colourChain

variable (k H X) in
/-- The chain with roots of the point. -/
def toPoint : RootedColourChain.{u, w} k H X ⥤ RootedChainPoint.{u, w} k H X where
  obj B := B.point
  map {_ _} (f : Hom _ _) := f.point

end RootedColourChain

variable {L : StackLine (bunStack X (hopfGroup k H))}

namespace CrossChain

variable {A : RootedGlobalChain.{u, w} L} {B : ColourChain.{u, w} X (hopfGroup k H)}

/-- The cut before the steps of a run. -/
abbrev cutBefore (f : CrossChain A.chain B) (D : RootSet B.chain.operation) :
    GlobalCut A.chain.operation :=
  f.cut D.before rfl

/-- The cut after the steps of a run. -/
abbrev cutAfter (f : CrossChain A.chain B) (D : RootSet B.chain.operation) :
    GlobalCut A.chain.operation :=
  f.cut D.after rfl

/-- The ratio of the roots at the cuts before and after a run: the maps between them. -/
abbrev RootRatio (f : CrossChain A.chain B) (D : RootSet B.chain.operation) : Type u :=
  A.rootModule (f.cutBefore D) →ₗ[A.chain.algebra] A.rootModule (f.cutAfter D)

/-- Restrictions of nodes without punctures give equal cuts. -/
theorem cut_eq_of_le (f : CrossChain A.chain B) {n n' : ChainNode B.chain.operation} (h : n ≤ n')
    (hs : n'.support.Nonempty) (hn : n.punctured = ∅) (hn' : n'.punctured = ∅) :
    f.cut n hn = f.cut n' hn' :=
  Subtype.ext (GlobalNode.eq_of_le
    (f.operation.lift_mono (B.node_mono h) (B.node_support_nonempty hs))
    (f.lift_punctured_eq_empty hn'))

variable {D₁ D₂ D₃ : RootSet B.chain.operation}

theorem cutBefore_split (f : CrossChain A.chain B) (h : RootSet.IsSplit D₁ D₂ D₃) :
    f.cutBefore D₃ = f.cutBefore D₁ :=
  f.cut_eq_of_le h.before_le_left D₁.labels_nonempty rfl rfl

theorem cutAfter_split (f : CrossChain A.chain B) (h : RootSet.IsSplit D₁ D₂ D₃) :
    f.cutAfter D₂ = f.cutAfter D₃ :=
  (f.cut_eq_of_le h.after_le_right D₂.labels_nonempty rfl rfl).symm

theorem cut_split (f : CrossChain A.chain B) (h : RootSet.IsSplit D₁ D₂ D₃) :
    f.cutAfter D₁ = f.cutBefore D₂ :=
  ((f.cut_eq_of_le h.middle_le_left D₁.labels_nonempty rfl rfl).symm.trans
    (f.cut_eq_of_le h.middle_le_right D₂.labels_nonempty rfl rfl))

/-- The ratio over a run of the ratios over an earlier and a later one. -/
def composeRatio (f : CrossChain A.chain B) (h : RootSet.IsSplit D₁ D₂ D₃) (u₁ : f.RootRatio D₁)
    (u₂ : f.RootRatio D₂) : f.RootRatio D₃ :=
  A.rootCast (f.cutAfter_split h) ∘ₗ u₂ ∘ₗ A.rootCast (f.cut_split h) ∘ₗ u₁ ∘ₗ
    A.rootCast (f.cutBefore_split h)

/-- A map between the lines at the cuts of a run is the product of two ratios of roots: it
commutes with the squares. -/
def IsRatioProduct (f : CrossChain A.chain B) (D : RootSet B.chain.operation) (u v : f.RootRatio D)
    (w : f.LineRatio L D.before D.after rfl rfl) : Prop :=
  ∀ x y : A.rootModule (f.cutBefore D),
    w (A.square (f.cutBefore D) x y) = A.square (f.cutAfter D) (u x) (v y)

end CrossChain

namespace CrossChain

variable {A : RootedGlobalChain.{u, w} L} {B : ColourChain.{u, w} X (hopfGroup k H)}
  (f : CrossChain A.chain B) {D : RootSet B.chain.operation} {M : ModuleCat.{u} B.chain.algebra}

/-- The square of the image of two ratios of roots is the image of their product. -/
def RootSquaresTo (r : f.RootRatio D →ₛₗ[f.map.hom.toRingHom] M) (sq : B.chain.SquareMap D M)
    (χ : f.RatioMap L D) : Prop :=
  ∀ (u v : f.RootRatio D) (w : f.LineRatio L D.before D.after rfl rfl),
    f.IsRatioProduct D u v w → sq (r u ⊗ₜ r v) = χ w

end CrossChain

/-- A map from a chain with roots on the curve to one on discs: a map of chains and, for every
run, a spanning map from the ratio of the roots at its cuts to its root, whose square is `χ` and
which takes composites to products.  Here the line has to be the determinant line of the stack of
bundles, and `χ` has to identify its ratios with the relative determinants, compatibly with maps of
chains and with composites.  Any `χ` that does so is allowed; the source has the canonical one.

`X` is any proper scheme over any field and the group any affine algebraic group; in the source `X`
is a smooth projective curve over a field of characteristic zero and the group is reductive.

For a single step this is the map from the Hecke stack of the curve to the local one, on points
with square roots of the determinant lines (glc-ii-kac-moody-fle, pages 106 to 108).

See more: glc-i-construction-functor p.9
Convention: one step gives the map of groupoids (10.2) of GLC II with roots; the ratio of two roots is read as the maps from the first to the second, which is the same for invertible modules; `χ` identifies the ratio of the line at the two cuts with the relative determinant of the run; any such `χ` is allowed. -/
structure RootedCrossChain (χ : RatioFamily.{u, w} L) (A : RootedGlobalChain.{u, w} L)
    (B : RootedColourChain.{u, w} k H X) : Type u where
  /-- The map of chains. -/
  chain : CrossChain A.chain B.colourChain
  /-- The map from the ratio of roots to the root of a run. -/
  root (D : RootSet B.colourChain.chain.operation) :
    chain.RootRatio D →ₛₗ[chain.map.hom.toRingHom] B.rootModule D
  /-- The image of the ratio of roots spans. -/
  span_root (D : RootSet B.colourChain.chain.operation) :
    Submodule.span B.colourChain.chain.algebra (Set.range (root D)) = ⊤
  /-- The square of the image of two ratios of roots is the image of their product. -/
  root_square (D : RootSet B.colourChain.chain.operation) (u v : chain.RootRatio D)
    (w : chain.LineRatio L D.before D.after rfl rfl) (h : chain.IsRatioProduct D u v w) :
    B.square D (root D u ⊗ₜ root D v) = χ chain D w
  /-- The image of a composite is the product of the images. -/
  root_mul {D₁ D₂ D₃ : RootSet B.colourChain.chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    (u₁ : chain.RootRatio D₁) (u₂ : chain.RootRatio D₂) :
    root D₃ (chain.composeRatio h u₁ u₂) = B.point.mul h (root D₁ u₁ ⊗ₜ root D₂ u₂)
  /-- `χ` identifies the ratios of the line with the relative determinants. -/
  isDetRatio : IsDetRatio χ := by assumption

namespace CrossChain

variable {A A' : RootedGlobalChain.{u, w} L} {B B' : ColourChain.{u, w} X (hopfGroup k H)}

theorem cutBefore_precomp (f : CrossChain A.chain B) (g : A' ⟶ A)
    (D : RootSet B.chain.operation) : (f.precomp g.chain).cutBefore D =
      (f.cutBefore D).lift g.chain.operation :=
  Subtype.ext (f.operation.lift_precomp (GlobalChain.Hom.operation g.chain) (B.node D.before))

theorem cutAfter_precomp (f : CrossChain A.chain B) (g : A' ⟶ A)
    (D : RootSet B.chain.operation) : (f.precomp g.chain).cutAfter D =
      (f.cutAfter D).lift g.chain.operation :=
  Subtype.ext (f.operation.lift_precomp (GlobalChain.Hom.operation g.chain) (B.node D.after))

/-- The ratio of roots of a map after a morphism of chains with roots. -/
def transferRatio (f : CrossChain A.chain B) (g : A' ⟶ A) (D : RootSet B.chain.operation) :
    (f.precomp g.chain).RootRatio D →ₛₗ[g.chain.map.hom.toRingHom] f.RootRatio D :=
  transfer (g.span_range_rootMap (f.cutBefore_precomp g D))
    (g.rootMap (f.cutAfter_precomp g D))

theorem transferRatio_apply (f : CrossChain A.chain B) (g : A' ⟶ A)
    (D : RootSet B.chain.operation) (u : (f.precomp g.chain).RootRatio D)
    (x : A'.rootModule ((f.precomp g.chain).cutBefore D)) :
    f.transferRatio g D u (g.rootMap (f.cutBefore_precomp g D) x) =
      g.rootMap (f.cutAfter_precomp g D) (u x) :=
  transfer_apply _ _ _ _

theorem span_range_transferRatio (f : CrossChain A.chain B) (g : A' ⟶ A)
    (D : RootSet B.chain.operation) :
    Submodule.span A.chain.algebra (Set.range (f.transferRatio g D)) = ⊤ :=
  span_range_transfer _ (g.span_range_rootMap _)

/-- Transfer takes a product of ratios to one. -/
theorem exists_isRatioProduct_precomp (f : CrossChain A.chain B) (g : A' ⟶ A)
    {D : RootSet B.chain.operation} {u v : (f.precomp g.chain).RootRatio D}
    {w' : (f.precomp g.chain).LineRatio L D.before D.after rfl rfl}
    (h : (f.precomp g.chain).IsRatioProduct D u v w') :
    ∃ w : f.LineRatio L D.before D.after rfl rfl,
      f.IsRatioProduct D (f.transferRatio g D u) (f.transferRatio g D v) w ∧
        L.Carries (f.precompCutMap g.chain D.before rfl) (f.precompCutMap g.chain D.after rfl)
          w' w := by
  have hb := (f.operation.lift_precomp (GlobalChain.Hom.operation g.chain) (B.node D.before)).le
  have ha := (f.operation.lift_precomp (GlobalChain.Hom.operation g.chain) (B.node D.after)).le
  let lb := RootedGlobalChain.lineMap (A := A) (A' := A') g.chain
    (D := (f.precomp g.chain).cutBefore D) (c := f.cutBefore D) hb
  let la := RootedGlobalChain.lineMap (A := A) (A' := A') g.chain
    (D := (f.precomp g.chain).cutAfter D) (c := f.cutAfter D) ha
  let w₀ : A'.lineModule ((f.precomp g.chain).cutBefore D) →ₗ[A'.chain.algebra]
      A'.lineModule ((f.precomp g.chain).cutAfter D) := w'
  let w : A.lineModule (f.cutBefore D) →ₗ[A.chain.algebra] A.lineModule (f.cutAfter D) :=
    transfer (RootedGlobalChain.span_range_lineMap g.chain hb) la w₀
  have hw : ∀ z, w (lb z) = la (w₀ z) := transfer_apply _ _ _
  refine ⟨w, ?_, hw⟩
  let U := f.transferRatio g D u
  let V := f.transferRatio g D v
  let sb : A.rootModule (f.cutBefore D) →ₗ[A.chain.algebra] A.rootModule (f.cutBefore D)
      →ₗ[A.chain.algebra] A.lineModule (f.cutBefore D) := A.square (f.cutBefore D)
  let sa : A.rootModule (f.cutAfter D) →ₗ[A.chain.algebra] A.rootModule (f.cutAfter D)
      →ₗ[A.chain.algebra] A.lineModule (f.cutAfter D) := A.square (f.cutAfter D)
  suffices sb.compr₂ w = sa.compl₁₂ U V from fun x y => LinearMap.congr_fun₂ this x y
  have hs := g.span_range_rootMap (f.cutBefore_precomp g D)
  refine LinearMap.ext_on hs ?_
  rintro _ ⟨a, rfl⟩
  refine LinearMap.ext_on hs ?_
  rintro _ ⟨b, rfl⟩
  change w (A.square _ (g.rootMap _ a) (g.rootMap _ b)) =
    A.square _ (f.transferRatio g D u (g.rootMap _ a)) (f.transferRatio g D v (g.rootMap _ b))
  rw [← g.square_rootMap (f.cutBefore_precomp g D) hb, f.transferRatio_apply,
    f.transferRatio_apply, ← g.square_rootMap (f.cutAfter_precomp g D) ha]
  exact (hw _).trans (congrArg la (h a b))

/-- Transfer takes composites to composites. -/
theorem transferRatio_composeRatio (f : CrossChain A.chain B) (g : A' ⟶ A)
    {D₁ D₂ D₃ : RootSet B.chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    (u₁ : (f.precomp g.chain).RootRatio D₁) (u₂ : (f.precomp g.chain).RootRatio D₂) :
    f.transferRatio g D₃ ((f.precomp g.chain).composeRatio h u₁ u₂) =
      f.composeRatio h (f.transferRatio g D₁ u₁) (f.transferRatio g D₂ u₂) :=
  transfer_eq _ _ fun x => by
    simp only [composeRatio, LinearMap.comp_apply]
    rw [g.rootMap_rootCast ((f.precomp g.chain).cutBefore_split h) (f.cutBefore_split h) _
        (f.cutBefore_precomp g D₁), transferRatio_apply,
      g.rootMap_rootCast ((f.precomp g.chain).cut_split h) (f.cut_split h) _
        (f.cutBefore_precomp g D₂), transferRatio_apply,
      g.rootMap_rootCast ((f.precomp g.chain).cutAfter_split h) (f.cutAfter_split h) _
        (f.cutAfter_precomp g D₃)]

theorem cut_postcomp (f : CrossChain A.chain B) (h : B ⟶ B') {n : ChainNode B.chain.operation}
    {n' : ChainNode B'.chain.operation}
    (hle : n ≤ n'.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h)))
    (hs : n'.support.Nonempty) (hn : n.punctured = ∅) (hn' : n'.punctured = ∅) :
    f.cut n hn = (f.postcomp h).cut n' hn' :=
  Subtype.ext (GlobalNode.eq_of_le
    ((f.operation.lift_mono (B.node_mono hle) (B.node_support_nonempty (hs.image _))).trans
      ((f.operation.lift_postcomp (ColourChain.Hom.operation h) (B'.node n')).trans
        (congrArg f.operation.lift (ColourChain.node_lift h n').symm)).ge)
    ((f.postcomp h).lift_punctured_eq_empty hn'))

variable (f : CrossChain A.chain B) (h : B ⟶ B') {D : RootSet B.chain.operation}
  {D' : RootSet B'.chain.operation}

theorem cutBefore_postcomp
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D') :
    f.cutBefore D = (f.postcomp h).cutBefore D' :=
  f.cut_postcomp h hD.before_le_lift D'.labels_nonempty rfl rfl

theorem cutAfter_postcomp
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D') :
    f.cutAfter D = (f.postcomp h).cutAfter D' :=
  f.cut_postcomp h hD.after_le_lift D'.labels_nonempty rfl rfl

/-- The ratio of roots over the run under a run of a part. -/
def pullRatio (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D') :
    (f.postcomp h).RootRatio D' →ₗ[A.chain.algebra] f.RootRatio D where
  toFun u := A.rootCast (f.cutAfter_postcomp h hD).symm ∘ₗ u ∘ₗ
    A.rootCast (f.cutBefore_postcomp h hD)
  map_add' u v := by rw [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' r u := by rw [LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

theorem pullRatio_apply
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    (u : (f.postcomp h).RootRatio D') (x : A.rootModule (f.cutBefore D)) :
    f.pullRatio h hD u x = A.rootCast (f.cutAfter_postcomp h hD).symm
      (u (A.rootCast (f.cutBefore_postcomp h hD) x)) :=
  rfl

theorem surjective_pullRatio
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D') :
    Function.Surjective (f.pullRatio h hD) := fun u =>
  ⟨A.rootCast (f.cutAfter_postcomp h hD) ∘ₗ u ∘ₗ A.rootCast (f.cutBefore_postcomp h hD).symm,
    LinearMap.ext fun x => by
      rw [pullRatio_apply]
      simp [RootedGlobalChain.rootCast_rootCast]⟩

omit [Algebra.FiniteType k H] in
/-- Equal cuts: a product of ratios at one is carried to one at the other. -/
theorem exists_carried {c c' d d' : GlobalCut A.chain.operation} (e : c = c') (e' : d = d')
    (hc : c.1 ≤ c'.1.lift (GlobalChain.Hom.id A.chain).operation)
    (hd : d.1 ≤ d'.1.lift (GlobalChain.Hom.id A.chain).operation)
    (u v : A.rootModule c' →ₗ[A.chain.algebra] A.rootModule d')
    (w' : A.lineModule c' →ₗ[A.chain.algebra] A.lineModule d')
    (hw : ∀ x y, w' (A.square c' x y) = A.square d' (u x) (v y)) :
    ∃ w : A.lineModule c →ₗ[A.chain.algebra] A.lineModule d,
      (∀ z, w' (L.map (GlobalChain.cutMap (GlobalChain.Hom.id A.chain) hc) z) =
        L.map (GlobalChain.cutMap (GlobalChain.Hom.id A.chain) hd) (w z)) ∧
      ∀ x y, w (A.square c x y) = A.square d (A.rootCast e'.symm (u (A.rootCast e x)))
        (A.rootCast e'.symm (v (A.rootCast e y))) := by
  subst e e'
  refine ⟨w', fun z => ?_, fun x y => hw x y⟩
  rw [GlobalChain.cutMap_id, GlobalChain.cutMap_id]
  exact (congrArg w' (L.map_id _ _)).trans (L.map_id _ _).symm

/-- The image after transfer squares to `χ`. -/
theorem rootSquaresTo_precomp (f : CrossChain A.chain B) (g : A' ⟶ A)
    {D : RootSet B.chain.operation} {M : ModuleCat.{u} B.chain.algebra} {sq : B.chain.SquareMap D M}
    {r : f.RootRatio D →ₛₗ[f.map.hom.toRingHom] M}
    {r' : (f.precomp g.chain).RootRatio D →ₛₗ[(f.precomp g.chain).map.hom.toRingHom] M}
    (hr : ∀ u, r' u = r (f.transferRatio g D u)) {χ : f.RatioMap L D}
    {χ' : (f.precomp g.chain).RatioMap L D} (hs : f.RootSquaresTo r sq χ)
    (hχ : ∀ (w' : (f.precomp g.chain).LineRatio L D.before D.after rfl rfl)
      (w : f.LineRatio L D.before D.after rfl rfl),
      L.Carries (f.precompCutMap g.chain D.before rfl) (f.precompCutMap g.chain D.after rfl) w' w →
        χ' w' = χ w) :
    (f.precomp g.chain).RootSquaresTo r' sq χ' := by
  intro u v w' hw
  refine Exists.elim (f.exists_isRatioProduct_precomp g hw) fun w hh => ?_
  refine (congrArg sq (congrArg₂ (TensorProduct.tmul _) (hr u) (hr v))).trans ?_
  exact (hs _ _ w hh.1).trans (hχ _ _ hh.2).symm

/-- Pulling back takes a product of ratios to one that corresponds to it. -/
theorem exists_isRatioProduct_postcomp
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    {u v : (f.postcomp h).RootRatio D'} {w' : (f.postcomp h).LineRatio L D'.before D'.after rfl rfl}
    (hw : (f.postcomp h).IsRatioProduct D' u v w') :
    ∃ w : f.LineRatio L D.before D.after rfl rfl,
      f.IsRatioProduct D (f.pullRatio h hD u) (f.pullRatio h hD v) w ∧
        L.Carries (f.postcompCutMap h hD.before_le_lift D'.labels_nonempty rfl rfl)
          (f.postcompCutMap h hD.after_le_lift D'.labels_nonempty rfl rfl) w w' := by
  obtain ⟨w, hwc, hwp⟩ := exists_carried (A := A) (f.cutBefore_postcomp h hD)
    (f.cutAfter_postcomp h hD)
    ((congrArg Subtype.val (f.cutBefore_postcomp h hD)).le.trans (GlobalNode.lift_id _).ge)
    ((congrArg Subtype.val (f.cutAfter_postcomp h hD)).le.trans (GlobalNode.lift_id _).ge)
    u v w' hw
  exact ⟨w, hwp, hwc⟩

/-- The image after a map of chains on discs squares to `χ` there. -/
theorem rootSquaresTo_postcomp
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    {M : ModuleCat.{u} B.chain.algebra} {N : ModuleCat.{u} B'.chain.algebra}
    {sq : B.chain.SquareMap D M} {sq' : B'.chain.SquareMap D' N}
    {φ : M →ₛₗ[(ColourChain.Hom.chain h).map.hom.toRingHom] N}
    (hφ : ∀ x y, ChainPoint.IsRunPushed (ColourChain.Hom.chain h) hD (sq (x ⊗ₜ y))
      (sq' (φ x ⊗ₜ φ y)))
    {r : f.RootRatio D →ₛₗ[f.map.hom.toRingHom] M}
    {r' : (f.postcomp h).RootRatio D' →ₛₗ[(f.postcomp h).map.hom.toRingHom] N}
    (hr : ∀ u, r' u = φ (r (f.pullRatio h hD u))) {χ : f.RatioMap L D}
    {χ' : (f.postcomp h).RatioMap L D'} (hs : f.RootSquaresTo r sq χ)
    (hχ : ∀ (w : f.LineRatio L D.before D.after rfl rfl)
      (w' : (f.postcomp h).LineRatio L D'.before D'.after rfl rfl),
      L.Carries (f.postcompCutMap h hD.before_le_lift D'.labels_nonempty rfl rfl)
          (f.postcompCutMap h hD.after_le_lift D'.labels_nonempty rfl rfl) w w' →
        ∀ z : B'.chain.RunDet D',
          ChainPoint.IsRunPushed (ColourChain.Hom.chain h) hD (χ w) z ↔ z = χ' w') :
    (f.postcomp h).RootSquaresTo r' sq' χ' := by
  intro u v w' hw
  refine Exists.elim (f.exists_isRatioProduct_postcomp h hD hw) fun w hh => ?_
  refine (hχ w w' hh.2 _).1 ?_
  exact (congrArg₂ (ChainPoint.IsRunPushed (ColourChain.Hom.chain h) hD)
    (hs (f.pullRatio h hD u) (f.pullRatio h hD v) w hh.1)
    (congrArg sq' (congrArg₂ (TensorProduct.tmul _) (hr u) (hr v)).symm)).mp (hφ _ _)

/-- Transfer along a composite is one transfer after the other. -/
theorem transferRatio_comp {A'' : RootedGlobalChain.{u, w} L} (f : CrossChain A.chain B)
    (g' : A'' ⟶ A') (g : A' ⟶ A) {D : RootSet B.chain.operation}
    {u : (f.precomp (RootedGlobalChain.Hom.comp g' g).chain).RootRatio D}
    {u' : ((f.precomp g.chain).precomp g'.chain).RootRatio D}
    {eb : (f.precomp (RootedGlobalChain.Hom.comp g' g).chain).cutBefore D =
      ((f.precomp g.chain).precomp g'.chain).cutBefore D}
    {ea : (f.precomp (RootedGlobalChain.Hom.comp g' g).chain).cutAfter D =
      ((f.precomp g.chain).precomp g'.chain).cutAfter D}
    (hu : ∀ x, u' (A''.rootCast eb x) = A''.rootCast ea (u x)) :
    f.transferRatio (RootedGlobalChain.Hom.comp g' g) D u =
      f.transferRatio g D ((f.precomp g.chain).transferRatio g' D u') := by
  have hb := (f.precomp g.chain).cutBefore_precomp g' D
  have ha := (f.precomp g.chain).cutAfter_precomp g' D
  refine transfer_eq _ _ fun x => ?_
  rw [RootedGlobalChain.rootMap_comp g' g _ (eb.trans hb) (f.cutBefore_precomp g D),
    RootedGlobalChain.rootMap_comp g' g _ (ea.trans ha) (f.cutAfter_precomp g D)]
  have h₁ : g'.rootMap (eb.trans hb) x = g'.rootMap hb (A''.rootCast eb x) :=
    g'.rootMap_rootCast eb rfl _ hb x
  have h₂ : g'.rootMap (ea.trans ha) (u x) = g'.rootMap ha (A''.rootCast ea (u x)) :=
    g'.rootMap_rootCast ea rfl _ ha (u x)
  rw [h₁, h₂, ← hu x]
  exact (f.transferRatio_apply g D _ _).trans
    (congrArg _ ((f.precomp g.chain).transferRatio_apply g' D u' _))

/-- Pulling back is the identification of the cuts. -/
theorem pullRatio_eq (f : CrossChain A.chain B) (h : B ⟶ B') {D : RootSet B.chain.operation}
    {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    {u : (f.postcomp h).RootRatio D'} {u' : f.RootRatio D}
    {eb : (f.postcomp h).cutBefore D' = f.cutBefore D}
    {ea : (f.postcomp h).cutAfter D' = f.cutAfter D}
    (hu : ∀ x, u' (A.rootCast eb x) = A.rootCast ea (u x)) : f.pullRatio h hD u = u' :=
  LinearMap.ext fun x =>
    (A.rootCast_congr hu (f.cutBefore_postcomp _ hD) rfl ea rfl x).symm

/-- Pulling back twice is pulling back once. -/
theorem pullRatio_comp {B'' : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A.chain B)
    (h : B ⟶ B') (h' : B' ⟶ B'')
    (h'' : B ⟶ B'') {D₀ : RootSet B.chain.operation}
    {D₁ : RootSet B'.chain.operation} {D : RootSet B''.chain.operation}
    (e₁ : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D₀ D₁)
    (e₂ : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h')) D₁ D)
    (e : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h'')) D₀ D)
    {u : (f.postcomp h'').RootRatio D} {u' : ((f.postcomp h).postcomp h').RootRatio D}
    {eb : (f.postcomp h'').cutBefore D = ((f.postcomp h).postcomp h').cutBefore D}
    {ea : (f.postcomp h'').cutAfter D = ((f.postcomp h).postcomp h').cutAfter D}
    (hu : ∀ x, u' (A.rootCast eb x) = A.rootCast ea (u x)) :
    f.pullRatio h'' e u = f.pullRatio h e₁ ((f.postcomp h).pullRatio h' e₂ u') :=
  LinearMap.ext fun x => by
    rw [pullRatio_apply, pullRatio_apply, pullRatio_apply, RootedGlobalChain.rootCast_rootCast,
      RootedGlobalChain.rootCast_rootCast]
    exact (A.rootCast_congr hu _ _ _ _ x).symm

/-- Transfer commutes with pulling back. -/
theorem transferRatio_pullRatio (f : CrossChain A.chain B) (g : A' ⟶ A) (h : B ⟶ B')
    {D₀ : RootSet B.chain.operation} {D : RootSet B'.chain.operation}
    (e : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D₀ D)
    {u : ((f.precomp g.chain).postcomp h).RootRatio D}
    {u' : ((f.postcomp h).precomp g.chain).RootRatio D}
    {eb : ((f.precomp g.chain).postcomp h).cutBefore D =
      ((f.postcomp h).precomp g.chain).cutBefore D}
    {ea : ((f.precomp g.chain).postcomp h).cutAfter D =
      ((f.postcomp h).precomp g.chain).cutAfter D}
    (hu : ∀ x, u' (A'.rootCast eb x) = A'.rootCast ea (u x)) :
    f.transferRatio g D₀ ((f.precomp g.chain).pullRatio h e u) =
      f.pullRatio h e ((f.postcomp h).transferRatio g D u') := by
  refine transfer_eq _ _ fun x => ?_
  rw [pullRatio_apply,
    g.rootMap_rootCast (((f.precomp g.chain).cutBefore_postcomp h e).trans eb)
      (f.cutBefore_postcomp h e) _ ((f.postcomp h).cutBefore_precomp g D),
    transferRatio_apply,
    g.rootMap_rootCast (ea.symm.trans ((f.precomp g.chain).cutAfter_postcomp h e).symm)
      (f.cutAfter_postcomp h e).symm _ (f.cutAfter_precomp g _)]
  exact congrArg _ (A'.rootCast_congr hu _ _ _ _ x)

end CrossChain

namespace RootedCrossChain

variable {χ : RatioFamily.{u, w} L} {A A' A'' : RootedGlobalChain.{u, w} L}
  {B B' B'' : RootedColourChain.{u, w} k H X}

theorem ext' {f g : RootedCrossChain χ A B} (hc : f.chain = g.chain)
    (hr : ∀ (D : RootSet B.colourChain.chain.operation) (u : f.chain.RootRatio D)
      (u' : g.chain.RootRatio D),
      (∀ (eb : f.chain.cutBefore D = g.chain.cutBefore D)
        (ea : f.chain.cutAfter D = g.chain.cutAfter D) x,
          u' (A.rootCast eb x) = A.rootCast ea (u x)) → f.root D u = g.root D u') : f = g := by
  obtain ⟨c, r, _, _, _⟩ := f
  obtain ⟨c', r', _, _, _⟩ := g
  dsimp only at hc
  subst hc
  obtain rfl : r = r' := funext fun D => LinearMap.ext fun u => hr D u u fun _ _ _ => rfl
  rfl

/-- The roots of a map after a morphism of chains with roots on the curve, in the generality of
`RootedCrossChain`: any proper scheme over any field and any affine algebraic group.

See more: glc-i-construction-functor p.9 ; gaitsgory-outline-gl2 p.34
Convention: the map from the global gerbes of square roots to the local ones, on ratios of roots, after a map of chains on the curve. -/
@[reducible] def precompRoot (g : A' ⟶ A) (f : RootedCrossChain χ A B)
    (D : RootSet B.colourChain.chain.operation) :
    (f.chain.precomp g.chain).RootRatio D →ₛₗ[(f.chain.precomp g.chain).map.hom.toRingHom]
      B.rootModule D :=
  compSemilinear (fun _ => rfl) (f.root D) (f.chain.transferRatio g D)

/-- They span. -/
theorem span_precompRoot (g : A' ⟶ A) (f : RootedCrossChain χ A B)
    (D : RootSet B.colourChain.chain.operation) :
    Submodule.span B.colourChain.chain.algebra (Set.range (f.precompRoot g D)) = ⊤ :=
  span_range_compSemilinear _ _ _ (f.span_root D) (f.chain.span_range_transferRatio g D)

/-- They square to `χ`. -/
theorem square_precompRoot (g : A' ⟶ A) (f : RootedCrossChain χ A B) (hχ : IsDetRatio χ)
    (D : RootSet B.colourChain.chain.operation) (u v : (f.chain.precomp g.chain).RootRatio D)
    (w : (f.chain.precomp g.chain).LineRatio L D.before D.after rfl rfl)
    (h : (f.chain.precomp g.chain).IsRatioProduct D u v w) :
    B.square D (f.precompRoot g D u ⊗ₜ f.precompRoot g D v) = χ (f.chain.precomp g.chain) D w :=
  f.chain.rootSquaresTo_precomp g (fun _ => rfl) (f.root_square D) (hχ.precomp f.chain g.chain D)
    u v w h

/-- They take composites to products. -/
theorem mul_precompRoot (g : A' ⟶ A) (f : RootedCrossChain χ A B)
    {D₁ D₂ D₃ : RootSet B.colourChain.chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    (u₁ : (f.chain.precomp g.chain).RootRatio D₁) (u₂ : (f.chain.precomp g.chain).RootRatio D₂) :
    f.precompRoot g D₃ ((f.chain.precomp g.chain).composeRatio h u₁ u₂) =
      B.point.mul h (f.precompRoot g D₁ u₁ ⊗ₜ f.precompRoot g D₂ u₂) :=
  (congrArg (f.root _) (f.chain.transferRatio_composeRatio g h u₁ u₂)).trans (f.root_mul h _ _)

/-- The roots of a map followed by a morphism of chains with roots on discs. -/
@[reducible] def postcompRoot (f : RootedCrossChain χ A B) (h : B ⟶ B')
    (D' : RootSet B'.colourChain.chain.operation) :
    (f.chain.postcomp (RootedColourChain.Hom.colourChain h)).RootRatio D' →ₛₗ[
      (f.chain.postcomp (RootedColourChain.Hom.colourChain h)).map.hom.toRingHom]
        B'.rootModule D' :=
  compSemilinear (fun _ => rfl)
    (RootedChainPoint.Hom.root (RootedColourChain.Hom.point h) (RootSet.isComap_comap _ D'))
    (compSemilinear (fun _ => rfl) (f.root _)
      (f.chain.pullRatio (RootedColourChain.Hom.colourChain h) (RootSet.isComap_comap _ D')))

/-- They span. -/
theorem span_postcompRoot (f : RootedCrossChain χ A B) (h : B ⟶ B')
    (D' : RootSet B'.colourChain.chain.operation) :
    Submodule.span B'.colourChain.chain.algebra (Set.range (f.postcompRoot h D')) = ⊤ :=
  span_range_compSemilinear _ _ _
    (RootedChainPoint.Hom.span_root (RootedColourChain.Hom.point h) (RootSet.isComap_comap _ D'))
    (span_range_compSemilinear _ _ _ (f.span_root _)
      (top_unique fun z _ => Submodule.subset_span
        (f.chain.surjective_pullRatio (RootedColourChain.Hom.colourChain h)
          (RootSet.isComap_comap _ D') z)))

/-- They square to `χ`. -/
theorem square_postcompRoot (hχ : IsDetRatio χ) (f : RootedCrossChain χ A B) (h : B ⟶ B')
    (D' : RootSet B'.colourChain.chain.operation)
    (u v : (f.chain.postcomp (RootedColourChain.Hom.colourChain h)).RootRatio D')
    (w : (f.chain.postcomp (RootedColourChain.Hom.colourChain h)).LineRatio L
      D'.before D'.after rfl rfl)
    (hw : (f.chain.postcomp (RootedColourChain.Hom.colourChain h)).IsRatioProduct D' u v w) :
    B'.square D' (f.postcompRoot h D' u ⊗ₜ f.postcompRoot h D' v) =
      χ (f.chain.postcomp (RootedColourChain.Hom.colourChain h)) D' w := by
  refine f.chain.rootSquaresTo_postcomp (RootedColourChain.Hom.colourChain h)
    (RootSet.isComap_comap _ D')
    (φ := RootedChainPoint.Hom.root (RootedColourChain.Hom.point h)
      (RootSet.isComap_comap _ D')) ?_ (fun _ => rfl) (f.root_square _)
    (hχ.postcomp f.chain (RootedColourChain.Hom.colourChain h) (RootSet.isComap_comap _ D'))
    u v w hw
  exact fun x y => RootedChainPoint.Hom.root_square (RootedColourChain.Hom.point h)
    (RootSet.isComap_comap _ D') x y

/-- They take composites to products. -/
theorem mul_postcompRoot (f : RootedCrossChain χ A B) (h : B ⟶ B')
    {D₁ D₂ D₃ : RootSet B'.colourChain.chain.operation} (hs : RootSet.IsSplit D₁ D₂ D₃)
    (u₁ : (f.chain.postcomp (RootedColourChain.Hom.colourChain h)).RootRatio D₁)
    (u₂ : (f.chain.postcomp (RootedColourChain.Hom.colourChain h)).RootRatio D₂) :
    f.postcompRoot h D₃
        ((f.chain.postcomp (RootedColourChain.Hom.colourChain h)).composeRatio hs u₁ u₂) =
      B'.point.mul hs (f.postcompRoot h D₁ u₁ ⊗ₜ f.postcompRoot h D₂ u₂) := by
  let op := ChainPoint.Hom.operation (ColourChain.Hom.chain (RootedColourChain.Hom.colourChain h))
  have e₁ := RootSet.isComap_comap op D₁
  have e₂ := RootSet.isComap_comap op D₂
  have e₃ := RootSet.isComap_comap op D₃
  have hs' := hs.comap e₁ e₂ e₃
  have hc : f.chain.pullRatio (RootedColourChain.Hom.colourChain h) e₃
      ((f.chain.postcomp (RootedColourChain.Hom.colourChain h)).composeRatio hs u₁ u₂) =
        f.chain.composeRatio hs' (f.chain.pullRatio (RootedColourChain.Hom.colourChain h) e₁ u₁)
          (f.chain.pullRatio (RootedColourChain.Hom.colourChain h) e₂ u₂) := by
    refine LinearMap.ext fun x => ?_
    simp only [CrossChain.composeRatio, CrossChain.pullRatio_apply, LinearMap.comp_apply,
      RootedGlobalChain.rootCast_rootCast]
  refine (congrArg (fun z => RootedChainPoint.Hom.root (RootedColourChain.Hom.point h) e₃
    (f.root _ z)) hc).trans ?_
  refine (congrArg (RootedChainPoint.Hom.root (RootedColourChain.Hom.point h) e₃)
    (f.root_mul hs' _ _)).trans ?_
  exact RootedChainPoint.Hom.root_mul (RootedColourChain.Hom.point h) e₁ e₂ e₃ hs' hs _ _

/-- A morphism of chains with roots on the curve followed by a map to discs. -/
@[reducible] def precomp (g : A' ⟶ A) (f : RootedCrossChain χ A B) (hχ : IsDetRatio χ) :
    RootedCrossChain χ A' B where
  chain := f.chain.precomp g.chain
  root := f.precompRoot g
  span_root := f.span_precompRoot g
  root_square := f.square_precompRoot g hχ
  root_mul := f.mul_precompRoot g

/-- A map to discs followed by a morphism of chains with roots on discs, in the generality of
`RootedCrossChain`: any proper scheme over any field and any affine algebraic group.

See more: gaitsgory-outline-gl2 p.34 ; glc-i-construction-functor p.9
Convention: composition of the source's map from the global Hecke stack to the local one with maps of local ones. -/
@[reducible] def postcomp (hχ : IsDetRatio χ) (f : RootedCrossChain χ A B) (h : B ⟶ B') :
    RootedCrossChain χ A B' where
  chain := f.chain.postcomp (RootedColourChain.Hom.colourChain h)
  root := f.postcompRoot h
  span_root := f.span_postcompRoot h
  root_square := f.square_postcompRoot hχ h
  root_mul := f.mul_postcompRoot h

theorem precomp_root (g : A' ⟶ A) (f : RootedCrossChain χ A B) (hχ : IsDetRatio χ)
    (D : RootSet B.colourChain.chain.operation) (u : (f.precomp g hχ).chain.RootRatio D) :
    (f.precomp g hχ).root D u = f.root D (f.chain.transferRatio g D u) :=
  rfl

/-- The root after a map of chains on discs, through any run over the run of the part. -/
theorem postcomp_root (hχ : IsDetRatio χ) (f : RootedCrossChain χ A B) (h : B ⟶ B')
    {D : RootSet B.colourChain.chain.operation} {D' : RootSet B'.colourChain.chain.operation}
    (hD : RootSet.IsComap
      (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain h).chain) D D')
    (u : (f.postcomp hχ h).chain.RootRatio D') :
    (f.postcomp hχ h).root D' u = RootedChainPoint.Hom.root (RootedColourChain.Hom.point h) hD
      (f.root D (f.chain.pullRatio (RootedColourChain.Hom.colourChain h) hD u)) := by
  obtain rfl := hD.eq_comap
  rfl

/-- An identity before changes nothing. -/
theorem precomp_id (hχ : IsDetRatio χ) (f : RootedCrossChain χ A B) : f.precomp (𝟙 A) hχ = f :=
  ext' (CrossChain.precomp_id f.chain) fun D u u' hu => by
    have eb : (f.chain.precomp (𝟙 A : A ⟶ A).chain).cutBefore D = f.chain.cutBefore D :=
      RootedGlobalChain.eq_of_eq_lift_id (f.chain.cutBefore_precomp (𝟙 A) D)
    have ea : (f.chain.precomp (𝟙 A : A ⟶ A).chain).cutAfter D = f.chain.cutAfter D :=
      RootedGlobalChain.eq_of_eq_lift_id (f.chain.cutAfter_precomp (𝟙 A) D)
    refine congrArg (f.root D) (transfer_eq _ _ fun x => ?_)
    exact (congrArg u' (RootedGlobalChain.rootMap_id _ x)).trans
      ((hu eb ea x).trans (RootedGlobalChain.rootMap_id _ _).symm)

/-- A composite before is one morphism before the other. -/
theorem precomp_comp (hχ : IsDetRatio χ) (g' : A'' ⟶ A') (g : A' ⟶ A)
    (f : RootedCrossChain χ A B) :
    f.precomp (RootedGlobalChain.Hom.comp g' g) hχ = (f.precomp g hχ).precomp g' hχ := by
  have he : (RootedGlobalChain.Hom.comp g' g).chain =
      @CategoryStruct.comp (GlobalChain X (hopfGroup k H)) _ A''.chain A'.chain A.chain g'.chain
        g.chain := rfl
  have hc := (congrArg (fun t => CrossChain.precomp t f.chain) he).trans
    (CrossChain.precomp_comp g'.chain g.chain f.chain)
  have hc' : (f.precomp (RootedGlobalChain.Hom.comp g' g) hχ).chain =
      ((f.precomp g hχ).precomp g' hχ).chain := by
    with_reducible exact hc
  refine ext' hc' fun D u u' hu => ?_
  have h := CrossChain.transferRatio_comp (u := u) (u' := u') f.chain g' g
    (eb := congrArg (fun c => CrossChain.cutBefore c D) hc)
    (ea := congrArg (fun c => CrossChain.cutAfter c D) hc)
  have h2 := h (hu _ _)
  exact (f.precomp_root _ hχ D u).trans ((congrArg (f.root D) h2).trans
    (((f.precomp g hχ).precomp_root g' hχ D u').trans (f.precomp_root g hχ D _)).symm)

/-- An identity after changes nothing. -/
theorem postcomp_id (hχ : IsDetRatio χ) (f : RootedCrossChain χ A B) :
    f.postcomp hχ (𝟙 B) = f := by
  have hc := (congrArg f.chain.postcomp (RootedColourChain.colourChain_id B)).trans
    (CrossChain.postcomp_id f.chain)
  have hc' : (f.postcomp hχ (𝟙 B)).chain = f.chain := by
    with_reducible exact hc
  refine ext' hc' fun D u u' hu => ?_
  have hD : RootSet.IsComap (ChainPoint.Hom.operation
      (RootedColourChain.Hom.colourChain (𝟙 B : B ⟶ B)).chain) D D :=
    RootSet.isComap_id_iff.2 rfl
  have h := CrossChain.pullRatio_eq (u := u) (u' := u') f.chain _ hD
    (eb := congrArg (fun c => CrossChain.cutBefore c D) hc)
    (ea := congrArg (fun c => CrossChain.cutAfter c D) hc)
  have h' := h (hu _ _)
  refine (f.postcomp_root hχ (𝟙 B) hD u).trans ?_
  exact (B.point.rootCast_rfl rfl _).trans (congrArg (f.root D) h')

/-- A composite after is one morphism after the other. -/
theorem postcomp_comp (hχ : IsDetRatio χ) (f : RootedCrossChain χ A B) (h : B ⟶ B')
    (h' : B' ⟶ B'') : f.postcomp hχ (h ≫ h') = (f.postcomp hχ h).postcomp hχ h' := by
  have hc : f.chain.postcomp (RootedColourChain.Hom.colourChain (h ≫ h')) =
      (f.chain.postcomp (RootedColourChain.Hom.colourChain h)).postcomp
        (RootedColourChain.Hom.colourChain h') :=
    (congrArg f.chain.postcomp (RootedColourChain.colourChain_comp h h')).trans
      (CrossChain.postcomp_comp f.chain _ _)
  have hc' : (f.postcomp hχ (h ≫ h')).chain = ((f.postcomp hχ h).postcomp hχ h').chain := by
    with_reducible exact hc
  refine ext' hc' fun D u u' hu => ?_
  have e₂ := RootSet.isComap_comap
    (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain h').chain) D
  have e₁ := RootSet.isComap_comap
    (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain h).chain)
    (RootSet.comap (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain h').chain) D)
  have e : RootSet.IsComap
      (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain (h ≫ h')).chain)
      (RootSet.comap (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain h).chain)
        (RootSet.comap (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain h').chain) D)) D :=
    e₁.comp e₂
  refine (f.postcomp_root hχ (h ≫ h') e u).trans ?_
  refine Eq.trans ?_ (((f.postcomp hχ h).postcomp_root hχ h' e₂ u').trans
    (congrArg _ (f.postcomp_root hχ h e₁ _))).symm
  refine (RootedChainPoint.Hom.comp_root (RootedColourChain.Hom.point h)
    (RootedColourChain.Hom.point h') e e₁ e₂ _).trans ?_
  have h₁ := CrossChain.pullRatio_comp f.chain (RootedColourChain.Hom.colourChain h)
    (RootedColourChain.Hom.colourChain h') (RootedColourChain.Hom.colourChain (h ≫ h')) e₁ e₂ e
    (u := u) (u' := by with_reducible exact u')
    (eb := congrArg (fun z => CrossChain.cutBefore z D) hc)
    (ea := congrArg (fun z => CrossChain.cutAfter z D) hc)
    (fun x => by with_reducible exact hu _ _ x)
  exact congrArg _ (congrArg _ (congrArg (f.root _) h₁))

/-- Morphisms before and after commute. -/
theorem postcomp_precomp (hχ : IsDetRatio χ) (g : A' ⟶ A) (f : RootedCrossChain χ A B)
    (h : B ⟶ B') : (f.precomp g hχ).postcomp hχ h = (f.postcomp hχ h).precomp g hχ := by
  have hc := CrossChain.postcomp_precomp g.chain f.chain (RootedColourChain.Hom.colourChain h)
  have hc' : ((f.precomp g hχ).postcomp hχ h).chain = ((f.postcomp hχ h).precomp g hχ).chain := by
    with_reducible exact hc
  refine ext' hc' fun D u u' hu => ?_
  have e₁ := RootSet.isComap_comap
    (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain h).chain) D
  refine ((f.precomp g hχ).postcomp_root hχ h e₁ u).trans ?_
  refine Eq.trans ?_ (f.postcomp_root hχ h e₁ _).symm
  refine congrArg _ (congrArg (f.root _) ?_)
  have h₁ := CrossChain.transferRatio_pullRatio f.chain g (RootedColourChain.Hom.colourChain h) e₁
    (u := by with_reducible exact u) (u' := by with_reducible exact u')
    (eb := congrArg (fun z => CrossChain.cutBefore z D) hc)
    (ea := congrArg (fun z => CrossChain.cutAfter z D) hc)
    (fun x => by with_reducible exact hu _ _ x)
  exact h₁.trans rfl

/-- A function that fixes every point is the identity. -/
private theorem ofHom_eq_id {S : Type u} {f : S → S} (h : ∀ x, f x = x) : ↾f = 𝟙 S :=
  congrArg (fun g => ↾g) (funext h)

/-- A function with the values of a composite is the composite. -/
private theorem ofHom_eq_comp {R S T : Type u} {e : R → T} {f : R → S} {g : S → T}
    (h : ∀ x, e x = g (f x)) : ↾e = ↾f ≫ ↾g :=
  congrArg (fun g => ↾g) (funext h)

/-- Composites with the same values are equal. -/
private theorem ofHom_comp_eq {R S S' T : Type u} {f : R → S} {g : S → T} {f' : R → S'}
    {g' : S' → T} (h : ∀ x, g (f x) = g' (f' x)) : ↾f ≫ ↾g = ↾f' ≫ ↾g' :=
  congrArg (fun g => ↾g) (funext h)

/-- The maps of chains with roots from the curve to discs, as a profunctor. -/
def profunctor (hχ : IsDetRatio χ) :
    (RootedGlobalChain.{u, w} L)ᵒᵖ ⥤ RootedColourChain.{u, w} k H X ⥤ Type u where
  obj A :=
    { obj := fun B => RootedCrossChain χ A.unop B
      map := fun h => ↾fun f => f.postcomp hχ h
      map_id := fun _ => ofHom_eq_id fun f => f.postcomp_id hχ
      map_comp := fun h h' => ofHom_eq_comp fun f => f.postcomp_comp hχ h h' }
  map g :=
    { app := fun _ => ↾fun f => f.precomp g.unop hχ
      naturality := fun _ _ h => ofHom_comp_eq fun f => (f.postcomp_precomp hχ g.unop h).symm }
  map_id _ := NatTrans.ext (funext fun _ => ofHom_eq_id fun f => f.precomp_id hχ)
  map_comp g g' := NatTrans.ext (funext fun _ => ofHom_eq_comp fun f =>
    f.precomp_comp hχ g'.unop g.unop)

end RootedCrossChain

end LanglandsStatement

end
