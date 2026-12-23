import Canon.LanglandsStatement.CrossChain
import Canon.LanglandsStatement.DetLine
import Canon.LanglandsStatement.GlobalCut
import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint
import Canon.LanglandsStatement.StackLine

/-!
# Ratios of the determinant line along runs of modifications

A map from a chain on the curve to a chain on discs gives, for each run of steps on the discs, the
two bundles on the curve just before and just after the run.  For the determinant line on the
stack of bundles the quotient of its values at these two bundles is the relative determinant of
the run.  Families of such identifications are asked to be compatible with maps of chains on both
sides and with composing runs.

## Main definitions

* `LanglandsStatement.CrossChain.cut`: where the bundle on the curve under a bundle on a disc is.
* `LanglandsStatement.RatioFamily L`: compatible identifications of the quotients with the relative
  determinants.
* `LanglandsStatement.IsDetRatio`: the line of such a family is the determinant line.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace LanglandsStatement

/-- A set of steps reaches some label. -/
lemma RootSet.labels_nonempty {ρ : FactorisationOperation.{w}} (D : RootSet ρ) :
    D.labels.Nonempty :=
  have ⟨_, ha⟩ := D.nonempty
  ⟨_, _, ha, (D.subset_heckeInputs ha).2, 0, rfl⟩

section Cuts

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

namespace CrossChain

variable {A A' : GlobalChain.{u, w} X G} {B B' : ColourChain.{u, w} X G}

/-- A node on discs without punctures lifts to a cut. -/
lemma lift_punctured_eq_empty (f : CrossChain A B) {n : ChainNode B.chain.operation}
    (hn : n.punctured = ∅) : (f.operation.lift (B.node n)).punctured = ∅ := by
  change f.operation.labelMap '' (B.node n).punctured = ∅
  rw [Set.image_eq_empty, Set.eq_empty_iff_forall_notMem]
  intro i hi
  simpa [hn] using B.mem_node_punctured.1 hi

/-- The cut under a node on discs without punctures.  `X` is any proper scheme over any commutative
ring and `G` any group scheme over it, where the source has a smooth projective curve and a
reductive group.

See more: gaitsgory-outline-gl2 p.34
Convention: which of the bundles of a chain of modifications lies under a bundle on discs of its local chain; the source has the case of one modification. -/
def cut (f : CrossChain A B) (n : ChainNode B.chain.operation) (hn : n.punctured = ∅) :
    GlobalCut A.operation :=
  ⟨f.operation.lift (B.node n), f.lift_punctured_eq_empty hn⟩

/-- The bundle on the whole curve under a node on discs without punctures. -/
abbrev cutPoint (f : CrossChain A B) (n : ChainNode B.chain.operation) (hn : n.punctured = ∅) :
    (bunStack X G).obj :=
  A.cutBundle (f.operation.lift (B.node n)) (f.lift_punctured_eq_empty hn)

/-- Restriction of nodes on discs gives a morphism of their bundles on the curve. -/
def restrictCutMap (f : CrossChain A B) {n n' : ChainNode B.chain.operation} (h : n ≤ n')
    (hs : n'.support.Nonempty) (hn : n.punctured = ∅) (hn' : n'.punctured = ∅) :
    f.cutPoint n hn ⟶ f.cutPoint n' hn' :=
  GlobalChain.cutMap (𝟙 A) (D := ⟨_, f.lift_punctured_eq_empty hn⟩)
    (c := ⟨_, f.lift_punctured_eq_empty hn'⟩)
    ((f.operation.lift_mono (B.node_mono h) (B.node_support_nonempty hs)).trans
      (GlobalNode.lift_id _).ge)

/-- The morphism of bundles on the curve of a map of chains on the curve. -/
def precompCutMap (f : CrossChain A B) (g : A' ⟶ A) (n : ChainNode B.chain.operation)
    (hn : n.punctured = ∅) : (f.precomp g).cutPoint n hn ⟶ f.cutPoint n hn :=
  GlobalChain.cutMap g (D := ⟨_, (f.precomp g).lift_punctured_eq_empty hn⟩)
    (c := ⟨_, f.lift_punctured_eq_empty hn⟩)
    (f.operation.lift_precomp (GlobalChain.Hom.operation g) (B.node n)).le

/-- The morphism of bundles on the curve of a map of chains on discs. -/
def postcompCutMap (f : CrossChain A B) (h : B ⟶ B') {n : ChainNode B.chain.operation}
    {n' : ChainNode B'.chain.operation}
    (hle : n ≤ n'.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h)))
    (hs : n'.support.Nonempty) (hn : n.punctured = ∅) (hn' : n'.punctured = ∅) :
    f.cutPoint n hn ⟶ (f.postcomp h).cutPoint n' hn' :=
  GlobalChain.cutMap (𝟙 A) (D := ⟨_, f.lift_punctured_eq_empty hn⟩)
    (c := ⟨_, (f.postcomp h).lift_punctured_eq_empty hn'⟩)
    (((f.operation.lift_mono (B.node_mono hle) (B.node_support_nonempty (hs.image _))).trans
      ((f.operation.lift_postcomp (ColourChain.Hom.operation h) (B'.node n')).trans
        (congrArg f.operation.lift (ColourChain.node_lift h n').symm)).ge).trans
      (GlobalNode.lift_id _).ge)

/-- The module of a line at the bundle on the curve under a node on discs. -/
def cutLine (L : StackLine (bunStack X G)) (f : CrossChain A B)
    (n : ChainNode B.chain.operation) (hn : n.punctured = ∅) : ModuleCat.{u} A.algebra :=
  L.module (f.cutPoint n hn)

/-- The quotient of the values of a line after and before a run: the maps between them. -/
abbrev LineRatio (L : StackLine (bunStack X G)) (f : CrossChain A B)
    (n n' : ChainNode B.chain.operation) (hn : n.punctured = ∅) (hn' : n'.punctured = ∅) :
    Type u :=
  f.cutLine L n hn →ₗ[A.algebra] f.cutLine L n' hn'

end CrossChain

/-- The maps of modules commute with the maps of a line along two morphisms. -/
def StackLine.Carries {Y : DerivedGeometry.ClassicalPrestack k} (L : StackLine Y)
    {P P' Q Q' : Y.obj} (φ : P ⟶ Q) (ψ : P' ⟶ Q') (a : L.module P → L.module P')
    (b : L.module Q → L.module Q') : Prop :=
  ∀ x, b (L.map φ x) = L.map ψ (a x)

end Cuts

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

namespace CrossChain

variable {L : StackLine (bunStack X (hopfGroup k H))}
  {A A' : GlobalChain.{u, w} X (hopfGroup k H)} {B B' : ColourChain.{u, w} X (hopfGroup k H)}

/-- The maps from the quotient of the values of a line at the bundles on the curve after and
before a run to the relative determinant of the run, semilinear along the map of algebras. -/
@[reducible] def RatioMap (L : StackLine (bunStack X (hopfGroup k H))) (f : CrossChain A B)
    (D : RootSet B.chain.operation) : Type u :=
  f.LineRatio L D.before D.after rfl rfl →ₛₗ[f.map.hom.toRingHom] B.chain.RunDet D

/-- The image of a composite over two runs in succession is the composite of the images. -/
def IsSplitRatio (f : CrossChain A B) {D₁ D₂ D₃ : RootSet B.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) (r₁ : f.RatioMap L D₁) (r₂ : f.RatioMap L D₂)
    (r₃ : f.RatioMap L D₃) : Prop :=
  ∀ (a₀ : f.LineRatio L D₃.before h.middle rfl rfl) (b₀ : f.LineRatio L h.middle D₃.after rfl rfl)
    (a : f.LineRatio L D₁.before D₁.after rfl rfl) (b : f.LineRatio L D₂.before D₂.after rfl rfl),
    L.Carries (f.restrictCutMap h.before_le_left D₁.labels_nonempty rfl rfl)
        (f.restrictCutMap h.middle_le_left D₁.labels_nonempty rfl rfl) a₀ a →
      L.Carries (f.restrictCutMap h.middle_le_right D₂.labels_nonempty rfl rfl)
          (f.restrictCutMap h.after_le_right D₂.labels_nonempty rfl rfl) b₀ b →
        B.chain.IsRunComposite h (r₁ a) (r₂ b) (r₃ (b₀ ∘ₗ a₀))

end CrossChain

/-- An identification of the ratios of a line on the stack of bundles with relative determinants: for
every map to a chain on discs and every run of steps of it, a semilinear map from the quotient of
the values of the line at the bundles on the curve after and before the run to the relative
determinant of the adjoint sections.  The images span, and the maps commute with maps of chains on
the curve, with maps of chains on discs, and with composing an earlier and a later run.

`L` is any line on the stack of bundles, `X` any proper scheme over any field and the group any
affine algebraic group; in the source `L` is the determinant line, `X` a smooth projective curve
over a field of characteristic zero and the group reductive.  The laws leave the automorphisms of
the line free: for a torus the canonical identification times a unit to the power of the degree of
the modification satisfies them too.

See more: glc-i-construction-functor p.9
Convention: an identification of the ratios of a line at the two bundles of a modification with the relative determinant of their adjoint lattices, (10.6) and (10.5) on page 107 of glc-ii-kac-moody-fle; the quotient of two values is read as the maps between them. -/
structure RatioFamily (L : StackLine (bunStack X (hopfGroup k H))) : Type (max (u + 1) w) where
  /-- The maps. -/
  ratio {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
    (f : CrossChain A B) (D : RootSet B.chain.operation) : f.RatioMap L D
  span_range {A B} (f : CrossChain A B) (D : RootSet B.chain.operation) :
    Submodule.span B.chain.algebra (Set.range (ratio f D)) = ⊤
  precomp {A A' B} (f : CrossChain A B) (g : A' ⟶ A) (D : RootSet B.chain.operation)
    (a : (f.precomp g).LineRatio L D.before D.after rfl rfl)
    (b : f.LineRatio L D.before D.after rfl rfl) :
    L.Carries (f.precompCutMap g D.before rfl) (f.precompCutMap g D.after rfl) a b →
      ratio (f.precomp g) D a = ratio f D b
  postcomp {A B B'} (f : CrossChain A B) (h : B ⟶ B') {D : RootSet B.chain.operation}
    {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    (a : f.LineRatio L D.before D.after rfl rfl)
    (a' : (f.postcomp h).LineRatio L D'.before D'.after rfl rfl) :
    L.Carries (f.postcompCutMap h hD.before_le_lift D'.labels_nonempty rfl rfl)
        (f.postcompCutMap h hD.after_le_lift D'.labels_nonempty rfl rfl) a a' →
      ∀ z : B'.chain.RunDet D',
        ChainPoint.IsRunPushed (ColourChain.Hom.chain h) hD (ratio f D a) z ↔
          z = ratio (f.postcomp h) D' a'
  split {A B} (f : CrossChain A B) {D₁ D₂ D₃ : RootSet B.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) : f.IsSplitRatio h (ratio f D₁) (ratio f D₂) (ratio f D₃)

variable {L : StackLine (bunStack X (hopfGroup k H))}

instance : CoeFun (RatioFamily.{u, w} L) fun _ =>
    ∀ {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
      (f : CrossChain A B) (D : RootSet B.chain.operation), f.RatioMap L D :=
  ⟨fun χ => @χ.ratio⟩

/-- The line whose ratios the family identifies with relative determinants is the determinant line
`detBunG`, which sends a bundle `P` to `det Γ(X, g_P) ⊗ det Γ(X, g_{P⁰})⁻¹` for the trivial bundle
`P⁰`.

`X` is any proper scheme over any field and the group any affine algebraic group; in the source `X`
is a smooth projective curve over a field of characteristic zero and the group is reductive.

See more: glc-i-construction-functor p.9 ; gaitsgory-outline-gl2 p.34
Convention: detBunG, for a line with an identification of its ratios at the two bundles of a modification with the relative determinant of their adjoint lattices; a ratio is read as the maps between the values, which is the same for invertible modules. -/
structure IsDetRatio (χ : RatioFamily.{u, w} L) : Prop where
  isDetLine : IsDetLine L

namespace IsDetRatio

variable {χ : RatioFamily.{u, w} L} {A A' : GlobalChain.{u, w} X (hopfGroup k H)}
  {B B' : ColourChain.{u, w} X (hopfGroup k H)}

theorem span_range (_ : IsDetRatio χ) (f : CrossChain A B) (D : RootSet B.chain.operation) :
    Submodule.span B.chain.algebra (Set.range (χ f D)) = ⊤ :=
  χ.span_range f D

theorem precomp (_ : IsDetRatio χ) (f : CrossChain A B) (g : A' ⟶ A)
    (D : RootSet B.chain.operation) (a : (f.precomp g).LineRatio L D.before D.after rfl rfl)
    (b : f.LineRatio L D.before D.after rfl rfl)
    (h : L.Carries (f.precompCutMap g D.before rfl) (f.precompCutMap g D.after rfl) a b) :
    χ (f.precomp g) D a = χ f D b :=
  χ.precomp f g D a b h

theorem postcomp (_ : IsDetRatio χ) (f : CrossChain A B) (h : B ⟶ B')
    {D : RootSet B.chain.operation} {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    (a : f.LineRatio L D.before D.after rfl rfl)
    (a' : (f.postcomp h).LineRatio L D'.before D'.after rfl rfl)
    (haa : L.Carries (f.postcompCutMap h hD.before_le_lift D'.labels_nonempty rfl rfl)
      (f.postcompCutMap h hD.after_le_lift D'.labels_nonempty rfl rfl) a a')
    (z : B'.chain.RunDet D') :
    ChainPoint.IsRunPushed (ColourChain.Hom.chain h) hD (χ f D a) z ↔
      z = χ (f.postcomp h) D' a' :=
  χ.postcomp f h hD a a' haa z

theorem split (_ : IsDetRatio χ) (f : CrossChain A B) {D₁ D₂ D₃ : RootSet B.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) : f.IsSplitRatio h (χ f D₁) (χ f D₂) (χ f D₃) :=
  χ.split f h

end IsDetRatio

end LanglandsStatement

end
