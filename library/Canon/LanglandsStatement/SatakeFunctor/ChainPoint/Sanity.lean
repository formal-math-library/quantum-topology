import Canon.LanglandsStatement.SatakeFunctor.ChainPoint
import Canon.LanglandsStatement.SatakeFunctor.ChainPoint.Witnesses.Composition
import Canon.LanglandsStatement.SatakeFunctor.ChainPoint.Witnesses.CurveModifications
import Canon.LanglandsStatement.SatakeFunctor.IdentityOperation
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing.Sanity
import Canon.Lemmas.ClassicalLanglands.DiscSubtuple
import Canon.Lemmas.GroupScheme.MultiplicativeGroupField
import Canon.Lemmas.LanglandsTheory.ChainPointExamples.ApartChain
import Canon.Lemmas.LanglandsTheory.ChainPointExamples.RestrictionsFromWhole
import Canon.Lemmas.LanglandsTheory.OneStepChains.Pair
import Canon.Lemmas.LanglandsTheory.TwoStepChains.Triple
import Canon.Lemmas.LanglandsSpectral.HK.ChainPointPush
import Canon.Lemmas.LanglandsStatement.ChainPointFixtures
import Canon.Lemmas.SatakeTheory.Chains.LoopClasses
import Canon.Lemmas.SatakeTheory.Chains.TwistedTrivial
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Tests for points with a chain of modifications

The discs at nodes, the chains of trivial bundles, the chains over base
outputs, the agreement of all bundles of a chain on the punctured disc and of successive ones off
their step, the loop of a modification, disjointness of clusters, base change, images along parts,
what determines a morphism and the automorphisms of chains of trivial bundles; the chains of one and
of two modifications with any data, the points over every operation as those of the convolution
local Hecke stack and, with a trivial first bundle, of the convolution Grassmannian, and a
modification on the projective line that is not trivial.
-/

noncomputable section

namespace LanglandsStatement.ChainPoint.Sanity

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands InfinityCat

open scoped MonObj

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}

/-- A node that looks everywhere and punctures some labels, before any modification. -/
def startNode {ρ : FactorisationOperation.{w}}
    (h : (FactorisationOperation.colour ρ).isHecke = true)
    (p : Set (FactorisationOperation.Label ρ)) : ChainNode ρ where
  support := Set.univ
  punctured := p
  inputs := ∅
  isHecke := h
  punctured_subset := Set.subset_univ _
  inputs_subset := Set.empty_subset _
  mem_of_precedes := fun _ _ _ h => h.elim

/-- With every label punctured the disc of a node is the punctured disc, with none it is the disc
around the whole tuple. -/
theorem disc_start {ρ : FactorisationOperation.{w}}
    (h : (FactorisationOperation.colour ρ).isHecke = true)
    (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X)) :
    ((startNode h Set.univ).disc x).punctured = ((startNode h Set.univ).disc x).points ∧
      ((startNode h ∅).disc x).punctured = ∅ ∧
        ∀ i, x i ∈ ((startNode h ∅).disc x).points := by
  refine ⟨rfl, ?_, fun i => (ChainNode.mem_pointsAt x).2 ⟨i, trivial, rfl⟩⟩
  refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨i, hi, -⟩ := (ChainNode.mem_pointsAt x).1 hq
  exact hi

variable [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- Nothing but the tuple remains over a base output. -/
theorem eq_trivialPoint (A : ChainPoint.{u, w} X G)
    (h : (FactorisationOperation.colour A.operation).isHecke = false) :
    A = trivialPoint A.operation A.points A.disjoint := by
  obtain ⟨ρ, R, x, hx, t, r, r₁, r₂⟩ := A
  have : IsEmpty (ChainNode ρ) := ⟨fun n => Bool.false_ne_true (h.symm.trans n.isHecke)⟩
  simp only [trivialPoint, ChainPoint.mk.injEq, heq_eq_eq, true_and]
  exact ⟨funext isEmptyElim, Function.hfunext rfl fun n => isEmptyElim n⟩

/-- A chain of two modifications exists over every pair of points, equal or not. -/
theorem exists_two_steps (x : Fin 2 → (testScheme R ⟶ X)) :
    ∃ A : ChainPoint.{u, w} X G,
      A.operation = pairConv ∧ HEq A.points x ∧ Nonempty (ChainNode A.operation) :=
  ⟨trivialPoint pairConv x (fun _ _ h => absurd trivial h), rfl, HEq.rfl, ⟨startNode rfl ∅⟩⟩

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- All bundles of a chain agree on the punctured disc around all the points. -/
theorem iso_on_punctured_disc (A : ChainPoint.{u, w} X G) (n n' : ChainNode A.operation)
    (hn : n.punctured = Set.univ) (hn' : n'.punctured = Set.univ) :
    Nonempty ((A.torsor n).tot ≅ (A.torsor n').tot) := by
  have hu : ∀ m : ChainNode A.operation, m.punctured = Set.univ → m.support = Set.univ :=
    fun m hm => Set.eq_univ_of_univ_subset (hm ▸ m.punctured_subset)
  have h : ∀ m m' : ChainNode A.operation, m.punctured = Set.univ → m'.punctured = Set.univ →
      m ≤ m' := fun m m' hm hm' =>
    ⟨by rw [hu m hm]; exact Set.subset_univ _, fun _ _ _ => by rw [hm']; trivial,
      fun _ _ _ _ _ => by rw [hm']; trivial⟩
  exact ⟨⟨(A.restrict (h n' n hn' hn)).hom, (A.restrict (h n n' hn hn')).hom,
    (A.restrict_trans _ _).trans (A.restrict_refl n),
    (A.restrict_trans _ _).trans (A.restrict_refl n')⟩⟩

/-- The points of the labels of a part. -/
abbrev partLabels {ρ ρ' : FactorisationOperation.{w}} (f : ρ ⟶ ρ')
    (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X)) :
    FactorisationOperation.Label ρ' → (testScheme R ⟶ X) :=
  fun i => x (FactorisationOperation.labelMap f i)

/-- A map to a part of the operation gives a morphism to the part with its points. -/
def trivialHom {ρ ρ' : FactorisationOperation.{w}} (f : ρ ⟶ ρ')
    (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)
    (hx' : IsClusterDisjoint X (FactorisationOperation.colour ρ')
      (partLabels f x)) :
    trivialPoint (G := G) ρ x hx ⟶ trivialPoint ρ' _ hx' where
  operation := f
  map := 𝟙 R
  points_eq i := by simp [trivialPoint, PuncturedDiscData.testHom_id]
  torsor n := trivialMap _
  naturality {n n'} h := trivialMap_square (functionsTestHom_square _ _ _ _ rfl)

/-- The forgetful functors see the map of parts and the map of algebras. -/
theorem trivialHom_over {ρ ρ' : FactorisationOperation.{w}} (f : ρ ⟶ ρ')
    (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)
    (hx' : IsClusterDisjoint X (FactorisationOperation.colour ρ')
      (partLabels f x)) :
    toOperation.map (trivialHom f x hx hx' :
        trivialPoint (G := G) ρ x hx ⟶ trivialPoint ρ' _ hx') = f ∧
      toAlgebra.map (trivialHom f x hx hx' :
        trivialPoint (G := G) ρ x hx ⟶ trivialPoint ρ' _ hx') = 𝟙 R :=
  ⟨rfl, rfl⟩

/-- Morphisms go to proper parts: every map of operations is under a morphism of points. -/
theorem exists_hom_over {ρ ρ' : FactorisationOperation.{w}} (f : ρ ⟶ ρ')
    (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)
    (hx' : IsClusterDisjoint X (FactorisationOperation.colour ρ')
      (partLabels f x)) :
    ∃ A B : ChainPoint.{u, w} X G, ∃ _ : A ⟶ B, A.operation = ρ ∧ B.operation = ρ' :=
  ⟨_, _, trivialHom f x hx hx', rfl, rfl⟩

/-- The composite of the restrictions of a trivial chain along two maps of parts. -/
abbrev trivialComposite {ρ ρ' ρ'' : FactorisationOperation.{w}} (f : ρ ⟶ ρ') (g : ρ' ⟶ ρ'')
    (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)
    (hx' : IsClusterDisjoint X (FactorisationOperation.colour ρ')
      (partLabels f x))
    (hx'' : IsClusterDisjoint X (FactorisationOperation.colour ρ'')
      (partLabels g (partLabels f x))) :=
  trivialHom (G := G) f x hx hx' ≫ trivialHom g _ hx' hx''

/-- A composite is over the composites of the maps of operations and of algebras. -/
theorem trivialHom_comp {ρ ρ' ρ'' : FactorisationOperation.{w}} (f : ρ ⟶ ρ') (g : ρ' ⟶ ρ'')
    (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)
    (hx' : IsClusterDisjoint X (FactorisationOperation.colour ρ')
      (partLabels f x))
    (hx'' : IsClusterDisjoint X (FactorisationOperation.colour ρ'')
      (partLabels g (partLabels f x))) :
    (trivialComposite (G := G) f g x hx hx' hx'').operation = f ≫ g ∧
      (trivialComposite (G := G) f g x hx hx' hx'').map = 𝟙 R ≫ 𝟙 R :=
  ⟨rfl, rfl⟩

/-- Composites compose the maps of bundles: the composite of two restrictions of trivial chains to
parts is, on bundles, one after the other. -/
theorem trivialHom_comp_torsor {ρ ρ' ρ'' : FactorisationOperation.{w}} (f : ρ ⟶ ρ') (g : ρ' ⟶ ρ'')
    (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)
    (hx' : IsClusterDisjoint X (FactorisationOperation.colour ρ')
      (partLabels f x))
    (hx'' : IsClusterDisjoint X (FactorisationOperation.colour ρ'')
      (partLabels g (partLabels f x)))
    (n : ChainNode ρ'') :
    ((trivialComposite (G := G) f g x hx hx' hx'').torsor n).hom =
      (((trivialHom (G := G) g _ hx' hx'').torsor n).hom ≫
        ((trivialHom (G := G) f x hx hx').torsor (n.lift g)).hom) ≫
        ((trivialPoint (G := G) ρ x hx).restrict (ChainNode.lift_comp_le f g n).1).hom :=
  rfl

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Two bundles are one bundle off the steps between them: on a disc with the labels of those
steps punctured their restrictions to each other are inverse. -/
theorem inverse_off_steps (A : ChainPoint.{u, w} X G) (n n' : ChainNode A.operation)
    (hs : n'.support = n.support) (hp : n'.punctured = n.punctured)
    (hd : ∀ a, ¬ (a ∈ n.inputs ↔ a ∈ n'.inputs) → ∀ j,
      FactorisationOperation.Reaches A.operation a j → j ∈ n.punctured) :
    ∃ (h : n ≤ n') (h' : n' ≤ n),
      (A.restrict h).hom ≫ (A.restrict h').hom = 𝟙 _ ∧
        (A.restrict h').hom ≫ (A.restrict h).hom = 𝟙 _ :=
  ⟨⟨hs.subset, fun _ hj _ => hp.symm.subset hj,
      fun a ha j hj _ => hp.symm.subset (hd a ha j hj)⟩,
    ⟨hs.symm.subset, fun _ hj _ => hp.subset hj,
      fun a ha j hj _ => hd a (fun e => ha e.symm) j hj⟩,
    (A.restrict_trans _ _).trans (A.restrict_refl n'),
    (A.restrict_trans _ _).trans (A.restrict_refl n)⟩

/-- Every loop at a point is a modification: the bundle after the step is carried to that before,
off the point, by translation by the loop, which is read on the unit section. -/
theorem loop_recovered {x : testScheme R ⟶ X} (g : SatakeTheory.Loop.{u, w} (G := G) x) :
    lift (𝟙 _) 1 ≫ (((SatakeTheory.loopPoint x g).restrict (n := SatakeTheory.offNode)
        (n' := SatakeTheory.offNodeAfter) (SatakeTheory.offNode_le subset_rfl)).hom ≫ snd _ G) = g := by
  have key : ∀ {Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ Y) (c : Y ⟶ G), f = 𝟙 Y →
      lift (𝟙 Y) (1 : Y ⟶ G) ≫ ((SatakeTheory.translateMap f (f ≫ c)).hom ≫ snd Y G) = c := by
    rintro Y f c rfl
    change lift (𝟙 Y) (1 : Y ⟶ G) ≫ lift (fst Y G ≫ 𝟙 Y) ((fst Y G ≫ 𝟙 Y ≫ c) * snd Y G) ≫
      snd Y G = c
    simp [MonObj.comp_mul]
  rw [SatakeTheory.loopPoint_restrict_hom]
  exact key _ g (functionsTestHom_eq_id (D := SatakeTheory.offNode.disc fun _ => x) _ rfl)

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Points of different clusters are different, over an algebra other than zero. -/
theorem points_ne_of_not_cluster (A : ChainPoint.{u, w} X G) [Nontrivial A.algebra]
    {i j : FactorisationOperation.Label A.operation}
    (h : ¬ (FactorisationOperation.colour A.operation).cluster i j) :
    A.points i ≠ A.points j := by
  intro e
  obtain ⟨t⟩ := (inferInstanceAs (Nonempty (PrimeSpectrum A.algebra)) :
    Nonempty (testScheme A.algebra).left)
  refine A.disjoint i j h t PUnit.unit ?_
  rw [Category.id_comp, e]

/-- Two labels in separate clusters. -/
def apartOperation : FactorisationOperation.{w} :=
  FactorisationOperation.identity ⟨1, ⊥, true⟩

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- No chain over two clusters lies at one point twice, though one over one cluster does. -/
theorem not_exists_diagonal_apart [Nontrivial R] (q : testScheme R ⟶ X) :
    ¬ ∃ A : ChainPoint.{u, w} X G, A.operation = apartOperation ∧ A.algebra = R ∧
      HEq A.points (fun _ : Fin 2 => q) := by
  rintro ⟨⟨ρ, S, x, hx, t, r, r₁, r₂⟩, h₁, h₂, hp⟩
  dsimp only at h₁ h₂ hp
  subst h₁ h₂
  obtain rfl := eq_of_heq hp
  exact points_ne_of_not_cluster
    (⟨apartOperation, S, _, hx, t, r, r₁, r₂⟩ : ChainPoint X G)
    (i := (0 : Fin 2)) (j := (1 : Fin 2)) (fun h => zero_ne_one (α := Fin 2) h) rfl

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- A chain has an image along every map to a part and every map of algebras: bundles may be
forgotten, points merged or left out, and the base changed. -/
theorem exists_image (A : ChainPoint.{u, w} X G) {ρ : FactorisationOperation.{w}}
    (f : A.operation ⟶ ρ) (φ : A.algebra ⟶ R) :
    ∃ (B : ChainPoint.{u, w} X G) (g : A ⟶ B) (e : B.operation = ρ) (e' : B.algebra = R),
      toOperation.map g ≫ eqToHom e = f ∧ toAlgebra.map g ≫ eqToHom e' = φ :=
  ⟨_, LanglandsSpectral.ChainPoint.toPush A f φ, rfl, rfl, Category.comp_id f, Category.comp_id φ⟩

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The image is unique: a morphism factors in one way through any other whose maps of operations
and algebras it extends. -/
theorem existsUnique_factor {A B C : ChainPoint.{u, w} X G} (g : A ⟶ B) (l : A ⟶ C)
    (o : B.operation ⟶ C.operation) (ψ : B.algebra ⟶ C.algebra)
    (ho : toOperation.map g ≫ o = toOperation.map l) (hψ : toAlgebra.map g ≫ ψ = toAlgebra.map l) :
    ∃! χ : B ⟶ C, toOperation.map χ = o ∧ toAlgebra.map χ = ψ ∧ g ≫ χ = l :=
  LanglandsSpectral.ChainPoint.existsUnique_factor g l o ψ ho hψ

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Over one operation and one algebra the points form a groupoid. -/
theorem isIso_of_isIso {A B : ChainPoint.{u, w} X G} (f : A ⟶ B)
    (hf : IsIso (Hom.operation f)) (hf' : IsIso (Hom.map f)) : IsIso f := by
  obtain ⟨χ, ⟨ho, hm, hfχ⟩, -⟩ := existsUnique_factor f (𝟙 A) (inv (Hom.operation f))
    (inv (Hom.map f)) (IsIso.hom_inv_id (Hom.operation f)) (IsIso.hom_inv_id (Hom.map f))
  obtain ⟨χ', ⟨-, -, hχ'⟩, -⟩ := existsUnique_factor χ (𝟙 B) (Hom.operation f) (Hom.map f)
    ((congrArg (· ≫ Hom.operation f) ho).trans (IsIso.inv_hom_id (Hom.operation f)))
    ((congrArg (· ≫ Hom.map f) hm).trans (IsIso.inv_hom_id (Hom.map f)))
  have e : f = χ' := by
    calc f = f ≫ χ ≫ χ' := by rw [hχ', Category.comp_id]
    _ = χ' := by rw [← Category.assoc, hfχ, Category.id_comp]
  exact ⟨χ, hfχ, e ▸ hχ'⟩

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- A morphism is determined by the maps of the bundles on the discs around all the points, one
for each set of steps made: the maps on smaller and punctured discs are their restrictions. -/
theorem hom_ext_whole {A B : ChainPoint.{u, w} X G} {f g : Hom A B}
    (ho : f.operation = g.operation) (hm : f.map = g.map)
    (h : ∀ n : ChainNode B.operation, n.support = Set.univ → n.punctured = ∅ →
      (f.torsor n).hom ≫ (A.restrict (n := n.lift g.operation) (n' := n.lift f.operation)
        (by rw [ho])).hom = (g.torsor n).hom) : f = g := by
  obtain ⟨o, φ, hp, t, nat⟩ := f
  obtain ⟨o', φ', hp', t', nat'⟩ := g
  dsimp only at ho hm h
  subst ho hm
  refine Hom.ext' rfl rfl fun n => (comp_restrict_self _ _).trans ?_
  let N : ChainNode B.operation :=
    { n with
      support := Set.univ
      punctured := ∅
      punctured_subset := Set.empty_subset _ }
  have hN : N ≤ n :=
    ⟨Set.subset_univ _, fun _ hj _ => hj.elim, fun a ha => absurd Iff.rfl ha⟩
  apply (A.restrict (ChainNode.lift_monotone o hN)).isPullback.hom_ext
  · change (t n).hom ≫ _ = (t' n).hom ≫ _
    rw [← nat hN, ← nat' hN, ← h N rfl rfl, comp_restrict_self]
  · exact (t n).isPullback.w.trans (t' n).isPullback.w.symm

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Isomorphisms of chains commute with the modifications: the map of a morphism after some steps
is the only map of bundles that restricts as the map before them does. -/
theorem eq_torsor_of_square {A B : ChainPoint.{u, w} X G} (f : Hom A B)
    {n n' : ChainNode B.operation} (h : n ≤ n')
    (m : SchemeTorsor.MapOver (functionsTestHom X (liftDiscHom f.operation f.map f.points_eq n'))
      (B.torsor n') (A.torsor (n'.lift f.operation)))
    (hm : m.hom ≫ (A.restrict (ChainNode.lift_monotone f.operation h)).hom =
      (B.restrict h).hom ≫ (f.torsor n).hom) :
    m.hom = (f.torsor n').hom := by
  apply (A.restrict (ChainNode.lift_monotone f.operation h)).isPullback.hom_ext
  · exact hm.trans (f.naturality h)
  · exact m.isPullback.w.trans (f.torsor n').isPullback.w.symm

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The comparison of two bundles is no datum beside their restrictions from a larger disc: it is
the one map that gives the same composite. -/
theorem restrict_hom_eq (A : ChainPoint.{u, w} X G) {N n n' : ChainNode A.operation}
    (h₀ : N ≤ n) (h : n ≤ n')
    (m : SchemeTorsor.MapOver (functionsTestHom X (ChainNode.discHom A.disjoint h))
      (A.torsor n') (A.torsor n))
    (e : m.hom ≫ (A.restrict h₀).hom = (A.restrict (h₀.trans h)).hom) :
    m.hom = (A.restrict h).hom :=
  LanglandsTheory.ChainPointExamples.restrict_hom_eq A h₀ h m e

/-- The map of trivial bundles over a map of bases translated by an element. -/
def translate (a : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G)
    {Y Y' : Over (Spec (CommRingCat.of k))} (f : Y' ⟶ Y) :
    SchemeTorsor.MapOver f (SchemeTorsor.trivial G Y') (SchemeTorsor.trivial G Y) :=
  SatakeTheory.translateMap f (toUnit Y' ≫ a)

/-- Translations of trivial bundles by one element commute with maps of trivial bundles. -/
theorem translate_square {Y₀ Y₁ Y₁' Y₂ : Over (Spec (CommRingCat.of k))} {p : Y₂ ⟶ Y₁}
    {q : Y₁ ⟶ Y₀} {p' : Y₂ ⟶ Y₁'} {q' : Y₁' ⟶ Y₀} (e : p ≫ q = p' ≫ q')
    (a : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G) :
    (trivialMap (G := G) p).hom ≫ (translate a q).hom =
      (translate a p').hom ≫ (trivialMap q').hom := by
  change lift (fst Y₂ G ≫ p) (snd Y₂ G) ≫
      lift (fst Y₁ G ≫ q) ((fst Y₁ G ≫ toUnit Y₁ ≫ a) * snd Y₁ G) =
    lift (fst Y₂ G ≫ p') ((fst Y₂ G ≫ toUnit Y₂ ≫ a) * snd Y₂ G) ≫
      lift (fst Y₁' G ≫ q') (snd Y₁' G)
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, e]

/-- The square for bundles equal to trivial ones. -/
theorem translate_square_of_eq {Y₀ Y₁ Y₁' Y₂ : Over (Spec (CommRingCat.of k))}
    {P₀ : SchemeTorsor G Y₀} {P₁ : SchemeTorsor G Y₁} {P₁' : SchemeTorsor G Y₁'}
    {P₂ : SchemeTorsor G Y₂} {p : Y₂ ⟶ Y₁} {q : Y₁ ⟶ Y₀} {p' : Y₂ ⟶ Y₁'} {q' : Y₁' ⟶ Y₀}
    {r : SchemeTorsor.MapOver p P₂ P₁} {s : SchemeTorsor.MapOver q P₁ P₀}
    {s' : SchemeTorsor.MapOver p' P₂ P₁'} {r' : SchemeTorsor.MapOver q' P₁' P₀}
    (h₀ : P₀ = SchemeTorsor.trivial G Y₀) (h₁ : P₁ = SchemeTorsor.trivial G Y₁)
    (h₁' : P₁' = SchemeTorsor.trivial G Y₁') (h₂ : P₂ = SchemeTorsor.trivial G Y₂)
    (a : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G)
    (hr : HEq r (trivialMap (G := G) p)) (hs : HEq s (translate a q))
    (hs' : HEq s' (translate a p')) (hr' : HEq r' (trivialMap (G := G) q'))
    (e : p ≫ q = p' ≫ q') : r.hom ≫ s.hom = s'.hom ≫ r'.hom := by
  subst h₀ h₁ h₁' h₂
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hs'
  obtain rfl := eq_of_heq hr'
  exact translate_square e a


/-- A map to a part and a map of algebras, with the translation of every bundle by an element. -/
def translationHom {ρ ρ' : FactorisationOperation.{w}} (f : ρ ⟶ ρ') {S : CommAlgCat.{u} k}
    (φ : R ⟶ S) (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)
    (y : FactorisationOperation.Label ρ' → (testScheme S ⟶ X))
    (hy : IsClusterDisjoint X (FactorisationOperation.colour ρ') y)
    (hp : ∀ i, y i = testHom φ ≫ x (FactorisationOperation.labelMap f i))
    (a : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G) :
    trivialPoint (G := G) ρ x hx ⟶ trivialPoint ρ' y hy where
  operation := f
  map := φ
  points_eq := hp
  torsor n := translate a _
  naturality {n n'} h := by
    refine translate_square_of_eq rfl rfl rfl rfl a HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_
    unfold functionsTestHom
    rw [← PuncturedDiscData.testHom_comp, ← PuncturedDiscData.testHom_comp, ← Functor.map_comp,
      ← Functor.map_comp]
    congr 2

omit [IsProper X.hom] in
/-- The points of an identity are the points. -/
theorem points_id {ρ : FactorisationOperation.{w}}
    (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X)) (i : FactorisationOperation.Label ρ) :
    x i = testHom (𝟙 R) ≫ x (FactorisationOperation.labelMap (𝟙 ρ) i) := by
  rw [FactorisationOperation.labelMap_id]
  exact ((congrArg (· ≫ x i) (PuncturedDiscData.testHom_id R)).trans (Category.id_comp _)).symm

/-- The automorphism of a chain of trivial bundles that translates every bundle by an element. -/
def scalarHom (ρ : FactorisationOperation.{w})
    (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)
    (a : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G) :
    trivialPoint (G := G) ρ x hx ⟶ trivialPoint ρ x hx :=
  translationHom (𝟙 ρ) (𝟙 R) x hx x hx (points_id x) a

/-- Translations followed by maps of trivial bundles multiply. -/
theorem translate_comp {Y₀ Y₁ Y₂ Y₃ Y₄ : Over (Spec (CommRingCat.of k))} {p : Y₄ ⟶ Y₃}
    {q : Y₃ ⟶ Y₂} {r : Y₂ ⟶ Y₁} {t : Y₁ ⟶ Y₀} {c : Y₄ ⟶ Y₀} (e : p ≫ q ≫ r ≫ t = c)
    (a b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G) :
    (((translate b p).hom ≫ (translate a q).hom) ≫ (trivialMap r).hom) ≫ (trivialMap t).hom =
      (translate (a * b) c).hom := by
  subst e
  change ((lift (fst Y₄ G ≫ p) ((fst Y₄ G ≫ toUnit Y₄ ≫ b) * snd Y₄ G) ≫
      lift (fst Y₃ G ≫ q) ((fst Y₃ G ≫ toUnit Y₃ ≫ a) * snd Y₃ G)) ≫
        lift (fst Y₂ G ≫ r) (snd Y₂ G)) ≫ lift (fst Y₁ G ≫ t) (snd Y₁ G) =
    lift (fst Y₄ G ≫ p ≫ q ≫ r ≫ t) ((fst Y₄ G ≫ toUnit Y₄ ≫ (a * b)) * snd Y₄ G)
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, mul_assoc]

/-- An element of the group over the base. -/
abbrev BaseElement (G : Over (Spec (CommRingCat.of k))) :=
  𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G

/-- The composite for bundles equal to trivial ones. -/
theorem translate_comp_of_eq {Y₀ Y₁ Y₂ Y₃ Y₄ : Over (Spec (CommRingCat.of k))}
    {P₀ : SchemeTorsor G Y₀} {P₁ : SchemeTorsor G Y₁} {P₂ : SchemeTorsor G Y₂}
    {P₃ : SchemeTorsor G Y₃} {P₄ : SchemeTorsor G Y₄} {p : Y₄ ⟶ Y₃} {q : Y₃ ⟶ Y₂} {r : Y₂ ⟶ Y₁}
    {t : Y₁ ⟶ Y₀} {c : Y₄ ⟶ Y₀} {u : SchemeTorsor.MapOver p P₄ P₃}
    {v : SchemeTorsor.MapOver q P₃ P₂} {m : SchemeTorsor.MapOver r P₂ P₁}
    {n : SchemeTorsor.MapOver t P₁ P₀} {z : SchemeTorsor.MapOver c P₄ P₀}
    (h₀ : P₀ = SchemeTorsor.trivial G Y₀) (h₁ : P₁ = SchemeTorsor.trivial G Y₁)
    (h₂ : P₂ = SchemeTorsor.trivial G Y₂) (h₃ : P₃ = SchemeTorsor.trivial G Y₃)
    (h₄ : P₄ = SchemeTorsor.trivial G Y₄) (a b : BaseElement G)
    (hu : HEq u (translate b p)) (hv : HEq v (translate a q))
    (hm : HEq m (trivialMap (G := G) r)) (hn : HEq n (trivialMap (G := G) t))
    (hz : HEq z (translate (a * b) c)) (e : p ≫ q ≫ r ≫ t = c) :
    ((u.hom ≫ v.hom) ≫ m.hom) ≫ n.hom = z.hom := by
  subst h₀ h₁ h₂ h₃ h₄
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq hv
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hn
  obtain rfl := eq_of_heq hz
  exact translate_comp e a b

/-- Composites multiply the translations in the order of the composition. -/
theorem scalarHom_comp (ρ : FactorisationOperation.{w})
    (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)
    (a b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G) :
    scalarHom ρ x hx a ≫ scalarHom ρ x hx b = scalarHom ρ x hx (a * b) := by
  refine hom_ext_whole (Category.id_comp _) (Category.id_comp _) fun n _ _ => ?_
  refine translate_comp_of_eq rfl rfl rfl rfl rfl a b HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_
  refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·)
    (functionsTestHom_comp _ _ (_ ≫ _) rfl)).trans
      (functionsTestHom_comp _ _ (_ ≫ _) rfl))).trans (functionsTestHom_comp _ _ _ ?_)
  change ((𝟙 R ≫ 𝟙 R) ≫ 𝟙 R) ≫ 𝟙 R = 𝟙 R
  simp

/-- The unit section is taken by a translation to the element. -/
theorem section_translate (a : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G)
    {Y Y' : Over (Spec (CommRingCat.of k))} (f : Y' ⟶ Y) :
    lift (𝟙 Y') (1 : Y' ⟶ G) ≫ ((translate a f).hom ≫ snd Y G) = toUnit Y' ≫ a := by
  change lift (𝟙 Y') (1 : Y' ⟶ G) ≫
    lift (fst Y' G ≫ f) ((fst Y' G ≫ toUnit Y' ≫ a) * snd Y' G) ≫ snd Y G = _
  simp [MonObj.comp_mul]

/-- The multiplicative group over `ℚ`. -/
abbrev rationalTorus : Over (Spec (CommRingCat.of ℚ)) :=
  (GroupScheme.multiplicativeGroupOver ℚ).X

/-- The point of the multiplicative group over `ℚ` at a unit. -/
def multiplicativePoint (c : ℚˣ) : 𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶ rationalTorus :=
  Over.homMk (Spec.map (CommRingCat.ofHom (GroupScheme.evalUnit c).toRingHom)) (by
    refine (Spec.map_comp _ _).symm.trans ((congrArg Spec.map ?_).trans (Spec.map_id _))
    ext r
    exact (GroupScheme.evalUnit c).commutes r)

/-- The points at one and at two stay different over an algebra other than zero. -/
theorem multiplicativePoint_ne (F : CommAlgCat.{0} ℚ) [Nontrivial F] :
    toUnit (testScheme F) ≫ multiplicativePoint 1 ≠
      toUnit (testScheme F) ≫ multiplicativePoint (Units.mk0 2 two_ne_zero) := by
  intro e
  have e₁ : Spec.map (CommRingCat.ofHom (algebraMap ℚ F)) ≫
        Spec.map (CommRingCat.ofHom (GroupScheme.evalUnit 1).toRingHom) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ F)) ≫
        Spec.map (CommRingCat.ofHom (GroupScheme.evalUnit (Units.mk0 2 two_ne_zero)).toRingHom) :=
    congrArg CommaMorphism.left e
  rw [← Spec.map_comp, ← Spec.map_comp] at e₁
  have e₂ := (algebraMap ℚ F).injective
    (congrArg (fun φ => φ.hom (LaurentPolynomial.T 1)) (Spec.map_injective e₁))
  change GroupScheme.evalUnit _ _ = GroupScheme.evalUnit _ _ at e₂
  rw [GroupScheme.evalUnit_T, GroupScheme.evalUnit_T, zpow_one, zpow_one] at e₂
  norm_num at e₂

/-- Equal translations have equal elements. -/
theorem toUnit_comp_eq_of_eq {Y Y' : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor G Y}
    {Q : SchemeTorsor G Y'} {f : Y' ⟶ Y} {u v : SchemeTorsor.MapOver f Q P}
    (h : P = SchemeTorsor.trivial G Y) (h' : Q = SchemeTorsor.trivial G Y')
    (a b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G) (hu : HEq u (translate a f))
    (hv : HEq v (translate b f)) (e : u.hom = v.hom) : toUnit Y' ≫ a = toUnit Y' ≫ b := by
  subst h h'
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq hv
  exact (section_translate a f).symm.trans
    ((congrArg (fun t => lift (𝟙 _) 1 ≫ (t ≫ snd Y G)) e).trans (section_translate b f))

/-- Translations by different elements on some disc of a node are different automorphisms. -/
theorem scalarHom_ne (ρ : FactorisationOperation.{w})
    (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)
    {a b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G} (n : ChainNode ρ)
    (h : toUnit (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x))) ≫ a ≠
      toUnit (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x))) ≫ b) :
    scalarHom ρ x hx a ≠ scalarHom ρ x hx b := by
  intro e
  have e₁ := (comp_restrict_self _ le_rfl).symm.trans
    (LanglandsSpectral.ChainPoint.torsor_hom_congr e n le_rfl)
  exact h (toUnit_comp_eq_of_eq (u := (scalarHom ρ x hx a).torsor n)
    (v := (scalarHom ρ x hx b).torsor n) rfl rfl a b HEq.rfl HEq.rfl e₁)

/-- With no puncture and a point the functions on a disc have values along the graph of the
point, so they are not zero over an algebra other than zero. -/
theorem nontrivial_disc_functions {D : PuncturedDiscData X} [Nontrivial D.algebra]
    (h : D.punctured = ∅) (hp : D.points.Nonempty) :
    Nontrivial (PuncturedDiscData.functionsFunctor.obj D) := by
  obtain ⟨p, hp⟩ := hp
  let σ : (testScheme D.algebra).left ⟶ Limits.pullback X.hom (testScheme D.algebra).hom :=
    Limits.pullback.lift (D.tuple ⟨p, hp⟩).left (𝟙 _)
      ((Over.w (D.tuple ⟨p, hp⟩)).trans (Category.id_comp _).symm)
  let g : (testScheme D.algebra).left ⟶ (graphsNeighbourhood D.tuple).obj 0 :=
    σ.toImage ≫ Scheme.IdealSheafData.inclusion
      ((pow_one _).trans_le (graphsIdeal_le_ker D.tuple ⟨p, hp⟩))
  let value : discRing D.tuple ⟶ CommRingCat.of D.algebra :=
    Limits.limit.π ((graphsNeighbourhood D.tuple).op ⋙ Scheme.Γ) (op 0) ≫ g.appTop ≫
      (Scheme.ΓSpecIso _).hom
  have : Nontrivial (discRing D.tuple) := value.hom.domain_nontrivial
  change Nontrivial Γ(Spec (discRing D.tuple), puncturedAt D.tuple D.puncturedLabels)
  rw [PuncturedDiscData.Sanity.puncturedAt_eq_top D h]
  exact (Scheme.ΓSpecIso (discRing D.tuple)).commRingCatIsoToRingEquiv.toRingHom.domain_nontrivial

/-- Different elements give different automorphisms of the chain of convolution at one point, when
they stay different over algebras other than zero. -/
theorem exists_automorphisms_of_ne [Nontrivial R] (q : testScheme R ⟶ X)
    {a b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G}
    (h : ∀ (F : CommAlgCat.{u} k) [Nontrivial F],
      toUnit (testScheme F) ≫ a ≠ toUnit (testScheme F) ≫ b) :
    ∃ (A : ChainPoint.{u, w} X G) (f g : A ⟶ A),
      Hom.operation f = Hom.operation g ∧ f ≠ g := by
  refine ⟨_, scalarHom pairConv.{w} (fun _ => q) (fun _ _ h => absurd trivial h) a,
    scalarHom pairConv.{w} (fun _ => q) (fun _ _ h => absurd trivial h) b, rfl, ?_⟩
  let x : FactorisationOperation.Label pairConv.{w} → (testScheme R ⟶ X) := fun _ => q
  let n : ChainNode pairConv.{w} := startNode rfl ∅
  have : Nontrivial (n.disc x).algebra := inferInstanceAs (Nontrivial R)
  have hp : (n.disc x).punctured = ∅ :=
    Finset.eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨i, hi, -⟩ := (ChainNode.mem_pointsAt x).1 hq
      exact hi
  have hne : (n.disc x).points.Nonempty :=
    ⟨_, (ChainNode.mem_pointsAt x).2 ⟨(0 : Fin 2), trivial, rfl⟩⟩
  have := nontrivial_disc_functions hp hne
  exact scalarHom_ne pairConv x _ n (h _)

/-- Chains have automorphisms over the identities that are not the identity: one for each point of
the group, here of the multiplicative group at a point. -/
theorem exists_two_automorphisms [IsProper (𝟙_ (Over (Spec (CommRingCat.of ℚ)))).hom] :
    ∃ (_ : Flat rationalTorus.hom) (_ : LocallyOfFinitePresentation rationalTorus.hom)
      (A : ChainPoint.{0, w} (𝟙_ (Over (Spec (CommRingCat.of ℚ)))) rationalTorus) (f g : A ⟶ A),
      Hom.operation f = Hom.operation g ∧ f ≠ g :=
  have h₁ := GroupScheme.flat_multiplicativeGroupOver ℚ
  have h₂ := GroupScheme.locallyOfFinitePresentation_multiplicativeGroupOver ℚ
  ⟨h₁, h₂, exists_automorphisms_of_ne (R := CommAlgCat.of ℚ ℚ) (a := multiplicativePoint 1)
    (b := multiplicativePoint (Units.mk0 2 two_ne_zero)) (toUnit _)
    fun F => multiplicativePoint_ne F⟩

/-- The base over `ℚ` is proper, so the last two tests are not empty. -/
theorem isProper_base : IsProper (𝟙_ (Over (Spec (CommRingCat.of ℚ)))).hom :=
  inferInstanceAs (IsProper (𝟙 (Spec (CommRingCat.of ℚ))))

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Morphisms carry the points: over an algebra with one endomorphism there is none between chains
of one step at different points. -/
theorem isEmpty_hom_of_points_ne (A B : ChainPoint.{u, w} X G) (hA : A.algebra = R)
    (hB : B.algebra = R) (hR : ∀ g : R ⟶ R, g = 𝟙 R) {p q : testScheme R ⟶ X} (hpq : p ≠ q)
    (hp : HEq A.points fun _ : FactorisationOperation.Label A.operation => p)
    (hq : HEq B.points fun _ : FactorisationOperation.Label B.operation => q) :
    IsEmpty (A ⟶ B) := by
  obtain ⟨ρ, R₁, x, hx, t, r, r₁, r₂⟩ := A
  obtain ⟨ρ', R₂, y, hy, t', r', r₁', r₂'⟩ := B
  dsimp only at hA hB hp hq
  subst hA hB
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  refine ⟨fun (f : Hom _ _) => hpq ?_⟩
  have e := f.points_eq ⟨0, Nat.succ_pos _⟩
  have hm : f.map = 𝟙 _ := hR f.map
  rw [hm] at e
  exact ((congrArg (· ≫ p) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp p)).symm.trans
    e.symm

/-- The spectrum of two copies of `ℚ` is proper and has two different rational points. -/
theorem exists_points_ne :
    ∃ (Y : Over (Spec (CommRingCat.of ℚ))) (_ : IsProper Y.hom)
      (p q : testScheme (CommAlgCat.of ℚ ℚ) ⟶ Y), p ≠ q := by
  let pt (f : ℚ × ℚ →ₐ[ℚ] ℚ) := (algSpec (CommRingCat.of ℚ)).map (CommAlgCat.ofHom f).op
  have : IsFinite ((algSpec (CommRingCat.of ℚ)).obj (op (CommAlgCat.of ℚ (ℚ × ℚ)))).hom :=
    (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ)))).2
      (RingHom.finite_algebraMap.2 inferInstance)
  refine ⟨_, inferInstance, pt (AlgHom.fst ℚ ℚ ℚ), pt (AlgHom.snd ℚ ℚ ℚ), fun e => ?_⟩
  exact one_ne_zero (show (1 : ℚ) = 0 from congrArg (fun φ => φ.hom ((1 : ℚ), (0 : ℚ)))
    (Spec.map_injective (congrArg CommaMorphism.left e)))

/-- For every algebra with one endomorphism and two different points there are chains with no
morphism between them. -/
theorem exists_isEmpty_hom (hR : ∀ g : R ⟶ R, g = 𝟙 R) {p q : testScheme R ⟶ X} (hpq : p ≠ q) :
    ∃ A B : ChainPoint.{u, w} X G, IsEmpty (A ⟶ B) :=
  ⟨trivialPoint SatakeTheory.oneStep (fun _ => p) (SatakeTheory.disjoint_point p),
    trivialPoint SatakeTheory.oneStep (fun _ => q) (SatakeTheory.disjoint_point q),
    isEmpty_hom_of_points_ne _ _ rfl rfl hR hpq HEq.rfl HEq.rfl⟩

/-- So it is for one step at the two points of a curve of two points over `ℚ`, with the
multiplicative group. -/
theorem exists_isEmpty_hom_two_points :
    ∃ (_ : Flat rationalTorus.hom) (_ : LocallyOfFinitePresentation rationalTorus.hom)
      (Y : Over (Spec (CommRingCat.of ℚ))) (_ : IsProper Y.hom)
      (A B : ChainPoint.{0, w} Y rationalTorus), IsEmpty (A ⟶ B) := by
  have h₁ := GroupScheme.flat_multiplicativeGroupOver ℚ
  have h₂ := GroupScheme.locallyOfFinitePresentation_multiplicativeGroupOver ℚ
  obtain ⟨Y, hY, p, q, hpq⟩ := exists_points_ne
  exact ⟨h₁, h₂, Y, hY, exists_isEmpty_hom
    (fun g => CommAlgCat.hom_ext (AlgHom.ext fun r => g.hom.commutes r)) hpq⟩

/-! ### One modification -/

section OneStep

open LanglandsTheory

variable {m : ℕ}
  (x : FactorisationOperation.Label (OneStepChains.step.{w} m) → (testScheme R ⟶ X))

/-- A bundle on the disc of a node of one step. -/
abbrev NodeBundle (G : Over (Spec (CommRingCat.of k))) [GrpObj G]
    (n : ChainNode (OneStepChains.step.{w} m)) :=
  SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x)))

/-- Isomorphisms of the bundles at two nodes with given ones carry the restriction to a map. -/
abbrev CarriesRestriction {A : ChainPoint.{u, w} X G} {n n' : ChainNode A.operation} (h : n ≤ n')
    {Y Y' : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor G Y} {P' : SchemeTorsor G Y'}
    {q : Y' ⟶ Y} (a : SchemeTorsor.MapOver q P' P)
    (e : (A.torsor n).tot ⟶ P.tot) (e' : (A.torsor n').tot ⟶ P'.tot) : Prop :=
  e' ≫ a.hom = (A.restrict h).hom ≫ e

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- **The local Hecke stack is a case**: over one cluster with one modification any two bundles on
the disc around the tuple that one bundle on the punctured disc restricts from are the start and
the end of a chain. -/
theorem exists_chain_of_pair
    (E₀ : NodeBundle x G (OneStepChains.startNode.{w} m))
    (E₁ : NodeBundle x G (OneStepChains.endNode.{w} m))
    {E : NodeBundle x G (OneStepChains.offNode.{w} m)}
    (a₀ : SchemeTorsor.MapOver (OneStepChains.res x OneStepChains.start_le_off) E E₀)
    (a₁ : SchemeTorsor.MapOver (OneStepChains.res x OneStepChains.end_le_off) E E₁) :
    ∃ (e₀ : (OneStepChains.chain x E₀ E₁ a₀ a₁).torsor (OneStepChains.startNode m) ≅ E₀)
      (e₁ : (OneStepChains.chain x E₀ E₁ a₀ a₁).torsor (OneStepChains.endNode m) ≅ E₁)
      (e : (OneStepChains.chain x E₀ E₁ a₀ a₁).torsor (OneStepChains.offNode m) ≅ E),
      CarriesRestriction OneStepChains.start_le_off a₀ e₀.hom.hom e.hom.hom ∧
        CarriesRestriction OneStepChains.end_le_off a₁ e₁.hom.hom e.hom.hom :=
  OneStepChains.exists_isos x E₀ E₁ a₀ a₁

/-- Maps of bundles over the restrictions between the nodes of one step. -/
abbrev NodeRestrictions (T : ∀ n : ChainNode (OneStepChains.step.{w} m), NodeBundle x G n) :=
  ∀ {n n' : ChainNode (OneStepChains.step.{w} m)} (h : n ≤ n'),
    SchemeTorsor.MapOver (OneStepChains.res x h) (T n') (T n)

/-- The point of one step with given bundles at all nodes and given restrictions. -/
abbrev oneStepPoint (T : ∀ n : ChainNode (OneStepChains.step.{w} m), NodeBundle x G n)
    (r : NodeRestrictions x T)
    (hr : ∀ n, (r (le_refl n)).hom = 𝟙 _)
    (ht : ∀ {n n' n'' : ChainNode (OneStepChains.step.{w} m)} (h : n ≤ n') (h' : n' ≤ n''),
      (r h').hom ≫ (r h).hom = (r (h.trans h')).hom) : ChainPoint.{u, w} X G :=
  ⟨OneStepChains.step m, R, x, OneStepChains.disjoint x, T, r, hr, ht⟩

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- And nothing more is in a chain of one modification: a morphism over identities, which is an
isomorphism, goes to the chain of its start, its end and its bundle on the punctured disc. -/
theorem exists_hom_to_pair
    (T : ∀ n : ChainNode (OneStepChains.step.{w} m), NodeBundle x G n)
    (r : NodeRestrictions x T)
    (hr : ∀ n, (r (le_refl n)).hom = 𝟙 _)
    (ht : ∀ {n n' n'' : ChainNode (OneStepChains.step.{w} m)} (h : n ≤ n') (h' : n' ≤ n''),
      (r h').hom ≫ (r h).hom = (r (h.trans h')).hom) :
    ∃ f : oneStepPoint x T r hr ht ⟶
      OneStepChains.chain x (T (OneStepChains.startNode m)) (T (OneStepChains.endNode m))
        (r OneStepChains.start_le_off) (r OneStepChains.end_le_off),
      f.operation = 𝟙 _ ∧ f.map = 𝟙 _ :=
  OneStepChains.exists_hom_chain x T r hr ht

end OneStep

/-! ### Several modifications -/

section Steps

open LanglandsTheory

variable (x : FactorisationOperation.Label TwoStepChains.steps.{w} → (testScheme R ⟶ X))
  (E : ∀ j : Fin 3, TwoStepChains.BundleAt x G (TwoStepChains.stage j))
  {F : ∀ i : Fin 2, TwoStepChains.BundleAt x G (TwoStepChains.mid i)}
  (a₀ : ∀ i, SchemeTorsor.MapOver (TwoStepChains.res x (TwoStepChains.before_le_mid i)) (F i)
    (E i.castSucc))
  (a₁ : ∀ i, SchemeTorsor.MapOver (TwoStepChains.res x (TwoStepChains.after_le_mid i)) (F i)
    (E i.succ))

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- **Two steps hold any three bundles**: bundles `E 0`, `E 1`, `E 2` on the disc around any two
points, with modifications off the first point and off the second, are given back by a chain over
the convolution of two inputs at these points. -/
theorem exists_chain_of_triple :
    ∃ (e : ∀ j, (TwoStepChains.chain x E a₀ a₁).torsor (TwoStepChains.stage j) ≅ E j)
      (f : ∀ i, (TwoStepChains.chain x E a₀ a₁).torsor (TwoStepChains.mid i) ≅ F i), ∀ i,
      CarriesRestriction (TwoStepChains.before_le_mid i) (a₀ i) (e i.castSucc).hom.hom
          (f i).hom.hom ∧
        CarriesRestriction (TwoStepChains.after_le_mid i) (a₁ i) (e i.succ).hom.hom
          (f i).hom.hom :=
  TwoStepChains.exists_isos x E a₀ a₁

/-- The morphism from a chain of two steps to its image over the one step with both labels. -/
abbrev composedSteps :=
  LanglandsSpectral.ChainPoint.toPush (TwoStepChains.chain x E a₀ a₁) TwoStepChains.convolve (𝟙 R)

/-- Maps of the bundle off both points of a chain of two steps into the bundle off the point `i`. -/
abbrev OffBothToMid (i : Fin 2) :=
  SchemeTorsor.MapOver
    (TwoStepChains.res x ((TwoStepChains.le_of_punctured TwoStepChains.lift_convolve.{w}.2.2).2 i))
    ((TwoStepChains.chain x E a₀ a₁).torsor ((OneStepChains.offNode.{w} 1).lift
      TwoStepChains.convolve)) (F i)

/-- Two such maps carry the modification of the one step to the first modification followed by the
second: they agree in the middle bundle, and in the outer ones with the restrictions of the one
step to its start and to its end. -/
def ComposesSteps (b₀ : OffBothToMid x E a₀ a₁ 0) (b₁ : OffBothToMid x E a₀ a₁ 1) : Prop :=
  let g := composedSteps x E a₀ a₁
  let B := LanglandsSpectral.ChainPoint.push (TwoStepChains.chain x E a₀ a₁)
    TwoStepChains.convolve (𝟙 R)
  let h := TwoStepChains.lift_convolve.{w}
  b₀.hom ≫ (a₁ 0).hom = b₁.hom ≫ (a₀ 1).hom ∧
    (g.torsor (OneStepChains.offNode 1)).hom ≫ b₀.hom ≫ (a₀ 0).hom =
      (B.restrict (n := OneStepChains.startNode 1) (n' := OneStepChains.offNode 1)
          OneStepChains.start_le_off).hom ≫ (g.torsor (OneStepChains.startNode 1)).hom ≫
        ((TwoStepChains.chain x E a₀ a₁).restrict h.1.ge).hom ≫
          (TwoStepChains.stageIso x E a₀ a₁ 0).hom.hom ∧
    (g.torsor (OneStepChains.offNode 1)).hom ≫ b₁.hom ≫ (a₁ 1).hom =
      (B.restrict (n := OneStepChains.endNode 1) (n' := OneStepChains.offNode 1)
          OneStepChains.end_le_off).hom ≫ (g.torsor (OneStepChains.endNode 1)).hom ≫
        ((TwoStepChains.chain x E a₀ a₁).restrict h.2.1.ge).hom ≫
          (TwoStepChains.stageIso x E a₀ a₁ 2).hom.hom

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- **The arrow to the one step composes the modifications**: there the bundle at the start is the
first, that at the end the third, and the modification off both points passes through the second,
by the first modification and then the other. -/
theorem composedSteps_modification :
    ∃ (b₀ : OffBothToMid x E a₀ a₁ 0) (b₁ : OffBothToMid x E a₀ a₁ 1),
      ComposesSteps x E a₀ a₁ b₀ b₁ :=
  TwoStepChains.exists_composite x E a₀ a₁

end Steps

/-! ### The points over an operation are those of the sources -/

section Convolution

open FactorisationOperation

variable {ρ : FactorisationOperation.{w}} {m : ℕ}

/-- **The convolution local Hecke stack**: over an operation of `m` steps and an algebra the points
are the tuples of points of the curve, disjoint for different clusters, with bundles `E_0`, …, `E_m`
on the disc around the tuple and isomorphisms of `E_(i-1)` and `E_i` off the graphs of the points of
the step `i`. -/
theorem nonempty_fiber_equivalence (s : Steps ρ m) :
    Nonempty ((toBase X G).Fiber (ρ, R) ≌
      Σ x : Tuples ρ X R, Modifications (fun i => offι x.1 (s.labels i)) G) := by
  obtain ⟨e⟩ := nonempty_sigma_equivalence (i := fun x : Tuples ρ X R => x) Function.bijective_id
    (D := fun x => Modifications (fun i => offι x.1 (s.labels i)) G)
    fun x => toModifications (hx := x.2) s
  exact ⟨(toFiber ρ X G R).asEquivalence.symm.trans e⟩

/-- Every operation with a Hecke output is of this kind. -/
theorem exists_steps (hk : (colour ρ).isHecke = true) : ∃ m, Nonempty (Steps ρ m) := by
  obtain ⟨m, e, he⟩ := exists_enumeration (fun a b : heckeInputs ρ => Precedes ρ a.1 b.1)
    fun a h => ρ.hom.acyclic a.1 (Relation.TransGen.lift Subtype.val (fun _ _ h => ⟨_, h⟩) a a h)
  exact ⟨m, ⟨{
    step := e.symm
    labels i := {l | Reaches ρ (e i) l}
    isHecke := hk
    lt_of_precedes a b h := he _ _ (by simpa using h)
    mem_labels_iff i l := ⟨fun h => ⟨e i, e.symm_apply_apply i, h⟩, by
      rintro ⟨a, rfl, h⟩
      simpa using h⟩ }⟩⟩

/-- And there is one for every map of the labels onto the steps, whose tuples are all tuples. -/
theorem nonempty_fiber_convolution_equivalence {n : ℕ} (φ : Fin (n + 1) → Fin m)
    (hφ : Function.Surjective φ) :
    Nonempty ((toBase X G).Fiber (convolution.{w} φ hφ ⊤, R) ≌
      Σ x : Fin (n + 1) → (testScheme R ⟶ X),
        Modifications (fun i => offι (ρ := convolution φ hφ ⊤) x {l | φ l = i}) G) := by
  let s := convolutionSteps.{w} φ hφ ⊤
  obtain ⟨e⟩ := nonempty_sigma_equivalence (i := fun x : Tuples (convolution φ hφ ⊤) X R => x.1)
    ⟨Subtype.val_injective, fun x => ⟨⟨x, fun _ _ h => absurd trivial h⟩, rfl⟩⟩
    (D := fun x => Modifications (fun i => offι x (s.labels i)) G)
    fun x => toModifications (hx := x.2) s
  exact ⟨(toFiber _ X G R).asEquivalence.symm.trans e⟩

/-- **The convolution map is an isomorphism over tuples disjoint for different steps**: there a
chain of modifications is given by its first bundle, its last and the composite of all
modifications. -/
theorem isEquivalence_compose {n : ℕ} (φ : Fin (n + 1) → Fin m) (hφ : Function.Surjective φ)
    (x : Tuples (convolution.{w} φ hφ (Setoid.ker φ)) X R) :
    (Modifications.compose (G := G) fun i => offMap_offι x.1 {l | φ l = i}).IsEquivalence := by
  let s := convolutionSteps.{w} φ hφ (Setoid.ker φ)
  have h := Functor.isEquivalence_of_iso (toModificationsCompose (hx := x.2) (G := G) s (by
    rintro _ _ ⟨j, h, ⟨l, rfl, hl⟩, l', rfl, hl'⟩
    exact h.ne (congrArg Fin.val (hl.trans hl'.symm)))).symm
  exact @Functor.isEquivalence_of_comp_left _ _ _ _ _ _ (toModifications (hx := x.2) s) _ _ h

/-- **The convolution Grassmannian**: over a smooth projective curve, for an affine group of finite
presentation, the points with a trivialisation of the first bundle are those of the convolution
Grassmannian of the curve, whose bundles are on the whole curve over the test scheme. -/
theorem nonempty_grassmannian_equivalence {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H] (s : Steps ρ m)
    (x : Tuples ρ X R) :
    Nonempty (Grassmannian x.1 s.labels ((Spec (.of H)).asOver (Spec (.of k))) ≌
      CostructuredArrow (toModifications (hx := x.2) s ⋙ Modifications.start _ _)
        (SchemeTorsor.trivial ((Spec (.of H)).asOver (Spec (.of k))) (discOff x.1 ∅))) := by
  obtain ⟨g, h, e, -, he⟩ := exists_isEquivalence_restrictFrom (H := H) x.1 s.labels
  have := he (SchemeTorsor.trivial _ _)
  exact nonempty_trivialised_equivalence (h := h) (e := e) _

end Convolution

/-- **A modification on a curve that is not trivial**: over an algebraically closed field the
projective line has a rational point with a chain of one step for the multiplicative group, all of
whose bundles are trivial, that no morphism over the identities carries to the chain without
modification.  The loop it is glued by is read back by `loop_recovered`. -/
theorem exists_modification_not_trivial (k : Type u) [Field k] [IsAlgClosed k] :
    ∃ (x : testScheme (CommAlgCat.of k k) ⟶ projectiveLine k)
      (g : SatakeTheory.Loop.{u, w} (G := (GroupScheme.multiplicativeGroupOver k).X) x),
      ¬ ∃ f : SatakeTheory.loopPoint x g ⟶
          trivialPoint SatakeTheory.oneStep (fun _ => x) (SatakeTheory.disjoint_point x),
        toOperation.map f = 𝟙 _ ∧ toAlgebra.map f = 𝟙 _ := by
  obtain ⟨x, g, h⟩ := SatakeTheory.exists_chain_not_trivial.{u, w} k
  refine ⟨x, g, fun ⟨f, ho, hm⟩ => h ⟨f ≫ eqToHom SatakeTheory.loopPoint_one.symm, ?_, ?_⟩⟩
  · change toOperation.map (f ≫ eqToHom SatakeTheory.loopPoint_one.symm) = _
    rw [Functor.map_comp, ho, eqToHom_map]
    exact Category.id_comp _
  · change toAlgebra.map (f ≫ eqToHom SatakeTheory.loopPoint_one.symm) = _
    rw [Functor.map_comp, hm, eqToHom_map]
    exact Category.id_comp _

/-- Over two clusters there is a chain at the two points of a curve of two points over `ℚ`. -/
theorem exists_two_clusters :
    ∃ (_ : Flat rationalTorus.hom) (_ : LocallyOfFinitePresentation rationalTorus.hom)
      (Y : Over (Spec (CommRingCat.of ℚ))) (_ : IsProper Y.hom)
      (A : ChainPoint.{0, w} Y rationalTorus),
      A.operation = LanglandsTheory.ChainPointExamples.apartStep ∧ Nontrivial A.algebra ∧
        Nonempty (ChainNode A.operation) := by
  have h₁ := GroupScheme.flat_multiplicativeGroupOver ℚ
  have h₂ := GroupScheme.locallyOfFinitePresentation_multiplicativeGroupOver ℚ
  obtain ⟨Y, hY, p, q, hpq⟩ := exists_points_ne
  obtain ⟨A, hA, hn, -, hN⟩ :=
    LanglandsTheory.ChainPointExamples.exists_apart_chain rationalTorus hpq
  exact ⟨h₁, h₂, Y, hY, A, hA, hn, hN⟩

/-- A base colour with one label and its identity. -/
def baseOperation : FactorisationOperation.{w} where
  src := ⟨FinPtd.of 1, fun _ => .whole 0 false⟩
  tgt := ⟨FinPtd.of 1, fun _ => .whole 0 false⟩
  hom := 𝟙 _
  root := (0 : Fin 1)

/-- Over a base output there are no nodes. -/
theorem not_chainNode_baseOperation (n : ChainNode baseOperation.{w}) : False :=
  Bool.false_ne_true n.isHecke

/-- The base over the rational numbers. -/
abbrev rationalPoint : Over (Spec (CommRingCat.of ℚ)) := 𝟙_ _

/-- Morphisms of chains contain base changes: their maps of algebras need not be isomorphisms. -/
theorem exists_base_change [IsProper rationalPoint.hom] [Flat rationalPoint.hom]
    [LocallyOfFinitePresentation rationalPoint.hom] :
    ∃ (A B : ChainPoint.{0, w} rationalPoint rationalPoint) (g : A ⟶ B),
      ¬ IsIso (toAlgebra.map g) := by
  let φ : CommAlgCat.of ℚ (Polynomial ℚ) ⟶ CommAlgCat.of ℚ ℚ :=
    CommAlgCat.ofHom (Polynomial.aeval 0)
  refine ⟨trivialPoint (R := CommAlgCat.of ℚ (Polynomial ℚ)) baseOperation (fun _ => toUnit _)
      (fun _ _ h => absurd trivial h),
    trivialPoint (R := CommAlgCat.of ℚ ℚ) baseOperation (fun _ => toUnit _)
      (fun _ _ h => absurd trivial h),
    { operation := 𝟙 _
      map := φ
      points_eq := fun _ => toUnit_unique _ _
      torsor := fun n => (not_chainNode_baseOperation n).elim
      naturality := fun {n} _ _ => (not_chainNode_baseOperation n).elim },
    fun (h : IsIso φ) => ?_⟩
  have h0 : φ.hom Polynomial.X = φ.hom 0 := (Polynomial.aeval_X 0).trans (map_zero φ.hom).symm
  have h1 : (inv φ).hom (φ.hom Polynomial.X) = (inv φ).hom (φ.hom 0) := congrArg _ h0
  have e : ∀ p, (inv φ).hom (φ.hom p) = p := fun p =>
    congrArg (fun z => z.hom p) (IsIso.hom_inv_id φ)
  exact Polynomial.X_ne_zero ((e _).symm.trans (h1.trans (e _)))

end LanglandsStatement.ChainPoint.Sanity

end
