import Canon.LanglandsStatement.SatakeFunctor.ChainPoint.Witnesses.Modifications
import Canon.LanglandsStatement.SatakeFunctor.ChainPoint.Witnesses.Steps
import Canon.Lemmas.LanglandsStatement.ChainPointFixtures
import Canon.Lemmas.LanglandsStatement.PuncturedDiscPieces
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.Sigma.Basic

/-!
# Points with a chain of modifications are those of the convolution local Hecke stack

Over an operation with Hecke output the points with a chain of modifications at a tuple of points of
the curve are the same as bundles `E_0`, …, `E_m` on the disc around the tuple with isomorphisms of
`E_(i-1)` and `E_i` off the graphs of the points of the step `i`.

## Main definitions

* `LanglandsStatement.ChainPoint.ChainAt`: the points over an operation, an algebra and a tuple.
* `LanglandsStatement.ChainPoint.toModifications`: the equivalence with the data of the source.
* `LanglandsStatement.ChainPoint.toFiber`: the points over an operation and an algebra are those at
  all tuples.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat
open LanglandsStatement.FactorisationOperation

namespace LanglandsStatement.ChainPoint

variable {ρ : FactorisationOperation.{w}} {m : ℕ} {k : Type u} [CommRing k]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))}
  [GrpObj G] {R : CommAlgCat.{u} k}

section Tuple

variable (x : Label ρ → (testScheme R ⟶ X))

/-- The disc around all points of a tuple less the graphs of those with labels in `S`. -/
abbrev offData (S : Set (Label ρ)) : PuncturedDiscData X where
  algebra := R
  points := ChainNode.pointsAt x Set.univ
  punctured := ChainNode.pointsAt x S
  punctured_subset := fun _ h => (ChainNode.mem_pointsAt x).2
    (((ChainNode.mem_pointsAt x).1 h).imp fun _ h => ⟨trivial, h.2⟩)

/-- The spectrum of its functions. -/
abbrev discOff (S : Set (Label ρ)) : Over (Spec (CommRingCat.of k)) :=
  testScheme (PuncturedDiscData.functionsFunctor.obj (offData x S))

/-- The map of the disc less more graphs to that less fewer. -/
abbrev offMap {S S' : Set (Label ρ)} (h : S ⊆ S') : discOff x S' ⟶ discOff x S :=
  functionsTestHom X
    { map := 𝟙 R
      exists_eq := fun q h => ⟨q, h,
        (congrArg (· ≫ q) (PuncturedDiscData.testHom_id R)).trans (Category.id_comp q)⟩
      mem_punctured := fun q hq => .inl (by
        rw [PuncturedDiscData.testHom_id, Category.id_comp]
        exact (ChainNode.mem_pointsAt x).2
          (((ChainNode.mem_pointsAt x).1 hq).imp fun _ hi => ⟨h hi.1, hi.2⟩)) }

/-- Its map to the whole disc. -/
abbrev offι (S : Set (Label ρ)) : discOff x S ⟶ discOff x ∅ :=
  offMap x (Set.empty_subset S)

variable (hx : IsClusterDisjoint X (colour ρ) x)

/-- What a point with a chain of modifications consists of over a given operation, algebra and
tuple of points. -/
structure ChainAt (G : Over (Spec (CommRingCat.of k))) [GrpObj G] where
  /-- The bundle at a node. -/
  torsor (n : ChainNode ρ) :
    SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x)))
  /-- The restriction of bundles. -/
  restrict {n n' : ChainNode ρ} (h : n ≤ n') :
    SchemeTorsor.MapOver (functionsTestHom X (ChainNode.discHom hx h)) (torsor n') (torsor n)
  restrict_refl (n : ChainNode ρ) : (restrict (le_refl n)).hom = 𝟙 _
  restrict_trans {n n' n'' : ChainNode ρ} (h : n ≤ n') (h' : n' ≤ n'') :
    (restrict h').hom ≫ (restrict h).hom = (restrict (h.trans h')).hom

namespace ChainAt

variable {x hx}

/-- The point. -/
abbrev point (A : ChainAt x hx G) : ChainPoint.{u, w} X G :=
  ⟨ρ, R, x, hx, A.torsor, A.restrict, A.restrict_refl, A.restrict_trans⟩

/-- Morphisms are those of the points over the identities of the operation and of the algebra. -/
instance : Category (ChainAt x hx G) where
  Hom A B := {f : A.point ⟶ B.point // Hom.operation f = 𝟙 ρ ∧ Hom.map f = 𝟙 R}
  id A := ⟨𝟙 A.point, rfl, rfl⟩
  comp f g := ⟨f.1 ≫ g.1,
    (congrArg₂ (· ≫ ·) f.2.1 g.2.1).trans (Category.comp_id _),
    (congrArg₂ (· ≫ ·) f.2.2 g.2.2).trans (Category.comp_id _)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (x hx) in
/-- The discs of the nodes with their restrictions. -/
abbrev nodeDiscs : SchemeTorsor.BaseSystem (Spec (CommRingCat.of k)) (ChainNode ρ) where
  obj n := testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x))
  res h := functionsTestHom X (ChainNode.discHom hx h)
  res_refl _ := Sanity.functionsTestHom_eq_id _ rfl
  res_res h h' := functionsTestHom_comp (ChainNode.discHom hx h) (ChainNode.discHom hx h')
    (ChainNode.discHom hx (h.trans h')) (Category.id_comp _)

/-- The bundles as a family on the discs. -/
abbrev family (A : ChainAt x hx G) : SchemeTorsor.Family (nodeDiscs x hx) G :=
  ⟨A.torsor, A.restrict, A.restrict_refl, A.restrict_trans⟩

variable {A B C : ChainAt x hx G}

/-- A node restricts to its lift along an identity. -/
theorem le_lift {o : ρ ⟶ ρ} (h : o = 𝟙 ρ) (n : ChainNode ρ) : n ≤ n.lift o := by
  rw [h, ChainNode.lift_id]

/-- The isomorphism of the bundles at a node that a morphism gives. -/
def isoAt (f : A ⟶ B) (n : ChainNode ρ) : B.torsor n ≅ A.torsor n :=
  ((Hom.torsor f.1 n).compOver (A.point.restrict (le_lift f.2.1 n)) (f' := 𝟙 _)
    ((functionsTestHom_comp (ChainNode.discHom hx (le_lift f.2.1 n))
      (liftDiscHom (A := A.point) (B := B.point) (Hom.operation f.1) (Hom.map f.1)
        (Hom.points_eq f.1) n) (𝟙 _) ((Category.id_comp _).trans f.2.2)).trans
          (Sanity.functionsTestHom_eq_id _ rfl))).toIso rfl

/-- The isomorphisms commute with restriction. -/
theorem commutes_isoAt (f : A ⟶ B) {n n' : ChainNode ρ} (h : n ≤ n') :
    SchemeTorsor.Family.Commutes (T := B.family) (T' := A.family) h (isoAt f n) (isoAt f n') :=
  (comp_restrict (A := A.point) (Hom.torsor f.1 n').hom h (le_lift f.2.1 n')).trans
    ((comp_restrict (A := A.point) (Hom.torsor f.1 n').hom (le_lift f.2.1 n)
      (ChainNode.lift_monotone (Hom.operation f.1) h)).symm.trans
        ((congrArg (· ≫ (A.point.restrict (le_lift f.2.1 n)).hom)
          (Hom.naturality f.1 h).symm).trans (Category.assoc _ _ _)))

theorem isoAt_id (A : ChainAt x hx G) (n : ChainNode ρ) : isoAt (𝟙 A) n = Iso.refl _ :=
  Iso.ext (SchemeTorsor.Hom.ext ((A.restrict_trans _ _).trans (A.restrict_refl n)))

theorem isoAt_comp (f : A ⟶ B) (g : B ⟶ C) (n : ChainNode ρ) :
    isoAt (f ≫ g) n = isoAt g n ≪≫ isoAt f n := by
  have hg := le_lift g.2.1 n
  have e := congrArg ((Hom.torsor g.1 n).hom ≫ ·) (Hom.naturality f.1 hg)
  refine Iso.ext (SchemeTorsor.Hom.ext ((comp_restrict (A := A.point) _ _ _).trans (Eq.trans ?_
    ((congrArg (· ≫ (A.point.restrict (le_lift f.2.1 n)).hom)
      ((Category.assoc _ _ _).trans e)).symm.trans (Category.assoc _ _ _)))))
  exact ((congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans
    (comp_restrict (A := A.point) _ _ _)).symm

/-- **A morphism over identities from isomorphisms of all bundles**, commuting with restriction. -/
def ofIsos (φ : ∀ n, B.torsor n ≅ A.torsor n)
    (hφ : ∀ n n' (h : n ≤ n'),
      SchemeTorsor.Family.Commutes (T := B.family) (T' := A.family) h (φ n) (φ n')) : A ⟶ B :=
  ⟨{operation := 𝟙 ρ
    map := 𝟙 R
    points_eq := fun i => by simp [testHom, labelMap_id]
    torsor := fun n => (SchemeTorsor.MapOver.ofIso (φ n)).compOver
      (A.restrict (ChainNode.lift_id n).le)
      ((Category.id_comp _).trans (functionsTestHom_congr rfl))
    naturality := fun {n n'} h => by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hφ n n' h).symm).trans ?_)
      exact (comp_restrict (A := A.point) (φ n').hom.hom _ _).trans
        (comp_restrict (A := A.point) (φ n').hom.hom _ _).symm }, rfl, rfl⟩

theorem isoAt_ofIsos (φ : ∀ n, B.torsor n ≅ A.torsor n)
    (hφ : ∀ n n' (h : n ≤ n'),
      SchemeTorsor.Family.Commutes (T := B.family) (T' := A.family) h (φ n) (φ n'))
    (n : ChainNode ρ) : isoAt (ofIsos φ hφ) n = φ n :=
  Iso.ext (SchemeTorsor.Hom.ext ((comp_restrict (A := A.point) (φ n).hom.hom _ _).trans
    (comp_restrict_self (A := A.point) _ _)))

/-- A morphism over identities is determined by its isomorphisms. -/
theorem hom_ext {f g : A ⟶ B} (h : ∀ n, isoAt f n = isoAt g n) : f = g := by
  refine Subtype.ext (Hom.ext' (f.2.1.trans g.2.1.symm) (f.2.2.trans g.2.2.symm) fun n => ?_)
  have hg : n.lift (Hom.operation g.1) ≤ n := by
    rw [show Hom.operation g.1 = 𝟙 ρ from g.2.1, ChainNode.lift_id]
  have e := congrArg (fun i => i.hom.hom ≫ (A.point.restrict hg).hom) (h n)
  exact (comp_restrict (A := A.point) (Hom.torsor f.1 n).hom _ _).symm.trans
    (e.trans ((comp_restrict (A := A.point) (Hom.torsor g.1 n).hom _ _).trans
      (comp_restrict_self (A := A.point) _ _)))

end ChainAt

variable {x hx} {s : Steps ρ m}

variable (hx) in
/-- The disc of a node is cut in pieces by those of its parts at the clusters. -/
theorem isPieces_clusterNode (n : ChainNode ρ) : SatakeTheory.Factorisation.IsPieces
    fun c => functionsTestHom X (ChainNode.discHom hx (le_clusterNode c n)) := by
  have hle : ∀ {S S' : Set (Label ρ)}, S' ⊆ S → ChainNode.pointsAt x S' ⊆ ChainNode.pointsAt x S :=
    fun h _ hy => (ChainNode.mem_pointsAt x).2
      (((ChainNode.mem_pointsAt x).1 hy).imp fun _ hi => ⟨h hi.1, hi.2⟩)
  have hs : ∀ y, y ∈ ChainNode.pointsAt x n.support ↔
      ∃ c, y ∈ ChainNode.pointsAt x (clusterNode c n).support := fun y => by
    refine ⟨fun hy => ?_, fun ⟨c, hy⟩ => hle (fun _ h => h.1) hy⟩
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt x).1 hy
    exact ⟨⟦i⟧, (ChainNode.mem_pointsAt x).2 ⟨i, ⟨hi, rfl⟩, rfl⟩⟩
  have hoff : ∀ c c', c ≠ c' → ∀ y ∈ ChainNode.pointsAt x (clusterNode c n).support,
      ∀ z ∈ ChainNode.pointsAt x (clusterNode c' n).support,
        LiesOffGraphs (fun _ : PUnit.{1} => y.left) (𝟙 _) z.left := fun c c' h y hy z hz => by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt x).1 hy
    obtain ⟨j, hj, rfl⟩ := (ChainNode.mem_pointsAt x).1 hz
    exact hx i j fun e => h (hi.2.symm.trans ((Quotient.sound e).trans hj.2))
  exact PuncturedDiscData.isPieces_functions hs hoff (fun c => hle fun _ h => h.1)
    (fun c => ChainNode.discHom hx (le_clusterNode c n)) fun _ => rfl

variable (hx s) in
/-- So the bundles after each step determine those at all nodes. -/
def generates : s.zigzag.Generates (ChainAt.nodeDiscs x hx) (Quotient (colour ρ).cluster) where
  part := clusterNode
  le_part := le_clusterNode
  part_mono := clusterNode_mono
  isPieces := isPieces_clusterNode hx
  exists_stage_le := s.exists_stage_le_clusterNode

variable (s) in
/-- **The source's data of a point with a chain**: the bundles on the disc after each step, and for
successive ones the isomorphism, off the graphs of the step between them, with the bundle that is
the restriction of both. -/
def toModifications : ChainAt x hx G ⥤ Modifications (fun i => offι x (s.labels i)) G where
  obj A :=
    { bundle j := A.torsor (s.stage j)
      modification i :=
        (A.restrict (s.zigzag.before_le i)).compare (A.restrict (s.zigzag.after_le i)) }
  map f := ⟨fun j => (ChainAt.isoAt f (s.stage j)).symm, fun i =>
    (SchemeTorsor.MapOver.compare_comm_iff _ _ _ _ _ _).2
      ⟨(ChainAt.isoAt f (s.mid i)).symm,
        (ChainAt.commutes_isoAt f (s.zigzag.before_le i)).inv,
        (ChainAt.commutes_isoAt f (s.zigzag.after_le i)).inv⟩⟩
  map_id A := Subtype.ext (funext fun j =>
    congrArg Iso.symm (ChainAt.isoAt_id A (s.stage j)))
  map_comp f g := Subtype.ext (funext fun j =>
    congrArg Iso.symm (ChainAt.isoAt_comp f g (s.stage j)))

/-- Morphisms over identities that agree on the bundles after each step are equal. -/
instance : (toModifications (hx := hx) (G := G) s).Faithful where
  map_injective {A B f g} h := ChainAt.hom_ext (congrFun
    ((SchemeTorsor.Family.existsUnique_isos (T := B.family) (T' := A.family) (generates hx s)
      (fun j => ChainAt.isoAt f (s.stage j)) fun i => ⟨ChainAt.isoAt f (s.mid i),
        ChainAt.commutes_isoAt f (s.zigzag.before_le i),
        ChainAt.commutes_isoAt f (s.zigzag.after_le i)⟩).unique
      ⟨fun _ _ => ChainAt.commutes_isoAt f, fun _ => rfl⟩
      ⟨fun _ _ => ChainAt.commutes_isoAt g, fun j => congrArg (fun φ => (φ.1 j).symm) h.symm⟩))

/-- Isomorphisms of the bundles after each step that commute with the modifications come from a
morphism. -/
instance : (toModifications (hx := hx) (G := G) s).Full where
  map_surjective {A B} f := by
    obtain ⟨φ, ⟨hφ, hf⟩, -⟩ := SchemeTorsor.Family.existsUnique_isos (T := B.family)
      (T' := A.family) (generates hx s) (fun j => (f.1 j).symm) fun i => by
        obtain ⟨e, h₀, h₁⟩ := (SchemeTorsor.MapOver.compare_comm_iff _ _ _ _ _ _).1 (f.2 i)
        exact ⟨e.symm, SchemeTorsor.Family.Commutes.inv (T := A.family) (T' := B.family)
          (f := f.1 i.castSucc) (f' := e) h₀, SchemeTorsor.Family.Commutes.inv (T := A.family)
          (T' := B.family) (f := f.1 i.succ) (f' := e) h₁⟩
    exact ⟨ChainAt.ofIsos φ hφ, Subtype.ext (funext fun j => congrArg Iso.symm
      ((ChainAt.isoAt_ofIsos φ hφ (s.stage j)).trans (hf j)))⟩

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- All bundles with modifications come from a chain. -/
instance : (toModifications (hx := hx) (G := G) s).EssSurj where
  mem_essImage E := by
    let Z : SchemeTorsor.ZigzagFamily s.zigzag (ChainAt.nodeDiscs x hx) G :=
      { bundle j := E.bundle j
        common i := (E.bundle i.castSucc).pullback (offι x (s.labels i))
        before i := SchemeTorsor.MapOver.ofPullback _ _
        after i := (SchemeTorsor.MapOver.ofIso (E.modification i)).compOver
          (SchemeTorsor.MapOver.ofPullback _ _) (Category.id_comp _) }
    let F := Z.family (generates hx s)
    let A : ChainAt x hx G := ⟨F.torsor, F.restrict, F.restrict_refl, F.restrict_trans⟩
    refine ⟨A, ⟨Modifications.isoMk (Z.stageIso (generates hx s)) fun i => ?_⟩⟩
    obtain ⟨e, h₀, h₁⟩ := Z.exists_midIso (generates hx s) i
    rw [← SchemeTorsor.MapOver.compare_ofPullback (E.modification i)]
    exact (SchemeTorsor.MapOver.compare_comm_iff _ _ _ _ _ _).2 ⟨e, h₀, h₁⟩

/-- **The points at a tuple are those of the convolution local Hecke stack.** -/
instance : (toModifications (hx := hx) (G := G) s).IsEquivalence where

end Tuple

variable (X G) in
/-- The operation and the algebra of a point. -/
abbrev toBase : ChainPoint.{u, w} X G ⥤ FactorisationOperation.{w} × CommAlgCat.{u} k :=
  toOperation.prod' toAlgebra

variable (ρ X R) in
/-- The tuples of points with labels those of the output of an operation, disjoint for different
clusters. -/
abbrev Tuples :=
  {x : Label ρ → (testScheme R ⟶ X) // IsClusterDisjoint X (colour ρ) x}

variable (ρ X G R) in
/-- The points over an operation and an algebra are those at the tuples of points. -/
def toFiber : (Σ x : Tuples ρ X R, ChainAt x.1 x.2 G) ⥤ (toBase X G).Fiber (ρ, R) :=
  Sigma.desc fun x =>
    { obj A := ⟨A.point, rfl⟩
      map f := ⟨f.1, by
        have e : (toBase X G).map f.1 = 𝟙 (ρ, R) := Prod.ext f.2.1 f.2.2
        exact e ▸ IsHomLift.map (toBase X G) f.1⟩ }

instance : (toFiber ρ X G R).Faithful where
  map_injective := by
    rintro ⟨x, A⟩ ⟨_, B⟩ ⟨f⟩ ⟨g⟩ h
    have h' := congrArg (fun z => z.1) h
    exact congrArg Sigma.SigmaHom.mk (Subtype.ext h')

instance : (toFiber ρ X G R).Full where
  map_surjective := by
    rintro ⟨⟨x, hx⟩, A⟩ ⟨⟨y, hy⟩, B⟩ ⟨(f : A.point ⟶ B.point), hf⟩
    have e : 𝟙 (ρ, R) = (toBase X G).map f :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ (toBase X G) A.point B.point (𝟙 (ρ, R)) f hf
    have h₁ : Hom.operation f = 𝟙 ρ := (congrArg Prod.fst e).symm
    have h₂ : Hom.map f = 𝟙 R := (congrArg Prod.snd e).symm
    obtain rfl : y = x := funext fun i => by
      have h : y i = testHom (Hom.map f) ≫ x (labelMap (Hom.operation f) i) := Hom.points_eq f i
      rw [h, h₁, h₂, labelMap_id, PuncturedDiscData.testHom_id, Category.id_comp]
    exact ⟨.mk ⟨f, h₁, h₂⟩, rfl⟩

instance : (toFiber ρ X G R).EssSurj where
  mem_essImage := by
    rintro ⟨⟨ρ', R', x, hx, t, r, r₁, r₂⟩, h⟩
    obtain rfl : ρ' = ρ := congrArg Prod.fst h
    obtain rfl : R' = R := congrArg Prod.snd h
    exact ⟨⟨⟨x, hx⟩, ⟨t, r, r₁, r₂⟩⟩, ⟨Iso.refl _⟩⟩

instance : (toFiber ρ X G R).IsEquivalence where

/-- Disjoint unions of equivalent categories are equivalent. -/
theorem nonempty_sigma_equivalence {I J : Type*} {i : I → J} (hi : i.Bijective) {C : I → Type*}
    {D : J → Type*} [∀ a, Category (C a)] [∀ b, Category (D b)] (F : ∀ a, C a ⥤ D (i a))
    [∀ a, (F a).IsEquivalence] : Nonempty ((Σ a, C a) ≌ Σ b, D b) :=
  have h : ∀ {A B : Σ b, D b}, (A ⟶ B) → A.1 = B.1 := fun ⟨_⟩ => rfl
  have : (Sigma.desc fun a => F a ⋙ Sigma.incl (i a)).IsEquivalence :=
    { faithful := ⟨by
        rintro ⟨a, A⟩ ⟨_, B⟩ ⟨f⟩ ⟨g⟩ h
        exact congrArg Sigma.SigmaHom.mk ((F a).map_injective ((Sigma.incl _).map_injective h))⟩
      full := ⟨by
        rintro ⟨a, A⟩ ⟨b, B⟩ f
        obtain rfl : a = b := hi.1 (h f)
        exact ⟨.mk ((F a ⋙ Sigma.incl (i a)).preimage f),
          (F a ⋙ Sigma.incl (i a)).map_preimage f⟩⟩
      essSurj := ⟨fun ⟨b, B⟩ => by
        obtain ⟨a, rfl⟩ := hi.2 b
        exact ⟨⟨a, (F a).objPreimage B⟩, ⟨(Sigma.incl _).mapIso ((F a).objObjPreimageIso B)⟩⟩⟩ }
  ⟨(Sigma.desc fun a => F a ⋙ Sigma.incl (i a)).asEquivalence⟩

end LanglandsStatement.ChainPoint

end
