import Canon.LanglandsStatement.CrossNode
import Canon.LanglandsStatement.DiscToCurve
import Canon.LanglandsStatement.GlobalChain
import Canon.LanglandsStatement.SatakeFunctor.ChainPoint

/-!
# Maps from chains on the curve to chains on discs

A chain of modifications on the curve over a module operation restricts to one on discs over a
part with a colour as output: the bundle of a node of the part is the inverse image of that of its
node on the curve, along the inclusion of the punctured disc.  For the operation of one acting
colour this is the map from the Hecke stack to pairs of bundles on the disc.  These maps compose
with maps of chains on both sides.

## Main definitions

* `LanglandsStatement.ColourChain X G`: chains on discs over operations with a colour as output.
* `LanglandsStatement.CrossChain A B`: the maps to them from a chain on the curve.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands InfinityCat

namespace LanglandsStatement

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
  (G : Over (Spec (CommRingCat.of k))) [GrpObj G]

/-- A chain on discs over an operation of Hecke actions with a colour as output: a chain over its
operation of the factorisation operad.  `X` is any proper scheme over any commutative ring and `G`
any group scheme over it, where the source has a smooth projective curve and a reductive group. -/
structure ColourChain : Type (max (u + 1) w) where
  /-- The operation. -/
  operation : ColourOperation.{w}
  /-- The chain. -/
  chain : ChainPoint.{u, w} X G
  operation_eq : chain.operation = ColourOperation.toFactorisation.obj operation

namespace ColourChain

variable {X G} (B : ColourChain.{u, w} X G)

/-- A node of the chain as a node over the operation. -/
def node (n : ChainNode B.chain.operation) :
    ChainNode (ColourOperation.toFactorisation.obj B.operation) :=
  B.operation_eq ▸ n

/-- A label of the operation as a label of the chain. -/
def label (i : FactorisationOperation.Label (ColourOperation.toFactorisation.obj B.operation)) :
    FactorisationOperation.Label B.chain.operation :=
  B.operation_eq.symm ▸ i

lemma node_mono {n n' : ChainNode B.chain.operation} (h : n ≤ n') : B.node n ≤ B.node n' := by
  obtain ⟨τ, c, e⟩ := B
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := c
  dsimp only at e
  subst e
  exact h

lemma node_support_nonempty {n : ChainNode B.chain.operation} (h : n.support.Nonempty) :
    (B.node n).support.Nonempty := by
  obtain ⟨τ, c, e⟩ := B
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := c
  dsimp only at e
  subst e
  exact h

lemma mem_node_punctured {n : ChainNode B.chain.operation}
    {i : FactorisationOperation.Label (ColourOperation.toFactorisation.obj B.operation)} :
    i ∈ (B.node n).punctured ↔ B.label i ∈ n.punctured := by
  obtain ⟨τ, c, e⟩ := B
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := c
  dsimp only at e
  subst e
  exact Iff.rfl

/-- A morphism: a map of the operations and one of the chains over it. -/
structure Hom (B C : ColourChain.{u, w} X G) where
  /-- The map of operations. -/
  operation : B.operation ⟶ C.operation
  /-- The map of chains. -/
  chain : B.chain ⟶ C.chain
  operation_eq : eqToHom B.operation_eq.symm ≫ ChainPoint.Hom.operation chain ≫
    eqToHom C.operation_eq = ColourOperation.toFactorisation.map operation

theorem Hom.ext' {B C : ColourChain.{u, w} X G} {f g : Hom B C} (h : f.operation = g.operation)
    (h' : f.chain = g.chain) : f = g := by
  cases f; cases g; cases h; cases h'; rfl

instance category : Category (ColourChain.{u, w} X G) where
  Hom := Hom
  id B := ⟨𝟙 _, 𝟙 _, by
    rw [CategoryTheory.Functor.map_id, show ChainPoint.Hom.operation (𝟙 B.chain) = 𝟙 _ from rfl]
    simp⟩
  comp f g := ⟨f.operation ≫ g.operation, f.chain ≫ g.chain, by
    rw [CategoryTheory.Functor.map_comp, ← f.operation_eq, ← g.operation_eq,
      show ChainPoint.Hom.operation (f.chain ≫ g.chain) =
        ChainPoint.Hom.operation f.chain ≫ ChainPoint.Hom.operation g.chain from rfl]
    simp⟩
  id_comp f := Hom.ext' (Category.id_comp _) (Category.id_comp _)
  comp_id f := Hom.ext' (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Hom.ext' (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- Lifting nodes along a morphism is lifting them along its map of operations. -/
lemma node_lift {B C : ColourChain.{u, w} X G} (h : B ⟶ C) (n : ChainNode C.chain.operation) :
    B.node (n.lift (ChainPoint.Hom.operation (Hom.chain h))) =
      (C.node n).lift (ColourOperation.toFactorisation.map (Hom.operation h)) := by
  obtain ⟨o, c, he⟩ := h
  obtain ⟨τ, b, e⟩ := B
  obtain ⟨τ', b', e'⟩ := C
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := b
  obtain ⟨op', R', x', hx', t', r', r₁', r₂'⟩ := b'
  dsimp only at e e' he ⊢
  subst e e'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at he
  rw [← he]
  rfl

/-- The labels of a morphism are those of its map of operations. -/
lemma label_map {B C : ColourChain.{u, w} X G} (h : B ⟶ C)
    (i : FactorisationOperation.Label (ColourOperation.toFactorisation.obj C.operation)) :
    B.label (FactorisationOperation.labelMap
        (ColourOperation.toFactorisation.map (Hom.operation h)) i) =
      FactorisationOperation.labelMap (ChainPoint.Hom.operation (Hom.chain h)) (C.label i) := by
  obtain ⟨o, c, he⟩ := h
  obtain ⟨τ, b, e⟩ := B
  obtain ⟨τ', b', e'⟩ := C
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := b
  obtain ⟨op', R', x', hx', t', r', r₁', r₂'⟩ := b'
  dsimp only at e e' he ⊢
  subst e e'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at he
  rw [← he]
  rfl

end ColourChain

variable {X G}

/-- A bundle `E` on a punctured disc as the restriction of a bundle `P` on `U`, over a map `j` of
`U` to the curve (for instance the inclusion of an open part): a map of the disc to `U` over its
inclusion in the curve, and a map of bundles over it, by which `E` is the inverse image of `P`.  `X`
is any proper scheme over any commutative ring and `G` any group scheme over it, where the source
has a smooth projective curve and a reductive group. -/
structure DiscRestriction {R : CommAlgCat.{u} k} {D : PuncturedDiscData X}
    {U : Over (Spec (CommRingCat.of k))}
    (E : SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj D)))
    (P : SchemeTorsor G U) (j : U ⟶ X ⊗ testScheme R) (φ : R ⟶ D.algebra) where
  /-- The map of the disc. -/
  base : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ U
  isDiscToCurve : IsDiscToCurve D φ (base ≫ j)
  /-- The map of bundles. -/
  torsor : SchemeTorsor.MapOver base E P

/-- A map from a chain on the curve to a chain on discs, by which the second is the restriction of
the first: a map to a part with a colour that acts as output, a map of algebras that takes the
points to those of the colour, and for every node of the part its bundle on the disc as the
restriction of the bundle of its node on the curve, compatible with the restrictions of both chains.
When one modification is made, this is a morphism of the local Hecke stack from the restriction of
the modification on the curve to that on the disc.

`X` is any proper scheme over any commutative ring and `G` any group scheme over it; in the source
`X` is a smooth projective curve over an algebraically closed field of characteristic zero and `G`
is reductive.

See more: gaitsgory-outline-gl2 p.34
Convention: this is the map from the Hecke stack to its local version, read on all chains at once; the inclusion of the disc is any map that restricts to the inclusion on the neighbourhoods of the graphs, of which there is one for a separated curve. For one step this is (10.2), page 106 of glc-ii-kac-moody-fle. -/
structure CrossChain (A : GlobalChain.{u, w} X G) (B : ColourChain.{u, w} X G) where
  /-- The map of operations. -/
  operation : CrossMap A.operation B.operation
  /-- The map of algebras. -/
  map : A.algebra ⟶ B.chain.algebra
  points_eq : ∀ i, B.chain.points (B.label i) = testHom map ≫ A.points (operation.labelMap i)
  /-- The maps of bundles. -/
  restriction (n : ChainNode B.chain.operation) :
    DiscRestriction (B.chain.torsor n) (A.torsor (operation.lift (B.node n)))
      (graphsComplementι _) map
  naturality {n n' : ChainNode B.chain.operation} (h : n ≤ n') (hn : n'.support.Nonempty) :
    (B.chain.restrict h).hom ≫ (restriction n).torsor.hom =
      (restriction n').torsor.hom ≫
        (A.restrict (operation.lift_mono (B.node_mono h) (B.node_support_nonempty hn))).hom

/-- A map to a part of the curve followed by two restrictions, read on the curve. -/
theorem comp_domainHom_domainHom_ι {W : Over (Spec (CommRingCat.of k))}
    {ρ ρ' ρ'' : ModuleOperation.{w}} {R R' R'' : CommAlgCat.{u} k}
    {x : Fin ρ.tgt.size → (testScheme R ⟶ X)} {x' : Fin ρ'.tgt.size → (testScheme R' ⟶ X)}
    {x'' : Fin ρ''.tgt.size → (testScheme R'' ⟶ X)} {n : GlobalNode ρ} {n' : GlobalNode ρ'}
    {n'' : GlobalNode ρ''} {φ : R ⟶ R'} {φ' : R' ⟶ R''}
    (h : ∀ p ∈ n.puncturedPoints x, testHom φ ≫ p ∈ n'.puncturedPoints x')
    (h' : ∀ p ∈ n'.puncturedPoints x', testHom φ' ≫ p ∈ n''.puncturedPoints x'')
    (b : W ⟶ n''.domain x'') :
    (b ≫ GlobalNode.domainHom x' n' n'' φ' h' ≫ GlobalNode.domainHom x n n' φ h) ≫
        graphsComplementι _ = (b ≫ graphsComplementι _) ≫ X ◁ testHom (φ ≫ φ') := by
  rw [PuncturedDiscData.testHom_comp, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [GlobalNode.domainHom_ι, ← Category.assoc (GlobalNode.domainHom x' n' n'' φ' h'),
    GlobalNode.domainHom_ι, Category.assoc]

/-- A map to a part of the curve followed by a restriction, read on the curve. -/
theorem comp_domainHom_ι {W : Over (Spec (CommRingCat.of k))}
    {ρ ρ' : ModuleOperation.{w}} {R R' : CommAlgCat.{u} k}
    {x : Fin ρ.tgt.size → (testScheme R ⟶ X)} {x' : Fin ρ'.tgt.size → (testScheme R' ⟶ X)}
    {n : GlobalNode ρ} {n' : GlobalNode ρ'} {φ : R ⟶ R'}
    (h : ∀ p ∈ n.puncturedPoints x, testHom φ ≫ p ∈ n'.puncturedPoints x')
    (b : W ⟶ n'.domain x') :
    (b ≫ GlobalNode.domainHom x n n' φ h) ≫ graphsComplementι _ =
      (b ≫ graphsComplementι _) ≫ X ◁ testHom φ := by
  rw [Category.assoc, GlobalNode.domainHom_ι, Category.assoc]

omit [IsProper X.hom] in
/-- A change of algebras along an identity changes nothing on the curve. -/
theorem whiskerLeft_testHom_id (R : CommAlgCat.{u} k) :
    X ◁ testHom (𝟙 R) = 𝟙 (X ⊗ testScheme R) := by
  rw [PuncturedDiscData.testHom_id, MonoidalCategory.whiskerLeft_id]

/-- Three restrictions on the curve. -/
theorem domainHom₃_ι {ρ ρ₁ ρ₂ ρ₃ : ModuleOperation.{w}} {R R₁ R₂ R₃ : CommAlgCat.{u} k}
    {x : Fin ρ.tgt.size → (testScheme R ⟶ X)} {x₁ : Fin ρ₁.tgt.size → (testScheme R₁ ⟶ X)}
    {x₂ : Fin ρ₂.tgt.size → (testScheme R₂ ⟶ X)} {x₃ : Fin ρ₃.tgt.size → (testScheme R₃ ⟶ X)}
    {n : GlobalNode ρ} {n₁ : GlobalNode ρ₁} {n₂ : GlobalNode ρ₂} {n₃ : GlobalNode ρ₃} {φ : R ⟶ R₁}
    {φ₁ : R₁ ⟶ R₂} {φ₂ : R₂ ⟶ R₃}
    (h : ∀ p ∈ n.puncturedPoints x, testHom φ ≫ p ∈ n₁.puncturedPoints x₁)
    (h₁ : ∀ p ∈ n₁.puncturedPoints x₁, testHom φ₁ ≫ p ∈ n₂.puncturedPoints x₂)
    (h₂ : ∀ p ∈ n₂.puncturedPoints x₂, testHom φ₂ ≫ p ∈ n₃.puncturedPoints x₃) :
    GlobalNode.domainHom x₂ n₂ n₃ φ₂ h₂ ≫ GlobalNode.domainHom x₁ n₁ n₂ φ₁ h₁ ≫
        GlobalNode.domainHom x n n₁ φ h ≫ graphsComplementι _ =
      graphsComplementι _ ≫ X ◁ testHom ((φ ≫ φ₁) ≫ φ₂) := by
  rw [GlobalNode.domainHom_ι, ← Category.assoc (GlobalNode.domainHom x₁ n₁ n₂ φ₁ h₁),
    GlobalNode.domainHom_ι, Category.assoc, ← Category.assoc (GlobalNode.domainHom x₂ n₂ n₃ φ₂ h₂),
    GlobalNode.domainHom_ι, Category.assoc, PuncturedDiscData.testHom_comp,
    PuncturedDiscData.testHom_comp, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp]

/-- Brackets in a composite of a map, two restrictions before and one after. -/
theorem assoc_left {P Q Y₁ Y₂ Y₃ Y₄ Z : Over (Spec (CommRingCat.of k))} (F : P ⟶ Q) (b : Q ⟶ Y₁)
    (d₁ : Y₁ ⟶ Y₂) (d₂ : Y₂ ⟶ Y₃) (d₃ : Y₃ ⟶ Y₄) (e : Y₄ ⟶ Z) :
    (F ≫ (b ≫ d₁ ≫ d₂) ≫ d₃) ≫ e = (F ≫ b) ≫ d₁ ≫ d₂ ≫ d₃ ≫ e := by
  simp only [Category.assoc]

/-- Brackets in a composite of a map, one restriction before and two after. -/
theorem assoc_right {P Q Y₁ Y₂ Y₃ Y₄ Z : Over (Spec (CommRingCat.of k))} (F : P ⟶ Q)
    (b : Q ⟶ Y₁) (d₁ : Y₁ ⟶ Y₂) (d₂ : Y₂ ⟶ Y₃) (d₃ : Y₃ ⟶ Y₄) (e : Y₄ ⟶ Z) :
    ((F ≫ b ≫ d₁) ≫ d₂ ≫ d₃) ≫ e = (F ≫ b) ≫ d₁ ≫ d₂ ≫ d₃ ≫ e := by
  simp only [Category.assoc]

namespace CrossChain

variable {A A' : GlobalChain.{u, w} X G} {B B' : ColourChain.{u, w} X G}

theorem ext' {f g : CrossChain A B} (ho : f.operation = g.operation) (hm : f.map = g.map)
    (hb : ∀ n, (f.restriction n).base ≫ graphsComplementι _ =
      (g.restriction n).base ≫ graphsComplementι _)
    (ht : ∀ n, (f.restriction n).torsor.hom ≫
      (A.restrict (n := g.operation.lift (B.node n)) (n' := f.operation.lift (B.node n))
        (by rw [ho])).hom = (g.restriction n).torsor.hom) : f = g := by
  obtain ⟨o, φ, hp, t, ht'⟩ := f
  obtain ⟨o', φ', hp', t', ht''⟩ := g
  dsimp only at ho hm
  subst ho hm
  obtain rfl : t = t' := funext fun n => by
    have h₁ := hb n
    have h₂ := (GlobalChain.comp_restrict_self _ _).symm.trans (ht n)
    revert h₁ h₂
    dsimp only
    rcases t n with ⟨b, hb, m⟩
    rcases t' n with ⟨b', hb', m'⟩
    intro h₁ h₂
    obtain rfl := graphsComplement.hom_ext h₁
    obtain rfl := SchemeTorsor.MapOver.ext h₂
    rfl
  rfl

/-- A map of chains on the curve followed by a map to a chain on discs: the maps of operations and
algebras compose, and at a node the map of bundles is followed by that of the morphism.  `X` is any
proper scheme over any commutative ring and `G` any group scheme over it, where the source has a
smooth projective curve and a reductive group.

See more: gaitsgory-outline-gl2 p.34 ; glc-ii-kac-moody-fle p.106
Convention: the map from the global to the local Hecke stack is read on all chains at once, so its naturality in the chain on the curve is this composition. -/
def precomp (g : A' ⟶ A) (f : CrossChain A B) : CrossChain A' B where
  operation := f.operation.precomp (GlobalChain.Hom.operation g)
  map := GlobalChain.Hom.map g ≫ f.map
  points_eq i := by
    rw [f.points_eq, GlobalChain.Hom.points_eq g, PuncturedDiscData.testHom_comp, Category.assoc,
      f.operation.labelMap_precomp]
  restriction n :=
    { base := (f.restriction n).base ≫ GlobalChain.liftDomain (GlobalChain.Hom.operation g)
          (GlobalChain.Hom.map g) (GlobalChain.Hom.points_eq g) _ ≫
        GlobalNode.restrictDomain A'.points
          (f.operation.lift_precomp (GlobalChain.Hom.operation g) (B.node n)).le
      isDiscToCurve := by
        have h := (f.restriction n).isDiscToCurve.comp_testHom (GlobalChain.Hom.map g)
        simp only [GlobalNode.restrictDomain, GlobalChain.liftDomain, Category.assoc,
          GlobalNode.domainHom_ι] at h ⊢
        rw [reassoc_of% GlobalNode.domainHom_ι]
        simpa [testHom] using h
      torsor := ((f.restriction n).torsor.comp
          (GlobalChain.Hom.torsor g (f.operation.lift (B.node n)))).compOver
        (A'.restrict (f.operation.lift_precomp (GlobalChain.Hom.operation g) (B.node n)).le)
        (Category.assoc _ _ _) }
  naturality {n n'} h hn := by
    change (B.chain.restrict h).hom ≫ ((f.restriction n).torsor.hom ≫
        (GlobalChain.Hom.torsor g _).hom) ≫ (A'.restrict _).hom =
      (((f.restriction n').torsor.hom ≫ (GlobalChain.Hom.torsor g _).hom) ≫
        (A'.restrict _).hom) ≫ (A'.restrict _).hom
    rw [Category.assoc, ← Category.assoc (B.chain.restrict h).hom, f.naturality h hn,
      Category.assoc, ← Category.assoc (A.restrict _).hom, GlobalChain.Hom.naturality g,
      Category.assoc, A'.restrict_trans, Category.assoc, Category.assoc, A'.restrict_trans]

/-- A map to a chain on discs followed by a map of these chains: the maps of operations and algebras
compose, and at a node the map of the morphism is followed by that to the curve.  `X` is any proper
scheme over any commutative ring and `G` any group scheme over it, where the source has a smooth
projective curve and a reductive group.

See more: gaitsgory-outline-gl2 p.34 ; glc-ii-kac-moody-fle p.106
Convention: the map from the global to the local Hecke stack is read on all chains at once, so its naturality in the chain on discs, as for the two projections and for products of modifications, is this composition. -/
def postcomp (f : CrossChain A B) (h : B ⟶ B') : CrossChain A B' where
  operation := f.operation.postcomp (ColourChain.Hom.operation h)
  map := f.map ≫ ChainPoint.Hom.map (ColourChain.Hom.chain h)
  points_eq i := by
    rw [ChainPoint.Hom.points_eq (ColourChain.Hom.chain h), ← ColourChain.label_map, f.points_eq,
      PuncturedDiscData.testHom_comp, Category.assoc, f.operation.labelMap_postcomp]
  restriction n :=
    { base := functionsTestHom X (ChainPoint.liftDiscHom _ _
            (ChainPoint.Hom.points_eq (ColourChain.Hom.chain h)) n) ≫
          (f.restriction _).base ≫ GlobalNode.restrictDomain A.points
            ((f.operation.lift_postcomp (ColourChain.Hom.operation h) (B'.node n)).trans
              (congrArg f.operation.lift (ColourChain.node_lift h n).symm)).le
      isDiscToCurve := by
        have h' := (f.restriction _).isDiscToCurve.functionsTestHom_comp
          (ChainPoint.liftDiscHom _ _ (ChainPoint.Hom.points_eq (ColourChain.Hom.chain h)) n)
        simp only [GlobalNode.restrictDomain, Category.assoc, GlobalNode.domainHom_ι]
        simpa [testHom, functionsTestHom, ChainPoint.liftDiscHom, Category.assoc] using h'
      torsor := ((ChainPoint.Hom.torsor (ColourChain.Hom.chain h) n).comp
          (f.restriction _).torsor).compOver
        (A.restrict ((f.operation.lift_postcomp (ColourChain.Hom.operation h) (B'.node n)).trans
          (congrArg f.operation.lift (ColourChain.node_lift h n).symm)).le)
        (Category.assoc _ _ _) }
  naturality {n n'} hle hn := by
    change (B'.chain.restrict hle).hom ≫ ((ChainPoint.Hom.torsor (ColourChain.Hom.chain h) n).hom ≫
        (f.restriction _).torsor.hom) ≫ (A.restrict _).hom =
      (((ChainPoint.Hom.torsor (ColourChain.Hom.chain h) n').hom ≫ (f.restriction _).torsor.hom) ≫
        (A.restrict _).hom) ≫ (A.restrict _).hom
    rw [Category.assoc, ← Category.assoc (B'.chain.restrict hle).hom,
      ChainPoint.Hom.naturality (ColourChain.Hom.chain h), Category.assoc,
      ← Category.assoc (B.chain.restrict _).hom, f.naturality _ (hn.image _), Category.assoc,
      A.restrict_trans, Category.assoc, Category.assoc, A.restrict_trans]

/-- An identity before changes nothing. -/
theorem precomp_id (f : CrossChain A B) : f.precomp (𝟙 A) = f :=
  ext' (Category.id_comp (obj := Operation HeckeActionOperad.toFinPtd.{w}) f.operation)
    (Category.id_comp _)
    (fun n => (comp_domainHom_domainHom_ι _ _ (f.restriction n).base).trans (by
      rw [show GlobalChain.Hom.map (𝟙 A) = 𝟙 A.algebra from rfl, Category.comp_id,
        whiskerLeft_testHom_id]
      exact Category.comp_id _))
    fun n => (GlobalChain.comp_restrict _ _ _).trans
      ((GlobalChain.comp_restrict (f.restriction n).torsor.hom _ _).trans
        (GlobalChain.comp_restrict_self (f.restriction n).torsor.hom _))

/-- A composite before is one map before the other. -/
theorem precomp_comp {A'' : GlobalChain.{u, w} X G} (g' : A'' ⟶ A') (g : A' ⟶ A)
    (f : CrossChain A B) : f.precomp (g' ≫ g) = (f.precomp g).precomp g' :=
  ext' (Category.assoc (obj := Operation HeckeActionOperad.toFinPtd.{w}) _ _ _)
    (Category.assoc _ _ _)
    (fun n => (comp_domainHom_domainHom_ι _ _ (f.restriction n).base).trans (by
      refine Eq.trans ?_ (comp_domainHom_domainHom_ι _ _ _).symm
      refine Eq.trans ?_ (congrArg (· ≫ _)
        (comp_domainHom_domainHom_ι _ _ (f.restriction n).base)).symm
      rw [show GlobalChain.Hom.map (g' ≫ g) =
          GlobalChain.Hom.map g' ≫ GlobalChain.Hom.map g from rfl]
      simp only [Category.id_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← PuncturedDiscData.testHom_comp]))
    fun n => by
      let x := (f.restriction n).torsor.hom ≫
        (GlobalChain.Hom.torsor g (f.operation.lift (B.node n))).hom
      have nat := GlobalChain.Hom.naturality g'
        (f.operation.lift_precomp (GlobalChain.Hom.operation g) (B.node n)).le
      have hR : ((x ≫ (A'.restrict
            (f.operation.lift_precomp (GlobalChain.Hom.operation g) (B.node n)).le).hom) ≫
          (GlobalChain.Hom.torsor g' _).hom) = (x ≫ (GlobalChain.Hom.torsor g' _).hom) ≫
            (A''.restrict (GlobalNode.lift_monotone (GlobalChain.Hom.operation g')
              (f.operation.lift_precomp (GlobalChain.Hom.operation g) (B.node n)).le)).hom :=
        ((Category.assoc x _ _).trans (congrArg (x ≫ ·) nat)).trans (Category.assoc x _ _).symm
      have e : ∀ {P Q R S : Over (Spec (CommRingCat.of k))} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S)
          {T : Over (Spec (CommRingCat.of k))} (d : S ⟶ T),
          a ≫ (b ≫ c) ≫ d = ((a ≫ b) ≫ c) ≫ d := by intros; simp
      refine (GlobalChain.comp_restrict _ _ _).trans ?_
      refine (congrArg (· ≫ (A''.restrict _).hom) (e (f.restriction n).torsor.hom
        (GlobalChain.Hom.torsor g _).hom (GlobalChain.Hom.torsor g' _).hom
          (A''.restrict _).hom)).trans ?_
      refine (GlobalChain.comp_restrict (x ≫ (GlobalChain.Hom.torsor g' _).hom) _ _).trans ?_
      exact ((congrArg (· ≫ (A''.restrict _).hom) hR).trans
        (GlobalChain.comp_restrict (x ≫ (GlobalChain.Hom.torsor g' _).hom) _ _)).symm

/-- The map to the curve does not depend on how a node is written. -/
theorem base_congr (f : CrossChain A B) {m n : ChainNode B.chain.operation} (e : m = n)
    (d : m.disc B.chain.points ⟶ n.disc B.chain.points) (hd : d.map = 𝟙 _) :
    (functionsTestHom X d ≫ (f.restriction m).base) ≫ graphsComplementι _ =
      (f.restriction n).base ≫ graphsComplementι _ := by
  subst e
  rw [show d = 𝟙 _ from PuncturedDiscData.Hom.ext hd, functionsTestHom,
    CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id, Category.id_comp]

/-- The map of bundles does not depend on how a node is written. -/
theorem torsor_congr (f : CrossChain A B) {m n : ChainNode B.chain.operation} (e : m = n)
    (h : m ≤ n) (h' : f.operation.lift (B.node n) ≤ f.operation.lift (B.node m)) :
    ((B.chain.restrict h).hom ≫ (f.restriction m).torsor.hom) ≫ (A.restrict h').hom =
      (f.restriction n).torsor.hom := by
  subst e
  rw [show (B.chain.restrict h).hom = 𝟙 _ from B.chain.restrict_refl m, Category.id_comp]
  exact GlobalChain.comp_restrict_self (f.restriction m).torsor.hom h'

/-- An identity after changes nothing. -/
theorem postcomp_id (f : CrossChain A B) : f.postcomp (𝟙 B) = f :=
  ext' (Category.comp_id (obj := Operation HeckeActionOperad.toFinPtd.{w}) f.operation)
    (Category.comp_id _)
    (fun n => by
      dsimp only [postcomp]
      refine (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans ?_
      refine (comp_domainHom_ι _ _).trans ?_
      rw [whiskerLeft_testHom_id]
      refine (Category.comp_id _).trans ?_
      exact f.base_congr (ChainNode.lift_id n) _ rfl)
    fun n => (GlobalChain.comp_restrict _ _ _).trans
      (f.torsor_congr (ChainNode.lift_id n) (ChainNode.lift_id n).le _)

/-- Maps before and after commute. -/
theorem postcomp_precomp (g : A' ⟶ A) (f : CrossChain A B) (h : B ⟶ B') :
    (f.precomp g).postcomp h = (f.postcomp h).precomp g :=
  ext' (Category.assoc (obj := Operation HeckeActionOperad.toFinPtd.{w}) _ _ _)
    (Category.assoc _ _ _)
    (fun n => by
      dsimp only [precomp, postcomp, GlobalNode.restrictDomain, GlobalChain.liftDomain]
      refine (assoc_left _ _ _ _ _ _).trans (Eq.trans ?_ (assoc_right _ _ _ _ _ _).symm)
      refine congrArg (_ ≫ ·) ((domainHom₃_ι _ _ _).trans
        (Eq.trans ?_ (domainHom₃_ι _ _ _).symm))
      simp only [Category.id_comp, Category.comp_id])
    fun n => by
      have nat := GlobalChain.Hom.naturality g
        ((f.operation.lift_postcomp (ColourChain.Hom.operation h) (B'.node n)).trans
          (congrArg f.operation.lift (ColourChain.node_lift h n).symm)).le
      simp only [precomp, postcomp, SchemeTorsor.MapOver.comp, SchemeTorsor.MapOver.compOver,
        Category.assoc]
      rw [reassoc_of% nat]
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
      exact ((congrArg (_ ≫ ·) (A'.restrict_trans _ _)).trans (A'.restrict_trans _ _)).trans
        (A'.restrict_trans _ _).symm

/-- Two restrictions of chains on discs, one after the other. -/
theorem base_congr₂ (f : CrossChain A B) {D D' : PuncturedDiscData X}
    {m n : ChainNode B.chain.operation} (e : m = n) (d : m.disc B.chain.points ⟶ D)
    (d₁ : n.disc B.chain.points ⟶ D') (d₂ : D' ⟶ D) (hd : d.map = d₁.map ≫ d₂.map) :
    (functionsTestHom X d ≫ (f.restriction m).base) ≫ graphsComplementι _ =
      (functionsTestHom X d₂ ≫ functionsTestHom X d₁ ≫ (f.restriction n).base) ≫
        graphsComplementι _ := by
  subst e
  rw [← Category.assoc (functionsTestHom X d₂), ChainPoint.functionsTestHom_comp d₁ d₂ d hd.symm]

/-- Nodes of a chain that a crossing map reaches lift strictly. -/
theorem lift_lift_eq (f : CrossChain A B) {B'' : ColourChain.{u, w} X G} (h : B ⟶ B')
    (h' : B' ⟶ B'') (n : ChainNode B''.chain.operation) :
    n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain (h ≫ h'))) =
      (n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h'))).lift
        (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) := by
  have hc : ∀ i j, (FactorisationOperation.colour B.chain.operation).cluster i j := by
    have hf := f.operation.post.cluster_of_act B.operation.root f.operation.isSome_act
    obtain ⟨τ, c, e⟩ := B
    obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := c
    dsimp only at e
    subst e
    exact hf
  let u := ChainPoint.Hom.operation (ColourChain.Hom.chain h)
  let v := ChainPoint.Hom.operation (ColourChain.Hom.chain h')
  change n.lift (u ≫ v) = (n.lift v).lift u
  refine ChainNode.ext ?_ ?_ (Set.ext fun a => ?_)
  · exact ((Set.image_image _ _ _).trans (Set.image_congr fun i _ =>
      (FactorisationOperation.labelMap_comp (f := u) (g := v) i).symm)).symm
  · exact ((Set.image_image _ _ _).trans (Set.image_congr fun i _ =>
      (FactorisationOperation.labelMap_comp (f := u) (g := v) i).symm)).symm
  by_cases ha : a ∈ FactorisationOperation.heckeInputs B.chain.operation
  · exact ChainNode.mem_lift_comp_iff u v n
      (j := B.chain.operation.hom.label a B.chain.operation.root ha.2 0) ⟨ha.2, 0, rfl⟩
      (l := 0) (hc _ _)
  · exact iff_of_false (fun h => ha ((n.lift (u ≫ v)).inputs_subset h))
      (fun h => ha (((n.lift v).lift u).inputs_subset h))

/-- The map of bundles at a node read through an equal one. -/
theorem torsor_congr_comp (f : CrossChain A B) {W : Over (Spec (CommRingCat.of k))}
    {m m' : ChainNode B.chain.operation} (e : m = m') (x : W ⟶ (B.chain.torsor m').tot) (h : m ≤ m')
    (h' : f.operation.lift (B.node m') ≤ f.operation.lift (B.node m)) :
    ((x ≫ (B.chain.restrict h).hom) ≫ (f.restriction m).torsor.hom) ≫ (A.restrict h').hom =
      x ≫ (f.restriction m').torsor.hom := by
  rw [Category.assoc, Category.assoc, ← Category.assoc (B.chain.restrict h).hom,
    f.torsor_congr e h h']

/-- The map to the curve of a composite, read on the curve. -/
theorem postcomp_base_ι (f : CrossChain A B) (h : B ⟶ B') (n : ChainNode B'.chain.operation) :
    ((f.postcomp h).restriction n).base ≫ graphsComplementι _ =
      functionsTestHom X (ChainPoint.liftDiscHom _ _
          (ChainPoint.Hom.points_eq (ColourChain.Hom.chain h)) n) ≫
        (f.restriction _).base ≫ graphsComplementι _ := by
  dsimp only [postcomp, GlobalNode.restrictDomain]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((GlobalNode.domainHom_ι _ _ _ _ _).trans ?_))))
  exact (congrArg (_ ≫ ·) (whiskerLeft_testHom_id _)).trans (Category.comp_id _)

/-- A composite after is one map after the other. -/
theorem postcomp_comp {B'' : ColourChain.{u, w} X G} (f : CrossChain A B) (h : B ⟶ B')
    (h' : B' ⟶ B'') : f.postcomp (h ≫ h') = (f.postcomp h).postcomp h' :=
  ext' (Category.assoc (obj := Operation HeckeActionOperad.toFinPtd.{w}) _ _ _).symm
    (Category.assoc _ _ _).symm
    (fun n =>
      (postcomp_base_ι f (h ≫ h') n).trans
        (((Category.assoc _ _ _).symm.trans (f.base_congr₂ (f.lift_lift_eq h h' n) _
          (ChainPoint.liftDiscHom _ _ (ChainPoint.Hom.points_eq (ColourChain.Hom.chain h))
            (n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h'))))
          (ChainPoint.liftDiscHom _ _ (ChainPoint.Hom.points_eq (ColourChain.Hom.chain h')) n)
          rfl)).trans
        (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          (postcomp_base_ι f h _).symm))).trans (postcomp_base_ι (f.postcomp h) h' n).symm)))
    fun n => by
      dsimp only [postcomp, SchemeTorsor.MapOver.comp, SchemeTorsor.MapOver.compOver]
      let x := (ChainPoint.Hom.torsor (ColourChain.Hom.chain h') n).hom ≫
        (ChainPoint.Hom.torsor (ColourChain.Hom.chain h)
          (n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h')))).hom
      have hle := (congrArg (fun m => f.operation.lift (B.node m)) (f.lift_lift_eq h h' n)).ge
      have e₁ : ∀ {P Q R S : Over (Spec (CommRingCat.of k))} (a : P ⟶ Q) (b : Q ⟶ R)
          {T U : Over (Spec (CommRingCat.of k))} (c : R ⟶ S) (d : S ⟶ T) (e : T ⟶ U),
          (a ≫ (b ≫ c) ≫ d) ≫ e = (((a ≫ b) ≫ c) ≫ d) ≫ e := by intros; simp
      refine (GlobalChain.comp_restrict _ _ _).trans ?_
      refine (GlobalChain.comp_restrict _ ?_ hle).symm.trans ?_
      swap
      · refine (congrArg (· ≫ _) (f.torsor_congr_comp (f.lift_lift_eq h h' n) x _ hle)).trans ?_
        exact ((e₁ _ _ _ _ _).trans (GlobalChain.comp_restrict _ _ _)).symm

end CrossChain

end LanglandsStatement
