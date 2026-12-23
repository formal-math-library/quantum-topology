import Canon.LanglandsStatement.CrossChain
import Canon.LanglandsStatement.CrossChain.Witnesses.HeckeMorphisms
import Canon.LanglandsStatement.SatakeFunctor.ChainPoint.Sanity
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing.Sanity
import Canon.Lemmas.LanglandsSpectral.HK.CrossFactor
import Canon.Lemmas.LanglandsStatement.CrossChain.Inclusions
import Canon.Lemmas.SatakeTheory.Chains.CosetMorphisms

/-!
# Tests for maps from chains on the curve to chains on discs

* the restriction of a bundle to a disc is its inverse image along the inclusion, unique up to one
  isomorphism; a bundle off some points restricts to discs without them, not to the whole disc;
* **the maps to one modification on discs are the map from the Hecke stack to the local Hecke
  stack**: the morphisms from the restriction of the modification on the curve;
* a colour that acts gets the points of the module: trivial chains at the same tuple have a map,
  also when points coincide, and none exists to a chain at another rational point;
* over a base colour there are no nodes, so such a map is one of operations and algebras;
* at an unpunctured Hecke node the disc goes to its own point, not to another one;
* for a Hecke colour at the rational point, in place of a curve, the trivial bundles restrict;
* maps of chains before and after compose, and commute with each other;
* chains on discs have images along maps of operations and algebras, through which morphisms factor
  uniquely; points of different clusters differ;
* the morphisms between two modifications by loops are the relations of a double coset, and on the
  projective line some modification has none to the trivial one;
* on a smooth projective curve every chain restricts to discs, maps of chains induce maps of their
  restrictions, and trivial bundles restrict to a modification by a loop exactly when the loop
  extends over the disc.
-/

noncomputable section

namespace LanglandsStatement.CrossChainSanity

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands InfinityCat

/-! ## The restriction of a bundle to a disc -/

section Restriction

section Proper

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {R : CommAlgCat.{u} k} {D : PuncturedDiscData X}
  {φ : R ⟶ D.algebra}

/-- A map over the inclusion of an unpunctured disc meets the graph of every point of the tuple. -/
theorem exists_eq_graph
    {g : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ X ⊗ testScheme R}
    (hg : IsDiscToCurve D φ g) (hp : D.punctured = ∅) {q : testScheme D.algebra ⟶ X}
    (hq : q ∈ D.points) (z : (testScheme D.algebra).left) :
    ∃ y, g.left y = (lift q (testHom φ)).left z := by
  obtain ⟨i, hi, e⟩ := hg
  let P : {p // p ∈ D.points} := ⟨q, hq⟩
  let s := pullback.lift (D.tuple P).left (𝟙 _)
      ((Over.w (D.tuple P)).trans (Category.id_comp _).symm)
  have hz : s z ∈ Set.range (graphsIdeal D.tuple ^ (0 + 1)).subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι, zero_add, pow_one, coe_support_graphsIdeal]
    exact Set.mem_iUnion.2 ⟨P, z, rfl⟩
  obtain ⟨w, hw⟩ := hz
  let d : puncturedAt D.tuple D.puncturedLabels := ⟨neighbourhoodToDisc D.tuple 0 w, by
    rw [PuncturedDiscData.Sanity.puncturedAt_eq_top D hp]; trivial⟩
  refine ⟨(puncturedAt D.tuple D.puncturedLabels).toSpecΓ d, ?_⟩
  refine (congrArg (fun ψ : (puncturedAt D.tuple D.puncturedLabels).toScheme ⟶ _ => ψ d) e).trans ?_
  have h₁ : i (neighbourhoodToDisc D.tuple 0 w) = s z :=
    (congrArg (fun ψ : _ ⟶ pullback X.hom (testScheme D.algebra).hom => ψ w) (hi 0)).trans hw
  refine (congrArg (testMap (testHom φ)) h₁).trans ?_
  have h₂ : s ≫ testMap (testHom φ) = (lift q (testHom φ)).left := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, testMap, pullback.map, pullback.lift_fst, Category.comp_id,
        pullback.lift_fst]
      exact congrArg (fun f => f.left) (lift_fst q (testHom φ)).symm
    · rw [Category.assoc, testMap, pullback.map, pullback.lift_snd, pullback.lift_snd_assoc,
        Category.id_comp]
      exact congrArg (fun f => f.left) (lift_snd q (testHom φ)).symm
  exact congrArg (fun ψ : (testScheme D.algebra).left ⟶ pullback X.hom (testScheme R).hom => ψ z) h₂

/-- **A bundle off a point does not restrict to the whole disc around it.** -/
theorem isEmpty_discRestriction [Nontrivial D.algebra] (hp : D.punctured = ∅) {κ : Type}
    [Fintype κ] {y : κ → (testScheme R ⟶ X)} {i : κ} (hi : testHom φ ≫ y i ∈ D.points)
    (E : SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj D)))
    (P : SchemeTorsor G (graphsComplement y)) :
    IsEmpty (DiscRestriction E P (graphsComplementι y) φ) := by
  refine ⟨fun r => ?_⟩
  obtain ⟨z⟩ : Nonempty (PrimeSpectrum D.algebra) := inferInstance
  obtain ⟨x, hx⟩ := exists_eq_graph r.isDiscToCurve hp hi z
  have h : (graphsComplementι y).left (r.base.left x) ∈ graphsComplementOpens y :=
    (r.base.left x).2
  refine (mem_graphsComplementOpens y _).1 h i ⟨(testHom φ).left z, Eq.trans ?_ hx.symm⟩
  have e : testHom φ ≫ lift (y i) (𝟙 _) = lift (testHom φ ≫ y i) (testHom φ) := by
    rw [comp_lift, Category.comp_id]
  exact congrArg (fun f => f.left z) e

end Proper

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {R : CommAlgCat.{u} k} {D : PuncturedDiscData X} {φ : R ⟶ D.algebra}
  {U : Over (Spec (CommRingCat.of k))} {j : U ⟶ X ⊗ testScheme R} {P : SchemeTorsor G U}
  {E E' : SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj D))}

/-- A bundle off some points of the curve restricts to every disc without these points. -/
theorem exists_discRestriction {κ : Type} [Fintype κ] {y : κ → (testScheme R ⟶ X)}
    (h : ∀ i, testHom φ ≫ y i ∈ D.punctured) (P : SchemeTorsor G (graphsComplement y)) :
    ∃ E, Nonempty (DiscRestriction E P (graphsComplementι y) φ) := by
  obtain ⟨g, hg⟩ := exists_discToComplement y D φ h
  exact ⟨P.pullback g, ⟨g, hg, .ofPullback P g⟩⟩

/-- **The restriction to the disc is the inverse image** along the inclusion. -/
theorem nonempty_discRestriction_iff [Mono j]
    {i : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ U}
    (hi : IsDiscToCurve D φ (i ≫ j)) :
    Nonempty (DiscRestriction E P j φ) ↔ Nonempty (E ≅ P.pullback i) := by
  refine ⟨fun ⟨b, hb, t⟩ => ?_, fun ⟨e⟩ =>
    ⟨i, hi, (SchemeTorsor.MapOver.ofIso e).compOver (.ofPullback P i) (Category.id_comp i)⟩⟩
  obtain rfl : b = i := (cancel_mono j).1 (LanglandsSpectral.discToCurve_eq hb hi)
  exact ⟨t.isoPullback⟩

/-- Two restrictions are identified by one isomorphism. -/
theorem existsUnique_iso [Mono j] (r : DiscRestriction E P j φ) (r' : DiscRestriction E' P j φ) :
    ∃! e : E ≅ E', e.hom.hom ≫ r'.torsor.hom = r.torsor.hom := by
  obtain ⟨b, hb, t⟩ := r
  obtain ⟨b', hb', t'⟩ := r'
  obtain rfl : b = b' := (cancel_mono j).1 (LanglandsSpectral.discToCurve_eq hb hb')
  refine ⟨t.isoPullback ≪≫ t'.isoPullback.symm, ?_, fun e he => ?_⟩
  · dsimp only
    rw [← t'.isoPullback_hom_fst, ← t.isoPullback_hom_fst, ← Category.assoc,
      ← SchemeTorsor.comp_hom]
    simp
  · refine Iso.ext (SchemeTorsor.Hom.ext (t'.isPullback.hom_ext (he.trans ?_) ?_))
    · rw [← t'.isoPullback_hom_fst, ← t.isoPullback_hom_fst, ← Category.assoc,
        ← SchemeTorsor.comp_hom]
      simp
    · rw [SchemeTorsor.Hom.hom_proj, SchemeTorsor.Hom.hom_proj]

end Restriction

/-! ## One colour acts -/

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {R : CommAlgCat.{u} k}

/-- Trivial bundles on the discs of an operation with a colour as output. -/
def trivialColourAt (τ : ColourOperation.{w})
    (y : FactorisationOperation.Label (ColourOperation.toFactorisation.obj τ) →
      (testScheme R ⟶ X))
    (hy : IsClusterDisjoint X (FactorisationOperation.colour
      (ColourOperation.toFactorisation.obj τ)) y) : ColourChain.{u, w} X G :=
  ⟨τ, ChainPoint.Sanity.trivialPoint _ y hy, rfl⟩

/-- Maps of trivial bundles: bases at the nodes over the inclusions of the discs that commute with
restriction give a map to a part with a colour as output. -/
def trivialCross {ρ : ModuleOperation.{w}} {τ : ColourOperation.{w}} (f : CrossMap ρ τ)
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X))
    (y : FactorisationOperation.Label (ColourOperation.toFactorisation.obj τ) →
      (testScheme R ⟶ X))
    (hy : IsClusterDisjoint X (FactorisationOperation.colour
      (ColourOperation.toFactorisation.obj τ)) y)
    (hxy : ∀ i, y i = x (f.labelMap i))
    (b : ∀ m : ChainNode (ColourOperation.toFactorisation.obj τ),
      testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc y)) ⟶ (f.lift m).domain x)
    (hd : ∀ m : ChainNode (ColourOperation.toFactorisation.obj τ),
      IsDiscToCurve (m.disc y) (𝟙 R) (b m ≫ nodeInclusion x (f.lift m)))
    (hsq : ∀ {m m' : ChainNode (ColourOperation.toFactorisation.obj τ)} (le : m ≤ m')
      (hn : m'.support.Nonempty),
      functionsTestHom X (ChainNode.discHom hy le) ≫ b m =
        b m' ≫ GlobalNode.restrictDomain x (f.lift_mono le hn)) :
    CrossChain.{u, w} (trivialGlobal (G := G) ρ x) (trivialColourAt τ y hy) where
  operation := f
  map := 𝟙 _
  points_eq i := (hxy i).trans
    ((congrArg (· ≫ x _) (PuncturedDiscData.testHom_id R)).trans (Category.id_comp _)).symm
  restriction m := ⟨b m, hd m, ChainPoint.Sanity.trivialMap (b m)⟩
  naturality {m m' : ChainNode (ColourOperation.toFactorisation.obj τ)} le hn :=
    ChainPoint.Sanity.trivialMap_square (G := G) (a := functionsTestHom X (ChainNode.discHom hy le))
      (b := b m) (c := b m') (d := GlobalNode.restrictDomain x (f.lift_mono le hn)) (hsq le hn)

/-- Trivial bundles on the discs of the colour. -/
abbrev trivialColour (n : ℕ) (h : Bool) (x : Fin (n + 1) → (testScheme R ⟶ X)) :
    ColourChain.{u, w} X G :=
  trivialColourAt (colourOperation n h) x fun _ _ hn => absurd trivial hn

/-- A base colour has no nodes. -/
theorem isEmpty_node_base (n : ℕ) (x : Fin (n + 1) → (testScheme R ⟶ X)) :
    IsEmpty (ChainNode (trivialColour.{u, w} (G := G) n false x).chain.operation) :=
  ⟨fun m => Bool.false_ne_true m.isHecke⟩

/-- The map to the colour that acts, at the same tuple. -/
def baseCross (n : ℕ) (x : Fin (n + 1) → (testScheme R ⟶ X)) :
    CrossChain.{u, w} (trivialGlobal (G := G) (actionOperation n false) x)
      (trivialColour n false x) :=
  trivialCross (colourPart n false) x x (fun _ _ hn => absurd trivial hn) (fun _ => rfl)
    (fun m => ((isEmpty_node_base (G := G) n x).false m).elim)
    (fun m => ((isEmpty_node_base (G := G) n x).false m).elim)
    fun {m} _ _ _ => ((isEmpty_node_base (G := G) n x).false m).elim

/-- The action of a colour of base kind is a map of chains, for every curve, group and tuple. -/
theorem nonempty_of_base {ρ : ModuleOperation.{w}} {τ : ColourOperation.{w}} (f : CrossMap ρ τ)
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X
      (FactorisationOperation.colour (ColourOperation.toFactorisation.obj τ))
      fun i => x (f.labelMap i))
    (h : (FactorisationOperation.colour (ColourOperation.toFactorisation.obj τ)).isHecke = false) :
    Nonempty (CrossChain.{u, w} (trivialGlobal (G := G) ρ x) (trivialColourAt τ _ hx)) := by
  have : IsEmpty (ChainNode (ColourOperation.toFactorisation.obj τ)) :=
    ⟨fun n => Bool.false_ne_true (h.symm.trans n.isHecke)⟩
  exact ⟨trivialCross f x _ hx (fun _ => rfl) isEmptyElim isEmptyElim fun {n} => isEmptyElim n⟩

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The points of the colour are those of the module: with the same algebra and the identity a
chain whose points differ is not restricted to. -/
theorem isEmpty_of_ne {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G}
    (h : ∀ (f : CrossMap A.operation B.operation) (φ : A.algebra ⟶ B.chain.algebra),
      ∃ i, B.chain.points (B.label i) ≠ testHom φ ≫ A.points (f.labelMap i)) :
    IsEmpty (CrossChain A B) :=
  ⟨fun c => (h c.operation c.map).elim fun i hi => hi (c.points_eq i)⟩

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- A bundle of the chain on discs is the inverse image of that of its node on the curve. -/
theorem isPullback_restriction {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G}
    (c : CrossChain A B) (n : ChainNode B.chain.operation) :
    IsPullback (c.restriction n).torsor.hom (B.chain.torsor n).proj
      (A.torsor (c.operation.lift (B.node n))).proj (c.restriction n).base :=
  (c.restriction n).torsor.isPullback

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- That map of bundles is taken along the inclusion of the punctured disc. -/
theorem base_isDiscToCurve {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G}
    (c : CrossChain A B) (n : ChainNode B.chain.operation) :
    ∃ i, IsDiscInclusion (n.disc B.chain.points).tuple i ∧
      (puncturedAt (n.disc B.chain.points).tuple (n.disc B.chain.points).puncturedLabels).toSpecΓ ≫
          ((c.restriction n).base ≫ graphsComplementι _).left =
        (puncturedAt (n.disc B.chain.points).tuple (n.disc B.chain.points).puncturedLabels).ι ≫
          i ≫ testMap (testHom c.map) :=
  (c.restriction n).isDiscToCurve

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The map from the disc at a node to the curve. -/
abbrev discToCurve {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G} (c : CrossChain A B)
    (n : ChainNode B.chain.operation) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc B.chain.points)) ⟶
      X ⊗ testScheme A.algebra :=
  (c.restriction n).base ≫ graphsComplementι _

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The punctured disc at a node. -/
abbrev discAt (B : ColourChain.{u, w} X G) (n : ChainNode B.chain.operation) :
    PuncturedDiscData X :=
  n.disc B.chain.points

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- On its punctured disc it is the inclusion of the disc. -/
theorem exists_discToCurve_left_eq {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G}
    (c : CrossChain A B) (n : ChainNode B.chain.operation) :
    ∃ i, IsDiscInclusion (discAt B n).tuple i ∧
      (puncturedAt (discAt B n).tuple (discAt B n).puncturedLabels).toSpecΓ ≫
          (discToCurve c n).left =
        (puncturedAt (discAt B n).tuple (discAt B n).puncturedLabels).ι ≫ i ≫
          testMap (testHom c.map) :=
  base_isDiscToCurve c n

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The disc at a node without punctures passes through every point of the node. -/
theorem exists_discToCurve_eq {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G}
    (c : CrossChain A B) {n : ChainNode B.chain.operation} (hn : n.punctured = ∅)
    {l : FactorisationOperation.Label B.chain.operation} (hl : l ∈ n.support)
    (z : (testScheme B.chain.algebra).left) :
    ∃ y, (discToCurve c n).left y = (lift (B.chain.points l) (testHom c.map)).left z := by
  refine exists_eq_graph (c.restriction n).isDiscToCurve ?_ ((ChainNode.mem_pointsAt _).2
    ⟨l, hl, rfl⟩) z
  refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨j, hj, -⟩ := (ChainNode.mem_pointsAt _).1 hq
  rw [hn] at hj
  exact hj

/-- Coinciding points are allowed: some map takes a diagonal to two labels with one point. -/
theorem exists_diagonal (p : testScheme R ⟶ X) :
    ∃ (B : ColourChain.{u, w} X G) (i j : FactorisationOperation.Label B.chain.operation),
      i ≠ j ∧ B.chain.points i = B.chain.points j ∧
        Nonempty (CrossChain (trivialGlobal (G := G) (actionOperation 1 false) fun _ => p) B) :=
  ⟨trivialColour 1 false fun _ => p, (0 : Fin 2), (1 : Fin 2),
    (fun e : (0 : Fin 2) = 1 => nomatch congrArg Fin.val e), rfl, ⟨baseCross 1 fun _ => p⟩⟩

/-- No map takes the point of the module to another rational point of the colour. -/
theorem isEmpty_otherPoint {K : Type u} [Field K] {G : Over (Spec (CommRingCat.of K))} [GrpObj G]
    [Flat G.hom] [LocallyOfFinitePresentation G.hom] :
    IsEmpty (CrossChain.{u, w}
      (trivialGlobal (G := G) (actionOperation 0 false) fun _ =>
        (testHom (CommAlgCat.ofHom (AlgHom.fst K K K)) : _ ⟶ twoPoints K))
      (trivialColour 0 false fun _ =>
        (testHom (CommAlgCat.ofHom (AlgHom.snd K K K)) : _ ⟶ twoPoints K))) := by
  refine ⟨fun f => ?_⟩
  let ψ : CommAlgCat.of K K ⟶ CommAlgCat.of K K := f.map
  have h : testHom (CommAlgCat.ofHom (AlgHom.snd K K K)) =
      testHom (CommAlgCat.ofHom (AlgHom.fst K K K) ≫ ψ) :=
    (f.points_eq (0 : Fin 1)).trans (PuncturedDiscData.testHom_comp _ ψ).symm
  have e := congrArg (fun t => t.left) h
  replace e := congrArg (fun φ : K × K →+* K => φ ((1 : K), (0 : K)))
    (congrArg CommRingCat.Hom.hom (Spec.map_injective e))
  exact zero_ne_one (e.trans (map_one ψ.hom))

/-- A map over the inclusion of an unpunctured disc passes through every point of the tuple. -/
theorem exists_eq_point {D : PuncturedDiscData X} {φ : R ⟶ D.algebra}
    {g : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ X ⊗ testScheme R}
    (hg : IsDiscToCurve D φ g) (hp : D.punctured = ∅) {q : testScheme D.algebra ⟶ X}
    (hq : q ∈ D.points) (z : (testScheme D.algebra).left) :
    ∃ y, (g ≫ fst X (testScheme R)).left y = q.left z :=
  (exists_eq_graph hg hp hq z).imp fun _ h => (congrArg (fst X (testScheme R)).left h).trans
    (congrArg (fun f => f.left z) (lift_fst q (testHom φ)))

/-- At a Hecke node without punctures around the first point the disc does not go to the other
point. -/
theorem base_not_other {K : Type u} [Field K] {G : Over (Spec (CommRingCat.of K))} [GrpObj G]
    [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    (f : CrossChain.{u, w}
      (trivialGlobal (G := G) (actionOperation 0 true) fun _ =>
        (testHom (CommAlgCat.ofHom (AlgHom.fst K K K)) : _ ⟶ twoPoints K))
      (trivialColour 0 true fun _ =>
        (testHom (CommAlgCat.ofHom (AlgHom.fst K K K)) : _ ⟶ twoPoints K)))
    (m : ChainNode (trivialColour.{u, w} (G := G) 0 true fun _ =>
        (testHom (CommAlgCat.ofHom (AlgHom.fst K K K)) : _ ⟶ twoPoints K)).chain.operation)
    (hs : m.support.Nonempty) (hp : m.punctured = ∅) :
    ¬ ∃ str, ((f.restriction m).base ≫ graphsComplementι _) ≫ CartesianMonoidalCategory.fst _ _ =
      str ≫ testHom (CommAlgCat.ofHom (AlgHom.snd K K K)) := by
  rintro ⟨str, h⟩
  obtain ⟨l, hl⟩ := hs
  let z : (testScheme (CommAlgCat.of K K)).left := (⊥ : PrimeSpectrum K)
  have hp' : ChainNode.pointsAt (R := CommAlgCat.of K K)
      (fun _ => (testHom (CommAlgCat.ofHom (AlgHom.fst K K K)) : _ ⟶ twoPoints K))
        m.punctured = ∅ :=
    Finset.eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨j, hj, -⟩ := (ChainNode.mem_pointsAt _).1 hq
      rw [hp] at hj
      exact hj
  obtain ⟨y, hy⟩ := exists_eq_point (f.restriction m).isDiscToCurve hp'
    ((ChainNode.mem_pointsAt _).2 ⟨l, hl, rfl⟩) z
  have h₀ := congrArg (fun ψ => ψ y) (congrArg (fun ψ => ψ.left) h)
  have key : (testHom (CommAlgCat.ofHom (AlgHom.snd K K K))).left z =
      (testHom (CommAlgCat.ofHom (AlgHom.fst K K K))).left z :=
    (congrArg (testHom (CommAlgCat.ofHom (AlgHom.snd K K K))).left
      (Subsingleton.elim (α := PrimeSpectrum K) _ _)).trans (h₀.symm.trans hy)
  have hm : ((1 : K), (0 : K)) ∈ ((testHom (CommAlgCat.ofHom (AlgHom.snd K K K))).left z :
      PrimeSpectrum (K × K)).asIdeal := (Ideal.zero_mem _ : (0 : K) ∈ (⊥ : PrimeSpectrum K).asIdeal)
  rw [key] at hm
  exact one_ne_zero (α := K) hm

/-- The first of the two points, with the trivial bundles of a Hecke action there. -/
abbrev firstGlobal (K : Type u) [Field K] (G : Over (Spec (CommRingCat.of K))) [GrpObj G]
    [Flat G.hom] [LocallyOfFinitePresentation G.hom] : GlobalChain.{u, w} (twoPoints K) G :=
  trivialGlobal (actionOperation 0 true) fun _ => testHom (CommAlgCat.ofHom (AlgHom.fst K K K))

/-- The trivial bundles on the disc around the first of the two points. -/
abbrev firstColour (K : Type u) [Field K] (G : Over (Spec (CommRingCat.of K))) [GrpObj G]
    [Flat G.hom] [LocallyOfFinitePresentation G.hom] : ColourChain.{u, w} (twoPoints K) G :=
  trivialColour 0 true fun _ => testHom (CommAlgCat.ofHom (AlgHom.fst K K K))

/-- The disc around the first point does not lie over the second one. -/
theorem discToCurve_ne_second {K : Type u} [Field K] {G : Over (Spec (CommRingCat.of K))} [GrpObj G]
    [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    (f : CrossChain (firstGlobal.{u, w} K G) (firstColour K G))
    {m : ChainNode (firstColour.{u, w} K G).chain.operation} (hs : m.support.Nonempty)
    (hp : m.punctured = ∅) : ¬ ∃ str, discToCurve f m ≫ CartesianMonoidalCategory.fst _ _ =
      str ≫ testHom (CommAlgCat.ofHom (AlgHom.snd K K K)) :=
  base_not_other f m hs hp

/-! ## A Hecke colour over the rational point -/

/-- A point in place of the curve. -/
abbrev point : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))

instance isProper_point : IsProper point.hom :=
  inferInstanceAs (IsProper (𝟙 (Spec (CommRingCat.of ℚ))))

/-- The rational point as a test scheme. -/
abbrev rationalTest : CommAlgCat.{0} ℚ :=
  CommAlgCat.of ℚ ℚ

/-- The only point over it. -/
abbrev theTuple (m : ℕ) : Fin m → (testScheme rationalTest ⟶ point) :=
  fun _ => Over.homMk (testScheme rationalTest).hom (Category.comp_id _)

/-- All maps of schemes to the point times the rational point agree. -/
theorem hom_point_unique {Z : Scheme.{0}} (f g : Z ⟶ (point ⊗ testScheme rationalTest).left) :
    f = g := by
  have : ∀ f g : Z ⟶ Spec (CommRingCat.of ℚ), f = g := fun f g =>
    (ΓSpec.adjunction.homEquiv Z (op (CommRingCat.of ℚ))).symm.injective
      (Quiver.Hom.unop_inj (CommRingCat.hom_ext (Subsingleton.elim _ _)))
  exact pullback.hom_ext (this _ _) (this _ _)

/-- All maps to a part of the point times the rational point agree. -/
theorem hom_complement_unique {Z : Over (Spec (CommRingCat.of ℚ))} {ι : Type} [Fintype ι]
    {x : ι → (testScheme rationalTest ⟶ point)} (f g : Z ⟶ graphsComplement x) : f = g :=
  graphsComplement.hom_ext (Over.OverMorphism.ext (hom_point_unique _ _))

/-- Of the punctured disc of the rational point nothing is left. -/
theorem puncturedAt_eq_bot (D : PuncturedDiscData point) (hD : D.algebra = rationalTest)
    (hp : D.punctured.Nonempty) : puncturedAt D.tuple D.puncturedLabels = ⊥ := by
  obtain ⟨R, P, Q, hQP⟩ := D
  dsimp only at hD
  subst hD
  have h : ∀ S : Finset (testScheme rationalTest ⟶ point), S.Nonempty →
      S = {Over.homMk (testScheme rationalTest).hom (Category.comp_id _)} := fun S hS =>
    Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hS, fun x _ =>
      Over.OverMorphism.ext ((Category.comp_id _).symm.trans (Over.w x))⟩
  obtain rfl := h Q hp
  obtain rfl := h P (hp.mono hQP)
  exact PuncturedDiscData.Sanity.rationalPoint_empty

/-- The functions on a punctured disc at the rational point map to the curve away from some
points, if there are none of these unless something is punctured. -/
theorem nonempty_base (D : PuncturedDiscData point) (hD : D.algebra = rationalTest) {ι : Type}
    [Fintype ι] (x : ι → (testScheme rationalTest ⟶ point))
    (h : Nonempty ι → D.punctured.Nonempty) :
    Nonempty (testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ graphsComplement x) := by
  generalize hF : PuncturedDiscData.functionsFunctor.obj D = F
  let g : testScheme F ⟶ point ⊗ testScheme rationalTest :=
    CartesianMonoidalCategory.lift (Over.homMk (testScheme F).hom (Category.comp_id _))
      (testHom (CommAlgCat.ofHom (Algebra.ofId ℚ F)))
  refine ⟨Over.homMk (IsOpenImmersion.lift (graphsComplementι x).left g.left ?_) ?_⟩
  · rintro _ ⟨y, rfl⟩
    refine (Set.ext_iff.mp (Scheme.Opens.range_ι (graphsComplementOpens x)) _).mpr ?_
    refine (mem_graphsComplementOpens x _).2 fun i _ => ?_
    have e := puncturedAt_eq_bot D hD (h ⟨i⟩)
    have : Subsingleton F := by
      subst hF
      change Subsingleton Γ(Spec (discRing _), puncturedAt _ _)
      rw [e]
      infer_instance
    exact (PrimeSpectrum.isEmpty_iff_subsingleton.2 this).false y
  · exact (IsOpenImmersion.lift_fac_assoc _ _ _ (point ⊗ testScheme rationalTest).hom).trans
      (Over.w g)

/-- The Hecke colour that acts has its chains on the disc: the trivial one maps to it. -/
theorem nonempty_hecke {G : Over (Spec (CommRingCat.of ℚ))} [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] :
    Nonempty (CrossChain.{0, w} (trivialGlobal (G := G) (actionOperation 0 true) (theTuple 1))
      (trivialColour 0 true (theTuple 1))) := by
  let B := trivialColour.{0, w} (G := G) 0 true (theTuple 1)
  let A := trivialGlobal.{0, w} (G := G) (actionOperation 0 true) (theTuple 1)
  have hb : ∀ m : ChainNode B.chain.operation, Nonempty
      (testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc B.chain.points)) ⟶
        ((colourPart 0 true).lift (B.node m)).domain A.points) := fun m =>
    nonempty_base (m.disc B.chain.points) rfl _ fun ⟨p, hp⟩ => by
      obtain ⟨_, ⟨i, hi, rfl⟩, -⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
      exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨i, hi, rfl⟩⟩
  let b := fun m => (hb m).some
  exact ⟨trivialCross (colourPart 0 true) (theTuple 1) (theTuple 1)
    (fun _ _ hn => absurd trivial hn) (fun _ => rfl) b
    (fun m => ⟨discToTest _ ≫ inv (pullback.snd (𝟙 _) _), fun _ => hom_point_unique _ _,
      hom_point_unique _ _⟩)
    fun _ _ => hom_complement_unique _ _⟩

/-! ## Composition -/

section Composites

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A A' A'' : GlobalChain.{u, w} X G}
  {B B' B'' : ColourChain.{u, w} X G}

/-- The identity of the chain on the curve changes nothing. -/
theorem precomp_id (f : CrossChain A B) : f.precomp (𝟙 A) = f :=
  CrossChain.precomp_id f

/-- Maps of chains on the curve may be composed first. -/
theorem precomp_comp (g' : A'' ⟶ A') (g : A' ⟶ A) (f : CrossChain A B) :
    f.precomp (g' ≫ g) = (f.precomp g).precomp g' :=
  CrossChain.precomp_comp g' g f

/-- The identity of the chain on discs changes nothing. -/
theorem postcomp_id (f : CrossChain A B) : f.postcomp (𝟙 B) = f :=
  CrossChain.postcomp_id f

/-- Maps of chains on discs may be composed first. -/
theorem postcomp_comp (f : CrossChain A B) (h : B ⟶ B') (h' : B' ⟶ B'') :
    f.postcomp (h ≫ h') = (f.postcomp h).postcomp h' :=
  CrossChain.postcomp_comp f h h'

/-- Maps on the curve and on discs may be applied in either order. -/
theorem precomp_postcomp (g : A' ⟶ A) (f : CrossChain A B) (h : B ⟶ B') :
    (f.precomp g).postcomp h = (f.postcomp h).precomp g :=
  CrossChain.postcomp_precomp g f h

end Composites

/-! ## The category of chains on discs -/

section Category

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {B C D : ColourChain.{u, w} X G}

/-- The map of chains is the one over the map of operations. -/
theorem chain_operation (h : B ⟶ C) : ChainPoint.Hom.operation (ColourChain.Hom.chain h) =
    eqToHom B.operation_eq ≫ ColourOperation.toFactorisation.map (ColourChain.Hom.operation h) ≫
      eqToHom C.operation_eq.symm := by
  rw [← ColourChain.Hom.operation_eq h]
  simp

/-- A chain on discs has an image along every map to a part and every map of algebras. -/
theorem exists_colourImage (B : ColourChain.{u, w} X G) {τ : ColourOperation.{w}}
    (o : B.operation ⟶ τ) {S : CommAlgCat.{u} k} (φ : B.chain.algebra ⟶ S) :
    ∃ (C : ColourChain.{u, w} X G) (h : ColourChain.Hom B C) (e : C.operation = τ)
      (e' : C.chain.algebra = S), h.operation ≫ eqToHom e = o ∧
        ChainPoint.Hom.map h.chain ≫ eqToHom e' = φ := by
  let c := eqToHom B.operation_eq ≫ ColourOperation.toFactorisation.map o
  exact ⟨⟨τ, LanglandsSpectral.ChainPoint.push B.chain c φ, rfl⟩,
    ⟨o, LanglandsSpectral.ChainPoint.toPush B.chain c φ, by
      change eqToHom _ ≫ c ≫ eqToHom rfl = _
      simp [c]⟩, rfl, rfl, Category.comp_id _, Category.comp_id _⟩

/-- Every map of algebras is that of a morphism to an image, and maps from chains on the curve go on
along it. -/
theorem exists_image_postcomp (B : ColourChain.{u, w} X G) {τ : ColourOperation.{w}}
    (o : B.operation ⟶ τ) {S : CommAlgCat.{u} k} (φ : B.chain.algebra ⟶ S) :
    ∃ (C : ColourChain.{u, w} X G) (h : ColourChain.Hom B C) (e : C.operation = τ)
      (e' : C.chain.algebra = S), (h.operation ≫ eqToHom e = o ∧
        ChainPoint.Hom.map h.chain ≫ eqToHom e' = φ) ∧
          ∀ {A : GlobalChain.{u, w} X G} (f : CrossChain A B),
            (f.postcomp h).map ≫ eqToHom e' = f.map ≫ φ := by
  obtain ⟨C, h, e, e', ho, hφ⟩ := exists_colourImage B o φ
  exact ⟨C, h, e, e', ⟨ho, hφ⟩, fun f => (Category.assoc _ _ _).trans (congrArg (f.map ≫ ·) hφ)⟩

/-- The image is unique: a morphism factors in one way through any other whose maps of operations
and algebras it extends. -/
theorem existsUnique_colourFactor (h : B ⟶ C) (l : B ⟶ D) (o : C.operation ⟶ D.operation)
    (ψ : C.chain.algebra ⟶ D.chain.algebra)
    (ho : ColourChain.Hom.operation h ≫ o = ColourChain.Hom.operation l)
    (hψ : ChainPoint.Hom.map (ColourChain.Hom.chain h) ≫ ψ =
      ChainPoint.Hom.map (ColourChain.Hom.chain l)) :
    ∃! m : C ⟶ D, ColourChain.Hom.operation m = o ∧
      ChainPoint.Hom.map (ColourChain.Hom.chain m) = ψ ∧ h ≫ m = l := by
  let c : C.chain.operation ⟶ D.chain.operation := eqToHom C.operation_eq ≫
    ColourOperation.toFactorisation.map o ≫ eqToHom D.operation_eq.symm
  have hc : ChainPoint.Hom.operation (ColourChain.Hom.chain h) ≫ c =
      ChainPoint.Hom.operation (ColourChain.Hom.chain l) := by
    rw [chain_operation, chain_operation, ← ho]
    simp [c]
  obtain ⟨m, ⟨h₁, h₂, h₃⟩, hu⟩ := LanglandsSpectral.ChainPoint.existsUnique_factor
    (ColourChain.Hom.chain h) (ColourChain.Hom.chain l) c ψ hc hψ
  refine ⟨⟨o, m, by rw [h₁]; simp [c]⟩, ⟨rfl, h₂, ColourChain.Hom.ext' ho h₃⟩, ?_⟩
  rintro ⟨o', m', e⟩ ⟨g₁, g₂, g₃⟩
  dsimp only at g₁
  subst g₁
  exact ColourChain.Hom.ext' rfl (hu m' ⟨chain_operation ⟨_, m', e⟩, g₂,
    congrArg ColourChain.Hom.chain g₃⟩)

/-- Over one operation and one algebra the chains on discs form a groupoid. -/
theorem isIso_colourHom (h : B ⟶ C) (h₁ : IsIso (ColourChain.Hom.operation h))
    (h₂ : IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain h))) : IsIso h := by
  obtain ⟨m, ⟨ho, hm, hhm⟩, -⟩ := existsUnique_colourFactor h (𝟙 B)
    (inv (ColourChain.Hom.operation h)) (inv (ChainPoint.Hom.map (ColourChain.Hom.chain h)))
    (IsIso.hom_inv_id _) (IsIso.hom_inv_id _)
  obtain ⟨m', ⟨-, -, hm'⟩, -⟩ := existsUnique_colourFactor m (𝟙 C) (ColourChain.Hom.operation h)
    (ChainPoint.Hom.map (ColourChain.Hom.chain h))
    ((congrArg (· ≫ ColourChain.Hom.operation h) ho).trans (IsIso.inv_hom_id _))
    ((congrArg (· ≫ ChainPoint.Hom.map (ColourChain.Hom.chain h)) hm).trans (IsIso.inv_hom_id _))
  have e : h = m' := by
    calc h = h ≫ m ≫ m' := by rw [hm', Category.comp_id]
    _ = m' := by rw [← Category.assoc, hhm, Category.id_comp]
  exact ⟨m, hhm, e ▸ hm'⟩

/-- The colour with two labels in separate clusters. -/
def apartColour : ColourOperation.{w} :=
  ⟨colourObj ⟨1, ⊥, true⟩, colourObj ⟨1, ⊥, true⟩, 𝟙 _, (0 : Fin 1)⟩

/-- There is no chain over two clusters at one point. -/
theorem not_exists_apartColour {R : CommAlgCat.{u} k} [Nontrivial R] (q : testScheme R ⟶ X) :
    ¬ ∃ (B : ColourChain.{u, w} X G) (e : B.chain.algebra = R), B.operation = apartColour ∧
      ∀ i, B.chain.points i = testHom (eqToHom e.symm) ≫ q := by
  rintro ⟨⟨τ, c, h⟩, rfl, e, hq⟩
  dsimp only at e hq
  subst e
  have : ∀ {ρ : FactorisationOperation.{w}} (_ : c.operation = ρ),
      (∃ i j, ¬ (FactorisationOperation.colour ρ).cluster i j) → False := by
    rintro _ rfl ⟨i, j, hij⟩
    exact ChainPoint.Sanity.points_ne_of_not_cluster c hij ((hq i).trans (hq j).symm)
  exact this h ⟨(0 : Fin 2), (1 : Fin 2), fun e => zero_ne_one (α := Fin 2) e⟩

end Category

/-! ## One modification by a loop -/

section Loops

open scoped MonObj

open SatakeTheory (Loop Arc arcLoop)

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {R S : CommAlgCat.{u} k} {x : testScheme R ⟶ X}

/-- One modification on the disc of a colour with one label: the trivial bundle, glued to itself
off the point by a loop. -/
abbrev loopColour (g : Loop.{u, w} (G := G) x) : ColourChain.{u, w} X G :=
  ⟨colourOperation 0 true, SatakeTheory.loopPoint x g, rfl⟩

/-- Elements over the disc that take one loop to another give a morphism over the identities. -/
def loopHom {g g' : Loop.{u, w} (G := G) x} {b₀ b₁ : Arc.{u, w} (G := G) x}
    (hb : arcLoop b₀ * g' = g * arcLoop b₁) : loopColour g ⟶ loopColour g' :=
  ⟨𝟙 _, SatakeTheory.cosetHom hb, SatakeTheory.eq_id_oneStep _⟩

variable {g g' g'' : Loop.{u, w} (G := G) x}

/-- **Every morphism over the identities is given by one pair of elements.** -/
theorem existsUnique_loopHom (f : ColourChain.Hom (loopColour g) (loopColour g'))
    (ho : f.operation = 𝟙 _) (hm : ChainPoint.Hom.map f.chain = 𝟙 R) :
    ∃! b : Arc.{u, w} (G := G) x × Arc.{u, w} (G := G) x,
      ∃ hb : arcLoop b.1 * g' = g * arcLoop b.2, f = loopHom hb := by
  obtain ⟨o, c, e⟩ := f
  obtain ⟨b₀, b₁, hb, hc⟩ := SatakeTheory.exists_eq_cosetHom c (SatakeTheory.eq_id_oneStep _) hm
  refine ⟨(b₀, b₁), ⟨hb, ColourChain.Hom.ext' ho hc⟩, ?_⟩
  rintro ⟨c₀, c₁⟩ ⟨hb', h⟩
  obtain ⟨h₀, h₁⟩ := SatakeTheory.cosetHom_injective hb' hb
    ((congrArg ColourChain.Hom.chain h).symm.trans hc)
  exact Prod.ext h₀ h₁

/-- In composites the elements multiply. -/
theorem loopHom_comp {b₀ b₁ c₀ c₁ : Arc.{u, w} (G := G) x}
    (hb : arcLoop b₀ * g' = g * arcLoop b₁) (hc : arcLoop c₀ * g'' = g' * arcLoop c₁)
    (hbc : arcLoop (b₀ * c₀) * g'' = g * arcLoop (b₁ * c₁)) :
    CategoryStruct.comp (obj := ColourChain.{u, w} X G) (loopHom hb) (loopHom hc) =
      loopHom hbc := by
  have h : ∀ {B C D : ColourChain.{u, w} X G} (f : B ⟶ C) (f' : C ⟶ D),
      ColourChain.Hom.operation (f ≫ f') =
        ColourChain.Hom.operation f ≫ ColourChain.Hom.operation f' := fun _ _ => rfl
  refine ColourChain.Hom.ext' ?_ (SatakeTheory.cosetHom_comp hb hc hbc)
  rw [h]
  exact Category.id_comp (𝟙 (colourOperation.{w} 0 true))

/-- The unit loop gives trivial bundles with their restrictions. -/
theorem loopColour_one :
    loopColour (1 : Loop.{u, w} (G := G) x) = trivialColour 0 true fun _ => x := by
  have key : ∀ {τ : ColourOperation.{w}} {c c' : ChainPoint.{u, w} X G} (_ : c = c')
      (h : c.operation = ColourOperation.toFactorisation.obj τ)
      (h' : c'.operation = ColourOperation.toFactorisation.obj τ),
      (⟨τ, c, h⟩ : ColourChain.{u, w} X G) = ⟨τ, c', h'⟩ := by
    rintro _ _ _ rfl _ _
    rfl
  exact key SatakeTheory.loopPoint_one _ _

/-- **A modification that is not trivial**: at a point of the projective line the trivial bundle of
the multiplicative group has a modification without a morphism to the unmodified one. -/
theorem exists_isEmpty_colourHom (k : Type u) [Field k] [IsAlgClosed k] :
    ∃ (x : testScheme (CommAlgCat.of k k) ⟶ projectiveLine k)
      (g : Loop.{u, w} (G := (GroupScheme.multiplicativeGroupOver k).X) x),
      IsEmpty (ColourChain.Hom (loopColour g) (trivialColour 0 true fun _ => x)) := by
  obtain ⟨x, g, hg⟩ := SatakeTheory.exists_chain_not_trivial.{u, w} k
  refine ⟨x, g, ?_⟩
  rw [← loopColour_one]
  exact ⟨fun f => hg ⟨f.chain, SatakeTheory.eq_id_oneStep _,
    CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k) _ _)⟩⟩

/-- Trivial bundles on the curve restrict to a modification by a loop only when the loop extends
over the disc. -/
theorem exists_eq_arcLoop_of_cross {ρ : ModuleOperation.{w}}
    {y : Fin ρ.tgt.size → (testScheme S ⟶ X)}
    (c : CrossChain (trivialGlobal (G := G) ρ y) (loopColour g)) :
    ∃ b : Arc.{u, w} (G := G) x, g = arcLoop b := by
  have ht : ∀ n : ChainNode SatakeTheory.oneStep.{w},
      ∃ a : testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => x)) ⟶ G,
        HEq (c.restriction n).torsor (SatakeTheory.translateMap (c.restriction n).base a) := fun n =>
    SatakeTheory.exists_heq_translateMap rfl rfl _
  choose a ha using ht
  refine SatakeTheory.exists_eq_arcLoop g a fun {n n'} h hn => ?_
  have e := SatakeTheory.mul_eq_of_square (c.naturality h hn) rfl rfl rfl rfl
    (b := SatakeTheory.transition g n n') (b' := 1) HEq.rfl (ha n) (ha n')
      (heq_of_eq (SatakeTheory.translateMap_one _).symm)
  exact e.trans ((congrArg (· * a n') (MonObj.comp_one _)).trans (one_mul _))

/-- Exchanging the two labels of a colour is a morphism over the identity of the algebra exactly
to the chain at the exchanged points. -/
theorem exists_exchange_iff (h : Bool) (x y : Fin 2 → (testScheme R ⟶ X)) :
    (∃ f : ColourChain.Hom (trivialColour.{u, w} (G := G) 1 h x) (trivialColour 1 h y),
      f.operation = exchangeHom h ∧ ChainPoint.Hom.map f.chain = 𝟙 R) ↔
        ∀ i, y i = x (Fin.rev i) := by
  constructor
  · rintro ⟨⟨o, c, e⟩, rfl, hm⟩ i
    have hl : FactorisationOperation.labelMap (ColourOperation.toFactorisation.map (exchangeHom h))
        i = FactorisationOperation.labelMap (ChainPoint.Hom.operation c) i :=
      ColourChain.label_map (B := trivialColour.{u, w} (G := G) 1 h x)
        (C := trivialColour 1 h y) ⟨exchangeHom h, c, e⟩ i
    refine (ChainPoint.Hom.points_eq c i).trans ((congrArg₂ (fun φ j => testHom φ ≫ x j) hm
      hl.symm).trans ?_)
    exact (congrArg (· ≫ _) (PuncturedDiscData.testHom_id R)).trans (Category.id_comp _)
  · intro hy
    obtain rfl : y = fun i => x (Fin.rev i) := funext hy
    exact ⟨⟨exchangeHom h, ChainPoint.Sanity.trivialHom
      (ColourOperation.toFactorisation.map (exchangeHom h)) x (fun _ _ hn => absurd trivial hn)
        fun _ _ hn => absurd trivial hn, (Category.id_comp _).trans (Category.comp_id _)⟩, rfl, rfl⟩

end Loops

/-! ## On a smooth projective curve -/

section Curve

open scoped MonObj

open SatakeTheory (Loop Arc arcLoop)

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {R : CommAlgCat.{u} k}

/-- A chain on the curve restricts to the discs of every colour that acts, over every algebra. -/
theorem exists_restriction (A : GlobalChain.{u, w} X G) {τ : ColourOperation.{w}}
    (o : CrossMap A.operation τ) (φ : A.algebra ⟶ R) :
    ∃ (B : ColourChain.{u, w} X G) (f : CrossChain A B) (e : B.operation = τ)
      (e' : B.chain.algebra = R), f.operation.postcomp (eqToHom e) = o ∧ f.map ≫ eqToHom e' = φ :=
  ⟨_, LanglandsSpectral.CrossChain.toRestrict A o φ, rfl, rfl,
    Category.comp_id (obj := Operation HeckeActionOperad.toFinPtd.{w}) o, Category.comp_id φ⟩

/-- **A map of chains on the curve induces one map of their restrictions to discs** over each map of
parts and of algebras that extends its own. -/
theorem existsUnique_induced {A A' : GlobalChain.{u, w} X G} {B B' : ColourChain.{u, w} X G}
    (g : A' ⟶ A) (f : CrossChain A B) (f' : CrossChain A' B') (o : B'.operation ⟶ B.operation)
    (ψ : B'.chain.algebra ⟶ B.chain.algebra)
    (ho : f'.operation.postcomp o = f.operation.precomp (GlobalChain.Hom.operation g))
    (hψ : f'.map ≫ ψ = GlobalChain.Hom.map g ≫ f.map) :
    ∃! h : B' ⟶ B, ColourChain.Hom.operation h = o ∧
      ChainPoint.Hom.map (ColourChain.Hom.chain h) = ψ ∧ f'.postcomp h = f.precomp g :=
  LanglandsSpectral.CrossChain.existsUnique_factor o f' (f.precomp g) ψ ho hψ

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- Trivial bundles restrict to trivial bundles on the discs of every colour that acts. -/
theorem nonempty_trivial {ρ : ModuleOperation.{w}} {τ : ColourOperation.{w}} (f : CrossMap ρ τ)
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (FactorisationOperation.colour
      (ColourOperation.toFactorisation.obj τ)) fun i => x (f.labelMap i)) :
    Nonempty (CrossChain.{u, w} (trivialGlobal (G := G) ρ x) (trivialColourAt τ _ hx)) := by
  obtain ⟨b, hb, hsq⟩ := exists_discInclusions f x _ hx fun _ => rfl
  exact ⟨trivialCross f x _ hx (fun _ => rfl) b hb hsq⟩

/-- **Trivial bundles on the curve restrict to a modification by a loop exactly when the loop
extends over the disc.** -/
theorem nonempty_cross_iff {x : testScheme R ⟶ X} (g : Loop.{u, w} (G := G) x) :
    Nonempty (CrossChain (trivialGlobal (G := G) (actionOperation 0 true) fun _ => x)
      (loopColour g)) ↔ ∃ b : Arc.{u, w} (G := G) x, g = arcLoop b := by
  refine ⟨fun ⟨c⟩ => exists_eq_arcLoop_of_cross c, ?_⟩
  rintro ⟨b, rfl⟩
  obtain ⟨c⟩ := nonempty_trivial.{u, w} (G := G) (colourPart 0 true) (fun _ => x)
    fun _ _ hn => absurd trivial hn
  have c' : CrossChain (trivialGlobal (G := G) (actionOperation.{w} 0 true) fun _ => x)
    (loopColour (1 : Loop.{u, w} (G := G) x)) := loopColour_one.{u, w} (G := G) (x := x) ▸ c
  exact ⟨c'.postcomp (loopHom (b₀ := 1) (b₁ := b) (congrArg (· * _) (MonObj.comp_one _)))⟩

end Curve

/-! ## The map of Hecke stacks -/

section Hecke

open FactorisationOperation (heckeInputs)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A : GlobalChain.{u, u + 1} X (hopfGroup k H)} {B : ColourChain.{u, u + 1} X (hopfGroup k H)}
  {a : Fin B.chain.operation.src.index.card}

/-- A Hecke colour with one cluster makes one modification. -/
theorem heckeInputs_colourOperation (n : ℕ) :
    heckeInputs (ColourOperation.toFactorisation.obj (colourOperation.{w} n true)) =
      {(0 : Fin 1)} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨⟨rfl, rfl⟩, fun a _ => Subsingleton.elim (α := Fin 1) a 0⟩

/-- **The map from the Hecke stack to the local Hecke stack**: when a chain on discs makes one
modification, the maps to it from a chain on the curve are, over each map of operations, the
morphisms from the restriction to the disc of the modification on the curve. -/
theorem bijective_toHecke (h : heckeInputs B.chain.operation = {a})
    (o : CrossMap A.operation B.operation) :
    Function.Bijective (CrossRuns.toHecke h o) :=
  CrossRuns.bijective_toHecke h o

end Hecke

end LanglandsStatement.CrossChainSanity

end
