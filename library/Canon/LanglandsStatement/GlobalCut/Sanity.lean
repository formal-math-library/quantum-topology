import Canon.LanglandsStatement.GlobalChain.Sanity
import Canon.LanglandsStatement.GlobalCut
import Canon.LanglandsStatement.GlobalCut.Witnesses.BundlePoints
import Canon.Lemmas.LanglandsStatement.GlobalChain.TwoBundles
import Canon.Lemmas.LanglandsStatement.GlobalCutFixtures
import Canon.Lemmas.FurtherNotions.GlobalCut.Count

/-!
# Tests of the cuts of a chain

The identity of the module has one cut, a Hecke step two and two steps three, while base colours
add none; a node with a puncture is no cut; the bundle at a cut is that of its node, that of the
chain of a bundle is that bundle, and a modification can change it.  Identities and composites of
chains give those of the bundles at cuts, by the only map that restricts to that of the chains.
These maps determine a morphism of chains.  For the identity of the module without labels every map
of the bundles on the curve is that of one morphism, so its chains are the points of the stack of
bundles; those by which one Hecke colour acts are the points of the Hecke stack, with the two
bundles of a point at the two cuts.
-/

noncomputable section

namespace LanglandsStatement.GlobalCut.Sanity

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands GlobalCutFixtures
open GlobalNode.Sanity (heckeOp iteratedOp baseOp thenOp secondPart)
open GlobalChain.Sanity (domainι)
open FurtherNotions.GlobalCut (atCut)

/-- The identity of the module without labels has exactly one cut. -/
theorem existsUnique_cut_still : ∃! c : GlobalCut still.{w}, c.1.inputs = ∅ :=
  ⟨⟨before still, rfl⟩, rfl, fun c _ => Subtype.ext (node_still c.1)⟩

/-- One acting colour has two cuts, before and after it. -/
theorem cuts_oneStep :
    ∃ c c' : GlobalCut oneStep.{w}, c.1 = before oneStep ∧ c'.1 = after oneStep ∧ c ≠ c' :=
  ⟨⟨before oneStep, rfl⟩, ⟨after oneStep, rfl⟩, rfl, rfl,
    fun h => before_ne_after (congrArg Subtype.val h)⟩

/-- The bundle with the point taken out is not that of a cut. -/
theorem punctured_not_cut (c : GlobalCut oneStep.{w}) : c.1.punctured ≠ Set.univ := fun h => by
  have h0 : (0 : Fin 1) ∈ c.1.punctured := h ▸ Set.mem_univ _
  rw [c.2] at h0
  exact h0

/-- Cuts with the same colours are equal. -/
theorem eq_of_inputs {ρ : ModuleOperation.{w}} {c c' : GlobalCut ρ}
    (h : c.1.inputs = c'.1.inputs) : c = c' :=
  Subtype.ext (GlobalNode.ext h (c.2.trans c'.2.symm))

/-- Of two cuts one has the colours of the other. -/
theorem inputs_subset_total {ρ : ModuleOperation.{w}} (c c' : GlobalCut ρ) :
    c.1.inputs ⊆ c'.1.inputs ∨ c'.1.inputs ⊆ c.1.inputs :=
  FurtherNotions.GlobalCut.inputs_subset_total c c'

/-- There is one more cut than colours that act. -/
theorem card_cuts (ρ : ModuleOperation.{w}) :
    Nat.card (GlobalCut ρ) = (ModuleOperation.actingInputs ρ).ncard + 1 :=
  FurtherNotions.GlobalCut.card_globalCut ρ

/-- The cuts of the Hecke functor, before and after, with their colours. -/
theorem hecke_cuts : ∀ U : Set (Fin 1), ∃! c : GlobalCut heckeOp.{w}, c.1.inputs = U := fun U =>
  ⟨⟨⟨U, ∅, fun _ _ => ⟨rfl, rfl⟩, fun _ _ h _ => h.elim⟩, rfl⟩, rfl,
    fun _ h => eq_of_inputs h⟩

/-- The Hecke functor has two cuts. -/
theorem card_hecke : Nat.card (GlobalCut heckeOp.{w}) = 2 := by
  have e : GlobalCut heckeOp.{w} ≃ Set (Fin 1) :=
    Equiv.ofBijective (fun c => c.1.inputs) ⟨fun _ _ => eq_of_inputs,
      fun U => (hecke_cuts U).exists⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin, pow_one]

/-- The iterated modification has three: none, the first, both. -/
theorem card_iterated : Nat.card (GlobalCut iteratedOp.{w}) = 3 := by
  classical
  have e : GlobalCut iteratedOp.{w} ≃ {U : Set (Fin 2) // (1 : Fin 2) ∈ U → (0 : Fin 2) ∈ U} :=
    Equiv.ofBijective
      (fun c => ⟨c.1.inputs, GlobalNode.Sanity.first_mem_of_second c.1⟩)
      ⟨fun _ _ h => eq_of_inputs (congrArg Subtype.val h), fun U =>
        ⟨⟨⟨U.1, ∅, fun _ _ => ⟨rfl, rfl⟩, fun a b hab hb => by
          have ha : a = (0 : Fin 2) := Fin.ext (Nat.lt_one_iff.1
            (hab.trans_le (Nat.le_of_lt_succ (Fin.is_lt (n := 2) b))))
          have hb' : b = (1 : Fin 2) := Fin.ext (Nat.le_antisymm
            (Nat.le_of_lt_succ (Fin.is_lt (n := 2) b)) (Nat.one_le_iff_ne_zero.2
              (Nat.ne_zero_of_lt hab)))
          subst ha hb'
          exact U.2 hb⟩, rfl⟩, rfl⟩⟩
  let e' : {U : Finset (Fin 2) // (1 : Fin 2) ∈ U → (0 : Fin 2) ∈ U} ≃
      {U : Set (Fin 2) // (1 : Fin 2) ∈ U → (0 : Fin 2) ∈ U} :=
    Fintype.finsetEquivSet.subtypeEquiv fun _ => by simp
  rw [Nat.card_congr e, ← Nat.card_congr e', Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- Base colours make no modification, so there is one cut. -/
theorem card_base : Nat.card (GlobalCut baseOp.{w}) = 1 :=
  Nat.card_eq_one_iff_unique.2 ⟨⟨fun c c' => eq_of_inputs
    ((GlobalNode.Sanity.inputs_base c.1).trans (GlobalNode.Sanity.inputs_base c'.1).symm)⟩,
    ⟨⟨⟨∅, ∅, Set.empty_subset _, fun _ _ _ h => h⟩, rfl⟩⟩⟩

/-- The cuts of the second step are cuts of the two steps with the first made. -/
theorem lift_secondPart (c : GlobalCut thenOp.{w}) :
    (0 : Fin 2) ∈ (c.lift secondPart).1.inputs :=
  (GlobalNode.Sanity.lift_secondPart c.1).1

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- The bundle at a cut is over the algebra of the chain. -/
theorem cutBundle_algebra (A : GlobalChain.{u, w} X G) (c : GlobalCut A.operation) :
    (A.cutBundle c.1 c.2).algebra = A.algebra :=
  rfl

/-- A bundle gives a chain without modifications with that bundle at every cut. -/
theorem exists_cutBundle_eq (ρ : ModuleOperation.{w}) (R : CommAlgCat.{u} k)
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) (P : SchemeTorsor G (X ⊗ testScheme R)) :
    ∃ A : GlobalChain.{u, w} X G, A.operation = ρ ∧ ∀ c : GlobalCut A.operation,
      ∃ f : (⟨R, P⟩ : BunPoint X G) ⟶ A.cutBundle c.1 c.2, IsIso f.map := by
  obtain ⟨t, r, h₁, h₂, ht⟩ := exists_constant x P
  refine ⟨⟨ρ, R, x, t, r, h₁, h₂⟩, rfl, fun c => ?_⟩
  obtain ⟨m⟩ := ht c.1
  refine ⟨⟨𝟙 R, (SchemeTorsor.MapOver.ofPullback _ _).compOver m (by
    rw [GlobalNode.wholeCurve_ι]
    simp)⟩, ?_⟩
  exact IsIso.id R

/-- The bundle of the identity at a cut is mapped by the identity. -/
theorem cutMap_id_cut (A : GlobalChain.{u, w} X G) (c : GlobalCut A.operation)
    (h : c.1 ≤ c.1.lift (GlobalChain.Hom.id A).operation) :
    (GlobalChain.cutMap (GlobalChain.Hom.id A) h).map = 𝟙 A.algebra :=
  rfl

/-- The identity of a chain gives the identity of the bundle of each cut. -/
theorem cutMap_id (A : GlobalChain.{u, w} X G) (c : GlobalCut A.operation)
    (h : c.1 ≤ c.1.lift (GlobalChain.Hom.id A).operation) :
    GlobalChain.cutMap (GlobalChain.Hom.id A) h = 𝟙 (A.cutBundle c.1 c.2) :=
  GlobalChain.cutMap_id c h

/-- The map of the bundles of cuts is over the map of algebras. -/
theorem isHomLift_cutMap {A B : GlobalChain.{u, w} X G} (f : GlobalChain.Hom A B)
    {D : GlobalCut A.operation} {c : GlobalCut B.operation} (h : D.1 ≤ c.1.lift f.operation) :
    (BunPoint.toAlgebra X G).IsHomLift f.map (GlobalChain.cutMap f h) :=
  IsHomLift.map (BunPoint.toAlgebra X G) (GlobalChain.cutMap f h)

/-- It is the only map over the map of algebras that restricts to the map of the chains. -/
theorem eq_cutMap {A B : GlobalChain.{u, w} X G} (f : GlobalChain.Hom A B)
    {D : GlobalCut A.operation} {c : GlobalCut B.operation} (h : D.1 ≤ c.1.lift f.operation)
    (m : BunPoint.Hom (A.cutBundle D.1 D.2) (B.cutBundle c.1 c.2)) (hm : m.map = f.map)
    (ht : m.torsor.hom ≫ (A.torsor D.1).pullbackFst _ =
      (B.torsor c.1).pullbackFst _ ≫ (f.torsor c.1).hom ≫ (A.restrict h).hom) :
    m = GlobalChain.cutMap f h := by
  obtain ⟨φ, t⟩ := m
  obtain rfl : φ = f.map := hm
  refine BunPoint.Hom.ext rfl (((A.torsor D.1).isPullback_pullbackFst _).hom_ext ?_ ?_)
  · exact ht.trans (GlobalChain.cutMap_pullbackFst f h).symm
  · exact t.isPullback.w.trans (GlobalChain.cutMap f h).torsor.isPullback.w.symm

/-- A morphism of chains is determined by its map of operations and its maps of bundles at cuts. -/
theorem hom_eq_of_cutMap_eq {A B : GlobalChain.{u, w} X G} {f g : GlobalChain.Hom A B}
    (ho : f.operation = g.operation)
    (h : ∀ (D : GlobalCut A.operation) (c : GlobalCut B.operation)
      (hf : D.1 ≤ c.1.lift f.operation) (hg : D.1 ≤ c.1.lift g.operation),
      GlobalChain.cutMap f hf = GlobalChain.cutMap g hg) : f = g :=
  FurtherNotions.GlobalCut.hom_eq_of_cutMap_eq ho h

/-- For the identity of the module without labels, each map of the bundles on the curve is that of
exactly one morphism of chains. -/
theorem existsUnique_cutMap_eq {A B : GlobalChain.{u, w} X G} (hA : A.operation = still)
    (hB : B.operation = still) {D : GlobalCut A.operation} {c : GlobalCut B.operation}
    (m : A.cutBundle D.1 D.2 ⟶ B.cutBundle c.1 c.2) :
    ∃! f : GlobalChain.Hom A B, ∃ h : D.1 ≤ c.1.lift f.operation, GlobalChain.cutMap f h = m :=
  FurtherNotions.GlobalCut.existsUnique_cutMap_eq hA hB m

/-- The chains over the identity of the module without labels form the category of points of the
stack of bundles, by their bundle on the curve. -/
theorem isEquivalence_atCut (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
    (G : Over (Spec (CommRingCat.of k))) [GrpObj G] (c : GlobalCut still.{w}) :
    (atCut X G c).IsEquivalence :=
  FurtherNotions.GlobalCut.isEquivalence_atCut X G c

/-- The chains by which one Hecke colour with all the labels acts form the category of points of
the Hecke stack, whose maps to the stack of bundles take the bundles at the cuts before and after
the colour. -/
theorem exists_equivalence_heckePoint (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
    (G : Over (Spec (CommRingCat.of k))) [GrpObj G] {ρ : ModuleOperation.{w}}
    {a : Fin ρ.src.points.index.card} (ha : ModuleOperation.actingInputs ρ = {a})
    (hr : ∀ j, ModuleOperation.Reaches ρ a j) :
    ∃ e : HeckePoint (k := CommRingCat.of k) X G (ULift.{u} (Fin ρ.tgt.size)) ≌
        (GlobalChain.toOperation (X := X) (G := G)).Fiber ρ, ∀ c : GlobalCut ρ,
      (c.1.inputs = ∅ →
        Nonempty ((heckeSource X G _).toFunctor ≅ e.functor ⋙ atCut X G c)) ∧
      (c.1.inputs = {a} →
        Nonempty ((heckeModified X G _).toFunctor ≅ e.functor ⋙ atCut X G c)) :=
  FurtherNotions.GlobalCut.exists_equivalence X G ha hr

/-- The bundle of a cut restricts to that of its node. -/
theorem nonempty_iso_pullback (A : GlobalChain.{u, w} X G) (c : GlobalCut A.operation) :
    Nonempty (A.torsor c.1 ≅
      (A.cutBundle c.1 c.2).torsor.pullback (domainι A.points c.1)) := by
  have := GlobalNode.isIso_ι A.points c.2
  let e := (SchemeTorsor.MapOver.ofPullback (A.torsor c.1) (inv (domainι A.points c.1))).lift
    (SchemeTorsor.MapOver.idMap (A.torsor c.1) rfl) (domainι A.points c.1) (IsIso.hom_inv_id _)
  exact ⟨SchemeTorsor.isoPullback e.hom e.isPullback e.act_hom⟩

/-- The bundle of a cut is a bundle on the curve that restricts to that of its node. -/
theorem nonempty_iso_of_restricts (A : GlobalChain.{u, w} X G) (c : GlobalCut A.operation)
    (P : SchemeTorsor G (X ⊗ testScheme A.algebra))
    (e : A.torsor c.1 ≅ P.pullback (domainι A.points c.1)) :
    Nonempty ((A.cutBundle c.1 c.2).torsor ≅ P) := by
  have w' : (c.1.wholeCurve A.points c.2 ≫ 𝟙 _) ≫ domainι A.points c.1 = 𝟙 _ := by
    rw [Category.comp_id, GlobalNode.wholeCurve_ι]
  exact ⟨(((SchemeTorsor.MapOver.ofPullback (A.torsor c.1) _).comp
    (SchemeTorsor.MapOver.ofIso e)).compOver
      (SchemeTorsor.MapOver.ofPullback P (domainι A.points c.1)) w').toIso rfl⟩

omit [IsProper X.hom] in
/-- Over an algebra without endomorphisms isomorphic points have isomorphic bundles. -/
theorem nonempty_torsorIso {R : CommAlgCat.{u} k} [Subsingleton (R →ₐ[k] R)]
    {P Q : SchemeTorsor G (X ⊗ testScheme R)}
    (i : (⟨R, P⟩ : BunPoint (k := CommRingCat.of k) X G) ≅ ⟨R, Q⟩) : Nonempty (P ≅ Q) := by
  have hm : BunPoint.Hom.map i.inv = 𝟙 R :=
    CommAlgCat.hom_ext (Subsingleton.elim (α := R →ₐ[k] R) _ _)
  exact ⟨(BunPoint.Hom.torsor i.inv).toIso (by rw [hm]; simp)⟩

/-- A modification can change the bundle: the bundles of two cuts need not be isomorphic. -/
theorem exists_not_iso : ∃ (A : GlobalChain.{0, w} TwoBundles.curve TwoBundles.group)
    (c c' : GlobalCut A.operation), IsEmpty (A.cutBundle c.1 c.2 ≅ A.cutBundle c'.1 c'.2) := by
  obtain ⟨A, n, n', P, P', hn, hn', hA, hP, ⟨e⟩, ⟨e'⟩⟩ := TwoBundles.exists_chain.{w}
  refine ⟨A, ⟨n, hn⟩, ⟨n', hn'⟩, ⟨fun i => hP.false ?_⟩⟩
  exact (nonempty_iso_of_restricts A ⟨n, hn⟩ P e).some.symm ≪≫ (nonempty_torsorIso i).some ≪≫
    (nonempty_iso_of_restricts A ⟨n', hn'⟩ P' e').some

/-- The bundles at cuts of a chain of two morphisms are mapped in turn. -/
theorem cutBundleMap_trans {A B C : GlobalChain.{u, w} X G} (f : A ⟶ B) (g : B ⟶ C)
    {D : GlobalCut A.operation} {E : GlobalCut B.operation} {c : GlobalCut C.operation}
    (h : D.1 ≤ c.1.lift (GlobalChain.Hom.operation (f ≫ g)))
    (h₁ : D.1 ≤ E.1.lift (GlobalChain.Hom.operation f))
    (h₂ : E.1 ≤ c.1.lift (GlobalChain.Hom.operation g)) :
    BunPoint.Hom.map (GlobalChain.cutMap (f ≫ g) h) =
      GlobalChain.Hom.map f ≫ GlobalChain.Hom.map g ∧
    GlobalChain.cutMap (f ≫ g) h = GlobalChain.cutMap f h₁ ≫ GlobalChain.cutMap g h₂ :=
  ⟨rfl, GlobalChain.cutMap_comp f g h h₁ h₂⟩

end LanglandsStatement.GlobalCut.Sanity

end
