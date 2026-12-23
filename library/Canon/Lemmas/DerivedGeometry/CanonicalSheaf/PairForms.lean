import Canon.Lemmas.DerivedGeometry.CanonicalModule.Functoriality
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.LevelZero

/-!
# Maps of top forms at level zero

Maps from the top forms of the homology algebras of pairs into their homology, natural in maps of
pairs, give such maps at level zero of the forms, natural in edges.

## Main results

* `DerivedGeometry.SemifreePair.levelForms`: the map at level zero.
* `DerivedGeometry.SemifreePair.exists_levelForms`: the maps for a family of vertices.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry.SemifreePair

variable {k : Type u} [CommRing k] {d : ℕ} {n : ℤ}

/-- The homology of a pair inside that at level zero. -/
abbrev levelHomologyMap (X : SemifreePair k) (i : Fin 1) (n : ℤ) :
    X.module.toDGModule.homology n →ₛₗ[(levelRingEquiv X).toAlgHom.toRingHom]
      ((X.tuple.level (op ⦋0⦌)).obj i).homology n :=
  DGModule.homologyMapAlong ((constIncl X.alg.1).app (op ⦋0⦌))
    (DGModule.toBaseChangeHom ((constIncl X.alg.1).app (op ⦋0⦌)).hom X.module) n

theorem bijective_levelHomologyMap (X : SemifreePair k) (i : Fin 1) (n : ℤ) :
    Function.Bijective (levelHomologyMap X i n) :=
  homologyMapAlong_toLevel_bijective X.module n

/-- A map of top forms into the homology of a pair, at level zero of the forms. -/
def levelForms {X : SemifreePair k}
    (L : canonicalModule k X.alg.1.zeroHomology d →ₗ[X.alg.1.zeroHomology]
      X.module.toDGModule.homology n) (i : Fin 1) :
    canonicalModule k (X.tuple.level (op ⦋0⦌)).alg.zeroHomology d
      →ₗ[(X.tuple.level (op ⦋0⦌)).alg.zeroHomology]
        ((X.tuple.level (op ⦋0⦌)).obj i).homology n where
  toFun ω := levelHomologyMap X i n (L (canonicalModuleMap (levelRingEquiv X).symm.toAlgHom d ω))
  map_add' ω ω' := by rw [map_add, map_add, map_add]
  map_smul' r ω := by
    rw [LinearMap.map_smulₛₗ, map_smul, LinearMap.map_smulₛₗ]
    exact congrArg (· • levelHomologyMap X i n _) ((levelRingEquiv X).apply_symm_apply r)

/-- The map at level zero is bijective if the map is. -/
theorem bijective_levelForms {X : SemifreePair k}
    {L : canonicalModule k X.alg.1.zeroHomology d →ₗ[X.alg.1.zeroHomology]
      X.module.toDGModule.homology n} (hL : Function.Bijective L) (i : Fin 1) :
    Function.Bijective (levelForms L i) :=
  (bijective_levelHomologyMap X i n).comp
    (hL.comp (bijective_canonicalModuleMap (levelRingEquiv X).symm))

/-- A natural square for a map of pairs gives one at level zero. -/
theorem levelForms_natural {X Y : SemifreePair k} (f : X ⟶ Y)
    {L : canonicalModule k X.alg.1.zeroHomology d →ₗ[X.alg.1.zeroHomology]
      X.module.toDGModule.homology n}
    {L' : canonicalModule k Y.alg.1.zeroHomology d →ₗ[Y.alg.1.zeroHomology]
      Y.module.toDGModule.homology n}
    (hL : ∀ ω, L' (canonicalModuleMap (CommDGAlgCat.zeroHomologyMap (algMap f)) d ω) =
      DGModule.homologyMapAlong (algMap f) (DGModuleOver.Hom.map f) n (L ω))
    (G : X.tuple.level (op ⦋0⦌) ⟶ Y.tuple.level (op ⦋0⦌))
    (hG : G = tupleExtension (tupleHom f) (op ⦋0⦌)) (i j : Fin 1) (hij : G.indexHom i = some j)
    (x : ((X.tuple.level (op ⦋0⦌)).obj i).cycles n) (x' : ((Y.tuple.level (op ⦋0⦌)).obj j).cycles n)
    (hx : (G.maps j).single i n x.1 x.2.1 = x'.1)
    (ω : canonicalModule k (X.tuple.level (op ⦋0⦌)).alg.zeroHomology d)
    (hω : levelForms L i ω = QuotientAddGroup.mk x) :
    levelForms L' j (canonicalModuleMap (CommDGAlgCat.zeroHomologyMap G.algHom) d ω) =
      QuotientAddGroup.mk x' := by
  subst hG
  obtain rfl : i = j := Subsingleton.elim _ _
  obtain ⟨x, hxc⟩ := x
  obtain ⟨v, rfl⟩ := DGModule.toLevel_bijective_zero.2 x
  have hv := mem_cycles_toLevel_zero_iff.1 hxc
  have hLω : L (canonicalModuleMap (levelRingEquiv X).symm.toAlgHom d ω) =
      QuotientAddGroup.mk ⟨v, hv⟩ := (bijective_levelHomologyMap X i n).1 hω
  show levelHomologyMap Y i n _ = _
  rw [← canonicalModuleMap_comp,
    show (levelRingEquiv Y).symm.toAlgHom.comp
        (CommDGAlgCat.zeroHomologyMap (tupleExtension (tupleHom f) (op ⦋0⦌)).algHom) =
      (CommDGAlgCat.zeroHomologyMap (algMap f)).comp (levelRingEquiv X).symm.toAlgHom from
      AlgHom.ext fun z => by
        obtain ⟨z, rfl⟩ := (levelRingEquiv X).surjective z
        refine (congrArg (levelRingEquiv Y).symm
          (zeroHomologyMap_tupleExtension_levelRingEquiv f z)).trans ?_
        exact ((levelRingEquiv Y).symm_apply_apply _).trans
          (congrArg _ ((levelRingEquiv X).symm_apply_apply z).symm),
    canonicalModuleMap_comp, hL, hLω]
  exact congrArg QuotientAddGroup.mk
    (Subtype.ext ((single_tupleExtension_zero f hv.1 i).symm.trans hx))

/-- Maps of top forms for the pairs of a family of vertices give maps at level zero that are
bijective where those are, natural where those are, with coordinates and vanishing passing
between the levels. -/
theorem exists_levelForms {ι : Type*} (v : ι → (moduleFamily k) _⦋0⦌) (V : ι → SemifreePair k)
    (hv : ∀ i, (toFamily k).app (op ⦋0⦌) (ComposableArrows.mk₀ (V i)) = v i) (P : ι → Prop)
    (L : ∀ i, P i → canonicalModule k (V i).alg.1.zeroHomology d →ₗ[(V i).alg.1.zeroHomology]
      (V i).module.toDGModule.homology n) :
    ∃ L' : ∀ i, P i → ∀ a : Fin (levelZeroTuple (v i)).index.card,
        canonicalModule k (levelZeroTuple (v i)).alg.zeroHomology d
          →ₗ[(levelZeroTuple (v i)).alg.zeroHomology]
            ((levelZeroTuple (v i)).obj a).homology n,
      (∀ i j hi hj (E : SSet.Edge (v i) (v j)) (f : V i ⟶ V j), edge f = E.edge →
        (∀ ω, L j hj (canonicalModuleMap (CommDGAlgCat.zeroHomologyMap (algMap f)) d ω) =
          DGModule.homologyMapAlong (algMap f) (DGModuleOver.Hom.map f) n (L i hi ω)) →
        ∀ a b, (levelZeroMap E).indexHom a = some b → ∀ x x',
          ((levelZeroMap E).maps b).single a n x.1 x.2.1 = x'.1 →
          ∀ ω, L' i hi a ω = QuotientAddGroup.mk x →
            L' j hj b (canonicalModuleMap
              (CommDGAlgCat.zeroHomologyMap (levelZeroMap E).algHom) d ω) =
              QuotientAddGroup.mk x') ∧
      (∀ i hi a, Function.Bijective (L i hi) → Function.Bijective (L' i hi a)) ∧
      (∀ (i : ι) (m : ℤ), Subsingleton ((V i).module.toDGModule.homology m) →
        ∀ a, ((levelZeroTuple (v i)).obj a).HomologyVanishes m) ∧
      ∀ (i : ι) (r : Fin d → (levelZeroTuple (v i)).alg.zeroHomology)
        (b : Module.Basis (Fin d) (levelZeroTuple (v i)).alg.zeroHomology
          Ω[(levelZeroTuple (v i)).alg.zeroHomology⁄k]),
        (∀ j, b j = KaehlerDifferential.D k (levelZeroTuple (v i)).alg.zeroHomology (r j)) →
        ∃ (r' : Fin d → (V i).alg.1.zeroHomology)
          (b' : Module.Basis (Fin d) (V i).alg.1.zeroHomology Ω[(V i).alg.1.zeroHomology⁄k]),
          ∀ j, b' j = KaehlerDifferential.D k (V i).alg.1.zeroHomology (r' j) := by
  obtain rfl : v = fun i => (toFamily k).app (op ⦋0⦌) (ComposableArrows.mk₀ (V i)) :=
    funext fun i => (hv i).symm
  refine ⟨fun i hi a => levelForms (L i hi) a, fun i j hi hj E f hf hnat a b hab x x' hxx' ω hω =>
    levelForms_natural f hnat (levelZeroMap E) (levelZeroMap_eq_tupleExtension E hf) a b hab x x'
      hxx' ω hω, fun i hi a h => bijective_levelForms h a,
    fun i m h a => (DGModule.homologyVanishes_iff_subsingleton m).2
      ((bijective_levelHomologyMap (V i) a m).2.subsingleton), fun i r b hb => ?_⟩
  exact ⟨_, exists_basis_D_of_algEquiv (levelRingEquiv (V i)).symm b hb⟩

end DerivedGeometry.SemifreePair

end
