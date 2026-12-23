import Canon.LanglandsSatake.GraphLift
import Canon.LanglandsSatake.SupportedSections.Sanity
import Canon.Lemmas.LanglandsSatake.Convolution.GraphChartCover
import Canon.Lemmas.LanglandsSatake.Convolution.LiftDeltaJets
import Canon.Lemmas.LanglandsSatake.Convolution.LiftFullFaithful
import Canon.Lemmas.LanglandsSatake.Convolution.LiftLevelZero
import Canon.Lemmas.LanglandsSatake.Convolution.LiftRetraction
import Canon.Lemmas.LanglandsSatake.Exact.LiftLocalGraph
import Canon.Lemmas.LanglandsSatake.Graph.LoopValues
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests of the lift to graphs of loops

For a connected reductive group the locus of the loops of level `N` is covered by opens on which it
lies in a smooth variety `Y` over the window, of the dimension of the jets of order `2a`, and there
the lift of a holonomic module of level `N` is its inverse image on `Y`: the lift is the pullback to
the torsor of loops. The direct image in the degree of the fibres undoes it. The lift of the delta
module at the base point is the module of functions of the jets, and the lift is fully faithful, so
the lifts of the skyscrapers at all points of level `N` are non-zero.

Graphs and lattices are row spans: a graph takes a subspace to its image, and the lattice of the
graph of a loop `g` is `g Λ₀`. Each lift vanishes off the locus of graphs.

The jets of order `m` of the trivial group and of the multiplicative group have dimensions `0` and
`m`; the locus between levels `a > b` is empty, so there the lift is zero; from level zero the
lift is the inverse image on the modules that vanish off the points of the loops.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace LanglandsSatake.GraphLiftTests

/-- The trivial group has jets of dimension zero. -/
theorem jetsDimension_self (k : Type u) [Field k] (m : ℕ) : jetsDimension k k m = 0 := by
  simp [jetsDimension, Module.finrank_zero_of_subsingleton]

/-- The jets of order `m` of the multiplicative group have dimension `m`. -/
theorem jetsDimension_multiplicative (k : Type u) [Field k] (m : ℕ) :
    jetsDimension k (LaurentPolynomial k) m = m := by
  let R := Polynomial k
  let L := LaurentPolynomial k
  have : IsScalarTower k R L :=
    IsScalarTower.of_algebraMap_eq fun x => (Polynomial.toLaurent_C x).symm
  let b : Module.Basis Unit R (Ω[R⁄k]) :=
    (Module.Basis.singleton Unit R).map (KaehlerDifferential.polynomialEquiv k).symm
  have h : Module.finrank L (Ω[L⁄k]) = 1 :=
    (Module.finrank_eq_card_basis (b.ofIsLocalizedModule L (Submonoid.powers (Polynomial.X : R))
      (KaehlerDifferential.map k k R L))).trans Fintype.card_unit
  rw [jetsDimension, h, mul_one]

open MatrixRealisation (subspacePoint) in
/-- **Graphs act on row spans**: the points of a graph `Γ ⊆ K^ι × K^κ` and of a subspace `V ⊆ K^ι`,
each the row span of its matrix, go to the point of the image of `V` under `Γ`. -/
theorem subspacePoint_imageHom {k K : Type u} [Field k] [Field K] [Algebra k K] {ι κ : Type u}
    [Fintype ι] [Fintype κ] {Γ : Submodule K (ι ⊕ κ → K)} {V : Submodule K (ι → K)}
    {W : Submodule K (κ → K)} (hW : ∀ w, w ∈ W ↔ ∃ v ∈ V, Sum.elim v w ∈ Γ)
    (hΓ : Module.finrank K Γ < Fintype.card (ι ⊕ κ) + 1)
    (hV : Module.finrank K V < Fintype.card ι + 1) (hW' : Module.finrank K W < Fintype.card κ + 1)
    {x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ graphFactor k ι κ}
    (hx : x ≫ graphFactorι k ι κ = subspacePoint Γ hΓ) :
    prod.lift x (subspacePoint V hV) ≫ imageHom k ι κ = subspacePoint W hW' := by
  ext1
  refine IsPointOf.unique ?_ (isPointOf_subspacePoint _ _)
  have hN : IsPointOf ((prod.lift x (subspacePoint V hV)).left ≫
      (prod.fst ≫ graphFactorι k ι κ).left) (Grassmannian.orth Γ) := by
    rw [← Over.comp_left, prod.lift_fst_assoc]
    exact isPointOf_left_of_eq hx
  have hV' : IsPointOf ((prod.lift x (subspacePoint V hV)).left ≫
      (prod.snd : _ ⟶ latticeFactor k ι).left) (Grassmannian.orth V) := by
    rw [← Over.comp_left, prod.lift_snd]
    exact isPointOf_subspacePoint V hV
  rw [Over.comp_left]
  convert isPointOf_imageHom hN hV' using 1
  ext η
  rw [mem_orth_relationImage_iff hW, mem_relationImage]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The lattice of the graph of a loop `g` is `g Λ₀`. -/
theorem graphPoint_lattice {K : Type u} [Field K] [Algebra k K] {a N : ℕ} {g : LoopGroup k H K}
    (hg : ρ.IsBounded N g) :
    graphPoint ρ a N g hg ≫ graphLattice ρ a (a + N) = ρ.loopPoint (a + N) g :=
  graphPoint_graphLattice ρ hg

/-- The locus between levels `a > b` is empty. -/
theorem graphLocus_of_lt {a b : ℕ} (h : b < a) : graphLocus ρ a b = ⊥ := by
  rw [graphLocus, dif_neg (not_le.2 h)]

/-- The lift is a module on the locus of graphs: it vanishes off it. -/
theorem isZeroOn_graphLift_off_locus (a b : ℕ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) :
    IsZeroOn ((graphLift ρ a b).obj M) (graphLocus ρ a b).compl :=
  isZeroOn_of_isZero_restrictModules (isZero_restrictModules_graphLift ρ a b M)

/-- Between levels `a > b` the lift is zero. -/
theorem isZero_graphLift_of_lt {a b : ℕ} (h : b < a)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) :
    IsZero ((graphLift ρ a b).obj M) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a b)))
  refine (DerivedCategory.homologyFunctor _ _).map_isZero ?_
  change IsZero ((derivedSupportedSections (graphLocus ρ a b) _).obj _)
  rw [graphLocus_of_lt ρ h]
  exact SupportedSectionsSanity.isZero_derivedSupportedSections_bot _

section LevelZero

variable [IsAlgClosed k]

/-- From level zero the lift is the inverse image along the lattice of a graph on the modules that
vanish off the points of the loops. -/
theorem nonempty_graphLift_zero_obj_iso (b : ℕ)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hM : IsZeroOn M ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
      isClosed_closure.isOpen_compl⟩) :
    Nonempty ((graphLift ρ 0 b).obj M ≅ (modulePullback (graphLattice ρ 0 b)).obj M) := by
  let P : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) :=
    fun M => IsZeroOn M ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
      isClosed_closure.isOpen_compl⟩
  obtain ⟨e⟩ := nonempty_graphLift_zero_iso ρ b P fun _ h => h
  exact ⟨e.app ⟨M, hM⟩⟩

/-- From level zero the lift of a non-zero module that vanishes off the points of the loops is not
zero. -/
theorem not_isZero_graphLift_zero (b : ℕ)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hM : IsZeroOn M ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
      isClosed_closure.isOpen_compl⟩) (h : ¬ IsZero M) :
    ¬ IsZero ((graphLift ρ 0 b).obj M) := fun hz =>
  h ((IsZero.iff_id_eq_zero _).2
    ((bijective_graphLift_zero_map ρ b hM hM).1 (hz.eq_of_src _ _)))

end LevelZero

section Delta

open AlgebraicGeometry (JetAlgebra LoopGroup)
open ClassicalLanglands.ProperComparison

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (a N : ℕ)

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_rationalPoint

include hG P in
/-- **The lift is the pullback to the torsor**: around the point of each loop of level `N` the locus
of graphs lies in a closed subvariety `i : Y ⟶ q⁻¹ U` which is smooth over the window, of the
dimension of the jets of order `2a`, and there the lift of each module of level `N` is the inverse
image on `Y`, as a module supported on `Y`. -/
theorem exists_torsor_chart {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    ∃ (U : (ρ.latticeAmbient (a + N) k).left.Opens) (Y : SmoothVariety k)
      (i : Y ⟶ restrictOpen (graphVariety ρ a (a + N)) ((graphLattice ρ a (a + N)).left ⁻¹ᵁ U)),
      let j := (openInclusion (graphVariety ρ a (a + N))
        ((graphLattice ρ a (a + N)).left ⁻¹ᵁ U)).hom
      let p : Y.obj ⟶ ρ.latticeAmbient (a + N) k := i.hom ≫ j ≫ graphLattice ρ a (a + N)
      ρ.loopClosedPoint (a + N) g ∈ U ∧ IsClosedImmersion i.hom.left ∧
      SmoothOfRelativeDimension (jetsDimension k H (2 * a)) p.left ∧
      ∀ M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k)),
        IsHolonomicDModule M →
        IsZeroOn M ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
          isClosed_closure.isOpen_compl⟩ →
        Nonempty ((restrictDModules j).obj ((graphLift ρ a (a + N)).obj M) ≅
          (transferBimoduleLeft i.hom).embeddingImage.obj ((modulePullback p).obj M)) := by
  obtain ⟨U, Y, i, hgU, hi, hs, hrange, hover⟩ := exists_graphChart hG P ρ a N hg
  refine ⟨U, Y, i, hgU, hi, hs, fun M hM hz => ?_⟩
  let V := (graphLattice ρ a (a + N)).left ⁻¹ᵁ U
  have hZ := (graphVariety ρ a (a + N)).property
  let i' : Y ⟶ restrictOpen ⟨graphAmbient ρ a (a + N), hZ⟩ V := i
  have : IsClosedImmersion (toSchemeHom i') := hi
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * a))
      ((i' ≫ openInclusion ⟨graphAmbient ρ a (a + N), hZ⟩ V).hom ≫
        graphLattice ρ a (a + N)).left := hs
  exact nonempty_restrict_graphLift_iso ρ a (a + N) hZ (ambientVariety ρ (a + N)).property _ hM hz V
    i' (fun p hp => hrange p ((coe_graphLocus ρ a N).subset hp)) fun x hx =>
      fun h => hx ((coe_graphLocus ρ a N).superset (hover x h))

/-- The modules of level `N`: the holonomic ones that vanish off the points of the loops of level
`N`. -/
abbrev HasLevel (b N : ℕ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) : Prop :=
  IsHolonomicDModule M ∧ IsZeroOn M ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded N g}))ᶜ,
    isClosed_closure.isOpen_compl⟩

/-- The variety of the graphs whose lattice lies in `U`. -/
abbrev graphsOver (U : (ρ.latticeAmbient (a + N) k).left.Opens) : SmoothVariety k :=
  restrictOpen (graphVariety ρ a (a + N)) ((graphLattice ρ a (a + N)).left ⁻¹ᵁ U)

/-- The lattice of a graph, on the variety of the graphs over `U`. -/
abbrev latticeOver (U : (ρ.latticeAmbient (a + N) k).left.Opens) :
    (graphsOver ρ a N U).obj ⟶ ρ.latticeAmbient (a + N) k :=
  (openInclusion (graphVariety ρ a (a + N)) ((graphLattice ρ a (a + N)).left ⁻¹ᵁ U)).hom ≫
    graphLattice ρ a (a + N)

/-- The lift of a module, on the variety of the graphs over `U`. -/
abbrev liftOver (U : (ρ.latticeAmbient (a + N) k).left.Opens)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))) :
    SheafOfModules.{u} (differentialOperatorSheaf (graphsOver ρ a N U).obj) :=
  (restrictDModules (openInclusion (graphVariety ρ a (a + N))
    ((graphLattice ρ a (a + N)).left ⁻¹ᵁ U)).hom).obj ((graphLift ρ a (a + N)).obj M)

include hG P in
/-- Around the point of each loop of level `N` there is an open `U` of the window with a smooth
closed subvariety `Y` of the graphs over it, whose fibres have the dimension of the jets of order
`2a`, such that the lift of each module of level `N` is its inverse image on `Y`. -/
theorem exists_liftOver_iso {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    ∃ (U : (ρ.latticeAmbient (a + N) k).left.Opens) (Y : SmoothVariety k)
      (i : Y ⟶ graphsOver ρ a N U),
      ρ.loopClosedPoint (a + N) g ∈ U ∧ IsClosedImmersion i.hom.left ∧
      SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (i.hom ≫ latticeOver ρ a N U).left ∧
      ∀ M, HasLevel ρ (a + N) N M → Nonempty (liftOver ρ a N U M ≅
        (transferBimoduleLeft i.hom).embeddingImage.obj
          ((modulePullback (i.hom ≫ latticeOver ρ a N U)).obj M)) := by
  obtain ⟨U, Y, i, hgU, hi, hs, h⟩ := exists_torsor_chart ρ hG P a N hg
  exact ⟨U, Y, i, hgU, hi, hs, fun M hM => h M hM.1 hM.2⟩

include hG P in
/-- The direct image along the lattice of a graph, in the degree of the fibres, undoes the lift, so
it is the descent along the torsor. -/
theorem nonempty_descent_graphLift_iso
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hM : IsHolonomicDModule M)
    (hz : IsZeroOn M ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩) :
    letI : ∀ T : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
      fun _ => HasDerivedCategory.standard _
    Nonempty ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf
          (ρ.latticeAmbient (a + N) k))) (-(jetsDimension k H (2 * a) : ℤ))).obj
        ((directImage (graphLattice ρ a (a + N))).obj
          ((DerivedCategory.singleFunctor _ 0).obj ((graphLift ρ a (a + N)).obj M))) ≅ M) := by
  let Q : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf
      (ρ.latticeAmbient (a + N) k))) := fun A => IsHolonomicDModule A ∧ IsZeroOn A
    ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ, isClosed_closure.isOpen_compl⟩
  obtain ⟨e⟩ := nonempty_retraction_graphLift hG P ρ a N (Q := Q) fun _ h => h
  exact ⟨e.app ⟨M, hM, hz⟩⟩

include hG P in
/-- At every level the lift of the delta module at the base point is the module of functions of
the jets of order `2a`, in degree zero. -/
theorem nonempty_graphLift_delta_jets_iso [Smooth (affineJetScheme k H (2 * a)).hom] :
    Nonempty ((graphLift ρ a (a + N)).obj
        ((pushforwardDModule (ρ.loopPoint (K := k) (a + N) 1)).obj
          (DModule.structureSheaf
            (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj) ≅
      (pushforwardDModule (jetEmbedding ρ a N)).obj
        (DModule.structureSheaf (affineJetScheme k H (2 * a))).obj) :=
  nonempty_graphLift_delta_iso hG P ρ a N

include hG P in
/-- At every level the lift is fully faithful on the holonomic modules that vanish off the points
of the loops of level `N`: the locus of graphs lies over all of these points. -/
theorem bijective_graphLift_map_test
    {A B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : IsHolonomicDModule A ∧ IsZeroOn A
      ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
        isClosed_closure.isOpen_compl⟩)
    (hB : IsHolonomicDModule B ∧ IsZeroOn B
      ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
        isClosed_closure.isOpen_compl⟩) :
    Function.Bijective fun f : A ⟶ B => (graphLift ρ a (a + N)).map f :=
  bijective_graphLift_map hG P ρ hA hB

include hG P in
/-- At every level the lift of the skyscraper at the lattice of any loop of level `N` is
non-zero. -/
theorem not_isZero_graphLift_skyscraper {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    ¬ IsZero ((graphLift ρ a (a + N)).obj
      ((pushforwardDModule (ρ.loopPoint (K := k) (a + N) g)).obj
        (DModule.structureSheaf
          (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj)) := by
  let T : SmoothVariety k := ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))),
    smooth_rationalPoint, inferInstanceAs (IsSeparated (Spec.map _)),
    inferInstanceAs (QuasiCompact (Spec.map _))⟩
  let p : T ⟶ ambientVariety ρ (a + N) := ObjectProperty.homMk (ρ.loopPoint (a + N) g)
  have : IsClosedImmersion (toSchemeHom p) := by
    have := ρ.isProper_latticeAmbient (a + N) k
    have : IsSeparated (ρ.latticeAmbient (a + N) k).hom := inferInstance
    have : IsClosedImmersion ((ρ.loopPoint (K := k) (a + N) g).left ≫
        (ρ.latticeAmbient (a + N) k).hom) := by
      rw [Over.w]
      have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
        rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
        infer_instance
      exact inferInstanceAs (IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap k k))))
    exact IsClosedImmersion.of_comp (ρ.loopPoint (K := k) (a + N) g).left
      (ρ.latticeAmbient (a + N) k).hom
  have : IsClosedImmersion (ρ.loopPoint (K := k) (a + N) g).left :=
    ‹IsClosedImmersion (toSchemeHom p)›
  let O := (DModule.structureSheaf (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj
  have hO : IsHolonomicDModule (DModule.structureSheaf T.obj).obj :=
    isHolonomicDModule_structureModule
  let : ∀ V : Over (Spec (CommRingCat.of k)), HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (differentialOperatorSheaf V)) := fun V => HasDerivedCategory.standard _
  have hA : IsHolonomicDModule ((pushforwardDModule (ρ.loopPoint (K := k) (a + N) g)).obj O) :=
    isHolonomicDModule_pushforward p hO
  have hz : IsZeroOn ((pushforwardDModule (ρ.loopPoint (K := k) (a + N) g)).obj O)
      ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
        isClosed_closure.isOpen_compl⟩ := by
    refine (isZeroOn_pushforwardDModule_iff _ O).2 fun U hU => ?_
    have hU' : U = ⊥ := eq_bot_iff.2 fun x hx => hU hx (subset_closure ⟨g, hg, ?_⟩)
    · subst hU'
      exact RationalPoint.subsingleton_sections_bot _
    · rw [MatrixRealisation.loopClosedPoint]
      exact congrArg (ρ.loopPoint (K := k) (a + N) g).left.base
        (Subsingleton.elim (α := Spec (CommRingCat.of k)) _ _)
  intro h
  have h0 : 𝟙 ((pushforwardDModule (ρ.loopPoint (K := k) (a + N) g)).obj O) = 0 :=
    (bijective_graphLift_map hG P ρ ⟨hA, hz⟩ ⟨hA, hz⟩).1 (h.eq_of_src _ _)
  have h1 : 𝟙 O = 0 := (bijective_map_pushforwardDModule (ρ.loopPoint (K := k) (a + N) g) O O).1
    (((pushforwardDModule _).map_id O).trans
      (h0.trans (((IsZero.iff_id_eq_zero _).2 h0).eq_of_src _ _)))
  have : Nonempty (⊤ : (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))).left.Opens) :=
    ⟨⟨IsLocalRing.closedPoint k, trivial⟩⟩
  exact one_ne_zero (α := Γ((Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))).left, ⊤))
    (congrArg (fun φ : O ⟶ O => (φ.val.app (Opposite.op ⊤)).hom (1 : Γ((Over.mk
      (Spec.map (CommRingCat.ofHom (algebraMap k k)))).left, ⊤))) h1)

end Delta

end LanglandsSatake.GraphLiftTests

end
