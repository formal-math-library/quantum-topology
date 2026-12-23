import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.EtaleLift.ToAnimatedPiZero
import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverModels
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LocalizationEdge
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LocalizationHomology
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras

/-!
# Localisations of discrete algebras among animated algebras

When semifree algebras model animated algebras, the map of discrete algebras of a localisation at
one element is coCartesian over `π₀`.  So it is initial among all maps of animated algebras out of
the discrete algebra that invert the element.

## Main results

* `DerivedGeometry.isCoCartesianEdge_discreteEdge_localisation`: coCartesian over `π₀`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace DerivedGeometry

namespace Localisation

open CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k]

local instance (A : CommDGAlgCat.{u} k) (n : ℤ) : AddCommGroup (A.homologyModule n) :=
  (A.homologyModule n).addCommGroup

local instance (A : CommDGAlgCat.{u} k) (n : ℤ) : Module A.homologyZero (A.homologyModule n) :=
  (A.homologyModule n).module

/-- Where the cycles of one degree bound, so do those of a localisation. -/
theorem mem_boundaries_of_forall {A : CommDGAlgCat.{u} k} (a : A.zeroCycles) (q : ℤ)
    (hA : ∀ c : homogeneousCycles A q, c.1 ∈ homogeneousBoundaries A q)
    (z : homogeneousCycles (algebra a) q) : z.1 ∈ homogeneousBoundaries (algebra a) q := by
  obtain ⟨m, z', hz', hzb⟩ := (isHomologyLocalization_incl a q).2.1 z.1 z.2
  obtain ⟨b, hb, hzb'⟩ := mem_homogeneousBoundaries.1 (hA ⟨z', hz'⟩)
  have hbd : (incl a).hom.toAlgHom z' ∈ homogeneousBoundaries (algebra a) q := by
    refine mem_homogeneousBoundaries.2 ⟨(incl a).hom.toAlgHom b, (incl a).hom.map_mem hb, ?_⟩
    rw [← (incl a).hom.map_d, hzb']
  refine (toHomologyModule_eq_zero_iff z).1 ?_
  have hu : IsUnit (zeroCycleClass (algebra a) (zeroCyclesMap (incl a) (a ^ m))) := by
    rw [map_pow, map_pow]
    exact (isUnit_zeroCycleClass a).pow m
  have h0 : zeroCycleClass (algebra a) (zeroCyclesMap (incl a) (a ^ m)) •
      toHomologyModule (algebra a) q z = 0 := by
    rw [← toHomologyModule_mul, toHomologyModule_eq_zero_iff]
    have h := add_mem hzb hbd
    rw [sub_add_cancel] at h
    exact h
  exact hu.smul_eq_zero.1 h0

end Localisation

variable {k : Type u} [CommRing k]

/-- Universal inversion passes along isomorphisms of maps. -/
theorem InvertsUniversally.of_square {A A' B B' : CommAlgCat.{u} k} {f : A ⟶ B} {f' : A' ⟶ B'}
    {κ : A ⟶ A'} {κ' : B ⟶ B'} [IsIso κ] [IsIso κ'] (sq : f ≫ κ' = κ ≫ f') {x : A}
    (h : InvertsUniversally f x) : InvertsUniversally f' (κ.hom x) := by
  refine ⟨?_, fun T g hg ↦ ?_⟩
  · have e := congrArg (fun F : A ⟶ B' ↦ F.hom x) sq
    exact e ▸ h.1.map κ'.hom
  · obtain ⟨l, hl, hu⟩ := h.2 T (κ ≫ g) hg
    refine ⟨inv κ' ≫ l, ?_, fun l' hl' ↦ ?_⟩
    · beta_reduce
      rw [← cancel_epi κ, ← reassoc_of% sq, IsIso.hom_inv_id_assoc, hl]
    · beta_reduce at hl' hu
      rw [← hu (κ' ≫ l') (by rw [reassoc_of% sq, hl']), IsIso.inv_hom_id_assoc]

/-- The composite of an edge with a coCartesian one after an invertible one is coCartesian. -/
theorem isCoCartesianEdge_of_compStruct {X S : SSet.{u + 1}} [Quasicategory S] {p : X ⟶ S}
    (hp : InnerFibration p) {a b c : X _⦋0⦌} {e : Edge a b} {w : Edge b c} {d : Edge a c}
    (t : Edge.CompStruct e w d) (he : IsCoCartesianEdge p e.edge)
    (hw : IsCoCartesianEdge p w.edge) : IsCoCartesianEdge p d.edge :=
  t.d₁ ▸ IsCoCartesianEdge.long_of_triangle hp t.simplex (t.d₂.symm ▸ he) (t.d₀.symm ▸ hw)

/-- The map on `π₀` of a composite is the composite. -/
theorem edgeMap_comp {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k)) {x y z : B _⦋0⦌}
    {e : Edge x y} {e' : Edge y z} {e'' : Edge x z} (t : Edge.CompStruct e e' e'') :
    edgeMap π e ≫ edgeMap π e' = edgeMap π e'' :=
  nerve.homEquiv_comp (t.map (𝟙 B ≫ π))

/-- A natural family of identifications commutes with the maps of algebras of edges. -/
theorem edgeMap_natural {B B' : SSet.{u + 1}} (p : B ⟶ nerve (CommAlgCat.{u} k)) (T : B ⟶ B')
    (q : B' ⟶ nerve (CommAlgCat.{u} k))
    (θ : ∀ x, pointRing p (𝟙 _) x ≅ pointRing q (𝟙 _) (T.app _ x))
    (h : ∀ {x y : B _⦋0⦌} (e : Edge x y),
      nerve.homEquiv (e.map p) ≫ (θ y).hom = (θ x).hom ≫ nerve.homEquiv (e.map (T ≫ q)))
    {x y : B _⦋0⦌} (e : Edge x y) :
    edgeMap p e ≫ (θ y).hom = (θ x).hom ≫ edgeMap q (e.map T) :=
  h e

/-- Universal inversion passes along a natural family of identifications. -/
theorem InvertsUniversally.map_natural {B B' : SSet.{u + 1}}
    (p : B ⟶ nerve (CommAlgCat.{u} k)) (T : B ⟶ B') (q : B' ⟶ nerve (CommAlgCat.{u} k))
    (θ : ∀ x, pointRing p (𝟙 _) x ≅ pointRing q (𝟙 _) (T.app _ x))
    (h : ∀ {x y : B _⦋0⦌} (e : Edge x y),
      nerve.homEquiv (e.map p) ≫ (θ y).hom = (θ x).hom ≫ nerve.homEquiv (e.map (T ≫ q)))
    {x y : B _⦋0⦌} (e : Edge x y) {r : pointRing p (𝟙 _) x}
    (hr : InvertsUniversally (edgeMap p e) r) :
    InvertsUniversally (edgeMap q (e.map T)) ((θ x).hom.hom r) :=
  InvertsUniversally.of_square (edgeMap_natural p T q θ h e) hr

/-- An invertible edge gives an isomorphism on `π₀`. -/
theorem isIso_edgeMap {B : SSet.{u + 1}} [Quasicategory B] (π : B ⟶ nerve (CommAlgCat.{u} k))
    {x y : B _⦋0⦌} {e : Edge x y} (he : IsInvertibleEdge e) : IsIso (edgeMap π e) := by
  obtain ⟨g, g', ⟨s⟩, ⟨s'⟩⟩ := he
  have h₁ : edgeMap π e ≫ edgeMap π g = 𝟙 _ := by
    rw [edgeMap_comp π s]
    exact (congrArg nerve.homEquiv (Edge.map_id _ _)).trans (nerve.homEquiv_id _)
  have h₂ : edgeMap π g' ≫ edgeMap π e = 𝟙 _ := by
    rw [edgeMap_comp π s']
    exact (congrArg nerve.homEquiv (Edge.map_id _ _)).trans (nerve.homEquiv_id _)
  exact ⟨edgeMap π g, h₁, by
    rw [← show edgeMap π g' = edgeMap π g by
      rw [← Category.comp_id (edgeMap π g'), ← h₁, reassoc_of% h₂]]
    exact h₂⟩

variable [Algebra ℚ k]

/-- An element of `π₀` of the animated algebra of a semifree algebra is the class of a cycle. -/
theorem exists_zeroCycles_eq_piZero (X : (semifreeAlgebras k).Obj)
    (r : pointRing (animatedAlgebras.piZero k) (𝟙 _) ((toAnimated k).app _ (dgVertex X))) :
    ∃ a : X.1.zeroCycles, (toAnimatedPiZeroIso (dgVertex X)).hom.hom
      ((constantsClass X ≫ eqToHom (pointRing_dgVertex X).symm).hom
        (CommDGAlgCat.toZeroHomology X.1 a)) = r := by
  have h₁ : IsIso (constantsClass X ≫ eqToHom (pointRing_dgVertex X).symm) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_constantsClass X) inferInstance
  obtain ⟨c', hc'⟩ := (ConcreteCategory.bijective_of_isIso
    (toAnimatedPiZeroIso (dgVertex X)).hom).2 r
  obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso
    (constantsClass X ≫ eqToHom (pointRing_dgVertex X).symm)).2 c'
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact ⟨a, (congrArg (fun y ↦ (toAnimatedPiZeroIso (dgVertex X)).hom.hom y) hc).trans hc'⟩

/-- The localisation of a semifree algebra at a cycle inverts its class universally among
animated algebras. -/
theorem invertsUniversally_map_localisation (X : (semifreeAlgebras k).Obj) (a : X.1.zeroCycles) :
    InvertsUniversally (edgeMap (animatedAlgebras.piZero k)
        ((dgEdge (Y := Localisation.obj X a) (Localisation.incl a)).map (toAnimated k)))
      ((toAnimatedPiZeroIso (dgVertex X)).hom.hom
        ((constantsClass X ≫ eqToHom (pointRing_dgVertex X).symm).hom
          (CommDGAlgCat.toZeroHomology X.1 a))) := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree X.2
  have h := Localisation.existsUnique_of_isUnit X a (E := Localisation.obj X a)
    (Localisation.incl a) (Localisation.isLocalization_zeroMap a G)
  exact InvertsUniversally.map_natural (dgAlgebraPiZero k) (toAnimated k)
    (animatedAlgebras.piZero k) toAnimatedPiZeroIso
    (fun e ↦ naturalOnEdges_toAnimatedPiZeroIso e)
    (dgEdge (Y := Localisation.obj X a) (Localisation.incl a)) h

/-- A localisation of the resolution of an algebra has no higher homotopy. -/
theorem isTruncated_localisation_resolvedObj (R : CommAlgCat.{u} k)
    (a : (resolvedObj k R).1.zeroCycles) :
    animatedAlgebras.IsTruncated 0
      ((toAnimated k).app _ (dgVertex (Localisation.obj (resolvedObj k R) a))) :=
  isTruncated_toAnimated_of_boundaries k _ fun n hn z ↦ Localisation.mem_boundaries_of_forall
    (A := (resolvedObj k R).1) a n (fun c ↦ mem_homogeneousBoundaries_resolvedAlgebras k R hn c) z

/-- Some map inverts a given element of a discrete algebra universally, is coCartesian over `π₀`
and ends without higher homotopy. -/
theorem exists_isCoCartesianEdge_invertsUniversally
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (R : CommAlgCat.{u} k)
    (r : pointRing (animatedAlgebras.piZero k) (𝟙 _) (discreteVertex R)) :
    ∃ (t : (animatedAlgebras k) _⦋0⦌) (e : Edge (discreteVertex R) t),
      animatedAlgebras.IsTruncated 0 t ∧
        IsCoCartesianEdge (animatedAlgebras.piZero k) e.edge ∧
          InvertsUniversally (edgeMap (animatedAlgebras.piZero k) e) r := by
  have := animatedAlgebras.quasicategory k
  have hin : InnerFibration (animatedAlgebras.piZero k) := innerFibration_of_quasicategory_nerve _
  obtain ⟨H, h₀, h₁, hH⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).symm
  let X := resolvedObj k R
  have hX : (resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm R) = dgVertex X :=
    congrArg ((CoherentNerve.ofNerve _).app _) (ComposableArrows.ext₀ rfl)
  let i₀ := Edge.mk' (X := (animatedAlgebras k : SSet.{u + 1}))
    (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const (nerveEquiv.symm R)) (𝟙 Δ[1]) ≫ H))
  let i : Edge (discreteVertex R) ((toAnimated k).app _ (dgVertex X)) :=
    i₀.ofEq ((δ_one_component H _).trans (by rw [h₀]))
      ((δ_zero_component H _).trans (by rw [h₁, ← hX]; rfl))
  have hi : IsInvertibleEdge i :=
    isInvertibleEdge_of_edge_eq (f := i₀) rfl (hH _)
  have := isIso_edgeMap (animatedAlgebras.piZero k) hi
  obtain ⟨a, ha⟩ := exists_zeroCycles_eq_piZero X ((edgeMap (animatedAlgebras.piZero k) i).hom r)
  have hl := invertsUniversally_map_localisation X a
  rw [ha] at hl
  let l := (dgEdge (Y := Localisation.obj X a) (Localisation.incl a)).map (toAnimated k)
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (animatedAlgebras k))
      i.toTruncated ≫ Truncated.HomotopyCategory.homMk l.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff i l e).2 he.symm
  refine ⟨_, e, isTruncated_localisation_resolvedObj R a, isCoCartesianEdge_of_compStruct hin s
    (isCoCartesianEdge_of_isInvertibleEdge hin i
      ((IsInvertibleEdge.nonempty_invStruct hi).map fun I ↦ I.ofEq rfl))
    (isCoCartesianEdge_toAnimated_app hT (Localisation.isCoCartesianEdge_incl X a)), ?_⟩
  have hri : (inv (edgeMap (animatedAlgebras.piZero k) i)).hom
      ((edgeMap (animatedAlgebras.piZero k) i).hom r) = r :=
    congrArg (fun F : pointRing (animatedAlgebras.piZero k) (𝟙 _) (discreteVertex R) ⟶
      pointRing (animatedAlgebras.piZero k) (𝟙 _) (discreteVertex R) ↦ F.hom r)
      (IsIso.hom_inv_id (edgeMap (animatedAlgebras.piZero k) i))
  rw [← hri]
  refine InvertsUniversally.of_square (κ' := 𝟙 _) ?_ hl
  rw [Category.comp_id, ← edgeMap_comp (animatedAlgebras.piZero k) s, IsIso.inv_hom_id_assoc]

omit [Algebra ℚ k] in
/-- `π₀` of a discrete algebra. -/
theorem pointRing_discreteVertex (R : CommAlgCat.{u} k) :
    pointRing (animatedAlgebras.piZero k) (𝟙 _) (discreteVertex R) = (discretePiZero k).obj R :=
  congrArg (fun m : nerve (CommAlgCat.{u} k) ⟶ nerve (CommAlgCat.{u} k) ↦
      (m.app (op ⦋0⦌) (nerveEquiv.symm R) : ComposableArrows (CommAlgCat.{u} k) 0).obj 0)
    (ofAlgebraFunctor_piZero_eq k)

/-- `π₀` of a discrete algebra is the algebra. -/
def discreteRingIso (R : CommAlgCat.{u} k) :
    pointRing (animatedAlgebras.piZero k) (𝟙 _) (discreteVertex R) ≅ R :=
  eqToIso (pointRing_discreteVertex R) ≪≫ (discretePiZeroIso k).app R

omit [Algebra ℚ k] in
/-- The map on `π₀` of a map of discrete algebras is the map. -/
theorem edgeMap_discreteEdge {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    edgeMap (animatedAlgebras.piZero k) (discreteEdge φ) ≫ (discreteRingIso S).hom =
      (discreteRingIso R).hom ≫ φ := by
  have h : ((discreteEdge φ).map (𝟙 (animatedAlgebras k) ≫ animatedAlgebras.piZero k)).edge =
      ComposableArrows.mk₁ ((discretePiZero k).map φ) := by
    refine Eq.trans ?_ (nerveMap_app_mk₁ (discretePiZero k) φ)
    exact congrArg (fun m : nerve (CommAlgCat.{u} k) ⟶ nerve (CommAlgCat.{u} k) ↦
      m.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) (ofAlgebraFunctor_piZero_eq k)
  obtain ⟨_, _, h'⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 ((nerve.mk₁_homEquiv_apply
    ((discreteEdge φ).map (𝟙 (animatedAlgebras k) ≫ animatedAlgebras.piZero k))).trans
      ((ComposableArrows.mk₁_hom _).trans h))
  have h'' : edgeMap (animatedAlgebras.piZero k) (discreteEdge φ) =
      eqToHom (pointRing_discreteVertex R) ≫ (discretePiZero k).map φ ≫
        eqToHom (pointRing_discreteVertex S).symm := h'
  simp [h'', discreteRingIso]

omit [Algebra ℚ k] in
/-- Homotopic edges give one map on `π₀`. -/
theorem edgeMap_eq_of_homMk_eq {B : SSet.{u + 1}} [Quasicategory B]
    (π : B ⟶ nerve (CommAlgCat.{u} k)) {x y : B _⦋0⦌} {e e' : Edge x y}
    (h : Truncated.HomotopyCategory.homMk (V := (truncation 2).obj B) e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated) : edgeMap π e = edgeMap π e' := by
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e (Edge.id y) e').2 (by
    rw [h]
    refine (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans ?_
    exact Category.comp_id _)
  have h₂ := edgeMap_comp π t
  rwa [show edgeMap π (Edge.id y) = 𝟙 _ from
    (congrArg nerve.homEquiv (Edge.map_id _ _)).trans (nerve.homEquiv_id _),
    Category.comp_id] at h₂

omit [Algebra ℚ k] in
/-- Two maps inverting one element universally differ by an isomorphism. -/
theorem InvertsUniversally.exists_isIso {R S T : CommAlgCat.{u} k} {φ : R ⟶ S} {ψ : R ⟶ T} {r : R}
    (hψ : InvertsUniversally ψ r) (hφ : InvertsUniversally φ r) :
    ∃ (a : T ⟶ S) (b : S ⟶ T), ψ ≫ a = φ ∧ a ≫ b = 𝟙 T ∧ b ≫ a = 𝟙 S := by
  obtain ⟨a, ha, -⟩ := hψ.2 S φ hφ.1
  obtain ⟨b, hb, -⟩ := hφ.2 T ψ hψ.1
  exact ⟨a, b, ha, (hψ.2 T ψ hψ.1).unique (by rw [reassoc_of% ha, hb]) (Category.comp_id _),
    (hφ.2 S φ hφ.1).unique (by rw [reassoc_of% hb, ha]) (Category.comp_id _)⟩

omit [Algebra ℚ k] in
/-- An invertible edge of animated algebras is coCartesian over `π₀`. -/
theorem isCoCartesianEdge_piZero_of_isInvertibleEdge {x y : (animatedAlgebras k) _⦋0⦌}
    {w : Edge x y} (hw : InfinityCat.IsInvertibleEdge w) :
    IsCoCartesianEdge (animatedAlgebras.piZero k) w.edge :=
  have := animatedAlgebras.quasicategory k
  isCoCartesianEdge_of_isInvertibleEdge (innerFibration_of_quasicategory_nerve _) w
    ((IsInvertibleEdge.nonempty_invStruct hw).map fun I ↦ I.ofEq rfl)

omit [Algebra ℚ k] in
/-- Universal inversion read through identifications of source and target. -/
theorem InvertsUniversally.of_isos {A B B' R T : CommAlgCat.{u} k} {f : A ⟶ B} {j : B ⟶ B'}
    [IsIso j] {g : A ⟶ B'} {ψ : R ⟶ T} (κR : A ≅ R) (κT : B' ≅ T) (h : f ≫ j = g)
    (hg : g ≫ κT.hom = κR.hom ≫ ψ) {r : R} (he : InvertsUniversally f (κR.inv.hom r)) :
    InvertsUniversally ψ r := by
  have h' := InvertsUniversally.of_square
    (show f ≫ (j ≫ κT.hom) = κR.hom ≫ ψ by rw [← Category.assoc, h, hg]) he
  rwa [show κR.hom.hom (κR.inv.hom r) = r from
    congrArg (fun F : R ⟶ R ↦ F.hom r) κR.inv_hom_id] at h'

omit [Algebra ℚ k] in
/-- The map of discrete algebras read off a map on `π₀` inverts an element universally. -/
theorem invertsUniversally_of_edgeMap {R T : CommAlgCat.{u} k} {t : (animatedAlgebras k) _⦋0⦌}
    {e : Edge (discreteVertex R) t} {j : Edge t (discreteVertex T)}
    (hj : InfinityCat.IsInvertibleEdge j) {ψ : R ⟶ T}
    (h : edgeMap (animatedAlgebras.piZero k) e ≫ edgeMap (animatedAlgebras.piZero k) j =
      edgeMap (animatedAlgebras.piZero k) (discreteEdge ψ)) {r : R}
    (he : InvertsUniversally (edgeMap (animatedAlgebras.piZero k) e)
      ((discreteRingIso R).inv.hom r)) : InvertsUniversally ψ r :=
  have := animatedAlgebras.quasicategory k
  @InvertsUniversally.of_isos k _ _ _ _ _ _ _ _ (isIso_edgeMap (animatedAlgebras.piZero k) hj)
    (edgeMap (animatedAlgebras.piZero k) (discreteEdge ψ)) _ (discreteRingIso R) (discreteRingIso T)
    h (edgeMap_discreteEdge ψ) _ he

/-- Some map of discrete algebras inverting a given element universally is coCartesian. -/
theorem exists_discreteEdge_isCoCartesianEdge (hT : InfinityCat.IsEquivalence (toAnimated k))
    (R : CommAlgCat.{u} k) (r : R) :
    ∃ (T : CommAlgCat.{u} k) (ψ : R ⟶ T), InvertsUniversally ψ r ∧
      IsCoCartesianEdge (animatedAlgebras.piZero k) (discreteEdge ψ).edge := by
  have := animatedAlgebras.quasicategory k
  have hin : InnerFibration (animatedAlgebras.piZero k) := innerFibration_of_quasicategory_nerve _
  obtain ⟨t, e, ht, hco, huniv⟩ := exists_isCoCartesianEdge_invertsUniversally hT R
    ((discreteRingIso R).inv.hom r)
  obtain ⟨T, j, hj⟩ := exists_edge_ofAlgebraFunctor_of_isTruncated ht
  obtain ⟨j', hj', -⟩ := exists_inverse_edge hj
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (animatedAlgebras k))
      e.toTruncated ≫ Truncated.HomotopyCategory.homMk j'.toTruncated)
  obtain ⟨ψ, hψ⟩ := exists_homMk_eq_discreteEdge d
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff e j' (discreteEdge ψ)).2 (hψ.trans hd).symm
  exact ⟨T, ψ, invertsUniversally_of_edgeMap hj' (edgeMap_comp _ s) huniv,
    isCoCartesianEdge_of_compStruct hin s hco (isCoCartesianEdge_piZero_of_isInvertibleEdge hj')⟩

/-- **Localisations of discrete algebras.**  The map of discrete algebras of a localisation at one
element is coCartesian over `π₀`. -/
theorem isCoCartesianEdge_discreteEdge_localisation
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {R S : CommAlgCat.{u} k} {φ : R ⟶ S} {r : R}
    (hφ : InvertsUniversally φ r) :
    IsCoCartesianEdge (animatedAlgebras.piZero k) (discreteEdge φ).edge := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨T, ψ, hψ, hc⟩ := exists_discreteEdge_isCoCartesianEdge hT R r
  obtain ⟨a, b, ha, hab, hba⟩ := hψ.exists_isIso hφ
  have : IsIso a := ⟨b, hab, hba⟩
  exact isCoCartesianEdge_of_compStruct (innerFibration_of_quasicategory_nerve _)
    (((nerve.nonempty_compStruct_iff ψ a φ).2 ha).some.map (animatedAlgebras.ofAlgebraFunctor k))
    hc (isCoCartesianEdge_piZero_of_isInvertibleEdge
      ((isInvertibleEdge_edgeMk_of_isIso a).map (animatedAlgebras.ofAlgebraFunctor k)))

end DerivedGeometry
