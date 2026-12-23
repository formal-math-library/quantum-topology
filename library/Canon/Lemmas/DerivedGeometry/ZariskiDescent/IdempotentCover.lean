import Canon.Lemmas.DerivedGeometry.MappingPrestack.ProductCriterion
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnionComparison
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.IdempotentClasses
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.Localisations
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.ProductShapeNerve
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.ZeroCover

/-!
# Descent along covers by complementary idempotents

An idempotent `e` of `π₀` of an animated algebra makes it the product of its localisations at `e`
and at `1 - e`, so maps into a derived stack descend to the sieve of the arrows that invert one of
the two.

## Main results

* `DerivedGeometry.exists_coneDiagram`: diagrams of the shape of a product in a slice.
* `DerivedGeometry.restricts_unitArrows_of_isIdempotentElem`: the descent.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat InfinityCat.LeftLocalization
open MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace DerivedGeometry

/-- A strongly initial vertex and any vertices form a diagram of the shape of a product cone. -/
theorem exists_coneDiagram {X : SSet.{u + 1}} {v : X _⦋0⦌} (hv : IsStronglyInitial v) {n : ℕ}
    (x : ULift.{u + 1} (Fin n) → X _⦋0⦌) :
    ∃ σ : nerve (ProductShape.{u} n)ᵒᵖ ⟶ X, σ.app _ (coneVertex n) = v ∧
      ∀ i, σ.app _ (factorVertex i) = x i := by
  classical
  let m : (nerve (ProductShape.{u} n)ᵒᵖ : SSet.{u + 1}) _⦋0⦌ → X _⦋0⦌ := fun b =>
    if h : ∃ i, b = factorVertex i then x h.choose else v
  have hne : ∀ i : ULift.{u + 1} (Fin n), coneVertex n ≠ factorVertex i := fun i h => by
    have := congrArg (fun z : ComposableArrows (ProductShape.{u} n)ᵒᵖ 0 => (z.obj 0).unop) h
    cases this
  have hmv : m (coneVertex n) = v := dif_neg fun ⟨i, hi⟩ => hne i hi
  have hmx : ∀ i, m (factorVertex i) = x i := fun i => by
    have h : ∃ j, factorVertex i = factorVertex j := ⟨i, rfl⟩
    refine (dif_pos h).trans (congrArg x ?_)
    refine congrArg Discrete.as (a₁ := Discrete.mk h.choose) (a₂ := Discrete.mk i)
      (WithTerminal.of.inj ?_)
    exact (congrArg (fun z : ComposableArrows (ProductShape.{u} n)ᵒᵖ 0 => (z.obj 0).unop)
      h.choose_spec).symm
  obtain ⟨f, hf⟩ := exists_hom_vertexSubcomplex m
  let π : X ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from X
  obtain ⟨F, hF, -⟩ := IsInitialOver.exists_extension (π := π) (vertexSubcomplex _)
    mem_vertexSubcomplex f (SSet.stdSimplex.isTerminalObj₀.from _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) fun j b _ hb => by
      have e : (nerve (ProductShape.{u} n)ᵒᵖ : SSet.{u + 1}).map
          (SimplexCategory.const ⦋0⦌ ⦋j + 1⦌ 0).op b = coneVertex n := by
        by_contra h
        exact hb (mem_vertexSubcomplex_productShape b h)
      intro l τ u _ hτ
      obtain ⟨t, ht⟩ := hv l τ (hτ.trans ((hf _).trans ((congrArg m e).trans hmv)))
      exact ⟨t, ht, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hFm : ∀ b, F.app _ b = m b := fun b => (ConcreteCategory.congr_hom (NatTrans.congr_app hF _)
    ⟨b, mem_vertexSubcomplex b⟩).trans (hf b)
  exact ⟨F, (hFm _).trans hmv, fun i => (hFm _).trans (hmx i)⟩

variable {k : Type u} [CommRing k] [Algebra ℚ k] {W : Over (animatedAlgebras k)}

omit [Algebra ℚ k] in
/-- Whether a ring map splits off an element along an edge depends only on the simplex. -/
theorem splitsOff_edgeMap_congr {s t t' : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge s t)
    (e' : SSet.Edge s t') (h : e.edge = e'.edge)
    (r : pointRing (animatedAlgebras.piZero k) (𝟙 _) s) :
    SplitsOff (edgeMap (animatedAlgebras.piZero k) e).hom.toRingHom r ↔
      SplitsOff (edgeMap (animatedAlgebras.piZero k) e').hom.toRingHom r := by
  obtain rfl : t = t' := e.tgt_eq.symm.trans
    ((congrArg ((animatedAlgebras k).δ 0) h).trans e'.tgt_eq)
  rw [SSet.Edge.ext h]

omit [Algebra ℚ k] in
/-- An arrow inverts a family of one element when it inverts the element. -/
private theorem mem_unitArrows_one {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
    {s : B _⦋0⦌} (r : pointRing π (𝟙 B) s) (a : (slice s) _⦋0⦌) :
    a ∈ unitArrows π ![r] ↔ IsUnit ((edgeMap π (sliceEdge a)).hom r) :=
  Fin.exists_fin_one

omit [Algebra ℚ k] in
/-- The arrows inverting one of two elements. -/
private theorem unitArrows_two {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
    {s : B _⦋0⦌} (r r' : pointRing π (𝟙 B) s) :
    unitArrows π ![r, r'] = unitArrows π ![r] ∪ unitArrows π ![r'] :=
  Set.ext fun a => Fin.exists_fin_two.trans
    (or_congr (mem_unitArrows_one π r a).symm (mem_unitArrows_one π r' a).symm)

omit [Algebra ℚ k] in
/-- The arrows inverting both of two complementary idempotents, for any algebras over a base. -/
private theorem unitArrows_inter {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
    {s : B _⦋0⦌} {e : pointRing π (𝟙 B) s} (he : IsIdempotentElem e) :
    unitArrows π ![e] ∩ unitArrows π ![1 - e] = unitArrows π ![0] := by
  refine Set.ext fun a => Iff.trans (and_congr (mem_unitArrows_one π e a)
    (mem_unitArrows_one π (1 - e) a)) (Iff.trans ?_ (mem_unitArrows_one π 0 a).symm)
  generalize (edgeMap π (sliceEdge a)).hom = φ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hu := h.1.mul h.2
    rwa [← map_mul, mul_sub, mul_one, he, sub_self] at hu
  · rw [map_zero] at h
    have := isUnit_zero_iff.1 h
    have := subsingleton_of_zero_eq_one this
    exact ⟨isUnit_of_subsingleton _, isUnit_of_subsingleton _⟩

omit [Algebra ℚ k] in
/-- The arrows inverting both of two complementary idempotents are those inverting zero. -/
theorem unitArrows_inter_of_isIdempotentElem {s : (animatedAlgebras k) _⦋0⦌}
    {e : pointRing (animatedAlgebras.piZero k) (𝟙 _) s} (he : IsIdempotentElem e) :
    unitArrows (animatedAlgebras.piZero k) ![e] ∩ unitArrows (animatedAlgebras.piZero k) ![1 - e] =
      unitArrows (animatedAlgebras.piZero k) ![0] :=
  unitArrows_inter (animatedAlgebras.piZero k) he

/-- The arrows inverting an idempotent have a strongly initial one, an étale arrow that splits
off the idempotent on `π₀`. -/
theorem exists_splitting_arrow (hT : InfinityCat.IsEquivalence (toAnimated k))
    (s : (animatedAlgebras k) _⦋0⦌) {r : pointRing (animatedAlgebras.piZero k) (𝟙 _) s}
    (hr : IsIdempotentElem r) :
    ∃ (a : (slice s) _⦋0⦌) (ha : a ∈ unitArrows (animatedAlgebras.piZero k) ![r]),
      animatedAlgebras.IsEtale (sliceEdge a).edge ∧
      SplitsOff (edgeMap (animatedAlgebras.piZero k) (sliceEdge a)).hom.toRingHom r ∧
      IsStronglyInitial (X := (fullSubcomplex (slice s)
          (unitArrows (animatedAlgebras.piZero k) ![r]) : SSet.{u + 1}))
        ⟨a, (vertex_mem_fullSubcomplex_iff _).2 ha⟩ := by
  have := animatedAlgebras.quasicategory k
  have := innerFibration_of_quasicategory_nerve (animatedAlgebras.piZero k)
  obtain ⟨t, ε, hε, hl, hu, huniv⟩ := exists_localisation_edge hT s r
  obtain ⟨a, ha, hae, hai⟩ := exists_isStronglyInitial_unitArrows (animatedAlgebras.piZero k) ε
    (animatedAlgebras.isCoCartesianEdge_of_isEtale hT hε) r hu huniv
  exact ⟨a, ha, hae ▸ hε, (splitsOff_edgeMap_congr _ ε hae _).2 (splitsOff_of_away hr hl), hai⟩

omit [Algebra ℚ k] in
/-- Splitting off passes back along an isomorphism of algebras. -/
theorem splitsOff_of_isIso_comp {X Y Z : CommAlgCat.{u} k} (a : X ⟶ Y) (ha : IsIso a) (f : Y ⟶ Z)
    {g : X ⟶ Z} (h : a ≫ f = g) {r : X} (hg : SplitsOff g.hom.toRingHom r) :
    SplitsOff f.hom.toRingHom (a.hom r) := by
  subst h
  let A := (CommAlgCat.algEquivOfIso (asIso a)).toRingEquiv
  refine SplitsOff.of_equiv (ψ := (a ≫ f).hom.toRingHom) A.symm (RingEquiv.refl _)
    (fun x => congrArg f.hom (A.apply_symm_apply x).symm) ?_
  rwa [show A.symm (a.hom r) = r from A.symm_apply_apply r]

omit [Algebra ℚ k] in
/-- An edge of a slice from an invertible arrow to an étale one ends in an étale edge that splits
off what the arrow does. -/
theorem isEtale_and_splitsOff_of_edge {s : (animatedAlgebras k) _⦋0⦌} {c b : (slice s) _⦋0⦌}
    (ε : SSet.Edge c b) (hc : InfinityCat.IsInvertibleEdge (sliceEdge c))
    (hb : animatedAlgebras.IsEtale (sliceEdge b).edge)
    {r : pointRing (animatedAlgebras.piZero k) (𝟙 _) s}
    (hr : SplitsOff (edgeMap (animatedAlgebras.piZero k) (sliceEdge b)).hom.toRingHom r) :
    animatedAlgebras.IsEtale (ε.map (sliceEnd s)).edge ∧
      SplitsOff (edgeMap (animatedAlgebras.piZero k) (ε.map (sliceEnd s))).hom.toRingHom
        ((edgeMap (animatedAlgebras.piZero k) (sliceEdge c)).hom r) := by
  have := animatedAlgebras.quasicategory k
  refine ⟨?_, ?_⟩
  · obtain ⟨u⟩ := nonempty_compStruct_upper ε
    obtain ⟨l⟩ := nonempty_compStruct_lower ε
    have := (InfinityCat.isInvertibleEdge_iff_isIso_class _).1 hc
    obtain ⟨i, hi⟩ := TwoCells.exists_homMk_eq (inv (homotopyHom (sliceEdge c)))
    refine animatedAlgebras.IsEtale.of_homMk_eq (i := i) (j := SSet.Edge.id _)
      ((InfinityCat.isInvertibleEdge_iff_isIso_class i).2 (hi ▸ inferInstance))
      (InfinityCat.isInvertibleEdge_id _) ?_ hb
    have h₁ : homotopyHom (sliceEdge c) ≫ homotopyHom (ε.map (sliceEnd s)) =
        homotopyHom (sliceDiagonal ε) :=
      SSet.Truncated.HomotopyCategory.homMk_comp_homMk u.toTruncated
    have h₂ : homotopyHom (SSet.Edge.id s) ≫ homotopyHom (sliceEdge b) =
        homotopyHom (sliceDiagonal ε) :=
      SSet.Truncated.HomotopyCategory.homMk_comp_homMk l.toTruncated
    have hid : ∀ x : (animatedAlgebras k) _⦋0⦌, homotopyHom (SSet.Edge.id x) = 𝟙 _ :=
      fun x => SSet.Truncated.HomotopyCategory.homMk_id _
    change homotopyHom (ε.map (sliceEnd s)) =
      homotopyHom i ≫ homotopyHom (sliceEdge b) ≫ homotopyHom (SSet.Edge.id _)
    rw [hid, Category.id_comp] at h₂
    rw [hid, Category.comp_id, show homotopyHom i = inv (homotopyHom (sliceEdge c)) from hi,
      IsIso.eq_inv_comp, h₁, h₂]
  · have hi : IsIso (edgeMap (animatedAlgebras.piZero k) (sliceEdge c)) :=
      (isInvertibleEdge_iff_isIso_homEquiv
        ((sliceEdge c).map (𝟙 _ ≫ animatedAlgebras.piZero k))).1 (hc.map _)
    refine splitsOff_of_isIso_comp _ hi _ (edgeMap_sliceEdge_comp _ ε) ?_
    exact hr

omit [Algebra ℚ k] in
/-- Two legs that split off complementary elements make a bijection onto the values on the
factors. -/
theorem bijective_legs_of_splitsOff {X Y : SSet.{u + 1}}
    (σ : nerve (ProductShape.{u} 2)ᵒᵖ ⟶ X) (q : X ⟶ Y) (J : Y ⟶ nerve (CommAlgCat.{u} k))
    {x y : (nerveEquiv (J.app _ (q.app _ (σ.app _ (coneVertex 2)))) : CommAlgCat.{u} k)}
    (h₀ : SplitsOff (nerve.homEquiv ((((coneLeg ⟨0⟩).map σ).map q).map
        J)).hom.toRingHom x)
    (h₁ : SplitsOff (nerve.homEquiv ((((coneLeg ⟨1⟩).map σ).map q).map
        J)).hom.toRingHom y)
    (hy : y = 1 - x) :
    Function.Bijective fun z (i : ULift.{u + 1} (Fin 2)) =>
      (nerve.homEquiv ((nerve.edgeMk (WithTerminal.starTerminal.from
        (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} 2)).op).map
          ((σ ≫ q) ≫ J))).hom z := by
  subst hy
  obtain ⟨hi, hs⟩ := bijective_prod_of_splitsOff h₀ h₁
  refine ⟨fun z w h => hi (Prod.ext (congrFun h ⟨0⟩) (congrFun h ⟨1⟩)), fun v => ?_⟩
  obtain ⟨z, hz⟩ := hs (v ⟨0⟩, v ⟨1⟩)
  refine ⟨z, funext fun i => ?_⟩
  obtain ⟨i⟩ := i
  fin_cases i
  exacts [congrArg Prod.fst hz, congrArg Prod.snd hz]

omit [Algebra ℚ k] in
/-- The map of algebras of an edge is that of its image in the nerve. -/
theorem splitsOff_edgeMap_iff {B : SSet.{u + 1}} (J : B ⟶ nerve (CommAlgCat.{u} k)) {a b : B _⦋0⦌}
    (ε : SSet.Edge a b) (r : pointRing J (𝟙 B) a) :
    SplitsOff (edgeMap J ε).hom.toRingHom r ↔
      SplitsOff (nerve.homEquiv (ε.map J)).hom.toRingHom r :=
  Iff.rfl

/-- Flat legs that split off complementary idempotents make a product. -/
theorem isProductDiagram_of_splitsOff (hT : InfinityCat.IsEquivalence (toAnimated k))
    {X : SSet.{u + 1}} (σ : nerve (ProductShape.{u} 2)ᵒᵖ ⟶ X) (q : X ⟶ animatedAlgebras k)
    {e e' : pointRing (animatedAlgebras.piZero k) (𝟙 _) (q.app _ (σ.app _ (coneVertex 2)))}
    (he : IsIdempotentElem e) (he' : e' = 1 - e)
    (hflat : ∀ i, animatedAlgebras.IsFlat (((coneLeg i).map σ).map q).edge)
    (hsplit₀ : SplitsOff (nerve.homEquiv ((((coneLeg ⟨0⟩).map σ).map q).map
        (animatedAlgebras.piZero k))).hom.toRingHom e)
    (hsplit₁ : SplitsOff (nerve.homEquiv ((((coneLeg ⟨1⟩).map σ).map q).map
        (animatedAlgebras.piZero k))).hom.toRingHom e') :
    IsProductDiagram (σ ≫ q) := by
  subst he'
  refine (isProductDiagram_iff_bijective_classes hT (σ ≫ q)).2 fun m => ?_
  let c := ((animatedAlgebras.sphereConstants m
    (q.app _ (σ.app _ (coneVertex 2)))).app (0 : Fin 1)).hom
  exact bijective_legs_of_splitsOff σ q _
    (animatedAlgebras.splitsOff_classesMap m _ (hflat ⟨0⟩) he hsplit₀)
    (animatedAlgebras.splitsOff_classesMap m _ (hflat ⟨1⟩) he.one_sub hsplit₁)
    ((map_sub c 1 e).trans (congrArg (· - c e) (map_one c)))

omit [Algebra ℚ k] in
/-- An edge from an invertible arrow to an étale one under a map into a slice. -/
theorem isEtale_and_splitsOff_of_map {X : SSet.{u + 1}} {s : (animatedAlgebras k) _⦋0⦌}
    (σ : X ⟶ slice s) {v w : X _⦋0⦌} (ε : SSet.Edge v w)
    (hv : InfinityCat.IsInvertibleEdge (sliceEdge (σ.app _ v))) {b : (slice s) _⦋0⦌}
    (hw : σ.app _ w = b) (hb : animatedAlgebras.IsEtale (sliceEdge b).edge)
    {r : pointRing (animatedAlgebras.piZero k) (𝟙 _) s}
    (hr : SplitsOff (edgeMap (animatedAlgebras.piZero k) (sliceEdge b)).hom.toRingHom r) :
    animatedAlgebras.IsEtale ((ε.map σ).map (sliceEnd s)).edge ∧
      SplitsOff (edgeMap (animatedAlgebras.piZero k) ((ε.map σ).map (sliceEnd s))).hom.toRingHom
        ((edgeMap (animatedAlgebras.piZero k) (sliceEdge (σ.app _ v))).hom r) := by
  subst hw
  exact isEtale_and_splitsOff_of_edge _ hv hb hr

/-- A diagram of arrows out of a point from an invertible one to étale ones that split off
complementary idempotents ends in a product. -/
theorem isProductDiagram_comp_sliceEnd (hT : InfinityCat.IsEquivalence (toAnimated k))
    {s : (animatedAlgebras k) _⦋0⦌} (σ : nerve (ProductShape.{u} 2)ᵒᵖ ⟶ slice s)
    {e : pointRing (animatedAlgebras.piZero k) (𝟙 _) s} (he : IsIdempotentElem e)
    (hv : InfinityCat.IsInvertibleEdge (sliceEdge (σ.app _ (coneVertex 2))))
    {a₁ a₂ : (slice s) _⦋0⦌} (h₁ : σ.app _ (factorVertex ⟨0⟩) = a₁)
    (h₂ : σ.app _ (factorVertex ⟨1⟩) = a₂) (he₁ : animatedAlgebras.IsEtale (sliceEdge a₁).edge)
    (hs₁ : SplitsOff (edgeMap (animatedAlgebras.piZero k) (sliceEdge a₁)).hom.toRingHom e)
    (he₂ : animatedAlgebras.IsEtale (sliceEdge a₂).edge)
    (hs₂ : SplitsOff (edgeMap (animatedAlgebras.piZero k) (sliceEdge a₂)).hom.toRingHom (1 - e)) :
    IsProductDiagram (σ ≫ sliceEnd s) := by
  have l₁ := isEtale_and_splitsOff_of_map σ (coneLeg ⟨0⟩) hv h₁ he₁ hs₁
  have l₂ := isEtale_and_splitsOff_of_map σ (coneLeg ⟨1⟩) hv h₂ he₂ hs₂
  rw [map_sub, map_one] at l₂
  let E := (edgeMap (animatedAlgebras.piZero k)
    (sliceEdge (σ.app _ (coneVertex 2)))).hom e
  have hE : IsIdempotentElem E := he.map (edgeMap (animatedAlgebras.piZero k)
    (sliceEdge (σ.app _ (coneVertex 2)))).hom
  refine isProductDiagram_of_splitsOff hT σ (sliceEnd s) (e := E) (e' := 1 - E) hE rfl
    (fun i => ?_) ((splitsOff_edgeMap_iff _ _ _).1 l₁.2) ((splitsOff_edgeMap_iff _ _ _).1 l₂.2)
  obtain ⟨⟨i, hi⟩⟩ := i
  match i, hi with
  | 0, _ => exact l₁.1.1
  | 1, _ => exact l₂.1.1

/-- **Descent along complementary idempotents.** -/
theorem restricts_unitArrows_of_isIdempotentElem (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hW : IsDerivedStack W) (s : (animatedAlgebras k) _⦋0⦌)
    {e : pointRing (animatedAlgebras.piZero k) (𝟙 _) s} (he : IsIdempotentElem e) :
    Restricts (subι (sliceEnd s)
      (fullSubcomplex _ (unitArrows (animatedAlgebras.piZero k) ![e, 1 - e]))) W := by
  have := animatedAlgebras.quasicategory k
  have := fun {A : SSet.{u + 1}} (g : A ⟶ animatedAlgebras k) ↦ hW.1.kanComplex_mapOver g
  -- the initial arrows and the diagram on them
  obtain ⟨c, hc, hce, hci⟩ := exists_isStronglyInitial_slice (animatedAlgebras.piZero k) s
  obtain ⟨a₁, ha₁, hea₁, hsa₁, hia₁⟩ := exists_splitting_arrow hT s he
  obtain ⟨a₂, ha₂, hea₂, hsa₂, hia₂⟩ := exists_splitting_arrow hT s he.one_sub
  obtain ⟨a₀, ha₀, -, hsa₀, hia₀⟩ := exists_splitting_arrow hT s
    (IsIdempotentElem.zero (M₀ := pointRing (animatedAlgebras.piZero k) (𝟙 _) s))
  obtain ⟨σ, hσc, hσa⟩ := exists_coneDiagram hci fun i : ULift.{u + 1} (Fin 2) => ![a₁, a₂] i.down
  have hσi : InfinityCat.IsInvertibleEdge (sliceEdge (σ.app _ (coneVertex 2))) := by
    rw [hσc]
    exact isInvertibleEdge_of_edge_eq hce.symm (InfinityCat.isInvertibleEdge_id s)
  have hσ₁ : σ.app _ (factorVertex ⟨0⟩) = a₁ := hσa ⟨0⟩
  have hσ₂ : σ.app _ (factorVertex ⟨1⟩) = a₂ := hσa ⟨1⟩
  have hF := isProductDiagram_comp_sliceEnd hT σ he hσi hσ₁ hσ₂ hea₁ hsa₁ hea₂ hsa₂
  -- the comparison
  let P₁ := unitArrows (animatedAlgebras.piZero k) ![e]
  let P₂ := unitArrows (animatedAlgebras.piZero k) ![1 - e]
  have hu : unitArrows (animatedAlgebras.piZero k) ![e, 1 - e] = P₁ ∪ P₂ :=
    unitArrows_two (animatedAlgebras.piZero k) e (1 - e)
  let Q : Fin 2 → Set ((nerve (ProductShape.{u} 2)ᵒᵖ : SSet.{u + 1}) _⦋0⦌) := fun i =>
    {factorVertex ⟨i⟩}
  have hQ : ∀ i {v w : (nerve (ProductShape.{u} 2)ᵒᵖ : SSet.{u + 1}) _⦋0⦌},
      SSet.Edge v w → v ∈ Q i → w ∈ Q i := fun i v w ε hv => by
    have := eq_of_hom_incl (i := (⟨i⟩ : ULift.{u + 1} (Fin 2)))
      (eqToHom (congrArg (fun z : ComposableArrows _ 0 => z.obj 0) hv).symm ≫ nerve.homEquiv ε)
    exact ComposableArrows.ext₀ this
  have hQP₁ : ∀ z ∈ Q 0, σ.app _ z ∈ P₁ := fun z hz => by
    rw [Set.mem_singleton_iff.1 hz, hσ₁]
    exact ha₁
  have hQP₂ : ∀ z ∈ Q 1, σ.app _ z ∈ P₂ := fun z hz => by
    rw [Set.mem_singleton_iff.1 hz, hσ₂]
    exact ha₂
  have hpt : ∀ i, IsStronglyInitial
      (X := (fullSubcomplex (nerve (ProductShape.{u} 2)ᵒᵖ) (Q i) : SSet.{u + 1}))
      ⟨factorVertex ⟨i⟩, (vertex_mem_fullSubcomplex_iff _).2 rfl⟩ := fun i n τ _ => by
    refine ⟨SSet.Subcomplex.lift (SSet.const (factorVertex ⟨i⟩)) (range_le_fullSubcomplex _
      fun y => (SSet.InitialVertex.const_app_zero _ _ : _ = factorVertex ⟨i⟩)), ?_⟩
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_)
    have h := (τ.app d z).2 (SimplexCategory.const ⦋0⦌ d.unop 0)
    exact (eq_map_const_of_first (τ.app d z).1
      (congrArg (fun w : ComposableArrows _ 0 => w.obj 0) (Set.mem_singleton_iff.1 h))).symm
  rw [hu]
  refine (restricts_union_iff_of_comparison hW.1 (sliceEnd s) σ
    (mem_unitArrows_of_edge (animatedAlgebras.piZero k))
    (mem_unitArrows_of_edge (animatedAlgebras.piZero k)) (hQ 0) (hQ 1) hQP₁ hQP₂ ?_ ?_ ?_ ?_).2 ?_
  · refine isWeakEquivalence_precomp_of_isStronglyInitial hW.1 σ rfl (v := coneVertex 2) ?_
      (hσc.symm ▸ hci)
    exact fun n τ hτ => nerve_boundary_extension_of_isInitial
      (WithTerminal.starTerminal.op : IsInitial (op (WithTerminal.star : ProductShape.{u} 2)))
      n τ hτ
  · have e : (fullMap σ hQP₁).app _ ⟨factorVertex ⟨0⟩, (vertex_mem_fullSubcomplex_iff _).2 rfl⟩ =
        ⟨a₁, (vertex_mem_fullSubcomplex_iff _).2 ha₁⟩ := Subtype.ext hσ₁
    refine isWeakEquivalence_precomp_of_isStronglyInitial hW.1 _ _ (hpt 0) ?_
    rw [e]
    exact hia₁
  · have e : (fullMap σ hQP₂).app _ ⟨factorVertex ⟨1⟩, (vertex_mem_fullSubcomplex_iff _).2 rfl⟩ =
        ⟨a₂, (vertex_mem_fullSubcomplex_iff _).2 ha₂⟩ := Subtype.ext hσ₂
    refine isWeakEquivalence_precomp_of_isStronglyInitial hW.1 _ _ (hpt 1) ?_
    rw [e]
    exact hia₂
  · have : IsEmpty
        ((fullSubcomplex (nerve (ProductShape.{u} 2)ᵒᵖ) (Q 0 ∩ Q 1) : SSet.{u + 1}) _⦋0⦌) :=
      ⟨fun z => by
        have hz := (vertex_mem_fullSubcomplex_iff _).1 z.2
        have e := congrArg (fun w : ComposableArrows (ProductShape.{u} 2)ᵒᵖ 0 => (w.obj 0).unop)
          ((Set.mem_singleton_iff.1 hz.1).symm.trans (Set.mem_singleton_iff.1 hz.2))
        exact (by decide : (0 : Fin 2) ≠ 1)
          (congrArg (fun i => i.as.down) (WithTerminal.of.inj e))⟩
    have hI := unitArrows_inter_of_isIdempotentElem he
    revert hia₀
    revert ha₀
    rw [← hI]
    intro ha₀ hia₀
    refine isWeakEquivalence_precomp_of_isEmpty hW hia₀ ?_ _ _
    refine subsingleton_of_zero_eq_one ?_
    exact (map_zero _).symm.trans hsa₀.2.1
  · -- the product
    have hu' : ∀ v, v ∈ Q 0 ∪ Q 1 ↔ ∃ i, v = factorVertex i := fun v =>
      ⟨fun h => h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩, fun ⟨⟨i⟩, h⟩ => by
        fin_cases i
        exacts [Or.inl h, Or.inr h]⟩
    obtain ⟨j, hj, hjι⟩ := exists_iso_factors hu'
    let R := fullSubcomplex (nerve (ProductShape.{u} 2)ᵒᵖ) (Q 0 ∪ Q 1)
    let incl := nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin 2)))).op
    have : Mono incl := by
      rw [show incl = j ≫ R.ι from hjι.symm]
      infer_instance
    have : Mono (Over.homMk incl rfl : Over.mk (incl ≫ σ ≫ sliceEnd s) ⟶
        Over.mk (σ ≫ sliceEnd s)).left := this
    have hrest := CobordismLow.isWeakEquivalence_of_rlp fun a _ ↦
      ((SSet.isLocalAlong_iff_restricts _ hW.1).1 (hW.2.1 2 _ hF)) a
        (MorphismProperty.monomorphisms.infer_property a)
    have : Fibration (restr (subι (σ ≫ sliceEnd s) R) W) := hW.1.fibration_precomp R.ι rfl
    refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
      (p := restr (subι (σ ≫ sliceEnd s) R) W) ?_
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (g := mapOver.precomp j (show j ≫ R.ι ≫ σ ≫ sliceEnd s = incl ≫ σ ≫ sliceEnd s by
        rw [reassoc_of% hjι]) W.hom)
      (isWeakEquivalence_precomp_leftAnodyne hW.1 j
        (fun _ _ q _ => HasLiftingProperty.of_left_iso j q) _) ?_
    rw [SSet.ArrowRetraction.precomp_comp,
      precomp_congr (show j ≫ (subι (σ ≫ sliceEnd s) R).left = incl from hjι) _ rfl]
    exact hrest

end DerivedGeometry
