import Canon.DerivedGeometry.Ran.Sanity
import Canon.LanglandsStatement.LocalSystem.Sanity
import Canon.LanglandsStatement.RanPrestack.Sanity
import Canon.Lemmas.FurtherTheory.RestrictionOnPointCurve
import Canon.Lemmas.SatakeTheory.Tori.Characters.RestrictedValues

/-!
# Tests of the restriction of local systems to neighbourhoods of points

The points of `Maps(X_dR, W) × (X^ι)_dR` are the pairs `(L, x)` of a local system and a tuple of
points.

* A map of labels `φ` sends `(L, x)` to `(L, x ∘ φ)`, which is functorial; swapping two labels
  changes the pair of `0` and `1` on the line, and a surjection gives the embedding of the `(L, y)`
  where `y` has equal entries at labels with the same image.  The map is the base change of the
  diagonal of the powers, and along surjections the colimit is `Maps(X_dR, W) × Ran(X)`.
* The restriction of `L` to the neighbourhood `D_x` keeps the tuple `x` and has the value `L p` at
  each point `p` of `D_x`, also for families and at points `p` that are no entries of `x`; it is the
  restriction of the map `ev` over `Ran(X)` and commutes with the diagonals.
* Over distinct rational points it is the family of values `L (x i)`; the constant local system of a
  `G`-torsor restricts to the constant map to `pt/G`; on `Spec k`, and with values in the point, the
  restriction is an isomorphism; without labels it is not surjective.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
open LanglandsStatement.RanPrestackSanity

namespace LanglandsStatement.RanEvaluationSanity

section PairVertex

variable {S T B : SSet.{u}} {p : S ⟶ B} {q : T ⟶ B}

/-- Two vertices over one vertex, as a vertex of the fibre product. -/
def pairVertex (s : S _⦋0⦌) (t : T _⦋0⦌) (h : p.app _ s = q.app _ t) : (pullback p q) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm s) (SSet.yonedaEquiv.symm t)
    (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg (p.app _) (Equiv.apply_symm_apply _ s)).trans (h.trans
        ((congrArg (q.app _) (Equiv.apply_symm_apply _ t)).symm.trans
          (SSet.yonedaEquiv_comp _ _).symm))))))

theorem fst_pairVertex (s : S _⦋0⦌) (t : T _⦋0⦌) (h : p.app _ s = q.app _ t) :
    (pullback.fst p q).app _ (pairVertex s t h) = s :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans (Equiv.apply_symm_apply _ s))

theorem snd_pairVertex (s : S _⦋0⦌) (t : T _⦋0⦌) (h : p.app _ s = q.app _ t) :
    (pullback.snd p q).app _ (pairVertex s t h) = t :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ _)).trans (Equiv.apply_symm_apply _ t))

theorem vertex_eq_pairVertex (v : (pullback p q) _⦋0⦌) {s : S _⦋0⦌} {t : T _⦋0⦌}
    (h : p.app _ s = q.app _ t) (hs : (pullback.fst p q).app _ v = s)
    (ht : (pullback.snd p q).app _ v = t) : v = pairVertex s t h := by
  refine SSet.yonedaEquiv.symm.injective ((pullback.hom_ext ?_ ?_).trans
    (Equiv.symm_apply_apply _ _).symm) <;> refine SSet.yonedaEquiv.injective ?_
  · exact (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ v)).trans
      (hs.trans ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans
        (Equiv.apply_symm_apply _ s)).symm))
  · exact (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ v)).trans
      (ht.trans ((congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ _)).trans
        (Equiv.apply_symm_apply _ t)).symm))

end PairVertex

variable {k : Type u} [CommRing k]

/-- The points of a prestack over all animated algebras. -/
abbrev Points (Y : Prestack k) : Type (u + 1) :=
  Y.points _⦋0⦌

/-- The image of a point under a map of prestacks. -/
abbrev image {Y Z : Prestack k} (f : Y ⟶ Z) (y : Points Y) : Points Z :=
  (Prestack.Hom.points f).app _ y

/-- The points of `X` over the reduced components of the algebra of a point of a prestack. -/
abbrev PointOver (X : Over (Spec (CommRingCat.of k))) {Y : Prestack k} (y : Points Y) : Type u :=
  (algSpec (CommRingCat.of k)).obj (op (RanPrestackSanity.reducedAlgebra (Y.proj.app _ y))) ⟶ X

variable {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {ι κ μ : Type u}

/-! ### Pairs of a local system and a tuple -/

/-- The point `(L, x)` of `Maps(X_dR, W) × (X^ι)_dR`: a local system `L` and a tuple `x`. -/
def withTuple (L : Points (localSystems X W)) (x : ι → PointOver X L) :
    Points (localSystemsWithTuples X W ι) :=
  pairVertex (p := (localSystems X W).proj) (q := (tuplesDeRham X ι).proj) L
    (tuplePoint X _ x) (fst_elementsOverMk _ _ _).symm

/-- A pair keeps its local system. -/
theorem forgetTuple_withTuple (L : Points (localSystems X W)) (x : ι → PointOver X L) :
    image (forgetTuple X W ι) (withTuple L x) = L :=
  fst_pairVertex _ _ _

/-- A pair determines its tuple. -/
theorem withTuple_injective (L : Points (localSystems X W)) :
    Function.Injective (withTuple (ι := ι) L) := by
  intro x y h
  have h' := (snd_pairVertex _ _ _).symm.trans ((congrArg
    ((pullback.snd (localSystems X W).proj (tuplesDeRham X ι).proj).app _) h).trans
      (snd_pairVertex _ _ _))
  exact congrArg ULift.down (elementsOverMk_injective _ h')

/-- Every point is such a pair, in one way. -/
theorem existsUnique_withTuple (Q : Points (localSystemsWithTuples X W ι)) :
    ∃! p : Σ L : Points (localSystems X W), ι → PointOver X L, withTuple p.1 p.2 = Q := by
  have hQ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := (localSystems X W).proj) (g := (tuplesDeRham X ι).proj)) (op ⦋0⦌)) Q
  obtain ⟨σ, a, h⟩ := exists_elementsOverMk (animatedAlgebras.reducedPiZero k)
    (F := tupleFunctor X ι) ((pullback.snd (localSystems X W).proj (tuplesDeRham X ι).proj).app _ Q)
  obtain rfl : σ = (localSystems X W).proj.app _
      ((pullback.fst (localSystems X W).proj (tuplesDeRham X ι).proj).app _ Q) :=
    (fst_elementsOverMk _ _ _).symm.trans ((congrArg ((tuplesDeRham X ι).proj.app _) h.symm).trans
      hQ.symm)
  have hp : Q = withTuple ((pullback.fst (localSystems X W).proj (tuplesDeRham X ι).proj).app _ Q)
      a.down :=
    vertex_eq_pairVertex _ _ rfl h
  refine ⟨⟨_, a.down⟩, hp.symm, ?_⟩
  rintro ⟨L, x⟩ hx
  obtain rfl : L = (pullback.fst (localSystems X W).proj (tuplesDeRham X ι).proj).app _ Q :=
    (fst_pairVertex _ _ _).symm.trans (congrArg _ hx)
  exact congrArg (Sigma.mk _) (withTuple_injective _ (hx.trans hp))

/-! ### Maps of labels -/

/-- **Value**: a map of labels composes the tuple with it and keeps the local system. -/
theorem tupleChange_withTuple (φ : ι → κ) (L : Points (localSystems X W)) (x : κ → PointOver X L) :
    image (tupleChange X W φ) (withTuple L x) = withTuple L (x ∘ φ) := by
  have h₁ : Prestack.Hom.points (tupleChange X W φ) ≫
      pullback.fst (localSystems X W).proj (tuplesDeRham X ι).proj =
        pullback.fst (localSystems X W).proj (tuplesDeRham X κ).proj := pullback.lift_fst _ _ _
  have h₂ : Prestack.Hom.points (tupleChange X W φ) ≫
      pullback.snd (localSystems X W).proj (tuplesDeRham X ι).proj =
        pullback.snd (localSystems X W).proj (tuplesDeRham X κ).proj ≫
          Prestack.Hom.points (tuplesDiagonal X φ) := pullback.lift_snd _ _ _
  refine vertex_eq_pairVertex (p := (localSystems X W).proj) (q := (tuplesDeRham X ι).proj) _ _
    ?_ ?_
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) _).trans
      (fst_pairVertex _ _ _)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) _).trans
      ((congrArg _ (snd_pairVertex _ _ _)).trans
        (tuplesDiagonal_tuplePoint φ _ _))

variable (X W) in
/-- The identity of labels gives the identity. -/
theorem tupleChange_identity (ι : Type u) : tupleChange X W (id : ι → ι) = 𝟙 _ :=
  tupleChange_id X W

variable (X W) in
/-- A composite of maps of labels gives the composite. -/
theorem tupleChange_composite (φ : ι → κ) (ψ : κ → μ) :
    tupleChange X W (ψ ∘ φ) = tupleChange X W ψ ≫ tupleChange X W φ :=
  tupleChange_comp X W φ ψ

/-- Swapping two labels changes the pair of the points `0` and `1` of the affine line. -/
theorem exists_tupleChange_swap_ne (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ Q : Points (localSystemsWithTuples (ClassicalLanglands.affineLine k) (Prestack.point k)
        (ULift.{u} Bool)), image (tupleChange _ _ fun i => ⟨!i.down⟩) Q ≠ Q := by
  let X := ClassicalLanglands.affineLine k
  let R : CommAlgCat.{u} k := CommAlgCat.of k k
  have := LocalSystemSanity.isIso_of_point X
  obtain ⟨L, hL⟩ := ((isIso_iff_bijective ((localSystems X (Prestack.point k)).proj.app
    (op ⦋0⦌))).1 inferInstance).2 ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ R))
  have : Nontrivial (RanPrestackSanity.reducedAlgebra ((localSystems _ _).proj.app _ L)) :=
    hL.symm ▸ nontrivial_reducedPiZero_discrete R
  refine ⟨withTuple L fun i => ClassicalLanglands.linePoint (cond i.down 1 0), fun h => ?_⟩
  have h := congrFun (withTuple_injective L ((tupleChange_withTuple _ L _).symm.trans h)) ⟨true⟩
  exact zero_ne_one (ClassicalLanglands.bijective_linePoint.1 h)

variable (X W) in
/-- Along a surjection the map is the embedding of a diagonal: `(L, y)` comes from a point, and then
from one only, if `y` has equal entries at labels with the same image. -/
theorem existsUnique_tupleChange_eq_iff {φ : ι → κ} (hφ : Function.Surjective φ)
    (L : Points (localSystems X W)) (y : ι → PointOver X L) :
    (∃! Q, image (tupleChange X W φ) Q = withTuple L y) ↔ ∀ i j, φ i = φ j → y i = y j := by
  have key : ∀ Q, image (tupleChange X W φ) Q = withTuple L y ↔
      ∃ x : κ → PointOver X L, withTuple L x = Q ∧ y = x ∘ φ := by
    refine fun Q => ⟨fun h => ?_, ?_⟩
    · obtain ⟨⟨L', x⟩, rfl, -⟩ := existsUnique_withTuple Q
      have h' : (⟨L', x ∘ φ⟩ : Σ L : Points (localSystems X W), ι → PointOver X L) = ⟨L, y⟩ :=
        ExistsUnique.unique (existsUnique_withTuple (withTuple L y))
          ((tupleChange_withTuple φ L' x).symm.trans h) rfl
      obtain rfl : L' = L := congrArg Sigma.fst h'
      exact ⟨x, rfl, (eq_of_heq (Sigma.mk.inj h').2).symm⟩
    · rintro ⟨x, rfl, rfl⟩
      exact tupleChange_withTuple φ L x
  constructor
  · rintro ⟨Q, hQ, -⟩ i j h
    obtain ⟨x, -, rfl⟩ := (key Q).1 hQ
    exact congrArg x h
  · intro h
    refine ⟨withTuple L (y ∘ Function.surjInv hφ), (key _).2 ⟨_, rfl, funext fun i =>
      h _ _ (Function.surjInv_eq hφ (φ i)).symm⟩, fun Q hQ => ?_⟩
    obtain ⟨x, rfl, rfl⟩ := (key Q).1 hQ
    exact congrArg (withTuple L) (funext fun j => congrArg x (Function.surjInv_eq hφ j).symm)

variable (X W) in
/-- The map is the base change of the diagonal of the powers. -/
theorem isPullback_tupleChange (φ : ι → κ) :
    IsPullback (Prestack.Hom.points (tupleChange X W φ))
      (pullback.snd (localSystems X W).proj (tuplesDeRham X κ).proj)
      (pullback.snd (localSystems X W).proj (tuplesDeRham X ι).proj)
      (Prestack.Hom.points (tuplesDiagonal X φ)) := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback (localSystems X W).proj (tuplesDeRham X ι).proj)
  have h : Prestack.Hom.points (tupleChange X W φ) ≫
      pullback.fst (localSystems X W).proj (tuplesDeRham X ι).proj =
        pullback.fst (localSystems X W).proj (tuplesDeRham X κ).proj := pullback.lift_fst _ _ _
  rw [h, Prestack.Hom.points_proj]
  exact IsPullback.of_hasPullback _ _

/-! ### The colimit over the Ran space -/

/-- The point `(L, U)` of `Maps(X_dR, W) × Ran X`: a local system `L` and a
non-empty finite set `U` of points. -/
def withSubset (L : Points (localSystems X W))
    (U : {U : Set (PointOver X L) // U.Finite ∧ U.Nonempty}) :
    Points (Prestack.prod (localSystems X W) (Prestack.ranSpace X)) :=
  pairVertex (p := (localSystems X W).proj) (q := (Prestack.ranSpace X).proj) L
    (RanSanity.pointOf X _ U).1 (RanSanity.pointOf X _ U).2.symm

/-- The point of the de Rham prestack of a vertex of elements. -/
theorem elementsToDeRham_mk {F : CommAlgCat.{u} k ⥤ Type u} {G : CommAlgCat.{u} k ⥤ Type (u + 1)}
    (δ : G ⟶ F ⋙ uliftFunctor.{u + 1}) (A : (animatedAlgebras k) _⦋0⦌)
    (a : G.obj (RanPrestackSanity.reducedAlgebra A)) :
    (LanglandsSpectral.elementsToDeRham δ).left.app _
        (elementsOverMk (animatedAlgebras.reducedPiZero k) G A a) =
      (RanSanity.pointAt A (F := F) (δ.app _ a).down).1 := by
  let r := animatedAlgebras.reducedPiZero k
  have h₁ : ((LanglandsSpectral.elementsToDeRham δ).left ≫ SSet.Subcomplex.ι _) ≫
      CartesianMonoidalCategory.fst _ _ = pullback.snd r (nerveMap (CategoryOfElements.π G)) ≫
        nerveMap (LanglandsSpectral.lowerElements δ) :=
    (Category.assoc _ _ _).trans (IsPullback.lift_fst (isPullback_fibreProduct _ _) _ _
      (LanglandsSpectral.lowerElements_condition δ))
  have h₂ := Over.w (LanglandsSpectral.elementsToDeRham δ)
  refine Subtype.ext (Prod.ext ?_ ?_)
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) _).trans
      ((congrArg ((nerveMap (LanglandsSpectral.lowerElements δ)).app (op ⦋0⦌))
        (snd_elementsOverMk r A a)).trans (ComposableArrows.ext₀ ?_))
    exact congrArg (LanglandsSpectral.lowerElements δ).obj (liftElements_obj_zero _ _ _)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) _).trans
      (fst_elementsOverMk r A a)

/-- The set of entries of a tuple. -/
theorem tupleRange_mk [Finite ι] [Nonempty ι] (A : (animatedAlgebras k) _⦋0⦌)
    (x : (tupleFunctor X ι).obj (RanPrestackSanity.reducedAlgebra A)) :
    (Prestack.Hom.points (LanglandsSpectral.tupleRange X ι)).app _
        (elementsOverMk (animatedAlgebras.reducedPiZero k) (tupleFunctor X ι) A x) =
      (RanSanity.pointOf X A ⟨Set.range x.down, Set.finite_range _, Set.range_nonempty _⟩).1 := by
  exact congrArg ((Prestack.Hom.points
    ((functorDeRham k).map (LanglandsSpectral.rangeMarks X ι))).app (op ⦋0⦌))
      (elementsToDeRham_mk (LanglandsSpectral.tupleMarks X ι).hom A x)


/-- The map to `Maps(X_dR, W) × Ran X` takes the set of entries. -/
theorem withTuplesRange_withTuple [Finite ι] [Nonempty ι] (L : Points (localSystems X W))
    (x : ι → PointOver X L) :
    image (LanglandsSpectral.withTuplesRange X W ι) (withTuple L x) =
      withSubset L ⟨Set.range x, Set.finite_range x, Set.range_nonempty x⟩ := by
  have h₁ : Prestack.Hom.points (LanglandsSpectral.withTuplesRange X W ι) ≫
      pullback.fst (localSystems X W).proj (Prestack.ranSpace X).proj =
        pullback.fst (localSystems X W).proj (tuplesDeRham X ι).proj := pullback.lift_fst _ _ _
  have h₂ : Prestack.Hom.points (LanglandsSpectral.withTuplesRange X W ι) ≫
      pullback.snd (localSystems X W).proj (Prestack.ranSpace X).proj =
        pullback.snd (localSystems X W).proj (tuplesDeRham X ι).proj ≫
          Prestack.Hom.points (LanglandsSpectral.tupleRange X ι) := pullback.lift_snd _ _ _
  refine vertex_eq_pairVertex (p := (localSystems X W).proj) (q := (Prestack.ranSpace X).proj) _ _
    ?_ ?_
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) _).trans
      (fst_pairVertex _ _ _)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) _).trans
      ((congrArg _ (snd_pairVertex _ _ _)).trans (tupleRange_mk _ _))

/-- Every point is such a pair, in one way. -/
theorem existsUnique_withSubset
    (Q : Points (Prestack.prod (localSystems X W) (Prestack.ranSpace X))) :
    ∃! p : Σ L : Points (localSystems X W), {U : Set (PointOver X L) // U.Finite ∧ U.Nonempty},
      withSubset p.1 p.2 = Q := by
  let f := pullback.fst (localSystems X W).proj (Prestack.ranSpace X).proj
  let g := pullback.snd (localSystems X W).proj (Prestack.ranSpace X).proj
  have hQ : (localSystems X W).proj.app _ (f.app _ Q) = (Prestack.ranSpace X).proj.app _
      (g.app _ Q) := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := (localSystems X W).proj) (g := (Prestack.ranSpace X).proj)) (op ⦋0⦌)) Q
  obtain ⟨U, hU⟩ := (RanSanity.bijective_pointOf X _).2 ⟨g.app _ Q, hQ.symm⟩
  have hp : Q = withSubset (f.app _ Q) U :=
    vertex_eq_pairVertex _ _ rfl (congrArg Subtype.val hU).symm
  refine ⟨⟨_, U⟩, hp.symm, ?_⟩
  rintro ⟨L, V⟩ h
  obtain rfl : L = f.app _ Q := (fst_pairVertex _ _ _).symm.trans (congrArg _ h)
  refine congrArg (Sigma.mk _) ((RanSanity.bijective_pointOf X _).1 (Subtype.ext ?_))
  exact (snd_pairVertex _ _ _).symm.trans ((congrArg (g.app _) (h.trans hp)).trans
    (snd_pairVertex _ _ _))

variable (X W)

/-- The sets of points of `Maps(X_dR, W) × (X^I)_dR`, with the maps `tupleChange` along
surjections, as a diagram on the opposite of non-empty finite sets and surjections. -/
def tupleDiagram : FiniteSurjections.{u}ᵒᵖ ⥤ Type (u + 1) where
  obj I := Points (localSystemsWithTuples X W I.unop.carrier)
  map f := ↾image (tupleChange X W f.unop.toFun)
  map_id I := by
    ext Q
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg Prestack.Hom.points (tupleChange_id X W)) (op ⦋0⦌)) Q
  map_comp f g := by
    ext Q
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg Prestack.Hom.points (tupleChange_comp X W g.unop.toFun f.unop.toFun)) (op ⦋0⦌)) Q

/-- The maps to `Maps(X_dR, W) × Ran X` taking sets of entries. -/
def entriesCocone : Cocone (tupleDiagram X W) where
  pt := Points (Prestack.prod (localSystems X W) (Prestack.ranSpace X))
  ι :=
    { app I := ↾image (LanglandsSpectral.withTuplesRange X W I.unop.carrier)
      naturality I J f := by
        ext Q
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Prestack.Hom.points
          (LanglandsSpectral.tupleChange_withTuplesRange X W f.unop.surjective)) (op ⦋0⦌)) Q }

/-- The cocone sends `(L, x)` to `(L, range x)`. -/
theorem entriesCocone_withTuple (I : FiniteSurjections.{u}) (L : Points (localSystems X W))
    (x : I.carrier → PointOver X L) :
    (entriesCocone X W).ι.app (op I) (withTuple L x) =
      withSubset L ⟨Set.range x, Set.finite_range x, Set.range_nonempty x⟩ :=
  withTuplesRange_withTuple L x

/-- **Colimit**: the points of `Maps(X_dR, W) × Ran X` are the colimit of those of
`Maps(X_dR, W) × (X^I)_dR` along `tupleChange` for surjections. -/
theorem nonempty_isColimit_entriesCocone : Nonempty (IsColimit (entriesCocone X W)) := by
  have key : ∀ P : Points (Prestack.prod (localSystems X W) (Prestack.ranSpace X)),
      ∃ (I : FiniteSurjections.{u}) (Q : (tupleDiagram X W).obj (op I)),
        (entriesCocone X W).ι.app (op I) Q = P ∧
        ∀ (J : FiniteSurjections.{u}) (V : (tupleDiagram X W).obj (op J)),
          (entriesCocone X W).ι.app (op J) V = P →
            ∃ f : J ⟶ I, (tupleDiagram X W).map f.op Q = V := by
    intro P
    obtain ⟨⟨L, U⟩, rfl, -⟩ := existsUnique_withSubset P
    have := U.2.1.to_subtype
    have := U.2.2.to_subtype
    refine ⟨⟨U.1⟩, withTuple L Subtype.val, (entriesCocone_withTuple X W ⟨U.1⟩ L _).trans
      (congrArg (withSubset L) (Subtype.ext Subtype.range_coe)), fun J V hV => ?_⟩
    obtain ⟨⟨L', x⟩, rfl, -⟩ := existsUnique_withTuple V
    have h : (⟨L', ⟨Set.range x, Set.finite_range x, Set.range_nonempty x⟩⟩ :
        Σ L : Points (localSystems X W), {U : Set (PointOver X L) // U.Finite ∧ U.Nonempty}) =
          ⟨L, U⟩ :=
      ExistsUnique.unique (existsUnique_withSubset (withSubset L U))
        ((entriesCocone_withTuple X W J L' x).symm.trans hV) rfl
    obtain rfl : L' = L := congrArg Sigma.fst h
    have hU : Set.range x = U.1 := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
    let f : J ⟶ (⟨U.1⟩ : FiniteSurjections.{u}) :=
      ⟨fun j => ⟨x j, hU ▸ Set.mem_range_self j⟩, fun ⟨a, ha⟩ => by
        obtain ⟨j, rfl⟩ := hU.symm ▸ ha
        exact ⟨j, rfl⟩⟩
    exact ⟨f, tupleChange_withTuple f.toFun L' Subtype.val⟩
  choose I Q hQ hu using key
  refine ⟨{ desc := fun s => ↾fun P => s.ι.app (op (I P)) (Q P), fac := fun s J => ?_,
            uniq := fun s m hm => ?_ }⟩
  · ext V
    obtain ⟨f, hf⟩ := hu _ J.unop V rfl
    exact (ConcreteCategory.congr_hom (s.w f.op) _).symm.trans (congrArg (s.ι.app J) hf)
  · ext P
    exact (congrArg m (hQ P)).symm.trans (ConcreteCategory.congr_hom (hm (op (I P))) (Q P))

/-! ### Restriction -/

variable {X W}

/-- The value of a local system at a point of `X`. -/
def systemValue (L : Points (localSystems X W)) (p : PointOver X L) : Points W :=
  (universalLocalSystem X W).left.app _ (pairVertex (p := (localSystems X W).obj.hom)
    (q := (schemeDeRham X).obj.hom) L ((LocalSystemSanity.pointsEquiv X _).symm p).1
    ((LocalSystemSanity.pointsEquiv X _).symm p).2.symm)

variable (X W) in
/-- Restriction lies over the tuples. -/
theorem restrictToTuple_spreadProj (ι : Type u) :
    Prestack.Hom.points (restrictToTuple X W ι) ≫ Prestack.Hom.points (spreadProj X W ι) =
      pullback.snd (localSystems X W).proj (tuplesDeRham X ι).proj :=
  Over.w (mappingFibration.comap (tuplesDeRham X ι).proj (incidencePoint X ι) W.obj)

/-- Restriction keeps the tuple. -/
theorem spreadProj_restrictToTuple (L : Points (localSystems X W)) (x : ι → PointOver X L) :
    image (spreadProj X W ι) (image (restrictToTuple X W ι) (withTuple L x)) =
      tuplePoint X _ x :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (restrictToTuple_spreadProj X W ι) (op ⦋0⦌))
    _).trans (snd_pairVertex _ _ _)

/-- The point of `X_dR` of an incidence. -/
theorem incidencePoint_app {A : (animatedAlgebras k) _⦋0⦌} {Q : (incidenceDeRham X ι).left _⦋0⦌}
    {p : (algSpec (CommRingCat.of k)).obj (op (RanPrestackSanity.reducedAlgebra A)) ⟶ X}
    (h : (incidenceMark X ι).app _ Q = tuplePoint X A fun _ => p) :
    (incidencePoint X ι).left.app _ Q = ((LocalSystemSanity.pointsEquiv X A).symm p).1 := by
  let r := animatedAlgebras.reducedPiZero k
  obtain ⟨σ, ⟨⟨⟨x, y⟩, hy⟩⟩, rfl⟩ := exists_elementsOverMk r Q
  replace h := (elementsOverMap_mk r (markFunctor X ι) σ ⟨⟨(x, y), hy⟩⟩).symm.trans h
  obtain rfl : σ = A := (fst_elementsOverMk r σ _).symm.trans
    ((congrArg ((tuplesDeRham X PUnit.{u + 1}).proj.app (op ⦋0⦌)) h).trans
      (fst_elementsOverMk r A _))
  obtain rfl : y = p := congrFun (congrArg ULift.down (elementsOverMk_injective _ h)) PUnit.unit
  refine Subtype.ext (Prod.ext (ComposableArrows.ext₀ ?_) (fst_elementsOverMk r σ _))
  exact congrArg (incidencePointFunctor X ι).obj ((congrArg
    (fun c : ComposableArrows (incidenceFunctor X ι).Elements 0 => c.obj 0)
      (snd_elementsOverMk r σ _)).trans (liftElements_obj_zero _ _ _))

/-- The value of a restriction at an incidence. -/
theorem valueAt_restrictToTuple (L : Points (localSystems X W)) (x : ι → PointOver X L)
    (p : PointOver X L) (Q : (incidenceDeRham X ι).left _⦋0⦌)
    (h : IsOver (image (restrictToTuple X W ι) (withTuple L x)) Q)
    (hp : (incidenceMark X ι).app _ Q = tuplePoint X _ fun _ => p) :
    valueAt (image (restrictToTuple X W ι) (withTuple L x)) Q h = systemValue L p := by
  let s := (tuplesDeRham X ι).proj
  let g := incidencePoint X ι
  let a := withTuple L x
  let y : MappingSimplex (schemeDeRham X).obj W.obj (op ⦋0⦌) :=
    (pullback.fst (mappingFibration (schemeDeRham X).obj W.obj).hom s).app (op ⦋0⦌) a
  have hy : y = L := fst_pairVertex _ _ _
  have hQ : SSet.yonedaEquiv.symm Q ≫ g.left = SSet.yonedaEquiv.symm
      ((LocalSystemSanity.pointsEquiv X _).symm p).1 := by
    refine SSet.yonedaEquiv.injective ?_
    refine (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ Q)).trans ?_)
    exact (incidencePoint_app hp).trans (Equiv.apply_symm_apply _ _).symm
  refine (mappingFibration.evalSimplex_comapSimplex s g _ y (mappingFibration.pairBase_comp s a)
    (SSet.yonedaEquiv.symm Q) ?_ ?_).trans ?_
  · have hz : SSet.yonedaEquiv.symm Q ≫ (incidenceDeRham X ι).hom = SSet.yonedaEquiv.symm
        ((pullback.snd (mappingFibration (schemeDeRham X).obj W.obj).hom s).app (op ⦋0⦌) a) := by
      refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
      refine (congrArg _ (Equiv.apply_symm_apply _ Q)).trans ?_
      exact (h.trans (spreadProj_restrictToTuple L x)).trans
        ((snd_pairVertex _ _ _).symm.trans (Equiv.apply_symm_apply _ _).symm)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w g)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) hz).trans
        (mappingFibration.pairBase_comp s a))))
  · exact mappingFibration.evalSimplex_congr (h' := mappingFibration.pairRight_hom _)
      (hy.trans (fst_pairVertex _ _ _).symm)
      (hQ.trans (congrArg SSet.yonedaEquiv.symm (snd_pairVertex _ _ _).symm))

/-- Whether the point `p` lies in the formal neighbourhood `D_x` of the tuple `x`. -/
abbrev IsNear {Y : Prestack k} {y : Points Y} (x : ι → PointOver X y) (p : PointOver X y) : Prop :=
  IsIncident (Y.proj.app _ y) x p

/-- **Value**: restricted to the neighbourhood of `x`, a local system `L` has its own values, and
it has them at the points `p` of this neighbourhood. -/
theorem hasValue_restrictToTuple_iff (L : Points (localSystems X W)) (x : ι → PointOver X L)
    (p : PointOver X L) (w : Points W) :
    HasValue (image (restrictToTuple X W ι) (withTuple L x)) p w ↔
      IsNear x p ∧ systemValue L p = w := by
  constructor
  · rintro ⟨Q, h, hp, rfl⟩
    exact ⟨⟨Q, h.trans (spreadProj_restrictToTuple L x), hp⟩,
      (valueAt_restrictToTuple L x p Q h hp).symm⟩
  · rintro ⟨⟨Q, h, hp⟩, rfl⟩
    exact ⟨Q, h.trans (spreadProj_restrictToTuple L x).symm, hp,
      valueAt_restrictToTuple L x p Q _ hp⟩

/-- The member of a family of points of `Y` at a parameter. -/
abbrev member {T : Over (animatedAlgebras k : SSet.{u + 1})} {Y : Prestack k} (f : T ⟶ Y.obj)
    (t : T.left _⦋0⦌) : Points Y :=
  f.left.app _ t

/-- A point over the algebra of a member of a family lies over that of its parameter. -/
theorem family_hom {T : Over (animatedAlgebras k : SSet.{u + 1})}
    (f : T ⟶ (localSystems X W).obj) (t : T.left _⦋0⦌) (p : PointOver X (member f t)) :
    T.hom.app _ t =
      (schemeDeRham X).obj.hom.app _ ((LocalSystemSanity.pointsEquiv X _).symm p).1 :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) (op ⦋0⦌)) t).symm.trans
    ((LocalSystemSanity.pointsEquiv X _).symm p).2.symm

/-- The values of the members of a family of local systems. -/
theorem systemValue_family {T : Over (animatedAlgebras k : SSet.{u + 1})}
    (f : T ⟶ (localSystems X W).obj) (t : T.left _⦋0⦌) (p : PointOver X (member f t)) :
    systemValue (member f t) p =
      (pullback.lift (f := (localSystems X W).obj.hom) (g := (schemeDeRham X).obj.hom)
        (pullback.fst T.hom (schemeDeRham X).obj.hom ≫ f.left) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w f)).trans pullback.condition)) ≫
          (universalLocalSystem X W).left).app _ (pairVertex t _ (family_hom f t p)) := by
  refine congrArg ((universalLocalSystem X W).left.app (op ⦋0⦌))
    (vertex_eq_pairVertex _ _ ?_ ?_).symm
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst (f :=
      (localSystems X W).obj.hom) (g := (schemeDeRham X).obj.hom) _ _ _) (op ⦋0⦌)) _).trans
        (congrArg (f.left.app (op ⦋0⦌)) (fst_pairVertex _ _ _))
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd (f :=
      (localSystems X W).obj.hom) (g := (schemeDeRham X).obj.hom) _ _ _) (op ⦋0⦌)) _).trans
        (snd_pairVertex _ _ _)

/-- Over each algebra there is a local system with values in `X_dR` whose value at each point is
that point. -/
theorem exists_tautological (X : Over (Spec (CommRingCat.of k))) (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ L : Points (localSystems X (schemeDeRham X)), (localSystems X _).proj.app _ L = A ∧
      ∀ p : PointOver X L, systemValue L p = ((LocalSystemSanity.pointsEquiv X _).symm p).1 := by
  obtain ⟨f, hf⟩ := LocalSystemSanity.exists_timesDeRham_eq X (schemeDeRham X) (Prestack.point k)
    (Over.homMk (pullback.snd _ _) rfl)
  have hA : (localSystems X (schemeDeRham X)).proj.app _ (f.left.app _ A) = A :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) (op ⦋0⦌)) A
  refine ⟨f.left.app _ A, hA, fun p => ?_⟩
  refine (systemValue_family f A p).trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg CommaMorphism.left hf)
    (op ⦋0⦌)) _).trans (snd_pairVertex _ _ _)


/-- The restriction of a local system to the neighbourhood of a pair of points can have a value that
it has at neither of them: over a product of two algebras the neighbourhood of `0` and `1` in the
affine line contains the point that is `0` on one factor and `1` on the other. -/
theorem exists_value_at_no_entry (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) (L : Points (localSystems X W))
      (x : ULift.{u} Bool → PointOver X L) (p : PointOver X L) (w : Points W),
      HasValue (image (restrictToTuple X W _) (withTuple L x)) p w ∧
        ∀ i, ¬ HasValue (image (restrictToTuple X W _) (withTuple L x)) (x i) w := by
  obtain ⟨A, b, hb, h₀, h₁⟩ := exists_isIncident_not_entry (k := k)
  obtain ⟨L, rfl, hL⟩ := exists_tautological (ClassicalLanglands.affineLine k) A
  refine ⟨_, _, L, _, _, _, (hasValue_restrictToTuple_iff L _ _ _).2 ⟨hb, rfl⟩, fun i h => ?_⟩
  have h := ((hasValue_restrictToTuple_iff L _ _ _).1 h).2
  rw [hL, hL] at h
  have h := ClassicalLanglands.bijective_linePoint.1
    ((LocalSystemSanity.pointsEquiv _ _).symm.injective (Subtype.ext h))
  rcases i with ⟨_ | _⟩
  · exact h₀ h.symm
  · exact h₁ h.symm

/-- **Example**, `W = pt/G`: the constant local system of a `G`-torsor restricts to the constant map
to `pt/G` with this torsor as value. -/
theorem exists_restriction_torsor (X : Over (Spec (CommRingCat.of k))) (H : Type u) [CommRing H]
    [HopfAlgebra k H] :
    ∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj)
      (c : classifyingPoints k H ⟶ (localSystems X BG).obj), IsClassifyingStack k H η ∧
      ∀ (P : (classifyingPoints k H).left _⦋0⦌) (ι : Type u)
        (x : ι → PointOver X (member c P)) (p : PointOver X (member c P)), IsNear x p →
          HasValue (image (restrictToTuple X BG ι) (withTuple (member c P) x)) p (member η P) := by
  obtain ⟨BG, η, c, h, hc⟩ := LocalSystemSanity.exists_classifyingStack_constant X H
  have key (T : Over (animatedAlgebras k : SSet.{u + 1})) (η : T ⟶ BG.obj)
      (c : T ⟶ (localSystems X BG).obj) (hc : pullback.lift (pullback.fst T.hom
          (schemeDeRham X).obj.hom ≫ c.left) (pullback.snd _ _) ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (Over.w c)).trans pullback.condition)) ≫
          (universalLocalSystem X BG).left = pullback.fst T.hom (schemeDeRham X).obj.hom ≫ η.left)
      (P : T.left _⦋0⦌) (p : PointOver X (member c P)) : systemValue (member c P) p = member η P :=
    (systemValue_family c P p).trans ((ConcreteCategory.congr_hom
      (NatTrans.congr_app hc (op ⦋0⦌)) _).trans
        (congrArg (η.left.app (op ⦋0⦌)) (fst_pairVertex _ _ _)))
  exact ⟨BG, η, c, h, fun P ι x p hp =>
    (hasValue_restrictToTuple_iff _ x p _).2 ⟨hp, key _ η c hc P p⟩⟩

/-- **Example**, `X = Spec k`: all points of a tuple are the one point, and restriction to its
neighbourhood loses nothing. -/
theorem isIso_restrictToTuple_base (W : Prestack k) (ι : Type u) [Nonempty ι] :
    IsIso (restrictToTuple (Over.mk (𝟙 (Spec (CommRingCat.of k)))) W ι) :=
  FurtherTheory.isIso_restrictToTuple_groundScheme W ι

variable (X W) in
/-- The value in `W` of a point of `W_{X^ι}` at a point of the neighbourhood of its tuple. -/
abbrev spreadValue (ι : Type u) :
    pullback (Prestack.Hom.points (spreadProj X W ι)) (incidenceDeRham X ι).hom ⟶ W.points :=
  (mappingFibration.eval (incidenceDeRham X ι) (targetOverTuples X W ι)).left ≫
    pullback.fst W.proj (tuplesDeRham X ι).proj

/-- The restrictions of a family lie over its tuples. -/
theorem family_spreadProj {T : SSet.{u + 1}} {a : T ⟶ (localSystemsWithTuples X W ι).points}
    {q : T ⟶ (incidenceDeRham X ι).left}
    (h : a ≫ pullback.snd (localSystems X W).proj (tuplesDeRham X ι).proj =
      q ≫ (incidenceDeRham X ι).hom) :
    (a ≫ Prestack.Hom.points (restrictToTuple X W ι)) ≫ Prestack.Hom.points (spreadProj X W ι) =
      q ≫ (incidenceDeRham X ι).hom :=
  (Category.assoc _ _ _).trans
    ((congrArg (a ≫ ·) (restrictToTuple_spreadProj X W ι)).trans h)

/-- The local systems of a family and the points of the neighbourhoods lie over the same
algebras. -/
theorem family_proj {T : SSet.{u + 1}} {a : T ⟶ (localSystemsWithTuples X W ι).points}
    {q : T ⟶ (incidenceDeRham X ι).left}
    (h : a ≫ pullback.snd (localSystems X W).proj (tuplesDeRham X ι).proj =
      q ≫ (incidenceDeRham X ι).hom) :
    (a ≫ Prestack.Hom.points (forgetTuple X W ι)) ≫ (localSystems X W).obj.hom =
      (q ≫ (incidencePoint X ι).left) ≫ (schemeDeRham X).obj.hom :=
  (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) pullback.condition).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (tuplesDeRham X ι).proj) h).trans
      ((Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (Over.w (incidencePoint X ι)).symm).trans
        (Category.assoc _ _ _).symm)))))

/-- **Values of families**: over any simplicial set, restriction followed by the value at points of
the neighbourhoods is the universal local system at these points. -/
theorem restrictToTuple_families {T : SSet.{u + 1}}
    (a : T ⟶ (localSystemsWithTuples X W ι).points) (q : T ⟶ (incidenceDeRham X ι).left)
    (h : a ≫ pullback.snd (localSystems X W).proj (tuplesDeRham X ι).proj =
      q ≫ (incidenceDeRham X ι).hom) :
    pullback.lift (a ≫ Prestack.Hom.points (restrictToTuple X W ι)) q (family_spreadProj h) ≫
        spreadValue X W ι =
      pullback.lift (a ≫ Prestack.Hom.points (forgetTuple X W ι)) (q ≫ (incidencePoint X ι).left)
        (family_proj h) ≫ (universalLocalSystem X W).left :=
  mappingFibration.comap_evalMap (tuplesDeRham X ι).proj (incidencePoint X ι) (W := W.obj) a q _ _

variable (X W) in
/-- Restriction commutes with the diagonals. -/
theorem restrictToTuple_diagonal (φ : ι → κ) :
    restrictToTuple X W κ ≫ spreadDiagonal X W φ = tupleChange X W φ ≫ restrictToTuple X W ι :=
  restrictToTuple_spreadDiagonal X W φ

/-- **Restriction is that over the Ran space**: the map `ev` of 4.3.1 restricts to it along
`(X^ι)_dR ⟶ Ran(X)`. -/
theorem exists_evaluation (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) :
    ∃ (V : Prestack k) (q : V ⟶ Prestack.ranSpace X)
      (ev : Prestack.prod (localSystems X W) (Prestack.ranSpace X) ⟶ V),
      ev ≫ q = Prestack.prod.snd _ _ ∧ ∀ (ι : Type u) [Finite ι] [Nonempty ι],
        ∃ s : spreadPrestack X W ι ⟶ V,
          IsPullback (Prestack.Hom.points s) (Prestack.Hom.points (spreadProj X W ι))
            (Prestack.Hom.points q) (Prestack.Hom.points (LanglandsSpectral.tupleRange X ι)) ∧
          restrictToTuple X W ι ≫ s = LanglandsSpectral.withTuplesRange X W ι ≫ ev := by
  refine ⟨LanglandsSpectral.ranSpread X W, LanglandsSpectral.ranSpreadProj X W,
    LanglandsSpectral.ranEvaluation X W, ?_, fun ι _ _ => ⟨LanglandsSpectral.spreadRange X W ι,
      LanglandsSpectral.isPullback_spreadRange X W ι,
      LanglandsSpectral.restrictToTuple_spreadRange X W ι⟩⟩
  exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w (mappingFibration.comap
    (Prestack.ranSpace X).proj (LanglandsSpectral.ranIncidencePoint X) W.obj)))

variable (X) in
/-- With values in the point the restriction is an isomorphism. -/
theorem isIso_restrictToTuple_point (ι : Type u) :
    IsIso (Prestack.Hom.points (restrictToTuple X (Prestack.point k) ι)) := by
  have hS := RanPrestackSanity.isIso_spreadProj_point X ι
  have h : IsIso (Prestack.Hom.points (restrictToTuple X (Prestack.point k) ι) ≫
      Prestack.Hom.points (spreadProj X (Prestack.point k) ι)) :=
    (restrictToTuple_spreadProj X (Prestack.point k) ι).symm ▸
      IsPullback.isIso_snd_of_isIso (IsPullback.of_hasPullback
        (localSystems X (Prestack.point k)).proj (tuplesDeRham X ι).proj)
        (LocalSystemSanity.isIso_of_point X)
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hS h

/-- The value of a local system lies over its algebra. -/
theorem proj_systemValue (L : Points (localSystems X W)) (p : PointOver X L) :
    W.proj.app _ (systemValue L p) = (localSystems X W).proj.app _ L := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (Over.w (universalLocalSystem X W)) (op ⦋0⦌)) _).trans ?_
  exact (congrArg ((schemeDeRham X).proj.app (op ⦋0⦌)) (snd_pairVertex _ _ _)).trans
    ((LocalSystemSanity.pointsEquiv X _).symm p).2

/-- A tuple of one point of the empty scheme lies over vanishing reduced components. -/
theorem subsingleton_of_tuple_empty (A : (animatedAlgebras k) _⦋0⦌)
    (P : (tuplesDeRham (RanPrestackSanity.emptyScheme k) PUnit.{u + 1}).points _⦋0⦌)
    (hP : (tuplesDeRham (RanPrestackSanity.emptyScheme k) PUnit.{u + 1}).proj.app _ P = A) :
    Subsingleton (RanPrestackSanity.reducedAlgebra A) := by
  obtain ⟨σ, a, rfl⟩ := exists_elementsOverMk (animatedAlgebras.reducedPiZero k) P
  obtain rfl : σ = A := (fst_elementsOverMk _ σ a).symm.trans hP
  refine not_nontrivial_iff_subsingleton.1 fun _ => ?_
  exact IsEmpty.false (α := (∅ : Scheme.{u}))
    ((a.down PUnit.unit).left
      (Classical.arbitrary (PrimeSpectrum (RanPrestackSanity.reducedAlgebra σ))))

variable (X) in
/-- Without labels the restriction is not surjective: with a rational point and values in the
points of the empty scheme there is no local system over a nonzero algebra, but a point of the
spread prestack. -/
theorem not_surjective_restrictToTuple_empty [Nontrivial k]
    (s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    ¬ Function.Surjective (image (restrictToTuple X (tuplesDeRham (emptyScheme k) PUnit.{u + 1})
      PEmpty.{u + 1})) := by
  intro h
  obtain ⟨P, hP⟩ := exists_spread_point_empty X ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (CommAlgCat.of k k)))
  obtain ⟨Q, rfl⟩ := h P
  obtain ⟨⟨L, x⟩, rfl, -⟩ := existsUnique_withTuple Q
  have hL : (localSystems X _).proj.app _ L = _ := (fst_elementsOverMk _ _ _).symm.trans
    ((congrArg ((tuplesDeRham X PEmpty.{u + 1}).proj.app (op ⦋0⦌))
      (spreadProj_restrictToTuple L x)).symm.trans hP)
  have := nontrivial_reducedPiZero_discrete (CommAlgCat.of k k)
  exact not_subsingleton _ (subsingleton_of_tuple_empty _
    (systemValue L (Over.mkIdTerminal.from _ ≫ s)) ((proj_systemValue L _).trans hL))

section Rational

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {ι : Type u}

/-- A rational point, over the algebra of a local system. -/
abbrev rationalPoint (L : Points (localSystems X W))
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) : PointOver X L :=
  Over.mkIdTerminal.from _ ≫ x

theorem withRationalTuple_app (x : ι → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (L : Points (localSystems X W)) :
    image (SatakeTheory.Tori.withRationalTuple W x) L =
      withTuple L fun i => rationalPoint L (x i) := by
  have h₁ : Prestack.Hom.points (SatakeTheory.Tori.withRationalTuple W x) ≫
      pullback.fst (localSystems X W).proj (tuplesDeRham X ι).proj = 𝟙 _ := pullback.lift_fst _ _ _
  have h₂ : Prestack.Hom.points (SatakeTheory.Tori.withRationalTuple W x) ≫
      pullback.snd (localSystems X W).proj (tuplesDeRham X ι).proj =
        (localSystems X W).proj ≫ Prestack.Hom.points (SatakeTheory.Tori.rationalTuple x) :=
    pullback.lift_snd _ _ _
  refine vertex_eq_pairVertex _ _
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) L)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) L).trans ?_)
  let r := animatedAlgebras.reducedPiZero k
  refine elementsOver_ext r ?_ ?_
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.Hom.points_proj
      (SatakeTheory.Tori.rationalTuple x)) (op ⦋0⦌)) _).trans (fst_elementsOverMk r _ _).symm
  · refine Eq.trans ?_ (snd_elementsOverMk r _ _).symm
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd (f := r)
      (g := nerveMap (CategoryOfElements.π (tupleFunctor X ι))) (𝟙 _) _ _) (op ⦋0⦌)) _).trans
        (ComposableArrows.ext₀ (Eq.trans ?_ (liftElements_obj_zero (tupleFunctor X ι) _ _).symm))
    rfl

theorem evaluationAt_app (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (L : Points (localSystems X W)) :
    image (SatakeTheory.CoarseFunctor.evaluationAt (ObjectProperty.homMk
      (LanglandsTheory.deRhamSection x)) W) L = systemValue L (rationalPoint L x) := by
  refine congrArg ((universalLocalSystem X W).left.app (op ⦋0⦌)) (vertex_eq_pairVertex _ _ ?_ ?_)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst
      (f := (localSystems X W).obj.hom) (g := (schemeDeRham X).obj.hom) (𝟙 _) _ _) (op ⦋0⦌)) L
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd
      (f := (localSystems X W).obj.hom) (g := (schemeDeRham X).obj.hom) (𝟙 _) _ _) (op ⦋0⦌))
        L).trans ?_
    exact Subtype.ext (Prod.ext (ComposableArrows.ext₀ rfl) rfl)

/-- **Over distinct rational points `x i`** the restrictions are the families of values: the fibre
of `W_{X^ι}` is the power of the derived stack `W`, and `L` goes to the family of the `L (x i)`. -/
theorem exists_restriction_distinct [CharZero k] [IsSeparated X.hom] [Finite ι] {B F : Prestack k}
    (hW : IsDerivedStack W.obj) {p : ι → (B ⟶ W)} (hB : IsLimit (Fan.mk B p))
    {x : ι → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)} (hx : Function.Injective x)
    {a : F ⟶ spreadPrestack X W ι} {c : F ⟶ Prestack.point k}
    (hF : IsPullback (Prestack.Hom.points a) (Prestack.Hom.points c)
      (Prestack.Hom.points (spreadProj X W ι))
      (Prestack.Hom.points (SatakeTheory.Tori.rationalTuple x))) :
    ∃ (r : localSystems X W ⟶ F) (v : F ⟶ B), Prestack.IsPointwiseEquivalence v ∧
      ∀ L : Points (localSystems X W), image a (image r L) = image (restrictToTuple X W ι)
          (withTuple L fun i => rationalPoint L (x i)) ∧
        ∀ i, image (p i) (image v (image r L)) = systemValue L (rationalPoint L (x i)) := by
  obtain ⟨r, hr, h⟩ := SatakeTheory.Tori.exists_restrictToRationalFibre W x hB hF
  have hv := SatakeTheory.Tori.isPointwiseEquivalence_rationalFibre hW hB hx hF
  generalize hB.lift (Fan.mk F fun i => a ≫ SatakeTheory.Tori.entryValue X W i) = v at h hv
  have hi (i : ι) : r ≫ v ≫ p i = SatakeTheory.CoarseFunctor.evaluationAt (ObjectProperty.homMk
      (LanglandsTheory.deRhamSection (x i))) W := by
    rw [← Category.assoc, h]
    exact hB.fac (Fan.mk _ fun i => SatakeTheory.CoarseFunctor.evaluationAt
      (ObjectProperty.homMk (LanglandsTheory.deRhamSection (x i))) W) ⟨i⟩
  refine ⟨r, v, hv, fun L => ⟨?_, fun i => ?_⟩⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Prestack.Hom.points hr)
      (op ⦋0⦌)) L).trans (congrArg (image (restrictToTuple X W ι)) (withRationalTuple_app x L))
  · have e : Prestack.Hom.points r ≫ Prestack.Hom.points v ≫ Prestack.Hom.points (p i) =
        Prestack.Hom.points (SatakeTheory.CoarseFunctor.evaluationAt (ObjectProperty.homMk
          (LanglandsTheory.deRhamSection (x i))) W) := congrArg Prestack.Hom.points (hi i)
    have e' := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) L
    have e'' := evaluationAt_app (x i) L
    exact e'.trans e''

end Rational

end LanglandsStatement.RanEvaluationSanity

end
