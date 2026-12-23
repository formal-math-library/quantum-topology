import Canon.ClassicalLanglands.MarkedPoints.Sanity
import Canon.DerivedGeometry.PointPrestack
import Canon.LanglandsStatement.LocalSystem
import Canon.LanglandsStatement.RanPrestack
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamIdempotent
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.FunctorFibre
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationPairs
import Canon.Lemmas.DerivedGeometry.ReducedPiZeroDiscrete
import Canon.Lemmas.LanglandsTheory.GraphUnion.Incidence
import Canon.Lemmas.LanglandsSpectral.SL.Ran.Enlargements
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanColimit
import Canon.Lemmas.LanglandsStatement.RestrictionSquares
import Canon.Lemmas.FurtherNotions.MovingPoints.AffineLine
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.TupleDiagonals
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassifyingTorsors
import Canon.Lemmas.SatakeTheory.Tori.Characters.DistinctFibre
import Canon.Lemmas.SatakeTheory.Tori.Characters.LabelPowers
import Canon.Lemmas.StatementNotions.SpectralLocalisation.PushEvaluation
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Tests of the prestack spread over the powers of a curve

* the points of `(X^ι)_dR` over an algebra are the tuples of points of `X` over its reduced
  components, so on the affine line the families of functions on them; it is the power of `X_dR`
  and its own de Rham prestack, and a map of labels composes a tuple with it;
* along these maps the Ran space is the colimit of the powers, in prestacks, and every prestack over
  it is the colimit of its restrictions to them;
* the incidences over a tuple are the points of its formal neighbourhood `D_x`: on the affine line
  the functions `b` with `∏ (b - a i) = 0` over the functions `a i`, for disjoint points those that
  are locally one of them, over a field the entries, on the curve `Spec k` exactly one, without
  labels none over a nonzero algebra;
* a point of `W_{X^ι}` has a value in `W` at each point of `D_x`, and along a diagonal it keeps
  those at the points of `D_{x ∘ φ}`: every family of values at the entries is kept at the entries
  `φ i`, without labels nothing is, and over pairs of tuples these maps are the restriction from the
  union; each point of `W` gives a constant map, each map from the incidences to `W` a point over
  every tuple, as the restrictions to the `D_x` of a map `X_dR ⟶ W`;
* over distinct rational points the fibre of `W_{X^ι}` is the power of `W`, so for `W = pt/G` its
  points are families of torsors; for one label `W_X` is the product of `W` with `X_dR`; with values
  in the point `W_{X^ι}` is `(X^ι)_dR`; without labels there is a point over every algebra even if
  `W` has points over no nonzero algebra; the prestack over `Ran(X)` restricts to the `W_{X^ι}`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat

namespace LanglandsStatement.RanPrestackSanity

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- The reduced components of an animated algebra. -/
abbrev reducedAlgebra (A : (animatedAlgebras k) _⦋0⦌) : CommAlgCat.{u} k :=
  ((animatedAlgebras.reducedPiZero k).app _ A).obj 0

/-- The empty scheme over `k`. -/
abbrev emptyScheme (k : Type u) [CommRing k] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Scheme.emptyTo (Spec (CommRingCat.of k)))

/-- A tuple of points over the reduced components is a point of `(X^ι)_dR`. -/
theorem exists_tuples_point (ι : Type u) (A : (animatedAlgebras k) _⦋0⦌)
    (x : ι → ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X)) :
    ∃ P : (tuplesDeRham X ι).points _⦋0⦌, (tuplesDeRham X ι).proj.app _ P = A :=
  ⟨elementsOverMk (animatedAlgebras.reducedPiZero k) (tupleFunctor X ι) A (ULift.up x),
    fst_elementsOverMk _ _ _⟩

/-- The points over an algebra are exactly these tuples. -/
theorem nonempty_tuples_equiv (ι : Type u) (A : (animatedAlgebras k) _⦋0⦌) :
    Nonempty ((ι → ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X)) ≃
      {P : (tuplesDeRham X ι).points _⦋0⦌ // (tuplesDeRham X ι).proj.app _ P = A}) := by
  refine ⟨Equiv.ofBijective (fun x => ⟨elementsOverMk (animatedAlgebras.reducedPiZero k)
    (tupleFunctor X ι) A (ULift.up x), fst_elementsOverMk _ _ _⟩)
    ⟨fun x y h => congrArg ULift.down (elementsOverMk_injective _ (congrArg Subtype.val h)), ?_⟩⟩
  rintro ⟨P, hP⟩
  obtain ⟨σ, a, rfl⟩ := exists_elementsOverMk (animatedAlgebras.reducedPiZero k) P
  obtain rfl : σ = A := (fst_elementsOverMk _ σ a).symm.trans hP
  exact ⟨a.down, Subtype.ext rfl⟩

/-- Elements of tuples with one entry and points of the scheme. -/
def unitElementsIso :
    (nerve (tupleFunctor X PUnit.{u + 1}).Elements : SSet.{u + 1}) ≅
      (ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X)).points where
  hom := nerveMap
    { obj a := ⟨a.1, a.2.down PUnit.unit⟩
      map {a b} f := ⟨f.1, congrArg (fun t => t.down PUnit.unit) f.2⟩ }
  inv := nerveMap
    { obj a := ⟨a.1, ULift.up fun _ => a.2⟩
      map {a b} f := ⟨f.1, ULift.ext _ _ (funext fun _ => f.2)⟩ }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- For one label `(X^ι)_dR` is the de Rham prestack of `X`. -/
theorem nonempty_tuplesDeRham_unit_iso :
    Nonempty (tuplesDeRham X PUnit.{u + 1} ≅ schemeDeRham X) := by
  let r := animatedAlgebras.reducedPiZero k
  let π := (ClassicalPrestack.ofFunctor
    ((Scheme.schemePoints (CommRingCat.of k)).obj X)).pointsProjection
  have hT : IsPullback (pullback.fst r (nerveMap (CategoryOfElements.π (tupleFunctor X PUnit))))
      (pullback.snd _ _ ≫ (unitElementsIso X).hom) r π :=
    (IsPullback.of_hasPullback r _).of_iso (Iso.refl _) (Iso.refl _) (unitElementsIso X)
      (Iso.refl _) (by simp) (by simp) (by simp)
      ((Category.comp_id _).trans rfl)
  let hS := (isPullback_fibreProduct π r).flip
  exact ⟨ObjectProperty.isoMk _ (Over.isoMk (hT.isoIsPullback _ _ hS)
    (hT.isoIsPullback_hom_fst _ _ hS))⟩

/-- A map of labels composes a tuple with it. -/
theorem tuplesDiagonal_point {ι κ : Type u} (φ : ι → κ) (A : (animatedAlgebras k) _⦋0⦌)
    (x : (tupleFunctor X κ).obj (reducedAlgebra A)) :
    (Prestack.Hom.points (tuplesDiagonal X φ)).app _
        (elementsOverMk (animatedAlgebras.reducedPiZero k) (tupleFunctor X κ) A x) =
      elementsOverMk (animatedAlgebras.reducedPiZero k) (tupleFunctor X ι) A
        (ULift.up (x.down ∘ φ)) :=
  elementsOverMap_mk _ (tupleDiagonal X φ) A x

/-- The point of `(X^ι)_dR` over `A` of a tuple of points over the reduced components of `A`. -/
def tuplePoint {ι : Type u} (A : (animatedAlgebras k) _⦋0⦌)
    (x : ι → ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X)) :
    (tuplesDeRham X ι).points _⦋0⦌ :=
  elementsOverMk (animatedAlgebras.reducedPiZero k) (tupleFunctor X ι) A (ULift.up x)

variable {X} in
/-- A diagonal composes a tuple with the map of labels. -/
theorem tuplesDiagonal_tuplePoint {ι κ : Type u} (φ : ι → κ) (A : (animatedAlgebras k) _⦋0⦌)
    (x : κ → ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X)) :
    (Prestack.Hom.points (tuplesDiagonal X φ)).app _ (tuplePoint X A x) =
      tuplePoint X A (x ∘ φ) :=
  elementsOverMap_mk _ (tupleDiagonal X φ) A (ULift.up x)

variable {X} in
/-- Different tuples are different points. -/
theorem tuplePoint_injective {ι : Type u} (A : (animatedAlgebras k) _⦋0⦌) :
    Function.Injective (tuplePoint (ι := ι) X A) :=
  fun _ _ h => congrArg ULift.down (elementsOverMk_injective _ h)

/-- A tuple whose entries are those of a tuple `s` of different points is the image of `s` under the
diagonal of exactly one surjection. -/
theorem existsUnique_diagonal {ι κ : Type u} (A : (animatedAlgebras k) _⦋0⦌)
    {s : κ → ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X)}
    (hs : Function.Injective s)
    {t : ι → ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X)}
    (h : Set.range t = Set.range s) :
    ∃! φ : ι → κ, Function.Surjective φ ∧
      (Prestack.Hom.points (tuplesDiagonal X φ)).app _ (tuplePoint X A s) = tuplePoint X A t := by
  choose φ hφ using fun i => h ▸ Set.mem_range_self (f := t) i
  refine ⟨φ, ⟨fun j => ?_, ?_⟩, fun ψ hψ => funext fun i => hs ?_⟩
  · obtain ⟨i, hi⟩ := h.symm ▸ Set.mem_range_self (f := s) j
    exact ⟨i, hs ((hφ i).trans hi)⟩
  · exact (tuplesDiagonal_tuplePoint φ A s).trans (congrArg (tuplePoint X A) (funext hφ))
  · exact (congrFun (tuplePoint_injective A ((tuplesDiagonal_tuplePoint ψ A s).symm.trans hψ.2))
      i).trans (hφ i).symm

/-- The tuples are the points over the algebra. -/
theorem existsUnique_tuplePoint {ι : Type u} (P : (tuplesDeRham X ι).points _⦋0⦌) :
    ∃! x, tuplePoint X ((tuplesDeRham X ι).proj.app _ P) x = P := by
  obtain ⟨σ, a, rfl⟩ := exists_elementsOverMk (animatedAlgebras.reducedPiZero k) P
  have h : (tuplesDeRham X ι).proj.app (op ⦋0⦌) (elementsOverMk (animatedAlgebras.reducedPiZero k)
    (tupleFunctor X ι) σ a) = σ := fst_elementsOverMk _ σ a
  rw [h]
  exact ⟨a.down, rfl, fun x hx => tuplePoint_injective σ hx⟩

/-- On the affine line the tuples over `A` are the families of functions on the reduced components
of `A`, and the diagonals compose them with the maps of labels. -/
theorem exists_affineLine_coordinates (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ c : ∀ ι : Type u, (ι → reducedAlgebra A) ≃ {P : (tuplesDeRham
        (ClassicalLanglands.affineLine k) ι).points _⦋0⦌ // (tuplesDeRham _ ι).proj.app _ P = A},
      ∀ (ι κ : Type u) (φ : ι → κ) (a : κ → reducedAlgebra A),
        (Prestack.Hom.points (tuplesDiagonal _ φ)).app _ (c κ a).1 = (c ι (a ∘ φ)).1 := by
  refine ⟨fun ι => Equiv.ofBijective (fun a => ⟨tuplePoint _ A fun i =>
    ClassicalLanglands.linePoint (a i), fst_elementsOverMk _ _ _⟩) ⟨fun a b h => funext fun i => ?_,
      ?_⟩, fun ι κ φ a => tuplesDiagonal_tuplePoint φ A _⟩
  · exact ClassicalLanglands.bijective_linePoint.1
      (congrFun (tuplePoint_injective A (congrArg Subtype.val h)) i)
  · rintro ⟨P, rfl⟩
    obtain ⟨x, hx, -⟩ := existsUnique_tuplePoint _ P
    choose a ha using fun i => ClassicalLanglands.bijective_linePoint.2 (x i)
    exact ⟨a, Subtype.ext ((congrArg (tuplePoint _ _) (funext ha)).trans hx)⟩

variable {X} in
/-- A point over an algebra is a tuple. -/
theorem exists_tuplePoint_eq {ι : Type u} {P : (tuplesDeRham X ι).points _⦋0⦌}
    {A : (animatedAlgebras k) _⦋0⦌} (h : (tuplesDeRham X ι).proj.app _ P = A) :
    ∃ x, tuplePoint X A x = P := by
  subst h
  exact (existsUnique_tuplePoint X P).exists

/-- The entry of a tuple at a label, as the map along the inclusion of the label. -/
abbrev entryMap {ι : Type u} (i : ι) : tuplesDeRham X ι ⟶ tuplesDeRham X PUnit.{u + 1} :=
  tuplesDiagonal X fun _ => i

variable {X} in
/-- Points over one algebra with the same entries agree. -/
theorem entryMap_ext {ι : Type u} {P P' : (tuplesDeRham X ι).points _⦋0⦌}
    {A : (animatedAlgebras k) _⦋0⦌} (h : (tuplesDeRham X ι).proj.app _ P = A)
    (h' : (tuplesDeRham X ι).proj.app _ P' = A)
    (he : ∀ i, (Prestack.Hom.points (entryMap X i)).app _ P =
      (Prestack.Hom.points (entryMap X i)).app _ P') : P = P' := by
  obtain ⟨x, rfl⟩ := exists_tuplePoint_eq h
  obtain ⟨x', rfl⟩ := exists_tuplePoint_eq h'
  refine congrArg _ (funext fun i => ?_)
  have e := he i
  rw [tuplesDiagonal_tuplePoint, tuplesDiagonal_tuplePoint] at e
  exact congrFun (tuplePoint_injective A e) PUnit.unit

/-- **The prestack `(X^ι)_dR` is the power of `X_dR`** by the entries, and the diagonal of a map of
labels `φ` has the entries at the labels `φ i`. -/
theorem nonempty_isLimit_entryMap (ι : Type u) :
    Nonempty (IsLimit (Fan.mk (tuplesDeRham X ι) (entryMap X))) ∧
      ∀ (κ : Type u) (φ : ι → κ) (i : ι), tuplesDiagonal X φ ≫ entryMap X i = entryMap X (φ i) := by
  refine ⟨?_, fun κ φ i => (tuplesDiagonal_comp X (fun _ => i) φ).symm⟩
  have hd (κ : Type u) : IsDiscreteLeftFibration (tuplesDeRham X κ).proj :=
    isDiscreteLeftFibration_nerveElements _ _
  have hw {T T' : Prestack k} (g : T ⟶ T') (n) (v : T.points.obj n) :
      T'.proj.app _ ((Prestack.Hom.points g).app _ v) = T.proj.app _ v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.Hom.points_proj g) n) v
  have key (T : Prestack k) (t : ι → (T ⟶ tuplesDeRham X PUnit.{u + 1})) :
      ∃ f : T ⟶ tuplesDeRham X ι, ∀ i, f ≫ entryMap X i = t i := by
    choose x hx using fun i v => exists_tuplePoint_eq (hw (t i) (op ⦋0⦌) v)
    let e (v : T.points _⦋0⦌) := tuplePoint X (T.proj.app _ v) fun i => x i v PUnit.unit
    have he (v) : (tuplesDeRham X ι).proj.app _ (e v) = T.proj.app _ v := fst_elementsOverMk _ _ _
    have hi (i v) : (Prestack.Hom.points (entryMap X i)).app _ (e v) =
        (Prestack.Hom.points (t i)).app _ v :=
      (tuplesDiagonal_tuplePoint _ _ _).trans (hx i v)
    have hE (f : T.points _⦋1⦌) :
        vertexOf ((hd ι).liftSimplex T.proj e he f) 1 = e (vertexOf f 1) := by
      let y := (hd ι).liftSimplex T.proj e he f
      have hy : (tuplesDeRham X ι).proj.app _ y = T.proj.app _ f := (hd ι).app_liftSimplex _ _ _ _
      refine entryMap_ext ((vertexOf_app _ y 1).symm.trans ((congrArg (vertexOf · 1) hy).trans
        (vertexOf_app _ f 1))) (he _) fun i => ?_
      have h : (Prestack.Hom.points (entryMap X i)).app _ y =
          (Prestack.Hom.points (t i)).app _ f :=
        (hd PUnit).simplex_ext ((hw _ _ _).trans (hy.trans (hw _ _ _).symm))
          ((vertexOf_app _ y 0).trans ((congrArg _ ((hd ι).start_liftSimplex _ _ _ _)).trans
            ((hi i _).trans (vertexOf_app _ f 0).symm)))
      exact (vertexOf_app _ y 1).symm.trans ((congrArg (vertexOf · 1) h).trans
        ((vertexOf_app _ f 1).trans (hi i _).symm))
    let g : T ⟶ tuplesDeRham X ι := ObjectProperty.homMk (Over.homMk
      ((hd ι).liftMap T.proj e he hE) ((hd ι).liftMap_comp T.proj e he hE))
    exact ⟨g, fun i => ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((hd PUnit).hom_ext
      ((Prestack.Hom.points_proj (g ≫ entryMap X i)).trans (Prestack.Hom.points_proj (t i)).symm)
      fun v => (congrArg _ ((hd ι).liftMap_app_vertex T.proj e he hE v)).trans (hi i v)))⟩
  choose f hf using fun s : Fan fun _ : ι => tuplesDeRham X PUnit.{u + 1} => key s.pt s.proj
  refine ⟨Fan.IsLimit.mk _ f hf fun s g hg => ObjectProperty.hom_ext _
    (Over.OverMorphism.ext ((hd ι).hom_ext ((Prestack.Hom.points_proj g).trans
      (Prestack.Hom.points_proj (f s)).symm) fun v =>
        entryMap_ext (hw g _ v) (hw (f s) _ v) fun i => ?_))⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Prestack.Hom.points
    ((hg i).trans (hf s i).symm)) (op ⦋0⦌)) v

/-- The powers of `X` with their diagonals, over non-empty finite sets and surjections. -/
def powersDiagram : FiniteSurjections.{u}ᵒᵖ ⥤ Prestack k where
  obj I := tuplesDeRham X I.unop.carrier
  map f := tuplesDiagonal X f.unop.toFun
  map_id _ := tuplesDiagonal_id X
  map_comp f g := tuplesDiagonal_comp X g.unop.toFun f.unop.toFun

/-- The sets of entries, as maps from the powers to the Ran space. -/
def entriesCocone : Cocone (powersDiagram X) where
  pt := Prestack.ranSpace X
  ι :=
    { app I := LanglandsSpectral.tupleRange X I.unop.carrier
      naturality _ _ f := (LanglandsSpectral.tuplesDiagonal_tupleRange X f.unop.surjective).trans
        (Category.comp_id _).symm }

/-- **The Ran space is the colimit of the powers along their diagonals**, in prestacks (4.1.2). -/
theorem nonempty_isColimit_entriesCocone : Nonempty (IsColimit (entriesCocone X)) :=
  LanglandsSpectral.nonempty_isColimit_of_restrictions X _ (𝟙 _) (fun _ => 𝟙 _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) fun _ => IsPullback.id_vert _

/-- The tuples over reduced components as the de Rham prestack of a functor of sets. -/
def tuplesIso (ι : Type u) : tuplesDeRham X ι ≅
    deRhamOfFunctor.obj (marks (Prestack.algebraPoints X) ι) :=
  have : IsIso (LanglandsSpectral.elementsToDeRham (LanglandsSpectral.tupleMarks X ι).hom) :=
    have : IsIso ((Over.forget _).map (LanglandsSpectral.elementsToDeRham
        (LanglandsSpectral.tupleMarks X ι).hom)) :=
      LanglandsSpectral.isIso_elementsToDeRham (LanglandsSpectral.tupleMarks X ι).hom
    isIso_of_reflects_iso _ (Over.forget _)
  ObjectProperty.isoMk _ (@asIso _ _ _ _ _ this)

/-- The powers, their diagonals and the sets of entries are the diagram and the cocone that the file
on the Ran space has. -/
theorem exists_iso_deRhamPowers :
    ∃ e : Prestack.ranIndexForget ⋙ powersDiagram X ≅ Prestack.deRhamPowers X,
      ∀ I, e.hom.app I ≫ (Prestack.ranPrestackCocone X).ι.app I =
        (entriesCocone X).ι.app (Prestack.ranIndexForget.obj I) :=
  ⟨NatIso.ofComponents (fun I => tuplesIso X (Prestack.ranIndexForget.obj I).unop.carrier)
    fun {_ _} f => ObjectProperty.hom_ext _ (LanglandsSpectral.elementsToDeRham_naturality
      (LanglandsSpectral.tupleMarks X _).hom (LanglandsSpectral.tupleMarks X _).hom _
        ((powers (Prestack.algebraPoints X)).map (Prestack.ranIndexForget.map f)) rfl),
    fun _ => rfl⟩

open MonoidalCategory in
/-- `(X^ι)_dR` is its own de Rham prestack: the natural map is an isomorphism. -/
theorem isIso_of_isToDeRham {ι : Type u}
    {η : tuplesDeRham X ι ⟶ Prestack.deRham (tuplesDeRham X ι)} (hη : Prestack.IsToDeRham η) :
    IsIso η := by
  let e := tuplesIso X ι
  let D : Prestack k ⥤ Prestack k :=
    { obj := Prestack.deRham, map := Prestack.deRhamMap, map_id _ := rfl, map_comp _ _ := rfl }
  have : IsIso (Prestack.deRhamMap e.hom) := (D.mapIso e).isIso_hom
  obtain ⟨θ, hθ, H, hH, h₀, h₁⟩ := hη
  have h : IsIso (e.inv ≫ η ≫ Prestack.deRhamMap e.hom) := by
    refine Prestack.isIso_toDeRham _ ⟨θ, hθ,
      Prestack.Hom.points e.inv ▷ Δ[1] ≫ H ≫ Prestack.Hom.points e.hom, ?_, ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, Prestack.Hom.points_proj, hH,
        ← comp_whiskerRight_assoc, Prestack.Hom.points_proj]
    · rw [SSet.ι₀_comp_assoc, reassoc_of% h₀]
      exact congrArg Prestack.Hom.points e.inv_hom_id
    · rw [SSet.ι₁_comp_assoc, reassoc_of% h₁]
      rfl
  exact (isIso_comp_right_iff η (Prestack.deRhamMap e.hom)).1 ((isIso_comp_left_iff e.inv _).1 h)

/-- On points: maps out of the tuples of all non-empty finite sets agree along the diagonals of
surjections exactly when they come from a map out of the finite subsets, and from one only. -/
theorem diagonals_iff_ranSpace {T : Type*}
    (f : ∀ I : FiniteSurjections.{u}, (tuplesDeRham X I.carrier).points _⦋0⦌ → T) :
    (∀ (I J : FiniteSurjections.{u}) (φ : I ⟶ J) (P : (tuplesDeRham X J.carrier).points _⦋0⦌),
        f I ((Prestack.Hom.points (tuplesDiagonal X φ.toFun)).app _ P) = f J P) ↔
      ∃! g : (Prestack.ranSpace X).points _⦋0⦌ → T, ∀ (I : FiniteSurjections.{u}) P,
        f I P = g ((Prestack.Hom.points (LanglandsSpectral.tupleRange X I.carrier)).app _ P) := by
  constructor
  · intro hf
    choose t s hs hu using LanglandsSpectral.exists_universal_tuple X
    have key : ∀ (I : FiniteSurjections.{u}) (P : (tuplesDeRham X I.carrier).points _⦋0⦌),
        f I P = f (ULift.down (t ((Prestack.Hom.points
          (LanglandsSpectral.tupleRange X I.carrier)).app _ P))) (s _) := fun I P => by
      obtain ⟨φ, hφ, -⟩ := hu _ (AsSmall.up.obj I) P rfl
      exact (congrArg (f I) hφ).symm.trans (hf I _ (ULift.down φ) _)
    refine ⟨fun S => f (ULift.down (t S)) (s S), key, fun g hg => funext fun S => ?_⟩
    exact (congrArg g (hs S)).symm.trans (hg _ _).symm
  · rintro ⟨g, hg, -⟩ I J φ P
    refine (hg I _).trans ((congrArg g ?_).trans (hg J P).symm)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Prestack.Hom.points
      (LanglandsSpectral.tuplesDiagonal_tupleRange X φ.surjective)) (op ⦋0⦌)) P

/-- The point of an incidence over a commutative algebra, as a tuple with one entry. -/
def markFunctor (ι : Type u) : incidenceFunctor X ι ⟶ tupleFunctor X PUnit.{u + 1} where
  app _ := ↾fun p => ULift.up fun _ => p.down.1.2

/-- The point of an incidence, as a tuple with one entry. -/
def incidenceMark (ι : Type u) :
    (incidenceDeRham X ι).left ⟶ (tuplesDeRham X PUnit.{u + 1}).points :=
  (elementsOverMap (animatedAlgebras.reducedPiZero k) (markFunctor X ι)).left

variable {X} in
/-- Whether `y` is the point of an incidence over the tuple `x`. -/
def IsIncident {ι : Type u} (A : (animatedAlgebras k) _⦋0⦌)
    (x : ι → ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X))
    (y : (algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X) : Prop :=
  ∃ Q : (incidenceDeRham X ι).left _⦋0⦌, (incidenceDeRham X ι).hom.app _ Q = tuplePoint X A x ∧
    (incidenceMark X ι).app _ Q = tuplePoint X A fun _ => y

variable {X} in
/-- The points of the incidences are those in the graphs. -/
theorem isIncident_iff_liesInGraphs {ι : Type u} (A : (animatedAlgebras k) _⦋0⦌)
    (x : ι → ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X))
    (y : (algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X) :
    IsIncident A x y ↔
      ClassicalLanglands.LiesInGraphs (fun i => (x i).left) (𝟙 _) y.left := by
  constructor
  · rintro ⟨Q, hx, hy⟩
    obtain ⟨σ, ⟨⟨⟨x', y'⟩, h⟩⟩, rfl⟩ := exists_elementsOverMk (animatedAlgebras.reducedPiZero k) Q
    replace hx := (elementsOverMap_mk (animatedAlgebras.reducedPiZero k) (incidenceTuple X ι) σ
      ⟨⟨(x', y'), h⟩⟩).symm.trans hx
    replace hy := (elementsOverMap_mk (animatedAlgebras.reducedPiZero k) (markFunctor X ι) σ
      ⟨⟨(x', y'), h⟩⟩).symm.trans hy
    obtain rfl : σ = A := by
      have := congrArg ((tuplesDeRham X ι).proj.app (op ⦋0⦌)) hx
      exact (fst_elementsOverMk _ σ _).symm.trans (this.trans (fst_elementsOverMk _ A _))
    obtain rfl : x' = x := congrArg ULift.down (elementsOverMk_injective _ hx)
    obtain rfl : y' = y :=
      congrFun (congrArg ULift.down (elementsOverMk_injective _ hy)) PUnit.unit
    exact h
  · intro h
    exact ⟨elementsOverMk (animatedAlgebras.reducedPiZero k) (incidenceFunctor X ι) A ⟨⟨(x, y), h⟩⟩,
      elementsOverMap_mk _ (incidenceTuple X ι) A _, elementsOverMap_mk _ (markFunctor X ι) A _⟩

/-- The reduced components are reduced. -/
instance isReduced_reducedAlgebra (A : (animatedAlgebras k) _⦋0⦌) :
    _root_.IsReduced (reducedAlgebra A) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)

variable {X} in
/-- **The incidences over a tuple `x` are the points of the formal neighbourhood `D_x`** of 4.1.3:
for separated `X` the point `y` is one exactly when its graph factors through an infinitesimal
neighbourhood of the union of the graphs of `x`. -/
theorem isIncident_iff_formalNeighbourhood [IsSeparated X.hom] {ι : Type u} [Fintype ι]
    (A : (animatedAlgebras k) _⦋0⦌)
    (x : ι → ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X))
    (y : (algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X) :
    IsIncident A x y ↔ ∃ n : ℕ, ClassicalLanglands.graphsIdeal x ^ (n + 1) ≤
      (pullback.lift y.left (𝟙 _) ((Over.w y).trans (Category.id_comp _).symm)).ker := by
  have : IsReduced ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A))).left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of (reducedAlgebra A))))
  exact (isIncident_iff_liesInGraphs A x y).trans
    (LanglandsTheory.GraphUnion.liesInGraphs_iff_exists_pow_le_ker x y)

/-- On the affine line the incidences over the functions `a i` are the functions `b` with
`∏ (b - a i) = 0`. -/
theorem isIncident_affineLine {ι : Type u} [Fintype ι] (A : (animatedAlgebras k) _⦋0⦌)
    (a : ι → reducedAlgebra A) (b : reducedAlgebra A) :
    IsIncident A (fun i => ClassicalLanglands.linePoint (a i)) (ClassicalLanglands.linePoint b) ↔
      ∏ i, (b - a i) = 0 :=
  ((isIncident_iff_liesInGraphs A _ _).trans
    (ClassicalLanglands.liesInGraphs_linePoint a b)).trans isNilpotent_iff_eq_zero

/-- **The neighbourhood of disjoint points is the disjoint union of those of the points** (4.2.2):
if the differences of the functions `a i` are invertible, the incidences over them are the functions
that are locally one of the `a i`. -/
theorem isIncident_affineLine_disjoint {ι : Type u} [Fintype ι] (A : (animatedAlgebras k) _⦋0⦌)
    {a : ι → reducedAlgebra A} (ha : Pairwise fun i j => IsUnit (a i - a j))
    (b : reducedAlgebra A) :
    IsIncident A (fun i => ClassicalLanglands.linePoint (a i)) (ClassicalLanglands.linePoint b) ↔
      ∃ e : ι → reducedAlgebra A, CompleteOrthogonalIdempotents e ∧ b = ∑ i, e i * a i :=
  (isIncident_affineLine A a b).trans (ClassicalLanglands.prod_sub_eq_zero_iff ha b)

variable {X} in
/-- Over a field the incidences over a tuple are its entries, each once. -/
theorem isIncident_field {ι : Type u} (A : (animatedAlgebras k) _⦋0⦌)
    (hA : IsField (reducedAlgebra A))
    (x : ι → ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X))
    (y : (algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X) :
    IsIncident A x y ↔ y ∈ Set.range x := by
  refine (isIncident_iff_liesInGraphs A x y).trans ⟨fun h => ?_, ?_⟩
  · let := hA.toField
    obtain ⟨i, hi⟩ := ClassicalLanglands.MarkedPointsSanity.markedIncidence_field
      (K := reducedAlgebra A) _ (⟨(x, y), h⟩ : (ClassicalLanglands.markedIncidence X ι).obj
        (op ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)))))
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, rfl⟩ t
    exact ⟨i, by simp⟩

/-- Over a product of two algebras the incidences over the pair of `0` and `1` are more than these:
its idempotents. -/
theorem exists_isIncident_not_entry [Nontrivial k] :
    ∃ (A : (animatedAlgebras k) _⦋0⦌) (b : reducedAlgebra A),
      IsIncident A (fun i : ULift.{u} Bool => ClassicalLanglands.linePoint (cond i.down 1 0))
        (ClassicalLanglands.linePoint b) ∧ b ≠ 0 ∧ b ≠ 1 := by
  let R : CommAlgCat.{u} k := CommAlgCat.of k (k × k)
  let A := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)
  obtain ⟨e⟩ := nonempty_reducedPiZero_ofAlgebraFunctor_iso k R
  let g : k × k →+* reducedAlgebra A :=
    e.inv.hom.toRingHom.comp (Ideal.Quotient.mk (nilradical (k × k)))
  have hg : ∀ r : k × k, g r = 0 → IsNilpotent r := fun r hr => by
    have h := congrArg e.hom.hom hr
    rw [map_zero] at h
    refine mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 (Eq.trans ?_ h))
    exact (ConcreteCategory.congr_hom e.inv_hom_id _).symm
  refine ⟨A, g (1, 0), (isIncident_affineLine A _ _).2 ?_, fun h => ?_, fun h => ?_⟩
  · rw [← Equiv.prod_comp Equiv.ulift.symm, Fintype.prod_bool]
    change (g (1, 0) - 1) * (g (1, 0) - 0) = 0
    rw [sub_zero, sub_mul, one_mul, ← map_mul, Prod.mk_mul_mk, one_mul, zero_mul, sub_self]
  · obtain ⟨n, hn⟩ := hg _ h
    exact one_ne_zero ((one_pow n).symm.trans (congrArg Prod.fst hn))
  · obtain ⟨n, hn⟩ := hg ((1, 0) - 1) (by rw [map_sub, map_one, h, sub_self])
    have h' : ((0 : k) - 1) ^ n = 0 := congrArg Prod.snd hn
    rw [zero_sub, neg_pow, one_pow, mul_one] at h'
    exact (IsUnit.neg isUnit_one).pow n |>.ne_zero h'

/-- Without labels a point of the incidence lives over an algebra with vanishing reduced
components. -/
theorem subsingleton_of_incidence_empty
    (Q : (incidenceDeRham X PEmpty.{u + 1}).left _⦋0⦌) :
    Subsingleton (reducedAlgebra ((tuplesDeRham X PEmpty.{u + 1}).proj.app _
      ((incidenceDeRham X PEmpty.{u + 1}).hom.app _ Q))) := by
  obtain ⟨σ, a, rfl⟩ := exists_elementsOverMk (animatedAlgebras.reducedPiZero k) Q
  have h : (tuplesDeRham X PEmpty.{u + 1}).proj.app _ ((incidenceDeRham X PEmpty.{u + 1}).hom.app _
      (elementsOverMk (animatedAlgebras.reducedPiZero k) _ σ a)) = σ :=
    (congrArg _ (elementsOverMap_mk _ (incidenceTuple X _) σ a)).trans (fst_elementsOverMk _ _ _)
  rw [h]
  refine not_nontrivial_iff_subsingleton.1 fun _ => ?_
  exact (a.down.2 (Classical.arbitrary (PrimeSpectrum (reducedAlgebra σ)))).choose.elim

/-- Each label gives a point of the incidence over every tuple. -/
theorem exists_incidence_point {ι : Type u} (i : ι) (P : (tuplesDeRham X ι).points _⦋0⦌) :
    ∃ Q : (incidenceDeRham X ι).left _⦋0⦌, (incidenceDeRham X ι).hom.app _ Q = P := by
  obtain ⟨σ, a, rfl⟩ := exists_elementsOverMk (animatedAlgebras.reducedPiZero k) P
  exact ⟨elementsOverMk (animatedAlgebras.reducedPiZero k) (incidenceFunctor X ι) σ
    (ULift.up ⟨(a.down, a.down i), fun t => ⟨i, by simp⟩⟩),
    elementsOverMap_mk _ (incidenceTuple X ι) σ _⟩

/-- With values in the point the spread prestack is `(X^ι)_dR`. -/
theorem isIso_spreadProj_point (ι : Type u) :
    IsIso (Prestack.Hom.points (spreadProj X (Prestack.point k) ι)) := by
  have key : ∀ {U : Over (tuplesDeRham X ι).points}
      (a b : U ⟶ targetOverTuples X (Prestack.point k) ι), a = b := by
    have : ∀ {U : Over (tuplesDeRham X ι).points}
        (a : U ⟶ targetOverTuples X (Prestack.point k) ι),
        a.left ≫ pullback.fst _ _ = U.hom ≫ (tuplesDeRham X ι).proj := fun {U} a =>
      (congrArg (a.left ≫ ·) (Category.comp_id _).symm).trans ((congrArg (a.left ≫ ·)
        pullback.condition).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w a))))
    intro U a b
    exact Over.OverMorphism.ext (pullback.hom_ext ((this a).trans (this b).symm)
      ((Over.w a).trans (Over.w b).symm))
  have : ∀ n, IsIso ((mappingFibration (incidenceDeRham X ι)
      (targetOverTuples X (Prestack.point k) ι)).hom.app n) := fun n =>
    (isIso_iff_bijective _).2 ⟨fun (x : MappingSimplex _ _ n) (y : MappingSimplex _ _ n)
        (h : SSet.yonedaEquiv x.base = SSet.yonedaEquiv y.base) =>
      MappingSimplex.eq_of_map_eq (SSet.yonedaEquiv.injective h) (key _ _),
      fun σ => ⟨MappingSimplex.mk (SSet.yonedaEquiv.symm σ)
        (Over.homMk (pullback.lift (((arrowsOut _).obj _).hom ≫ (tuplesDeRham X ι).proj)
          ((arrowsOut _).obj _).hom (Category.comp_id _)) (pullback.lift_snd _ _ _)),
        Equiv.apply_symm_apply _ _⟩⟩
  exact NatIso.isIso_of_isIso_app (mappingFibration (incidenceDeRham X ι)
    (targetOverTuples X (Prestack.point k) ι)).hom

/-- The point of the empty scheme under the incidence without labels. -/
def incidenceEmptyPoint :
    incidenceFunctor X PEmpty.{u + 1} ⟶ tupleFunctor (emptyScheme k) PUnit.{u + 1} where
  app R := ↾fun p =>
    have : IsEmpty (unop (specOver.obj R)).left :=
      ⟨fun t => (p.down.2 t).choose.elim⟩
    ULift.up fun _ => Over.homMk (isInitialOfIsEmpty.to _) (isInitialOfIsEmpty.hom_ext _ _)
  naturality R R' f := by
    ext p
    have : IsEmpty (unop (specOver.obj R')).left :=
      ⟨fun t => (((incidenceFunctor X PEmpty.{u + 1}).map f p).down.2 t).choose.elim⟩
    exact ULift.ext _ _ (funext fun _ => Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _))

/-- Without labels there is a point over every algebra, whatever `W`: the empty scheme's points,
which lie only over algebras with vanishing reduced components, receive the incidence. -/
theorem exists_spread_point_empty (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ P : (spreadPrestack X (tuplesDeRham (emptyScheme k) PUnit.{u + 1}) PEmpty.{u + 1}).points
        _⦋0⦌,
      (spreadPrestack X (tuplesDeRham (emptyScheme k) PUnit.{u + 1}) PEmpty.{u + 1}).proj.app _ P =
        A := by
  obtain ⟨T, rfl⟩ := exists_tuples_point X PEmpty.{u + 1} A (fun i => i.elim)
  let N := incidenceDeRham X PEmpty.{u + 1}
  let g := (elementsOverMap (animatedAlgebras.reducedPiZero k) (incidenceEmptyPoint X)).left
  have hg : g ≫ (tuplesDeRham (emptyScheme k) PUnit.{u + 1}).proj =
      N.hom ≫ (tuplesDeRham X PEmpty.{u + 1}).proj :=
    (Over.w (elementsOverMap _ _)).trans (Over.w (elementsOverMap _ _)).symm
  exact ⟨MappingSimplex.mk (SSet.yonedaEquiv.symm T) (Over.homMk
    (pullback.lift (pullback.snd _ N.hom ≫ g) (pullback.snd _ N.hom ≫ N.hom)
      ((Category.assoc _ _ _).trans ((congrArg _ hg).trans (Category.assoc _ _ _).symm)))
        (pullback.lift_snd _ _ _)),
    congrArg _ (Equiv.apply_symm_apply _ _)⟩

/-- With a label every point of the spread prestack has a value in `W` over its algebra. -/
theorem exists_value {ι : Type u} (i : ι) (W : Prestack k)
    (P : (spreadPrestack X W ι).points _⦋0⦌) :
    ∃ w : W.points _⦋0⦌, W.proj.app _ w = (spreadPrestack X W ι).proj.app _ P := by
  let x : MappingSimplex (incidenceDeRham X ι) (targetOverTuples X W ι) (op ⦋0⦌) := P
  obtain ⟨Q, hQ⟩ := exists_incidence_point X i (SSet.yonedaEquiv x.base)
  have hz : SSet.yonedaEquiv.symm Q ≫ (incidenceDeRham X ι).hom = x.base :=
    SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hQ)
  let v := mappingFibration.evalSimplex x (SSet.yonedaEquiv.symm Q) hz
  refine ⟨(pullback.fst W.proj (tuplesDeRham X ι).proj).app _ v, ?_⟩
  have hv : (targetOverTuples X W ι).hom.app _ v = SSet.yonedaEquiv x.base :=
    (mappingFibration.evalSimplex_hom x _ hz).trans
      ((congrArg _ (Equiv.apply_symm_apply _ _)).trans hQ)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := W.proj)
    (g := (tuplesDeRham X ι).proj)) (op ⦋0⦌)) v
  exact Eq.trans h (congrArg (fun t => (tuplesDeRham X ι).proj.app (op ⦋0⦌) t) hv)

/-- Restriction along a diagonal keeps the point of an incidence. -/
theorem incidenceRestrict_incidenceMark {ι κ : Type u} (φ : ι → κ) :
    (incidenceRestrict X φ).left ≫ incidenceMark X κ =
      pullback.fst (incidenceDeRham X ι).hom _ ≫ incidenceMark X ι := by
  let r := animatedAlgebras.reducedPiZero k
  have := isIso_elementPairsComparison r (incidenceTuple X ι) (tupleDiagonal X φ)
  refine (cancel_epi (elementPairsComparison r (incidenceTuple X ι) (tupleDiagonal X φ))).1 ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (comparison_incidenceRestrict X φ)).trans (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (elementPairsComparison_fst r _ _))).symm))
  exact (congrArg CommaMorphism.left (elementsOverMap_comp r _ _)).symm.trans
    (congrArg CommaMorphism.left (elementsOverMap_comp r (elementPairs.fst _ _) (markFunctor X ι)))

variable {X} in
/-- An incidence is determined by its tuple and its point. -/
theorem incidence_ext {ι : Type u} {Q Q' : (incidenceDeRham X ι).left _⦋0⦌}
    (h : (incidenceDeRham X ι).hom.app _ Q = (incidenceDeRham X ι).hom.app _ Q')
    (hm : (incidenceMark X ι).app _ Q = (incidenceMark X ι).app _ Q') : Q = Q' := by
  let r := animatedAlgebras.reducedPiZero k
  obtain ⟨σ, ⟨⟨⟨x, y⟩, hy⟩⟩, rfl⟩ := exists_elementsOverMk r Q
  obtain ⟨σ', ⟨⟨⟨x', y'⟩, hy'⟩⟩, rfl⟩ := exists_elementsOverMk r Q'
  replace h := (elementsOverMap_mk r (incidenceTuple X ι) σ ⟨⟨(x, y), hy⟩⟩).symm.trans
    (h.trans (elementsOverMap_mk r (incidenceTuple X ι) σ' ⟨⟨(x', y'), hy'⟩⟩))
  replace hm := (elementsOverMap_mk r (markFunctor X ι) σ ⟨⟨(x, y), hy⟩⟩).symm.trans
    (hm.trans (elementsOverMap_mk r (markFunctor X ι) σ' ⟨⟨(x', y'), hy'⟩⟩))
  obtain rfl : σ = σ' := (fst_elementsOverMk r σ _).symm.trans
    ((congrArg ((tuplesDeRham X ι).proj.app (op ⦋0⦌)) h).trans (fst_elementsOverMk r σ' _))
  obtain rfl : x = x' := congrArg ULift.down (elementsOverMk_injective _ h)
  obtain rfl : y = y' := congrFun (congrArg ULift.down (elementsOverMk_injective _ hm)) PUnit.unit
  rfl

variable {X} in
/-- An incidence over a tuple has a point. -/
theorem exists_incidenceMark_eq {ι : Type u} {A : (animatedAlgebras k) _⦋0⦌}
    {x : ι → ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X)}
    {Q : (incidenceDeRham X ι).left _⦋0⦌}
    (hQ : (incidenceDeRham X ι).hom.app _ Q = tuplePoint X A x) :
    ∃ y, (incidenceMark X ι).app _ Q = tuplePoint X A fun _ => y := by
  obtain ⟨σ, a, rfl⟩ := exists_elementsOverMk (animatedAlgebras.reducedPiZero k) Q
  obtain rfl : σ = A := (fst_elementsOverMk _ σ _).symm.trans
    ((congrArg ((tuplesDeRham X ι).proj.app (op ⦋0⦌))
      ((elementsOverMap_mk _ (incidenceTuple X ι) σ a).symm.trans hQ)).trans
        (fst_elementsOverMk _ A _))
  exact ⟨a.down.1.2, elementsOverMap_mk _ (markFunctor X ι) σ a⟩

/-- On the affine line the incidences over the functions `a i` are the functions `b` with
`∏ (b - a i) = 0`. -/
theorem nonempty_incidences_affineLine_equiv {ι : Type u} [Fintype ι]
    (A : (animatedAlgebras k) _⦋0⦌) (a : ι → reducedAlgebra A) :
    Nonempty ({b : reducedAlgebra A // ∏ i, (b - a i) = 0} ≃
      {Q : (incidenceDeRham (ClassicalLanglands.affineLine k) ι).left _⦋0⦌ //
        (incidenceDeRham (ClassicalLanglands.affineLine k) ι).hom.app _ Q =
          tuplePoint _ A fun i => ClassicalLanglands.linePoint (a i)}) := by
  choose Q hQ hm using fun b : {b : reducedAlgebra A // ∏ i, (b - a i) = 0} =>
    (isIncident_affineLine A a b.1).2 b.2
  refine ⟨Equiv.ofBijective (fun b => ⟨Q b, hQ b⟩) ⟨fun b c h => Subtype.ext ?_, fun ⟨P, hP⟩ => ?_⟩⟩
  · exact ClassicalLanglands.bijective_linePoint.1 (congrFun (tuplePoint_injective A
      ((hm b).symm.trans ((congrArg _ (congrArg Subtype.val h)).trans (hm c)))) PUnit.unit)
  · obtain ⟨y, hy⟩ := exists_incidenceMark_eq hP
    obtain ⟨b, rfl⟩ := ClassicalLanglands.bijective_linePoint.2 y
    exact ⟨⟨b, (isIncident_affineLine A a b).1 ⟨P, hP, hy⟩⟩, Subtype.ext
      (incidence_ext ((hQ _).trans hP.symm) ((hm _).trans hy.symm))⟩

variable {X} in
/-- Whether an incidence lies over the tuple of a point of `W_{X^ι}`. -/
def IsOver {ι : Type u} {W : Prestack k} (P : (spreadPrestack X W ι).points _⦋0⦌)
    (Q : (incidenceDeRham X ι).left _⦋0⦌) : Prop :=
  (incidenceDeRham X ι).hom.app _ Q = (Prestack.Hom.points (spreadProj X W ι)).app _ P

variable {X} in
/-- The value of a point of `W_{X^ι}` at an incidence over its tuple. -/
def valueAt {ι : Type u} {W : Prestack k} (P : (spreadPrestack X W ι).points _⦋0⦌)
    (Q : (incidenceDeRham X ι).left _⦋0⦌) (h : IsOver P Q) : W.points _⦋0⦌ :=
  (pullback.fst W.proj (tuplesDeRham X ι).proj).app _ (mappingFibration.evalSimplex
    (N := incidenceDeRham X ι) (W := targetOverTuples X W ι) P (SSet.yonedaEquiv.symm Q)
    (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg _ (Equiv.apply_symm_apply _ Q)).trans h))))

variable {X} in
/-- Along a diagonal the value at an incidence over `x ∘ φ` is that at the incidence over `x` with
the same point. -/
theorem valueAt_spreadDiagonal {ι κ : Type u} {W : Prestack k} (φ : ι → κ)
    (P : (spreadPrestack X W κ).points _⦋0⦌) (Q : (incidenceDeRham X ι).left _⦋0⦌)
    (Q' : (incidenceDeRham X κ).left _⦋0⦌)
    (h : IsOver ((Prestack.Hom.points (spreadDiagonal X W φ)).app _ P) Q) (h' : IsOver P Q')
    (hQ : (incidenceMark X ι).app _ Q = (incidenceMark X κ).app _ Q') :
    valueAt ((Prestack.Hom.points (spreadDiagonal X W φ)).app _ P) Q h = valueAt P Q' h' := by
  let b := MappingSimplex.base (N := incidenceDeRham X κ) (W := targetOverTuples X W κ) P
  have hz : SSet.yonedaEquiv.symm Q ≫ (incidenceDeRham X ι).hom =
      b ≫ Prestack.Hom.points (tuplesDiagonal X φ) := by
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg _ (Equiv.apply_symm_apply _ Q)).trans h))
  have e : pullback.lift (SSet.yonedaEquiv.symm Q) b hz ≫ (incidenceRestrict X φ).left =
      SSet.yonedaEquiv.symm Q' := by
    have hb : SSet.yonedaEquiv b = (Prestack.Hom.points (spreadProj X W κ)).app _ P := rfl
    refine SSet.yonedaEquiv.injective (incidence_ext ?_ ?_)
    · refine (SSet.yonedaEquiv_comp _ _).symm.trans (Eq.trans (congrArg SSet.yonedaEquiv
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (incidenceRestrict X φ))).trans
          (pullback.lift_snd _ _ _)))) (hb.trans (h'.symm.trans ?_)))
      exact congrArg _ (Equiv.apply_symm_apply _ Q').symm
    · refine (SSet.yonedaEquiv_comp _ _).symm.trans (Eq.trans (congrArg SSet.yonedaEquiv
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (incidenceRestrict_incidenceMark X φ)).trans ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (pullback.lift_fst _ _ _)))))) ?_)
      exact (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ Q)).trans
        (hQ.trans (congrArg _ (Equiv.apply_symm_apply _ Q').symm)))
  have hz' : (pullback.lift (SSet.yonedaEquiv.symm Q) b hz ≫ (incidenceRestrict X φ).left) ≫
      (incidenceDeRham X κ).hom = b :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (incidenceRestrict X φ))).trans
      (pullback.lift_snd _ _ _))
  have key := mappingFibration.evalSimplex_pushSimplex (isDiscreteLeftFibration_tuplesDiagonal X φ)
    (incidenceRestrict X φ) (targetRestrict X W φ) (n := op ⦋0⦌) P (SSet.yonedaEquiv.symm Q) hz hz'
  refine (congrArg ((pullback.fst W.proj (tuplesDeRham X ι).proj).app (op ⦋0⦌)) key).trans ?_
  have ht : (targetRestrict X W φ).left ≫ pullback.fst W.proj (tuplesDeRham X ι).proj =
      pullback.fst W.proj (tuplesDeRham X κ).proj := pullback.lift_fst _ _ _
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app ht (op ⦋0⦌)) _).trans ?_
  exact congrArg ((pullback.fst W.proj (tuplesDeRham X κ).proj).app (op ⦋0⦌))
    (mappingFibration.evalSimplex_congr rfl e)

/-- A map of labels carries the point of the base along its diagonal. -/
theorem spreadDiagonal_spreadProj {ι κ : Type u} (W : Prestack k) (φ : ι → κ) :
    spreadDiagonal X W φ ≫ spreadProj X W ι = spreadProj X W κ ≫ tuplesDiagonal X φ :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w
    (mappingFibration.pushBase (isDiscreteLeftFibration_tuplesDiagonal X φ)
      (incidenceRestrict X φ) (targetRestrict X W φ))))

variable {X} in
/-- Whether a point of `W_{X^ι}` over `A` has the value `w` at the point `y` of `X`. -/
def HasValue {ι : Type u} {W : Prestack k} {A : (animatedAlgebras k) _⦋0⦌}
    (P : (spreadPrestack X W ι).points _⦋0⦌)
    (y : (algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X) (w : W.points _⦋0⦌) : Prop :=
  ∃ Q h, (incidenceMark X ι).app _ Q = (tuplePoint X A fun _ => y) ∧ valueAt P Q h = w

variable {X} in
/-- **Along a diagonal a map out of `D_x` is restricted to `D_{x ∘ φ}`.** -/
theorem hasValue_spreadDiagonal_iff {ι κ : Type u} {W : Prestack k} (φ : ι → κ)
    {A : (animatedAlgebras k) _⦋0⦌}
    {x : κ → ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X)}
    {P : (spreadPrestack X W κ).points _⦋0⦌}
    (hP : (Prestack.Hom.points (spreadProj X W κ)).app _ P = tuplePoint X A x)
    {y : (algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X} {w : W.points _⦋0⦌} :
    HasValue ((Prestack.Hom.points (spreadDiagonal X W φ)).app _ P) y w ↔
      IsIncident A (x ∘ φ) y ∧ HasValue P y w := by
  have hφ : (Prestack.Hom.points (spreadProj X W ι)).app _
      ((Prestack.Hom.points (spreadDiagonal X W φ)).app _ P) = tuplePoint X A (x ∘ φ) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Prestack.Hom.points
      (spreadDiagonal_spreadProj X W φ)) (op ⦋0⦌)) P).trans
        ((congrArg _ hP).trans (tuplesDiagonal_tuplePoint φ A x))
  constructor
  · rintro ⟨Q, h, hy, rfl⟩
    have hQ : IsIncident A (x ∘ φ) y := ⟨Q, h.trans hφ, hy⟩
    obtain ⟨Q', h', hy'⟩ := (isIncident_iff_liesInGraphs A x y).2 fun t =>
      let ⟨i, hi⟩ := (isIncident_iff_liesInGraphs A _ y).1 hQ t
      ⟨φ i, hi⟩
    exact ⟨hQ, Q', h'.trans hP.symm, hy',
      (valueAt_spreadDiagonal φ P Q Q' h _ (hy.trans hy'.symm)).symm⟩
  · rintro ⟨⟨Q, h, hy⟩, Q', h', hy', rfl⟩
    exact ⟨Q, h.trans hφ.symm, hy, valueAt_spreadDiagonal φ P Q Q' _ h' (hy.trans hy'.symm)⟩

variable {X} in
/-- A map from the incidences to `W` gives a point of `W_{X^ι}` over each tuple, with these
values. -/
theorem exists_section {ι : Type u} {W : Prestack k} (v : (incidenceDeRham X ι).left ⟶ W.points)
    (hv : v ≫ W.proj = (incidenceDeRham X ι).hom ≫ (tuplesDeRham X ι).proj) :
    ∃ s : tuplesDeRham X ι ⟶ spreadPrestack X W ι, s ≫ spreadProj X W ι = 𝟙 _ ∧
      ∀ P Q h, valueAt ((Prestack.Hom.points s).app _ P) Q h = v.app _ Q := by
  let N := incidenceDeRham X ι
  let W' := targetOverTuples X W ι
  have hT : SSet.leftFibrations (𝟙 (tuplesDeRham X ι).points) :=
    MorphismProperty.rlp_of_isIso _ _
  let g : pullback (𝟙 (tuplesDeRham X ι).points) N.hom ⟶ W'.left :=
    pullback.lift (pullback.snd _ _ ≫ v) (pullback.snd _ _ ≫ N.hom)
      (by rw [Category.assoc, Category.assoc, hv])
  have hg : g ≫ pullback.fst W.proj (tuplesDeRham X ι).proj = pullback.snd _ _ ≫ v :=
    pullback.lift_fst _ _ _
  obtain ⟨e, he⟩ := mappingFibration.exists_uncurry_eq (N := N) (W := W')
    (T := Over.mk (𝟙 (tuplesDeRham X ι).points)) hT (Over.homMk g (pullback.lift_snd _ _ _))
  have hs : e.left ≫ (mappingFibration N W').hom = 𝟙 _ := Over.w e
  refine ⟨ObjectProperty.homMk (Over.homMk e.left ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hs).trans (Category.id_comp _)))),
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext hs), fun P Q h => ?_⟩
  have hPQ : SSet.yonedaEquiv.symm P ≫ 𝟙 _ = SSet.yonedaEquiv.symm Q ≫ N.hom := by
    refine (Category.comp_id _).trans (SSet.yonedaEquiv.injective ?_)
    refine (Equiv.apply_symm_apply _ P).trans (Eq.trans ?_ ((SSet.yonedaEquiv_comp _ _).trans
      (congrArg _ (Equiv.apply_symm_apply _ Q))).symm)
    exact ((h.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) P))).symm
  let p := SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm P) (SSet.yonedaEquiv.symm Q) hPQ)
  have key := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg CommaMorphism.left he)
    (op ⦋0⦌)) p
  have hP : (pullback.fst (𝟙 (tuplesDeRham X ι).points) N.hom).app _ p = P :=
    (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (pullback.lift_fst _ _ _)).trans (Equiv.apply_symm_apply _ P))
  have hQ : (pullback.snd (𝟙 (tuplesDeRham X ι).points) N.hom).app _ p = Q :=
    (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (pullback.lift_snd _ _ _)).trans (Equiv.apply_symm_apply _ Q))
  let l := pullback.lift (f := (mappingFibration N W').hom) (g := N.hom)
    (pullback.fst (𝟙 (tuplesDeRham X ι).points) N.hom ≫ e.left) (pullback.snd _ _)
    (by rw [Category.assoc, hs]; exact pullback.condition)
  have hl' : l ≫ pullback.fst (mappingFibration N W').hom N.hom = pullback.fst _ _ ≫ e.left :=
    pullback.lift_fst _ _ _
  have hl : (pullback.fst (mappingFibration N W').hom N.hom).app _ (l.app _ p) = e.left.app _ P :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hl' (op ⦋0⦌)) p).trans
      (congrArg (e.left.app (op ⦋0⦌)) hP)
  have hr' : l ≫ pullback.snd (mappingFibration N W').hom N.hom = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  have hr : (pullback.snd (mappingFibration N W').hom N.hom).app _ (l.app _ p) = Q :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hr' (op ⦋0⦌)) p).trans hQ
  refine (congrArg ((pullback.fst W.proj (tuplesDeRham X ι).proj).app (op ⦋0⦌))
    ((mappingFibration.evalSimplex_congr hl.symm (congrArg SSet.yonedaEquiv.symm hr.symm)
      (h' := mappingFibration.pairRight_hom _)).trans key)).trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) p).trans
    (congrArg (v.app (op ⦋0⦌)) hQ)

/-- **A map `f : X_dR ⟶ W` is restricted to each `D_x`**, as by the evaluation of local systems
(4.3.1): the point of `W_{X^ι}` over `x` has the value `f y` at `y`.  For `W = X_dR` these are the
inclusions of the `D_x` into `X`. -/
theorem exists_evaluation (ι : Type u) {W : Prestack k} (f : tuplesDeRham X PUnit.{u + 1} ⟶ W) :
    ∃ s : tuplesDeRham X ι ⟶ spreadPrestack X W ι, s ≫ spreadProj X W ι = 𝟙 _ ∧
      ∀ A (x : ι → ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X)) y,
        IsIncident A x y → HasValue ((Prestack.Hom.points s).app _ (tuplePoint X A x)) y
          ((Prestack.Hom.points f).app _ (tuplePoint X A fun _ => y)) := by
  obtain ⟨s, hs, h⟩ := exists_section (incidenceMark X ι ≫ Prestack.Hom.points f)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Prestack.Hom.points_proj f)).trans
      ((Over.w (elementsOverMap _ _)).trans (Over.w (elementsOverMap _ _)).symm)))
  refine ⟨s, hs, fun A x y ⟨Q, hx, hy⟩ => ⟨Q, hx.trans ?_, hy, (h _ Q _).trans
    (congrArg ((Prestack.Hom.points f).app (op ⦋0⦌)) hy)⟩⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Prestack.Hom.points hs)
    (op ⦋0⦌)) _).symm

/-- A point of `W` over a tuple gives a point of the spread prestack over that tuple, the constant
map: its value at every incidence is the given point. -/
theorem exists_constant (W : Prestack k) (ι : Type u) :
    ∃ e : targetOverTuples X W ι ⟶
        mappingFibration (incidenceDeRham X ι) (targetOverTuples X W ι),
      mappingFibration.uncurry e = Over.homMk (pullback.fst _ _) pullback.condition :=
  mappingFibration.exists_uncurry_eq (T := targetOverTuples X W ι)
    (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ W.property) _

/-- On the curve `Spec k` all labels collide: with a label, every tuple has exactly one incidence,
however many labels there are. -/
theorem isIso_incidenceDeRham_hom {ι : Type u} [Nonempty ι] :
    IsIso (incidenceDeRham (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ι).hom := by
  let X₀ := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  have : IsIso (incidenceTuple X₀ ι) := by
    have : ∀ R, IsIso ((incidenceTuple X₀ ι).app R) := fun R => by
      rw [isIso_iff_bijective]
      refine ⟨fun p q h => ULift.ext _ _ (Subtype.ext (Prod.ext (congrArg ULift.down h)
        (Over.mkIdTerminal.hom_ext _ _))), fun x => ?_⟩
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨ULift.up ⟨(x.down, x.down i), fun t => ⟨i, by simp⟩⟩, rfl⟩
    exact NatIso.isIso_of_isIso_app _
  refine ⟨(elementsOverMap (animatedAlgebras.reducedPiZero k) (inv (incidenceTuple X₀ ι))).left,
    ?_, ?_⟩
  · exact (congrArg CommaMorphism.left ((elementsOverMap_comp _ _ _).symm.trans
      ((congrArg (elementsOverMap _) (IsIso.hom_inv_id _)).trans (elementsOverMap_id _ _))))
  · exact (congrArg CommaMorphism.left ((elementsOverMap_comp _ _ _).symm.trans
      ((congrArg (elementsOverMap _) (IsIso.inv_hom_id _)).trans (elementsOverMap_id _ _))))

/-- Along a surjection of labels `W_{X^κ}` is the part of `W_{X^ι}` over the diagonal: nothing is
added over tuples with repetitions. -/
theorem isPullback_spreadDiagonal_points {ι κ : Type u} (W : Prestack k) {φ : ι → κ}
    (hφ : Function.Surjective φ) :
    IsPullback (Prestack.Hom.points (spreadDiagonal X W φ))
      (Prestack.Hom.points (spreadProj X W κ)) (Prestack.Hom.points (spreadProj X W ι))
      (Prestack.Hom.points (tuplesDiagonal X φ)) :=
  isPullback_spreadDiagonal X W hφ

/-- The prestack over `Ran(X)` of 4.2.1 restricts to `W_{X^ι}` along `(X^ι)_dR ⟶ Ran(X)`, and the
maps along the diagonals of surjections are over it. -/
theorem isPullback_ranSpread {ι κ : Type u} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
    (W : Prestack k) {φ : ι → κ} (hφ : Function.Surjective φ) :
    IsPullback (Prestack.Hom.points (LanglandsSpectral.spreadRange X W ι))
        (Prestack.Hom.points (spreadProj X W ι))
        (Prestack.Hom.points (LanglandsSpectral.ranSpreadProj X W))
        (Prestack.Hom.points (LanglandsSpectral.tupleRange X ι)) ∧
      spreadDiagonal X W φ ≫ LanglandsSpectral.spreadRange X W ι =
        LanglandsSpectral.spreadRange X W κ :=
  ⟨LanglandsSpectral.isPullback_spreadRange X W ι,
    LanglandsSpectral.spreadDiagonal_spreadRange X W hφ⟩

/-- The prestacks `W_{X^I}` with the maps along the diagonals of surjections. -/
def spreadDiagram (W : Prestack k) : FiniteSurjections.{u}ᵒᵖ ⥤ Prestack k where
  obj I := spreadPrestack X W I.unop.carrier
  map f := spreadDiagonal X W f.unop.toFun
  map_id _ := spreadDiagonal_id X W
  map_comp f g := spreadDiagonal_comp X W g.unop.toFun f.unop.toFun

/-- **A prestack over `Ran(X)` with these restrictions to the powers is their colimit**: it is given
by the `W_{X^I}` and the maps along the diagonals. -/
theorem nonempty_isColimit_of_restrictions (W : Prestack k) (c : Cocone (spreadDiagram X W))
    (p : c.pt ⟶ Prestack.ranSpace X)
    (sq : ∀ I : FiniteSurjections.{u}, IsPullback (Prestack.Hom.points (c.ι.app (op I)))
      (Prestack.Hom.points (spreadProj X W I.carrier)) (Prestack.Hom.points p)
      (Prestack.Hom.points (LanglandsSpectral.tupleRange X I.carrier))) :
    Nonempty (IsColimit c) :=
  LanglandsSpectral.nonempty_isColimit_of_restrictions X c p (fun I => spreadProj X W I.carrier)
    (fun f => spreadDiagonal_spreadProj X W f.toFun) sq

section Union

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  {ι κ : Type u} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]

/-- The pairs of finite subsets of the points of `X`: the prestack `Ran(X) × Ran(X)`. -/
abbrev ranPairs : Prestack k :=
  (functorDeRham k).obj (LanglandsSpectral.subsetPairs (Prestack.algebraPoints X))

/-- The union of finite subsets (4.1.4). -/
abbrev ranUnion : ranPairs X ⟶ Prestack.ranSpace X :=
  (functorDeRham k).map (LanglandsSpectral.subsetUnion _)

/-- The set of entries of the composite of a tuple with a map of labels. -/
def entriesAt (φ : ι → κ) : marks (Prestack.algebraPoints X) κ ⟶
    finiteSubsets (Prestack.algebraPoints X) :=
  { app _ := ↾fun x => x ∘ φ : marks (Prestack.algebraPoints X) κ ⟶ marks _ ι } ≫
    LanglandsSpectral.rangeMarks X ι

/-- The two sets of entries of a tuple with two sets of labels. -/
def entryPairs (ι κ : Type u) [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ] :
    tuplesDeRham X (ι ⊕ κ) ⟶ ranPairs X :=
  ObjectProperty.homMk (LanglandsSpectral.elementsToDeRham
      (LanglandsSpectral.tupleMarks X (ι ⊕ κ)).hom) ≫
    (functorDeRham k).map (FunctorToTypes.prod.lift (entriesAt X Sum.inl) (entriesAt X Sum.inr))

/-- The set of all entries is the union. -/
theorem entryPairs_ranUnion :
    entryPairs X ι κ ≫ ranUnion X = LanglandsSpectral.tupleRange X (ι ⊕ κ) := by
  refine (Category.assoc _ _ _).trans (ObjectProperty.hom_ext _ (congrArg (_ ≫ ·) ?_))
  refine congrArg InducedCategory.Hom.hom (((functorDeRham k).map_comp _ _).symm.trans
    (congrArg (functorDeRham k).map ?_))
  ext S x
  exact Subtype.ext ((Set.Sum.elim_range _ _).symm.trans
    (congrArg Set.range (Sum.elim_comp_inl_inr x)))

/-- The points of the prestack over `Ran(X)` at unions of two finite subsets. -/
abbrev unionPoints : SSet.{u + 1} :=
  pullback (Prestack.Hom.points (LanglandsSpectral.ranSpreadProj X W))
    (Prestack.Hom.points (ranUnion X))

/-- The points of `W_{X^ι}` for two sets of labels, as such. -/
def toUnionPoints (ι κ : Type u) [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ] :
    (spreadPrestack X W (ι ⊕ κ)).points ⟶ unionPoints X W :=
  pullback.lift (Prestack.Hom.points (LanglandsSpectral.spreadRange X W (ι ⊕ κ)))
    (Prestack.Hom.points (spreadProj X W (ι ⊕ κ) ≫ entryPairs X ι κ))
    ((LanglandsSpectral.isPullback_spreadRange X W (ι ⊕ κ)).w.trans
      (congrArg (fun f => Prestack.Hom.points (spreadProj X W (ι ⊕ κ) ≫ f))
        (entryPairs_ranUnion X).symm))

/-- Restriction from the union of two finite subsets to a smaller subset is the map along the
diagonal of its labels. -/
theorem toUnionPoints_spreadRestrict {μ : Type u} [Finite μ] [Nonempty μ] (φ : μ → ι ⊕ κ)
    (q : LanglandsSpectral.subsetPairs (Prestack.algebraPoints X) ⟶ finiteSubsets _)
    (hq : ∀ S p, (q.app S p).1 ⊆ ((LanglandsSpectral.subsetUnion _).app S p).1)
    (e : FunctorToTypes.prod.lift (entriesAt X Sum.inl) (entriesAt X Sum.inr) ≫ q =
      entriesAt X φ) :
    toUnionPoints X W ι κ ≫ LanglandsSpectral.spreadRestrict X W q _ hq =
      Prestack.Hom.points (spreadDiagonal X W φ ≫ LanglandsSpectral.spreadRange X W μ) := by
  have h := FurtherNotions.isRestriction_spreadRestrict hq (toUnionPoints X W ι κ)
  rw [show toUnionPoints X W ι κ ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _] at h
  refine h.unique (SatakeTheory.CoarseFunctor.isRestriction_spreadDiagonal X W φ) ?_
  let δ : marks (Prestack.algebraPoints X) (ι ⊕ κ) ⟶ marks (Prestack.algebraPoints X) μ :=
    { app _ := ↾fun x => x ∘ φ }
  have h₁ : entryPairs X ι κ ≫ (functorDeRham k).map q =
      tuplesDiagonal X φ ≫ LanglandsSpectral.tupleRange X μ := by
    have hδ := LanglandsSpectral.elementsToDeRham_naturality
      (LanglandsSpectral.tupleMarks X (ι ⊕ κ)).hom (LanglandsSpectral.tupleMarks X μ).hom
      (tupleDiagonal X φ) δ rfl
    refine (Category.assoc _ _ _).trans (ObjectProperty.hom_ext _ (Eq.trans (congrArg (_ ≫ ·) ?_)
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hδ).trans (Category.assoc _ _ _))).symm))
    exact congrArg InducedCategory.Hom.hom (((functorDeRham k).map_comp _ q).symm.trans
      ((congrArg (functorDeRham k).map e).trans ((functorDeRham k).map_comp δ _)))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (LanglandsSpectral.spreadRestrict_proj X W q _ hq)).trans ?_)
  refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
  refine (congrArg (fun f => Prestack.Hom.points (spreadProj X W (ι ⊕ κ) ≫ f)) h₁).trans ?_
  refine (congrArg (fun f => Prestack.Hom.points (f ≫ LanglandsSpectral.tupleRange X μ))
    (spreadDiagonal_spreadProj X W φ).symm).trans ?_
  exact (congrArg (Prestack.Hom.points (spreadDiagonal X W φ) ≫ ·)
    (LanglandsSpectral.isPullback_spreadRange X W μ).w).symm

/-- **The diagram of 4.2.3**: over the tuples with two sets of labels the map `res`, which restricts
a map to `W` along `D_{x'} ⟶ D_{x' ∪ x''} ⟵ D_{x''}`, is the pair of the maps along the inclusions
of the two sets of labels. -/
theorem toUnionPoints_res :
    toUnionPoints X W ι κ ≫ LanglandsSpectral.spreadRestrict X W FunctorToTypes.prod.fst _
        (fun _ _ => Set.subset_union_left) =
      Prestack.Hom.points (spreadDiagonal X W Sum.inl ≫ LanglandsSpectral.spreadRange X W ι) ∧
    toUnionPoints X W ι κ ≫ LanglandsSpectral.spreadRestrict X W FunctorToTypes.prod.snd _
        (fun _ _ => Set.subset_union_right) =
      Prestack.Hom.points (spreadDiagonal X W Sum.inr ≫ LanglandsSpectral.spreadRange X W κ) :=
  ⟨toUnionPoints_spreadRestrict X W Sum.inl _ _ rfl,
    toUnionPoints_spreadRestrict X W Sum.inr _ _ rfl⟩

end Union

/-- There are values at the entries of the tuples, and the map along a diagonal keeps them. -/
theorem exists_entryValues (W : Prestack k) :
    ∃ e : ∀ ι : Type u, ι → (spreadPrestack X W ι ⟶ W), ∀ (ι κ : Type u) (φ : ι → κ) (i : ι),
      spreadDiagonal X W φ ≫ e ι i = e κ (φ i) :=
  ⟨fun _ => SatakeTheory.Tori.entryValue X W, fun _ _ =>
    SatakeTheory.Tori.spreadDiagonal_entryValue X W⟩

variable {X} in
/-- Points over an algebra with only one tuple agree. -/
theorem tuple_ext {ι : Type u} {P P' : (tuplesDeRham X ι).points _⦋0⦌}
    {A : (animatedAlgebras k) _⦋0⦌} (h : (tuplesDeRham X ι).proj.app _ P = A)
    (h' : (tuplesDeRham X ι).proj.app _ P' = A)
    (hA : Subsingleton (ι → ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X))) :
    P = P' := by
  obtain ⟨x, rfl⟩ := exists_tuplePoint_eq h
  obtain ⟨x', rfl⟩ := exists_tuplePoint_eq h'
  exact congrArg _ (Subsingleton.elim x x')

/-- **Restriction forgets what is away from the labels**: without labels nothing is left, so the map
along `∅ → ι` takes all points over an algebra to one, here for the de Rham prestack of a scheme. -/
theorem spreadDiagonal_elim_eq (Y : Over (Spec (CommRingCat.of k))) {ι : Type u}
    {P P' : (spreadPrestack X (tuplesDeRham Y PUnit.{u + 1}) ι).points _⦋0⦌}
    (h : (spreadPrestack X (tuplesDeRham Y PUnit.{u + 1}) ι).proj.app _ P =
      (spreadPrestack X (tuplesDeRham Y PUnit.{u + 1}) ι).proj.app _ P') :
    (Prestack.Hom.points (spreadDiagonal X (tuplesDeRham Y PUnit.{u + 1})
        (PEmpty.elim : PEmpty.{u + 1} → ι))).app _ P =
      (Prestack.Hom.points (spreadDiagonal X (tuplesDeRham Y PUnit.{u + 1})
        (PEmpty.elim : PEmpty.{u + 1} → ι))).app _ P' := by
  let W := tuplesDeRham Y PUnit.{u + 1}
  let T := tuplesDeRham X PEmpty.{u + 1}
  let N := incidenceDeRham X PEmpty.{u + 1}
  let W' := targetOverTuples X W PEmpty.{u + 1}
  suffices key : ∀ {R R' : (spreadPrestack X W PEmpty.{u + 1}).points _⦋0⦌},
      (spreadPrestack X W PEmpty.{u + 1}).proj.app _ R =
        (spreadPrestack X W PEmpty.{u + 1}).proj.app _ R' → R = R' by
    have hw := fun R => ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.Hom.points_proj
      (spreadDiagonal X W (PEmpty.elim : PEmpty.{u + 1} → ι))) (op ⦋0⦌)) R
    exact key ((hw P).trans (h.trans (hw P').symm))
  intro R R' h
  have sq := IsPullback.of_hasPullback W.proj T.proj
  have hb : MappingSimplex.base (N := N) (W := W') R =
      MappingSimplex.base (N := N) (W := W') R' :=
    SSet.yonedaEquiv.injective (tuple_ext h rfl inferInstance)
  refine MappingSimplex.eq_of_map_eq hb (Over.OverMorphism.ext
    (((isDiscreteLeftFibration_nerveElements _ _ : IsDiscreteLeftFibration W.proj).of_isPullback
      sq).hom_ext ((Over.w _).trans (Over.w _).symm) fun v => ?_))
  -- the incidence lies over an algebra with vanishing reduced components
  let Q := (pullback.snd _ N.hom).app (op ⦋0⦌) v
  have hQ := subsingleton_of_incidence_empty X Q
  have hsq := (Types.isPullback_iff _ _ _ _).1 (sq.map ((evaluation _ _).obj (op ⦋0⦌)))
  have hg (g : (arrowsOut N).obj (Over.mk (MappingSimplex.base (N := N) (W := W') R)) ⟶ W') :
      W'.hom.app _ (g.left.app _ v) = N.hom.app _ Q :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w g) (op ⦋0⦌)) v
  have hA (g : (arrowsOut N).obj (Over.mk (MappingSimplex.base (N := N) (W := W') R)) ⟶ W') :
      W.proj.app _ ((pullback.fst W.proj T.proj).app _ (g.left.app _ v)) =
        T.proj.app _ (N.hom.app _ Q) :=
    (ConcreteCategory.congr_hom hsq.1 _).trans (congrArg (T.proj.app _) (hg g))
  have : IsEmpty ((algSpec (CommRingCat.of k)).obj
      (op (reducedAlgebra (T.proj.app _ (N.hom.app _ Q))))).left :=
    inferInstanceAs (IsEmpty (PrimeSpectrum (reducedAlgebra (T.proj.app _ (N.hom.app _ Q)))))
  exact hsq.2.1 _ _ ⟨tuple_ext (hA _) (hA _) ⟨fun x y => funext fun i =>
    Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)⟩, (hg _).trans (hg _).symm⟩

variable {X} in
/-- The map to `W` by the value at an entry of the tuple. -/
theorem hasValue_entryValue {ι : Type u} {W : Prestack k} (i : ι) {A : (animatedAlgebras k) _⦋0⦌}
    {x : ι → ((algSpec (CommRingCat.of k)).obj (op (reducedAlgebra A)) ⟶ X)}
    {P : (spreadPrestack X W ι).points _⦋0⦌}
    (hP : (Prestack.Hom.points (spreadProj X W ι)).app _ P = tuplePoint X A x) :
    HasValue P (x i) ((Prestack.Hom.points (SatakeTheory.Tori.entryValue X W i)).app _ P) := by
  let Q := (LanglandsSpectral.entrySection X i).app (op ⦋0⦌)
    ((Prestack.Hom.points (spreadProj X W ι)).app _ P)
  have hQ : IsOver P Q := ConcreteCategory.congr_hom (NatTrans.congr_app
    (LanglandsSpectral.entrySection_hom X i) (op ⦋0⦌)) _
  have hm : (incidenceMark X ι).app _ Q = tuplePoint X A fun _ => x i := by
    refine (congrArg (fun t => (incidenceMark X ι).app (op ⦋0⦌)
      ((LanglandsSpectral.entrySection X i).app (op ⦋0⦌) t)) hP).trans ?_
    refine (congrArg _ (elementsOverMap_mk _ (LanglandsSpectral.entryIncidence X i) A
      (ULift.up x))).trans ?_
    exact elementsOverMap_mk _ (markFunctor X ι) A _
  let N := incidenceDeRham X ι
  let W' := targetOverTuples X W ι
  let p := (SatakeTheory.Tori.entryPair X W i).app (op ⦋0⦌) P
  have e : (Prestack.Hom.points (SatakeTheory.Tori.entryValue X W i)).app _ P =
      (pullback.fst W.proj (tuplesDeRham X ι).proj).app _
        ((mappingFibration.evalMap N W').app _ p) := rfl
  have h₁ : mappingFibration.pairLeft p = P :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (show SatakeTheory.Tori.entryPair X W i ≫
      pullback.fst _ _ = 𝟙 _ from pullback.lift_fst _ _ _) (op ⦋0⦌)) P
  have h₂ : (pullback.snd (mappingFibration N W').hom N.hom).app _ p = Q :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (show SatakeTheory.Tori.entryPair X W i ≫
      pullback.snd _ _ = Prestack.Hom.points (spreadProj X W ι) ≫ LanglandsSpectral.entrySection X i
        from pullback.lift_snd _ _ _) (op ⦋0⦌)) P
  refine ⟨Q, hQ, hm, Eq.trans ?_ e.symm⟩
  exact congrArg ((pullback.fst W.proj (tuplesDeRham X ι).proj).app (op ⦋0⦌))
    (mappingFibration.evalSimplex_congr (x := mappingFibration.pairLeft p) (y := P)
      (z := mappingFibration.pairRight p) (z' := SSet.yonedaEquiv.symm Q) h₁
      (congrArg SSet.yonedaEquiv.symm h₂) (h := mappingFibration.pairRight_hom p)).symm

variable {X} in
/-- The point of `(X^ι)_dR` of given rational points. -/
theorem rationalTuple_point {ι : Type u} (x : ι → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (A : (animatedAlgebras k) _⦋0⦌) :
    (Prestack.Hom.points (SatakeTheory.Tori.rationalTuple x)).app _ A =
      tuplePoint X A fun i => Over.mkIdTerminal.from _ ≫ x i := by
  have h : Prestack.Hom.points (SatakeTheory.Tori.rationalTuple x) ≫
      pullback.snd (animatedAlgebras.reducedPiZero k)
        (nerveMap (CategoryOfElements.π (tupleFunctor X ι))) =
      animatedAlgebras.reducedPiZero k ≫ nerveMap (SatakeTheory.Tori.rationalElements x) :=
    pullback.lift_snd _ _ _
  refine elementsOver_ext _ (Eq.trans ?_ (fst_elementsOverMk _ A _).symm)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) A).trans
      (Eq.trans ?_ (snd_elementsOverMk _ A _).symm))
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (Prestack.Hom.points_proj (SatakeTheory.Tori.rationalTuple x)) (op ⦋0⦌)) A
  · let τ : ComposableArrows (CommAlgCat.{u} k) 0 :=
      (animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) A
    have hπ : SatakeTheory.Tori.rationalElements x ⋙ CategoryOfElements.π (tupleFunctor X ι) = 𝟭 _ :=
      rfl
    refine elements_simplex_ext _ (τ ⋙ SatakeTheory.Tori.rationalElements x) _
      (congrArg (τ ⋙ ·) hπ) ?_
    exact (liftElements_obj_zero (tupleFunctor X ι) τ
      (ULift.up fun i => Over.mkIdTerminal.from _ ≫ x i)).symm

/-- **The fibre of `W_{X^ι}` over distinct rational points is the power of `W`** (4.2.2), by the
values at the points. -/
theorem isPointwiseEquivalence_fibre {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {ι : Type u} [Finite ι]
    {x : ι → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)} (hx : Function.Injective x)
    {W B F : Prestack k} (hW : IsDerivedStack W.obj) {p : ι → (B ⟶ W)} (hB : IsLimit (Fan.mk B p))
    {a : F ⟶ spreadPrestack X W ι} {c : F ⟶ Prestack.point k}
    (sq : IsPullback (Prestack.Hom.points a) (Prestack.Hom.points c)
      (Prestack.Hom.points (spreadProj X W ι))
      (Prestack.Hom.points (SatakeTheory.Tori.rationalTuple x))) :
    Prestack.IsPointwiseEquivalence
      (hB.lift (Fan.mk F fun i => a ≫ SatakeTheory.Tori.entryValue X W i)) :=
  SatakeTheory.Tori.isPointwiseEquivalence_rationalFibre hW hB hx sq

/-- **For the classifying stack `pt/G`**, the source's example, a point of `W_{X^ι}` over distinct
rational points is a `G`-torsor at each of them: it is a family of points of `pt/G`, which over
ordinary algebras are the torsors. -/
theorem exists_torsors_fibre {k : Type u} [Field k] [Algebra ℚ k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {ι : Type u}
    [Finite ι] {x : ι → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)} (hx : Function.Injective x) :
    ∃ (W : Prestack k) (η : classifyingPoints k H ⟶ W.obj)
      (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ W.obj),
      IsClassifyingStack k H η ∧
      IsEquivalenceOver (ClassicalPrestack.torsors k H).pointsProjection
        (SatakeTheory.DerivedFoundations.classicalPointsProjection W.obj)
        (SatakeTheory.DerivedFoundations.toClassicalPoints ψ) ∧
      ∀ {F : Prestack k} {a : F ⟶ spreadPrestack X W ι} {c : F ⟶ Prestack.point k}
        (_ : IsPullback (Prestack.Hom.points a) (Prestack.Hom.points c)
          (Prestack.Hom.points (spreadProj X W ι))
          (Prestack.Hom.points (SatakeTheory.Tori.rationalTuple x))),
        Prestack.IsPointwiseEquivalence
          (SatakeTheory.labelPower.lift fun i => a ≫ SatakeTheory.Tori.entryValue X W i) := by
  have := algebraRat.charZero k
  obtain ⟨W, η, -, hη, -⟩ := exists_classifyingStack_point k H
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
  obtain ⟨ψ, hψ⟩ := SatakeTheory.DerivedFoundations.exists_torsorsMap_isClassifyingStack hη
  exact ⟨W, η, ψ, hη, SatakeTheory.DerivedFoundations.isEquivalenceOver_torsors hη ψ hψ,
    isPointwiseEquivalence_fibre hx hη.2.1 (SatakeTheory.labelPower.isLimit W)⟩

/-- For one label `W_X` is the product of `W` with `X_dR`, by the value at the point. -/
theorem isPointwiseEquivalence_oneLabel {k : Type u} [CommRing k] [Algebra ℚ k]
    (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom] {W : Prestack k}
    (hW : IsDerivedStack W.obj) :
    Prestack.IsPointwiseEquivalence (Prestack.prod.lift
      (SatakeTheory.Tori.entryValue X W PUnit.unit) (spreadProj X W PUnit.{u + 1})) :=
  SatakeTheory.Tori.isPointwiseEquivalence_oneLabelSpread X hW PUnit

end LanglandsStatement.RanPrestackSanity

end
