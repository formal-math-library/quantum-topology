import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameFamilies
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LocalizationEdge
import Canon.Lemmas.DerivedGeometry.QCohSmall.BasicOpens
import Canon.Lemmas.InfinityCat.CylinderComparison

/-!
# The objects under a free module with invertible matrix

Among the objects under a free module along free modules, those with invertible matrix have a
strongly initial one: it lies over the localisation, at the determinant of the matrix of
variables, of the algebra with these variables adjoined.

## Main results

* `DerivedGeometry.Frame.functor_comp_toMatrices_forget`: homology in degree zero through free
  modules.
* `DerivedGeometry.Frame.exists_isStronglyInitial_coCartesianArrows`: the initial object, with an
  edge to it from the universal object.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- At a constant start of a matrix family the maps are isomorphisms with unit matrices. -/
theorem edgeHom_start {Z : SSet.{u + 1}} {H : Z ⊗ Δ[1] ⟶ nerve (MatrixAlgebra k ι)}
    {a : (nerve (MatrixAlgebra k ι)) _⦋0⦌} (h₀ : ι₀ ≫ H = SSet.const a) {x x' : Z _⦋0⦌}
    (e : SSet.Edge x x') :
    IsIso (edgeHom.{u + 1, u} (ι₀ ≫ H) e).base ∧
      (edgeHom.{u + 1, u} (ι₀ ≫ H) e).entries = 1 := by
  refine edgeHom_induction.{u + 1, u}
    (P := fun {A B : MatrixAlgebra k ι} (f : A ⟶ B) =>
      IsIso (MatrixAlgebra.Hom.base f) ∧ MatrixAlgebra.Hom.entries f = 1) (ι₀ ≫ H) e
    ((nerve (MatrixAlgebra k ι)).σ 0 a) ?_ ?_
  · rw [h₀, const_app_one]
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
    rw [nerve.σ_zero_nerveEquiv_symm]
    exact ⟨IsIso.id a.base, rfl⟩

/-- A matrix family along a cylinder: with unit matrices at the end, invertibility of the matrix of
a component is that of one determinant along the map from a vertex. -/
theorem exists_isUnit_componentHom_iff {Z : SSet.{u + 1}}
    (H : Z ⊗ Δ[1] ⟶ nerve (MatrixAlgebra k ι)) {a : (nerve (MatrixAlgebra k ι)) _⦋0⦌}
    (h₀ : ι₀ ≫ H = SSet.const a)
    (hfree : ∀ {x x' : Z _⦋0⦌} (e : SSet.Edge x x'),
      (edgeHom.{u + 1, u} (ι₁ ≫ H) e).entries = 1)
    (φ : Z ⟶ nerve (CommAlgCat.{u} k))
    (hφ : (ι₁ ≫ H) ≫ nerveMap (MatrixAlgebra.forget k ι) = φ) (y : Z _⦋0⦌) :
    ∃ d : (nerveEquiv (C := CommAlgCat.{u} k) (φ.app _ y) : CommAlgCat.{u} k), ∀ (x : Z _⦋0⦌) (e : SSet.Edge y x),
      IsUnit (componentHom.{u + 1, u} H x).entries ↔
        IsUnit ((nerve.homEquiv (e.map φ)).hom d) := by
  subst hφ
  refine ⟨(componentHom.{u + 1, u} H y).entries.det, fun x e => ?_⟩
  have hm := HigherCat.homEquiv_map_nerveMap (MatrixAlgebra.forget k ι) (e.map (ι₁ ≫ H))
  have hn := congrArg MatrixAlgebra.Hom.entries (componentHom_naturality.{u + 1, u} H e)
  have hc := (edgeHom_start h₀ e).2
  change _ * _ = (edgeHom (ι₁ ≫ H) e).entries * _ at hn
  rw [hfree e, one_mul] at hn
  rw [hc, Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hn
  rw [hn, Matrix.isUnit_iff_isUnit_det]
  exact iff_of_eq (congrArg IsUnit ((RingHom.map_det _ _).symm.trans
    (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hm.symm) _)))

variable [Algebra ℚ k]

/-- The localisation at a class of degree zero, along any name of the vertex. -/
theorem exists_semifreeLocalisation_edge (T : (semifreeAlgebras k).Obj) (v : (DGAlgebra k) _⦋0⦌)
    (hv : v = dgVertex T) (d : pointRing (dgAlgebraPiZero k) (𝟙 _) v) :
    ∃ (a : T.1.zeroCycles) (e : SSet.Edge v (dgVertex (Localisation.obj T a))),
      IsCoCartesianEdge (dgAlgebraPiZero k) e.edge ∧ Epi (edgeMap (dgAlgebraPiZero k) e) ∧
      IsUnit ((edgeMap (dgAlgebraPiZero k) e).hom d) ∧
      ∀ (A : CommAlgCat.{u} k) (g : pointRing (dgAlgebraPiZero k) (𝟙 _) v ⟶ A),
        IsUnit (g.hom d) → ∃ h, edgeMap (dgAlgebraPiZero k) e ≫ h = g := by
  subst hv
  have : IsIso (constantsClass T ≫ eqToHom (pointRing_dgVertex T).symm) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_constantsClass T) inferInstance
  let κ := constantsClass T ≫ eqToHom (pointRing_dgVertex T).symm
  obtain ⟨c, rfl⟩ : ∃ c, κ.hom c = d :=
    ⟨(inv κ).hom d, ConcreteCategory.congr_hom (IsIso.inv_hom_id κ) d⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree T.2
  obtain ⟨hu, huniv⟩ := Localisation.existsUnique_of_isUnit T a (E := Localisation.obj T a)
    (Localisation.incl a) (Localisation.isLocalization_zeroMap a G)
  refine ⟨a, dgEdge (Localisation.incl a), Localisation.isCoCartesianEdge_incl T a, ⟨?_⟩, hu,
    fun A g hg => (huniv A g hg).exists⟩
  intro A g g' h
  exact (huniv A _ (hu.map g.hom)).unique rfl h.symm

namespace Frame

/-- An edge of a coherent nerve is that of a morphism. -/
theorem exists_ofNerve_eq {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    (e : (SimplicialNerve C) _⦋1⦌) :
    ∃ (X Y : C) (f : X ⟶ Y),
      (CoherentNerve.ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = e :=
  ⟨_, _, _, (CoherentNerve.eq_ofOrderFunctor_mk₁ e).symm⟩

variable (k ι) in
/-- **Homology in degree zero through free modules.** -/
theorem functor_comp_toMatrices_forget :
    CoherentNerve.mapOfEnriched (functor k ι) ≫ toMatrices k ι ≫
      nerveMap (MatrixAlgebra.forget k ι) = dgAlgebraPiZero k := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun S => ?_)
  refine Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  refine congrArg (semifreeZeroHomology k).map ?_
  refine (congrArg (CoherentNerve.underlying (toAlgebras k ι)).map
    (CoherentNerve.underlying_comp_map _ (functor k ι) _)).trans ?_
  exact algebraMor_freeMor _

/-- The edges of free modules of maps of algebras have unit matrices. -/
theorem entries_edgeHom_free {Z : SSet.{u + 1}} (F : Z ⟶ DGAlgebra k) {x x' : Z _⦋0⦌}
    (e : SSet.Edge x x') :
    (edgeHom.{u + 1, u} ((F ≫ CoherentNerve.mapOfEnriched (functor k ι)) ≫ toMatrices k ι)
      e).entries = 1 := by
  obtain ⟨X, Y, a, ha⟩ := exists_ofNerve_eq (F.app (op ⦋1⦌) e.edge)
  refine edgeHom_induction.{u + 1, u} (P := fun {A B : MatrixAlgebra k ι} (f : A ⟶ B) => MatrixAlgebra.Hom.entries f = 1) _ e
    (ComposableArrows.mk₁ ((zeroHomology k ι).map (freeMor (ι := ι) a))) ?_ ?_
  · refine (congrArg (fun z => (toMatrices k ι).app (op ⦋1⦌)
      ((CoherentNerve.mapOfEnriched (functor k ι)).app (op ⦋1⦌) z)) ha.symm).trans ?_
    exact (congrArg ((toMatrices k ι).app (op ⦋1⦌)) (functor_edge a)).trans (toMatrices_edge _)
  · show classMatrix (homEquiv' _ _ (freeMor a)) = 1
    exact (congrArg (fun M => Matrix.map M _) (simplexMatrix_freeMor a)).trans
      (Matrix.map_one _ (map_zero _) (map_one _))

variable (R : (frameModules k ι).Obj)

/-- The matrix of an object under a free module is invertible exactly when its arrow is
coCartesian. -/
theorem mem_coCartesianArrows_iff (x : (framesUnder R) _⦋0⦌) :
    x ∈ coCartesianArrows R ↔ IsUnit (componentHom.{u + 1, u}
      (underObjects.homotopy (𝟙 (framesUnder R)) ≫ toMatrices k ι) x).entries := by
  obtain ⟨X, Y, f, hf⟩ := exists_ofNerve_eq (frameArrow R x)
  refine componentHom_induction.{u + 1, u}
    (P := fun {A B : MatrixAlgebra k ι} (g : A ⟶ B) =>
      x ∈ coCartesianArrows R ↔ IsUnit (MatrixAlgebra.Hom.entries g)) _ x
    (ComposableArrows.mk₁ ((zeroHomology k ι).map f)) ?_ ?_
  · exact (congrArg ((toMatrices k ι).app (op ⦋1⦌)) hf.symm).trans (toMatrices_edge f)
  · show IsCoCartesianEdge _ _ ↔ _
    rw [← hf]
    exact isCoCartesianEdge_toFamily_iff f

/-- **The objects under a free module with invertible matrix have a strongly initial one**, over a
localisation of the algebra of the matrix of variables. -/
theorem exists_isStronglyInitial_coCartesianArrows :
    ∃ (η : (show (frameModules k ι).Obj from R) ⟶ (functor k ι).obj (polynomialObj ι R))
      (e₀ : SSet.Edge (CoherentNerve.vertexOf R)
        ((CoherentNerve.mapOfEnriched (functor k ι)).app _
          (CoherentNerve.vertexOf (C := (semifreeAlgebras k).Obj) (polynomialObj ι R))))
      (a : (polynomialObj ι R).1.zeroCycles) (z : (framesUnder R) _⦋0⦌)
      (hz : z ∈ (InfinityCat.fullSubcomplex (framesUnder R) (coCartesianArrows R)).obj (op ⦋0⦌))
      (e : SSet.Edge (underObjects.ofEdge e₀) z),
      CoherentNerve.IsUniversalHom (functor k ι) η ∧
      e₀.edge = (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ η) ∧
      (underObjects.base _ _).app _ z = dgVertex (Localisation.obj (polynomialObj ι R) a) ∧
      Epi (pointMap (dgAlgebraPiZero k) (underObjects.base _ _) e) ∧
      IsStronglyInitial
        (X := (InfinityCat.fullSubcomplex (framesUnder R) (coCartesianArrows R) : SSet.{u + 1}))
        ⟨z, hz⟩ := by
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) := fun X Y =>
    kanComplex_mapsUnderForms Y.1 X.2
  obtain ⟨η, -, -, hη⟩ := exists_isUniversalHom (ι := ι) R
  obtain ⟨e₀, hedge, he₀⟩ := CoherentNerve.exists_isUniversalArrow_of_isUniversalHom
    (G := functor k ι) (fun Y => by
      obtain ⟨η, -, -, h⟩ := exists_isUniversalHom (ι := ι) Y
      exact ⟨_, η, h⟩) η hη
  let W := framesUnder R
  let p : W ⟶ DGAlgebra k := underObjects.base _ _
  let π := dgAlgebraPiZero k
  let y : W _⦋0⦌ := underObjects.ofEdge e₀
  have hy : IsStronglyInitial y := underObjects.isStronglyInitial_of_isUniversalArrow he₀
  have hyv : p.app _ y = dgVertex (polynomialObj ι R) := underObjects.base_ofEdge e₀
  -- the matrices of the objects
  let H := underObjects.homotopy (𝟙 W) ≫ toMatrices k ι
  obtain ⟨hH₀, hH₁⟩ := underObjects.homotopy_ends (𝟙 W)
  rw [Category.id_comp] at hH₁
  have hφ : (ι₁ ≫ H) ≫ nerveMap (MatrixAlgebra.forget k ι) = p ≫ π := by
    rw [← Category.assoc, hH₁]
    simp only [Category.assoc]
    rw [functor_comp_toMatrices_forget]
    rfl
  have hH₁' : ι₁ ≫ H = (p ≫ CoherentNerve.mapOfEnriched (functor k ι)) ≫ toMatrices k ι :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ toMatrices k ι) hH₁)
  obtain ⟨d, hd⟩ := exists_isUnit_componentHom_iff H
    (h₀ := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ toMatrices k ι) hH₀).trans (const_comp _ _)))
    (fun e => by rw [hH₁']; exact entries_edgeHom_free p e) (p ≫ π) hφ y
  have hne : ∀ x, Nonempty (SSet.Edge y x) := fun x => hy.nonempty_edge x
  have hV : ∀ x, x ∈ coCartesianArrows R ↔ x ∈ basicPoints π p y d := fun x => by
    rw [mem_coCartesianArrows_iff]
    exact ⟨fun h => (hne x).elim fun e => ⟨e, (hd x e).1 h⟩, fun ⟨e, h⟩ => (hd x e).2 h⟩
  -- the localisation
  obtain ⟨a, t, ε, ht, hco, hepi, hu, hfac⟩ : ∃ (a : (polynomialObj ι R).1.zeroCycles)
      (t : (DGAlgebra k) _⦋0⦌) (ε : SSet.Edge (p.app _ y) t),
      t = dgVertex (Localisation.obj (polynomialObj ι R) a) ∧ IsCoCartesianEdge π ε.edge ∧
      Epi (edgeMap π ε) ∧ IsUnit ((edgeMap π ε).hom d) ∧
      ∀ (A : CommAlgCat.{u} k) (g : pointRing π (𝟙 _) (p.app _ y) ⟶ A), IsUnit (g.hom d) →
        ∃ h, edgeMap π ε ≫ h = g := by
    obtain ⟨a, ε, h⟩ := exists_semifreeLocalisation_edge _ _ hyv d
    exact ⟨a, _, ε, rfl, h⟩
  have hp : SSet.leftFibrations p := underObjects.leftFibrations_base _ _
  obtain ⟨g, hg₁, hg₂⟩ := SSet.leftFibrations.exists_lift_edge hp y ε.edge ε.src_eq
  let e' : SSet.Edge y (W.δ 0 g) := SSet.Edge.mk g hg₁ rfl
  obtain rfl : p.app _ (W.δ 0 g) = t :=
    (SSet.δ_naturality_apply p 0 g).trans ((congrArg ((DGAlgebra k).δ 0) hg₂).trans ε.tgt_eq)
  obtain rfl : e'.map p = ε := SSet.Edge.ext hg₂
  have hz : W.δ 0 g ∈ coCartesianArrows R := (hV _).2 ⟨e', hu⟩
  refine ⟨η, e₀, a, W.δ 0 g, (vertex_mem_fullSubcomplex_iff _).2 hz, e', hη, hedge, ht, hepi, ?_⟩
  let P : Set (W _⦋0⦌) := Set.univ
  have hyP : y ∈ (InfinityCat.fullSubcomplex W P).obj (op ⦋0⦌) :=
    (vertex_mem_fullSubcomplex_iff _).2 trivial
  have hinit : IsStronglyInitial
      (X := (InfinityCat.fullSubcomplex W P : SSet.{u + 1})) ⟨y, hyP⟩ := fun n σ hσ => by
    obtain ⟨τ, hτ⟩ := hy n (σ ≫ (InfinityCat.fullSubcomplex W P).ι) (congrArg Subtype.val hσ)
    exact ⟨Subcomplex.lift τ (fun _ _ _ _ => trivial),
      (cancel_mono (InfinityCat.fullSubcomplex W P).ι).1 ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Subcomplex.lift_ι τ _)).trans hτ))⟩
  have : Epi (nerve.homEquiv (e'.map (p ≫ π))) := hepi
  exact hinit.push_nerve hp (fun _ _ => trivial) e' hco fun x hx h =>
    hfac _ (pointMap π p h) ((hd x h).1 ((mem_coCartesianArrows_iff R x).1 hx))

end Frame

end DerivedGeometry

end
