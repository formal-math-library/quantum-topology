import Canon.DerivedGeometry.AmpleSheaf
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCoverProduct
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.Locality

/-!
# Connectivity is detected on the pieces of a clopen cover

Let pieces cover a prestack in groupoids on clopen parts.  A sheaf on the product of `S` with its
de Rham prestack whose pullbacks to the products with the pieces are connective is connective:
inverting the idempotents of a decomposition pushes every dg point to images of dg points of
the pieces, and homology is detected there.

## Main results

* `DerivedGeometry.Prestack.homologyVanishes_valueTuple_of_span`
* `DerivedGeometry.ClassicalPrestack.isConnectiveSheaf_of_forall_pieces`
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace SSet

/-- An edge of a pullback may be ended at a point coming from another pullback when its
projection may. -/
theorem exists_edge_of_isPullback {K KX KZ A B D : SSet.{u}} {aX : KX ⟶ A} {bX : KX ⟶ K}
    {pA : A ⟶ D} {c : K ⟶ D} (sqX : IsPullback aX bX pA c) {aZ : KZ ⟶ B} {bZ : KZ ⟶ K}
    {pB : B ⟶ D} (sqZ : IsPullback aZ bZ pB c) {g : B ⟶ A} (hg : g ≫ pA = pB) {f : KZ ⟶ KX}
    (hfa : f ≫ aX = aZ ≫ g) (hfb : f ≫ bX = bZ) {y z : KX _⦋0⦌} (e : Edge y z) {w : B _⦋0⦌}
    (ε : Edge (aX.app _ y) (g.app _ w)) (hε : pA.app _ ε.edge = c.app _ (bX.app _ e.edge)) :
    ∃ (v : KZ _⦋0⦌) (e' : Edge y (f.app _ v)), bX.app _ e'.edge = bX.app _ e.edge := by
  have sX : ∀ n, IsPullback (aX.app n) (bX.app n) (pA.app n) (c.app n) := fun n =>
    sqX.map ((CategoryTheory.evaluation _ _).obj n)
  have sZ : IsPullback (aZ.app (op ⦋0⦌)) (bZ.app (op ⦋0⦌)) (pB.app (op ⦋0⦌))
      (c.app (op ⦋0⦌)) := sqZ.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))
  obtain ⟨v, hv₁, hv₂⟩ := Types.exists_of_isPullback sZ w (bX.app _ z) (by
      rw [← hg, NatTrans.comp_app_apply, ← ε.tgt_eq, δ_naturality_apply, hε,
        ← δ_naturality_apply, ← δ_naturality_apply, e.tgt_eq])
  obtain ⟨E, hE₁, hE₂⟩ := Types.exists_of_isPullback (sX _) ε.edge (bX.app _ e.edge) hε
  refine ⟨v, Edge.mk E ?_ ?_, hE₂⟩
  · refine Types.ext_of_isPullback (sX _) ?_ ?_
    · rw [δ_naturality_apply, hE₁]
      exact ε.src_eq
    · rw [δ_naturality_apply, hE₂, ← δ_naturality_apply, e.src_eq]
  · refine Types.ext_of_isPullback (sX _) ?_ ?_
    · rw [δ_naturality_apply, hE₁, ← NatTrans.comp_app_apply f aX, hfa, NatTrans.comp_app_apply,
        hv₁]
      exact ε.tgt_eq
    · rw [δ_naturality_apply, hE₂, ← δ_naturality_apply, e.tgt_eq,
        ← NatTrans.comp_app_apply f bX, hfb, hv₂]

/-- An edge of a nerve and another with the same start lie over the same edge of a nerve when
their arrows do. -/
theorem nerveMap_app_edgeMk_eq {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)}
    [Category.{u} D] (F : C ⥤ D) {x y : (nerve C) _⦋0⦌} (e : Edge x y) {c : C}
    (f : nerveEquiv x ⟶ c)
    (h : F.obj c = F.obj (nerveEquiv y))
    (hf : F.map f = F.map (nerve.homEquiv e) ≫ eqToHom h.symm) :
    (nerveMap F).app (op ⦋1⦌) (nerve.edgeMk f).edge = (nerveMap F).app (op ⦋1⦌) e.edge := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk] at hf
  refine ComposableArrows.ext₁ rfl h ?_
  exact (hf.trans (Category.id_comp _).symm :)

end SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Homology of a sheaf at a dg point vanishes if it does at the ends of edges over localisations
at generators of the unit ideal. -/
theorem homologyVanishes_valueTuple_of_span {W : Prestack k}
    (P : (QCoh W : SSet.{u + 1}) _⦋0⦌) {y : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hy : (dgPoints.algebra W).app _ y = algebraVertex R) {n : ℕ} (c : Fin n → R.1.zeroHomology)
    (hc : Ideal.span (Set.range c) = ⊤) (m : ℤ)
    (h : ∀ j (T : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ T.1),
      IsUnit (CommDGAlgCat.zeroHomologyMap φ (c j)) →
      ∃ (z : (dgPoints W : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge y z),
        (dgPoints.algebra W).app _ e.edge = (algebraEdge φ).edge ∧
        ∀ a, ((valueTuple W P z).obj a).toDGModule.HomologyVanishes m) :
    ∀ a, ((valueTuple W P y).obj a).toDGModule.HomologyVanishes m := by
  choose T φ hφ hloc using fun j => exists_localisation_model R (c j)
  choose z e he hz using fun j => h j (T j) (φ j) (by
    let := (CommDGAlgCat.zeroHomologyMap (φ j)).toRingHom.toAlgebra
    have := hloc j
    exact IsLocalization.Away.algebraMap_isUnit (S := (T j).1.zeroHomology) (c j))
  choose M N hM hN hg using fun j => exists_homology_baseChange P (e j) (hφ j) (he j)
  obtain ⟨M₀, hM₀⟩ := exists_valueTuple_eq P hy
  rw [hM₀]
  intro _
  refine (DGModule.homologyVanishes_iff_subsingleton m).2 ?_
  have hMj : ∀ j, M j = M₀ := fun j =>
    congrFun (eq_of_heq (SemifreeTuple.mk.injEq .. |>.mp ((hM j).symm.trans hM₀)).2.2) 0
  choose g hg' using fun j => show ∃ g : M₀.toDGModule.homology m
      →ₛₗ[(CommDGAlgCat.zeroHomologyMap (φ j)).toRingHom] (N j).toDGModule.homology m,
      g.IsSemilinearBaseChange from hMj j ▸ hg j m
  refine LinearMap.IsSemilinearBaseChange.subsingleton_of_localisation c hc hg' hloc fun j => ?_
  have hv := hz j
  rw [hN j] at hv
  exact (DGModule.homologyVanishes_iff_subsingleton m).1 (hv 0)

end DerivedGeometry.Prestack

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (S : Prestack k) {X Z : ClassicalPrestack k}
  (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory)

/-- An edge of dg points of a de Rham prestack whose end lies over a point reached by a piece may
be ended at the image of a dg point of the piece, over the same arrow of algebras. -/
theorem exists_edge_deRham_to_piece
    {y z : (Prestack.dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y z) (z₀ : Z.obj)
    (ψ : G.obj z₀ ⟶ classicalPointAt z) :
    ∃ (w : (Prestack.dgPoints (deRham Z) : SSet.{u + 1}) _⦋0⦌)
      (e' : SSet.Edge y ((Prestack.dgPointsMap (deRhamMap G)).app _ w)),
      (Prestack.dgPoints.algebra _).app _ e'.edge = (Prestack.dgPoints.algebra _).app _ e.edge := by
  let g : Z.p.obj z₀ ⟶ X.p.obj (classicalPointAt z) :=
    eqToHom (G.w_obj z₀).symm ≫ X.p.map ψ
  obtain ⟨z', χ, hχ⟩ := Z.exists_lift z₀ g
  have hz' : Z.p.obj z' = X.p.obj (classicalPointAt z) := IsHomLift.codomain_eq Z.p g χ
  have hχ' : Z.p.map χ = g ≫ eqToHom hz'.symm := by
    simpa using IsHomLift.fac' Z.p g χ
  have hF := Functor.congr_hom G.w χ
  simp only [Functor.comp_map] at hF
  let v : X.p.obj (classicalPointAt z) ⟶ X.p.obj (G.obj z') :=
    eqToHom ((G.w_obj z').trans hz').symm
  obtain ⟨ω₀, ⟨hω₀, -⟩, -⟩ := X.existsUnique_factor ψ (G.map χ) v (by simp [v, hF, hχ', g])
  have sc : ∀ n, IsPullback ((classicalPoints X).app n)
      ((Prestack.dgPoints.algebra (deRham X)).app n) (X.pointsProjection.app n)
      ((ClosedSupport.dgReducedPiZero k).app n) := fun n =>
    (isPullback_classicalPoints X).map ((CategoryTheory.evaluation _ _).obj n)
  have scw : ∀ n x, X.pointsProjection.app n ((classicalPoints X).app n x) =
      (ClosedSupport.dgReducedPiZero k).app n ((Prestack.dgPoints.algebra (deRham X)).app n x) :=
    fun n x => (NatTrans.comp_app_apply _ _ _ _).symm.trans ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (isPullback_classicalPoints X).w n) x).trans
        (NatTrans.comp_app_apply _ _ _ _))
  have sZ : IsPullback ((classicalPoints Z).app (op ⦋0⦌))
      ((Prestack.dgPoints.algebra (deRham Z)).app (op ⦋0⦌)) (Z.pointsProjection.app (op ⦋0⦌))
      ((ClosedSupport.dgReducedPiZero k).app (op ⦋0⦌)) :=
    (isPullback_classicalPoints Z).map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))
  have hw₀ : Z.pointsProjection.app (op ⦋0⦌) (nerveEquiv.symm z') =
      X.pointsProjection.app (op ⦋0⦌) ((classicalPoints X).app _ z) :=
    ComposableArrows.ext₀ (F := _) (G := _) hz'
  obtain ⟨w, hw₁, hw₂⟩ := Types.exists_of_isPullback sZ (nerveEquiv.symm z')
    ((Prestack.dgPoints.algebra _).app _ z)
    (hw₀.trans (scw _ z))
  let ω : classicalPointAt y ⟶ G.obj z' := classicalHom e ≫ ω₀
  have hω : X.pointsProjection.app (op ⦋1⦌) (nerve.edgeMk ω).edge =
      X.pointsProjection.app (op ⦋1⦌) ((classicalPoints X).app _ e.edge) :=
    SSet.nerveMap_app_edgeMk_eq X.p (e.map (classicalPoints X)) ω ((G.w_obj z').trans hz')
      ((X.p.map_comp _ _).trans (congrArg (X.p.map (classicalHom e) ≫ ·) hω₀))
  obtain ⟨E, hE₁, hE₂⟩ := Types.exists_of_isPullback (sc (op ⦋1⦌)) (nerve.edgeMk ω).edge
    ((Prestack.dgPoints.algebra _).app _ e.edge)
    (hω.trans (scw _ e.edge))
  refine ⟨w, SSet.Edge.mk E ?_ ?_, hE₂⟩
  · refine Types.ext_of_isPullback (sc _) ?_ ?_
    · rw [δ_naturality_apply, hE₁]
      exact (nerve.edgeMk ω).src_eq.trans (nerveEquiv.symm_apply_apply _)
    · rw [δ_naturality_apply, hE₂, ← δ_naturality_apply, e.src_eq]
  · refine Types.ext_of_isPullback (sc _) ?_ ?_
    · rw [δ_naturality_apply, hE₁, ← NatTrans.comp_app_apply _ (classicalPoints X),
        dgPointsMap_classicalPoints]
      refine (nerve.edgeMk ω).tgt_eq.trans ?_
      change _ = (pointsMap G).app (op ⦋0⦌) ((classicalPoints Z).app (op ⦋0⦌) w)
      rw [hw₁]
      exact ComposableArrows.ext₀ (F := _) (G := _) rfl
    · rw [δ_naturality_apply, hE₂, ← δ_naturality_apply, e.tgt_eq,
        ← NatTrans.comp_app_apply _ (Prestack.dgPoints.algebra _), Prestack.dgPointsMap_algebra,
        hw₂]

/-- An edge of dg points of a product whose end lies over a point reached by a piece may be
ended at the image of a dg point of the product with the piece. -/
theorem exists_edge_to_piece
    {y z : (Prestack.dgPoints (Prestack.prod S (deRham X)) : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge y z) (z₀ : Z.obj)
    (ψ : G.obj z₀ ⟶
      classicalPointAt ((Prestack.dgPointsMap (Prestack.prod.snd S (deRham X))).app _ z)) :
    ∃ (w : (Prestack.dgPoints (Prestack.prod S (deRham Z)) : SSet.{u + 1}) _⦋0⦌)
      (e' : SSet.Edge y
        ((Prestack.dgPointsMap (Prestack.prod.map (𝟙 S) (deRhamMap G))).app _ w)),
      (Prestack.dgPoints.algebra _).app _ e'.edge = (Prestack.dgPoints.algebra _).app _ e.edge := by
  obtain ⟨w, ε, hε⟩ := exists_edge_deRham_to_piece G
    (e.map (Prestack.dgPointsMap (Prestack.prod.snd S (deRham X)))) z₀ ψ
  obtain ⟨v, e', he'⟩ := SSet.exists_edge_of_isPullback
    (Prestack.isPullback_dgPointsMap_prod S (deRham X))
    (Prestack.isPullback_dgPointsMap_prod S (deRham Z)) (Prestack.dgPointsMap_algebra _)
    (f := Prestack.dgPointsMap (Prestack.prod.map (𝟙 S) (deRhamMap G)))
    (by
      rw [← Prestack.dgPointsMap_comp, ← Prestack.dgPointsMap_comp]
      exact congrArg Prestack.dgPointsMap
        (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))))
    (by
      rw [← Prestack.dgPointsMap_comp]
      exact congrArg Prestack.dgPointsMap (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
        ((pullback.lift_fst _ _ _).trans (Category.comp_id _)))))
    e ε (hε.trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Prestack.isPullback_dgPointsMap_prod S (deRham X)).w _) e.edge))
  have h : ∀ x, (Prestack.dgPoints.algebra (Prestack.prod S (deRham X))).app (op ⦋1⦌) x =
      (Prestack.dgPoints.algebra S).app _
        ((Prestack.dgPointsMap (Prestack.prod.fst S (deRham X))).app _ x) := fun x =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.dgPointsMap_algebra
      (Prestack.prod.fst S (deRham X))) _) x).symm
  exact ⟨v, e', (h _).trans ((congrArg _ he').trans (h _).symm)⟩

variable [Algebra ℚ k] {ι : Type*} {X' : ι → ClassicalPrestack k}
  (F : ∀ i, (X' i).toBasedCategory ⥤ᵇ X.toBasedCategory)
  (hcov : ∀ a : X.obj, IsReduced (X.p.obj a) → ∃ (n : ℕ) (e : Fin n → X.p.obj a),
    CompleteOrthogonalIdempotents e ∧ ∀ (l : Fin n) (b : X.obj) (φ : a ⟶ b),
      IsReduced (X.p.obj b) → (X.p.map φ).hom (e l) = 1 → ∃ i z, Nonempty ((F i).obj z ⟶ b))

include hcov in
/-- At every dg point finitely many elements generate the unit ideal of `H₀` such that edges
inverting one of them end over points reached by the pieces. -/
theorem exists_span_reached {y : (Prestack.dgPoints (Prestack.prod S (deRham X)) :
      SSet.{u + 1}) _⦋0⦌} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex R) :
    ∃ (n : ℕ) (c : Fin n → R.1.zeroHomology), Ideal.span (Set.range c) = ⊤ ∧
      ∀ j (T : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ T.1),
        IsUnit (CommDGAlgCat.zeroHomologyMap φ (c j)) →
        ∀ z (e : SSet.Edge y z),
          (Prestack.dgPoints.algebra _).app _ e.edge = (algebraEdge φ).edge →
          ∃ i z₀, Nonempty ((F i).obj z₀ ⟶ classicalPointAt
            ((Prestack.dgPointsMap (Prestack.prod.snd S (deRham X))).app _ z)) := by
  let al := Prestack.dgPoints.algebra (Prestack.prod S (deRham X))
  let pX := Prestack.dgPointsMap (Prestack.prod.snd S (deRham X))
  obtain ⟨τ, hτ, hτn⟩ := exists_natural_reduction naturalOnEdges_toAnimatedPiZeroIso al
    (pX ≫ classicalPoints X) X.p (by
      refine (Category.assoc _ _ _).trans (((congrArg (pX ≫ ·)
        (isPullback_classicalPoints X).w).trans (Category.assoc _ _ _).symm).trans ?_)
      rw [show pX ≫ Prestack.dgPoints.algebra (deRham X) = al from
        Prestack.dgPointsMap_algebra _]
      simp only [ClosedSupport.dgReducedPiZero, animatedAlgebras.reducedPiZero, Category.assoc])
  obtain ⟨n, r, hr, hrP⟩ : ∃ (n : ℕ)
      (r : Fin n → pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R)),
      CompleteOrthogonalIdempotents r ∧ ∀ (j : Fin n) {T : (semifreeAlgebras k).Obj}
        (φ : R.1 ⟶ T.1) z (e : SSet.Edge y z), al.app _ e.edge = (algebraEdge φ).edge →
        (pointMap (dgAlgebraPiZero k) (𝟙 _) (algebraEdge φ)).hom (r j) = 1 →
        ∃ i z₀, Nonempty ((F i).obj z₀ ⟶ classicalPointAt (pX.app _ z)) := by
    suffices key : ∀ v, al.app _ y = v → ∃ (n : ℕ)
        (r : Fin n → pointRing (dgAlgebraPiZero k) (𝟙 _) v),
        CompleteOrthogonalIdempotents r ∧ ∀ (j : Fin n) {t : (DGAlgebra k) _⦋0⦌}
          (ε : SSet.Edge v t) z (e : SSet.Edge y z), al.app _ e.edge = ε.edge →
          (pointMap (dgAlgebraPiZero k) (𝟙 _) ε).hom (r j) = 1 →
          ∃ i z₀, Nonempty ((F i).obj z₀ ⟶ classicalPointAt (pX.app _ z)) by
      obtain ⟨n, r, hr, hrP⟩ := key _ hy
      exact ⟨n, r, hr, fun j _ φ => hrP j (algebraEdge φ)⟩
    rintro _ rfl
    obtain ⟨n, e, he, heP⟩ := hcov _ (hτ y).2.2
    obtain ⟨r, hr, hre⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker
      (τ y).hom.toRingHom (fun a ha => (hτ y).2.1 a ha) he fun j => (hτ y).1 (e j)
    refine ⟨n, r, hr, fun j t ε z e₁ hal hε => ?_⟩
    obtain rfl : al.app _ z = t := by
      rw [← ε.tgt_eq, ← hal, ← δ_naturality_apply, e₁.tgt_eq]
    obtain rfl : ε = e₁.map al := SSet.Edge.ext hal.symm
    refine heP j _ (nerve.homEquiv (e₁.map (pX ≫ classicalPoints X))) (hτ z).2.2 ?_
    have hn := congrArg (fun g => g.hom (r j)) (hτn e₁)
    rw [← congrFun hre j]
    exact hn.symm.trans ((congrArg (τ z).hom hε).trans (map_one _))
  let σ := ((CommDGAlgCat.zeroClassEquiv R.1).trans (pointRingEquiv R)).symm
  refine ⟨n, fun j => σ (r j), ?_, fun j T φ hu z e he => hrP j φ z e he ?_⟩
  · refine (Ideal.eq_top_iff_one _).2 ?_
    have h1 : ∑ j, σ (r j) = 1 := by rw [← map_sum, hr.complete, map_one]
    exact h1 ▸ sum_mem fun j _ => Ideal.subset_span ⟨j, rfl⟩
  · have h0 : IsIdempotentElem (σ (r j)) := (hr.idem j).map σ
    have h1 : CommDGAlgCat.zeroHomologyMap φ (σ (r j)) = 1 :=
      (IsIdempotentElem.iff_eq_one_of_isUnit hu).1 (h0.map _)
    have h2 : pointRingEquiv R (CommDGAlgCat.zeroClassEquiv R.1 (σ (r j))) = r j :=
      ((CommDGAlgCat.zeroClassEquiv R.1).trans (pointRingEquiv R)).apply_symm_apply _
    rw [← h2]
    refine (pointMap_algebraEdge_pointRingEquiv φ _).trans ?_
    rw [← CommDGAlgCat.zeroClassEquiv_zeroHomologyMap, h1, map_one, map_one]

include hcov in
/-- **Connectivity is detected on the pieces of a clopen cover.** -/
theorem isConnectiveSheaf_of_forall_pieces
    (P : (Prestack.QCoh (Prestack.prod S (deRham X)) : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ i, Prestack.IsConnectiveSheaf _ ((Prestack.underlyingPullback
      (Prestack.prod.map (𝟙 S) (deRhamMap (F i)))).app (op ⦋0⦌) P)) :
    Prestack.IsConnectiveSheaf _ P := by
  intro y a m hm
  obtain ⟨R, hy⟩ : ∃ R, (Prestack.dgPoints.algebra _).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨n, c, hc, hreach⟩ := exists_span_reached S F hcov hy
  refine Prestack.homologyVanishes_valueTuple_of_span P hy c hc m (fun j T φ hu => ?_) a
  obtain ⟨z, e, he⟩ := Prestack.exists_dgPoints_edge hy φ
  obtain ⟨i, z₀, ⟨ψ⟩⟩ := hreach j T φ hu z e he
  obtain ⟨w, e', he'⟩ := exists_edge_to_piece S (F i) e z₀ ψ
  refine ⟨_, e', he'.trans he, ?_⟩
  let G := Prestack.prod.map (𝟙 S) (deRhamMap (F i))
  have e₁ : (Prestack.evaluation _ w ≫ (Mod _).ι).app _
        ((Prestack.underlyingPullback G).app (op ⦋0⦌) P).1 =
      (Prestack.evaluation _ ((Prestack.dgPointsMap G).app _ w) ≫ (Mod _).ι).app _ P.1 :=
    (NatTrans.comp_app_apply _ _ _ _).symm.trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Prestack.pullback_evaluation_ι G w) _) _)
  intro b
  have hval := h i w
  rw [e₁] at hval
  exact hval b m hm

end DerivedGeometry.ClassicalPrestack

end
