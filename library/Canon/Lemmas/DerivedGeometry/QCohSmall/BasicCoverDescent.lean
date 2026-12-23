import Canon.Lemmas.DerivedGeometry.EtaleLift.ToAnimatedPiZero
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveSections
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.ZeroHomology
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CoveredDescent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.IdempotentDecomposition
import Canon.Lemmas.DerivedGeometry.SmoothDescent.LocusPartsDescent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductCover

/-!
# Descent of modules along covers by basic opens

Finitely many elements generating the unit ideal of `H₀` of a semifree algebra give flat
localisations that cover, so one faithfully flat map to their product.  By flat descent,
coCartesian sections of modules on the arrows out of the algebra then descend to those inverting
one of the elements.  The same holds with elements read on `π₀` of the animated algebras.

## Main results

* `DerivedGeometry.descends_unitArrows_dgAlgebraPiZero`
* `DerivedGeometry.descends_unitArrows_toAnimated`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.LeftLocalization
open InfinityCat.MarkedPair (Descends)
open CommDGAlgCat (zeroCycleClass homologyZeroMap)

noncomputable section

namespace InfinityCat

namespace MarkedPair

variable {Y S K L : SSet.{u}} {q : Y ⟶ S}

/-- Descent to a full simplicial subset passes along an isomorphism of bases. -/
theorem descends_fullSubcomplex_of_isIso [Quasicategory S] (hq : InnerFibration q) (e : K ⟶ L)
    [IsIso e] (w : L ⟶ S) {Q : Set (L _⦋0⦌)}
    (h : Descends q w (InfinityCat.fullSubcomplex L Q).ι) :
    Descends q (e ≫ w) (InfinityCat.fullSubcomplex K (e.app _ ⁻¹' Q)).ι := by
  have hle₁ : SSet.Subcomplex.range ((InfinityCat.fullSubcomplex K (e.app _ ⁻¹' Q)).ι ≫ e) ≤
      InfinityCat.fullSubcomplex L Q :=
    range_le_fullSubcomplex _ fun y => (vertex_mem_fullSubcomplex_iff y.1).1 y.2
  have hle₂ : SSet.Subcomplex.range ((InfinityCat.fullSubcomplex L Q).ι ≫ inv e) ≤
      InfinityCat.fullSubcomplex K (e.app _ ⁻¹' Q) :=
    range_le_fullSubcomplex _ fun y => by
      show e.app _ ((inv e).app _ y.1) ∈ Q
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (IsIso.inv_hom_id e) (op ⦋0⦌)) y.1).symm ▸
        (vertex_mem_fullSubcomplex_iff y.1).1 y.2
  let i : (InfinityCat.fullSubcomplex K (e.app _ ⁻¹' Q) : SSet.{u}) ≅
      (InfinityCat.fullSubcomplex L Q : SSet.{u}) :=
    { hom := SSet.Subcomplex.lift _ hle₁
      inv := SSet.Subcomplex.lift _ hle₂
      hom_inv_id := by simp [← cancel_mono (InfinityCat.fullSubcomplex K (e.app _ ⁻¹' Q)).ι]
      inv_hom_id := by simp [← cancel_mono (InfinityCat.fullSubcomplex L Q).ι] }
  refine Descends.of_comp_left (descends_of_isIso hq e) ?_
  rw [← SSet.Subcomplex.lift_ι _ hle₁]
  have : IsIso i.hom := i.isIso_hom
  exact h.comp (descends_of_isIso hq i.hom)

end MarkedPair

end InfinityCat

namespace DerivedGeometry

/-- The objects receiving a map from a strongly initial vertex of a set closed under edges form
that set. -/
theorem imageVertices_forget_eq_of_isStronglyInitial {X : SSet.{u}} {Q : Set (X _⦋0⦌)}
    (hQ : ∀ {a b : X _⦋0⦌}, SSet.Edge a b → a ∈ Q → b ∈ Q) {v : X _⦋0⦌} (hv : v ∈ Q)
    (hinit : IsStronglyInitial (X := (InfinityCat.fullSubcomplex X Q : SSet.{u}))
      ⟨v, (vertex_mem_fullSubcomplex_iff _).2 hv⟩) :
    imageVertices (altSlice.forget (SSet.const v : Δ[0] ⟶ X)) = Q := by
  refine Set.ext fun x => (mem_imageVertices_forget_iff v x).trans
    ⟨fun ⟨e⟩ => hQ e hv, fun hx => ?_⟩
  exact (hinit.nonempty_edge ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩).map
    fun e => e.map (InfinityCat.fullSubcomplex X Q).ι

/-- Inverting an element does not depend on the map to ordinary algebras up to natural
isomorphism. -/
theorem unitArrows_eq_of_natural {k : Type u} [CommRing k] {X Y : SSet.{u + 1}}
    {p : X ⟶ nerve (CommAlgCat.{u} k)} (T : X ⟶ Y) (q : Y ⟶ nerve (CommAlgCat.{u} k))
    (θ : ∀ x, nerveEquiv (p.app _ x) ≅ nerveEquiv (q.app _ (T.app _ x)))
    (hθ : ∀ {x y : X _⦋0⦌} (e : SSet.Edge x y), nerve.homEquiv (e.map p) ≫ (θ y).hom =
      (θ x).hom ≫ nerve.homEquiv (e.map (T ≫ q)))
    {s : X _⦋0⦌} {n : ℕ} (f : Fin n → pointRing p (𝟙 X) s) :
    unitArrows p f = unitArrows (T ≫ q) fun i =>
      ((θ s).hom : pointRing p (𝟙 X) s ⟶ pointRing (T ≫ q) (𝟙 X) s).hom (f i) := by
  refine Set.ext fun a => exists_congr fun i => ?_
  have h : (θ ((sliceEnd s).app _ a)).hom.hom ((edgeMap p (sliceEdge a)).hom (f i)) =
      (edgeMap (T ≫ q) (sliceEdge a)).hom ((θ s).hom.hom (f i)) :=
    congrArg (fun g => g.hom (f i)) (hθ (sliceEdge a))
  show IsUnit _ ↔ IsUnit ((edgeMap (T ≫ q) (sliceEdge a)).hom ((θ s).hom.hom (f i)))
  rw [← h]
  exact (isUnit_map_iff (CommAlgCat.algEquivOfIso (θ ((sliceEnd s).app _ a))) _).symm

/-- Generators of the unit ideal have preimages that invert the same arrows. -/
theorem exists_span_unitArrows_eq {k : Type u} [CommRing k] {X Y : SSet.{u + 1}}
    {p : X ⟶ nerve (CommAlgCat.{u} k)} (T : X ⟶ Y) (q : Y ⟶ nerve (CommAlgCat.{u} k))
    (θ : ∀ x, nerveEquiv (p.app _ x) ≅ nerveEquiv (q.app _ (T.app _ x)))
    (hθ : ∀ {x y : X _⦋0⦌} (e : SSet.Edge x y), nerve.homEquiv (e.map p) ≫ (θ y).hom =
      (θ x).hom ≫ nerve.homEquiv (e.map (T ≫ q)))
    {s : X _⦋0⦌} {A : Type u} [CommRing A] (e : A ≃+* pointRing p (𝟙 X) s) {n : ℕ}
    (f : Fin n → pointRing (T ≫ q) (𝟙 X) s) (hf : Ideal.span (Set.range f) = ⊤) :
    ∃ x : Fin n → A, Ideal.span (Set.range x) = ⊤ ∧
      unitArrows p (fun i => e (x i)) = unitArrows (T ≫ q) f := by
  let ε : A ≃+* pointRing (T ≫ q) (𝟙 X) s :=
    e.trans (CommAlgCat.algEquivOfIso (θ s)).toRingEquiv
  refine ⟨fun i => ε.symm (f i), span_range_map ε.symm.toRingHom hf, ?_⟩
  rw [unitArrows_eq_of_natural T q θ hθ]
  exact congrArg _ (funext fun i => ε.apply_symm_apply (f i))

/-- A map inverse to an isomorphism brings vertices back. -/
theorem inv_app_app {K L : SSet.{u}} (φ : K ⟶ L) [IsIso φ] (b : K _⦋0⦌) :
    (inv φ).app _ (φ.app _ b) = b :=
  (NatTrans.comp_app_apply φ (inv φ) _ b).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id φ) (op ⦋0⦌)) b)

/-- The arrows out of `s` to which an initial one of a set closed under edges leads form that
set. -/
theorem preimage_imageVertices_edgeVertex {S : SSet.{u}} {s : S _⦋0⦌} {P : Set ((slice s) _⦋0⦌)}
    (hP : ∀ {a b : (slice s) _⦋0⦌}, SSet.Edge a b → a ∈ P → b ∈ P) {c : (slice s) _⦋0⦌}
    (hc : c ∈ P)
    (hinit : IsStronglyInitial (X := (InfinityCat.fullSubcomplex (slice s) P : SSet.{u}))
      ⟨c, (vertex_mem_fullSubcomplex_iff _).2 hc⟩)
    {y : S _⦋0⦌} (e : SSet.Edge s y) (hce : (sliceEdge c).edge = e.edge) :
    (altSliceOfSlice s).app _ ⁻¹' imageVertices (altSlice.forget
      (SSet.const (altSlice.edgeVertex s e) : Δ[0] ⟶ altSlice (SSet.const s : Δ[0] ⟶ S))) = P := by
  have := isIso_altSliceOfSlice s
  let Q := (inv (altSliceOfSlice s)).app _ ⁻¹' P
  have hPQ : ∀ b, (altSliceOfSlice s).app _ b ∈ Q ↔ b ∈ P := fun b =>
    iff_of_eq (congrArg (· ∈ P) (inv_app_app (altSliceOfSlice s) b))
  obtain ⟨he, hinit'⟩ := isStronglyInitial_edgeVertex hPQ hc hinit e hce
  rw [imageVertices_forget_eq_of_isStronglyInitial (Q := Q)
    (fun f h => hP (f.map (inv (altSliceOfSlice s))) h) he hinit']
  exact Set.ext hPQ

/-- Descent along an isomorphism, with the base of the source named. -/
theorem descends_of_base_eq {Y S K : SSet.{u}} {q : Y ⟶ S} {v v' : K ⟶ S} (h : v = v')
    {C : SSet.{u}} {r : C ⟶ K} (hd : Descends q v r) : Descends q v' r :=
  h ▸ hd

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The arrows to which the localisation at a cycle leads are those inverting its class. -/
theorem preimage_imageVertices_incl (R : (semifreeAlgebras k).Obj) (a : R.1.zeroCycles) :
    (altSliceOfSlice (algebraVertex R)).app _ ⁻¹' imageVertices (altSlice.forget (SSet.const
      (altSlice.edgeVertex (algebraVertex R)
        (algebraEdge (S := Localisation.obj R a) (Localisation.incl a))) :
      Δ[0] ⟶ altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k))) =
    unitArrows (dgAlgebraPiZero k) ![pointRingEquiv R (zeroCycleClass R.1 a)] := by
  have := innerFibration_dgAlgebraPiZero (k := k)
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  obtain ⟨hunit, huniv⟩ := Localisation.existsUnique_of_isUnit R a
    (E := Localisation.obj R a) (Localisation.incl a) (Localisation.isLocalization_zeroMap a G)
  obtain ⟨c, hc, hce, hinit⟩ := exists_isStronglyInitial_unitArrows (dgAlgebraPiZero k)
    (dgEdge (X := R) (Y := Localisation.obj R a) (Localisation.incl a))
    (Localisation.isCoCartesianEdge_incl R a) _ hunit huniv
  rw [pointRingEquiv_zeroCycleClass]
  exact preimage_imageVertices_edgeVertex (fun e => mem_unitArrows_of_edge _ e) hc hinit
    (algebraEdge (S := Localisation.obj R a) (Localisation.incl a)) hce

/-- **Modules descend along covers by basic opens**, the opens read on `H₀`. -/
theorem descends_unitArrows_dgAlgebraPiZero (R : (semifreeAlgebras k).Obj) {n : ℕ}
    (x : Fin n → R.1.homologyZero) (hx : Ideal.span (Set.range x) = ⊤) :
    Descends (moduleFamilyProj k)
      (sliceEnd (algebraVertex R) ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
      (InfinityCat.fullSubcomplex (slice (algebraVertex R))
        (unitArrows (dgAlgebraPiZero k) fun i => pointRingEquiv R (x i))).ι := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := innerFibration_dgAlgebraPiZero (k := k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  choose a ha using fun i => CommDGAlgCat.zeroCycleClass_surjective (x i)
  let T : Fin n → (semifreeAlgebras k).Obj := fun i => Localisation.obj R (a i)
  let φ : ∀ i, R.1 ⟶ (T i).1 := fun i => Localisation.incl (a i)
  -- the localisations cover
  have hcov : ∀ p : PrimeSpectrum R.1.homologyZero,
      ∃ i, p ∈ Set.range (PrimeSpectrum.comap (homologyZeroMap (φ i))) := fun p => by
    have hp : ∃ i, x i ∉ p.asIdeal := by
      by_contra! hp
      refine p.isPrime.ne_top (top_le_iff.1 (hx ▸ Ideal.span_le.2 ?_))
      rintro _ ⟨i, rfl⟩
      exact hp i
    obtain ⟨i, hi⟩ := hp
    refine ⟨i, ?_⟩
    let := (homologyZeroMap (φ i)).toAlgebra
    have hloc := Localisation.isLocalization_homologyZeroMap (a i)
    exact (PrimeSpectrum.localization_away_comap_range (Localisation.algebra (a i)).homologyZero
      (zeroCycleClass R.1 (a i))).ge ((ha i).symm ▸ hi :)
  obtain ⟨S, ψ, pr, hpr, hψ, hbij⟩ :=
    exists_product_cover T φ (fun i => Localisation.isFlatMap_incl (a i)) hcov
  obtain ⟨r, hr, hπ⟩ := isStronglyInitial_idempotentLocus T pr hbij
  have hd := descends_coveredObjects_of_product
    (fun _ _ _ hφ _ hX hR => (sections_clauses_of_conerve hX hφ hR).2.2.2.1)
    (fun _ r' hr' => descends_locusParts r' hr') φ ψ pr hpr hψ r hr hπ
  -- the covered arrows are those inverting an element
  have := isIso_altSliceOfSlice (algebraVertex R)
  have hall : (altSliceOfSlice (algebraVertex R)).app _ ⁻¹' coveredObjects φ =
      unitArrows (dgAlgebraPiZero k) fun i => pointRingEquiv R (x i) := by
    rw [Set.preimage_iUnion, Set.iUnion_congr fun i => preimage_imageVertices_incl R (a i)]
    refine Set.ext fun b => Set.mem_iUnion.trans (exists_congr fun i => ?_)
    show _ ↔ IsUnit ((edgeMap (dgAlgebraPiZero k) (sliceEdge b)).hom (pointRingEquiv R (x i)))
    rw [← ha i]
    exact ⟨fun ⟨j, h⟩ => by fin_cases j; exact h, fun h => ⟨0, h⟩⟩
  have h := MarkedPair.descends_fullSubcomplex_of_isIso hq.1 (altSliceOfSlice (algebraVertex R))
    (sliceBase R) hd
  rw [hall] at h
  refine descends_of_base_eq ?_ h
  rw [← Category.assoc, altSliceOfSlice, altSlice.lift_forget']

/-- **Modules descend along covers by basic opens**, the opens read on `π₀` of animated
algebras. -/
theorem descends_unitArrows_toAnimated (s : (DGAlgebra k) _⦋0⦌) (n : ℕ)
    (f : Fin n → pointRing (toAnimated k ≫ animatedAlgebras.piZero k) (𝟙 (DGAlgebra k)) s)
    (hf : Ideal.span (Set.range f) = ⊤) :
    Descends (moduleFamilyProj k) (sliceEnd s ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
      (InfinityCat.fullSubcomplex (slice s)
        (unitArrows (toAnimated k ≫ animatedAlgebras.piZero k) f)).ι := by
  obtain ⟨R, rfl⟩ : ∃ R, algebraVertex R = s := ⟨algebraOf s, algebraVertex_algebraOf s⟩
  obtain ⟨x, hx, heq⟩ := exists_span_unitArrows_eq (toAnimated k) (animatedAlgebras.piZero k)
    toAnimatedPiZeroIso
    (fun e => naturalOnEdges_toAnimatedPiZeroIso e)
    (pointRingEquiv R) f hf
  exact heq ▸ descends_unitArrows_dgAlgebraPiZero R x hx

end DerivedGeometry

end
