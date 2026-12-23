import Canon.Lemmas.DerivedGeometry.EtaleLift.ToAnimatedPiZero
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LocalizationEdge
import Canon.Lemmas.DerivedGeometry.QCohSmall.BasicOpens
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Comparison
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Fibre.Local
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Compatibility
import Canon.Lemmas.InfinityCat.CoCartesianInitialPush
import Canon.Lemmas.InfinityCat.Filtered.LeftKan

/-!
# Basic opens of charts

When dg algebras model animated algebras every point can be localised at an element of its ring,
and the localisation of the algebra of a chart at a cycle of degree zero is the algebra of a chart:
its open consists of the points of the first at which the class of the cycle is invertible.  The
arguments about opens are made for the points of any left fibration over algebras.

## Main results

* `DerivedGeometry.IsPointLocalisation`: an edge localising a point at an element of its ring;
* `DerivedGeometry.isZariskiOpen_basicPoints`: where a function of an affine open is invertible;
* `DerivedGeometry.isStronglyInitial_basicPoints`: its initial point;
* `DerivedGeometry.Prestack.exists_isPointLocalisation`: localisations of points;
* `DerivedGeometry.Prestack.exists_basicOpen_chart`: basic opens of charts;
* `DerivedGeometry.Prestack.exists_basicOpen`: the same, with the algebra alone;
* `DerivedGeometry.Prestack.exists_basicOpen_at`: a basic open through a point.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

section Rings

variable {A B C B₁ C₁ : CommAlgCat.{u} k}

/-- An element outside every prime is invertible. -/
theorem isUnit_of_forall_notMem {x : C} (h : ∀ r : PrimeSpectrum C, x ∉ r.asIdeal) : IsUnit x :=
  not_not.1 fun hx => (exists_max_ideal_of_mem_nonunits hx).elim fun M hM =>
    h ⟨M, hM.1.isPrime⟩ hM.2

/-- Fractions of an invertible numerator are invertible. -/
theorem isUnit_of_fraction {a : A ⟶ B₁} {γ : B ⟶ B₁} {g : B₁ ⟶ C} {a' : A ⟶ C} {e : B ⟶ C}
    (ha : a ≫ g = a') (he : γ ≫ g = e) {c : A} {h x : B} {m : ℕ}
    (hx : a.hom c * γ.hom h ^ m = γ.hom x) (hu : IsUnit (e.hom x)) : IsUnit (a'.hom c) := by
  subst ha he
  refine isUnit_of_mul_isUnit_left (y := g.hom (γ.hom h) ^ m) ?_
  rw [CommAlgCat.hom_comp, AlgHom.comp_apply, ← map_pow g.hom, ← map_mul g.hom, hx]
  exact hu

/-- A prime outside `s` extends along a map inverting `s` universally. -/
theorem exists_residueField_lift (δ : C ⟶ C₁) {s : C}
    (hδ : ∀ (T : CommAlgCat.{u} k) (g : C ⟶ T), IsUnit (g.hom s) → ∃ f, δ ≫ f = g)
    (r : PrimeSpectrum C) (hs : s ∉ r.asIdeal) :
    ∃ F : C₁ →+* r.asIdeal.ResidueField, ∀ u, F (δ.hom u) = algebraMap C _ u := by
  obtain ⟨f, hf⟩ := hδ (CommAlgCat.of k r.asIdeal.ResidueField)
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k C r.asIdeal.ResidueField))
    (isUnit_iff_ne_zero.2 fun h => hs (r.asIdeal.algebraMap_residueField_eq_zero.1 h))
  exact ⟨f.hom.toRingHom, fun u => congrArg (fun F => F.hom u) hf⟩

/-- An element invertible in a localisation lies outside the primes surviving in it. -/
theorem notMem_of_isUnit (δ : C ⟶ C₁) {e : B ⟶ C} {g : B}
    (hδ : ∀ (T : CommAlgCat.{u} k) (f : C ⟶ T), IsUnit (f.hom (e.hom g)) → ∃ f', δ ≫ f' = f)
    (r : PrimeSpectrum C)
    (hg : PrimeSpectrum.comap e.hom.toRingHom r ∈ PrimeSpectrum.basicOpen g) {u : C}
    (hu : IsUnit (δ.hom u)) : u ∉ r.asIdeal := fun hur => by
  obtain ⟨F, hF⟩ := exists_residueField_lift δ hδ r hg
  exact (hu.map F).ne_zero ((hF u).trans (r.asIdeal.algebraMap_residueField_eq_zero.2 hur))

/-- If `c` is invertible on `C` and the fraction `x / h ^ m` after localisation, a prime of `C`
outside `h` is outside `h * x`. -/
theorem comap_mem_basicOpen_mul {d : A ⟶ C} {e : B ⟶ C} {δ : C ⟶ C₁} {a : A ⟶ B₁}
    {γ : B ⟶ B₁} {g : B₁ ⟶ C₁} (hd : d ≫ δ = a ≫ g) (he : e ≫ δ = γ ≫ g) {c : A} {h x : B}
    (hδ : ∀ (T : CommAlgCat.{u} k) (f : C ⟶ T), IsUnit (f.hom (e.hom h)) → ∃ f', δ ≫ f' = f)
    {m : ℕ} (hx : a.hom c * γ.hom h ^ m = γ.hom x) (hu : IsUnit (d.hom c)) (r : PrimeSpectrum C)
    (hr : PrimeSpectrum.comap e.hom.toRingHom r ∈ PrimeSpectrum.basicOpen h) :
    PrimeSpectrum.comap e.hom.toRingHom r ∈ PrimeSpectrum.basicOpen (h * x) := fun hmul => by
  refine ((PrimeSpectrum.comap _ r).2.mem_or_mem hmul).elim hr fun hxr => ?_
  obtain ⟨F, hF⟩ := exists_residueField_lift δ hδ r hr
  have heq : δ.hom (d.hom c) * δ.hom (e.hom h) ^ m = δ.hom (e.hom x) := by
    have hd' := congrArg (fun f => f.hom c) hd
    have hh := congrArg (fun f => f.hom h) he
    have hx' := congrArg (fun f => f.hom x) he
    simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at hd' hh hx'
    rw [hd', hh, hx', ← hx, map_mul, map_pow]
  have h₀ := congrArg F heq
  rw [map_mul, map_pow, hF, hF, hF, r.asIdeal.algebraMap_residueField_eq_zero.2
    (show e.hom x ∈ r.asIdeal from hxr),
    mul_eq_zero] at h₀
  rcases h₀ with h₀ | h₀
  · exact r.2.ne_top (Ideal.eq_top_of_isUnit_mem _
      (r.asIdeal.algebraMap_residueField_eq_zero.1 h₀) hu)
  · exact hr (r.asIdeal.algebraMap_residueField_eq_zero.1 (pow_eq_zero_iff'.1 h₀).1)

/-- A map that is `H₀` of the localisation at `a`, up to isomorphisms, inverts the class of `a`
universally and makes every element a fraction. -/
theorem localisation_of_equiv [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (a : A.zeroCycles)
    (G : FreeGenerators A) {R T' : CommAlgCat.{u} k} (θ : A.zeroHomology ≃ₐ[k] R)
    (θ' : (Localisation.algebra a).zeroHomology ≃ₐ[k] T') (F : R ⟶ T')
    (hF : ∀ c, F.hom (θ c) = θ' (zeroHomologyMap (Localisation.incl a) c)) :
    IsUnit (F.hom (θ (toZeroHomology _ a))) ∧
      (∀ t, ∃ x₀ m, t * F.hom (θ (toZeroHomology _ a)) ^ m = F.hom x₀) ∧
      ∀ (T : CommAlgCat.{u} k) (g : R ⟶ T), IsUnit (g.hom (θ (toZeroHomology _ a))) →
        ∃! h, F ≫ h = g := by
  have hsq : ∀ c, F.hom (θ c) = θ' (Localisation.zeroMap a c) := fun c => by
    rw [Localisation.zeroMap, mapZeroHomology_eq_zeroHomologyMap]
    exact hF c
  obtain ⟨hu, huniv⟩ := existsUnique_of_isLocalization_away (Localisation.zeroMap a)
    (Localisation.isLocalization_zeroMap a G) (CommAlgCat.isoMk θ).hom (CommAlgCat.isoMk θ').hom F
    (CommAlgCat.hom_ext (AlgHom.ext fun c => hsq c))
  refine ⟨hu, fun t => ?_, huniv⟩
  obtain ⟨s, rfl⟩ := θ'.surjective t
  obtain ⟨x₀, m, rfl⟩ := Localisation.exists_eq_mul_inverse_pow a G s
  refine ⟨θ x₀, m, ?_⟩
  rw [hsq, hsq, ← map_pow θ', ← map_mul θ', mul_assoc, ← mul_pow,
    mul_comm ((Localisation.algebra a).toZeroHomology (Localisation.inverse a)),
    Localisation.mapZeroHomology_mul_inverse a G, one_pow, mul_one]

end Rings

section Points

variable {B X : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)} {p : X ⟶ B}

variable (π p) in
/-- An edge `γ` localises its source at an element `h` of its ring: `h` becomes invertible, every
element of the ring of the target is a fraction, and the maps of rings inverting `h` and the edges
whose maps do so factor through it. -/
structure IsPointLocalisation {q q' : X _⦋0⦌} (γ : Edge q q') (h : pointRing π p q) : Prop where
  isUnit : IsUnit ((pointMap π p γ).hom h)
  exists_fraction : ∀ t, ∃ x m, t * (pointMap π p γ).hom h ^ m = (pointMap π p γ).hom x
  exists_comp_eq : ∀ (T : CommAlgCat.{u} k) (g : pointRing π p q ⟶ T), IsUnit (g.hom h) →
    ∃ f, pointMap π p γ ≫ f = g
  exists_edge : ∀ (a : X _⦋0⦌) (e : Edge q a), IsUnit ((pointMap π p e).hom h) →
    ∃ g : Edge q' a, pointMap π p γ ≫ pointMap π p g = pointMap π p e

variable (π p) in
theorem pointMap_id (a : X _⦋0⦌) : pointMap π p (Edge.id a) = 𝟙 _ := by
  rw [pointMap, Edge.map_id]
  exact nerve.homEquiv_id _

variable (π p) in
/-- Edges of points compose, and so do their maps of rings, in a quasicategory of points. -/
theorem exists_comp_edge [Quasicategory X] {a b c : X _⦋0⦌} (e : Edge a b) (g : Edge b c) :
    ∃ h : Edge a c, pointMap π p h = pointMap π p e ≫ pointMap π p g := by
  have := SSet.quasicategory₂_truncation (E := X)
  obtain ⟨⟨w, s⟩⟩ := Truncated.Quasicategory₂.fill21 e.toTruncated g.toTruncated
  exact ⟨Edge.ofTruncated w, (nerve.homEquiv_comp ((Edge.CompStruct.ofTruncated s).map
    (p ≫ π))).symm⟩

/-- An edge over a coCartesian one factors every edge whose map of rings factors through its. -/
theorem exists_factor_edge (hp : leftFibrations p) {a b c : X _⦋0⦌} (e : Edge a b)
    (he : InfinityCat.IsCoCartesianEdge π (p.app _ e.edge)) (h : Edge a c)
    (f : pointRing π p b ⟶ pointRing π p c) (hf : pointMap π p e ≫ f = pointMap π p h) :
    ∃ g : Edge b c, pointMap π p e ≫ pointMap π p g = pointMap π p h := by
  obtain ⟨t, ht₂, ht₁⟩ := InfinityCat.nerve_exists_triangle (e.map (p ≫ π))
    (h.map (p ≫ π)) f hf
  let σ₀ : (Λ[2, 0] : SSet.{u + 1}) ⟶ X :=
    horn₂₀.isPushout.desc (SSet.yonedaEquiv.symm e.edge) (SSet.yonedaEquiv.symm h.edge) (by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply,
        e.src_eq, h.src_eq])
  have h₀₁ : σ₀.app _ (InfinityCat.hornInitialEdge 0) = e.edge := by
    rw [← InfinityCat.horn_face_zero_two, ← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp]
    exact (congrArg SSet.yonedaEquiv (horn₂₀.isPushout.inl_desc _ _ _)).trans
      (Equiv.apply_symm_apply _ _)
  have hw : (σ₀ ≫ p) ≫ π = Λ[2, 0].ι ≫ SSet.yonedaEquiv.symm t := by
    refine horn₂₀.isPushout.hom_ext ?_ ?_
    · apply SSet.yonedaEquiv.injective
      rw [horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Category.assoc,
        horn₂₀.isPushout.inl_desc_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ht₂.symm
    · apply SSet.yonedaEquiv.injective
      rw [horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Category.assoc,
        horn₂₀.isPushout.inr_desc_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ht₁.symm
  obtain ⟨σ₁, hσ₁, -⟩ := he 0 (σ₀ ≫ p) _ hw (congrArg (p.app _) h₀₁)
  have := hp _ (.intro (n := 1) 0 Fin.last_pos)
  have sq : CommSq σ₀ Λ[2, 0].ι p σ₁ := ⟨hσ₁.symm⟩
  let s := SSet.yonedaEquiv sq.lift
  have hs₂ : X.δ 2 s = e.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (i := (0 : Fin 3)) 2 (by decide),
      Category.assoc,
      sq.fac_left]
    exact SSet.yonedaEquiv.symm_apply_eq.1 (horn₂₀.isPushout.inl_desc _ _ _).symm |>.symm
  have hs₁ : X.δ 1 s = h.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (i := (0 : Fin 3)) 1 (by decide),
      Category.assoc,
      sq.fac_left]
    exact SSet.yonedaEquiv.symm_apply_eq.1 (horn₂₀.isPushout.inr_desc _ _ _).symm |>.symm
  let g : Edge b c := Edge.mk (X.δ 0 s)
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := 1) (by decide) s).symm.trans
      ((congrArg (X.δ 0) hs₂).trans e.tgt_eq))
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := 0) (by decide) s).symm.trans
      ((congrArg (X.δ 0) hs₁).trans h.tgt_eq))
  exact ⟨g, nerve.homEquiv_comp ((Edge.CompStruct.mk (e₀₁ := e) (e₁₂ := g) (e₀₂ := h) s hs₂ rfl
    hs₁).map (p ≫ π))⟩

/-- Localisations move along isomorphisms of points. -/
theorem exists_isPointLocalisation_of_inverse [Quasicategory X] (hp : leftFibrations p)
    {q w q' : X _⦋0⦌} (i : Edge q w) (j : Edge w q)
    (hij : pointMap π p i ≫ pointMap π p j = 𝟙 _) (hji : pointMap π p j ≫ pointMap π p i = 𝟙 _)
    (h : pointRing π p q) (ε : Edge w q')
    (hco : InfinityCat.IsCoCartesianEdge π (p.app _ ε.edge))
    (hu : IsUnit ((pointMap π p ε).hom ((pointMap π p i).hom h)))
    (hs : ∀ t, ∃ x m, t * (pointMap π p ε).hom ((pointMap π p i).hom h) ^ m =
      (pointMap π p ε).hom x)
    (huniv : ∀ (T : CommAlgCat.{u} k) (g : pointRing π p w ⟶ T),
      IsUnit (g.hom ((pointMap π p i).hom h)) → ∃ f, pointMap π p ε ≫ f = g) :
    ∃ γ : Edge q q', IsPointLocalisation π p γ h := by
  have hhom : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ A), f ≫ g = 𝟙 _ → ∀ c,
      g.hom (f.hom c) = c := fun f g hfg c => congrArg (fun F => F.hom c) hfg
  obtain ⟨γ, hγ⟩ := exists_comp_edge π p i ε
  refine ⟨γ, ?_, fun t => ?_, fun T g hg => ?_, fun a e he => ?_⟩
  · rw [hγ, CommAlgCat.hom_comp, AlgHom.comp_apply]
    exact hu
  · obtain ⟨x, m, hx⟩ := hs t
    refine ⟨(pointMap π p j).hom x, m, ?_⟩
    rw [hγ, CommAlgCat.hom_comp, AlgHom.comp_apply, AlgHom.comp_apply, hhom _ _ hji x]
    exact hx
  · obtain ⟨f, hf⟩ := huniv T (pointMap π p j ≫ g) (by
      rw [CommAlgCat.hom_comp, AlgHom.comp_apply, hhom _ _ hij h]
      exact hg)
    exact ⟨f, by rw [hγ, Category.assoc, hf, reassoc_of% hij]⟩
  · obtain ⟨e', he'⟩ := exists_comp_edge π p j e
    obtain ⟨f, hf⟩ := huniv _ (pointMap π p e') (by
      rw [he', CommAlgCat.hom_comp, AlgHom.comp_apply, hhom _ _ hij h]
      exact he)
    obtain ⟨g, hg⟩ := exists_factor_edge hp ε hco e' f hf
    exact ⟨g, by rw [hγ, Category.assoc, hg, he', reassoc_of% hij]⟩

variable (π p) in
/-- An invertible edge has mutually inverse maps of rings. -/
theorem exists_inverse_pointMaps {a b a' b' : X _⦋0⦌} {e : Edge a b} (I : e.InvStruct)
    (ha : a = a') (hb : b = b') : ∃ (i : Edge b' a') (j : Edge a' b'),
      pointMap π p i ≫ pointMap π p j = 𝟙 _ ∧ pointMap π p j ≫ pointMap π p i = 𝟙 _ := by
  subst ha hb
  exact ⟨I.inv, e, (nerve.homEquiv_comp (I.invHomId.map (p ≫ π))).trans (pointMap_id π p b),
    (nerve.homEquiv_comp (I.homInvId.map (p ≫ π))).trans (pointMap_id π p a)⟩

variable {y : X _⦋0⦌} {P : Set (X _⦋0⦌)} (hP : IsZariskiOpen π p P)
  {hy : y ∈ (InfinityCat.fullSubcomplex X P).obj (op ⦋0⦌)}
  (hinit : InfinityCat.IsStronglyInitial
    (X := (InfinityCat.fullSubcomplex X P : SSet.{u + 1})) ⟨y, hy⟩)
include hP hinit

/-- A basic open of an affine open is Zariski open among all points, given localisations of all
points. -/
theorem isZariskiOpen_basicPoints [Quasicategory X]
    (hloc : ∀ (q : X _⦋0⦌) (h : pointRing π p q),
      ∃ (q' : X _⦋0⦌) (γ : Edge q q'), IsPointLocalisation π p γ h)
    (c : pointRing π p y) : IsZariskiOpen π p (basicPoints π p y c) := by
  have hyP : y ∈ P := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hy
  have hcomp : ∀ {z a : X _⦋0⦌} (E : Edge y z) (g : Edge z a) (e : Edge y a),
      pointMap π p E ≫ pointMap π p g = pointMap π p e := fun E g e =>
    pointMap_comp_of_mem hinit (hP.mem_of_edge E hyP) (hP.mem_of_edge e hyP) E g e
  intro q
  obtain ⟨W, hW⟩ := hP q
  let S : Set (pointRing π p q) := {g | ∀ (a : X _⦋0⦌) (e : Edge q a),
    IsUnit ((pointMap π p e).hom g) → ∃ d : Edge y a, IsUnit ((pointMap π p d).hom c)}
  refine ⟨W ⊓ ⨆ g ∈ S, PrimeSpectrum.basicOpen g, fun a e => ⟨?_, fun he => ?_⟩⟩
  · rintro ⟨d, hd⟩ _ ⟨r, rfl⟩
    have heW := (hW a e).1 (hP.mem_of_edge d hyP)
    refine ⟨heW ⟨r, rfl⟩, ?_⟩
    obtain ⟨_, ⟨h, rfl⟩, hrh, hhW⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (heW ⟨r, rfl⟩) W.2
    have hunit : ∀ (a' : X _⦋0⦌) (e' : Edge q a'), IsUnit ((pointMap π p e').hom h) → a' ∈ P :=
      fun a' e' hu => (hW a' e').2 (((range_comap_subset_basicOpen_iff _ h).2 hu).trans hhW)
    obtain ⟨q₁, γ, hγ⟩ := hloc q h
    obtain ⟨d₁⟩ := nonempty_edge_of_mem hinit (hunit q₁ γ hγ.isUnit)
    obtain ⟨x, m, hx⟩ := hγ.exists_fraction ((pointMap π p d₁).hom c)
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨h * x, TopologicalSpace.Opens.mem_iSup.2
      ⟨fun a' e' hu => ?_, ?_⟩⟩
    · rw [map_mul, IsUnit.mul_iff] at hu
      obtain ⟨d'⟩ := nonempty_edge_of_mem hinit (hunit a' e' hu.1)
      obtain ⟨g, hg⟩ := hγ.exists_edge a' e' hu.1
      exact ⟨d', isUnit_of_fraction (hcomp d₁ g d') hg hx hu.2⟩
    · -- the prime `r` of `a` survives in the localisation of `a` at `h`
      obtain ⟨a₁, δ, hδ⟩ := hloc a ((pointMap π p e).hom h)
      obtain ⟨d', hd'⟩ := exists_comp_edge π p d δ
      obtain ⟨e', he'⟩ := exists_comp_edge π p e δ
      obtain ⟨g, hg⟩ := hγ.exists_edge a₁ e' (by
        rw [he', CommAlgCat.hom_comp, AlgHom.comp_apply]
        exact hδ.isUnit)
      exact comap_mem_basicOpen_mul (hd'.symm.trans (hcomp d₁ g d').symm)
        (he'.symm.trans hg.symm) hδ.exists_comp_eq hx hd r hrh
  · obtain ⟨d⟩ := nonempty_edge_of_mem hinit ((hW a e).2 fun r hr => (he hr).1)
    refine ⟨d, isUnit_of_forall_notMem fun r => ?_⟩
    obtain ⟨g, hg⟩ := TopologicalSpace.Opens.mem_iSup.1 (he ⟨r, rfl⟩).2
    obtain ⟨hgS, hgr⟩ := TopologicalSpace.Opens.mem_iSup.1 hg
    -- localised at `g` the point lies in the set, so `c` is invertible off `g`
    obtain ⟨a₁, δ, hδ⟩ := hloc a ((pointMap π p e).hom g)
    obtain ⟨d', hd'⟩ := exists_comp_edge π p d δ
    obtain ⟨e', he'⟩ := exists_comp_edge π p e δ
    obtain ⟨d'', hu⟩ := hgS a₁ e' (by
      rw [he', CommAlgCat.hom_comp, AlgHom.comp_apply]
      exact hδ.isUnit)
    have hu := (mem_basicPoints_iff hinit (hP.mem_of_edge d' hyP) d' c).1 ⟨d'', hu⟩
    rw [hd', CommAlgCat.hom_comp, AlgHom.comp_apply] at hu
    exact notMem_of_isUnit _ hδ.exists_comp_eq r hgr hu

/-- If `y` is strongly initial in its open, the localisation of `y` at a function is strongly
initial among the points at which the function is invertible. -/
theorem isStronglyInitial_basicPoints (hp : leftFibrations p)
    {c : pointRing π p y} {x : X _⦋0⦌} (ε : Edge y x)
    (hco : InfinityCat.IsCoCartesianEdge π (p.app _ ε.edge)) (hε : IsUnit ((pointMap π p ε).hom c))
    (huniv : ∀ (T : CommAlgCat.{u} k) (g : pointRing π p y ⟶ T), IsUnit (g.hom c) →
      ∃! f, pointMap π p ε ≫ f = g) :
    ∃ hx : x ∈ (InfinityCat.fullSubcomplex X (basicPoints π p y c)).obj (op ⦋0⦌),
      InfinityCat.IsStronglyInitial
        (X := (InfinityCat.fullSubcomplex X (basicPoints π p y c) : SSet.{u + 1})) ⟨x, hx⟩ := by
  have hyP : y ∈ P := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hy
  refine ⟨(InfinityCat.vertex_mem_fullSubcomplex_iff _).2 ⟨ε, hε⟩, ?_⟩
  have : Epi (nerve.homEquiv (ε.map (p ≫ π))) :=
    ⟨fun g g' h => (huniv _ (pointMap π p ε ≫ g) (hε.map g.hom)).unique rfl h.symm⟩
  refine InfinityCat.IsStronglyInitial.push_nerve hp (basicPoints_subset hP hyP c) hinit ε hco ?_
  exact fun a ha g => (huniv _ (pointMap π p g)
    ((mem_basicPoints_iff hinit (hP.mem_of_edge g hyP) g c).1 ha)).exists

end Points

namespace Prestack

variable {Y : Prestack k}

/-- An edge of dg points over a map gives that map of charts. -/
theorem isChartMap_of_edge {y z : AffineChart Y}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {h : z.algebra = R}
    {f : y.algebra.1 ⟶ R.1} (E : Edge (X := (dgPoints Y : SSet.{u + 1})) y.1 z.1)
    (hE : (dgPoints.algebra Y).app _ E.edge = (algebraEdge (S := R) f).edge) :
    IsChartMap y z (f ≫ eqToHom (congrArg Subtype.val h).symm) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact ⟨E, hE⟩

variable [Algebra ℚ k]

/-- `dgPoints.pointMap_piZeroEquiv` with the algebra of the target given. -/
theorem exists_piZeroEquiv_of_algebra_eq {w z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : algebraOf ((dgPoints.algebra Y).app _ z) = R)
    {f : (algebraOf ((dgPoints.algebra Y).app _ w)).1 ⟶ R.1}
    (E : Edge (X := (dgPoints Y : SSet.{u + 1})) w z)
    (hE : (dgPoints.algebra Y).app _ E.edge = (algebraEdge f).edge) (ε : Edge w.1.1 z.1.1)
    (hε : ε.edge = E.edge.1.1) :
    ∃ e : R.1.zeroHomology ≃ₐ[k] pointRing (animatedAlgebras.piZero k) Y.proj z.1.1,
      ∀ c, (pointMap (animatedAlgebras.piZero k) Y.proj ε).hom (dgPoints.piZeroEquiv w c) =
        e (zeroHomologyMap f c) := by
  subst hR
  exact ⟨_, dgPoints.pointMap_piZeroEquiv E hE ε hε⟩

variable (hT : InfinityCat.IsEquivalence (toAnimated k))

include hT

/-- The localisation of the algebra at a cycle gives coCartesian edges of animated algebras. -/
theorem isCoCartesianEdge_localisation {A : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (a : A.1.zeroCycles) :
    InfinityCat.IsCoCartesianEdge (animatedAlgebras.piZero k) ((toAnimated k).app _
      (algebraEdge (R := A) (S := ⟨Localisation.algebra a,
        Localisation.isSemifree_algebra a A.2⟩) (Localisation.incl a)).edge) :=
  isCoCartesianEdge_toAnimated_app hT (Localisation.isCoCartesianEdge_incl A a)

/-- A dg point moves along the localisation of its algebra at a cycle to a point over a
coCartesian edge, whose map of rings inverts the class universally. -/
theorem exists_dgLocalisation (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    {A : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hA : algebraOf ((dgPoints.algebra Y).app _ w) = A) (a : A.1.zeroCycles) :
    ∃ (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (E : Edge (X := (dgPoints Y : SSet.{u + 1})) w z) (ε : Edge w.1.1 z.1.1)
      (θ : A.1.zeroHomology ≃ₐ[k] pointRing (animatedAlgebras.piZero k) Y.proj w.1.1),
      algebraOf ((dgPoints.algebra Y).app _ z) =
        ⟨Localisation.algebra a, Localisation.isSemifree_algebra a A.2⟩ ∧
      (dgPoints.algebra Y).app _ E.edge = (algebraEdge (R := A) (S := ⟨Localisation.algebra a,
        Localisation.isSemifree_algebra a A.2⟩) (Localisation.incl a)).edge ∧
      θ ≍ dgPoints.piZeroEquiv w ∧
      InfinityCat.IsCoCartesianEdge (animatedAlgebras.piZero k) (Y.proj.app _ ε.edge) ∧
      IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj ε).hom (θ (toZeroHomology _ a))) ∧
      (∀ t, ∃ x₀ m, t * (pointMap (animatedAlgebras.piZero k) Y.proj ε).hom
          (θ (toZeroHomology _ a)) ^ m =
        (pointMap (animatedAlgebras.piZero k) Y.proj ε).hom x₀) ∧
      ∀ (T : CommAlgCat.{u} k) (g : pointRing (animatedAlgebras.piZero k) Y.proj w.1.1 ⟶ T),
        IsUnit (g.hom (θ (toZeroHomology _ a))) →
          ∃! h, pointMap (animatedAlgebras.piZero k) Y.proj ε ≫ h = g := by
  subst hA
  obtain ⟨x, hx, E, hE⟩ := exists_dgPoints_pushforward w
    (R := ⟨Localisation.algebra a, Localisation.isSemifree_algebra a
      (algebraOf ((dgPoints.algebra Y).app _ w)).2⟩) (Localisation.incl a)
  let ε : Edge w.1.1 x := Edge.mk E.edge.1.1
    (congrArg (fun v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌ => v.1.1) E.src_eq)
    (congrArg (fun v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌ => v.1.1) E.tgt_eq)
  refine ⟨⟨(x, _), hx⟩, E, ε, dgPoints.piZeroEquiv w, rfl, hE, HEq.rfl, ?_, ?_⟩
  · exact (congrArg (InfinityCat.IsCoCartesianEdge (animatedAlgebras.piZero k))
      (show Y.proj.app _ ε.edge = _ from E.edge.2.trans (congrArg ((toAnimated k).app _) hE))).mpr
        (isCoCartesianEdge_localisation hT a)
  · obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree
      (algebraOf ((dgPoints.algebra Y).app _ w)).2
    obtain ⟨ez, hez⟩ := exists_piZeroEquiv_of_algebra_eq (z := ⟨(x, _), hx⟩) rfl E hE ε rfl
    exact localisation_of_equiv a G (dgPoints.piZeroEquiv w) ez
      (pointMap (animatedAlgebras.piZero k) Y.proj ε) hez

/-- **The localisation of a point** at an element of its ring. -/
theorem exists_isPointLocalisation (q : Y.points _⦋0⦌)
    (h : pointRing (animatedAlgebras.piZero k) Y.proj q) :
    ∃ (q' : Y.points _⦋0⦌) (γ : Edge q q'),
      IsPointLocalisation (animatedAlgebras.piZero k) Y.proj γ h := by
  obtain ⟨-, hX, F, -, H, h₀, h₁, hH⟩ := isEquivalence_dgPoints_fst hT Y
  obtain ⟨I⟩ := (InfinityCat.isInvertibleEdge_iff_edge _).1 (hH q)
  have hs := (InfinityCat.δ_zero_component H q).trans
    (congrArg (fun f : Y.points ⟶ Y.points => f.app _ q) h₁)
  have ht := (InfinityCat.δ_one_component H q).trans
    (congrArg (fun f : Y.points ⟶ Y.points => f.app _ q) h₀)
  obtain ⟨i, j, hij, hji⟩ := exists_inverse_pointMaps (animatedAlgebras.piZero k) Y.proj I ht hs
    (a' := (F.app _ q).1.1) (b' := q)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    ((dgPoints.piZeroEquiv (F.app _ q)).symm ((pointMap _ Y.proj i).hom h))
  obtain ⟨z, -, ε, θ, -, -, hθ, hco, hu, hs', huniv⟩ := exists_dgLocalisation hT (F.app _ q) rfl a
  have hh : θ (toZeroHomology _ a) = (pointMap _ Y.proj i).hom h := by
    rw [eq_of_heq hθ]
    exact (congrArg _ ha).trans ((dgPoints.piZeroEquiv _).apply_symm_apply _)
  rw [hh] at hu hs' huniv
  exact ⟨_, exists_isPointLocalisation_of_inverse (π := animatedAlgebras.piZero k) (p := Y.proj)
    Y.2 i j hij hji h ε hco hu hs' fun T g hg => (huniv T g hg).exists⟩

/-- **Basic opens of charts.**  The localisation of the algebra of a chart at a cycle of degree
zero is the algebra of a chart under it, whose open consists of the points at which the class of
the cycle is invertible. -/
theorem exists_basicOpen_chart (y : AffineChart Y) (a : y.algebra.1.zeroCycles) :
    ∃ (z : AffineChart Y) (h : z.algebra =
        ⟨Localisation.algebra a, Localisation.isSemifree_algebra a y.algebra.2⟩),
      IsChartMap y z (Localisation.incl a ≫ eqToHom (congrArg Subtype.val h).symm) ∧
      ∀ p, Nonempty (Edge z.1.1.1 p) ↔ ∃ e : Edge y.1.1.1 p,
        IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom
          (y.piZeroEquiv (toZeroHomology _ a))) := by
  have : Quasicategory Y.points := (isEquivalence_dgPoints_fst hT Y).2.1
  obtain ⟨P, hP, hy, hinit⟩ := id y.2
  obtain ⟨z, E, ε, θ, hz, hE, hθ, hco, hu, -, huniv⟩ := exists_dgLocalisation hT y.1 rfl a
  obtain ⟨c, hc⟩ : ∃ c, y.piZeroEquiv (toZeroHomology _ a) = c := ⟨_, rfl⟩
  have hc' : θ (toZeroHomology _ a) = c := by
    rw [eq_of_heq hθ]
    exact hc
  rw [hc'] at hu huniv
  rw [hc]
  have hQ := isZariskiOpen_basicPoints (π := animatedAlgebras.piZero k) (p := Y.proj) hP hinit
    (exists_isPointLocalisation hT) c
  obtain ⟨hzQ, hzinit⟩ := isStronglyInitial_basicPoints (π := animatedAlgebras.piZero k)
    (p := Y.proj) hP hinit (c := c) Y.2 ε hco hu huniv
  refine ⟨⟨z, _, hQ, hzQ, hzinit⟩, hz, ?_, fun p => ⟨fun ⟨g⟩ => hQ.mem_of_edge g
    ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hzQ), fun hp => ?_⟩⟩
  · exact isChartMap_of_edge (y := y) (z := ⟨z, _, hQ, hzQ, hzinit⟩) (h := hz) E hE
  · exact (hzinit.nonempty_edge ⟨p, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hp⟩).map
      fun g => g.map (InfinityCat.fullSubcomplex Y.points _).ι

/-- Every cycle of degree zero of a chart cuts out a chart with the localised algebra. -/
theorem exists_basicOpen (y : AffineChart Y) (a : y.algebra.1.zeroCycles) :
    ∃ (z : AffineChart Y) (h : z.algebra.1 = Localisation.algebra a),
      IsChartMap y z (Localisation.incl a ≫ eqToHom h.symm) ∧
      ∀ p, Nonempty (Edge z.1.1.1 p) ↔ ∃ e : Edge y.1.1.1 p,
        IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom
          (y.piZeroEquiv (toZeroHomology _ a))) := by
  obtain ⟨z, h, hz⟩ := exists_basicOpen_chart hT y a
  exact ⟨z, congrArg Subtype.val h, hz⟩

/-- A point at which the class of a cycle is invertible lies in a chart with the localised
algebra. -/
theorem exists_basicOpen_at (y : AffineChart Y) (a : y.algebra.1.zeroCycles)
    (x : Y.points _⦋0⦌) (e : Edge y.1.1.1 x)
    (he : IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom
      (y.piZeroEquiv (toZeroHomology _ a)))) :
    ∃ z : AffineChart Y,
      z.algebra = ⟨Localisation.algebra a, Localisation.isSemifree_algebra a y.algebra.2⟩ ∧
        Nonempty (Edge z.1.1.1 x) := by
  obtain ⟨z, h, -, hz⟩ := exists_basicOpen_chart hT y a
  exact ⟨z, h, (hz x).2 ⟨e, he⟩⟩

end Prestack

end DerivedGeometry

end
