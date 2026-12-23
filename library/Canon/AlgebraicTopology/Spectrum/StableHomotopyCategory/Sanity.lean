import Canon.AlgebraicTopology.Spectrum.StableHomotopyCategory
import Canon.Lemmas.AlgebraicTopology.BasedSpaceSpectrum
import Canon.Lemmas.Spectrum.SphereEndomorphisms
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# The stable homotopy category works

It is universal among the functors on homotopy classes that invert weak equivalences; a map
inverted by it induces bijections on the homotopy groups at the base points; it inverts a map
with no inverse up to homotopy; and it does not invert every map.  Over a universe the endomorphisms
of the sphere spectrum in it are the integers, with composition as multiplication.
-/

namespace CoordinateFree.Spectrum.StableHomotopyCategorySanity

open CategoryTheory OnePoint
open scoped Topology

universe u v w w'

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- Composite functor from spectra to the stable homotopy category. -/
noncomputable abbrev stabilise (A : IndexingSet U) :
    Spectrum.{u, v} A ⥤ StableHomotopyCategory.{u, v} A :=
  toHomotopyCategory A ⋙ toStableHomotopyCategory A

/-- The objects are exactly the spectra. -/
theorem bijective_stabilise_obj :
    Function.Bijective fun X : Spectrum.{u, v} A => (stabilise A).obj X :=
  (Localization.Construction.objEquiv (weakEquivalenceClasses.{u, v} A)).bijective.comp
    (g := Localization.Construction.objEquiv (weakEquivalenceClasses.{u, v} A))
    (f := fun X : Spectrum.{u, v} A => (toHomotopyCategory A).obj X)
    ⟨fun _ _ h => congrArg CategoryTheory.Quotient.as h, fun Y => ⟨Y.as, rfl⟩⟩

/-- Every weak equivalence of spectra becomes an isomorphism. -/
theorem isIso_stabilise_map {X Y : Spectrum.{u, v} A} (f : X ⟶ Y) (hf : IsWeakEquivalence f) :
    IsIso ((stabilise A).map f) :=
  (weakEquivalenceClasses A).Q_inverts _ ⟨hf⟩

/-- A functor on spectra that identifies homotopic maps and inverts weak equivalences factors
through the stable homotopy category in exactly one way. -/
theorem existsUnique_lift {D : Type w} [Category.{w'} D] (F : Spectrum.{u, v} A ⥤ D)
    (hh : ∀ ⦃X Y : Spectrum.{u, v} A⦄ (f g : X ⟶ Y), homotopic A f g → F.map f = F.map g)
    (hw : ∀ ⦃X Y : Spectrum.{u, v} A⦄ (f : X ⟶ Y), IsWeakEquivalence f → IsIso (F.map f)) :
    ∃! G : StableHomotopyCategory.{u, v} A ⥤ D, stabilise A ⋙ G = F := by
  let F₀ : HomotopyCategory.{u, v} A ⥤ D :=
    CategoryTheory.Quotient.lift _ F fun _ _ f g h => hh f g h
  have h₀ : (weakEquivalenceClasses.{u, v} A).IsInvertedBy F₀ := fun _ _ _ h => by
    rcases h with ⟨hf⟩
    exact hw _ hf
  refine ⟨Localization.Construction.lift F₀ h₀, ?_, fun G hG => ?_⟩
  · beta_reduce
    rw [Functor.assoc, Localization.Construction.fac]
    exact CategoryTheory.Quotient.lift_spec _ _ _
  · refine Localization.Construction.uniq _ _ ?_
    rw [Localization.Construction.fac]
    exact CategoryTheory.Quotient.lift_unique _ _ _ _ ((Functor.assoc _ _ _).symm.trans hG)

/-- The map on homotopy classes of loops induced by a based continuous map. -/
def loopMap {X Y : Spectrum.{u, v} A} (f : X ⟶ Y) (V : A) (k : ℕ) :
    HomotopyGroup (Fin k) (X.obj.space V) (X.obj.base V) →
      HomotopyGroup (Fin k) (Y.obj.space V) (Y.obj.base V) :=
  Prespectrum.Hom.mapHomotopyGroup f.hom V (Fin k) _ _ (f.hom.map_base V)

/-- The homotopy groups at the base point of a level, as a functor. -/
def levelGroup (V : A) (k : ℕ) : Spectrum.{u, v} A ⥤ Type v where
  obj X := HomotopyGroup (Fin k) (X.obj.space V) (X.obj.base V)
  map f := TypeCat.ofHom (loopMap f V k)
  map_id X := by
    ext c
    induction c using Quotient.inductionOn' with
    | h p => exact congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun _ => rfl))
  map_comp f g := by
    ext c
    induction c using Quotient.inductionOn' with
    | h p => exact congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun _ => rfl))

/-- Homotopic maps of spectra agree on the homotopy groups of the levels. -/
theorem loopMap_eq_of_homotopic {X Y : Spectrum.{u, v} A} {f g : X ⟶ Y} (h : homotopic A f g)
    (V : A) (k : ℕ) : loopMap f V k = loopMap g V k := by
  obtain ⟨H⟩ := h
  funext c
  refine Quotient.inductionOn' c fun p => Quotient.sound (Nonempty.intro ?_)
  exact
    { toFun := fun q => H.map V (q.1, p.1 q.2)
      continuous_toFun :=
        (H.map V).continuous.comp (continuous_fst.prodMk (p.1.continuous.comp continuous_snd))
      map_zero_left := fun y => H.map_zero V (p.1 y)
      map_one_left := fun y => H.map_one V (p.1 y)
      prop' := fun t y hy => by
        show H.map V (t, p.1 y) = f.hom.map V (p.1 y)
        rw [p.2 y hy, H.map_base, f.hom.map_base] }

/-- A weak equivalence is bijective on the homotopy groups at the base points. -/
theorem bijective_loopMap {X Y : Spectrum.{u, v} A} {f : X ⟶ Y} (hf : IsWeakEquivalence f)
    (V : A) (k : ℕ) : Function.Bijective (loopMap f V k) := by
  have key : ∀ (y : Y.obj.space V) (h : f.hom.map V (X.obj.base V) = y),
      Function.Bijective
        (Prespectrum.Hom.mapHomotopyGroup f.hom V (Fin k) (X.obj.base V) y h) := by
    rintro y rfl
    exact hf V k _
  exact key _ (f.hom.map_base V)

/-- A map that becomes an isomorphism in the stable homotopy category is bijective on all the
homotopy groups at the base points: the localization does not collapse them. -/
theorem bijective_loopMap_of_isIso_stabilise {X Y : Spectrum.{u, v} A} (f : X ⟶ Y)
    [IsIso ((stabilise A).map f)] (V : A) (k : ℕ) : Function.Bijective (loopMap f V k) := by
  obtain ⟨G, hG, -⟩ := existsUnique_lift (levelGroup.{u, v} V k)
    (fun _ _ f g h => by
      ext c
      exact congrFun (loopMap_eq_of_homotopic h V k) c)
    fun _ _ f hf => (isIso_iff_bijective _).2 (bijective_loopMap hf V k)
  have : IsIso ((levelGroup V k).map f) := by
    rw [← hG]
    exact inferInstanceAs (IsIso (G.map ((stabilise A).map f)))
  exact (isIso_iff_bijective _).1 this

/-- The level of spectra, as a functor to topological spaces of connected components. -/
def levelComponents (V : A) : Spectrum.{u, v} A ⥤ TopCat.{v} where
  obj X := TopCat.of (ConnectedComponents (X.obj.space V))
  map f := TopCat.ofHom
    ⟨(f.hom.map V).continuous.connectedComponentsMap,
      Continuous.connectedComponentsMap_continuous _⟩
  map_id X := by
    ext c
    induction c using Quotient.inductionOn' with
    | h x => rfl
  map_comp f g := by
    ext c
    induction c using Quotient.inductionOn' with
    | h x => rfl

/-- Isomorphic spectra in `hSA` have homeomorphic spaces of components on every level. -/
theorem isIso_levelComponents_map {X Y : Spectrum.{u, v} A} (f : X ⟶ Y)
    [IsIso ((toHomotopyCategory A).map f)] (V : A) : IsIso ((levelComponents V).map f) := by
  let G : HomotopyCategory.{u, v} A ⥤ TopCat.{v} :=
    CategoryTheory.Quotient.lift _ (levelComponents V) fun X Y f g ⟨H⟩ => by
      ext c
      induction c using Quotient.inductionOn' with
      | h x =>
        let path : C(unitInterval, Y.obj.space V) :=
          (H.map V).comp ((ContinuousMap.id _).prodMk (.const _ x))
        have h := isPreconnected_range path.continuous
        refine ConnectedComponents.coe_eq_coe'.2 (h.subset_connectedComponent ⟨1, ?_⟩ ⟨0, ?_⟩)
        · exact H.map_one V x
        · exact H.map_zero V x
  exact inferInstanceAs (IsIso (G.map ((toHomotopyCategory A).map f)))

/-- A continuous bijection of totally disconnected based spaces is a weak equivalence of the
spectra they are. -/
theorem isWeakEquivalence_ofBasedMap {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TotallyDisconnectedSpace Y] [TotallyDisconnectedSpace Z] {y : Y} {z : Z} (φ : C(Y, Z))
    (hb : Function.Bijective φ) (hy : φ y = z) : IsWeakEquivalence (ofBasedMap φ hy) := by
  intro V k x
  have const : ∀ {W : Type} [TopologicalSpace W] [TotallyDisconnectedSpace W]
      {P : Type} [TopologicalSpace P] [PreconnectedSpace P] (γ : C(P, W)) (p q : P),
      γ p = γ q := fun γ p q =>
    (isPreconnected_range γ.continuous).subsingleton ⟨p, rfl⟩ ⟨q, rfl⟩
  refine ⟨fun c d h => ?_, fun c => ?_⟩
  · induction c using Quotient.inductionOn' with
    | h p =>
      induction d using Quotient.inductionOn' with
      | h q =>
        obtain ⟨H⟩ := Quotient.exact h
        refine congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => hb.1 ?_))
        exact (H.apply_zero t).symm.trans
          ((const (H.toContinuousMap.comp ((ContinuousMap.id _).prodMk (.const _ t))) 0 1).trans
            (H.apply_one t))
  · induction c using Quotient.inductionOn' with
    | h q =>
      obtain ⟨w, hw⟩ := hb.2 (q.1 fun _ => 0)
      refine ⟨Quotient.mk'' ⟨.const _ w, fun t ht => hb.1 ?_⟩,
        congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => ?_))⟩
      · exact hw.trans ((const q.1 _ t).trans (q.2 t ht))
      · exact hw.trans (const q.1 _ t)

/-- The discrete space on the points of a convergent sequence and its limit. -/
abbrev SequencePoints : Type := WithTopology (OnePoint ℕ) ⊥

/-- The bijection onto a convergent sequence with its limit, as a map of spectra over `ℝ⁰`. -/
noncomputable def sequenceMap :
    ofBasedSpace SequencePoints (WithTopology.toTopology ⊥ ∞) ⟶ ofBasedSpace (OnePoint ℕ) ∞ :=
  ofBasedMap ⟨fun a => a.ofTopology, continuous_of_discreteTopology⟩ rfl

/-- The stable homotopy category inverts a map that has no inverse up to homotopy: it is more
than the category of homotopy classes. -/
theorem isIso_sequenceMap :
    IsIso ((stabilise _).map sequenceMap) ∧
      ¬ IsIso ((toHomotopyCategory _).map sequenceMap) := by
  refine ⟨isIso_stabilise_map _ (isWeakEquivalence_ofBasedMap _
    ⟨fun a b h => congrArg (WithTopology.toTopology ⊥) h,
      fun b => ⟨WithTopology.toTopology ⊥ b, rfl⟩⟩ rfl), fun hi => ?_⟩
  have := isIso_levelComponents_map sequenceMap zeroIdx
  let e := TopCat.homeoOfIso (asIso ((levelComponents zeroIdx).map sequenceMap))
  let back : OnePoint ℕ → ConnectedComponents SequencePoints := fun b => e.symm (.mk b)
  have hc : Continuous back := e.symm.continuous.comp ConnectedComponents.continuous_coe
  have hinj : Function.Injective back := fun a b h => by
    have h' : (ConnectedComponents.mk a : ConnectedComponents (OnePoint ℕ)) = .mk b :=
      e.symm.injective h
    have h'' := ConnectedComponents.coe_eq_coe.1 h'
    rw [connectedComponent_eq_singleton, connectedComponent_eq_singleton] at h''
    exact Set.singleton_injective h''
  have : DiscreteTopology (OnePoint ℕ) := DiscreteTopology.of_continuous_injective hc hinj
  have : Finite (OnePoint ℕ) := finite_of_compact_of_discrete
  exact not_finite (OnePoint ℕ)

/-- Two points and one point are different: the map to the point is not inverted. -/
theorem not_isIso_stabilise_toPoint :
    ¬ IsIso ((stabilise _).map
      (ofBasedMap (ContinuousMap.const Bool ()) (show ContinuousMap.const Bool () false = () from rfl))) := by
  intro hi
  have h := (bijective_loopMap_of_isIso_stabilise (ofBasedMap (ContinuousMap.const Bool ())
    (show ContinuousMap.const Bool () false = () from rfl)) zeroIdx 0).1
  let pt : Bool → GenLoop (Fin 0) Bool false := fun b =>
    ⟨.const _ b, fun t ht => (ht.elim fun i _ => i.elim0)⟩
  have e := h (a₁ := Quotient.mk'' (pt true)) (a₂ := Quotient.mk'' (pt false))
    (congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun _ => rfl)))
  obtain ⟨H⟩ := Quotient.exact e
  have hc := (isPreconnected_range (H.continuous.comp
    (continuous_id.prodMk (continuous_const (y := fun i : Fin 0 => (0 : unitInterval)))))).subsingleton
      ⟨0, rfl⟩ ⟨1, rfl⟩
  simp only [Function.comp_apply, id_eq] at hc
  rw [H.apply_zero, H.apply_one] at hc
  exact Bool.noConfusion hc

/-! ### The sphere spectrum of a universe -/

section Universe

variable (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [IsUniverse U]

/-- The sphere spectrum of a universe, on all its finite-dimensional subspaces. -/
noncomputable abbrev sphere : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U) :=
  sphereSpectrum IndexingSet.univ

/-- **Value over a universe**: the endomorphisms of the sphere spectrum in the stable homotopy
category are the integers, with composition as multiplication. -/
theorem nonempty_int_mulEquiv_end_sphere :
    Nonempty (ℤ ≃* End ((stabilise _).obj (sphere U))) :=
  sphereSpectrum.nonempty_end_mulEquiv

/-- Over a universe the morphisms from the sphere spectrum to a spectrum in the stable homotopy
category are the homotopy classes of maps. -/
theorem bijective_map_sphere (Z : HomotopyCategory.{u, u} (IndexingSet.univ : IndexingSet U)) :
    Function.Bijective fun f : (toHomotopyCategory _).obj (sphere U) ⟶ Z =>
      (toStableHomotopyCategory _).map f :=
  sphereSpectrum.bijective_map_toStableHomotopyCategory Z

/-- Over a universe the sphere spectrum has a map to itself, of degree two, that is not
inverted. -/
theorem exists_not_isIso_stabilise_map :
    ∃ f : sphere U ⟶ sphere U, ¬ IsIso ((stabilise _).map f) := by
  obtain ⟨V, d, ℓ, hℓ⟩ := sphereSpectrum.exists_isCollapse U
  obtain ⟨f, hf⟩ := sphereSpectrum.exists_degree_eq hℓ 2
  refine ⟨f, fun h => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : sphere U ⟶ sphere U, (stabilise _).map g = inv ((stabilise _).map f) := by
    obtain ⟨g, hg⟩ := (bijective_map_sphere U _).2 (inv ((stabilise _).map f))
    obtain ⟨g, rfl⟩ := Quot.exists_rep g
    exact ⟨g, hg⟩
  have h1 : (toHomotopyCategory _).map (f ≫ g) = (toHomotopyCategory _).map (𝟙 (sphere U)) := by
    refine (bijective_map_sphere U _).1 ?_
    have h2 := IsIso.hom_inv_id ((stabilise _).map f)
    rw [← hg] at h2
    exact ((congrArg (toStableHomotopyCategory _).map (Functor.map_comp _ _ _)).trans
      (Functor.map_comp _ _ _)).trans (h2.trans ((stabilise _).map_id _).symm)
  have h2 : sphereSpectrum.degree hℓ (f ≫ g) = sphereSpectrum.degree hℓ (𝟙 (sphere U)) := by
    rw [sphereSpectrum.degree_eq_iff, sphereSpectrum.unitClass_zpow_degree]
    exact congrArg (fun q => (levelPi.{u, u} V (d + 1)).map q (sphereSpectrum.unitClass ℓ)) h1
  rw [sphereSpectrum.degree_comp, hf, sphereSpectrum.degree_id] at h2
  omega

end Universe

end CoordinateFree.Spectrum.StableHomotopyCategorySanity
