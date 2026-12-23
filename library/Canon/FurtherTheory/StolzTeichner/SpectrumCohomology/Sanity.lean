import Canon.AlgebraicTopology.StableHomotopy.ExtendedSupercohomology.Sanity
import Canon.FurtherTheory.StolzTeichner.SpectrumCohomology
import Canon.Lemmas.FurtherTheory.StolzTeichner.CocycleClasses
import Canon.Lemmas.FurtherTheory.StolzTeichner.SpaceClasses
import Canon.Lemmas.FoundationalLemmas.Straightening.SuspensionSphere

/-!
# Tests for the cohomology theory of a spectrum

The group of a point in the degree `n` is `π_{-n}`, so stable cohomotopy has the group `ℤ` there in
the degree `0` and no group in positive degrees. In the degree `0` an Ω-spectrum `F` gives every
cell complex `P` the set `[P, F₀]`; for an Eilenberg–MacLane spectrum this is ordinary cohomology,
the cocycles modulo coboundaries. The suspension of the spectrum raises the degree by one, disjoint
unions have products as cohomology, classes that agree on a common subcomplex come from the union,
and homotopic maps agree in cohomology.
-/

namespace FurtherTheory

open CategoryTheory Opposite SequentialSpectrum ExtendedSupercohomology
open FoundationalLemmas.Straightening HigherCat Simplicial
open scoped unitInterval

universe u

/-- At a point the group of degree `n` is `π_{-n} E`. -/
theorem nonempty_spectrumCohomology_punit (E : SequentialSpectrum.{u}) (n : ℤ) :
    Nonempty ((spectrumCohomology E n).obj (op (TopCat.of PUnit.{u + 1})) ≃+
      Additive (E.homotopyGroup (-n))) :=
  nonempty_addEquiv_representedCohomology_punit E n

/-- The stable cohomotopy of a point is `ℤ` in the degree zero. -/
theorem nonempty_spectrumCohomology_sphereSpectrum_zero :
    Nonempty ((spectrumCohomology sphereSpectrum.{u} 0).obj (op (.of PUnit.{u + 1})) ≃+ ℤ) := by
  obtain ⟨e⟩ := nonempty_spectrumCohomology_punit sphereSpectrum.{u} 0
  exact ⟨e.trans (MulEquiv.toAdditive (sphereHomotopyGroupZeroEquiv.{u}.symm.trans (.refl _)))⟩

/-- The stable cohomotopy of a point vanishes in positive degrees. -/
theorem subsingleton_spectrumCohomology_sphereSpectrum (n : ℤ) (hn : 0 < n) :
    Subsingleton ((spectrumCohomology sphereSpectrum.{u} n).obj (op (.of PUnit.{u + 1}))) := by
  obtain ⟨e⟩ := nonempty_spectrumCohomology_punit sphereSpectrum.{u} n
  have : Subsingleton (Additive (sphereSpectrum.{u}.homotopyGroup (-n))) :=
    subsingleton_homotopyGroup_sphereSpectrum_of_neg.{u} (-n) (by omega)
  exact e.toEquiv.subsingleton

/-- For an Ω-spectrum `F` of Kan complexes, the cohomology group of degree zero of a cell complex is
the set of homotopy classes of maps to the space `F₀`. -/
theorem nonempty_spectrumCohomology_equiv {F : SSet.Spectrum.{0}} (hF : F.IsOmegaSpectrum)
    (P : SSet.{0}) :
    Nonempty ((spectrumCohomology (CobordismProgram.spectrumRealisation.obj F) 0).obj
      (op (SSet.toTop.obj P)) ≃ HomotopyClass P (F.X 0)) :=
  FreeSuspension.nonempty_equiv_homotopyClass hF P

/-- The Eilenberg–MacLane spectrum `Σᵐ HA`, whose spaces are the simplicial sets of cocycles
`K(A, m)`, `K(A, m + 1)`, … -/
noncomputable def cocycleSpectrum (A : Type) [AddCommGroup A] (m : ℕ) : SSet.Spectrum.{0} :=
  .mk (fun k => SSet.cocycleSpace A (m + k)) (fun k => SSet.cocycleSpace.base A (m + k))
    (fun k => SSet.cocycleSpace.σ A (m + k)) (fun _ => SSet.cocycleSpace.base_whiskerRight_σ)
    fun _ => SSet.cocycleSpace.whiskerLeft_boundary_σ

/-- Ordinary cohomology: for the Eilenberg–MacLane spectrum `Σᵐ⁺¹ HA` the group of degree zero of a
cell complex consists of its cocycles of degree `m + 1` with values in `A` modulo coboundaries. -/
theorem exists_spectrumCohomology_cocycleSpectrum (A : Type) [AddCommGroup A] (m : ℕ)
    (P : SSet.{0}) : ∃ φ : {c : P _⦋m + 1⦌ → A // SSet.coboundary c = 0} →
      (spectrumCohomology (CobordismProgram.spectrumRealisation.obj (cocycleSpectrum A (m + 1)))
        0).obj (op (SSet.toTop.obj P)), Function.Surjective φ ∧
      ∀ c c', φ c = φ c' ↔ ∃ b : P _⦋m⦌ → A, SSet.coboundary b = c'.1 - c.1 := by
  obtain ⟨e⟩ : Nonempty (_ ≃ HomotopyClass P (SSet.cocycleSpace A (m + 1))) :=
    nonempty_spectrumCohomology_equiv (F := cocycleSpectrum A (m + 1)) (fun k =>
      ⟨SSet.cocycleSpace.kanComplex A _, SSet.cocycleSpace.isWeakEquivalence_adjoint A _⟩) P
  refine ⟨fun c => e.symm (.mk (SSet.cocycleSpace.lift c.1 c.2)), fun x => ?_, fun c c' =>
    e.symm.injective.eq_iff.trans (SSet.cocycleSpace.mk_lift_eq_mk_lift_iff c.2 c'.2)⟩
  obtain ⟨f, hf⟩ := HomotopyClass.mk_surjective (e x)
  exact ⟨⟨SSet.pullCochain f SSet.cocycleSpace.gen,
    SSet.cocycleSpace.coboundary_pullCochain_gen f⟩, e.symm_apply_eq.2 (hf ▸ congrArg _
      (SSet.cocycleSpace.hom_ext (SSet.cocycleSpace.pullCochain_lift _ _)))⟩

/-- The cohomology with coefficients in `ΣE` is that of `E` in the next degree. -/
theorem nonempty_spectrumCohomology_suspension_iso (E : SequentialSpectrum.{u}) (n : ℤ) :
    Nonempty (spectrumCohomology E.suspension n ≅ spectrumCohomology E (n + 1)) := by
  suffices h : Nonempty (toHomotopyCategory.obj (suspension^[n.toNat] (loop^[(-n).toNat]
      E.suspension)) ≅ toHomotopyCategory.obj (suspension^[(n + 1).toNat]
      (loop^[(-(n + 1)).toNat] E))) from
    h.map fun i => Functor.isoWhiskerLeft _ (preadditiveYoneda.mapIso i)
  rcases le_or_gt 0 n with hn | hn
  · rw [show (n + 1).toNat = n.toNat + 1 by omega, show (-(n + 1)).toNat = 0 by omega,
      show (-n).toNat = 0 by omega, Function.iterate_succ_apply]
    exact ⟨Iso.refl _⟩
  · have : IsIso (toHomotopyCategory.map E.loopUnit) :=
      weakEquivalences.Q_inverts _ (weakEquivalences_loopUnit E)
    obtain ⟨i⟩ := nonempty_iso_shift (asIso (toHomotopyCategory.map E.loopUnit)).symm (n + 1)
    rw [show (n + 1).toNat = 0 by omega] at i
    rw [show (n + 1).toNat = 0 by omega, show n.toNat = 0 by omega,
      show (-n).toNat = (-(n + 1)).toNat + 1 by omega, Function.iterate_succ_apply]
    exact ⟨i⟩

/-- The empty space has no cohomology. -/
theorem subsingleton_spectrumCohomology_pempty (E : SequentialSpectrum.{u}) (n : ℤ) :
    Subsingleton ((spectrumCohomology E n).obj (op (TopCat.of PEmpty.{u + 1}))) :=
  subsingleton_representedCohomology_empty E n

/-- The cohomology of a disjoint union of cell complexes, finite or not, is the product of their
cohomology groups. -/
theorem bijective_spectrumCohomology_sigma (E : SequentialSpectrum.{0}) (n : ℤ) {ι : Type}
    (A : ι → SSet.{0}) : Function.Bijective fun (x : (spectrumCohomology E n).obj
      (op (.of (Σ i, SSet.toTop.obj (A i))))) (i : ι) =>
        (spectrumCohomology E n).map (TopCat.sigmaι (fun i => SSet.toTop.obj (A i)) i).op x := by
  have := FreeSuspension.isIso_sigmaRealisation A
  let r := (spectrumCohomology E n).map (TopCat.ofHom (FreeSuspension.sigmaRealisation A)).op
  refine (Function.Bijective.of_comp_iff _
    (ConcreteCategory.bijective_of_isIso r)).1 ?_
  refine (congrArg Function.Bijective (funext fun x => funext fun i => ?_)).mp
    (FreeSuspension.bijective_sigma (suspension^[n.toNat] (loop^[(-n).toNat] E)) A)
  exact ConcreteCategory.congr_hom ((spectrumCohomology E n).map_comp
    (TopCat.ofHom (FreeSuspension.sigmaRealisation A)).op
    (TopCat.sigmaι (fun i => SSet.toTop.obj (A i)) i).op) x

/-- Exactness of Mayer and Vietoris: when a cell complex `D` is glued from `B` and `C` along a
subcomplex `A` of `B`, two classes of `B` and `C` that agree on `A` come from a class of `D`. -/
theorem exists_spectrumCohomology_of_isPushout (E : SequentialSpectrum.{0}) (n : ℤ)
    {A B C D : SSet.{0}} {i : A ⟶ B} {k : A ⟶ C} {k' : B ⟶ D} {i' : C ⟶ D} [Mono i]
    (h : IsPushout i k k' i') (x : (spectrumCohomology E n).obj (op (SSet.toTop.obj B)))
    (y : (spectrumCohomology E n).obj (op (SSet.toTop.obj C)))
    (hxy : (spectrumCohomology E n).map (SSet.toTop.map i).op x =
      (spectrumCohomology E n).map (SSet.toTop.map k).op y) :
    ∃ z, (spectrumCohomology E n).map (SSet.toTop.map k').op z = x ∧
      (spectrumCohomology E n).map (SSet.toTop.map i').op z = y := by
  let Y := suspension^[n.toNat] (loop^[(-n).toNat] E)
  have : SSet.KanComplex (FreeSuspension.infiniteLoop Y) :=
    CobordismProgram.coherentMapsSpace.kanComplex
      (CobordismProgram.coherentMapsSpace.kanComplex_simplicialStabilisation Y) _
  obtain ⟨c, rfl⟩ := (FreeSuspension.classesEquiv B Y).surjective x
  obtain ⟨d, rfl⟩ := (FreeSuspension.classesEquiv C Y).surjective y
  obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective c
  obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective d
  obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq (f := i ≫ f) (g := k ≫ g)
    ((FreeSuspension.classesEquiv A Y).injective
      ((FreeSuspension.classesEquiv_precomp Y i (.mk f)).trans
        (hxy.trans (FreeSuspension.classesEquiv_precomp Y k (.mk g)).symm)))
  obtain ⟨G, -, hG, hG₀⟩ := exists_lift_cylinder_of_mono i
    (p := Limits.terminal.from (FreeSuspension.infiniteLoop Y)) (Limits.terminal.from _) H.h 0 f
    (Limits.terminal.hom_ext _ _) (Limits.terminal.hom_ext _ _) H.h₀.symm
  have hG₁ : i ≫ SSet.ι₁ ≫ G = k ≫ g := by
    rw [← H.h₁, ← hG]
    rfl
  refine ⟨FreeSuspension.classesEquiv D Y (.mk (h.desc (SSet.ι₁ ≫ G) g hG₁)), ?_, ?_⟩
  · refine (FreeSuspension.classesEquiv_precomp Y k' _).symm.trans
      (congrArg (FreeSuspension.classesEquiv B Y) ?_)
    rw [HomotopyClass.precomp_mk, h.inl_desc]
    exact (HomotopyClass.mk_eq_of_homotopy
      { h := G, h₀ := hG₀, h₁ := rfl, rel := by ext _ ⟨⟨_, hy⟩, _⟩; simp at hy }).symm
  · refine (FreeSuspension.classesEquiv_precomp Y i' _).symm.trans
      (congrArg (FreeSuspension.classesEquiv C Y) ?_)
    rw [HomotopyClass.precomp_mk, h.inr_desc]

/-- Homotopic maps induce the same map in cohomology. -/
theorem spectrumCohomology_map_eq_of_homotopic (E : SequentialSpectrum.{u}) (n : ℤ)
    {X Y : TopCat.{u}} {f g : X ⟶ Y} (h : f.hom.Homotopic g.hom) :
    (spectrumCohomology E n).map f.op = (spectrumCohomology E n).map g.op := by
  suffices h : suspensionPlus.map f = suspensionPlus.map g from
    congrArg (fun φ : suspensionPlus.obj X ⟶ suspensionPlus.obj Y => (preadditiveYoneda.obj
      (toHomotopyCategory.obj (suspension^[n.toNat] (loop^[(-n).toNat] E)))).map φ.op) h
  obtain ⟨H⟩ := h
  let p : TopCat.of (X × ULift.{u} I) ⟶ X := TopCat.ofHom .fst
  let i (t : I) : X ⟶ TopCat.of (X × ULift.{u} I) :=
    TopCat.ofHom ⟨fun x => (x, .up t), by fun_prop⟩
  have hi (t : I) : suspensionPlus.map (i t) ≫ suspensionPlus.map p = 𝟙 _ := by
    rw [← Functor.map_comp]
    exact suspensionPlus.map_id X
  have hp : IsIso (suspensionPlus.map p) := by
    let e : ContinuousMap.HomotopyEquiv (X × ULift.{u} I) X := ⟨p.hom, (i 0).hom,
      ⟨{ toFun := fun x => (x.2.1, .up (x.1 * x.2.2.down))
         map_zero_left := fun x => by simp [i, p]
         map_one_left := fun x => by simp }⟩, .refl _⟩
    have h := ((toHomotopyCategory.map_comp _ _).symm.trans (congrArg toHomotopyCategory.map
      (suspensionSpectrumIso_hom_naturality p.hom))).trans (toHomotopyCategory.map_comp _ _)
    exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (Arrow.isoMk (toHomotopyCategory.mapIso (suspensionSpectrumIso _))
        (toHomotopyCategory.mapIso (suspensionSpectrumIso _)) h.symm)).1
      (isIso_toHomotopyCategory_suspensionSpectrumFunctor_map
        (X := .of (X × ULift.{u} I)) e)
  let K : TopCat.of (X × ULift.{u} I) ⟶ Y :=
    TopCat.ofHom ⟨fun x => H (x.2.down, x.1), by fun_prop⟩
  have h₀ : f = i 0 ≫ K := by ext x; exact (H.map_zero_left x).symm
  have h₁ : g = i 1 ≫ K := by ext x; exact (H.map_one_left x).symm
  rw [h₀, h₁, Functor.map_comp, Functor.map_comp,
    (cancel_mono (suspensionPlus.map p)).1 ((hi 0).trans (hi 1).symm)]

end FurtherTheory
