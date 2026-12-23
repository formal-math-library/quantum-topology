import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.AffineSheafification
import Canon.Lemmas.DerivedGeometry.ConnectiveComplexes.Pushforward
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses
import Canon.Lemmas.DerivedGeometry.DGModule.UnitShiftMaps
import Canon.Lemmas.InfinityCat.InvertibleClass

/-!
# Maps out of a complex with one generator on a spectrum

Let `K` be a complex on the spectrum of an algebra with one term, in degree zero, whose global
sections are free on one section.  The dg module that resolves the sections of `K` is then
equivalent to the algebra, so a homotopy class of maps to the resolution of another such complex is
a section of it: the value at the generator.

## Main definitions and results

* `DerivedGeometry.degreeZeroSection`: a section in degree zero, in the dg module of sections;
* `DerivedGeometry.exists_resolutionClass_eq_iff`: maps of resolutions as sections.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry InfinityCat

noncomputable section

namespace DerivedGeometry

attribute [local instance] Scheme.functionsAlgebraStructure DGModule.degreeZeroModule

section Sections

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A global section of the term of degree zero of a complex, in the dg module of sections. -/
def degreeZeroSection (K : CochainComplex X.left.Modules ℤ) (y : Γ(K.X 0, ⊤)) :
    (Scheme.sectionsModule X K).carrier :=
  DirectSum.of (fun n : ℤ => (Scheme.sectionsComplex K ⊤).X (-n)) 0 y

variable {K L : CochainComplex X.left.Modules ℤ}

theorem sectionsModuleMap_degreeZeroSection (φ : K ⟶ L) (y : Γ(K.X 0, ⊤)) :
    (Scheme.sectionsModuleMap φ).toLinearMap (degreeZeroSection K y) =
      degreeZeroSection L ((φ.f 0).app ⊤ y) :=
  Scheme.sectionsModuleMap_of φ 0 y

theorem smul_degreeZeroSection (a : Scheme.functionsAlgebra X) (y : Γ(K.X 0, ⊤)) :
    a • degreeZeroSection K y = degreeZeroSection K ((show Γ(X.left, ⊤) from a) • y) :=
  ((DirectSum.lof Γ(X.left, ⊤) ℤ (fun n : ℤ => (Scheme.sectionsComplex K ⊤).X (-n)) 0).map_smul a
    y).symm

theorem degreeZeroSection_injective : Function.Injective (degreeZeroSection K) :=
  DirectSum.of_injective (β := fun n : ℤ => (Scheme.sectionsComplex K ⊤).X (-n)) 0

theorem degreeZeroSection_sub (y z : Γ(K.X 0, ⊤)) :
    degreeZeroSection K (y - z) = degreeZeroSection K y - degreeZeroSection K z :=
  map_sub (DirectSum.of (fun n : ℤ => (Scheme.sectionsComplex K ⊤).X (-n)) 0) _ _

variable (hK : ∀ n : ℤ, n ≠ 0 → IsZero (K.X n))

include hK

theorem eq_zero_of_mem_deg_sectionsModule {n : ℤ} (hn : n ≠ 0)
    {z : (Scheme.sectionsModule X K).carrier} (hz : z ∈ (Scheme.sectionsModule X K).deg n) :
    z = 0 := by
  obtain ⟨y, rfl⟩ := hz
  have h := hK (-n) (neg_ne_zero.2 hn)
  have hy : y = 0 :=
    congrArg (fun g : K.X (-n) ⟶ K.X (-n) => g.app ⊤ y) (h.eq_of_src (𝟙 _) 0)
  rw [hy]
  exact map_zero _

theorem degreeZeroSection_mem_cycles (y : Γ(K.X 0, ⊤)) :
    degreeZeroSection K y ∈ (Scheme.sectionsModule X K).cycles 0 :=
  have h : degreeZeroSection K y ∈ (Scheme.sectionsModule X K).deg 0 := ⟨y, rfl⟩
  ⟨h, eq_zero_of_mem_deg_sectionsModule hK (by decide) ((Scheme.sectionsModule X K).d_mem h)⟩

omit hK in
theorem exists_degreeZeroSection_eq {z : (Scheme.sectionsModule X K).carrier}
    (hz : z ∈ (Scheme.sectionsModule X K).cycles 0) : ∃ y, degreeZeroSection K y = z :=
  hz.1

theorem eq_zero_of_mem_boundaries_sectionsModule {n : ℤ} {z : (Scheme.sectionsModule X K).carrier}
    (hz : z ∈ (Scheme.sectionsModule X K).boundaries n) : z = 0 := by
  obtain ⟨w, hw, rfl⟩ := hz
  by_cases hn : n + 1 = 0
  · refine eq_zero_of_mem_deg_sectionsModule hK (n := n) (by omega) ?_
    have := (Scheme.sectionsModule X K).d_mem hw
    rwa [add_sub_cancel_right] at this
  · exact (congrArg _ (eq_zero_of_mem_deg_sectionsModule hK hn hw)).trans (map_zero _)

end Sections

variable {k : Type u} [Field k] [CharZero k] {R : CommAlgCat.{u} k} {K L : AffineKFlat R}

/-- The class of the map of resolutions of a map of complexes. -/
abbrev resolutionClass (φ : K ⟶ L) :=
  moduleClass (R := affineResolved R) ((affineResolution R).map φ).hom

section

variable (hK : ∀ n : ℤ, n ≠ 0 → IsZero (K.obj.X n)) (hL : ∀ n : ℤ, n ≠ 0 → IsZero (L.obj.X n))
  (o : Γ(K.obj.X 0, ⊤))
  (ho : Function.Bijective fun a : Γ(((affineSchemes k).obj R).unop.obj.left, ⊤) => a • o)

include hK ho in
/-- A complex generated freely by a section in degree zero is resolved by the algebra. -/
theorem exists_unitResolution :
    ∃ υ : ((SemifreeModule.unit (affineResolved R).1.obj).shift 0).toDGModule ⟶
        ((affineResolution R).obj K).toDGModule,
      DGModule.quasiIsomorphisms _ υ ∧
      ∀ i, (toAffineSections K).toLinearMap (υ.toLinearMap
        (((SemifreeModule.unit (affineResolved R).1.obj).shift 0).gen i).val) =
          degreeZeroSection K.obj o := by
  obtain ⟨z, hz, hzo⟩ := (quasiIsomorphisms_toAffineSections K 0).1 (degreeZeroSection K.obj o)
    (degreeZeroSection_mem_cycles hK o)
  have hzo' : (toAffineSections K).toLinearMap z = degreeZeroSection K.obj o :=
    sub_eq_zero.1 (eq_zero_of_mem_boundaries_sectionsModule hK hzo)
  obtain ⟨υ, hυ⟩ := SemifreeModule.exists_hom_unitShift hz
  refine ⟨υ, ?_, fun i => (congrArg _ (hυ i)).trans hzo'⟩
  refine (DGModule.quasiIsomorphisms _).of_postcomp _ _ (quasiIsomorphisms_toAffineSections K) ?_
  let A := (affineResolved R).1.obj
  let U := (SemifreeModule.unit A).shift 0
  let g : U.toDGModule.carrier := (U.gen PUnit.unit).val
  have hg : g ∈ U.toDGModule.cycles 0 := SemifreeModule.gen_mem_cycles_unitShift PUnit.unit
  -- the value of the composite at a multiple of the generator
  have hval : ∀ a : A.carrier, (υ ≫ toAffineSections K).toLinearMap (a • g) =
      degreeZeroSection K.obj ((show Γ(((affineSchemes k).obj R).unop.obj.left, ⊤) from
        (toFunctions R).hom.toAlgHom a) • o) := fun a => by
    refine ((υ ≫ toAffineSections K).toLinearMap.map_smul a g).trans ?_
    refine (congrArg (a • ·) ((congrArg _ (hυ PUnit.unit)).trans hzo')).trans ?_
    exact smul_degreeZeroSection _ _
  have hd : ∀ {n : ℤ} {a : A.carrier}, a ∈ A.deg n → U.toDGModule.d (a • g) = A.d a • g :=
    fun ha => (U.toDGModule.d_smul g ha).trans (by
      rw [show U.toDGModule.d g = 0 from hg.2, smul_zero, smul_zero, add_zero])
  refine fun n => ⟨fun y hy => ?_, fun x hx hb => ?_⟩
  · by_cases hn : n = 0
    · subst hn
      obtain ⟨y, rfl⟩ := exists_degreeZeroSection_eq hy
      obtain ⟨b, rfl⟩ := ho.2 y
      obtain ⟨a, ha, hab⟩ := exists_toFunctions_eq R 0 b (CommDGAlgCat.mem_degreeZeroDeg_zero _)
      refine ⟨a • g, ⟨?_, ?_⟩, ?_⟩
      · have := U.toDGModule.smul_mem ha hg.1
        rwa [add_zero] at this
      · have h : A.d a = 0 := (Submodule.mem_bot k).1
          ((affineResolved R).2.deg_eq_bot (0 - 1) (by decide) ▸ A.d_mem ha)
        exact (hd ha).trans ((congrArg (· • g) h).trans (zero_smul _ g))
      · have h := (hval a).trans (congrArg (fun t => degreeZeroSection K.obj
          ((show Γ(((affineSchemes k).obj R).unop.obj.left, ⊤) from t) • o)) hab)
        exact (congrArg (· ∈ _) (sub_eq_zero.2 h)).mpr (zero_mem _)
    · obtain rfl : y = 0 := eq_zero_of_mem_deg_sectionsModule hK hn hy.1
      exact ⟨0, zero_mem _, (congrArg (· ∈ _) ((congrArg (· - _) (map_zero _)).trans
        (sub_zero _))).mpr (zero_mem _)⟩
  · have h₀ := eq_zero_of_mem_boundaries_sectionsModule hK hb
    let a : A.carrier := (show PUnit.{u + 1} →₀ A.carrier from x) PUnit.unit
    have hxa : x = a • g := (Finsupp.unique_single (show PUnit.{u + 1} →₀ A.carrier from x)).trans
      ((Finsupp.smul_single _ _ _).trans (congrArg _ (mul_one _))).symm
    have ha : a ∈ A.deg n := (congrArg (fun d => a ∈ A.deg d) ((congrArg (n - ·)
      (SemifreeModule.degree_unitShift (A := A) (n := 0) PUnit.unit)).trans (sub_zero n))).mp
        (hx.1 PUnit.unit)
    have hda : A.d a = 0 := by
      have h : A.d a • g = 0 := (hd ha).symm.trans ((congrArg _ hxa.symm).trans hx.2)
      have e := congrArg (fun t : PUnit.{u + 1} →₀ A.carrier => t PUnit.unit)
        (((Finsupp.smul_single (A.d a) (PUnit.unit : PUnit.{u + 1}) (1 : A.carrier)).trans
          (congrArg _ (mul_one _))).symm.trans h)
      exact Finsupp.single_eq_same.symm.trans e
    have ha₀ : (toFunctions R).hom.toAlgHom a = 0 := by
      have h := degreeZeroSection_injective (((hval a).symm.trans
        ((congrArg _ hxa.symm).trans h₀)).trans (map_zero _).symm)
      exact ho.1 (h.trans (zero_smul _ o).symm)
    obtain ⟨c, hc, -, hca⟩ := exists_primitive_toFunctions R (n + 1) a
      ((add_sub_cancel_right n 1).symm ▸ ha) ha₀ hda
    refine ⟨c • g, ?_, (hd hc).trans ((congrArg (· • g) hca).trans hxa.symm)⟩
    have := U.toDGModule.smul_mem hc hg.1
    rwa [add_zero] at this

include hK ho in
/-- **Maps out of a complex generated freely by a section** in degree zero are, between the
resolutions, the values at the section. -/
theorem exists_resolutionClass_eq_iff (hL : ∀ n : ℤ, n ≠ 0 → IsZero (L.obj.X n))
    (α : LeftClass.hoObj (moduleObject (affineResolved R) ((affineResolution R).obj K)) ⟶
      LeftClass.hoObj (moduleObject (affineResolved R) ((affineResolution R).obj L))) :
    ∃ b : Γ(L.obj.X 0, ⊤), ∀ φ : K ⟶ L,
      resolutionClass φ = α ↔ (φ.hom.f 0).app ⊤ o = b := by
  obtain ⟨υ, hυ, hυo⟩ := exists_unitResolution hK o ho
  have := quasicategory_moduleCategory (affineResolved R)
  have hi : IsIso (moduleClass (R := affineResolved R) υ) :=
    (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_chainMapEdge hυ)
  obtain ⟨α, rfl⟩ := exists_moduleClass_eq α
  let i : ((SemifreeModule.unit (affineResolved R).1.obj).shift 0).basis := PUnit.unit
  let z := υ.toLinearMap (((SemifreeModule.unit (affineResolved R).1.obj).shift 0).gen i).val
  have hz : z ∈ _ := DGModule.map_mem_cycles υ (SemifreeModule.gen_mem_cycles_unitShift i)
  obtain ⟨b, hb⟩ := exists_degreeZeroSection_eq (DGModule.map_mem_cycles (toAffineSections L)
    (DGModule.map_mem_cycles α hz))
  refine ⟨b, fun φ => ?_⟩
  rw [← cancel_epi (moduleClass (R := affineResolved R) υ), moduleClass_comp, moduleClass_comp,
    homMk_chainMapEdge_eq_iff, SemifreeModule.homClass_eq_iff_unitShift _ _ i]
  have hφ : (toAffineSections L).toLinearMap (((affineResolution R).map φ).hom.toLinearMap z) =
      degreeZeroSection L.obj ((φ.hom.f 0).app ⊤ o) :=
    (congrArg (fun t => DGModule.Hom.toLinearMap t z) (toAffineSections_naturality φ)).trans
      ((congrArg (Scheme.sectionsModuleMap φ.hom).toLinearMap (hυo i)).trans
        (sectionsModuleMap_degreeZeroSection φ.hom o))
  have e : (toAffineSections L).toLinearMap (((affineResolution R).map φ).hom.toLinearMap z -
      α.toLinearMap z) = degreeZeroSection L.obj ((φ.hom.f 0).app ⊤ o - b) :=
    (map_sub _ _ _).trans ((congrArg₂ (fun s t : (Scheme.sectionsModule
      ((affineSchemes k).obj R).unop.obj L.obj).carrier => s - t) hφ hb.symm).trans
        (degreeZeroSection_sub _ _).symm)
  refine ⟨fun h => sub_eq_zero.1 (degreeZeroSection_injective ?_), fun h => ?_⟩
  · exact (e.symm.trans (eq_zero_of_mem_boundaries_sectionsModule hL
      (DGModule.map_mem_boundaries (toAffineSections L) h))).trans (map_zero _).symm
  · have hi := SemifreeModule.gen_mem_cycles_unitShift (A := (affineResolved R).1.obj) (n := 0) i
    refine (quasiIsomorphisms_toAffineSections L 0).2 _ (sub_mem (DGModule.map_mem_cycles _ hi)
      (DGModule.map_mem_cycles _ hi)) ?_
    exact (congrArg (· ∈ _) (e.trans ((congrArg _ (sub_eq_zero.2 h)).trans (map_zero _)))).mpr
      (zero_mem _)

end

end DerivedGeometry

end
