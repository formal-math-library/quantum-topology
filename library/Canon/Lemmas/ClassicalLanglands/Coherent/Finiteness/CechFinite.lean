import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Comparison
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Comparison
import Canon.Lemmas.ClassicalLanglands.Coherent.GradedCech.Finiteness

/-!
# Coherent modules with finitely generated Čech cohomology

For a separated scheme over a Noetherian ring and a finite family of affine opens, the modules
whose Čech cohomology is finitely generated over the ring form an exact class of coherent modules:
the Čech complexes of a short exact sequence of quasi-coherent modules form a short exact
sequence of complexes.

## Main definitions and results

* `AlgebraicGeometry.Scheme.Modules.HasFiniteCech`: finitely generated Čech cohomology.
* `AlgebraicGeometry.Scheme.Modules.isExactClass_hasFiniteCech`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) {ι : Type} (U : ι → X.Opens)

/-- The map of systems of modules over the base induced by a map of modules. -/
abbrev cechModuleSystemMap {M N : X.Modules} (φ : M ⟶ N) :
    cechModuleSystem f U M ⟶ cechModuleSystem f U N :=
  Functor.whiskerRight (cechSystemMap U φ) (sectionsFunctor f)

/-- The map of systems is the map on sections over the intersections. -/
theorem cechTermEquiv_cechModuleSystemMap {M N : X.Modules} (φ : M ⟶ N) (s : Finset ι)
    (x : (cechModuleSystem f U M).obj s) :
    cechTermEquiv f U N s ((cechModuleSystemMap f U φ).app s x) =
      φ.app (s.inf U) (cechTermEquiv f U M s x) := by
  let z : Γ(extendOpen (s.inf U) M, ⊤) := sectionsFunctorEquiv f _ x
  change N.res (le_inf le_rfl le_top)
      (extendEquiv (s.inf U) N ⊤ ((extendOpenMap (s.inf U) φ).app ⊤ z)) = _
  rw [extendEquiv_extendOpenMap, res_app]
  rfl

variable [LinearOrder ι] [Fintype ι]

/-- The map of Čech complexes induced by a map of modules. -/
abbrev cechComplexMap {M N : X.Modules} (φ : M ⟶ N) :
    FinsetComplex.complex (cechModuleSystem f U M) ⟶
      FinsetComplex.complex (cechModuleSystem f U N) :=
  FinsetComplex.map (cechModuleSystemMap f U φ)

omit [LinearOrder ι] in
/-- The section over an intersection given by a cochain. -/
abbrev cechComponent (M : X.Modules) {n : ℕ} (x : ↑(FinsetComplex.obj (cechModuleSystem f U M) n))
    (s : FinsetComplex.Simplex ι n) : Γ(M, s.1.inf U) :=
  cechTermEquiv f U M s.1
    (Pi.π (fun s : FinsetComplex.Simplex ι n ↦ (cechModuleSystem f U M).obj s.1) s x)

omit [LinearOrder ι] in
/-- A cochain is determined by its sections over the intersections. -/
theorem cechObj_ext {M : X.Modules} {n : ℕ}
    {x y : ↑(FinsetComplex.obj (cechModuleSystem f U M) n)}
    (h : ∀ s, cechComponent f U M x s = cechComponent f U M y s) : x = y :=
  GradedCech.ext_obj fun s ↦ (cechTermEquiv f U M s.1).injective (h s)

omit [LinearOrder ι] in
/-- The sections over the intersections of the image of a cochain. -/
theorem cechComponent_mapObj {M N : X.Modules} (φ : M ⟶ N) {n : ℕ}
    (x : ↑(FinsetComplex.obj (cechModuleSystem f U M) n)) (s : FinsetComplex.Simplex ι n) :
    cechComponent f U N (FinsetComplex.mapObj (cechModuleSystemMap f U φ) n x) s =
      φ.app (s.1.inf U) (cechComponent f U M x s) := by
  rw [cechComponent, GradedCech.π_mapObj, cechTermEquiv_cechModuleSystemMap]

theorem cechComplexMap_comp {M N L : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ L) :
    cechComplexMap f U φ ≫ cechComplexMap f U ψ = cechComplexMap f U (φ ≫ ψ) :=
  HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    cechObj_ext f U fun s ↦ by
      change cechComponent f U L (FinsetComplex.mapObj (cechModuleSystemMap f U ψ) n
          (FinsetComplex.mapObj (cechModuleSystemMap f U φ) n x)) s =
        cechComponent f U L (FinsetComplex.mapObj (cechModuleSystemMap f U (φ ≫ ψ)) n x) s
      rw [cechComponent_mapObj, cechComponent_mapObj, cechComponent_mapObj]
      rfl

theorem cechComplexMap_id (M : X.Modules) : cechComplexMap f U (𝟙 M) = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    cechObj_ext f U fun s ↦ (cechComponent_mapObj f U (𝟙 M) x s).trans rfl

theorem cechComplexMap_zero (M N : X.Modules) : cechComplexMap f U (0 : M ⟶ N) = 0 :=
  HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    cechObj_ext f U fun s ↦ by
      change cechComponent f U N (FinsetComplex.mapObj (cechModuleSystemMap f U (0 : M ⟶ N)) n x) s =
        cechComponent f U N (0 : ↑(FinsetComplex.obj (cechModuleSystem f U N) n)) s
      rw [cechComponent_mapObj]
      exact ((congrArg (cechTermEquiv f U N s.1) (map_zero (Pi.π
        (fun s : FinsetComplex.Simplex ι n ↦ (cechModuleSystem f U N).obj s.1) s).hom)).trans
          (map_zero _)).symm

/-- The Čech complexes of the terms of a short complex. -/
abbrev cechSequence (S : ShortComplex X.Modules) :
    ShortComplex (CochainComplex (ModuleCat.{u} A) ℕ) :=
  ShortComplex.mk (cechComplexMap f U S.f) (cechComplexMap f U S.g)
    (by rw [cechComplexMap_comp, S.zero, cechComplexMap_zero])

variable [X.IsSeparated] {U}

/-- The Čech complexes of a short exact sequence of quasi-coherent modules form a short exact
sequence. -/
theorem shortExact_cechSequence (hU : ∀ i, IsAffineOpen (U i)) {S : ShortComplex X.Modules}
    (hS : S.ShortExact) [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] :
    (cechSequence f U S).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have := hS.mono_f
  have := hS.epi_g
  have haff (s : FinsetComplex.Simplex ι n) : IsAffineOpen (s.1.inf U) :=
    isAffineOpen_finsetInf hU (Finset.card_pos.1 (by rw [s.2]; omega))
  have hinj : Function.Injective (FinsetComplex.mapObj (cechModuleSystemMap f U S.f) n) :=
    fun x y hxy ↦ cechObj_ext f U fun s ↦ app_injective_of_mono S.f _
      (by rw [← cechComponent_mapObj, ← cechComponent_mapObj, hxy])
  have hsurj : Function.Surjective (FinsetComplex.mapObj (cechModuleSystemMap f U S.g) n) := by
    intro y
    choose x hx using fun s : FinsetComplex.Simplex ι n ↦ app_surjective_of_epi (haff s) S.g
      (cechComponent f U S.X₃ y s)
    obtain ⟨z, hz⟩ := GradedCech.exists_obj (G := cechModuleSystem f U S.X₂)
      fun s ↦ (cechTermEquiv f U S.X₂ s.1).symm (x s)
    exact ⟨z, cechObj_ext f U fun s ↦ by
      rw [cechComponent_mapObj, cechComponent, hz, AddEquiv.apply_symm_apply, hx]⟩
  have := (ModuleCat.mono_iff_injective _).2 hinj
  have := (ModuleCat.epi_iff_surjective _).2 hsurj
  refine ShortComplex.ShortExact.mk' ?_ ‹Mono _› ‹Epi _›
  rw [ShortComplex.moduleCat_exact_iff]
  intro (x : ↑(FinsetComplex.obj (cechModuleSystem f U S.X₂) n))
    (hx : FinsetComplex.mapObj (cechModuleSystemMap f U S.g) n x = 0)
  choose y hy using fun s : FinsetComplex.Simplex ι n ↦ exists_app_eq_of_exact hS.exact _
    (cechComponent f U S.X₂ x s)
    (by rw [← cechComponent_mapObj, hx, cechComponent, map_zero, map_zero])
  obtain ⟨z, hz⟩ := GradedCech.exists_obj (G := cechModuleSystem f U S.X₁)
    fun s ↦ (cechTermEquiv f U S.X₁ s.1).symm (y s)
  exact ⟨z, cechObj_ext (M := S.X₂) f U fun s ↦ (cechComponent_mapObj f U S.f z s).trans
    (by rw [cechComponent, hz, AddEquiv.apply_symm_apply, hy])⟩

omit [X.IsSeparated] [LinearOrder ι] [Fintype ι] in
/-- In an exact sequence of modules over a Noetherian ring the middle term is finitely generated
if the outer ones are. -/
theorem finite_of_exact [IsNoetherianRing A] {S : ShortComplex (ModuleCat.{u} A)} (hS : S.Exact)
    (h₁ : Module.Finite A S.X₁) (h₃ : Module.Finite A S.X₃) : Module.Finite A S.X₂ := by
  have : _root_.IsNoetherian A S.X₁ := isNoetherian_of_isNoetherianRing_of_finite A _
  have : _root_.IsNoetherian A S.X₃ := isNoetherian_of_isNoetherianRing_of_finite A _
  have : _root_.IsNoetherian A S.X₂ := isNoetherian_of_range_eq_ker S.f.hom S.g.hom
    hS.moduleCat_range_eq_ker
  infer_instance

variable (U) in
/-- The modules whose Čech cohomology for the opens is finitely generated over the base. -/
def HasFiniteCech : ObjectProperty X.Modules := fun M ↦
  ∀ q, Module.Finite A ((FinsetComplex.complex (cechModuleSystem f U M)).homology q)

/-- Finitely generated Čech cohomology defines an exact class. -/
theorem isExactClass_hasFiniteCech [IsNoetherianRing A] (hU : ∀ i, IsAffineOpen (U i)) :
    IsExactClass (HasFiniteCech f U) where
  of_isZero M hM q := by
    have : Subsingleton ↑((FinsetComplex.complex (cechModuleSystem f U M)).X q) :=
      ⟨fun x y ↦ cechObj_ext (M := M) (n := q) f U fun s ↦ by
        have h (a : Γ(M, s.1.inf U)) : a = 0 :=
          congr(($(hM.eq_of_src (𝟙 M) 0)).app (s.1.inf U) a)
        rw [h (cechComponent f U M x s), h (cechComponent f U M y s)]⟩
    exact GradedCech.finite_homology_of_finite_X _ q
  of_retract {M N} i r hir _ _ hM q := by
    have := hM q
    refine Module.Finite.of_surjective
      (HomologicalComplex.homologyMap (cechComplexMap f U r) q).hom fun x ↦
      ⟨HomologicalComplex.homologyMap (cechComplexMap f U i) q x, ?_⟩
    show HomologicalComplex.homologyMap (cechComplexMap f U r) q
      (HomologicalComplex.homologyMap (cechComplexMap f U i) q x) = x
    rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp, cechComplexMap_comp,
      hir, cechComplexMap_id, HomologicalComplex.homologyMap_id]
    rfl
  middle {S} hS h₁ h₃ q := by
    have := hS.coherent₁.1
    have := hS.coherent₂.1
    have := hS.coherent₃.1
    exact finite_of_exact ((shortExact_cechSequence f hU hS.shortExact).homology_exact₂ q)
      (h₁ q) (h₃ q)
  right {S} hS h₁ h₂ q := by
    have := hS.coherent₁.1
    have := hS.coherent₂.1
    have := hS.coherent₃.1
    exact finite_of_exact
      ((shortExact_cechSequence f hU hS.shortExact).homology_exact₃ q (q + 1) rfl)
      (h₂ q) (h₁ (q + 1))
  left {S} hS h₂ h₃ q := by
    have := hS.coherent₁.1
    have := hS.coherent₂.1
    have := hS.coherent₃.1
    have hE := shortExact_cechSequence f hU hS.shortExact
    cases q with
    | zero =>
      have := hE.mono_f
      have : Mono (HomologicalComplex.cyclesMap (cechSequence f U S).f 0) := by
        have : Mono (HomologicalComplex.cyclesMap (cechSequence f U S).f 0 ≫
            (cechSequence f U S).X₂.iCycles 0) := by
          rw [HomologicalComplex.cyclesMap_i]
          infer_instance
        exact mono_of_mono _ ((cechSequence f U S).X₂.iCycles 0)
      have := (cechSequence f U S).X₁.isIso_homologyπ ((ComplexShape.up ℕ).prev 0) 0 rfl (by simp)
      have := (cechSequence f U S).X₂.isIso_homologyπ ((ComplexShape.up ℕ).prev 0) 0 rfl (by simp)
      have : Mono ((cechSequence f U S).X₁.homologyπ 0 ≫
          HomologicalComplex.homologyMap (cechSequence f U S).f 0) := by
        rw [HomologicalComplex.homologyπ_naturality]
        infer_instance
      have : Mono (HomologicalComplex.homologyMap (cechSequence f U S).f 0) :=
        (mono_comp_iff_of_isIso ((cechSequence f U S).X₁.homologyπ 0) _).mp ‹_›
      have := h₂ 0
      exact Module.Finite.of_injective
        (HomologicalComplex.homologyMap (cechSequence f U S).f 0).hom
        ((ModuleCat.mono_iff_injective _).1 ‹_›)
    | succ q => exact finite_of_exact (hE.homology_exact₁ q (q + 1) rfl) (h₃ q) (h₂ (q + 1))

end AlgebraicGeometry.Scheme.Modules
