import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.Resolution
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Quasi-isomorphisms of bounded above complexes of flat modules

An additive functor on modules that keeps short exact sequences with flat quotient short exact
keeps quasi-isomorphisms between bounded above complexes of flat modules. Extension of scalars
along any ring map is such a functor, so the finite projective model of a flat complex computes
all its base changes.
-/

universe v u v' u'

open CategoryTheory Limits

namespace CochainComplex

variable {R : Type u} [CommRing R] {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : ModuleCat.{v} R ⥤ D) [F.Additive]

/-- In a bounded above acyclic complex of flat modules all cycles are flat. -/
theorem flat_ker_of_acyclic (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) [K.IsStrictlyLE n]
    (hflat : ∀ i, Module.Flat R (K.X i)) (hK : K.Acyclic) (i : ℤ) :
    Module.Flat R (LinearMap.ker (K.d i (i + 1)).hom) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n + 1 ≤ i + k := ⟨(n + 1 - i).toNat, by lia⟩
  induction k generalizing i with
  | zero =>
    have := ModuleCat.subsingleton_of_isZero (K.isZero_of_isStrictlyLE n i (by lia))
    infer_instance
  | succ k ih =>
    have := ih (i + 1) (by lia)
    have := hflat i
    have hd : ∀ x, (K.d i (i + 1)).hom x ∈ LinearMap.ker (K.d (i + 1) (i + 1 + 1)).hom :=
      fun x => ConcreteCategory.congr_hom (K.d_comp_d i (i + 1) (i + 1 + 1)) x
    let p := LinearMap.codRestrict _ (K.d i (i + 1)).hom hd
    have hp : Function.Surjective p := by
      intro z
      have hex := (K.exactAt_iff' i (i + 1) (i + 1 + 1) (by simp) (by simp)).mp (hK (i + 1))
      obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex z.1 z.2
      exact ⟨x, Subtype.ext hx⟩
    have hker : LinearMap.ker p = LinearMap.ker (K.d i (i + 1)).hom :=
      LinearMap.ker_codRestrict ..
    rw [← hker]
    exact Module.Flat.ker_of_surjective p hp

/-- An additive functor that keeps short exact sequences with flat quotient short exact maps a
bounded above acyclic complex of flat modules to an acyclic complex. -/
theorem acyclic_map_of_flat
    (hF : ∀ S : ShortComplex (ModuleCat.{v} R), S.ShortExact → Module.Flat R S.X₃ →
      (S.map F).ShortExact)
    (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) [K.IsStrictlyLE n]
    (hflat : ∀ i, Module.Flat R (K.X i)) (hK : K.Acyclic) :
    ((F.mapHomologicalComplex _).obj K).Acyclic := by
  let Z (i : ℤ) := ModuleCat.of R (LinearMap.ker (K.d i (i + 1)).hom)
  have hZ (i : ℤ) : Module.Flat R (Z i) := flat_ker_of_acyclic K n hflat hK i
  -- the short exact sequence `Z i → K i → Z (i + 1)`
  have hd (i : ℤ) (x : K.X i) :
      (K.d i (i + 1)).hom x ∈ LinearMap.ker (K.d (i + 1) (i + 1 + 1)).hom :=
    ConcreteCategory.congr_hom (K.d_comp_d i (i + 1) (i + 1 + 1)) x
  let ι (i : ℤ) : Z i ⟶ K.X i := ModuleCat.ofHom (Submodule.subtype _)
  let p (i : ℤ) : K.X i ⟶ Z (i + 1) := ModuleCat.ofHom (LinearMap.codRestrict _ _ (hd i))
  have hw (i : ℤ) : ι i ≫ p i = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext x.2)
  let S (i : ℤ) : ShortComplex (ModuleCat.{v} R) := ShortComplex.mk (ι i) (p i) (hw i)
  have hS (i : ℤ) : (S i).ShortExact := by
    refine ModuleCat.shortComplex_shortExact _ (fun y => ?_) (Submodule.injective_subtype _) ?_
    · exact ⟨fun hy => ⟨⟨y, congrArg Subtype.val hy⟩, rfl⟩,
        by rintro ⟨x, rfl⟩; exact ConcreteCategory.congr_hom (hw i) x⟩
    · intro z
      have hex := (K.exactAt_iff' i (i + 1) (i + 1 + 1) (by simp) (by simp)).mp (hK (i + 1))
      obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex z.1 z.2
      exact ⟨x, Subtype.ext hx⟩
  have hSF (i : ℤ) : ((S i).map F).ShortExact := hF _ (hS i) (hZ (i + 1))
  intro m
  obtain ⟨j, rfl⟩ : ∃ j, j + 1 = m := ⟨m - 1, by lia⟩
  rw [HomologicalComplex.exactAt_iff' _ j (j + 1) (j + 1 + 1) (by simp) (by simp)]
  have hpι (i : ℤ) : p i ≫ ι (i + 1) = K.d i (i + 1) := rfl
  let T : ShortComplex D :=
    ShortComplex.mk (F.map (K.d j (j + 1))) (F.map (p (j + 1))) (by
      rw [← hpι j, ← F.map_comp, Category.assoc,
        hw (j + 1), comp_zero, F.map_zero])
  let a : T ⟶ (S (j + 1)).map F :=
    { τ₁ := F.map (p j)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := ((F.map_comp _ _).symm.trans (congrArg F.map (hpι j))).trans
        (Category.comp_id _).symm
      comm₂₃ := (Category.id_comp _).trans (Category.comp_id _).symm }
  let b : T ⟶ ((F.mapHomologicalComplex _).obj K).sc' j (j + 1) (j + 1 + 1) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := F.map (ι (j + 1 + 1))
      comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
      comm₂₃ := (Category.id_comp _).trans
        ((F.map_comp _ _).symm.trans (congrArg F.map (hpι (j + 1)))).symm }
  have : Epi a.τ₁ := (hSF j).epi_g
  have : Mono b.τ₃ := (hSF (j + 1 + 1)).mono_f
  have : IsIso a.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono a.τ₃ := inferInstanceAs (Mono (𝟙 _))
  have : Epi b.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso b.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  rw [← ShortComplex.exact_iff_of_epi_of_isIso_of_mono b,
    ShortComplex.exact_iff_of_epi_of_isIso_of_mono a]
  exact (hSF (j + 1)).exact

/-- An additive functor that keeps short exact sequences with flat quotient short exact keeps
quasi-isomorphisms between bounded above complexes of flat modules. -/
theorem quasiIso_map_of_flat
    (hF : ∀ S : ShortComplex (ModuleCat.{v} R), S.ShortExact → Module.Flat R S.X₃ →
      (S.map F).ShortExact)
    {K L : CochainComplex (ModuleCat.{v} R) ℤ} (φ : K ⟶ L) (n : ℤ) [K.IsStrictlyLE n]
    [L.IsStrictlyLE n] (hK : ∀ i, Module.Flat R (K.X i)) (hL : ∀ i, Module.Flat R (L.X i))
    [QuasiIso φ] : QuasiIso ((F.mapHomologicalComplex _).map φ) := by
  have : (mappingCone φ).IsStrictlyLE n := by
    rw [isStrictlyLE_iff]
    exact fun i hi => HomologicalComplex.homotopyCofiber.isZero_X φ i
      (L.isZero_of_isStrictlyLE n i) fun k hk =>
        K.isZero_of_isStrictlyLE n k (by simp only [ComplexShape.up_Rel] at hk; lia)
  have hflat (i : ℤ) : Module.Flat R ((mappingCone φ).X i) := by
    have := hK (i + 1)
    have := hL i
    have : Module.Flat R (K.X (i + 1) × L.X i) := Module.Flat.prod_of_flat
    exact Module.Flat.of_linearEquiv
      ((HomologicalComplex.homotopyCofiber.XIsoBiprod φ i (i + 1) rfl) ≪≫
        ModuleCat.biprodIsoProd _ _).toLinearEquiv
  have h := acyclic_map_of_flat F hF (mappingCone φ) n hflat
    ((quasiIso_iff_acyclic_mappingCone φ).mp inferInstance)
  rw [quasiIso_iff_acyclic_mappingCone]
  exact fun i => (h i).of_iso (mappingCone.mapHomologicalComplexIso φ F)

end CochainComplex

namespace ModuleCat

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- Extension of scalars keeps a short exact sequence with flat quotient short exact. -/
theorem shortExact_map_extendScalars {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact)
    (hflat : Module.Flat R T.X₃) : (T.map (extendScalars.{u, u, u} f)).ShortExact := by
  let := f.toAlgebra
  have := hflat
  have hex : Function.Exact T.f T.g :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp hT.exact
  exact ModuleCat.shortComplex_shortExact _
    (lTensor_exact S hex hT.moduleCat_surjective_g)
    (LinearMap.lTensor_injective_of_exact_of_flat T.g.hom hT.moduleCat_surjective_g T.f.hom
      hT.moduleCat_injective_f hex S)
    (LinearMap.lTensor_surjective S hT.moduleCat_surjective_g)

end ModuleCat

namespace CochainComplex

/-- Extension of scalars keeps quasi-isomorphisms between bounded above complexes of flat
modules. -/
theorem quasiIso_map_extendScalars {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (φ : K ⟶ L) (n : ℤ) [K.IsStrictlyLE n]
    [L.IsStrictlyLE n] (hK : ∀ i, Module.Flat R (K.X i)) (hL : ∀ i, Module.Flat R (L.X i))
    [QuasiIso φ] :
    QuasiIso (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex _).map φ) :=
  have := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).left_adjoint_additive
  quasiIso_map_of_flat _ (fun _ => ModuleCat.shortExact_map_extendScalars f) φ n hK hL

/-- Over a Noetherian ring, a cochain complex of flat modules concentrated in the degrees
`0, …, n` with finitely generated cohomology receives a quasi-isomorphism from a complex of
finitely generated projective modules concentrated in the same degrees. -/
theorem exists_finite_projective_quasiIso {A : Type u} [CommRing A] [IsNoetherianRing A] (n : ℕ)
    (C : CochainComplex (ModuleCat.{u} A) ℤ) [C.IsStrictlyGE 0] [C.IsStrictlyLE n]
    (hflat : ∀ i, Module.Flat A (C.X i)) (hfin : ∀ i, Module.Finite A (C.homology i)) :
    ∃ (K : CochainComplex (ModuleCat.{u} A) ℤ) (φ : K ⟶ C), K.IsStrictlyGE 0 ∧ K.IsStrictlyLE n ∧
      (∀ i, Module.Finite A (K.X i) ∧ Module.Projective A (K.X i)) ∧ QuasiIso φ := by
  let e := ComplexShape.embeddingUpIntLE (n : ℤ)
  let C₀ := C.restriction e
  obtain ⟨η⟩ : Nonempty (C₀.extend e ≅ C) := C.nonempty_stupidTrunc_iso e
  have he : ∀ i : ℕ, e.f i = (n : ℤ) - i := fun _ => rfl
  obtain ⟨K₀, φ₀, hK₀, hK₀0, hφ₀⟩ := ChainComplex.exists_finite_projective_quasiIso n C₀
    (fun i hi => C.isZero_of_isStrictlyGE 0 (e.f i) (by rw [he]; lia))
    (fun i => hflat (e.f i)) fun i =>
      have := hfin (e.f i)
      Module.Finite.equiv ((HomologicalComplex.homologyMapIso η (e.f i)).symm ≪≫
        C₀.extendHomologyIso e rfl).toLinearEquiv
  have hXi : ∀ i : ℤ, (∃ k, e.f k = i) ∨ IsZero ((K₀.extend e).X i) := fun i =>
    (em _).imp_right fun h => K₀.isZero_extend_X e i (not_exists.mp h)
  refine ⟨K₀.extend e, HomologicalComplex.extendMap φ₀ e ≫ η.hom, ?_, inferInstance, fun i => ?_,
    ?_⟩
  · rw [isStrictlyGE_iff]
    intro i hi
    obtain ⟨k, rfl⟩ | h := hXi i
    · exact (hK₀0 k (by rw [he] at hi; lia)).of_iso (K₀.extendXIso e rfl)
    · exact h
  · obtain ⟨k, rfl⟩ | h := hXi i
    · have := hK₀ k
      exact ⟨have := this.1; Module.Finite.equiv (K₀.extendXIso e rfl).symm.toLinearEquiv,
        have := this.2; Module.Projective.of_equiv (K₀.extendXIso e rfl).symm.toLinearEquiv⟩
    · have := ModuleCat.subsingleton_of_isZero h
      exact ⟨inferInstance, inferInstance⟩
  · have : QuasiIso (HomologicalComplex.extendMap φ₀ e) :=
      (HomologicalComplex.quasiIso_extendMap_iff φ₀ e).mpr hφ₀
    infer_instance

end CochainComplex
