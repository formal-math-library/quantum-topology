import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Coconnectivity is tested at the generic points of irreducible closed subsets

An object of the derived category of a Noetherian ring lies in degrees at least `n` when, for
every prime `p` and every `i < n`, every map `R ⧸ p ⟶ M⟦i⟧` vanishes after localising at `p`,
that is, is killed by an element outside `p`.  This is the pointwise criterion used to bound the
coarse Langlands functor on the left.
-/

open CategoryTheory Limits Pretriangulated DerivedCategory

universe w u

namespace DerivedGeometry.CoconnectiveAtPrimes

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The cyclic module of an ideal, in degree `0` of the derived category. -/
noncomputable abbrev cyclic (I : Ideal R) : DerivedCategory (ModuleCat.{u} R) :=
  (singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R (R ⧸ I))

/-- An object receiving no non-zero map from `R` in degree `0` has no homology in degree `0`. -/
lemma isZero_homology_of_hom_eq_zero (X : DerivedCategory (ModuleCat.{u} R))
    (hX : ∀ f : (singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R) ⟶ X, f = 0) :
    IsZero ((homologyFunctor (ModuleCat.{u} R) 0).obj X) := by
  let K := Q.objPreimage X
  let e : Q.obj K ≅ X := Q.objObjPreimageIso X
  refine IsZero.of_iso ?_ ((homologyFunctor _ 0).mapIso e.symm ≪≫
    (homologyFunctorFactors _ 0).app K)
  change IsZero (K.homology 0)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    K.exactAt_iff' (-1) 0 1 (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  intro x hx
  let S : CochainComplex (ModuleCat.{u} R) ℤ :=
    (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj (ModuleCat.of R R)
  let φ : S ⟶ K := HomologicalComplex.mkHomFromSingle
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)) fun k hk => by
      obtain rfl : (0 : ℤ) + 1 = k := hk
      ext
      change K.d 0 1 ((1 : R) • x) = 0
      rw [one_smul]
      exact hx
  have hQ : Q.map φ = 0 := by
    have h' : Q.map φ ≫ e.hom = 0 := hX (Q.map φ ≫ e.hom)
    exact (cancel_mono e.hom).1 (h'.trans zero_comp.symm)
  have hproj : ∀ m, Projective (S.X m) := fun m => by
    by_cases hm : m = 0
    · subst hm
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf _ 0 _).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hm).projective
  have : S.IsStrictlyLE 0 := inferInstanceAs
    (((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)).IsStrictlyLE 0)
  have : S.IsKProjective := CochainComplex.isKProjective_of_projective S 0
  have h₀ : (HomotopyCategory.quotient _ _).map φ = 0 := by
    apply (CochainComplex.IsKProjective.Qh_map_bijective S _).injective
    rw [Functor.map_zero]
    have := (quotientCompQhIso (ModuleCat.{u} R)).hom.naturality φ
    rw [hQ, comp_zero] at this
    exact (cancel_mono ((quotientCompQhIso (ModuleCat.{u} R)).hom.app K)).1
      (this.trans zero_comp.symm)
  let H : Homotopy φ 0 := HomotopyCategory.homotopyOfEq _ _ (by rw [h₀, Functor.map_zero])
  have h := H.comm 0
  rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel 0 1 by simp),
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
    (HomologicalComplex.isZero_single_obj_X _ _ _ _ (one_ne_zero)).eq_of_tgt (S.d 0 1) 0] at h
  rw [zero_comp, zero_add, HomologicalComplex.zero_f, add_zero,
    HomologicalComplex.mkHomFromSingle_f, ← Iso.eq_inv_comp] at h
  refine ⟨((HomologicalComplex.singleObjXSelf _ (0 : ℤ) _).inv ≫ H.hom 0 (-1)) (1 : R), ?_⟩
  have := ConcreteCategory.congr_hom h (1 : R)
  refine Eq.trans ?_ (one_smul R x)
  exact this.symm

/-- A distinguished triangle of short exact type passes vanishing of maps on to its middle. -/
lemma hom_eq_zero_of_shortExact {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    {X : DerivedCategory (ModuleCat.{u} R)}
    (h₁ : ∀ f : (singleFunctor _ 0).obj S.X₁ ⟶ X, f = 0)
    (h₃ : ∀ f : (singleFunctor _ 0).obj S.X₃ ⟶ X, f = 0)
    (f : (singleFunctor _ 0).obj S.X₂ ⟶ X) : f = 0 := by
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hS.singleTriangle_distinguished f (h₁ _)
  exact hg.trans ((congrArg (_ ≫ ·) (h₃ g)).trans comp_zero)

/-- The sequence `R ⧸ (I : a) ⟶ R ⧸ I ⟶ R ⧸ (I + a)`, multiplication by `a` first. -/
noncomputable def mulSequence (I : Ideal R) (a : R) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk
    (ModuleCat.ofHom ((Submodule.comap (LinearMap.mulLeft R a) I).mapQ I
      (LinearMap.mulLeft R a) le_rfl))
    (ModuleCat.ofHom (Submodule.mapQ I (I ⊔ Ideal.span {a}) LinearMap.id le_sup_left)) (by
      refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
      change Submodule.Quotient.mk (a * x) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a)))

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- The multiplication sequence is short exact. -/
lemma mulSequence_shortExact (I : Ideal R) (a : R) : (mulSequence I a).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I x
    change Submodule.Quotient.mk x = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    refine ⟨Submodule.Quotient.mk b, ?_⟩
    change Submodule.Quotient.mk (a * b) = Submodule.Quotient.mk (y + b * a)
    rw [Submodule.Quotient.eq, show a * b - (y + b * a) = -y by ring]
    exact neg_mem hy
  mono_f := by
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.Quotient.mk_eq_zero I).1 hx)
  epi_g := by
    rw [ModuleCat.epi_iff_surjective]
    intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨Submodule.Quotient.mk x, rfl⟩

variable [IsNoetherianRing R]

/-- If at every prime `p` every map from `R ⧸ p` to `X` is killed by an element outside `p`, then
no cyclic module maps non-trivially to `X`. -/
lemma cyclic_hom_eq_zero {X : DerivedCategory (ModuleCat.{u} R)}
    (hX : ∀ p : Ideal R, p.IsPrime → ∀ f : cyclic p ⟶ X, ∃ s ∉ p, s • f = 0)
    (I : Ideal R) (f : cyclic I ⟶ X) : f = 0 := by
  suffices h : ∀ I : Ideal R, ∀ f : cyclic I ⟶ X, f = 0 from h I f
  intro I
  induction I using WellFoundedGT.induction with
  | _ I ih =>
    intro f
    by_cases hI : I = ⊤
    · subst hI
      have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.2 rfl
      exact ((singleFunctor _ 0).map_isZero (ModuleCat.isZero_of_subsingleton _)).eq_of_src _ _
    by_cases hp : I.IsPrime
    · obtain ⟨s, hs, hsf⟩ := hX I hp f
      have hcolon : Submodule.comap (LinearMap.mulLeft R s) I = I := by
        ext x
        change s * x ∈ I ↔ x ∈ I
        exact ⟨fun h => (hp.mem_or_mem h).resolve_left hs, fun h => I.mul_mem_left s h⟩
      let m : cyclic I ⟶ cyclic I := (singleFunctor _ 0).map (s • 𝟙 (ModuleCat.of R (R ⧸ I)))
      have hm : m ≫ f = 0 := by
        rw [show m = s • 𝟙 _ from
          ((singleFunctor (ModuleCat.{u} R) 0).map_smul _ _).trans
            (congrArg (s • ·) ((singleFunctor (ModuleCat.{u} R) 0).map_id _)),
          Linear.smul_comp, Category.id_comp, hsf]
      let S := mulSequence I s
      let c' : S.X₁ ⟶ ModuleCat.of R (R ⧸ I) := ModuleCat.ofHom
        (Submodule.mapQ _ I LinearMap.id (le_of_eq hcolon))
      have hc : S.f = c' ≫ (s • 𝟙 (ModuleCat.of R (R ⧸ I))) := by
        refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
        rfl
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _
        (mulSequence_shortExact I s).singleTriangle_distinguished f (by
          change (singleFunctor _ 0).map S.f ≫ f = 0
          refine (congrArg (fun φ => (singleFunctor _ 0).map φ ≫ f) hc).trans ?_
          refine (congrArg (· ≫ f) ((singleFunctor _ 0).map_comp c' _)).trans ?_
          exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hm).trans comp_zero))
      have hlt : I < I ⊔ Ideal.span {s} :=
        lt_of_le_of_ne le_sup_left fun h => hs (h ▸ Ideal.mem_sup_right
          (Ideal.mem_span_singleton_self s))
      exact hg.trans ((congrArg (_ ≫ ·) (ih _ hlt g)).trans comp_zero)
    · obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∉ I, ∃ b ∉ I, a * b ∈ I := by
        rw [Ideal.isPrime_iff] at hp
        push Not at hp
        obtain ⟨a, b, hab, ha, hb⟩ := hp hI
        exact ⟨a, ha, b, hb, hab⟩
      refine hom_eq_zero_of_shortExact (mulSequence_shortExact I a) (ih _ ?_) (ih _ ?_) f
      · refine lt_of_le_of_ne (fun x hx => I.mul_mem_left a hx) fun h => hb ?_
        rw [h]
        exact hab
      · exact lt_of_le_of_ne le_sup_left fun h => ha (h ▸ Ideal.mem_sup_right
          (Ideal.mem_span_singleton_self a))

/-- An object of the derived category of a Noetherian ring is in degrees at least `n` if for
every prime `p` and every `i < n` each map `R ⧸ p ⟶ M⟦i⟧` is killed by an element outside `p`. -/
theorem isGE_of_forall_prime (M : DerivedCategory (ModuleCat.{u} R)) (n : ℤ)
    (hM : ∀ p : Ideal R, p.IsPrime → ∀ i < n, ∀ f : cyclic p ⟶ M⟦i⟧, ∃ s ∉ p, s • f = 0) :
    M.IsGE n := by
  rw [isGE_iff]
  intro i hi
  have h := isZero_homology_of_hom_eq_zero (M⟦i⟧) fun f => by
    let e : ModuleCat.of R R ≅ ModuleCat.of R (R ⧸ (⊥ : Ideal R)) :=
      (Submodule.quotEquivOfEqBot (⊥ : Ideal R) rfl).symm.toModuleIso
    rw [← cancel_epi ((singleFunctor (ModuleCat.{u} R) 0).map e.inv), comp_zero]
    exact cyclic_hom_eq_zero (fun p hp => hM p hp i hi) ⊥ _
  exact h.of_iso ((((homologyFunctor _ 0).shiftIso i 0 i (add_zero i)).app M).symm)

end DerivedGeometry.CoconnectiveAtPrimes
