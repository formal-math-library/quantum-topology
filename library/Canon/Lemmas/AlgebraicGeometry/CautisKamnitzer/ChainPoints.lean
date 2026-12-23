/-
The points of the scheme of chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Model
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The scheme of chains has the chains as its points

A point with values in an algebra and a chain over it correspond when they agree on every chart.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial Scheme TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace CautisKamnitzer

open Chain

variable {N n m : ℕ} {fr : Fin (m + 1) → Chain.Frame N n}
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

theorem specMap_comp_algHom {C : Type} [CommRing C] [Algebra ℂ C] (f : A →ₐ[ℂ] B) (g : B →ₐ[ℂ] C) :
    Spec.map (CommRingCat.ofHom (g.comp f).toRingHom) =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.toRingHom) :=
  (congrArg Spec.map (CommRingCat.ofHom_comp f.toRingHom g.toRingHom)).trans (Spec.map_comp _ _)

/-- A finite family of elements generating the unit ideal out of local choices. -/
theorem exists_finite_cover {R : Type} [CommRing R] {P : R → Prop}
    (h : ∀ q : PrimeSpectrum R, ∃ g ∉ q.asIdeal, P g) :
    ∃ (σ : Type) (_ : Fintype σ) (g : σ → R), Ideal.span (Set.range g) = ⊤ ∧ ∀ j, P (g j) := by
  classical
  choose g hg hP using h
  have hspan : Ideal.span (Set.range g) = ⊤ := by
    by_contra h
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ h
    exact hg ⟨Q, hQ.isPrime⟩ (hle (Ideal.subset_span ⟨⟨Q, hQ.isPrime⟩, rfl⟩))
  obtain ⟨T, hT, hT'⟩ := (Ideal.span_eq_top_iff_finite _).1 hspan
  choose q hq using fun x : {x // x ∈ T} => hT x.2
  exact ⟨{x // x ∈ T}, inferInstance, fun x => g (q x),
    by simpa [hq, Set.range] using hT', fun j => hP (q j)⟩

/-- The points of two charts agree exactly where their chains agree. -/
theorem chartMap_eq_iff (hfr : Function.Surjective fr) {a b : Fin (m + 1)}
    {ψ : ChartRing (fr a) →ₐ[ℂ] A} {ψ' : ChartRing (fr b) →ₐ[ℂ] A} :
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ chartMap fr a =
        Spec.map (CommRingCat.ofHom ψ'.toRingHom) ≫ chartMap fr b ↔
      (universalChain (fr a)).map ψ.toRingHom = (universalChain (fr b)).map ψ'.toRingHom := by
  rw [← cancel_mono (chainSchemeι fr), Category.assoc, Category.assoc, chartMap_ι, chartMap_ι]
  exact ⟨map_universalChain_eq_of_specMap_eq hfr, specMap_chartPlucker_eq_of_map_eq⟩

/-- A morphism into the scheme of chains and a chain correspond if they agree on all charts. -/
def Corresponds (fr : Fin (m + 1) → Chain.Frame N n) (g : Spec (.of A) ⟶ chainScheme fr)
    (L : Chain A N n) : Prop :=
  ∀ (C : Type) [CommRing C] [Algebra ℂ C] (f : A →ₐ[ℂ] C) (a : Fin (m + 1))
    (ψ : ChartRing (fr a) →ₐ[ℂ] C),
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ g =
        Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ chartMap fr a ↔
      L.map f.toRingHom = (universalChain (fr a)).map ψ.toRingHom

theorem Corresponds.map {g : Spec (.of A) ⟶ chainScheme fr} {L : Chain A N n}
    (h : Corresponds fr g L) (f : A →ₐ[ℂ] B) :
    Corresponds fr (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ g) (L.map f.toRingHom) := by
  intro C _ _ e a ψ
  rw [← Category.assoc, ← specMap_comp_algHom, Chain.map_map]
  exact h C (e.comp f) a ψ

/-- Agreement on the members of a cover suffices. -/
theorem corresponds_of_cover (hfr : Function.Surjective fr) {g : Spec (.of A) ⟶ chainScheme fr}
    {L : Chain A N n} {σ : Type} (h : σ → A) (hh : Ideal.span (Set.range h) = ⊤)
    (hloc : ∀ j, ∃ (a : Fin (m + 1)) (ψ : ChartRing (fr a) →ₐ[ℂ] Localization.Away (h j)),
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (h j)))) ≫ g =
          Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ chartMap fr a ∧
        L.map (algebraMap A (Localization.Away (h j))) =
          (universalChain (fr a)).map ψ.toRingHom) :
    Corresponds fr g L := by
  intro C _ _ f a ψ
  have hspan : Ideal.span (Set.range fun j => f (h j)) = ⊤ := by
    rw [show (Set.range fun j => f (h j)) = f '' Set.range h from Set.range_comp f h,
      ← Ideal.map_span, hh, Ideal.map_top]
  let Cj (j : σ) := Localization.Away (f (h j))
  let r (j : σ) : C →ₐ[ℂ] Cj j := IsScalarTower.toAlgHom ℂ C (Cj j)
  let e (j : σ) : Localization.Away (h j) →ₐ[ℂ] Cj j :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (h j)) (f := (r j).comp f)
      (by rintro ⟨_, k, rfl⟩
          rw [AlgHom.comp_apply, map_pow, map_pow]
          exact (IsLocalization.Away.algebraMap_isUnit (S := Cj j) (f (h j))).pow k)
  have hcomm (j : σ) : (e j).comp (IsScalarTower.toAlgHom ℂ A (Localization.Away (h j))) =
      (r j).comp f :=
    AlgHom.ext fun x => IsLocalization.lift_eq _ x
  -- on each member the equations for `f` are those for the given point of a chart
  have hiff (j : σ) :
      (Spec.map (CommRingCat.ofHom (r j).toRingHom) ≫
          Spec.map (CommRingCat.ofHom f.toRingHom) ≫ g =
        Spec.map (CommRingCat.ofHom (r j).toRingHom) ≫
          Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ chartMap fr a) ↔
      (L.map f.toRingHom).map (r j).toRingHom =
        ((universalChain (fr a)).map ψ.toRingHom).map (r j).toRingHom := by
    obtain ⟨b, χ, hg, hL⟩ := hloc j
    have h1 : (L.map f.toRingHom).map (r j).toRingHom =
        (universalChain (fr b)).map ((e j).comp χ).toRingHom := by
      refine (L.map_map _ _).trans ?_
      rw [show (r j).toRingHom.comp f.toRingHom = (e j).toRingHom.comp
        (algebraMap A (Localization.Away (h j))) from congrArg AlgHom.toRingHom (hcomm j).symm,
        ← Chain.map_map, hL, Chain.map_map]
      rfl
    have h2 : Spec.map (CommRingCat.ofHom (r j).toRingHom) ≫
        Spec.map (CommRingCat.ofHom f.toRingHom) ≫ g =
        Spec.map (CommRingCat.ofHom ((e j).comp χ).toRingHom) ≫ chartMap fr b := by
      rw [← Category.assoc, ← specMap_comp_algHom, ← hcomm j, specMap_comp_algHom,
        specMap_comp_algHom, Category.assoc, Category.assoc]
      exact congrArg _ hg
    rw [h1, h2, Chain.map_map, ← Category.assoc, ← specMap_comp_algHom, chartMap_eq_iff hfr]
    rfl
  constructor
  · intro heq
    exact Chain.eq_of_forall_map_eq (fun j => f (h j)) Cj hspan fun j =>
      (hiff j).1 (congrArg _ heq)
  · intro heq
    exact (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of C) (fun j => f (h j))
      hspan).openCover.hom_ext _ _ fun j => (hiff j).2 (congrArg _ heq)

/-- Locally a point lies in a chart. -/
theorem exists_local_chart (hfr : Function.Surjective fr)
    (g : complexAlgebraPoints (chainSchemeStr fr) A) (q : PrimeSpectrum A) :
    ∃ h ∉ q.asIdeal, ∃ (a : Fin (m + 1)) (ψ : ChartRing (fr a) →ₐ[ℂ] Localization.Away h),
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away h))) ≫ g.1 =
        Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ chartMap fr a := by
  obtain ⟨a, ha⟩ := exists_mem_range_chartMap hfr (g.1 q)
  have := isOpenImmersion_chartMap hfr a
  obtain ⟨_, ⟨h, rfl⟩, hq, hle⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show q ∈ (g.1 ⁻¹' Set.range (chartMap fr a) : Set (PrimeSpectrum A)) from ha)
      ((chartMap fr a).isOpenEmbedding.isOpen_range.preimage g.1.continuous)
  refine ⟨h, hq, a, ?_⟩
  let loc := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away h)))
  have hrange : Set.range (loc ≫ g.1) ⊆ Set.range (chartMap fr a) := by
    rintro _ ⟨x, rfl⟩
    refine hle (?_ : loc x ∈ _)
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away h) h).le ⟨x, rfl⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift (chartMap fr a) (loc ≫ g.1) hrange)
  have hφ' : Spec.map φ ≫ chartMap fr a = loc ≫ g.1 := by
    rw [hφ]
    exact IsOpenImmersion.lift_fac _ _ _
  refine ⟨{ φ.hom with commutes' := fun r => ?_ }, hφ'.symm⟩
  have h1 := congrArg (· ≫ chainSchemeStr fr) hφ'
  simp only [Category.assoc, chartMap_over, g.2, loc] at h1
  rw [← Spec.map_comp, ← Spec.map_comp] at h1
  exact (congrArg (fun f : CommRingCat.of ℂ ⟶ _ => f.hom r) (Spec.map_injective h1)).trans
    (IsScalarTower.algebraMap_apply ℂ A (Localization.Away h) r).symm

theorem existsUnique_chain (hfr : Function.Surjective fr)
    (g : complexAlgebraPoints (chainSchemeStr fr) A) : ∃! L : Chain A N n, Corresponds fr g.1 L := by
  obtain ⟨σ, _, h, hh, hloc⟩ := exists_finite_cover (exists_local_chart hfr g)
  choose a ψ hψ using hloc
  obtain ⟨L, hL⟩ := Chain.exists_map_eq h (fun j => Localization.Away (h j)) hh
    (fun j => (universalChain (fr (a j))).map (ψ j).toRingHom)
    (fun j => ⟨_, (isFramedBy_universalChain _).map _⟩) (fun j k C _ _ φ φ' => by
      let := Algebra.compHom C (algebraMap ℂ A)
      have : IsScalarTower ℂ A C := IsScalarTower.of_algebraMap_eq fun _ => rfl
      refine ((universalChain _).map_map _ _).trans (Eq.trans ?_
        ((universalChain _).map_map _ _).symm)
      refine (chartMap_eq_iff hfr (ψ := (φ.restrictScalars ℂ).comp (ψ j))
        (ψ' := (φ'.restrictScalars ℂ).comp (ψ k))).1 ?_
      rw [specMap_comp_algHom, specMap_comp_algHom, Category.assoc, Category.assoc, ← hψ, ← hψ,
        ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 3
      exact RingHom.ext fun x => (φ.commutes x).trans (φ'.commutes x).symm)
  refine ⟨L, corresponds_of_cover hfr h hh fun j => ⟨a j, ψ j, hψ j, hL j⟩, fun L' hL' => ?_⟩
  exact Chain.eq_of_forall_map_eq h (fun j => Localization.Away (h j)) hh fun j =>
    ((hL' _ (IsScalarTower.toAlgHom ℂ A _) (a j) (ψ j)).1 (hψ j)).trans (hL j).symm

theorem existsUnique_point (hfr : Function.Surjective fr) (L : Chain A N n) :
    ∃! g : complexAlgebraPoints (chainSchemeStr fr) A, Corresponds fr g.1 L := by
  obtain ⟨σ, _, h, hh, hs⟩ := L.exists_cover_isFramedBy
  choose s hs using hs
  choose a ha using fun j => hfr (s j)
  choose ψ hψ using fun j => exists_map_universalChain_eq (show
    (L.map (algebraMap A (Localization.Away (h j)))).IsFramedBy (fr (a j)) from ha j ▸ hs j)
  let 𝒰 := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of A) h hh).openCover
  let F (j : σ) : Spec (.of (Localization.Away (h j))) ⟶ chainScheme fr :=
    Spec.map (CommRingCat.ofHom (ψ j).toRingHom) ≫ chartMap fr (a j)
  let gl : Spec (.of A) ⟶ chainScheme fr := 𝒰.glueMorphisms F fun (j k : σ) => by
    change Limits.pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (h j)))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (h k))))) ≫ F j =
      Limits.pullback.snd _ _ ≫ F k
    rw [← cancel_epi (pullbackSpecIso A (Localization.Away (h j)) (Localization.Away (h k))).inv,
      pullbackSpecIso_inv_fst_assoc, pullbackSpecIso_inv_snd_assoc]
    let l : Localization.Away (h j) →ₐ[ℂ] Localization.Away (h j) ⊗[A] Localization.Away (h k) :=
      (Algebra.TensorProduct.includeLeft (R := A) (S := A)).restrictScalars ℂ
    let r : Localization.Away (h k) →ₐ[ℂ] Localization.Away (h j) ⊗[A] Localization.Away (h k) :=
      (Algebra.TensorProduct.includeRight (R := A)).restrictScalars ℂ
    change Spec.map (CommRingCat.ofHom l.toRingHom) ≫ _ =
      Spec.map (CommRingCat.ofHom r.toRingHom) ≫ _
    simp only [F, ← Category.assoc, ← specMap_comp_algHom]
    refine (chartMap_eq_iff hfr).2 ?_
    refine ((universalChain _).map_map (ψ j).toRingHom l.toRingHom).symm.trans (Eq.trans ?_
      ((universalChain _).map_map (ψ k).toRingHom r.toRingHom))
    rw [hψ, hψ, Chain.map_map, Chain.map_map]
    congr 1
    exact RingHom.ext fun x => ((Algebra.TensorProduct.includeLeft (R := A) (S := A)
      (B := Localization.Away (h k))).commutes x).trans
        (
          (Algebra.TensorProduct.includeRight (R := A)
            (A := Localization.Away (h j))).commutes x).symm
  have hgl (j : σ) : Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (h j)))) ≫ gl =
      Spec.map (CommRingCat.ofHom (ψ j).toRingHom) ≫ chartMap fr (a j) :=
    𝒰.ι_glueMorphisms _ _ j
  have hover : gl ≫ chainSchemeStr fr = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
    refine 𝒰.hom_ext _ _ fun (j : σ) => ?_
    change Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (h j)))) ≫ gl ≫ _ =
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (h j)))) ≫ _
    rw [← Category.assoc, hgl, Category.assoc, chartMap_over, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x => ((ψ j).commutes x).trans
      (IsScalarTower.algebraMap_apply ℂ A (Localization.Away (h j)) x))
  refine ⟨⟨gl, hover⟩, corresponds_of_cover hfr h hh fun j => ⟨a j, ψ j, hgl j, (hψ j).symm⟩,
    fun g hg => Subtype.ext (𝒰.hom_ext _ _ fun j => ?_)⟩
  exact ((hg _ (IsScalarTower.toAlgHom ℂ A _) (a j) (ψ j)).2 (hψ j).symm).trans (hgl j).symm

/-- The scheme of chains has a points model in which points and chains correspond on all
charts. -/
theorem exists_pointsModel_chainScheme (hfr : Function.Surjective fr) :
    ∃ P : PointsModel N n (chainSchemeStr fr), ∀ (A : Type) [CommRing A] [Algebra ℂ A]
      (g : complexAlgebraPoints (chainSchemeStr fr) A),
        Corresponds fr g.1 (P.pointsEquiv A g) := by
  choose T hT hTu using fun (A : Type) (_ : CommRing A) (_ : Algebra ℂ A)
    (g : complexAlgebraPoints (chainSchemeStr fr) A) => existsUnique_chain hfr g
  refine ⟨{
    pointsEquiv := fun A _ _ => Equiv.ofBijective (T A _ _) ⟨fun g g' e => ?_, fun L => ?_⟩
    natural := fun A B _ _ _ _ f g g' e => ?_ }, fun A _ _ g => hT A _ _ g⟩
  · exact (existsUnique_point hfr (T A _ _ g)).unique (hT A _ _ g) (e ▸ hT A _ _ g')
  · obtain ⟨g, hg, -⟩ := existsUnique_point hfr L
    exact ⟨g, (hTu A _ _ g L hg).symm⟩
  · refine Chain.isBaseChange_iff.2 ?_
    exact (hTu B _ _ g' _ (e ▸ (hT A _ _ g).map f)).symm

/-- The chains are the points of the scheme of chains. -/
theorem nonempty_pointsModel_chainScheme (hfr : Function.Surjective fr) :
    Nonempty (PointsModel N n (chainSchemeStr fr)) :=
  let ⟨P, _⟩ := exists_pointsModel_chainScheme hfr
  ⟨P⟩

end CautisKamnitzer
