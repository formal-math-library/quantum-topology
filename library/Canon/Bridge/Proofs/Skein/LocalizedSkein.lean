/-
The finiteness of the localized skein module of a knot in the two parts of the library.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Bridge.Proofs.Skein.InverseTriple
import Canon.Bridge.Proofs.Skein.InverseUnion
import Canon.Bridge.Proofs.Skein.LocalizedAlgebra
import Canon.Bridge.Proofs.Skein.MeridianExtension
import Canon.Bridge.Proofs.Skein.ModuleHom
import Canon.Bridge.Proofs.Skein.SkeinEquiv
import Canon.Bridge.Proofs.Skein.Triple
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.MeridianOperator.Existence
import Canon.Lemmas.Skein.MeridianOperator.Orientation
import Canon.Lemmas.Virtual.ThickenedBoundary
import Canon.Skein.LocalizedSkein

/-!
# Finite localized skein modules in the two parts of the library

An orientation preserving diffeomorphism `g` of the sphere that carries a knot `K` onto a knot
`K'` of the other part of the library carries the skein module of the complement of `K` to that of the
complement of `K'`, both oriented as parts of the sphere, and thickening identifies the skein
modules of the two parts of the library there.  The operator that adds a meridian to `K` corresponds to the
one that adds a meridian to `K'`, so the localized skein modules are finitely generated together.

## Main results

* `Skein.OtherBridge.exists_meridianOperators`: the two operators, intertwined.
* `Skein.OtherBridge.hasFiniteLocalizedSkeinModule_iff_module_finite`
* `Skein.OtherBridge.exists_complementSkeinEquiv`
* `Skein.OtherBridge.hasFiniteLocalizedSkeinModule_iff_of_isotopicB`
-/

open Set Function Metric
open scoped Manifold ContDiff
open LaurentPolynomial

noncomputable section

namespace Skein.OtherBridge

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {K' : Canon.Knot}

/-- A diffeomorphism of the sphere that carries a knot onto another restricts to the
complements. -/
theorem exists_complementDiffeo (g : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hg : g '' K.carrier = K'.1.sphereImage) :
    ∃ φ : K.complement ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ K'.sphereComplement, ∀ x, (φ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = g x := by
  have h1 : ∀ x : K.complement, g (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ K'.sphereComplement := fun x hx => by
    obtain ⟨y, hy, e⟩ := hg.ge (show g (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ K'.1.sphereImage from hx)
    exact x.2 (g.injective e ▸ hy)
  have h2 : ∀ y : K'.sphereComplement, g.symm (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ K.complement := fun y hy =>
    y.2 (hg ▸ ⟨_, hy, g.apply_symm_apply _⟩)
  exact ⟨{ toFun := fun x => ⟨g x, h1 x⟩
           invFun := fun y => ⟨g.symm y, h2 y⟩
           left_inv := fun x => Subtype.ext (g.symm_apply_apply _)
           right_inv := fun y => Subtype.ext (g.apply_symm_apply _)
           contMDiff_toFun := by
             rw [← ContMDiff.subtypeVal_comp_iff]
             exact g.contMDiff.comp contMDiff_subtype_val
           contMDiff_invFun := by
             rw [← ContMDiff.subtypeVal_comp_iff]
             exact g.symm.contMDiff.comp contMDiff_subtype_val },
    fun x => rfl⟩

/-- Automorphisms whose determinants have the same sign act alike on orientations. -/
private theorem map_eq_map_of_det {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (q : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (e e' : E ≃ₗ[ℝ] E)
    (h : 0 < LinearMap.det (e : E →ₗ[ℝ] E) * LinearMap.det (e' : E →ₗ[ℝ] E)) :
    _root_.Orientation.map (Fin (Module.finrank ℝ E)) e q =
      _root_.Orientation.map (Fin (Module.finrank ℝ E)) e' q := by
  have hc : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ E := Fintype.card_fin _
  rcases mul_pos_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
  · exact ((_root_.Orientation.map_eq_iff_det_pos q e hc).2 a).trans
      ((_root_.Orientation.map_eq_iff_det_pos q e' hc).2 b).symm
  · exact ((_root_.Orientation.map_eq_neg_iff_det_neg q e hc).2 a).trans
      ((_root_.Orientation.map_eq_neg_iff_det_neg q e' hc).2 b).symm

/-- Orientations are carried along a composition in two steps. -/
private theorem map_trans_orientation {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E))) (e e' : E ≃ₗ[ℝ] E) :
    _root_.Orientation.map (Fin (Module.finrank ℝ E)) (e.trans e') q =
      _root_.Orientation.map (Fin (Module.finrank ℝ E)) e'
        (_root_.Orientation.map (Fin (Module.finrank ℝ E)) e q) := by
  induction q using Module.Ray.ind
  rfl

/-- A jointly `C¹` family of maps whose differentials at a fixed point are all bijective preserves
orientation there for every value of the parameter as soon as it does so for one value. -/
private theorem preservesAt_of_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {o : Manifold.Orientation I M} {f : ℝ → M → M} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o (f t₀) x₀) (t : ℝ) : o.PreservesAt o (f t) x₀ := by
  let p : M → _root_.Orientation ℝ E (Fin (Module.finrank ℝ E)) := fun x => o.toFun x
  let A : ℝ → E →L[ℝ] E := fun t => mfderiv I I (f t) x₀
  have hex : ∀ t, ∃ D : E ≃ₗ[ℝ] E, ∀ v, D v = A t v := fun t =>
    ⟨LinearEquiv.ofBijective (A t : E →ₗ[ℝ] E) (hbij t), fun _ => rfl⟩
  choose D hD using hex
  have hr : ∀ (h : Module.finrank ℝ E = Module.finrank ℝ E)
      (q : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E))),
      _root_.Orientation.reindex ℝ E (finCongr h) q = q := fun h q => by
    simp only [finCongr_refl, _root_.Orientation.reindex_refl, Equiv.refl_apply]
  have hpres : ∀ t, o.PreservesAt o (f t) x₀ ↔
      _root_.Orientation.map (Fin (Module.finrank ℝ E)) (D t) (p x₀) = p (f t x₀) := by
    intro t
    have hk : o.PreservesAt o (f t) x₀ ↔ ∃ e : E ≃ₗ[ℝ] E, (∀ v, e v = A t v) ∧
        _root_.Orientation.reindex ℝ E (finCongr e.finrank_eq)
          (_root_.Orientation.map (Fin (Module.finrank ℝ E)) e (p x₀)) = p (f t x₀) := Iff.rfl
    refine hk.trans ⟨?_, fun h => ⟨D t, hD t, (hr _ _).trans h⟩⟩
    rintro ⟨e, he, h⟩
    have he' : e = D t := LinearEquiv.ext fun v => (he v).trans (hD t v).symm
    rw [← he']
    exact (hr _ _).symm.trans h
  have hloc : ∀ s, ∀ᶠ t in nhds s, (o.PreservesAt o (f t) x₀ ↔ o.PreservesAt o (f s) x₀) := by
    intro s
    let L : ℝ → E →L[ℝ] E := inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I (f t) x₀) s
    have hL : ContinuousAt L s :=
      (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) (hf s) contMDiffAt_const
        le_rfl).continuousAt
    have hc : ContinuousAt (fun t : ℝ => f t x₀) s := by
      have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) s := by fun_prop
      exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
        (hf s).continuousAt h1
    have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
    have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
    have h5 : ∀ᶠ t in nhds s, f t x₀ ∈ (chartAt H (f s x₀)).source :=
      hc.eventually ((chartAt H (f s x₀)).open_source.mem_nhds (mem_chart_source H (f s x₀)))
    have h7 := hc.eventually (o.locally_const (f s x₀))
    have hev : ∀ᶠ t in nhds s, ∃ e : E ≃ₗ[ℝ] E, (∀ v, e v = L t v) ∧
        (o.PreservesAt o (f t) x₀ ↔
          _root_.Orientation.map (Fin (Module.finrank ℝ E)) e (p x₀) = p (f s x₀)) := by
      filter_upwards [h5, h7] with t ht5 ht7
      obtain ⟨B, hB, hBo⟩ := ht7
      have hBo' : _root_.Orientation.map (Fin (Module.finrank ℝ E)) B (p (f t x₀)) =
          p (f s x₀) := hBo
      refine ⟨(D t).trans B, fun v => ?_, (hpres t).trans ⟨fun h => ?_, fun h => ?_⟩⟩
      · have key := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => x₀)
          (fun t => f t x₀) (fun t => mfderiv I I (f t) x₀) (x₀ := s) (x := t) hx₀ ht5
        have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
        have h9 : L t v = tangentCoordChange I (f t x₀) (f s x₀) (f t x₀)
            (mfderiv I I (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
          congrArg (fun L : E →L[ℝ] E => L v) key
        have h10 : tangentCoordChange I (f t x₀) (f s x₀) (f t x₀)
            (mfderiv I I (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) =
            tangentCoordChange I (f t x₀) (f s x₀) (f t x₀) (mfderiv I I (f t) x₀ v) :=
          congrArg (fun u => tangentCoordChange I (f t x₀) (f s x₀) (f t x₀)
            (mfderiv I I (f t) x₀ u)) h8
        exact (congrArg (fun u => B u) (hD t v)).trans
          ((hB (mfderiv I I (f t) x₀ v)).trans (h10.symm.trans h9.symm))
      · exact (map_trans_orientation (p x₀) (D t) B).trans
          ((congrArg (fun q : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E)) =>
            _root_.Orientation.map (Fin (Module.finrank ℝ E)) B q) h).trans hBo')
      · refine (_root_.Orientation.map (Fin (Module.finrank ℝ E)) B).injective ?_
        exact (map_trans_orientation (p x₀) (D t) B).symm.trans (h.trans hBo'.symm)
    obtain ⟨e₀, he₀, hP₀⟩ := hev.self_of_nhds
    have h₂ : (e₀ : E →ₗ[ℝ] E) = (L s : E →ₗ[ℝ] E) := LinearMap.ext he₀
    have hne : (L s).det ≠ 0 := by
      have h3 := (LinearEquiv.isUnit_det' e₀).ne_zero
      rw [h₂] at h3
      exact h3
    have hcd : ContinuousAt (fun t => (L t).det) s :=
      ContinuousAt.comp (g := fun A : E →L[ℝ] E => A.det) (f := L)
        ContinuousLinearMap.continuous_det.continuousAt hL
    have hcm : ContinuousAt (fun t => (L t).det * (L s).det) s := hcd.mul continuousAt_const
    have hdet : ∀ᶠ t in nhds s, 0 < (L t).det * (L s).det :=
      hcm.preimage_mem_nhds (Ioi_mem_nhds (mul_self_pos.2 hne))
    filter_upwards [hev, hdet] with t ht hd
    obtain ⟨e, he, hP⟩ := ht
    have h₁ : (e : E →ₗ[ℝ] E) = (L t : E →ₗ[ℝ] E) := LinearMap.ext he
    have hd' : 0 < LinearMap.det (e : E →ₗ[ℝ] E) * LinearMap.det (e₀ : E →ₗ[ℝ] E) := by
      rw [h₁, h₂]
      exact hd
    have hm := map_eq_map_of_det (p x₀) e e₀ hd'
    exact hP.trans (Iff.trans ⟨fun h => hm.symm.trans h, fun h => hm.trans h⟩ hP₀.symm)
  have hopen : IsOpen {t | o.PreservesAt o (f t) x₀} := isOpen_iff_mem_nhds.2 fun s hs => by
    filter_upwards [hloc s] with t h using h.2 hs
  have hclosed : IsClosed {t | o.PreservesAt o (f t) x₀} :=
    isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun s hs => by
      filter_upwards [hloc s] with t h using fun ht => hs (h.1 ht))
  exact eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨t₀, h₀⟩) t

/-- A diffeomorphism of the sphere isotopic to the identity preserves its orientation. -/
theorem preserves_sphereOrientation_of_family (ψ : ℝ → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => ψ p.1 p.2)
    (h0 : ψ 0 = Diffeomorph.refl (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) (t : ℝ) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (ψ t) := fun x => by
  refine preservesAt_of_family (f := fun s => ψ s) (t₀ := 0)
    (fun s => (hψ.of_le (by simp)).contMDiffAt)
    (fun s => ((ψ s).mfderivToContinuousLinearEquiv (by simp) x).bijective) ?_ t
  rw [h0]
  exact Manifold.Orientation.preserves_diffeomorph_refl _ x

/-- Thickening identifies the skein modules of the complement of a knot in the two parts of the library,
the complement oriented as a part of the sphere. -/
theorem exists_complementSkeinEquiv (K' : Canon.Knot) {R : Type*} [CommRing R] (A : Rˣ) :
    ∃ Φ : Canon.SkeinModule K'.complementOrientation R A ≃ₗ[R]
        SkeinModule ((Manifold.sphereOrientation 3).restrictOpens K'.sphereComplement) R A,
      ∀ L U, linkClass L = Quotient.mk (FramedLink.isotopySetoid (𝓡 3) K'.sphereComplement) U →
        Φ (Canon.SkeinModule.mk _ R A L) = SkeinModule.mk _ R A U := by
  have ho : ((Manifold.sphereOrientation 3).restrictOpens K'.sphereComplement).toOther =
      K'.complementOrientation := by
    rw [Manifold.Orientation.toOther_restrictOpens, Manifold.toOther_sphereOrientation]
    rfl
  generalize K'.complementOrientation = p at ho ⊢
  subst ho
  have hint : ∀ L : Canon.FramedLink (𝓡 3) K'.sphereComplement, IsInterior L :=
    isInterior_of_boundarylessManifold
  exact exists_skeinModuleEquiv _ finrank_euclideanSpace_fin R A
    (fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL (hint LA) (hint LB) h)
    (fun P P₀ P₁ h => exists_isKauffmanTriple_of_isSkeinTriple _ h) fun P P' h =>
      let ⟨L, L', h₁, h₂, h₃, _⟩ := exists_isTrivialCircleExtension h
      ⟨L, L', h₁, h₂, h₃⟩

/-- An equivalence that intertwines two operators transfers finite generation after
localization. -/
theorem isLocalizedFinite_of_equiv {N N' : Type*} [AddCommGroup N] [Module ℂ[T;T⁻¹] N]
    [AddCommGroup N'] [Module ℂ[T;T⁻¹] N'] {X : Module.End ℂ[T;T⁻¹] N}
    {Y : Module.End ℂ[T;T⁻¹] N'} (Ψ : N ≃ₗ[ℂ[T;T⁻¹]] N') (hΨ : ∀ z, Ψ (X z) = Y (Ψ z))
    (h : IsLocalizedFinite (Module.AEval' X)) : IsLocalizedFinite (Module.AEval' Y) := by
  let _ : Algebra (Polynomial ℂ[T;T⁻¹]) LocalCoefficientRing := meridianHom.toAlgebra
  let e : Module.AEval' X →ₗ[Polynomial ℂ[T;T⁻¹]] Module.AEval' Y :=
    { toFun := fun z => Module.AEval'.of Y (Ψ ((Module.AEval'.of X).symm z))
      map_add' := fun z w => by rw [map_add, map_add, map_add]
      map_smul' := fun q z => by
        rw [RingHom.id_apply]
        refine (congrArg (Module.AEval'.of Y) ?_).trans (Module.AEval.of_aeval_smul Y q _)
        refine (congrArg Ψ (Module.AEval.of_symm_smul X q z)).trans ?_
        have h1 := Ψ.toLinearMap.map_aeval_apply_of_semiconj hΨ q ((Module.AEval'.of X).symm z)
        rw [Polynomial.map_id] at h1
        exact h1 }
  have he : Surjective e := fun w =>
    ⟨Module.AEval'.of X (Ψ.symm ((Module.AEval'.of Y).symm w)), by simp [e]⟩
  have : Module.Finite LocalCoefficientRing
      (TensorProduct (Polynomial ℂ[T;T⁻¹]) LocalCoefficientRing (Module.AEval' X)) := h
  exact Module.Finite.of_surjective (e.baseChange LocalCoefficientRing)
    (LinearMap.lTensor_surjective LocalCoefficientRing he)

/-- The restriction of an orientation preserving diffeomorphism of the sphere to the complements
preserves the orientations of the complements as parts of the sphere. -/
theorem preserves_complementDiffeo (g : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hgo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (φ : K.complement ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ K'.sphereComplement) (hφ : ∀ x, (φ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = g x) :
    ((Manifold.sphereOrientation 3).restrictOpens K.complement).Preserves
      ((Manifold.sphereOrientation 3).restrictOpens K'.sphereComplement) φ := by
  have hφ1 : ContMDiff (𝓡 3) (𝓡 3) 1 φ := φ.contMDiff.of_le (by simp)
  have hφ' : ∀ x, Bijective (mfderiv (𝓡 3) (𝓡 3) φ x) := fun x =>
    (φ.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have h1 := Manifold.Orientation.preserves_comap
    ((Manifold.sphereOrientation 3).restrictOpens K'.sphereComplement) φ hφ1 hφ'
  have h2 := ((Manifold.sphereOrientation 3).restrictOpens_preserves K'.sphereComplement).comp
    h1 ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
    (φ.contMDiff.mdifferentiable (by simp))
  have h3 := hgo.comp ((Manifold.sphereOrientation 3).restrictOpens_preserves K.complement)
    (g.contMDiff.mdifferentiable (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
  rw [show (Subtype.val ∘ φ : K.complement → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = g ∘ Subtype.val from funext hφ] at h2
  rw [show (Manifold.sphereOrientation 3).restrictOpens K.complement = _ from h3.eq_left h2]
  exact h1

/-- **The operators that add a meridian correspond.**  A diffeomorphism of the sphere that
preserves orientation and carries `K` onto `K'` gives an isomorphism of skein modules of the two
parts of the library that intertwines the operators adding a meridian to `K` and to `K'`. -/
theorem exists_meridianOperators (g : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hgo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hg : g '' K.carrier = K'.1.sphereImage) {R : Type*} [CommRing R] (A : Rˣ) :
    ∃ (μ : Module.End R (SkeinModule ((Manifold.sphereOrientation 3).restrictOpens K.complement)
          R A))
      (X : Module.End R (Canon.SkeinModule K'.complementOrientation R A))
      (Ψ : Canon.SkeinModule K'.complementOrientation R A ≃ₗ[R]
        SkeinModule ((Manifold.sphereOrientation 3).restrictOpens K.complement) R A),
      IsMeridianOperator K ((Manifold.sphereOrientation 3).restrictOpens K.complement) A μ ∧
      (∀ L U, K'.IsMeridianExtension L U →
        X (Canon.SkeinModule.mk _ R A L) = Canon.SkeinModule.mk _ R A U) ∧
      ∀ z, Ψ (X z) = μ (Ψ z) := by
  obtain ⟨φ, hφ⟩ := exists_complementDiffeo g hg
  set o := (Manifold.sphereOrientation 3).restrictOpens K.complement
  set o' := (Manifold.sphereOrientation 3).restrictOpens K'.sphereComplement
  have ho : o.Preserves o' φ := preserves_complementDiffeo g hgo φ hφ
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Canon.SkeinModule K'.complementOrientation R A ≃ₗ[R] SkeinModule o' R A,
      ∀ L U, linkClass L = Quotient.mk (FramedLink.isotopySetoid (𝓡 3) K'.sphereComplement) U →
        Φ (Canon.SkeinModule.mk _ R A L) = SkeinModule.mk o' R A U :=
    exists_complementSkeinEquiv K' A
  obtain ⟨μ, hμ⟩ := exists_isMeridianOperator K o A
  obtain ⟨X, hX⟩ := Canon.Knot.exists_meridianAction K' A
  let P : SkeinModule o R A ≃ₗ[R] SkeinModule o' R A := SkeinModule.mapEquiv φ ho
  have hval : ∀ S : Set K'.sphereComplement,
      Subtype.val '' (φ.symm '' S) = g.symm '' (Subtype.val '' S) := fun S => by
    simp only [image_image]
    refine image_congr fun y _ => ?_
    conv_rhs => rw [← φ.apply_symm_apply y, hφ, g.symm_apply_apply]
  have hΨ : ∀ (L : Canon.FramedLink (𝓡 3) K'.sphereComplement) U,
      linkClass L = Quotient.mk (FramedLink.isotopySetoid (𝓡 3) K'.sphereComplement) U →
      (Φ.trans P.symm) (Canon.SkeinModule.mk _ R A L) = SkeinModule.mk o R A (U.map φ.symm) := by
    intro L U h
    rw [LinearEquiv.trans_apply, hΦ L U h, LinearEquiv.symm_apply_eq]
    refine (SkeinModule.map_mk_of_coe_eq φ.contMDiff φ.injective ho ?_).symm
    rw [FramedLink.coe_map φ.symm.contMDiff φ.symm.injective ho.diffeomorph_symm, image_image]
    simp
  refine ⟨μ, X, Φ.trans P.symm, hμ, hX, fun z => ?_⟩
  induction z using Canon.SkeinModule.induction_on with
  | h0 => simp only [map_zero]
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | hmk r L =>
    obtain ⟨U, T, δ, L₁, L₂, hext, hδ, hδπ, hL₁, hL₂, hdis, himg⟩ :=
      exists_meridianExtension_linkClass g hg L
    have hcoe : ∀ V : FramedLink (𝓡 3) K'.sphereComplement,
        Subtype.val '' ((V.map φ.symm : FramedLink (𝓡 3) K.complement) : Set K.complement) =
          g.symm '' (Subtype.val '' (V : Set K'.sphereComplement)) := fun V => by
      rw [FramedLink.coe_map φ.symm.contMDiff φ.symm.injective ho.diffeomorph_symm, hval]
    simp only [map_smul, hX L U hext, hΨ L L₁ hL₁, hΨ U L₂ hL₂]
    refine congrArg (r • ·) (hμ T δ _ _ hδ hδπ ?_ ?_).symm
    · rwa [hcoe]
    · rw [hcoe, hcoe, himg]

/-- **Finite localized skein modules in the two parts of the library.**  If an orientation preserving
diffeomorphism of the sphere carries `K` onto `K'`, the localized skein module of `K` is finitely
generated if and only if that of `K'` is. -/
theorem hasFiniteLocalizedSkeinModule_iff_module_finite (g : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hgo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hg : g '' K.carrier = K'.1.sphereImage) :
    HasFiniteLocalizedSkeinModule K ↔
      Module.Finite Canon.LocalizedMeridianRing K'.LocalizedSkeinModule := by
  obtain ⟨μ, X, Ψ, hμ, hX, hΨ⟩ := exists_meridianOperators g hgo hg (isUnit_T (R := ℂ) 1).unit
  have hΨ' : ∀ z, Ψ.symm (μ z) = X (Ψ.symm z) := fun z => by
    rw [LinearEquiv.symm_apply_eq, hΨ, Ψ.apply_symm_apply]
  rw [module_finite_localizedSkeinModule_iff X hX]
  rw [HasFiniteLocalizedSkeinModule, ← isMeridianOperator_iff.1 hμ]
  exact ⟨isLocalizedFinite_of_equiv Ψ.symm hΨ', isLocalizedFinite_of_equiv Ψ hΨ⟩

/-- **Finite localized skein modules of a knot of the sphere and of a knot of space.**  If a knot
of the sphere is isotopic to the image of a knot of space, its localized skein module is finitely
generated if and only if that of the knot in period one is. -/
theorem hasFiniteLocalizedSkeinModule_iff_of_isotopicB
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : K.IsotopicB K₀.toSphere) :
    HasFiniteLocalizedSkeinModule K ↔
      Module.Finite Canon.LocalizedMeridianRing K₀.toPeriodOneKnot.LocalizedSkeinModule := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h.exists_diffeomorph_family_sphere
  refine hasFiniteLocalizedSkeinModule_iff_module_finite (ψ 1)
    (preserves_sphereOrientation_of_family ψ hψ hψ0 1) ?_
  rw [← Knot.Link.carrier_mapDiffeo,
    show K.mapDiffeo (ψ 1) = K₀.toSphere from Knot.Link.ext hψ1]
  exact (Knot.Link.sphereImage_toPeriodOne K₀).symm

end Skein.OtherBridge
