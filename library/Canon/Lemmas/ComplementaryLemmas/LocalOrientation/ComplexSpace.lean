import Canon.Lemmas.ComplementaryLemmas.LocalOrientation.ImmersedCharts
import Canon.Lemmas.ComplementaryLemmas.LocalOrientation.OnePointClass
import Canon.Lemmas.ComplementaryLemmas.LocalOrientation.OnePointInjective

/-!
# The Borel–Moore fundamental class of a complex vector space

The one-point compactification of `ℂ^d` has a class modulo the point at infinity that restricts at
every point to the complex orientation.
-/

open CategoryTheory Module AlgebraicTopology Published2.PairHomotopy TopCat
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

/-- A translation is a holomorphic immersion. -/
theorem isImmersionAt_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (x y : E) :
    Manifold.IsImmersionAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun v => v + y) x := by
  refine .mk_of_continuousAt (by fun_prop) (.prodUnique ℂ E PUnit.{1})
    (Homeomorph.addRight y).toOpenPartialHomeomorph (.refl E) trivial trivial
    (StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ ?_)
    (StructureGroupoid.id_mem_maximalAtlas _) fun v _ => ?_
  · refine mem_groupoid_of_pregroupoid.2 ⟨?_, ?_⟩
    · exact ContDiff.contDiffOn (f := fun v : E => v + y) (by fun_prop)
    · exact ContDiff.contDiffOn (f := fun v : E => v + -y) (by fun_prop)
  · exact neg_add_cancel_right v y

variable (R : Type) [CommRing R] {d m : ℕ} (h : m = 2 * d) {Y : Set (EuclideanSpace ℂ (Fin d))}

/-- Every point of `ℂ^d` has a chart as in the definition of the complex orientation, and a
singular simplex that it carries to the simplex of that orientation. -/
theorem exists_complexChart (hY : Y = Set.univ) (y : Y) :
    ∃ (ψ : OpenPartialHomeomorph Y (EuclideanSpace ℂ (Fin d)))
      (τ : C(stdSimplex ℝ (Fin (m + 1)), Y)), y ∈ ψ.source ∧ ψ y = 0 ∧
      Manifold.IsImmersionAt 𝓘(ℂ, EuclideanSpace ℂ (Fin d)) 𝓘(ℂ, EuclideanSpace ℂ (Fin d)) ω
        (fun v => (ψ.symm v : EuclideanSpace ℂ (Fin d))) 0 ∧
      ∀ t, τ t ∈ ψ.source ∧ ∀ j : Fin d,
        ψ (τ t) j = ⟨t ⟨2 * j + 1, by omega⟩ - t 0, t ⟨2 * j + 2, by omega⟩ - t 0⟩ := by
  let f : Y ≃ₜ EuclideanSpace ℂ (Fin d) := ((Homeomorph.setCongr hY).trans
    (Homeomorph.Set.univ _)).trans (Homeomorph.subRight (y : EuclideanSpace ℂ (Fin d)))
  refine ⟨f.toOpenPartialHomeomorph, ⟨fun t => f.symm (complexSimplex h t), by fun_prop⟩,
    trivial, ?_, ?_, fun t => ⟨trivial, fun j => ?_⟩⟩
  · exact sub_self _
  · change Manifold.IsImmersionAt _ _ _ (fun v => v + (y : EuclideanSpace ℂ (Fin d))) 0
    exact isImmersionAt_add_const _ _
  · change f (f.symm (complexSimplex h t)) j = _
    rw [f.apply_symm_apply, complexSimplex_apply]

/-- In `ℂ^d` the complex orientation at a point `p` is the class of the affine simplex around `p`
spanned by the real basis `e₁, i e₁, …, e_d, i e_d`. -/
theorem simplexClass_eq_frameSimplex (f : Y ≃ₜ EuclideanSpace ℂ (Fin d)) (hf : ∀ y : Y, f y = y)
    {y : Y} {ψ : OpenPartialHomeomorph Y (EuclideanSpace ℂ (Fin d))}
    {τ : C(stdSimplex ℝ (Fin (m + 1)), Y)} (hy : y ∈ ψ.source) (h0 : ψ y = 0)
    (hi : Manifold.IsImmersionAt 𝓘(ℂ, EuclideanSpace ℂ (Fin d)) 𝓘(ℂ, EuclideanSpace ℂ (Fin d)) ω
      (fun v => (ψ.symm v : EuclideanSpace ℂ (Fin d))) 0)
    (hτ : ∀ t, τ t ∈ ψ.source ∧ ∀ j : Fin d,
      ψ (τ t) j = ⟨t ⟨2 * j + 1, by omega⟩ - t 0, t ⟨2 * j + 2, by omega⟩ - t 0⟩) :
    simplexClass R (X := of Y) {y}ᶜ τ = simplexClass R (X := of Y) {y}ᶜ
      ((f.symm : C(_, Y)).comp (SingularSimplex.affine (frameSimplex (complexFrame h) y))) := by
  have h1 (t) : τ t ∈ ψ.source ∧ ψ (τ t) = complexSimplex h t :=
    ⟨(hτ t).1, PiLp.ext fun j => ((hτ t).2 j).trans (complexSimplex_apply h t j).symm⟩
  have h2 : SingularSimplex.affine (frameSimplex (complexFrame h) y) stdSimplex.barycenter =
      (y : EuclideanSpace ℂ (Fin d)) := by
    refine (affine_frameSimplex _ _ _).trans
      (add_eq_left.2 (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_left (sub_eq_zero.2 ?_) _))
    change ((Fintype.card (Fin (m + 1)) : ℝ))⁻¹ = _
    rw [Fintype.card_fin, Nat.cast_succ]
  have h3 : (fun v => (f.symm v : EuclideanSpace ℂ (Fin d))) = id :=
    funext fun v => (hf _).symm.trans (f.apply_symm_apply v)
  have h4 : Manifold.IsImmersionAt 𝓘(ℂ, EuclideanSpace ℂ (Fin d)) 𝓘(ℂ, EuclideanSpace ℂ (Fin d)) ω
      (fun v => (f.symm v : EuclideanSpace ℂ (Fin d))) (f y) := by
    rw [h3]
    exact (Manifold.IsImmersion.id (I := 𝓘(ℂ, EuclideanSpace ℂ (Fin d)))).isImmersionAt _
  exact simplexClass_eq_of_isImmersionAt_of_affine (X := of (EuclideanSpace ℂ (Fin d))) (e := d)
    (ψ' := f.toOpenPartialHomeomorph) R h hy h0 hi h1 h4
    (fun t => ⟨trivial, f.apply_symm_apply _⟩) barycenter_pos
    (f.symm_apply_eq.2 (h2.trans (hf y).symm))
    (fun i => (frameSimplex_succ_sub_zero _ _ i).symm) rfl

/-- **The fundamental class of `ℂ^d`.**  The one-point compactification of `ℂ^d` has exactly one
class modulo the point at infinity whose restriction to every point `y` is the complex orientation
at `y`. -/
theorem existsUnique_complexClass (hY : Y = Set.univ) :
    ∃! w : (relativeSingularHomologyFunctor R (m : ℤ)).obj
        (pair (of (OnePoint Y)) {OnePoint.infty}),
      ∀ (y : Y) (B : Set (OnePoint Y)) (_ : B = {(y : OnePoint Y)}ᶜ) (hB : {OnePoint.infty} ⊆ B)
        (ψ : OpenPartialHomeomorph Y (EuclideanSpace ℂ (Fin d)))
        (τ : C(stdSimplex ℝ (Fin (m + 1)), Y)), y ∈ ψ.source → ψ y = 0 →
        Manifold.IsImmersionAt 𝓘(ℂ, EuclideanSpace ℂ (Fin d)) 𝓘(ℂ, EuclideanSpace ℂ (Fin d)) ω
          (fun v => (ψ.symm v : EuclideanSpace ℂ (Fin d))) 0 →
        (∀ t, τ t ∈ ψ.source ∧ ∀ j : Fin d,
          ψ (τ t) j = ⟨t ⟨2 * j + 1, by omega⟩ - t 0, t ⟨2 * j + 2, by omega⟩ - t 0⟩) →
        ((relativeSingularHomologyFunctor R (m : ℤ)).map (pairRestrict _ hB)).hom w =
          simplexClass R (X := of (OnePoint Y)) B
            ((⟨(↑), OnePoint.continuous_coe⟩ : C(Y, OnePoint Y)).comp τ) := by
  let H := relativeSingularHomologyFunctor R (m : ℤ)
  let f : Y ≃ₜ EuclideanSpace ℂ (Fin d) := (Homeomorph.setCongr hY).trans (Homeomorph.Set.univ _)
  let g : C(OnePoint (EuclideanSpace ℂ (Fin d)), OnePoint Y) := f.symm.onePointCongr
  let i : C(Y, OnePoint Y) := ⟨(↑), OnePoint.continuous_coe⟩
  obtain ⟨w, hw⟩ := exists_onePointClass R (complexFrame h)
  let φ : pair (of (OnePoint (EuclideanSpace ℂ (Fin d)))) {OnePoint.infty} ⟶
      pair (of (OnePoint Y)) {OnePoint.infty} :=
    Arrow.homMk (ofHom ⟨fun x => ⟨g x.1, congrArg g x.2⟩,
      (g.continuous.comp continuous_subtype_val).subtype_mk _⟩) (ofHom g) rfl
  have key (y : Y) (B : Set (OnePoint Y)) (hy : B = {(y : OnePoint Y)}ᶜ)
      (hB : {OnePoint.infty} ⊆ B) (ψ : OpenPartialHomeomorph Y (EuclideanSpace ℂ (Fin d)))
      (τ : C(stdSimplex ℝ (Fin (m + 1)), Y)) (h1 : y ∈ ψ.source) (h2 : ψ y = 0)
      (h3 : Manifold.IsImmersionAt 𝓘(ℂ, EuclideanSpace ℂ (Fin d)) 𝓘(ℂ, EuclideanSpace ℂ (Fin d)) ω
        (fun v => (ψ.symm v : EuclideanSpace ℂ (Fin d))) 0)
      (h4 : ∀ t, τ t ∈ ψ.source ∧ ∀ j : Fin d,
        ψ (τ t) j = ⟨t ⟨2 * j + 1, by omega⟩ - t 0, t ⟨2 * j + 2, by omega⟩ - t 0⟩) :
      (H.map (pairRestrict _ hB)).hom ((H.map φ).hom w) =
        simplexClass R (X := of (OnePoint Y)) B (i.comp τ) := by
    subst hy
    let φ' : pair (of (OnePoint (EuclideanSpace ℂ (Fin d)))) {(y.1 : OnePoint _)}ᶜ ⟶
        pair (of (OnePoint Y)) {(y : OnePoint Y)}ᶜ :=
      Arrow.homMk (ofHom ⟨fun x => ⟨g x.1, fun hx => x.2 (f.symm.onePointCongr.injective hx)⟩,
        (g.continuous.comp continuous_subtype_val).subtype_mk _⟩) (ofHom g) rfl
    let ι : pair (of Y) {y}ᶜ ⟶ pair (of (OnePoint Y)) {(y : OnePoint Y)}ᶜ :=
      Arrow.homMk (ofHom ⟨fun x => ⟨i x.1, fun hx => x.2 (OnePoint.coe_injective hx)⟩,
        (i.continuous.comp continuous_subtype_val).subtype_mk _⟩) (ofHom i) rfl
    let a := SingularSimplex.affine (frameSimplex (complexFrame h) y)
    have ha {t : stdSimplex ℝ (Fin (m + 1))} (ht : ∃ i, t i = 0) : a t ≠ y :=
      affine_frameSimplex_ne (complexFrame h) _ ht
    have e : ({OnePoint.infty} : Set (OnePoint (EuclideanSpace ℂ (Fin d)))) ⊆
        {(y.1 : OnePoint (EuclideanSpace ℂ (Fin d)))}ᶜ :=
      Set.singleton_subset_iff.2 (OnePoint.infty_ne_coe y.1)
    have e0 : H.map φ ≫ H.map (pairRestrict _ hB) = H.map (pairRestrict _ e) ≫ H.map φ' := by
      rw [← H.map_comp, ← H.map_comp]
      rfl
    have e1 := map_simplexClass R φ' (ofHom g) rfl
      (s := (⟨(↑), OnePoint.continuous_coe⟩ : C(EuclideanSpace ℂ (Fin d), OnePoint _)).comp a)
      (fun t ht hp => ha ht (OnePoint.coe_injective hp))
      (s' := i.comp ((f.symm : C(_, Y)).comp a)) fun _ => rfl
    have e2 := map_simplexClass R ι (ofHom i) rfl (s := (f.symm : C(_, Y)).comp a)
      (fun t ht hp => ha ht (f.symm_apply_eq.1 hp)) (s' := i.comp ((f.symm : C(_, Y)).comp a))
      fun _ => rfl
    have e3 := map_simplexClass R ι (ofHom i) rfl (mem_compl_of_complexChart h h2 h4)
      (s' := i.comp τ) fun _ => rfl
    have e4 := simplexClass_eq_frameSimplex R h f (fun _ => rfl) h1 h2 h3 h4
    exact (ConcreteCategory.congr_hom e0 w).trans ((congrArg (H.map φ').hom (hw y e)).trans
      (e1.trans (e2.symm.trans ((congrArg (H.map ι).hom e4.symm).trans e3))))
  refine ⟨(H.map φ).hom w, key, fun w' hw' => ?_⟩
  let y : Y := f.symm 0
  obtain ⟨ψ, τ, h1, h2, h3, h4⟩ := exists_complexChart h hY y
  have hB : ({OnePoint.infty} : Set (OnePoint Y)) ⊆ {(y : OnePoint Y)}ᶜ :=
    Set.singleton_subset_iff.2 (OnePoint.infty_ne_coe y)
  have := isIso_map_pairRestrict_onePoint R (Y := of Y) f y rfl hB m
  exact (ConcreteCategory.bijective_of_isIso (H.map (pairRestrict _ hB))).1
    ((hw' y _ rfl hB ψ τ h1 h2 h3 h4).trans (key y _ rfl hB ψ τ h1 h2 h3 h4).symm)

end ComplementaryLemmas
