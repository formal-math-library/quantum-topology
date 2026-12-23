/-
The two handles at a separating topological curve of a surface of genus two.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.LevelCurves
import Canon.Lemmas.Surface.BandAnnulus
import Canon.Lemmas.Surface.FiniteOrderSimple.SeparatingHandles
import Canon.Surface.ConjugacyProblem.Proofs.Double.SmoothModel

/-!
# The handles at a separating curve

A separating essential simple closed curve of a closed surface of genus two is smooth in a model
of the surface, where it is the core of an annulus.  So its two sides generate the group of the
surface, and a homomorphism that kills the curve has commutative image on each side.

## Main results

* `Surface.IsOfType.exists_band_model`
* `Surface.IsOfType.exists_handles`
-/

open Set Function Topology FundamentalGroup Surface.FiniteOrderSimple
open scoped Manifold ContDiff Real

noncomputable section

namespace Surface

/-- The classes of the loops at `b` that stay in `A`. -/
def loopClasses {S : Type*} [TopologicalSpace S] (A : Set S) (b : S) :
    Set (FundamentalGroup S b) :=
  {g | ∃ q : Path b b, (∀ t, q t ∈ A) ∧ g = fromPath (Path.Homotopic.Quotient.mk q)}

/-- The classes of the loops in a set are the image of its group. -/
theorem loopClasses_eq_range {S : Type*} [TopologicalSpace S] (A : Set S) (b : S) (hb : b ∈ A) :
    loopClasses A b = ((mapOfEq (⟨Subtype.val, continuous_subtype_val⟩ : C(A, S))
      (x := ⟨b, hb⟩) rfl).range : Set (FundamentalGroup S b)) := by
  ext g
  constructor
  · rintro ⟨q, hq, rfl⟩
    let q' : Path (⟨b, hb⟩ : A) ⟨b, hb⟩ :=
      { toFun := fun t => ⟨q t, hq t⟩
        continuous_toFun := q.continuous.subtype_mk _
        source' := by simp
        target' := by simp }
    exact ⟨fromPath (Path.Homotopic.Quotient.mk q'), (mapOfEq_rfl_apply _ _).trans rfl⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective u
    exact ⟨q.map continuous_subtype_val, fun t => (q t).2, (mapOfEq_rfl_apply _ _).trans rfl⟩

/-- A periodic band is an annulus. -/
theorem exists_diffeomorph_of_band {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [BoundarylessManifold (𝓡∂ 2) M] {τ : ℝ × ℝ → M} (hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ τ)
    (hper : ∀ x s, τ (x + 1, s) = τ (x, s))
    (hinj : ∀ p q, τ p = τ q → p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m)
    (hbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) τ q)) :
    ∃ (U : TopologicalSpace.Opens M)
      (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U),
      ∀ x s, annulusMap Ψ (Circle.exp (2 * π * x), s) = τ (x, s) := by
  have h2π : (2 * π) ≠ 0 := by positivity
  have hexp : ∀ z : Circle, Circle.exp (2 * π * (Complex.arg (z : ℂ) / (2 * π))) = z := fun z => by
    rw [mul_div_cancel₀ _ h2π, Circle.exp_arg]
  set e : Circle × ℝ → M := fun p => τ (Complex.arg (p.1 : ℂ) / (2 * π), p.2) with he
  set P : ℝ × ℝ → Circle × ℝ := fun q => (Circle.exp (2 * π * q.1), q.2) with hP
  have hband : ∀ {x y : ℝ}, Circle.exp (2 * π * x) = Circle.exp (2 * π * y) → ∀ s,
      τ (x, s) = τ (y, s) := fun h s => AnnulusExtension.band_eq_of_circleExp_eq hper h s
  have heP : e ∘ P = τ := funext fun q => hband (hexp _) q.2
  have hes : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ e := by
    intro p
    set σ : Circle × ℝ → ℝ × ℝ := fun q => (Manifold.circleSection p.1 q.1 / (2 * π), q.2) with hσ
    have hsec : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ σ p :=
      (((contDiff_id.div_const (2 * π)).contMDiff.contMDiffAt).comp p
        ((Manifold.contMDiffAt_circleSection p.1).comp p contMDiffAt_fst)).prodMk_space
        contMDiffAt_snd
    rw [show e = τ ∘ σ from funext fun q => hband (by
      rw [hexp, mul_div_cancel₀ _ h2π, Manifold.circleExp_circleSection]) q.2]
    exact (hsm _).comp p hsec
  have hed : ∀ p, Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) e p) := by
    intro p
    obtain ⟨q, rfl⟩ : ∃ q, P q = p := ⟨(Complex.arg (p.1 : ℂ) / (2 * π), p.2), by simp [hP, hexp]⟩
    have hPs : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ P :=
      (contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff).prodMk
        contDiff_snd.contMDiff
    have hc := mfderiv_comp q (hes.mdifferentiableAt (by simp)) (hPs.mdifferentiableAt (by simp))
    rw [heP] at hc
    have hs : Surjective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) e (P q)) := by
      have := (hbij q).2
      rw [hc] at this
      exact Surjective.of_comp (g := mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) P q) this
    have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hs, hs⟩
  have hei : Injective e := fun p p' h => by
    obtain ⟨h2, k, hk⟩ := hinj _ _ h
    refine Prod.ext ?_ h2
    rw [← Circle.exp_arg p.1, ← Circle.exp_arg p'.1]
    refine (Circle.exp_eq_exp.2 ⟨k, ?_⟩).symm
    simp only at hk
    field_simp at hk
    linarith
  have hloc : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ e := fun p =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun q => hes q) (hed p)
  let U : TopologicalSpace.Opens M := ⟨range e, hloc.isOpen_range⟩
  let r : Circle × ℝ → U := fun p => ⟨e p, mem_range_self p⟩
  have hr : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ r := fun p =>
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val U (r p))
      (hloc p) ((hes.continuous.subtype_mk _).continuousAt)
  have hrb : Bijective r := ⟨fun p q h => hei (congrArg Subtype.val h), by
    rintro ⟨_, p, rfl⟩
    exact ⟨p, rfl⟩⟩
  exact ⟨U, hr.diffeomorphOfBijective hrb, fun x s => congrFun heP (x, s)⟩

/-- **A curve as the core of a band.**  A simple closed curve of a closed surface of genus two is
the core of an annulus in a smooth model of the surface. -/
theorem IsOfType.exists_band_model {S : Type} [TopologicalSpace S] (hS : IsOfType S 2 0 0)
    {C : Set S} (hC : IsSimpleClosedCurve C) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanHalfSpace 2) M)
      (_ : IsManifold (𝓡∂ 2) ∞ M) (_ : BoundarylessManifold (𝓡∂ 2) M)
      (_ : Manifold.Orientation (𝓡∂ 2) M) (U : TopologicalSpace.Opens M)
      (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U) (e : S ≃ₜ M),
      IsOfType M 2 0 0 ∧ core Ψ = e '' C := by
  obtain ⟨η, hη, hηC⟩ := hC
  have : CompactSpace S := hS.compactSpace
  obtain ⟨e₁, x, hx⟩ := NormalSurfaces.Conjugacy.exists_smoothCurves hS
    (fun _ : Fin 1 => (⟨η, hη.continuous⟩ : C(Circle, S))) (fun _ => hη.injective)
    fun i j h => absurd (Subsingleton.elim i j) h
  have hxC : (x 0).range = e₁ '' C := by rw [hx 0, ← hηC]; rfl
  obtain ⟨b, hb, hbcore, -⟩ := (x 0).exists_band_subset (standardOrientation 2).toOther isOpen_univ
    (subset_univ _)
  obtain ⟨M, _, _, _, o, Φ, -⟩ := Manifold.exists_overHalfSpace (m := 2)
    finrank_euclideanSpace_fin (standardOrientation 2)
  have : CompactSpace (standard 2) := isCompact_iff_compactSpace.1 (isCompact_standard 2)
  have : T2Space M := Φ.toHomeomorph.t2Space
  have : CompactSpace M := Φ.toHomeomorph.compactSpace
  have hM : IsOfType M 2 0 0 := isOfType_of_homeomorph_standard Φ.toHomeomorph.symm
  have : ConnectedSpace M := hM.connectedSpace
  have : BoundarylessManifold (𝓡∂ 2) M := ⟨fun y =>
    ((Φ.symm.isLocalDiffeomorph y).isInteriorPoint_iff (by simp)).2
      BoundarylessManifold.isInteriorPoint⟩
  obtain ⟨U, Ψ, hΨ⟩ := exists_diffeomorph_of_band (τ := Φ ∘ b) (Φ.contMDiff.comp hb.contMDiff)
    (fun t s => congrArg Φ (hb.periodic t s)) (fun p q h => hb.injective_mod p q (Φ.injective h))
    fun q => by
      rw [mfderiv_comp q (Φ.mdifferentiable (by simp) _) (hb.contMDiff.mdifferentiable (by simp) q)]
      exact (Φ.mfderivToContinuousLinearEquiv (by simp) _).bijective.comp (hb.bijective_mfderiv q)
  let e : S ≃ₜ M := e₁.trans Φ.toHomeomorph
  have hcore : core Ψ = e '' C := by
    rw [core_eq_range, show (e : S → M) = Φ ∘ e₁ from rfl, image_comp, ← hxC]
    ext m
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨x 0 (Complex.arg (z : ℂ) / (2 * π)), mem_range_self _, ?_⟩
      rw [← hbcore]
      refine (hΨ _ 0).symm.trans ?_
      rw [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0), Circle.exp_arg]
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨Circle.exp (2 * π * t), (hΨ t 0).trans (congrArg Φ (hbcore t))⟩
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, o, U, Ψ, e, hM, hcore⟩

/-- **The handles at a separating curve.**  A separating simple closed curve of a closed surface
of genus two that is not null-homotopic parts it into two closed path connected sets.  At every
point of the curve their loops generate the group, and a homomorphism that kills the loops in
the curve makes the loops of each commute. -/
theorem IsOfType.exists_handles {S : Type} [TopologicalSpace S] (hS : IsOfType S 2 0 0)
    {C : Set S} (hC : IsSimpleClosedCurve C) (hsep : ¬ IsPreconnected Cᶜ)
    (hess : ¬ IsContractibleCurve C) :
    ∃ A B : Set S, IsClosed A ∧ IsClosed B ∧ A ∪ B = univ ∧ A ∩ B = C ∧
      IsPathConnected A ∧ IsPathConnected B ∧ ∀ b ∈ C,
        Subgroup.closure (loopClasses A b ∪ loopClasses B b) = ⊤ ∧
        ∀ (G : Type) [Group G] (ρ : FundamentalGroup S b →* G),
          (∀ g ∈ loopClasses C b, ρ g = 1) →
          (∀ g ∈ loopClasses A b, ∀ g' ∈ loopClasses A b, Commute (ρ g) (ρ g')) ∧
            ∀ g ∈ loopClasses B b, ∀ g' ∈ loopClasses B b, Commute (ρ g) (ρ g') := by
  obtain ⟨M, _, _, _, _, _, _, _, o, U, Ψ, e, hM, hcore⟩ := hS.exists_band_model hC
  obtain ⟨A, B, hA, hB, hcov, hAB, hpA, hpB, h⟩ := exists_handles_of_annulus o hM Ψ
    (by
      rw [hcore, ← e.image_compl]
      exact fun hp => hsep (by simpa using hp.image e.symm e.symm.continuous.continuousOn))
    (by rwa [hcore, isContractibleCurve_image_homeomorph])
  refine ⟨e ⁻¹' A, e ⁻¹' B, hA.preimage e.continuous, hB.preimage e.continuous, ?_, ?_, ?_, ?_,
    fun p hp => ?_⟩
  · rw [← preimage_union, hcov, preimage_univ]
  · rw [← preimage_inter, hAB, hcore, e.preimage_image]
  · rw [← e.image_symm]; exact hpA.image e.symm.continuous
  · rw [← e.image_symm]; exact hpB.image e.symm.continuous
  have hep : e p ∈ A ∩ B := hAB ▸ hcore ▸ mem_image_of_mem e hp
  obtain ⟨hgen, hkill⟩ := h (e p) hep.1 hep.2
  let E : FundamentalGroup S p ≃* FundamentalGroup M (e p) :=
    MulEquiv.ofBijective _ (map_homeomorph_bijective e p)
  have htrans : ∀ (X : Set M) g, g ∈ loopClasses (e ⁻¹' X) p ↔ E g ∈ loopClasses X (e p) := by
    intro X g
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.map e.continuous, hq, rfl⟩
    · rintro ⟨q, hq, hgq⟩
      refine ⟨(q.map e.symm.continuous).cast (e.symm_apply_apply p).symm
        (e.symm_apply_apply p).symm, fun t => by simpa using hq t, E.injective (hgq.trans ?_)⟩
      refine congrArg fromPath (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_)))
      simp
  refine ⟨?_, fun G _ ρ hρ => ?_⟩
  · refine eq_top_iff.2 fun g _ => (Subgroup.mem_map_iff_mem (f := E.toMonoidHom) E.injective).1 ?_
    rw [MonoidHom.map_closure]
    refine (le_of_eq_of_le hgen.symm ?_) (Subgroup.mem_top (E g))
    refine sup_le (fun m hm => ?_) fun m hm => ?_ <;>
    · obtain ⟨g, rfl⟩ := E.surjective m
      refine Subgroup.subset_closure (mem_image_of_mem _ ?_)
      simp only [mem_union, htrans, loopClasses_eq_range A _ hep.1, loopClasses_eq_range B _ hep.2]
      first | exact Or.inl hm | exact Or.inr hm
  · obtain ⟨hcA, hcB⟩ := hkill G (ρ.comp E.symm.toMonoidHom) fun q hq => by
      have h1 := (htrans (core Ψ) (E.symm (fromPath (Path.Homotopic.Quotient.mk q)))).2
        ⟨q, hq, E.apply_symm_apply _⟩
      rw [hcore, e.preimage_image] at h1
      exact hρ _ h1
    refine ⟨fun g hg g' hg' => ?_, fun g hg g' hg' => ?_⟩ <;>
    · rw [htrans, loopClasses_eq_range _ _ (by first | exact hep.1 | exact hep.2)] at hg hg'
      obtain ⟨u, hu⟩ := hg
      obtain ⟨v, hv⟩ := hg'
      first
      | simpa [hu, hv] using hcA u v
      | simpa [hu, hv] using hcB u v

end Surface
