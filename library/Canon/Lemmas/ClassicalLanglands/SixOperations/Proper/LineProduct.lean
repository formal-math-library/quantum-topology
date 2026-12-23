import Canon.Lemmas.ClassicalLanglands.Coherent.Chow.Existence
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineChart

/-!
# Immersions into products of projective lines

An affine scheme of finite type over a ring immerses into an iterated fibre product of projective
lines: every generator of its coordinate ring is a map to the affine line, hence to the chart of
a projective line.

## Main results

* `AlgebraicGeometry.exists_isImmersion_lineProduct`.
-/

open CategoryTheory Limits MvPolynomial

universe u

noncomputable section

namespace AlgebraicGeometry

/-- A morphism to an affine scheme given by a map of global sections is read off on global
sections. -/
theorem ΓSpecIso_inv_comp_toSpecΓ_appTop {Y : Scheme.{u}} {R : CommRingCat.{u}}
    (φ : R ⟶ Γ(Y, ⊤)) :
    (Scheme.ΓSpecIso R).inv ≫ (Y.toSpecΓ ≫ Spec.map φ).appTop = φ := by
  rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality,
    Iso.inv_hom_id_assoc]

/-- An affine scheme of finite type over a ring immerses into a proper member of any class of
schemes over that ring that contains the projective line and is closed under fibre products. -/
theorem exists_isImmersion_lineProduct {A : Type u} [CommRing A]
    (C : ∀ ⦃Q : Scheme.{u}⦄, (Q ⟶ Spec (.of A)) → Prop)
    (hline : C (projectiveLine A).hom)
    (hprod : ∀ ⦃Q R : Scheme.{u}⦄ (q : Q ⟶ Spec (.of A)) (r : R ⟶ Spec (.of A)),
      C q → C r → C (pullback.fst q r ≫ q))
    {Y : Scheme.{u}} [IsAffine Y] (y : Y ⟶ Spec (.of A)) [LocallyOfFiniteType y] :
    ∃ (Q : Scheme.{u}) (t : Q ⟶ Spec (.of A)) (j : Y ⟶ Q),
      C t ∧ IsProper t ∧ IsImmersion j ∧ j ≫ t = y := by
  let φ : CommRingCat.of A ⟶ Γ(Y, ⊤) := Spec.preimage (Y.isoSpec.inv ≫ y)
  have hy : y = Y.toSpecΓ ≫ Spec.map φ := by
    simp [φ, ← Scheme.isoSpec_hom]
  have hft : φ.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), Spec.map_preimage]
    infer_instance
  let _ : Algebra A Γ(Y, ⊤) := RingHom.toAlgebra φ.hom
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (show Algebra.FiniteType A Γ(Y, ⊤) from hft)
  -- one more generator, so that there is at least one
  let b : Fin (n + 1) → Γ(Y, ⊤) := Fin.cons 0 fun i => f (X i)
  let F : MvPolynomial (Fin (n + 1)) A →ₐ[A] Γ(Y, ⊤) := aeval b
  have hF : Function.Surjective F := fun z => by
    obtain ⟨p, rfl⟩ := hf z
    refine ⟨rename Fin.succ p, ?_⟩
    rw [show F (rename Fin.succ p) = aeval (b ∘ Fin.succ) p from aeval_rename _ _ _,
      show b ∘ Fin.succ = f ∘ X from funext fun i => by simp [b], ← aeval_unique f]
  let ev (k : Fin (n + 1)) : CommRingCat.of (MvPolynomial (Fin 1) A) ⟶ Γ(Y, ⊤) :=
    CommRingCat.ofHom (aeval (R := A) fun _ : Fin 1 => b k).toRingHom
  let g (k : Fin (n + 1)) : Y ⟶ (projectiveLine A).left :=
    Y.toSpecΓ ≫ Spec.map (ev k) ≫ projectiveLine.chart A 0
  have hg (k : Fin (n + 1)) : g k ≫ (projectiveLine A).hom = y := by
    simp only [g, Category.assoc, projectiveLine.chart_hom]
    erw [← Spec.map_comp]
    rw [hy]
    congr 2
    exact CommRingCat.hom_ext
      (aeval (R := A) fun _ : Fin 1 => b k).comp_algebraMap
  obtain ⟨Q, t, hCt, ht, q, hqt, hlift⟩ := Chow.exists_target C hprod _
    (fun _ : Fin (n + 1) => (projectiveLine A).hom) (fun _ => hline) Finset.univ
    Finset.univ_nonempty
  obtain ⟨j, hjt, hjq⟩ := hlift Y y g hg
  refine ⟨Q, t, j, hCt, ht, ?_, hjt⟩
  -- the part of the product over the product of the charts
  let c := projectiveLine.chart A 0
  let R : Q.Opens := ⟨⋂ k, q k (Finset.mem_univ k) ⁻¹' Set.range c,
    isOpen_iInter_of_finite fun k =>
      c.isOpenEmbedding.isOpen_range.preimage (q k (Finset.mem_univ k)).continuous⟩
  let u (k : Fin (n + 1)) : R.toScheme ⟶ Spec (.of (MvPolynomial (Fin 1) A)) :=
    IsOpenImmersion.lift c (R.ι ≫ q k (Finset.mem_univ k)) (by
      rintro _ ⟨x, rfl⟩
      exact Set.mem_iInter.mp x.2 k)
  have hjR : Set.range j ⊆ Set.range R.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine Set.mem_iInter.mpr fun k => ⟨Spec.map (ev k) (Y.toSpecΓ x), ?_⟩
    exact (congrArg (fun w : Y ⟶ (projectiveLine A).left => w x) (hjq k (Finset.mem_univ k))).symm
  let jR : Y ⟶ R.toScheme := IsOpenImmersion.lift R.ι j hjR
  have hjι : jR ≫ R.ι = j := IsOpenImmersion.lift_fac _ _ _
  have hu (k : Fin (n + 1)) : jR ≫ u k = Y.toSpecΓ ≫ Spec.map (ev k) := by
    rw [← cancel_mono c, Category.assoc,
      show u k ≫ c = R.ι ≫ q k (Finset.mem_univ k) from IsOpenImmersion.lift_fac _ _ _,
      ← Category.assoc, hjι, hjq]
    simp [g, c]
  -- its map to affine space by the coordinates
  let ψ : CommRingCat.of (MvPolynomial (Fin (n + 1)) A) ⟶ Γ(R.toScheme, ⊤) :=
    CommRingCat.ofHom (eval₂Hom ((Scheme.ΓSpecIso (.of A)).inv ≫ (R.ι ≫ t).appTop).hom
      fun k => ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin 1) A))).inv ≫ (u k).appTop) (X 0))
  have hψ : ψ ≫ jR.appTop = CommRingCat.ofHom F.toRingHom := by
    refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun a => ?_) fun k => ?_)
    · have h : (Scheme.ΓSpecIso (.of A)).inv ≫ (R.ι ≫ t).appTop ≫ jR.appTop = φ := by
        rw [← Scheme.Hom.comp_appTop, reassoc_of% hjι, hjt, hy,
          ΓSpecIso_inv_comp_toSpecΓ_appTop]
      refine Eq.trans ?_ ((congrArg (fun w => w a) h).trans (F.commutes a).symm)
      exact congrArg jR.appTop (eval₂Hom_C _ _ a)
    · have h : (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 1) A))).inv ≫ (u k).appTop ≫ jR.appTop =
          ev k := by
        rw [← Scheme.Hom.comp_appTop, hu, ΓSpecIso_inv_comp_toSpecΓ_appTop]
      refine Eq.trans ?_ ((congrArg (fun w => w (X 0)) h).trans ?_)
      · exact congrArg jR.appTop (eval₂Hom_X' _ _ k)
      · exact (aeval_X _ _).trans (aeval_X _ _).symm
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom F.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hF
  have : IsImmersion (jR ≫ R.toScheme.toSpecΓ ≫ Spec.map ψ) := by
    rw [Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp, hψ]
    infer_instance
  have : IsImmersion jR := IsImmersion.of_comp jR (R.toScheme.toSpecΓ ≫ Spec.map ψ)
  rw [← hjι]
  infer_instance

end AlgebraicGeometry
