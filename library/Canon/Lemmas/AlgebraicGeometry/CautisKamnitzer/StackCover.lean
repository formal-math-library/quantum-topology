/-
The geometry of the scheme of chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.ChainPoints
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.StackChart
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties

/-!
# The scheme of chains is smooth and irreducible

For `n ≤ N` the stack charts are affine spaces of dimension `n` covering the scheme of chains,
and any two of them meet.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Scheme

attribute [local instance] MvPolynomial.gradedAlgebra

theorem MvPolynomial.isStandardSmoothOfRelativeDimension_fin (R : Type) [CommRing R] (n : ℕ) :
    Algebra.IsStandardSmoothOfRelativeDimension n R (MvPolynomial (Fin n) R) := by
  classical
  let v : PEmpty.{1} → MvPolynomial (Fin n) R := PEmpty.elim
  let P₀ : Algebra.PreSubmersivePresentation R
      (MvPolynomial (Fin n) R ⧸ (Ideal.span <| Set.range v)) (Fin n) PEmpty.{1} :=
    .naive (v := v) PEmpty.elim fun a => a.elim
  let P : Algebra.SubmersivePresentation R
      (MvPolynomial (Fin n) R ⧸ (Ideal.span <| Set.range v)) (Fin n) PEmpty.{1} :=
    { toPreSubmersivePresentation := P₀
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
          map_one]
        exact isUnit_one }
  have hbot : Ideal.span (Set.range v) = ⊥ := by
    rw [Set.range_eq_empty, Ideal.span_empty]
  refine ⟨Fin n, PEmpty.{1}, inferInstance, inferInstance,
    P.ofAlgEquiv ((Ideal.quotientEquivAlgOfEq R hbot).trans (AlgEquiv.quotientBot R _)), ?_⟩
  simp [Algebra.Presentation.dimension]

namespace CautisKamnitzer

open Chain

variable {N n m : ℕ} {fr : Fin (m + 1) → Chain.Frame N n}

theorem exists_surjective_frames (hn : n ≤ 2 * N) :
    ∃ (m : ℕ) (fr : Fin (m + 1) → Chain.Frame N n), Function.Surjective fr := by
  classical
  let e := Fintype.equivFin (Chain.Frame N n)
  refine ⟨Fintype.card (Chain.Frame N n), fun i => if h : (i : ℕ) < _ then e.symm ⟨i, h⟩
    else fun i j => finProdFinEquiv.symm ⟨j, by have := i.2; have := j.2; omega⟩,
    fun s => ⟨(e s).castSucc, ?_⟩⟩
  exact (dif_pos (show ((e s).castSucc : ℕ) < _ from (e s).2)).trans (e.symm_apply_apply s)

/-- The stack charts cover the scheme of chains. -/
theorem exists_mem_range_stackChart (hfr : Function.Surjective fr) (hn : n ≤ N)
    (y : chainScheme fr) :
    ∃ (a : Fin (m + 1)) (w : ℕ → Fin 2), fr a = stackFrame w hn ∧
      y ∈ Set.range (chartMap fr a) := by
  obtain ⟨a, q, rfl⟩ := exists_mem_range_chartMap hfr y
  obtain ⟨g, hg, w, hw⟩ := Chain.exists_isFramedBy_stackFrame hn (universalChain (fr a)) q
  obtain ⟨b, hb⟩ := hfr (stackFrame w hn)
  obtain ⟨ψ, hψ⟩ := exists_map_universalChain_eq (show
    ((universalChain (fr a)).map (algebraMap _ (Localization.Away g))).IsFramedBy (fr b) from
      hb ▸ hw)
  obtain ⟨p, hp⟩ :=
    (PrimeSpectrum.localization_away_comap_range (Localization.Away g) g).ge hg
  refine ⟨b, w, hb, Spec.map (CommRingCat.ofHom ψ.toRingHom) p, ?_⟩
  have h := (chartMap_eq_iff hfr (ψ := IsScalarTower.toAlgHom ℂ (ChartRing (fr a)) _)).2 hψ.symm
  refine (congrArg (fun f => f p) h).symm.trans ?_
  rw [← hp]
  rfl

theorem nonempty_chartRing_equiv_of_eq (hn : n ≤ N) {a : Fin (m + 1)} {w : ℕ → Fin 2}
    (h : fr a = stackFrame w hn) :
    Nonempty (ChartRing (fr a) ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) :=
  h ▸ Chain.nonempty_chartRing_equiv w hn

/-- The stack charts as an open cover. -/
theorem exists_openCover_stackChart (hfr : Function.Surjective fr) (hn : n ≤ N) :
    ∃ (ι : Type) (a : ι → Fin (m + 1)),
      (∀ i, ∃ w : ℕ → Fin 2, fr (a i) = stackFrame w hn) ∧
        ∀ y : chainScheme fr, ∃ i, y ∈ Set.range (chartMap fr (a i)) :=
  ⟨{b // ∃ w : ℕ → Fin 2, fr b = stackFrame w hn}, Subtype.val, fun i => i.2, fun y =>
    let ⟨b, w, hw, hy⟩ := exists_mem_range_stackChart hfr hn y
    ⟨⟨b, w, hw⟩, hy⟩⟩

theorem smoothOfRelativeDimension_chainScheme (hfr : Function.Surjective fr) (hn : n ≤ N) :
    SmoothOfRelativeDimension n (chainSchemeStr fr) := by
  obtain ⟨ι, a, ha, hcov⟩ := exists_openCover_stackChart hfr hn
  choose j hj using hcov
  let 𝒰 : (chainScheme fr).OpenCover := Scheme.Cover.mkOfCovers ι
    (fun i => Spec (.of (ChartRing (fr (a i))))) (fun i => chartMap fr (a i))
    (fun y => ⟨j y, hj y⟩) (fun i => isOpenImmersion_chartMap hfr (a i))
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension n) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n))
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension n) 𝒰).2
    fun i => ?_
  change SmoothOfRelativeDimension n (chartMap fr (a i) ≫ chainSchemeStr fr)
  obtain ⟨w, hw⟩ := ha i
  obtain ⟨e⟩ := nonempty_chartRing_equiv_of_eq hn hw
  rw [chartMap_over, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  have h1 := (RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).2
    (MvPolynomial.isStandardSmoothOfRelativeDimension_fin ℂ n)
  have h2 := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1 _ e.symm.toRingEquiv h1
  rwa [show e.symm.toRingEquiv.toRingHom.comp (algebraMap ℂ (MvPolynomial (Fin n) ℂ)) =
    algebraMap ℂ (ChartRing (fr (a i))) from RingHom.ext e.symm.commutes] at h2

theorem isIntegral_stackChart (hn : n ≤ N) {a : Fin (m + 1)} {w : ℕ → Fin 2}
    (h : fr a = stackFrame w hn) : IsIntegral (Spec (.of (ChartRing (fr a)))) := by
  obtain ⟨e⟩ := nonempty_chartRing_equiv_of_eq hn h
  have : IsDomain (ChartRing (fr a)) := MulEquiv.isDomain (MvPolynomial (Fin n) ℂ) e.toMulEquiv
  exact (affine_isIntegral_iff _).2 inferInstance

theorem isIntegral_chainScheme (hfr : Function.Surjective fr) (hn : n ≤ N) :
    IsIntegral (chainScheme fr) := by
  obtain ⟨ι, a, ha, hcov⟩ := exists_openCover_stackChart hfr hn
  choose j hj using hcov
  have hint (i : ι) : IsIntegral (Spec (.of (ChartRing (fr (a i))))) :=
    (ha i).elim fun w hw => isIntegral_stackChart hn hw
  have hemb (i : ι) := isOpenImmersion_chartMap hfr (a i)
  let 𝒰 : (chainScheme fr).OpenCover := Scheme.Cover.mkOfCovers ι
    (fun i => Spec (.of (ChartRing (fr (a i))))) (fun i => chartMap fr (a i))
    (fun y => ⟨j y, hj y⟩) hemb
  have hmeet (i i' : ι) : (Set.range (chartMap fr (a i)) ∩
      Set.range (chartMap fr (a i'))).Nonempty := by
    obtain ⟨w, hw⟩ := ha i
    obtain ⟨w', hw'⟩ := ha i'
    obtain ⟨L, hL, hL'⟩ := Chain.exists_isFramedBy_pair w w' hn
    obtain ⟨ψ, hψ⟩ := exists_map_universalChain_eq (show L.IsFramedBy (fr (a i)) from hw ▸ hL)
    obtain ⟨ψ', hψ'⟩ := exists_map_universalChain_eq (show L.IsFramedBy (fr (a i')) from hw' ▸ hL')
    let x : Spec (.of ℂ) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)
    have h := congrArg (fun f => f x) ((chartMap_eq_iff hfr).2 (hψ.trans hψ'.symm))
    exact ⟨_, ⟨_, rfl⟩, _, h.symm⟩
  have hirr (i : ι) : IsPreirreducible (Set.range (chartMap fr (a i))) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).2.image _
      (chartMap fr (a i)).continuous.continuousOn
  have hopen (i : ι) : IsOpen (Set.range (chartMap fr (a i))) :=
    (chartMap fr (a i)).isOpenEmbedding.isOpen_range
  have : Nonempty (chainScheme fr) := by
    obtain ⟨b, hb⟩ := hfr (stackFrame (fun _ => 0) hn)
    obtain ⟨L, hL, -⟩ := Chain.exists_isFramedBy_pair (fun _ => 0) (fun _ => 0) hn
    obtain ⟨ψ, -⟩ := exists_map_universalChain_eq (show L.IsFramedBy (fr b) from hb ▸ hL)
    exact ⟨(Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ chartMap fr b)
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)⟩
  have : PreirreducibleSpace (chainScheme fr) := by
    refine ⟨fun U V hU hV hU' hV' => ?_⟩
    obtain ⟨x, -, hx⟩ := hU'
    obtain ⟨y, -, hy⟩ := hV'
    obtain ⟨z, hz, hz'⟩ := hmeet (j x) (j y)
    obtain ⟨z₁, hz₁, hz₁U, hz₁'⟩ := hirr (j x) U _ hU (hopen (j y)) ⟨x, hj x, hx⟩ ⟨z, hz, hz'⟩
    obtain ⟨z₂, -, hz₂U, hz₂V⟩ := hirr (j y) U V hU hV ⟨z₁, hz₁', hz₁U⟩ ⟨y, hj y, hy⟩
    exact ⟨z₂, trivial, hz₂U, hz₂V⟩
  have : IrreducibleSpace (chainScheme fr) := ⟨inferInstance⟩
  have : IsReduced (chainScheme fr) := @IsReduced.of_openCover _ 𝒰 fun i => by
    change IsReduced (Spec (.of (ChartRing (fr (a i)))))
    have := hint i
    infer_instance
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end CautisKamnitzer
