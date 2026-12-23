/-
The complex, its homology and its grading along a diffeomorphism of framed manifolds.
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Canon.InstantonFloer.Closed.Proofs.Naturality.Classes
import Canon.InstantonFloer.Closed.Proofs.Naturality.GraphEigenspace
import Canon.Lemmas.Manifold.FrameIdentification.Embedding
import Canon.Lemmas.SpectralFlow.Conjugation

/-!
# Naturality under diffeomorphisms: the complex

Composition with a diffeomorphism that carries the frames is an isomorphism of Floer's complexes
which keeps the degrees.

* `Carries.chainEquiv`, `Carries.chainEquiv_differential`: the induced isomorphism of complexes.
* `Carries.nonempty_homology_equiv`, `Carries.nonempty_gradedHomology_equiv`: on homology.
* `Carries.isGrade_pull_iff`: gradings correspond.
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

/-- An isomorphism of chains which carries one endomorphism and its degree parts to another
induces isomorphisms of the homology and of its parts. -/
theorem nonempty_homology_equiv_of_conj {C C' : Type*} [AddCommGroup C] [AddCommGroup C']
    (E : C ≃ₗ[ℤ] C') {D : C →ₗ[ℤ] C} {D' : C' →ₗ[ℤ] C'} (h : ∀ x, D' (E x) = E (D x))
    {deg : ZMod 8 → Submodule ℤ C} {deg' : ZMod 8 → Submodule ℤ C'}
    (hdeg : ∀ j, (deg j).map (E : C →ₗ[ℤ] C') = deg' j) :
    Nonempty (endomorphismHomology D ≃+ endomorphismHomology D') ∧
      ∀ j, Nonempty (degreeHomology D deg j ≃+ degreeHomology D' deg' j) := by
  have hker : D.ker.map (E : C →ₗ[ℤ] C') = D'.ker := by
    ext y
    obtain ⟨x, rfl⟩ := E.surjective y
    simp [h]
  have hrange : D.range.map (E : C →ₗ[ℤ] C') = D'.range := by
    ext y
    obtain ⟨x, rfl⟩ := E.surjective y
    simp only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_range]
    refine ⟨fun ⟨z, hz⟩ => ⟨E z, by rw [h, hz]⟩, fun ⟨z, hz⟩ => ⟨E.symm z, E.injective ?_⟩⟩
    rw [← h, E.apply_symm_apply, hz]
  have key : ∀ (Z : Submodule ℤ C) (Z' : Submodule ℤ C') (B : Submodule ℤ C)
      (B' : Submodule ℤ C'), Z.map (E : C →ₗ[ℤ] C') = Z' → B.map (E : C →ₗ[ℤ] C') = B' →
      Nonempty ((Z.toAddSubgroup ⧸ B.toAddSubgroup.addSubgroupOf Z.toAddSubgroup) ≃+
        (Z'.toAddSubgroup ⧸ B'.toAddSubgroup.addSubgroupOf Z'.toAddSubgroup)) := by
    rintro Z _ B _ rfl rfl
    let φ : Z.toAddSubgroup ≃+ (Z.map (E : C →ₗ[ℤ] C')).toAddSubgroup :=
      (E.submoduleMap Z).toAddEquiv
    refine ⟨QuotientAddGroup.congr _ _ φ ?_⟩
    ext y
    obtain ⟨x, rfl⟩ := φ.surjective y
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.coe_coe,
      φ.injective.eq_iff, exists_eq_right]
    exact (Function.Injective.mem_set_image (s := (B : Set C)) E.injective (a := x.1)).symm
  refine ⟨key _ _ _ _ hker hrange, fun j => key _ _ _ _ ?_ ?_⟩
  · rw [Submodule.map_inf _ E.injective, hdeg, hker]
  · rw [← hdeg]
    ext y
    obtain ⟨x, rfl⟩ := E.surjective y
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, E.injective.eq_iff]
    refine ⟨fun ⟨z, ⟨w, hw, hwz⟩, hzx⟩ => ⟨E w, ⟨w, hw, rfl⟩, by rw [h, hwz, hzx]⟩,
      fun ⟨_, ⟨w, hw, hwE⟩, hzx⟩ => ⟨D w, ⟨w, hw, rfl⟩, E.injective ?_⟩⟩
    rw [← h]
    rw [← hwE] at hzx
    exact hzx

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  {f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {e : OrientedFrame o} {e' : OrientedFrame o'}

/-- A frame of the target pulls back to one of the source along an orientation preserving
diffeomorphism. -/
theorem exists_carries (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hf : o.Preserves o' f) (e' : OrientedFrame o') :
    ∃ e : OrientedFrame o, Carries f e e' := by
  have hb : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f x) := fun x =>
    (f.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have he := Manifold.isLocalFrameOn_mpullback_of_bijective e'.isFrame f.contMDiff hb
  exact ⟨⟨_, he, fun x => Manifold.orientation_mpullback_eq finrank_euclideanSpace_fin (hf x)
      (e'.positive (f x))⟩,
    fun x i => Manifold.mfderiv_mpullback_of_bijective (hb x) _⟩

namespace Carries

/-- Composition of pairs with the diffeomorphism as a linear equivalence. -/
def pairEquiv (_hf : Carries f e e') : Pair N ≃ₗ[ℝ] Pair M where
  toFun := pairPull f
  invFun := pairPull f.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := pairPull_symm f.symm u
  right_inv u := pairPull_symm f u

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  {P' : PerturbationFamily e'} {π : P'.Element}

/-- The eigenspaces of the shifted Hessians correspond. -/
theorem eigenspace_shiftedHessian_pull (hf : Carries f e e') (δ : ℝ) (A : Form N) (μ : ℝ) :
    SpectralFlow.eigenspace
        (shiftedHessian (hf.familyPull P') (hf.elementPull π) δ (formPull f A)) μ =
      (SpectralFlow.eigenspace (shiftedHessian P' π δ A) μ).map
        (hf.pairEquiv : Pair N →ₗ[ℝ] Pair M) := by
  refine eigenspace_toLinearPMap_map hf.pairEquiv _ _ (fun p => ?_) μ
  let U := hf.pairEquiv.prodCongr hf.pairEquiv
  have hs : {q : Pair M × Pair M | IsSmoothPair q.1 ∧ q.2 =
      hessian (hf.familyPull P') (hf.elementPull π) (formPull f A) q.1 - δ • q.1} =
      U '' {p | IsSmoothPair p.1 ∧ p.2 = hessian P' π A p.1 - δ • p.1} := by
    ext q
    obtain ⟨q, rfl⟩ := U.surjective q
    rw [U.injective.mem_set_image]
    refine and_congr (isSmoothPair_pairPull_iff f) ?_
    show pairPull f q.2 = _ - δ • pairPull f q.1 ↔ _
    rw [show (U q).1 = pairPull f q.1 from rfl, hf.hessian_pull]
    exact (hf.pairEquiv.injective.eq_iff (a := q.2) (b := hessian P' π A q.1 - δ • q.1))
  rw [hs, show ((hf.pairEquiv p.1, hf.pairEquiv p.2) : Pair M × Pair M) = U.toLinearMap p from rfl,
    ← LinearEquiv.coe_coe, ← Submodule.map_span,
    Submodule.mem_map_equiv, LinearEquiv.coe_coe, U.symm_apply_apply]

/-- Eigenvalues of the Hessian correspond. -/
theorem exists_eigenpair_pull_iff (hf : Carries f e e') (A : Form N) (μ : ℝ) :
    (∃ u, IsSmoothPair u ∧ u ≠ 0 ∧
        hessian (hf.familyPull P') (hf.elementPull π) (formPull f A) u = μ • u) ↔
      ∃ v, IsSmoothPair v ∧ v ≠ 0 ∧ hessian P' π A v = μ • v := by
  constructor
  · rintro ⟨u, hu, hu0, huμ⟩
    obtain ⟨v, rfl⟩ := hf.pairEquiv.surjective u
    exact ⟨v, (isSmoothPair_pairPull_iff f).1 hu, fun h => hu0 (by rw [h, map_zero]),
      hf.pairEquiv.injective ((hf.hessian_pull π A v).symm.trans (huμ.trans (map_smul _ μ v).symm))⟩
  · rintro ⟨v, hv, hv0, hvμ⟩
    exact ⟨hf.pairEquiv v, (isSmoothPair_pairPull_iff f).2 hv,
      fun h => hv0 (hf.pairEquiv.injective (h.trans (map_zero _).symm)),
      (hf.hessian_pull π A v).trans ((congrArg hf.pairEquiv hvμ).trans (map_smul _ μ v))⟩

/-- **Gradings correspond.** -/
theorem isGrade_pull_iff (hf : Carries f e e') (α : Form N) (i : ZMod 8) :
    IsGrade (hf.familyPull P') (hf.elementPull π) (formPull f α) i ↔ IsGrade P' π α i := by
  have hflow : ∀ δ (B : ℝ → Form N) n,
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian (hf.familyPull P') (hf.elementPull π) δ
          (formPull f (B t))) 0 1 n ↔
        SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P' π δ (B t)) 0 1 n := fun δ B n =>
    SpectralFlow.isSpectralFlow_iff_of_eigenspace_eq_map hf.pairEquiv
      fun t μ => hf.eigenspace_shiftedHessian_pull δ (B t) μ
  have hpath : ∀ B : ℝ → Form N, IsPath 0 (formPull f α) (fun t => formPull f (B t)) ↔
      IsPath 0 α B := fun B =>
    and_congr ((formPull_bijective f).1.eq_iff (b := 0))
      (and_congr ((formPull_bijective f).1.eq_iff)
        (and_congr (forall_congr' fun t => isConnection_formPull_iff f)
          (forall_congr' fun a => contMDiff_comp_snd_iff f (φ := fun q => B q.1 a q.2))))
  have hgap : ∀ δ : ℝ, (∀ (A : Form M) (μ : ℝ), A = 0 ∨ A = formPull f α → μ ≠ 0 →
      (∃ u, IsSmoothPair u ∧ u ≠ 0 ∧ hessian (hf.familyPull P') (hf.elementPull π) A u = μ • u) →
        δ < |μ|) ↔ ∀ (A : Form N) (μ : ℝ), A = 0 ∨ A = α → μ ≠ 0 →
          (∃ u, IsSmoothPair u ∧ u ≠ 0 ∧ hessian P' π A u = μ • u) → δ < |μ| := fun δ => by
    refine (formPull_bijective f).2.forall.trans (forall₂_congr fun A μ => ?_)
    rw [hf.exists_eigenpair_pull_iff, (formPull_bijective f).1.eq_iff,
      show formPull f A = 0 ↔ A = 0 from (formPull_bijective f).1.eq_iff (b := 0)]
  constructor
  · rintro ⟨δ, B, n, ⟨hδ, hδ'⟩, hB, hn, hni⟩
    obtain ⟨B, rfl⟩ : ∃ B' : ℝ → Form N, (fun t => formPull f (B' t)) = B :=
      ⟨fun t => formPull f.symm (B t), funext fun t => formPull_symm f (B t)⟩
    exact ⟨δ, B, n, ⟨hδ, (hgap δ).1 hδ'⟩, (hpath B).1 hB, (hflow δ B n).1 hn, hni⟩
  · rintro ⟨δ, B, n, ⟨hδ, hδ'⟩, hB, hn, hni⟩
    exact ⟨δ, _, n, ⟨hδ, (hgap δ).2 hδ'⟩, (hpath B).2 hB, (hflow δ B n).2 hn, hni⟩

/-- Degrees of classes correspond. -/
theorem hasDegree_pull_iff (hf : Carries f e e') (a : IrreducibleCriticalClass P' π) (j : ZMod 8) :
    HasDegree (hf.classEquiv P' π a) j ↔ HasDegree a j := by
  let F : IrreducibleCriticalPoint P' π →
      IrreducibleCriticalPoint (hf.familyPull P') (hf.elementPull π) := fun B =>
    ⟨formPull f B.1, (hf.formPull_mem_criticalSet_iff π _).2 B.2.1,
      (hf.isIrreducible_pull_iff _).2 B.2.2⟩
  have hF : Function.Surjective F := by
    rintro ⟨B, hB, hBi⟩
    obtain ⟨B, rfl⟩ := (formPull_bijective f).2 B
    exact ⟨⟨B, (hf.formPull_mem_criticalSet_iff π _).1 hB, (hf.isIrreducible_pull_iff _).1 hBi⟩,
      rfl⟩
  have hmk : ∀ B, IrreducibleCriticalClass.mk (F B) = hf.classEquiv P' π a ↔
      IrreducibleCriticalClass.mk B = a := fun B =>
    (hf.classEquiv P' π).injective.eq_iff (a := IrreducibleCriticalClass.mk B)
  have hG : ∀ B i, IsGrade (hf.familyPull P') (hf.elementPull π) (F B).1 i ↔ IsGrade P' π B.1 i :=
    fun B i => hf.isGrade_pull_iff B.1 i
  simp only [HasDegree, hF.exists, hF.forall, hmk, hG]

variable (d : OrientationData P' π)

/-- The chains along the diffeomorphism. -/
def chainEquiv (hf : Carries f e e') (P' : PerturbationFamily e') (π : P'.Element) :
    (IrreducibleCriticalClass P' π →₀ ℤ) ≃ₗ[ℤ]
      (IrreducibleCriticalClass (hf.familyPull P') (hf.elementPull π) →₀ ℤ) :=
  Finsupp.domLCongr (hf.classEquiv P' π)

/-- **The induced map commutes with the differentials.** -/
theorem chainEquiv_differential (hf : Carries f e e')
    (x : IrreducibleCriticalClass P' π →₀ ℤ) :
    differential (hf.dataPull d) (hf.chainEquiv P' π x) =
      hf.chainEquiv P' π (differential d x) := by
  set E := hf.chainEquiv P' π with hE
  suffices h : differential (hf.dataPull d) ∘ₗ E.toLinearMap =
      E.toLinearMap ∘ₗ differential d from LinearMap.congr_fun h x
  refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe, differential,
    matrixMap, hE, chainEquiv, Finsupp.domLCongr_single, Finsupp.linearCombination_single,
    one_smul]
  have hm : ∀ g : IrreducibleCriticalClass P' π → (IrreducibleCriticalClass P' π →₀ ℤ),
      Finsupp.domLCongr (M := ℤ) (R := ℤ) (hf.classEquiv P' π) (∑ᶠ b, g b) =
        ∑ᶠ b, Finsupp.domLCongr (M := ℤ) (R := ℤ) (hf.classEquiv P' π) (g b) := fun g =>
    AddEquiv.map_finsum (Finsupp.domLCongr (M := ℤ) (R := ℤ) (hf.classEquiv P' π)).toAddEquiv g
  rw [hm, ← finsum_comp_equiv (hf.classEquiv P' π)]
  exact finsum_congr fun b => by rw [hf.count_pull, Finsupp.domLCongr_single]

/-- The degree parts correspond. -/
theorem map_degreePart_pull (hf : Carries f e e') (j : ZMod 8) :
    (degreePart d j).map (hf.chainEquiv P' π).toLinearMap = degreePart (hf.dataPull d) j := by
  ext y
  obtain ⟨x, rfl⟩ := (hf.chainEquiv P' π).surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  simp only [degreePart, Finsupp.mem_supported', mem_ofPred_eq,
    (hf.classEquiv P' π).forall_congr_left]
  refine forall_congr' fun a => ?_
  simp [chainEquiv, Finsupp.domLCongr_apply, ← hf.hasDegree_pull_iff]

/-- **The diffeomorphism induces an isomorphism of homology and of its parts in each degree.** -/
theorem nonempty_homology_equiv (hf : Carries f e e') :
    Nonempty (homology d ≃+ homology (hf.dataPull d)) ∧
      ∀ j, Nonempty (gradedHomology d j ≃+ gradedHomology (hf.dataPull d) j) :=
  nonempty_homology_equiv_of_conj (hf.chainEquiv P' π) (hf.chainEquiv_differential d)
    (hf.map_degreePart_pull d)

end Carries

/-- **Invariance under orientation preserving diffeomorphisms from invariance on one manifold.**
If on `M` any two admissible choices have isomorphic homology and isomorphic parts in each degree,
then so have an admissible choice on `M` and one on `N`, when an orientation preserving
diffeomorphism joins them. -/
theorem nonempty_equiv_of_preserves [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N]
    [BorelSpace N] (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hf : o.Preserves o' f)
    (e : OrientedFrame o) (e' : OrientedFrame o') (P : PerturbationSpace e) (π : P.Element)
    (P' : PerturbationSpace e') (π' : P'.Element) (d : OrientationData P.toPerturbationFamily π)
    (d' : OrientationData P'.toPerturbationFamily π')
    (hπ' : IsAdmissible P'.toPerturbationFamily π')
    {X : ∀ {e₀ : OrientedFrame o} {Q : PerturbationFamily e₀} {ρ : Q.Element},
      OrientationData Q ρ → AddCommGrpCat}
    {X' : OrientationData P'.toPerturbationFamily π' → AddCommGrpCat}
    (hX : ∀ {e₀ : OrientedFrame o} (h : Carries f e₀ e'),
      Nonempty (X' d' ≃+ X (h.dataPull d')))
    (hinv : ∀ (e₀ : OrientedFrame o) (Q : PerturbationSpace e₀) (ρ : Q.Element)
      (c : OrientationData Q.toPerturbationFamily ρ), IsAdmissible Q.toPerturbationFamily ρ →
        Nonempty (X d ≃+ X c)) :
    Nonempty (X d ≃+ X' d') := by
  obtain ⟨e₀, h⟩ := exists_carries f hf e'
  obtain ⟨φ⟩ := hinv e₀ (h.spacePull P') (h.elementPull π') (h.dataPull d')
    ((h.isAdmissible_pull_iff π').2 hπ')
  obtain ⟨ψ⟩ := hX h
  exact ⟨φ.trans ψ.symm⟩

end FarTopology.InstantonClosed
