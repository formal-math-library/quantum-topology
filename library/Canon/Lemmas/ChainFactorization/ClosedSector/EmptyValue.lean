/-
The homology of an h-split functor at an empty object.
-/
import Canon.ChainFactorization.TCFT
import Canon.Lemmas.ChainFactorization.CellularUnion.Identifications
import Canon.Lemmas.ChainFactorization.ClosedSector.GradedHomology

/-!
# The value of an h-split functor at an empty object

At an object `e` whose self-braiding is the identity the comparison map makes `x ⊗ z` and `z ⊗ x`
homologous for every cycle `x` of degree zero and every cycle `z`.  Over a field two functionals
that vanish on boundaries then show that `z` is a multiple of `x` modulo boundaries, unless `x` is
a boundary.  So the homology at `e` is that of the ground field as soon as it is not zero in
degree zero.

* `ChainFactorization.ClosedSector.exists_generator_of_not_exactAt`: the generator.
* `ChainFactorization.ClosedSector.braiding_closedCircles_zero`,
  `ChainFactorization.ClosedSector.braiding_emptyOpen`: the hypothesis at the empty boundary type.
-/

universe u

noncomputable section

namespace ChainFactorization.ClosedSector

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct

variable {K : Type u} [Field K] [CharZero K]
  {B : Type u} [Category.{u} B] [Preadditive B] [Linear K B]
  [ChainDGCategory K B] [DGSymmetricMonoidalCategory K B] {M : LeftModule.{u, u, u, u} K B} {e : B}

/-- Where the braiding is the identity, the comparison map is symmetric in an element of degree
zero. -/
theorem μ_comm_of_mem_zero (hb : (braiding e e).hom = 𝟙 (tensorObj e e)) {x : M.obj e}
    (hx : x ∈ M.deg e 0) (y : M.obj e) : M.μ e e (x ⊗ₜ y) = M.μ e e (y ⊗ₜ x) := by
  classical
  let := M.decomposition e
  induction y using DirectSum.Decomposition.inductionOn (ℳ := M.deg e) with
  | zero => simp
  | @homogeneous q m =>
    have h := M.μ_braiding hx m.2
    rwa [hb, M.act_id, zero_mul, Int.negOnePow_zero, one_smul] at h
  | add m m' hm hm' => rw [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, map_add, hm,
      hm']

/-- **A cycle of degree zero that is no boundary generates the homology**, where the braiding is
the identity and the functor is h-split. -/
theorem isHomologyIso_toSpanSingleton (hM : IsHSplit M)
    (hb : (braiding e e).hom = 𝟙 (tensorObj e e)) {x : M.obj e} (hx : x ∈ M.deg e 0)
    (hdx : M.d e x = 0) (hne : x ∉ LinearMap.range (M.d e)) :
    IsHomologyIso (0 : K →ₗ[K] K) (M.d e) (LinearMap.toSpanSingleton K (M.obj e) x) := by
  obtain ⟨φ, hφx, hφ⟩ := Submodule.exists_le_ker_of_notMem hne
  refine ⟨LinearMap.ext_ring (by simp [hdx]), fun r _ hr => ?_, fun z hz => ⟨φ z / φ x, rfl, ?_⟩⟩
  · have h : r * φ x = 0 := by simpa using hφ hr
    exact ⟨0, by simp [(mul_eq_zero.1 h).resolve_right hφx]⟩
  by_contra hbd
  obtain ⟨ψ, hψ, hψd⟩ := Submodule.exists_le_ker_of_notMem hbd
  have hcyc : tensorD M.toComplexFamily M.toComplexFamily e e (x ⊗ₜ z - z ⊗ₜ x) = 0 := by
    rw [map_sub, tensorD_tmul _ _ hx]
    simp [tensorD, hdx, hz]
  obtain ⟨w, hw⟩ := (hM e e).2.1 _ hcyc
    (by rw [map_sub, μ_comm_of_mem_zero hb hx, sub_self]; exact zero_mem _)
  let F : M.obj e ⊗[K] M.obj e →ₗ[K] K := LinearMap.mul' K K ∘ₗ TensorProduct.map φ ψ
  have hF : F ∘ₗ tensorD M.toComplexFamily M.toComplexFamily e e = 0 :=
    TensorProduct.ext' fun a b => by
      have ha : φ (M.d e a) = 0 := hφ ⟨a, rfl⟩
      have hb' : ψ (M.d e b) = 0 := hψd ⟨b, rfl⟩
      simp [F, tensorD, ha, hb']
  have h : φ x * ψ z - φ z * ψ x = 0 := by
    simpa [F, hw] using LinearMap.congr_fun hF w
  refine hψ ?_
  rw [map_sub, LinearMap.toSpanSingleton_apply, map_smul, smul_eq_mul]
  field_simp
  linear_combination h

/-- Where the braiding is the identity, an h-split functor with nonzero homology in degree zero
has the homology of the ground field. -/
theorem exists_generator_of_not_exactAt (hM : IsHSplit M)
    (hb : (braiding e e).hom = 𝟙 (tensorObj e e)) (h : ¬ (valueComplex M e).ExactAt 0) :
    ∃ x ∈ M.deg e 0,
      IsHomologyIso (0 : K →ₗ[K] K) (M.d e) (LinearMap.toSpanSingleton K (M.obj e) x) := by
  by_contra hno
  push Not at hno
  refine h ((HomologicalComplex.exactAt_iff_isZero_homology _ _).2 ?_)
  obtain ⟨i⟩ := nonempty_valueComplex_homology_iso (E := M) e 0
  refine Limits.IsZero.of_iso ?_ i
  have : Subsingleton (homology M.toComplexFamily e 0) := by
    refine subsingleton_of_forall_eq 0 fun q => ?_
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    refine (Submodule.Quotient.mk_eq_zero _).2 (mem_boundaries.2 ?_)
    obtain ⟨hz₀, hdz⟩ := Submodule.mem_inf.1 hz
    by_contra hno'
    refine hno z hz₀ (isHomologyIso_toSpanSingleton hM hb hz₀ hdz fun ⟨w, hw⟩ => hno'
      ⟨degreePart M.toComplexFamily e (0 + 1) w, degreePart_mem _ _, ?_⟩)
    rw [d_degreePart, hw, degreePart_of_mem hz₀, if_pos rfl]
  exact ModuleCat.isZero_of_subsingleton _

variable (K) (d : ℤ) (L : Type u)

/-- The empty boundary type commutes with itself by the identity. -/
theorem braiding_closedCircles_zero :
    (braiding (closedCircles K d L 0) (closedCircles K d L 0)).hom = 𝟙 _ :=
  (congrArg (fun e => (OpenClosed.relabelIso (K := K) (d := d) e).hom)
    (BoundaryIso.ext_apply (f := BoundaryIso.refl _) (fun c => c.elim0) fun o => o.elim0)).trans
      surfaceRelabel_refl

/-- The empty open boundary type commutes with itself by the identity. -/
theorem braiding_emptyOpen :
    (braiding (emptyOpen K d L) (emptyOpen K d L)).hom = 𝟙 _ :=
  InducedCategory.hom_ext (braiding_closedCircles_zero K d L)

end ChainFactorization.ClosedSector
