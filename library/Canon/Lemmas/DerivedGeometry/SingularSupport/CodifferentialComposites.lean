import Canon.Lemmas.DerivedGeometry.SingularSupport.CodifferentialValue
import Canon.Lemmas.DerivedGeometry.SingularSupport.RelatedCombinations

/-!
# Existence, uniqueness and composites of values of the singular codifferential

Along a map of semifree algebras with quasi-smooth source, of finite type on `H₀`, the singular
codifferential has exactly one value at each point of the singularities of the source, and the
values along a composite are those along any map homotopic to it.

## Main results

* `DerivedGeometry.DG.isCodifferentialValue_id_iff`: values along the identity;
* `DerivedGeometry.DG.existsUnique_isCodifferentialValue`: existence and uniqueness;
* `DerivedGeometry.DG.IsCodifferentialValue.comp`: composites, up to homotopy.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.DG

open DGModule

variable {k : Type u} [CommRing k] {R R' R'' : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
  [Fact (IsSemifree R')] [Fact (IsSemifree R'')] {φ : R ⟶ R'} {ψ : R' ⟶ R''} {χ : R ⟶ R''}
  {K K' K'' : Type u} [CommRing K] [CommRing K'] [CommRing K''] {γ : K →+* K'} {γ' : K' →+* K''}
  {ev : R.zeroHomology →+* K} {ev' : R'.zeroHomology →+* K'} {ev'' : R''.zeroHomology →+* K''}
  {B : singularityFunctionals ev} {B' : singularityFunctionals ev'}
  {B'' : singularityFunctionals ev''}

/-- The value on the image of a combination of classes. -/
theorem IsCodifferentialValue.apply_eq_sum (h : IsCodifferentialValue φ γ B B') {m : ℕ}
    {b : Fin m → zeroCycles R'} {ξ : Fin m → DegreeTwoClass R} {ξ' : DegreeTwoClass R'}
    (hξ : IsRelatedCombination φ b ξ ξ') :
    B'.1 ξ' = ∑ i, ev' (R'.toZeroHomology (b i)) * γ (B.1 (ξ i)) := by
  obtain ⟨x, hx, hB, hB'⟩ := h
  rw [← hB', singularCodifferential_ι_eq_sum hξ, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hx, hB]

variable [Algebra ℚ k]

/-- Along the identity the value of a functional is the functional followed by `γ`. -/
theorem isCodifferentialValue_id_iff {ev' : R.zeroHomology →+* K'}
    {B' : singularityFunctionals ev'} :
    IsCodifferentialValue (𝟙 R) γ B B' ↔ ∀ ξ, B'.1 ξ = γ (B.1 ξ) := by
  have h (ξ : DegreeTwoClass R) : tangentClassMap (𝟙 R) ξ = pullbackClass (𝟙 R) ξ := by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective ξ
    exact (isRelatedClass_iff_tangentClassMap _).1
      (isRelatedClass_of_cycles (𝟙 R) g g (zero_mem _) fun a => (add_zero _).symm)
  have h' (ξ : DegreeTwoClass R) :
      pullbackClass (𝟙 R) ξ = (show DegreeTwoClassAlong (𝟙 R) from ξ) := by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective ξ
    rfl
  refine isCodifferentialValue_iff.trans ⟨fun ⟨l, _, hl, hl'⟩ ξ => by rw [← hl', h, hl], fun hB =>
    ⟨B'.1, fun c ξ => Eq.trans (congrArg B'.1 ?_) (B'.2 c ξ),
      fun ξ => (congrArg B'.1 (h' ξ)).trans (hB ξ), fun ξ => congrArg B'.1 ((h ξ).trans (h' ξ))⟩⟩
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  rfl

variable [IsNoetherianRing k] [Algebra.FiniteType k R.zeroHomology]
  (hR : IsQuasiSmoothAlgebra ⟨R, Fact.out⟩)

include hR

/-- **A quasi-smooth algebra has one value of the singular codifferential at each point.** -/
theorem existsUnique_isCodifferentialValue (hev : ∀ r, γ (ev r) = ev' (zeroHomologyMap φ r))
    (B : singularityFunctionals ev) :
    ∃! B' : singularityFunctionals ev', IsCodifferentialValue φ γ B B' := by
  obtain ⟨l, hl, hlB⟩ := exists_extension_pullbackClass Fact.out Fact.out hR ev'
    (γ.toAddMonoidHom.comp B.1) fun r ξ =>
      (congrArg γ (B.2 r ξ)).trans ((map_mul γ _ _).trans (congrArg (· * _) (hev r)))
  let B' : singularityFunctionals ev' := ⟨l.comp (tangentClassMap φ).toAddMonoidHom, fun r ξ =>
    (congrArg l (map_smul (tangentClassMap φ) r ξ)).trans (hl r _)⟩
  have h : IsCodifferentialValue φ γ B B' :=
    isCodifferentialValue_iff.2 ⟨l, hl, hlB, fun _ => rfl⟩
  refine ⟨_, h, fun B' h' => Subtype.ext (AddMonoidHom.ext fun ξ' => ?_)⟩
  obtain ⟨m, b, ξ, hξ⟩ := exists_isRelatedCombination Fact.out Fact.out hR φ ξ'
  exact (h'.apply_eq_sum hξ).trans (h.apply_eq_sum hξ).symm

variable {H : R ⟶ PathForms.obj R''} (h₀ : H ≫ PathForms.eval R'' 0 = φ ≫ ψ)
  (h₁ : H ≫ PathForms.eval R'' 1 = χ)

include h₀ h₁

/-- Combinations of classes compose, up to homotopy. -/
theorem tangentClassMap_eq_sum_sum {m : ℕ} {b' : Fin m → zeroCycles R''}
    {ξ' : Fin m → DegreeTwoClass R'} {ξ'' : DegreeTwoClass R''}
    (h' : IsRelatedCombination ψ b' ξ' ξ'') {n : Fin m → ℕ} {b : ∀ s, Fin (n s) → zeroCycles R'}
    {ξ : ∀ s, Fin (n s) → DegreeTwoClass R} (h : ∀ s, IsRelatedCombination φ (b s) (ξ s) (ξ' s)) :
    tangentClassMap χ ξ'' = ∑ σ : Σ s, Fin (n s), (R''.toZeroHomology (b' σ.1) *
      mapZeroHomology ψ (R'.toZeroHomology (b σ.1 σ.2))) • pullbackClass χ (ξ σ.1 σ.2) := by
  obtain ⟨GR⟩ := FreeGenerators.nonempty_of_isSemifree (Fact.out : IsSemifree R)
  obtain ⟨GR'⟩ := FreeGenerators.nonempty_of_isSemifree (Fact.out : IsSemifree R')
  obtain ⟨GR''⟩ := FreeGenerators.nonempty_of_isSemifree (Fact.out : IsSemifree R'')
  have : IsNoetherianRing R.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨_, x, hx⟩ := exists_surjective_classMap (A := R)
  obtain ⟨e, f⟩ := (isQuasiSmoothAlgebra_iff GR).1 hR
  refine valueHom_injective (GB := GR'') e (Amplitude.exists_contraction GR x hx e f) ?_
  obtain ⟨g'', rfl⟩ := QuotientAddGroup.mk_surjective ξ''
  choose g' hg' using fun s => QuotientAddGroup.mk_surjective (ξ' s)
  choose g hg using fun s r => QuotientAddGroup.mk_surjective (ξ s r)
  obtain rfl : (fun s => homClass (g' s)) = ξ' := funext hg'
  obtain rfl : (fun s r => homClass (g s r)) = ξ := funext fun s => funext (hg s)
  have i' := (valueHom_tangentClassMap_eq_iff GR' GR'' ψ b' g' g'').1
    (congrArg (valueHom GR' GR'' ψ) h')
  have i := IsImageValues.sum_mul Finset.univ (fun s => R''.toZeroHomology (b' s)) fun s =>
    ((valueHom_tangentClassMap_eq_iff GR GR' φ (b s) (g s) (g' s)).1
      (congrArg (valueHom GR GR' φ) (h s))).map ψ
  rw [Category.id_comp, ← Category.comp_id ψ] at i
  have j := i.trans i'
  rw [← h₀] at j
  obtain ⟨θ, hθ⟩ := h₁ ▸ IsImageValues.of_eval (w := 1)
    (linearCombination_classValue_linearD GR'' g'') j
  have hH : mapZeroHomology χ = mapZeroHomology (φ ≫ ψ) := by
    rw [← h₀, ← h₁]
    exact mapZeroHomology_eval GR'' GR H
  have key := valueHom_sum_smul_pullbackClass (GA := GR) (GB := GR'') (f := χ) Finset.univ
    (fun σ : Σ s, Fin (n s) => R''.toZeroHomology (b' σ.1) *
      mapZeroHomology ψ (R'.toZeroHomology (b σ.1 σ.2))) fun σ => g σ.1 σ.2
  refine (key.trans ((Submodule.Quotient.eq (trivialValues GR χ)).2 ⟨θ, fun l hl => ?_⟩)).symm
  have h := hθ l hl
  rw [Category.comp_id, evalValues_id, ← classValue_comp_differentialsMap] at h
  refine (Pi.sub_apply _ _ l).trans ((congrArg₂ HSub.hSub ?_ rfl).trans h)
  simp only [Fintype.sum_sigma, map_sum, map_mul, Finset.mul_sum, hH, mapZeroHomology_comp_apply,
    mul_assoc]

/-- **Values of the codifferential compose**: those along `φ` and then `ψ` are values along each map
homotopic to the composite. -/
theorem IsCodifferentialValue.comp [Algebra.FiniteType k R'.zeroHomology]
    (hR' : IsQuasiSmoothAlgebra ⟨R', Fact.out⟩) (hev : ∀ r, γ (ev r) = ev' (zeroHomologyMap φ r))
    (hev' : ∀ r, γ' (ev' r) = ev'' (zeroHomologyMap ψ r)) (h : IsCodifferentialValue φ γ B B')
    (h' : IsCodifferentialValue ψ γ' B' B'') : IsCodifferentialValue χ (γ'.comp γ) B B'' := by
  obtain ⟨GR⟩ := FreeGenerators.nonempty_of_isSemifree (Fact.out : IsSemifree R)
  obtain ⟨GR''⟩ := FreeGenerators.nonempty_of_isSemifree (Fact.out : IsSemifree R'')
  have hH : ∀ r, zeroHomologyMap χ r = zeroHomologyMap ψ (zeroHomologyMap φ r) := fun r => by
    simp only [← mapZeroHomology_eq_zeroHomologyMap, ← mapZeroHomology_comp_apply, ← h₀, ← h₁,
      mapZeroHomology_eval GR'' GR H]
  obtain ⟨B₀, hB₀, -⟩ := existsUnique_isCodifferentialValue (φ := χ) (γ := γ'.comp γ) (ev' := ev'')
    hR (fun r => by rw [hH, ← hev', ← hev]; rfl) B
  suffices B₀ = B'' from this ▸ hB₀
  refine Subtype.ext (AddMonoidHom.ext fun ξ'' => ?_)
  obtain ⟨m, b', ξ', h₂⟩ := exists_isRelatedCombination Fact.out Fact.out hR' ψ ξ''
  choose n b ξ h₃ using fun s => exists_isRelatedCombination Fact.out Fact.out hR φ (ξ' s)
  obtain ⟨L, hL, hLB, hL'⟩ := isCodifferentialValue_iff.1 hB₀
  rw [← hL', tangentClassMap_eq_sum_sum hR h₀ h₁ h₂ h₃, map_sum, h'.apply_eq_sum h₂,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h.apply_eq_sum (h₃ s), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hL, hLB, map_mul, map_mul, hev', mapZeroHomology_eq_zeroHomologyMap, mul_assoc]
  rfl

end DerivedGeometry.DG
