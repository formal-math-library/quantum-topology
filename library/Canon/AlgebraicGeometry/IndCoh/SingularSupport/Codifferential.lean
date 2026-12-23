import Canon.AlgebraicGeometry.IndCoh.Monoidal
import Canon.AlgebraicGeometry.IndCoh.ShiftedTangent
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.RingTheory.Spectrum.Prime.RingHom

universe w v u

open CategoryTheory MonoidalCategory MvPolynomial

namespace AlgebraicGeometry.QuasiSmooth

variable {k : Type u} [CommRing k]

section BaseChange

variable {σ₁ τ₁ σ₂ τ₂ : Type v} [Fintype τ₁] [Fintype σ₂] [Fintype τ₂]
  {f₁ : τ₁ → MvPolynomial σ₁ k} {f₂ : τ₂ → MvPolynomial σ₂ k} (g : ZeroLocusHom f₁ f₂)

/-- The projection `Sing(Z₂)_{Z₁} = Sing(Z₂) ×_{Z₂} Z₁ → Sing(Z₂)` on coordinate rings,
`x₂ ↦ φ(x₁)`, `y₂ ↦ y₂`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §8.1.6.
Catalogue: rt-con-singular-codifferential-morphism-artin-stacks. -/
noncomputable def singBaseChange : SingRing f₂ →ₐ[k] SingPullbackRing g :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ k _).comp
    (aeval (Sum.elim (fun i => rename Sum.inl (g.map i)) (X ∘ Sum.inr)))) fun a ha => by
  have hB (p : MvPolynomial σ₂ k) : aeval (Sum.elim (fun i => rename Sum.inl (g.map i))
      (X ∘ Sum.inr)) (rename Sum.inl p) = rename (Sum.inl : σ₁ → σ₁ ⊕ τ₂) (bind₁ g.map p) := by
    rw [aeval_rename, Sum.elim_comp_inl, rename_bind₁]; rfl
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  induction ha using Submodule.span_induction with
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul b x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · rw [hB, g.bind₁_map_eq, map_sum]
      exact Ideal.sum_mem _ fun l _ => by
        rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl ⟨l, rfl⟩))
    · simp only [map_sum, map_mul, hB, aeval_X, Sum.elim_inr, Function.comp_apply]
      exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)

end BaseChange

section Comp

variable {σ₁ τ₁ σ₂ τ₂ σ₃ τ₃ : Type v} [Fintype τ₁] [Fintype τ₂]
  {f₁ : τ₁ → MvPolynomial σ₁ k} {f₂ : τ₂ → MvPolynomial σ₂ k} {f₃ : τ₃ → MvPolynomial σ₃ k}

/-- The identity `Z → Z` of a derived zero locus: `x ↦ x`, `e ↦ e`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §8.1.6.
Catalogue: rt-con-singular-codifferential-morphism-artin-stacks. -/
noncomputable def ZeroLocusHom.id (f : τ₁ → MvPolynomial σ₁ k) : ZeroLocusHom f f := by
  classical
  exact ⟨X, fun j l => if j = l then 1 else 0, fun j => by
    rw [bind₁_X_left, AlgHom.id_apply]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]⟩

/-- The composite `h ∘ g : Z₁ → Z₃` of maps of derived zero loci: `x₃ ↦ φ_g(φ_h(x₃))` and
`e₃ⱼ ↦ ∑ₘ φ_g(c^h_{jm}) ∑ₗ c^g_{ml} e₁ₗ` (the matrix product, `c^h` pulled back along `φ_g`).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §8.1.6.
Catalogue: rt-con-singular-codifferential-morphism-artin-stacks. -/
noncomputable def ZeroLocusHom.comp (h : ZeroLocusHom f₂ f₃) (g : ZeroLocusHom f₁ f₂) :
    ZeroLocusHom f₁ f₃ where
  map i := bind₁ g.map (h.map i)
  coeff j l := ∑ m, bind₁ g.map (h.coeff j m) * g.coeff m l
  bind₁_map_eq j := by
    rw [← bind₁_bind₁, h.bind₁_map_eq, map_sum]
    simp only [map_mul, g.bind₁_map_eq, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm

/-- The base change `Sing(h)_{Z₁} : Sing(Z₃)_{Z₁} → Sing(Z₂)_{Z₁}` of the singular codifferential
`Sing(h) : Sing(Z₃)_{Z₂} → Sing(Z₂)` of `h : Z₂ → Z₃` along `g : Z₁ → Z₂`, on coordinate rings
`SingPullbackRing g → SingPullbackRing (h.comp g)`: `x₁ ↦ x₁`, `y₂ₘ ↦ ∑ⱼ φ_g(c^h_{jm}) y₃ⱼ`
(it respects the pulled-back Jacobian relations by the chain rule). The functoriality
`Sing(h ∘ g) = Sing(g) ∘ Sing(h)_{Z₁}` reads
`singCodiff (h.comp g) = (h.singCodiffBaseChange g).comp (singCodiff g)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §8.1.6.
Catalogue: rt-con-singular-codifferential-morphism-artin-stacks. -/
noncomputable def ZeroLocusHom.singCodiffBaseChange [Fintype σ₂] [Fintype σ₃] [Fintype τ₃]
    (h : ZeroLocusHom f₂ f₃) (g : ZeroLocusHom f₁ f₂) :
    SingPullbackRing g →ₐ[k] SingPullbackRing (h.comp g) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ k _).comp (aeval (Sum.elim (X ∘ Sum.inl)
    fun m => ∑ j, rename Sum.inl (bind₁ g.map (h.coeff j m)) * X (Sum.inr j)))) fun a ha => by
  classical
  have hA (p : MvPolynomial σ₁ k) : aeval (Sum.elim (X ∘ Sum.inl) fun m =>
      ∑ j, rename Sum.inl (bind₁ g.map (h.coeff j m)) * X (Sum.inr j)) (rename Sum.inl p) =
      rename (Sum.inl : σ₁ → σ₁ ⊕ τ₃) p := by
    rw [aeval_rename, Sum.elim_comp_inl, ← rename_eq_aeval]
  have chain (p : MvPolynomial σ₃ k) (i : σ₂) :
      pderiv i (bind₁ h.map p) = ∑ n, bind₁ h.map (pderiv n p) * pderiv i (h.map n) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [algHom_C, algebraMap_eq, derivation_C, map_zero, zero_mul, Finset.sum_const_zero]
    | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
    | mul_X p n hp =>
      simp only [map_mul, bind₁_X_right, Derivation.leibniz, smul_eq_mul, map_add, hp, pderiv_X,
        Pi.single_apply, apply_ite (bind₁ h.map), map_zero, mul_ite, mul_one, mul_zero,
        add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
  have key (i : σ₂) (j : τ₃) : ∑ m, h.coeff j m * pderiv i (f₂ m) = ∑ n, bind₁ h.map
      (pderiv n (f₃ j)) * pderiv i (h.map n) - ∑ m, f₂ m * pderiv i (h.coeff j m) := by
    rw [← chain, h.bind₁_map_eq, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    ring
  let F : MvPolynomial σ₂ k →+* SingPullbackRing (h.comp g) :=
    ((Ideal.Quotient.mk _).comp (rename Sum.inl).toRingHom).comp (bind₁ g.map).toRingHom
  have hF (p : MvPolynomial σ₂ k) : Ideal.Quotient.mk (singPullbackIdeal (h.comp g))
      (rename Sum.inl (bind₁ g.map p)) = F p := rfl
  have hF0 (m : τ₂) : F (f₂ m) = 0 := by
    rw [← hF, Ideal.Quotient.eq_zero_iff_mem, g.bind₁_map_eq, map_sum]
    exact Ideal.sum_mem _ fun l _ => by
      rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl ⟨l, rfl⟩))
  have hFn (n : σ₃) : ∑ j, F (bind₁ h.map (pderiv n (f₃ j))) *
      Ideal.Quotient.mk (singPullbackIdeal (h.comp g)) (X (Sum.inr j)) = 0 := by
    have hm : (∑ j, rename Sum.inl (bind₁ (fun i => bind₁ g.map (h.map i)) (pderiv n (f₃ j))) *
        X (Sum.inr j) : MvPolynomial (σ₁ ⊕ τ₃) k) ∈ singPullbackIdeal (h.comp g) :=
      Ideal.subset_span (Or.inr ⟨n, rfl⟩)
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hm
    simpa only [map_sum, map_mul, ← hF, bind₁_bind₁] using hm
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  induction ha using Submodule.span_induction with
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul b x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
  | mem x hx =>
  rcases hx with ⟨l, rfl⟩ | ⟨i, rfl⟩
  · rw [hA]; exact Ideal.subset_span (Or.inl ⟨l, rfl⟩)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp only [map_sum, map_mul, hA, aeval_X, Sum.elim_inr, hF]
  calc _ = ∑ j, F (∑ m, h.coeff j m * pderiv i (f₂ m)) *
        Ideal.Quotient.mk (singPullbackIdeal (h.comp g)) (X (Sum.inr j)) := by
        simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ n, F (pderiv i (h.map n)) * ∑ j, F (bind₁ h.map (pderiv n (f₃ j))) *
        Ideal.Quotient.mk (singPullbackIdeal (h.comp g)) (X (Sum.inr j)) := by
        simp only [key, map_sub, map_sum, map_mul, hF0, zero_mul, Finset.sum_const_zero, sub_zero,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := Finset.sum_eq_zero fun n _ => by rw [hFn n, mul_zero]

end Comp

variable {σ τ : Type v} [Fintype τ] (f : τ → MvPolynomial σ k)

/-- The `𝔾_m`-equivariant closed embedding `Sing(Z) ↪ cl(V* × Z)` for the global complete
intersection `Z = 𝔸^σ ×_{𝔸^τ} {0}` (`V = k^τ` the tangent space of `𝔸^τ` at `0`): on coordinate
rings, the quotient `k[x_σ, y_τ]/(f) ↠ 𝒪(Sing Z)` by the Jacobian relations, `y` of weight `1`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §2.3.5, equation (2.1).
Catalogue: rt-con-embedding-singular-support-global-complete-intersection. -/
noncomputable def singEmbedding :
    (MvPolynomial (σ ⊕ τ) k ⧸ Ideal.span (Set.range fun j => rename Sum.inl (f j))) →ₐ[k]
      SingRing f :=
  Ideal.Quotient.factorₐ k (Ideal.span_mono Set.subset_union_left)

end AlgebraicGeometry.QuasiSmooth

namespace AlgebraicGeometry

/-- For `Y` conical Zariski-closed in `Sing(Z) = Spec A` (`A` graded by `𝔾_m`-weight) containing
the zero section `V(A₊)`, `Y' = (Y - {0} × U)/𝔾_m ⊆ Proj A = (Sing Z - 0)/𝔾_m`, the singular
locus of `H'`: the relevant homogeneous primes in `Y`, each the cone over a point of `Proj A`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §H.2.5.
Catalogue: rt-con-correspondence-between-zero-section-containing-conical-close. -/
def conicalToProj {A : Type u} [CommRing A] (𝒜 : ℕ → AddSubgroup A) [GradedRing 𝒜]
    (Y : Set (PrimeSpectrum A)) : Set (ProjectiveSpectrum 𝒜) :=
  {x | (⟨x.asHomogeneousIdeal.toIdeal, x.isPrime⟩ : PrimeSpectrum A) ∈ Y}

/-- The correspondence `Y ↦ Y'` on its domain: conical Zariski-closed `Y ⊆ Spec A` containing
the zero section `V(A₊)`, to (closed) subsets `Y' ⊆ Proj A = (Sing Z - 0)/𝔾_m`, the singular
locus of `H'`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §H.2.5.
Catalogue: rt-con-correspondence-between-zero-section-containing-conical-close. -/
def conicalClosedToProj {A : Type u} [CommRing A] (𝒜 : ℕ → AddSubgroup A) [GradedRing 𝒜]
    (Y : {Y : Set (PrimeSpectrum A) // PrimeSpectrum.IsConicalClosed 𝒜 Y ∧
      PrimeSpectrum.zeroLocus (HomogeneousIdeal.irrelevant 𝒜 : Set A) ⊆ Y}) :
    Set (ProjectiveSpectrum 𝒜) :=
  conicalToProj 𝒜 Y.1

variable {k : Type u} [Field k] {σ : Type v}

/-- The conormal `N_y = {dg_y | g ∈ I} ⊆ T*_y 𝔸^σ = k^σ` of `Y = V(I) ⊆ 𝔸^σ` at `y ∈ Y(k)`,
the kernel of `dj* : T*_y 𝔸^σ ↠ T*_y Y = m_y/m_y²` (`σ` finite: `Y` of finite type, so that
`k^σ = m_y/m_y²` is the cotangent space of `𝔸^σ`).
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support, §E.6.4.
Catalogue: rt-con-singular-support. -/
def conormal [Finite σ] (I : Ideal (MvPolynomial σ k)) (y : σ → k) : Submodule k (σ → k) :=
  Submodule.span k {ν | ∃ g ∈ I, ν = fun i => eval y (pderiv i g)}

/-- The sheaf functors of a geometric point `ι_M : Spec k → Bun_n` between `D(pt)` and
`D(Bun_n)`: `ι^* ⊣ ι_*` and `ι_! ⊣ ι^!`; `ι_! ≠ ι_*`, `ι_M` not being a closed embedding.
See more: Gaitsgory, On a vanishing conjecture appearing in the geometric Langlands correspondence,
§1.4, prose.
Catalogue: rt-con-object-m-geometric-point-m. -/
structure PointInclusionFunctors (Dpt : Type u) [Category.{v} Dpt] (D : Type w) [Category.{v} D]
    where
  /-- `ι^*`. -/ upperStar : D ⥤ Dpt
  /-- `ι_*`. -/ lowerStar : Dpt ⥤ D
  /-- `ι_!`. -/ lowerShriek : Dpt ⥤ D
  /-- `ι^!`. -/ upperShriek : D ⥤ Dpt
  /-- `ι^* ⊣ ι_*`. -/ adjStar : upperStar ⊣ lowerStar
  /-- `ι_! ⊣ ι^!`. -/ adjShriek : lowerShriek ⊣ upperShriek

/-- `δ_M = (ι_M)_!(ℚ_ℓ) ∈ D(Bun_n)`, `ℚ_ℓ` the unit of `D(pt)`.
See more: Gaitsgory, On a vanishing conjecture appearing in the geometric Langlands correspondence,
§1.4, prose.
Catalogue: rt-con-object-m-geometric-point-m. -/
def PointInclusionFunctors.delta {Dpt : Type u} [Category.{v} Dpt] [MonoidalCategory Dpt]
    {D : Type w} [Category.{v} D] (P : PointInclusionFunctors Dpt D) : D :=
  P.lowerShriek.obj (𝟙_ Dpt)

end AlgebraicGeometry
