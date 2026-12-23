/-
The Johnson filtration of a closed surface as kernels of outer representations.
-/
import Canon.Surface.JohnsonFiltration

/-!
# The Johnson filtration as kernels of outer representations

For a closed surface Morita, Sakasai and Suzuki define `M_g(k)` as the kernel of the homomorphism
`ρ_k` of the mapping class group to the outer automorphism group of the `k`-th nilpotent quotient
`N_k = π ⧸ Γ_{k+1} π` of the fundamental group.  The library's `Surface.outerJohnsonFiltration`
asks for a representative and a path along which it acts trivially on `N_k`.  The two agree.

## Main results

* `Checks.OuterJohnsonKernel.rho`: the homomorphism `ρ_k`.
* `Checks.OuterJohnsonKernel.rho_mk`: it is given by the induced automorphisms, along any path.
* `Checks.OuterJohnsonKernel.ker_rho`: its kernel is the `k`-th term of the filtration.
-/

open scoped Manifold ContDiff
open Surface

noncomputable section

namespace Checks.OuterJohnsonKernel

section Group

variable {G : Type*} [Group G]

/-- An automorphism maps each term of the lower central series onto itself. -/
theorem map_lowerCentralSeries (θ : MulAut G) (k : ℕ) :
    ((⊤ : Subgroup G).lowerCentralSeries k).map (θ : G →* G) =
      (⊤ : Subgroup G).lowerCentralSeries k := by
  rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ θ.surjective]

/-- The automorphism of the nilpotent quotient `G ⧸ Γ_{k+1} G` induced by one of `G`. -/
def quotientAut (k : ℕ) : MulAut G →* MulAut (G ⧸ (⊤ : Subgroup G).lowerCentralSeries k) where
  toFun θ := QuotientGroup.congr _ _ θ (map_lowerCentralSeries θ k)
  map_one' := by
    ext y
    induction y using QuotientGroup.induction_on
    rfl
  map_mul' θ η := by
    ext y
    induction y using QuotientGroup.induction_on
    rfl

/-- The induced automorphism on the class of an element. -/
theorem quotientAut_mk (k : ℕ) (θ : MulAut G) (g : G) :
    quotientAut k θ (QuotientGroup.mk g) = QuotientGroup.mk (θ g) := rfl

/-- A conjugation induces a conjugation. -/
theorem quotientAut_conj (k : ℕ) (g : G) :
    quotientAut k (MulAut.conj g) = MulAut.conj (QuotientGroup.mk g) := by
  ext y
  induction y using QuotientGroup.induction_on
  rfl

/-- An automorphism acts trivially on the nilpotent quotient if the induced one is trivial. -/
theorem map_eq_id_iff (k : ℕ) (θ : MulAut G) :
    QuotientGroup.map _ _ θ.toMonoidHom (Group.lowerCentralSeries_le_comap _ k) =
      MonoidHom.id _ ↔ quotientAut k θ = 1 :=
  ⟨fun h => MulEquiv.ext fun y => by
    induction y using QuotientGroup.induction_on with
    | H y => exact DFunLike.congr_fun h (QuotientGroup.mk y),
  fun h => MonoidHom.ext fun y => by
    induction y using QuotientGroup.induction_on with
    | H y => exact DFunLike.congr_fun h (QuotientGroup.mk y)⟩

/-- A conjugation is trivial as an outer automorphism. -/
theorem mk_conj (g : G) : (QuotientGroup.mk (MulAut.conj g) : OuterMulAut G) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (MonoidHom.mem_range.2 ⟨g, rfl⟩)

end Group

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [PathConnectedSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (x₀ : S) (k : ℕ)

/-- The outer automorphism of `N_k` induced by a homeomorphism along a path. -/
def outerClass (f : S ≃ₜ S) (γ : Path (f x₀) x₀) :
    OuterMulAut (FundamentalGroup.Concat S x₀ ⧸
      (⊤ : Subgroup (FundamentalGroup.Concat S x₀)).lowerCentralSeries k) :=
  QuotientGroup.mk (quotientAut k (f.mulAutFundamentalGroup γ))

omit [PathConnectedSpace S] in
/-- The path does not matter. -/
theorem outerClass_eq (f : S ≃ₜ S) (γ γ' : Path (f x₀) x₀) :
    outerClass x₀ k f γ = outerClass x₀ k f γ' := by
  rw [outerClass, Homeomorph.mulAutFundamentalGroup_change_path f γ γ', map_mul, quotientAut_conj,
    QuotientGroup.mk_mul, mk_conj, one_mul, outerClass]

omit [PathConnectedSpace S] in
/-- A composite induces the product. -/
theorem outerClass_mul (f g : S ≃ₜ S) (γ : Path (f x₀) x₀) (δ : Path (g x₀) x₀)
    (η : Path ((f * g) x₀) x₀) :
    outerClass x₀ k (f * g) η = outerClass x₀ k f γ * outerClass x₀ k g δ :=
  (outerClass_eq x₀ k (f * g) η ((δ.map f.continuous).trans γ)).trans
    (congrArg QuotientGroup.mk ((congrArg (quotientAut k)
      (Homeomorph.mulAutFundamentalGroup_comp f g γ δ)).trans (map_mul _ _ _)))

omit [PathConnectedSpace S] in
/-- The identity induces the identity. -/
theorem outerClass_one (γ : Path ((1 : S ≃ₜ S) x₀) x₀) : outerClass x₀ k 1 γ = 1 := by
  have h := outerClass_mul x₀ k 1 1 γ γ (by rw [mul_one]; exact γ)
  rw [outerClass_eq x₀ k (1 * 1) _ γ] at h
  exact left_eq_mul.1 h

/-- **The homomorphism `ρ_k`** of the mapping class group to the outer automorphism group of the
`k`-th nilpotent quotient of the fundamental group. -/
def rho : Mod o (∅ : Set S) →* OuterMulAut (FundamentalGroup.Concat S x₀ ⧸
    (⊤ : Subgroup (FundamentalGroup.Concat S x₀)).lowerCentralSeries k) :=
  QuotientGroup.lift (smoothIsotopicToOne o (∅ : Set S))
    (MonoidHom.mk' (fun f => outerClass x₀ k (f : S ≃ₜ S) (PathConnectedSpace.somePath _ _))
      fun f g => outerClass_mul x₀ k (f : S ≃ₜ S) g _ _ _)
    fun f hf => by
      obtain ⟨F, -, hs, h0, h1⟩ := mem_smoothIsotopicToOne.1 hf
      have hc : Continuous fun p : ℝ × S => F p.1 p.2 := hs.continuous
      let Φ : ContinuousMap.Homotopy ((f : S ≃ₜ S) : C(S, S)) ((1 : S ≃ₜ S) : C(S, S)) :=
        { toFun := fun p => F (p.1 : ℝ) p.2
          continuous_toFun :=
            hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
          map_zero_left := fun x => by simp [h0]
          map_one_left := fun x => by simp [h1] }
      have h := Homeomorph.mulAutFundamentalGroup_of_homotopy Φ (Path.refl x₀)
      exact (outerClass_eq x₀ k (f : S ≃ₜ S) _ _).trans
        ((congrArg (fun θ => QuotientGroup.mk (quotientAut k θ)) h).trans
          (outerClass_one x₀ k (Path.refl x₀)))

/-- The homomorphism `ρ_k` sends a class to the outer automorphism that a representative induces
along any path. -/
theorem rho_mk (f : diffeoGroup o (∅ : Set S)) (γ : Path ((f : S ≃ₜ S) x₀) x₀) :
    rho o x₀ k (QuotientGroup.mk f) =
      QuotientGroup.mk (quotientAut k ((f : S ≃ₜ S).mulAutFundamentalGroup γ)) :=
  outerClass_eq x₀ k (f : S ≃ₜ S) _ γ

/-- **The `k`-th term of the filtration is the kernel of `ρ_k`.** -/
theorem ker_rho : (rho o x₀ k).ker = outerJohnsonFiltration o x₀ k := by
  ext φ
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    let γ : Path ((f : S ≃ₜ S) x₀) x₀ := PathConnectedSpace.somePath _ _
    rw [rho_mk o x₀ k f γ, QuotientGroup.eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective n
    obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g.unop)
    obtain rfl : FundamentalGroup.Concat.mk a = g := by rw [FundamentalGroup.Concat.mk, ha]; rfl
    refine ⟨f, γ.trans a, rfl, (map_eq_id_iff k _).2 ?_⟩
    have h := congrArg (quotientAut k)
      (Homeomorph.mulAutFundamentalGroup_change_path (f : S ≃ₜ S) γ (γ.trans a))
    rw [map_mul, quotientAut_conj, ← hn, Homeomorph.concatMk_eq_concatMk
      (show Path.Homotopic.Quotient.mk (γ.symm.trans (γ.trans a)) = .mk a by
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans])] at h
    exact left_eq_mul.1 h
  · rintro ⟨f, γ, rfl, h⟩
    rw [rho_mk o x₀ k f γ, (map_eq_id_iff k _).1 h, QuotientGroup.mk_one]

end Checks.OuterJohnsonKernel
