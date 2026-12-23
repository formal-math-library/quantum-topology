/-
Three flat 3-tori with their coordinate framing, and framed diffeomorphisms that permute them.
-/
import Canon.Lemmas.Manifold.FramingDiffeomorph
import Canon.Lemmas.Manifold.FramingSum
import Canon.Lemmas.Manifold.OverHalfSpaceT2
import Canon.Lemmas.Manifold.StandardFramings
import Canon.Manifold.ClosedTangentFramed
import Canon.PrTensor.FramedFieldTheory

/-!
# Three framed 3-tori

The disjoint union of three flat 3-tori, charted over the half-space, is a closed framed
3-manifold. Its framed mapping class group is not trivial and not commutative: the cyclic
permutation and an exchange of two tori give classes, seen by the permutation of the components.

## Main definitions and results

* `BraidedDualizability.ThreeTori.threeTori`: the closed framed 3-manifold.
* `BraidedDualizability.ThreeTori.cycle`, `BraidedDualizability.ThreeTori.exchange`: the two
  framed diffeomorphisms.
* `BraidedDualizability.ThreeTori.component_eq_of_mk_eq_one`: an isotopically trivial framed
  diffeomorphism keeps every component.
* `BraidedDualizability.ThreeTori.isMarking_comp`: an identification followed by such a
  permutation is an identification.
-/

open scoped Manifold ContDiff Topology
open Manifold HigherBord

noncomputable section

namespace BraidedDualizability.ThreeTori

/-- The flat 3-torus, charted over the half-space. -/
abbrev Torus : Type := OverHalfSpace 3 (FlatTorus 3)

/-- Three tori. -/
abbrev Carrier : Type := Torus ⊕ (Torus ⊕ Torus)

/-- The identity from the flat 3-torus to the torus over the half-space. -/
def torusDiffeomorph : FlatTorus 3 ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ Torus :=
  OverHalfSpace.diffeomorph 3 (FlatTorus 3) ∞

/-- The coordinate vector fields of a torus. -/
def torusFraming : (x : Torus) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) x :=
  mapFraming torusDiffeomorph (by simp) fun _ => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))

/-- The coordinate vector fields form a framing. -/
theorem isTangentFraming_torus : IsTangentFraming torusFraming :=
  isTangentFraming_mapFraming torusDiffeomorph (by simp) (isTangentFraming_refl_flatTorus 3)

/-- The coordinate framing of the three tori. -/
def framing : (x : Carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) x :=
  sumFraming torusFraming (sumFraming torusFraming torusFraming)

/-- It is a framing. -/
theorem isTangentFraming_framing : IsTangentFraming framing :=
  isTangentFraming_sumFraming isTangentFraming_torus
    (isTangentFraming_sumFraming isTangentFraming_torus isTangentFraming_torus)

/-- Three framed tori as a closed framed 3-manifold. -/
abbrev threeTori : ClosedTangentFramed (𝓡∂ 3) where
  carrier := Carrier
  framing := framing
  isTangentFraming := isTangentFraming_framing

/-- The number of the component of a point. -/
def component : Carrier → Fin 3 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 2)

/-- The number of the component is locally constant. -/
theorem continuous_component : Continuous component :=
  Continuous.sumElim continuous_const (Continuous.sumElim continuous_const continuous_const)

/-- A map that carries each torus identically onto one of them respects the framing. -/
theorem mfderiv_apply_framing {f : Carrier → Carrier} (hf : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ f)
    (ι₀ ι₁ ι₂ : Torus → Carrier) (h₀ : f ∘ Sum.inl = ι₀) (h₁ : f ∘ Sum.inr ∘ Sum.inl = ι₁)
    (h₂ : f ∘ Sum.inr ∘ Sum.inr = ι₂)
    (hι : ∀ ι ∈ ({ι₀, ι₁, ι₂} : Set (Torus → Carrier)),
      ι = Sum.inl ∨ ι = Sum.inr ∘ Sum.inl ∨ ι = Sum.inr ∘ Sum.inr)
    (x : Carrier) (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡∂ 3) (𝓡∂ 3) f x (framing x v) = framing (f x) v := by
  have hd : ∀ y : Torus,
      mfderiv (𝓡∂ 3) (𝓡∂ 3) (Sum.inr ∘ Sum.inl : Torus → Carrier) y =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      mfderiv (𝓡∂ 3) (𝓡∂ 3) (Sum.inr ∘ Sum.inr : Torus → Carrier) y =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := fun y => by
    refine ⟨(mfderiv_comp y (ContMDiff.inr.mdifferentiableAt (n := (1 : ℕ∞ω)) one_ne_zero)
        (ContMDiff.inl.mdifferentiableAt (n := (1 : ℕ∞ω)) one_ne_zero)).trans ?_,
      (mfderiv_comp y (ContMDiff.inr.mdifferentiableAt (n := (1 : ℕ∞ω)) one_ne_zero)
        (ContMDiff.inr.mdifferentiableAt (n := (1 : ℕ∞ω)) one_ne_zero)).trans ?_⟩
    · rw [mfderiv_sumInr, mfderiv_sumInl (p := (Sum.inl y : Torus ⊕ Torus))]
      rfl
    · rw [mfderiv_sumInr, mfderiv_sumInr]
      rfl
  have hc : ∀ ι : Torus → Carrier,
      ι = Sum.inl ∨ ι = Sum.inr ∘ Sum.inl ∨ ι = Sum.inr ∘ Sum.inr → ∀ y : Torus,
      MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) ι y ∧
      mfderiv (𝓡∂ 3) (𝓡∂ 3) ι y = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) ∧
      (framing (ι y) v : EuclideanSpace ℝ (Fin 3)) = torusFraming y v := by
    rintro ι (rfl | rfl | rfl) y
    · exact ⟨ContMDiff.inl.mdifferentiableAt (n := (1 : ℕ∞ω)) one_ne_zero,
        mfderiv_sumInl (p := (Sum.inl y : Carrier)), rfl⟩
    · exact ⟨(ContMDiff.inr.comp ContMDiff.inl).mdifferentiableAt (n := (1 : ℕ∞ω)) one_ne_zero,
        (hd y).1, rfl⟩
    · exact ⟨(ContMDiff.inr.comp ContMDiff.inr).mdifferentiableAt (n := (1 : ℕ∞ω)) one_ne_zero,
        (hd y).2, rfl⟩
  have key : ∀ (ι ι' : Torus → Carrier),
      (ι = Sum.inl ∨ ι = Sum.inr ∘ Sum.inl ∨ ι = Sum.inr ∘ Sum.inr) →
      (ι' = Sum.inl ∨ ι' = Sum.inr ∘ Sum.inl ∨ ι' = Sum.inr ∘ Sum.inr) → f ∘ ι = ι' → ∀ y,
      mfderiv (𝓡∂ 3) (𝓡∂ 3) f (ι y) (framing (ι y) v) = framing (f (ι y)) v := by
    intro ι ι' h h' e y
    obtain ⟨hm, hi, hv⟩ := hc ι h y
    obtain ⟨-, hi', hv'⟩ := hc ι' h' y
    have := mfderiv_comp y (hf.mdifferentiableAt (by simp)) hm
    rw [e, hi', hi] at this
    have hL := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      L (torusFraming y v)) this
    refine Eq.trans (congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) f (ι y)) hv) (hL.symm.trans ?_)
    rw [show f (ι y) = ι' y from congrFun e y]
    exact hv'.symm
  rcases x with y | y | y
  · exact key _ _ (Or.inl rfl) (hι _ (by simp)) h₀ y
  · exact key _ _ (Or.inr (Or.inl rfl)) (hι _ (by simp)) h₁ y
  · exact key _ _ (Or.inr (Or.inr rfl)) (hι _ (by simp)) h₂ y

/-- The cyclic permutation of the tori. -/
def cycle : FramedDiffeo isTangentFraming_framing where
  toHomeomorph :=
    { toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim (Sum.inr ∘ Sum.inr) Sum.inl)
      invFun := Sum.elim (Sum.inr ∘ Sum.inr) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl))
      left_inv := fun x => by rcases x with y | y | y <;> rfl
      right_inv := fun x => by rcases x with y | y | y <;> rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  homotopy := ContinuousMap.const _ 1
  smooth := (ContMDiff.inr.comp ContMDiff.inl).sumElim
    ((ContMDiff.inr.comp ContMDiff.inr).sumElim ContMDiff.inl)
  smooth_symm := (ContMDiff.inr.comp ContMDiff.inr).sumElim
    (ContMDiff.inl.sumElim (ContMDiff.inr.comp ContMDiff.inl))
  homotopy_zero x v := mfderiv_apply_framing
    ((ContMDiff.inr.comp ContMDiff.inl).sumElim
      ((ContMDiff.inr.comp ContMDiff.inr).sumElim ContMDiff.inl))
    _ _ _ rfl rfl rfl (fun ι h => by rcases h with rfl | rfl | rfl <;> simp [Function.comp_def])
    x v
  homotopy_one _ := rfl

/-- The exchange of two of the tori. -/
def exchange : FramedDiffeo isTangentFraming_framing where
  toHomeomorph :=
    { toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
      invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
      left_inv := fun x => by rcases x with y | y | y <;> rfl
      right_inv := fun x => by rcases x with y | y | y <;> rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  homotopy := ContinuousMap.const _ 1
  smooth := (ContMDiff.inr.comp ContMDiff.inl).sumElim
    (ContMDiff.inl.sumElim (ContMDiff.inr.comp ContMDiff.inr))
  smooth_symm := (ContMDiff.inr.comp ContMDiff.inl).sumElim
    (ContMDiff.inl.sumElim (ContMDiff.inr.comp ContMDiff.inr))
  homotopy_zero x v := mfderiv_apply_framing
    ((ContMDiff.inr.comp ContMDiff.inl).sumElim
      (ContMDiff.inl.sumElim (ContMDiff.inr.comp ContMDiff.inr)))
    _ _ _ rfl rfl rfl (fun ι h => by rcases h with rfl | rfl | rfl <;> simp [Function.comp_def])
    x v
  homotopy_one _ := rfl

/-- An isotopically trivial framed diffeomorphism keeps every component. -/
theorem component_eq_of_mk_eq_one {φ : FramedDiffeo isTangentFraming_framing}
    (h : (QuotientGroup.mk φ : FramedMCG isTangentFraming_framing) = 1) (x : Carrier) :
    component (φ.toHomeomorph x) = component x := by
  have h' : FramedDiffeo.Isotopic φ 1 := (by
    have := QuotientGroup.eq.1 h.symm
    change FramedDiffeo.Isotopic (1⁻¹ * φ) 1 at this
    simpa using this)
  obtain ⟨Φ, hs, -, h0, h1⟩ := h'
  have hc : component ((Φ 0).toHomeomorph x) = component ((Φ 1).toHomeomorph x) :=
    PreconnectedSpace.constant inferInstance
      (continuous_component.comp (hs.continuous.comp (continuous_id.prodMk continuous_const)))
  rw [h0, h1] at hc
  exact hc

/-- The cyclic permutation is not isotopic to the identity. -/
theorem mk_cycle_ne_one :
    (QuotientGroup.mk cycle : FramedMCG isTangentFraming_framing) ≠ 1 := fun h => by
  have := component_eq_of_mk_eq_one h (Sum.inl (torusDiffeomorph 0))
  simp [cycle, component] at this

/-- The cyclic permutation is not isotopic to its inverse. -/
theorem mk_cycle_inv_ne :
    (QuotientGroup.mk cycle : FramedMCG isTangentFraming_framing)⁻¹ ≠ QuotientGroup.mk cycle :=
  fun h => by
  have h2 : (QuotientGroup.mk (cycle * cycle) : FramedMCG isTangentFraming_framing) = 1 :=
    inv_eq_iff_mul_eq_one.1 h
  have := component_eq_of_mk_eq_one h2 (Sum.inl (torusDiffeomorph 0))
  simp [cycle, component] at this

/-- The exchange does not commute with the cyclic permutation. -/
theorem conj_cycle_ne :
    let c : FramedMCG isTangentFraming_framing := QuotientGroup.mk exchange
    c * QuotientGroup.mk cycle * c⁻¹ ≠ QuotientGroup.mk cycle := fun h => by
  have h2 : (QuotientGroup.mk (exchange * cycle * exchange⁻¹ * cycle⁻¹) :
      FramedMCG isTangentFraming_framing) = 1 := mul_inv_eq_one.2 h
  have := component_eq_of_mk_eq_one h2 (Sum.inl (torusDiffeomorph 0))
  simp [cycle, exchange, component, Homeomorph.symm] at this

/-- An identification followed by a strictly framed diffeomorphism is an identification. -/
theorem isMarking_comp {n : ℕ} [NeZero n] {K : Fin n → SimplexCategory}
    {p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (Opposite.op K)).obj
      (Opposite.op (SimplexCategory.mk 0))}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
    [IsManifold (𝓡∂ n) ∞ M]
    {hF : IsTangentFraming F} {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (h : PBordFrGamma.IsMarking p M F j) (ψ : FramedDiffeo hF)
    (hψ : ∀ q, ψ.homotopy q = 1) :
    PBordFrGamma.IsMarking p M F (fun x => j (ψ.toHomeomorph x)) := by
  obtain ⟨hj, hinj, hd, hsupp, hfr⟩ := h
  have hc : ∀ x v, mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ))
      (fun x => j (ψ.toHomeomorph x)) x (F x v) =
      mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (ψ.toHomeomorph x)
        (F (ψ.toHomeomorph x) v) := fun x v => by
    have e := ψ.homotopy_zero x v
    rw [hψ] at e
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) =>
      L (F x v)) (mfderiv_comp x (hj.mdifferentiableAt (by simp))
        (ψ.smooth.mdifferentiableAt (by simp)))).trans ?_
    exact congrArg (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (ψ.toHomeomorph x)) e
  refine ⟨hj.comp ψ.smooth, hinj.comp ψ.toHomeomorph.injective, fun x v w e => ?_, ?_,
    fun x v => ?_⟩
  · obtain ⟨v', rfl⟩ := (F x).surjective v
    obtain ⟨w', rfl⟩ := (F x).surjective w
    rw [hc, hc] at e
    rw [(F (ψ.toHomeomorph x)).injective (hd _ e)]
  · rw [hsupp]
    exact (ψ.toHomeomorph.surjective.range_comp
      (fun x => Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0))).symm
  · rw [hc]
    exact hfr _ v

end BraidedDualizability.ThreeTori
