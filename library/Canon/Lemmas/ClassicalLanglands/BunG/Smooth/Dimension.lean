/-
The tangent spaces of universal framed families.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.Adjoint
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.Tangent
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.Trivialisations
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The dimension of universal framed families

For a connected reductive group in characteristic zero and a two-chart curve of genus `g` the
tangent spaces of the parameters of a universal framed family with `a` frame members have
dimension `a² + dim G (g - 1)`: the tangent space at a point is an extension of the classes of
deformations of the torsor by the quotient of the frames at first order by the infinitesimal
automorphisms.

* `ClassicalLanglands.BunG.UniversalFrames.finrank_derivation_eq`: the tangent spaces.
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (PointDerivation adjointCoact)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ}

namespace TwoChartTorsor

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule in
/-- Finitely many sections and the Čech differences give all sections on the overlap. -/
theorem exists_eq_cech_add_sum (T : TwoChartTorsor H C k) (hc : FDComod.IsComatrix (k := k) c)
    (j : ℤ) : ∃ (N : ℕ) (f : Fin N → T.P.rows c), ∀ y, ∃ x, ∃ w : Fin N → k,
      y = T.cech c j x + ∑ l, (w l ⊗ₜ[k] (1 : C.A)) • f l := by
  classical
  obtain ⟨N, ψ, hψ⟩ := T.exists_surjective_coprod hc j
  refine ⟨N, fun l ↦ ψ (Pi.single l 1), fun y ↦ ?_⟩
  obtain ⟨⟨x, w⟩, rfl⟩ := hψ y
  refine ⟨x, w, ?_⟩
  rw [LinearMap.coprod_apply, cechBase_apply]
  conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ ψ.map_smul _ _)

/-- The first cohomology of a twisted bundle over the base field is finite-dimensional. -/
theorem finite_quotient_cech (T : TwoChartTorsor H C k) (hc : FDComod.IsComatrix (k := k) c)
    (j : ℤ) : Module.Finite k (T.P.rows c ⧸ LinearMap.range (T.cech c j)) := by
  obtain ⟨N, f, hf⟩ := T.exists_eq_cech_add_sum hc j
  refine Module.Finite.of_surjective (Fintype.linearCombination k fun l ↦
    (LinearMap.range (T.cech c j)).mkQ (f l)) fun q ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨x, w, rfl⟩ := hf y
  have h : ∀ l, (w l ⊗ₜ[k] (1 : C.A)) • f l = w l • f l := fun l ↦ by
    rw [show w l ⊗ₜ[k] (1 : C.A) = algebraMap k (k ⊗[k] C.A) (w l) by simp,
      algebraMap_smul]
  refine ⟨w, (Fintype.linearCombination_apply k _ w).trans ?_⟩
  refine Eq.trans ?_ ((Submodule.Quotient.eq (p := LinearMap.range (T.cech c j))
    (x := T.cech c j x + ∑ l, (w l ⊗ₜ[k] (1 : C.A)) • f l)
    (y := ∑ l, (w l ⊗ₜ[k] (1 : C.A)) • f l)).2 ⟨x, (add_sub_cancel_right _ _).symm⟩).symm
  refine Eq.trans ?_ (map_sum (LinearMap.range (T.cech c j)).mkQ _ _).symm
  exact Finset.sum_congr rfl fun l _ ↦
    (((LinearMap.range (T.cech c j)).mkQ).map_smul _ _).symm.trans
      (congrArg (LinearMap.range (T.cech c j)).mkQ (h l).symm)

end TwoChartTorsor

namespace UniversalFrames

open TwoChartTorsor

variable (F : UniversalFrames C c m a) (i : F.ι)

variable [Algebra (F.B i) k] [IsScalarTower k (F.B i) k]

include F in
/-- The point derivations and the infinitesimal automorphisms of the torsor at a point have the
dimension of the frames at first order and the deformations of the torsor. -/
theorem exists_finrank_derivation_adjoint (hc : FDComod.IsComatrix (k := k) c)
    [Algebra.FiniteType k H] [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) {r : ℕ}
    (b : Module.Basis (Fin r) k (PointDerivation k H)) {d : Fin r → Fin r → H}
    (hd : FDComod.IsComatrix (k := k) d)
    (hb : ∀ j, adjointCoact k H (b j) = ∑ l, b l ⊗ₜ d l j) :
    let c' := fun l j ↦ HopfAlgebra.antipode k (d j l)
    ∃ T : TwoChartTorsor H C k,
      Module.finrank k (Derivation k (F.B i) k) + Module.finrank k (T.sections c' 0) =
        a ^ 2 + Module.finrank k (T.P.rows c' ⧸ LinearMap.range (T.cech c' 0)) := by
  intro c'
  obtain ⟨T, ⟨h₀⟩⟩ := (F.U i).exists_hom (IsScalarTower.toAlgHom k (F.B i) k)
  refine ⟨T, ?_⟩
  obtain ⟨κ, hκ, hnat⟩ := T.exists_classes b hb hμ
  obtain ⟨S⟩ := exists_splitLift k T
  obtain ⟨e, he, hes, hei, head, hesm⟩ := S.exists_trivialisations b hb
  have := T.finite_quotient_cech hd.transpose_antipode 0
  have hS : κ k S.obj S.proj = 0 := by
    obtain ⟨g, hg⟩ := (e 0).exists_factor (χ := TrivSqZeroExt.map (0 : k →ₗ[k] k))
      (AlgHom.ext fun x ↦ by simp : TrivSqZeroExt.inlAlgHom k k k =
        (TrivSqZeroExt.map (0 : k →ₗ[k] k)).comp (TrivSqZeroExt.inlAlgHom k k k)) (e 0)
    have hp : (S.proj.comp g).maps = S.proj.maps :=
      (e 0).maps_eq_of_comp (e₁ := S.proj.comp g) (e₂ := S.proj) (AlgHom.ext fun x ↦ by simp)
        (Hom.maps_comp_congr (h₁ := g.comp (e 0)) (e₁ := S.proj) hg rfl)
    simp only [Hom.maps, Hom.comp, Prod.mk.injEq] at hp
    exact (hnat k k 0 S.obj S.obj S.proj S.proj g (DFunLike.congr_fun hp.1)
      (DFunLike.congr_fun hp.2.1)).trans (DFunLike.congr_fun (LinearMap.rTensor_zero _) _)
  have hzero : ∀ (T' : TwoChartTorsor H C (TrivSqZeroExt k k))
      (h : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k k) T' T), κ k T' h = 0 ↔
        ∃ s : TwoChartTorsor.Hom (TrivSqZeroExt.inlAlgHom k k k) T T',
          (h.comp s).maps = (Hom.id T).maps := fun T' h ↦ by
    rw [← hS, eq_comm, (hκ k).2 S.obj T' S.proj h]
    refine ⟨fun ⟨g, g₀, g₁⟩ ↦ ⟨(g.comp (e 0)).copy (AlgHom.id_comp _).symm, ?_⟩, fun ⟨s, hs⟩ ↦ ?_⟩
    · have hg : (h.comp g).maps = S.proj.maps :=
        Hom.maps_ext (AlgHom.comp_id _) g₀ g₁
      exact (Hom.maps_comp_congr (h₁ := e 0) (e₁ := h.comp g) rfl hg).trans (he 0)
    · obtain ⟨g, hg⟩ := (e 0).exists_factor (χ := AlgHom.id k (TrivSqZeroExt k k))
        (AlgHom.id_comp _).symm s
      have hp : (h.comp g).maps = S.proj.maps :=
        (e 0).maps_eq_of_comp (e₁ := h.comp g) (e₂ := S.proj) (AlgHom.comp_id _).symm
          (((Hom.maps_comp_congr (h₁ := g.comp (e 0)) (e₁ := h) hg rfl).trans hs).trans
            (he 0).symm)
      simp only [Hom.maps, Hom.comp, Prod.mk.injEq] at hp
      exact ⟨g, DFunLike.congr_fun hp.1, DFunLike.congr_fun hp.2.1⟩
  have h := F.finrank_derivation_add i hc h₀ κ
    (fun W W' _ _ _ _ _ _ _ _ _ _ l T₁ T₂ q q' g hg ↦ by
      simp only [Hom.maps, Hom.comp, Prod.mk.injEq] at hg
      exact hnat W W' l T₁ T₂ q q' g (DFunLike.congr_fun hg.1) (DFunLike.congr_fun hg.2.1))
    hzero (fun q ↦ (hκ k).1 (1 ⊗ₜ q)) S.proj e he hes hei head hesm
  exact (congrArg (Module.finrank k (Derivation k (F.B i) k) + ·)
    (TensorProduct.lid k (T.sections c' 0)).finrank_eq.symm).trans h

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

include F in
/-- The tangent spaces of the parameters of a universal framed family under a connected reductive
group have dimension `a² + dim G (g - 1)`. -/
theorem finrank_derivation_eq (hc : FDComod.IsComatrix (k := k) c)
    (hG : HopfAlgebra.IsReductive k H) :
    (Module.finrank k (Derivation k (F.B i) k) : ℤ) =
      (a : ℤ) ^ 2 + Module.finrank k (PointDerivation k H) * ((Module.finrank k (C.A ⧸
        (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)) : ℤ) - 1) := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  let M := HopfAlgebra.adjointComodule k H
  let b : Module.Basis (Fin (Module.finrank k M)) k (PointDerivation k H) := Module.finBasis k M
  obtain ⟨T, h⟩ := F.exists_finrank_derivation_adjoint i hc hμ b (d := FDComod.coeff M b)
    (FDComod.isComatrix_coeff M b) (FDComod.coact_basis M b)
  have hχ := T.finrank_sections_sub_finrank_quotient_adjoint hG b
  simp only at hχ
  have h' := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast at h'
  linarith

end UniversalFrames

end ClassicalLanglands.BunG
