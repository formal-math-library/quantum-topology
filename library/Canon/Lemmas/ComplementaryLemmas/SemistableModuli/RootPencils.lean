/-
Bundles of rank two glued by elements of two opposite root subgroups.
-/
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.RankTwoBundles
import Canon.Lemmas.LanglandsSpectral.RK1.TrivialisationPoints
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Monomial
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedBundle
import Canon.Lemmas.FurtherProofs.BasicBundle.TransitionFactor
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Detects

/-!
# Bundles of rank two glued by root elements

The root subgroups of a reductive group in a representation of dimension two consist of
transvections. So a bundle glued by one element of a root subgroup and one of the opposite root
subgroup has the transition matrix of `ComplementaryLemmas.SemistableLine.chi_restrict_le`, and its adjoint
bundle is semistable if the first element is not a trivial cocycle.

## Main results

* `ComplementaryLemmas.SemistableLine.exists_mat_x_eq_transvection`: root elements are transvections.
* `ComplementaryLemmas.SemistableLine.hasSemistableAdjoint_gluedModel`: semistable bundles.
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open ClassicalLanglands.BunG (TwoChartTorsor Model gluedBundle gluedModel)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open LanglandsSpectral (trivialSection trivialSection_translateLeft trivialSection_algebraMap
  trivialSection_mapTrivialisation)
open scoped Matrix

universe u

namespace ComplementaryLemmas.SemistableLine

/-- The trivialisation over the first chart is a frame of a bundle glued by a transition. -/
theorem isGluedFrame_trivialisation {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {C : TwoChartCurve k} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}
    {g : Points k H (R ⊗[k] C.A)}
    {τ₀ : AffineTorsor.Hom (Algebra.ofId k _) (AffineTorsor.unit k H) T.P₀}
    {τ₁ : AffineTorsor.Hom (Algebra.ofId k _) (AffineTorsor.unit k H) T.P₁}
    (h : T.IsTransition τ₀ τ₁ g) :
    T.IsGluedFrame (trivialSection (T.ι₀.mapTrivialisation τ₀)) g where
  apply_algebraMap := trivialSection_algebraMap _
  exists_extension₀ := ⟨trivialSection τ₀, trivialSection_algebraMap τ₀,
    trivialSection_mapTrivialisation T.ι₀ τ₀⟩
  exists_extension₁ := by
    refine ⟨trivialSection τ₁, trivialSection_algebraMap τ₁, ?_⟩
    rw [h, trivialSection_translateLeft, ← trivialSection_mapTrivialisation T.ι₁ τ₁]
    have := T.P.act_mul (trivialSection (T.ι₁.mapTrivialisation τ₁)) g⁻¹ g
    rw [inv_mul_cancel, T.P.act_one] at this
    exact congrArg (fun f ↦ AlgHom.comp f _) this.symm

/-- **The root points in a representation of dimension two** are transvections. -/
theorem exists_mat_x_eq_transvection {k H : Type u} [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    {D : CellDatum k H ι X Y} {V : WeightRep D.torus 2}
    (htop : Algebra.adjoin k (Set.range fun p : Fin 2 × Fin 2 ↦ V.c p.1 p.2) = ⊤) (p : ι) :
    ∃ (a b : Fin 2) (u u' : k), a ≠ b ∧ u ≠ 0 ∧ u' ≠ 0 ∧
      ∀ {R : Type u} [CommRing R] [Algebra k R] (r : R),
        V.mat (D.x p r) = Matrix.transvection a b (u • r) ∧
        V.mat (D.x (D.opp p) r) = Matrix.transvection b a (u' • r) := by
  have := D.P.isAddTorsionFree_weight
  have key (p : ι) : ∃ (a b : Fin 2) (u : k), a ≠ b ∧ u ≠ 0 ∧ V.χ a - V.χ b = D.P.root p ∧
      ∀ {R : Type u} [CommRing R] [Algebra k R] (r : R),
        V.mat (D.x p r) = Matrix.transvection a b (u • r) := by
    -- some entry is not constant
    obtain ⟨a, b, m, hm0, hu⟩ : ∃ a b m, m ≠ 0 ∧ (D.root p (V.c a b)).coeff m ≠ 0 := by
      by_contra! h
      have h1 : (D.root p).range ≤ ⊥ := by
        rw [← Algebra.map_top, ← htop, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
        rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
        refine ⟨(D.root p (V.c i j)).coeff 0, Polynomial.ext fun m ↦ ?_⟩
        rcases eq_or_ne m 0 with rfl | hm
        · exact Polynomial.coeff_C_zero
        · exact (Polynomial.coeff_C_of_ne_zero hm).trans (h i j m hm).symm
      obtain ⟨r, hr⟩ := h1 ((D.isRootHom p).1 Polynomial.X)
      have h2 := congrArg (Polynomial.coeff · 1) hr
      exact zero_ne_one ((Polynomial.coeff_C_of_ne_zero one_ne_zero).symm.trans
        (h2.trans Polynomial.coeff_X_one))
    have hP (i j : Fin 2) : (∀ m, (D.root p (V.c i j)).coeff m ≠ 0 →
        V.χ i - V.χ j = (m : ℤ) • D.P.root p) ∧
          (D.root p (V.c i j)).coeff 0 = if i = j then 1 else 0 := by
      obtain ⟨P, hP, h⟩ := V.exists_mat_x p i j
      obtain rfl : D.root p (V.c i j) = P :=
        (Polynomial.aeval_X_left_apply _).symm.trans ((hP (Polynomial k) Polynomial.X).trans
          (Polynomial.aeval_X_left_apply P))
      exact h
    have hχ := (hP a b).1 m hu
    have hab : a ≠ b := by
      rintro rfl
      exact (smul_ne_zero (Int.natCast_ne_zero.2 hm0) (D.P.ne_zero p)) (hχ.symm.trans (sub_self _))
    have h2 (i : Fin 2) : i = a ∨ i = b := by omega
    have hcoeff (i j : Fin 2) (q : ℕ) (h : (D.root p (V.c i j)).coeff q ≠ 0) :
        (q : ℤ) = m * ((if i = a then 1 else 0) - if j = a then 1 else 0) := by
      refine smul_left_injective ℤ (D.P.ne_zero p) (((hP i j).1 q h).symm.trans ?_)
      dsimp only
      rw [mul_comm, mul_smul, ← hχ]
      rcases h2 i with rfl | rfl <;> rcases h2 j with rfl | rfl <;> simp [hab.symm]
    set u := (D.root p (V.c a b)).coeff m
    have hmat {R : Type u} [CommRing R] [Algebra k R] (r : R) :
        V.mat (D.x p r) = Matrix.transvection a b (u • r ^ m) := by
      ext i j
      have h3 : D.root p (V.c i j) = Polynomial.C (if i = j then (1 : k) else 0) +
          Polynomial.monomial m (if a = i ∧ b = j then u else 0) := by
        ext q
        rcases eq_or_ne q 0 with rfl | hq
        · rw [(hP i j).2, Polynomial.coeff_add, Polynomial.coeff_C_zero,
            Polynomial.coeff_monomial, if_neg hm0, add_zero]
        · rw [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero hq, zero_add,
            Polynomial.coeff_monomial]
          split_ifs with h4 h5
          · obtain ⟨rfl, rfl⟩ := h5
            rw [← h4]
          · by_contra h6
            have := hcoeff i j q h6
            split_ifs at this <;> omega
          · by_contra h6
            have := hcoeff i j q h6
            split_ifs at this <;> omega
      refine (show V.mat (D.x p r) i j = Polynomial.aeval r (D.root p (V.c i j)) from rfl).trans ?_
      rw [h3, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      split_ifs <;> simp [Algebra.smul_def, Polynomial.aeval_monomial]
    obtain rfl : m = 1 := by
      have h3 := hmat (1 + 1 : k)
      rw [D.x_add, V.mat_mul, hmat, Matrix.transvection_mul_transvection_same _ _ hab] at h3
      have h4 : u + u = u * (1 + 1) ^ m := by
        simpa [Matrix.transvection, hab] using congrFun₂ h3 a b
      rw [← mul_two, one_add_one_eq_two] at h4
      exact Nat.pow_right_injective le_rfl (mod_cast (mul_left_cancel₀ hu h4).symm)
    exact ⟨a, b, u, hab, hu, by simpa using hχ, fun r ↦ by simpa using hmat r⟩
  obtain ⟨a, b, u, hab, hu, hχ, h⟩ := key p
  obtain ⟨b', a', u', hab', hu', hχ', h'⟩ := key (D.opp p)
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self] at hχ'
  obtain ⟨rfl, rfl⟩ : b' = b ∧ a' = a := by
    by_contra h1
    obtain ⟨rfl, rfl⟩ : b' = a ∧ a' = b := by omega
    exact D.P.ne_zero p (self_eq_neg.1 (hχ.symm.trans hχ'))
  exact ⟨a', b', u, u', hab, hu, hu', fun r ↦ ⟨h r, h' r⟩⟩

section

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  (E : C.toTwoChartCurve.Disc) (hG : IsReductive ℂ H) {c : Fin 2 → Fin 2 → H}
  (hc : FDComod.IsComatrix (k := ℂ) c) (hdet : (Matrix.of c).det = 1)
  (htop : Algebra.adjoin ℂ (Set.range fun p : Fin 2 × Fin 2 ↦ c p.1 p.2) = ⊤)
  {g : Points ℂ H (ℂ ⊗[ℂ] C.toTwoChartCurve.A)} {a b : Fin 2} (hab : a ≠ b)
  {r q : C.toTwoChartCurve.A} (hg : CellDatum.pointMatrix c g =
    Matrix.transvection b a (1 ⊗ₜ r) * Matrix.transvection a b (1 ⊗ₜ q))
  (hq : E.exp q ∈ LaurentSeries.degreeGE (-1))
  (hr : ∀ a₀ a₁, C.toTwoChartCurve.i₀ a₀ + C.toTwoChartCurve.i₁ a₁ ≠ r)

include E hG hc hdet htop hab hg hq hr in
/-- **Torsors glued by two root elements** are semistable. -/
theorem hasSemistableAdjoint_gluedModel : (gluedModel C g).E.HasSemistableAdjoint
    (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left := by
  let T := TwoChartTorsor.glue C.toTwoChartCurve g
  let e := Module.finBasis ℂ (adjointComodule ℂ H)
  obtain ⟨F, _, i, i', hF, ψ, hψ, hM⟩ :=
    TwoChartTorsor.exists_hasSemistableAdjoint_iff_forall (gluedModel C g) hG e
  obtain rfl : i = i' := Algebra.algebra_ext _ _ fun r ↦
    (@IsScalarTower.algebraMap_apply ℂ ℂ F _ _ _ _ i i' hF r).symm
  have hc' := (FDComod.isComatrix_coeff (adjointComodule ℂ H) e).transpose_antipode
  have := C.isDedekindDomain₀ ℂ
  have := C.isDedekindDomain₁ ℂ
  have := hψ.isCurveField
  have := T.finiteDimensional_fibre ψ hc
  have := T.finiteDimensional_fibre ψ hc'
  obtain ⟨x, hx, hp⟩ := exists_place_forall_coord_mem_iff E hψ
  have hL : IsSemistableFamily (T.lattice ψ c) :=
    ⟨T.isLatticeFamily_lattice hψ hc, by rw [T.finrank_fibre ψ hc, T.chi_lattice hψ hc hdet],
      chi_restrict_le hψ hc hdet (isGluedFrame_trivialisation
        (TwoChartTorsor.isTransition_glue g)) hab hg hx (hp q hq) fun a₀ a₁ h ↦
          hr _ _ <| by
            have h1 := congrArg (Algebra.TensorProduct.lid ℂ _) h
            rwa [map_add, TwoChartCurve.lid_res₀, TwoChartCurve.lid_res₁,
              Algebra.TensorProduct.lid_tmul, one_smul] at h1⟩
  exact hM.2 fun W ↦ sub_nonpos.1 <| hL.bundleDegree_restrict_le_of_injective
    (T.isLatticeFamily_lattice hψ hc')
    (fun x a ha v hv ↦ TwoChartTorsor.adjointAction_mem_lattice e hc ha hv)
    (TwoChartTorsor.injective_adjointAction e T ψ hc htop) W

end

end ComplementaryLemmas.SemistableLine
