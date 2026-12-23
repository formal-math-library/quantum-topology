/-
Sections of line bundles on `Y_1` as monomials.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Bubble.LineData
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ProjectiveLine

/-!
# Sections of line bundles on `Y_1` as monomials

For data of degree `m` and weight `η` the form of the overlap sends the sections of weight `k` on
an open `U` to Laurent polynomials, without kernel, onto those with monomials `T ^ j` for
`η + j * (w 0 - w 1) = k`, where `j ≥ 0` on the first chart and `j ≤ m` on the second.  The same
holds after pulling back to the product with a point.

## Main results

* `CautisKamnitzer.IsLineOfDegree.exists_monomialMap`: the maps.
-/

noncomputable section

namespace CautisKamnitzer

open Chain Submodule Matrix LaurentPolynomial LaurentCoaction AlgebraicGeometry GradedRingDiagram
open AlgebraicGeometry.GradedRingDiagram.ProjectiveLine (toPoint)
open scoped TensorProduct

variable {N : ℕ} {hn : 1 ≤ N} {d : ℤ} {w : Fin 2 → ℤ} {κ : Type} [Fintype κ]

variable (w) in
/-- The monomials of the sections of weight `k` on an open. -/
def sectionExponents (m η k : ℤ) (U : ChartSet 1) : Set ℤ :=
  {j | (((fun _ => (1 : Fin 2)) ∉ U.1 → 0 ≤ j) ∧ ((fun _ => (0 : Fin 2)) ∉ U.1 → j ≤ m)) ∧
    η + j * (w 0 - w 1) = k}

/-- Scalars move to the second factor of a tensor product. -/
theorem mul_algebraMap_tmul_one {R : Type} [CommRing R] [Algebra ℂ R] (a : R) (b : ℂ) :
    (a * algebraMap ℂ R b) ⊗ₜ[ℂ] (1 : ℂ) = a ⊗ₜ[ℂ] b := by
  rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, smul_eq_mul, mul_one]

/-- The product with a point is the variety itself. -/
theorem exists_collapse {P : Type} [Preorder P] (X : GradedRingDiagram P) :
    ∃ c : ∀ U, (X.prod point).ring (U, PUnit.unit) →ₐ[ℂ] X.ring U,
      (∀ {U V : P} (h : U ≤ V) f, X.res h (c U f) =
        c V ((X.prod point).res (show ((U, PUnit.unit) : P × PUnit) ≤ (V, PUnit.unit) from
          ⟨h, le_rfl⟩) f)) ∧
      (∀ {U : P} {k : ℤ} {f}, f ∈ (X.prod point).piece (U, PUnit.unit) k →
        c U f ∈ X.piece U k) ∧
      (∀ U f, c U ((Map.fst X point).app (U, PUnit.unit) f) = f) ∧
      ∀ U f, (Map.fst X point).app (U, PUnit.unit) (c U f) = f := by
  let φ := Map.lift (Map.id X) (toPoint X)
  refine ⟨φ.app, fun h f => φ.natural h f, fun hf => φ.app_mem_piece hf, fun U f => ?_,
    fun U f => ?_⟩
  · refine (Algebra.TensorProduct.lift_tmul ((Map.id X).app U) ((toPoint X).app U)
      (fun _ _ => Commute.all _ _) f (1 : ℂ)).trans ?_
    exact (congrArg ((Map.id X).app U f * ·) (map_one _)).trans (mul_one _)
  · induction f using TensorProduct.induction_on with
    | zero => exact (congrArg _ (map_zero (φ.app U))).trans (map_zero _)
    | tmul a b =>
      refine (congrArg ((Map.fst X point).app (U, PUnit.unit))
        (Algebra.TensorProduct.lift_tmul ((Map.id X).app U) ((toPoint X).app U)
          (fun _ _ => Commute.all _ _) a b)).trans ?_
      exact mul_algebraMap_tmul_one a b
    | add s t hs ht =>
      erw [map_add, map_add]
      exact congrArg₂ (· + ·) hs ht

section OnTheLine

variable {S : (chartDiagram hn d w).Subquotient κ} {m η : ℤ}
  (φ : κ → chartOverlap hn lineOverlap)

/-- The monomials of a vector in the form of the overlap. -/
def formMonomials (U : ChartSet 1) : (κ → chartOverlap hn U) →ₗ[ℂ] ℤ →₀ ℂ :=
  lineMonomials hn lineOverlap ∘ₗ
    ∑ p, LinearMap.mulLeft ℂ (φ p) ∘ₗ (chartRes hn (le_lineOverlap U)).toLinearMap ∘ₗ
      LinearMap.proj p

/-- They are those of the value of the form. -/
theorem formMonomials_apply (U : ChartSet 1) (v : κ → chartOverlap hn U) :
    formMonomials φ U v =
      lineMonomials hn lineOverlap (φ ⬝ᵥ (chartRes hn (le_lineOverlap U) ∘ v)) :=
  congrArg (lineMonomials hn lineOverlap) (LinearMap.sum_apply _ _ _)

/-- Restrictions keep them. -/
theorem formMonomials_res {U V : ChartSet 1} (h : U ≤ V) (v : κ → chartOverlap hn U) :
    formMonomials φ V (chartRes hn h ∘ v) = formMonomials φ U v := by
  rw [formMonomials_apply, formMonomials_apply,
    show chartRes hn (le_lineOverlap V) ∘ (chartRes hn h ∘ v) =
        chartRes hn (le_lineOverlap U) ∘ v from
      funext fun p => (chartDiagram hn 0 0).res_trans h (le_lineOverlap V) (v p)]

variable {φ} {g : κ → chartOverlap hn lineOverlap} (hg : S.IsTrivialisedBy lineOverlap g φ η)
include hg

/-- They vanish on the sections set to zero. -/
theorem formMonomials_eq_zero {U : ChartSet 1} {v : κ → chartOverlap hn U} (hv : v ∈ S.den U) :
    formMonomials φ U v = 0 := by
  rw [formMonomials_apply]
  exact (congrArg (lineMonomials hn lineOverlap)
    (hg.dot_den _ (S.res_den (le_lineOverlap U) v hv))).trans (map_zero _)

variable {U : ChartSet 1} {gU φU : κ → chartOverlap hn U} {η' e : ℤ}
  (hU : S.IsTrivialisedBy U gU φU η')
  (he : lineLaurent hn lineOverlap (φ ⬝ᵥ (chartRes hn (le_lineOverlap U) ∘ gU)) = T e)
include hU he

/-- On a section they are those of its coordinate, moved by `e`. -/
theorem formMonomials_section {v : κ → chartOverlap hn U} (hv : v ∈ S.num U) (j : ℤ) :
    formMonomials φ U v j = lineMonomials hn U (φU ⬝ᵥ v) (j - e) := by
  have hsub := formMonomials_eq_zero hg (hU.sub_mem v hv)
  rw [show formMonomials φ U v = formMonomials φ U ((φU ⬝ᵥ v) • gU) from
    sub_eq_zero.1 ((map_sub _ _ _).symm.trans hsub)]
  have hsmul : chartRes hn (le_lineOverlap U) ∘ ((φU ⬝ᵥ v) • gU) =
      chartRes hn (le_lineOverlap U) (φU ⬝ᵥ v) • (chartRes hn (le_lineOverlap U) ∘ gU) :=
    funext fun p => map_mul (chartRes hn (le_lineOverlap U)) _ _
  rw [formMonomials_apply, hsmul, dotProduct_smul, smul_eq_mul, lineMonomials_apply, map_mul, he,
    lineLaurent_chartRes, lineMonomials_apply, mul_comm, show j = e + (j - e) by ring, T,
    AddMonoidAlgebra.coeff_single_mul_add, one_mul, add_sub_cancel_left]

/-- No section is lost. -/
theorem mem_den_of_formMonomials_eq_zero {v : κ → chartOverlap hn U} (hv : v ∈ S.num U)
    (h0 : formMonomials φ U v = 0) : v ∈ S.den U := by
  have hr : φU ⬝ᵥ v = 0 := injective_lineLaurent U (LaurentPolynomial.ext fun j => by
    rw [map_zero]
    show lineMonomials hn U (φU ⬝ᵥ v) j = 0
    rw [show j = (j + e) - e by ring, ← formMonomials_section hg hU he hv, h0, Finsupp.zero_apply])
  have h2 : (φU ⬝ᵥ v) • gU = 0 :=
    funext fun p => (congrArg (· * gU p) hr).trans (zero_mul (gU p))
  exact Eq.mp (congrArg (· ∈ S.den U) (sub_eq_self.2 h2)) (hU.sub_mem v hv)

/-- The monomials that occur. -/
theorem map_weightPart_formMonomials (k : ℤ) :
    (S.weightPart (⟨U, k⟩ : (chartDiagram hn d w).Site)).map (formMonomials φ U) =
      Finsupp.supported ℂ ℂ
        {j | j - e ∈ lineExponents U ∧ η' + (j - e) * (w 0 - w 1) = k} := by
  refine le_antisymm ?_ fun g hg' => ?_
  · rintro _ ⟨v, hv, rfl⟩
    refine (Finsupp.mem_supported' ℂ _).2 fun j hj => ?_
    rw [formMonomials_section hg hU he hv.1]
    have hmem := (map_piece_lineMonomials d w U (k - η')).le
      ⟨φU ⬝ᵥ v, hU.dot_mem_piece hv.2, rfl⟩
    refine (Finsupp.mem_supported' ℂ _).1 hmem (j - e) fun h => hj ⟨h.1, ?_⟩
    have : (j - e) * (w 0 - w 1) = k - η' := h.2
    omega
  · have hshift : g.equivMapDomain (Equiv.addRight (-e)) ∈ Finsupp.supported ℂ ℂ
        (lineExponents U ∩ {j | j * (w 0 - w 1) = k - η'}) := by
      refine (Finsupp.mem_supported' ℂ _).2 fun j hj => ?_
      rw [Finsupp.equivMapDomain_apply]
      refine (Finsupp.mem_supported' ℂ _).1 hg' _ fun h => hj ?_
      rw [Set.mem_ofPred_eq, show ((Equiv.addRight (-e)).symm j - e) = j by simp] at h
      exact ⟨h.1, show j * (w 0 - w 1) = k - η' by omega⟩
    rw [← map_piece_lineMonomials (hn := hn) d] at hshift
    obtain ⟨r, hr, hrg⟩ := hshift
    have hv : r • gU ∈ S.weightPart (⟨U, k⟩ : (chartDiagram hn d w).Site) :=
      hU.smul_mem_weightPart hr
    refine ⟨r • gU, hv, Finsupp.ext fun j => ?_⟩
    have hdot : φU ⬝ᵥ (r • gU) = r :=
      (dotProduct_smul r φU gU).trans ((congrArg (r * ·) hU.dot_eq_one).trans (mul_one r))
    refine (formMonomials_section hg hU he hv.1 j).trans
      ((congrArg (fun x => lineMonomials hn U x (j - e)) hdot).trans ?_)
    rw [hrg, Finsupp.equivMapDomain_apply]
    simp

end OnTheLine

/-- **The sections on each open as monomials**, on the product with a point. -/
theorem IsLineOfDegree.exists_monomialMap {S : (chartDiagram hn d w).Subquotient κ} {m η : ℤ}
    (h : IsLineOfDegree hn d w S m η) :
    ∃ ψ : ∀ A : ((chartDiagram hn d w).prod point).Site,
        (S.pullbackSpan (Map.fst (chartDiagram hn d w) point)).toModule.obj.obj A →ₗ[ℂ] ℤ →₀ ℂ,
      (∀ A, Function.Injective (ψ A) ∧
        LinearMap.range (ψ A) =
          Finsupp.supported ℂ ℂ (sectionExponents w m η A.wt A.pos.1)) ∧
      ∀ {A B : ((chartDiagram hn d w).prod point).Site} (f : A ⟶ B), A.pos ≤ B.pos → f.1 = 1 →
        ∀ x, ψ B ((S.pullbackSpan (Map.fst (chartDiagram hn d w) point)).toModule.obj.map f x) =
          ψ A x := by
  obtain ⟨g, φ, g₀, φ₀, g₁, φ₁, hg, hg₀, hg₁, e₀, e₁⟩ := h
  obtain ⟨c, hc, hcp, hc₁, hc₂⟩ := exists_collapse (chartDiagram hn d w)
  let S' := S.pullbackSpan (Map.fst (chartDiagram hn d w) point)
  have hdown {U : ChartSet 1}
      {M : Submodule (chartOverlap hn U) (κ → chartOverlap hn U)}
      {v : κ → ((chartDiagram hn d w).prod point).ring (U, PUnit.unit)}
      (hv : v ∈ Submodule.span (((chartDiagram hn d w).prod point).ring (U, PUnit.unit))
        (((Map.fst (chartDiagram hn d w) point).app (U, PUnit.unit) ∘ ·) ''
          (M : Set (κ → chartOverlap hn U)))) :
      c U ∘ v ∈ M := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨u, hu, rfl⟩ := hv
      exact Eq.mpr (congrArg (· ∈ M) (funext fun p => hc₁ U (u p))) hu
    | zero => exact (show c U ∘ (0 : κ → _) = 0 from funext fun _ => map_zero (c U)) ▸ zero_mem M
    | add a b _ _ ha hb =>
      exact (show c U ∘ (a + b) = c U ∘ a + c U ∘ b from funext fun _ => map_add (c U) _ _) ▸
        add_mem ha hb
    | smul r a _ ha =>
      exact (show c U ∘ (r • a) = c U r • (c U ∘ a) from funext fun _ => map_mul (c U) _ _) ▸
        Submodule.smul_mem M _ ha
  have hweight (A : ((chartDiagram hn d w).prod point).Site) (v : S'.weightPart A) :
      c A.pos.1 ∘ v.1 ∈ S.weightPart (⟨A.pos.1, A.wt⟩ : (chartDiagram hn d w).Site) :=
    ⟨hdown v.2.1, fun p => hcp (v.2.2 p)⟩
  let comp (A : ((chartDiagram hn d w).prod point).Site) :
      (κ → ((chartDiagram hn d w).prod point).ring (A.pos.1, PUnit.unit)) →ₗ[ℂ]
        κ → chartOverlap hn A.pos.1 :=
    LinearMap.pi fun p => (c A.pos.1).toLinearMap ∘ₗ LinearMap.proj p
  let ψ (A : ((chartDiagram hn d w).prod point).Site) :
      (S'.weightPart A ⧸ S'.weightZero A) →ₗ[ℂ] ℤ →₀ ℂ :=
    (S'.weightZero A).liftQ (formMonomials φ A.pos.1 ∘ₗ comp A ∘ₗ (S'.weightPart A).subtype)
      fun v hv => LinearMap.mem_ker.2 (formMonomials_eq_zero hg (hdown hv))
  refine ⟨ψ, fun A => ?_, fun {A B} f hle hf x => ?_⟩
  · obtain ⟨gU, φU, η', e, hU, he, hset⟩ : ∃ (gU φU : κ → chartOverlap hn A.pos.1) (η' e : ℤ),
        S.IsTrivialisedBy A.pos.1 gU φU η' ∧
        lineLaurent hn lineOverlap (φ ⬝ᵥ (chartRes hn (le_lineOverlap A.pos.1) ∘ gU)) = T e ∧
        {j | j - e ∈ lineExponents A.pos.1 ∧ η' + (j - e) * (w 0 - w 1) = A.wt} =
          sectionExponents w m η A.wt A.pos.1 := by
      obtain ⟨⟨U, u⟩, k⟩ := A
      rcases eq_lineOpen_or_eq_lineOverlap U with rfl | rfl | rfl
      · refine ⟨g₀, φ₀, η, 0, hg₀, e₀, Set.ext fun j => ?_⟩
        simp [sectionExponents, lineExponents, lineOpen, funext_iff]
      · refine ⟨g₁, φ₁, _, m, hg₁, e₁, Set.ext fun j => ?_⟩
        simp only [sectionExponents, lineExponents, lineOpen, Set.mem_ofPred_eq,
          Finset.mem_singleton, funext_iff, Unique.forall_iff, not_true, IsEmpty.forall_iff,
          zero_ne_one, not_false_eq_true, true_and]
        constructor <;> rintro ⟨h1, h2⟩ <;>
          exact ⟨by omega, by rw [← h2]; ring⟩
      · refine ⟨g, φ, η, 0, hg, ?_, Set.ext fun j => ?_⟩
        · refine (congrArg (lineLaurent hn lineOverlap) (?_ : _ = (1 : chartOverlap hn _))).trans
            ((map_one _).trans T_zero.symm)
          rw [show chartRes hn (le_lineOverlap lineOverlap) ∘ g = g from
            funext fun p => (chartDiagram hn d w).res_self lineOverlap (g p)]
          exact hg.dot_eq_one
        · simp [sectionExponents, lineExponents, lineOverlap]
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, ?_⟩
    · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have hv := mem_den_of_formMonomials_eq_zero hg hU he (hweight A v).1 hx
      refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨_, hv, funext fun p => ?_⟩)
      exact hc₂ A.pos.1 (v.1 p)
    · rw [← hset, ← map_weightPart_formMonomials hg hU he A.wt]
      refine le_antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact ⟨_, hweight A v, rfl⟩
      · rintro _ ⟨u, hu, rfl⟩
        have hmem : ((Map.fst (chartDiagram hn d w) point).app (A.pos.1, PUnit.unit) ∘ u) ∈
            S'.weightPart A :=
          ⟨Submodule.subset_span ⟨u, hu.1, rfl⟩, fun p =>
            (Map.fst (chartDiagram hn d w) point).app_mem_piece (U := A.pos) (hu.2 p)⟩
        refine ⟨Submodule.Quotient.mk ⟨_, hmem⟩, congrArg (formMonomials φ A.pos.1) ?_⟩
        exact funext fun p => hc₁ A.pos.1 (u p)
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    show formMonomials φ B.pos.1 (comp B (Subquotient.act f v.1)) =
      formMonomials φ A.pos.1 (comp A v.1)
    rw [Subquotient.act_of_le f hle, hf, one_smul, ← formMonomials_res φ hle.1]
    exact congrArg (formMonomials φ B.pos.1) (funext fun p => (hc hle.1 (v.1 p)).symm)

end CautisKamnitzer

end
