/-
Gluing cocycles on open sets; retractions onto one side of a collar.
-/
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.SingularCohomology.KroneckerOne
import Canon.Lemmas.SingularCohomology.Reindex

/-!
# Gluing cocycles

Two cochains, each a cocycle on one of two open sets covering a space, which agree on the
intersection are restrictions of one cocycle.  A closed piece with a two-sided collar of its
boundary in an ambient space is a retract of its union with the collar.

## Main results

* `AlgebraicTopology.exists_eq_add_sub_of_class_eq`: cohomologous cocycles of degree one.
* `AlgebraicTopology.exists_cocycle_of_isOpen_union`.
* `Knot.CassonGordon.exists_retraction_of_collar`.
-/

open CategoryTheory Simplicial Opposite SingularSimplex Set Function Topology

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {G : Type} [AddCommGroup G]

/-- Cohomologous cocycles of degree one differ by the increase of a function on the points. -/
theorem exists_eq_add_sub_of_class_eq {φ φ' : singularCocyclesB ℤ X G 1}
    (h : (Submodule.Quotient.mk φ : singularCohomologyB ℤ X G 1) = Submodule.Quotient.mk φ') :
    ∃ κ : X → G, ∀ e, (φ : singularCochain X G 1) e = (φ' : singularCochain X G 1) e +
      (κ (toMap e (stdSimplex.vertex 1)) - κ (toMap e (stdSimplex.vertex 0))) := by
  have h0 : (Submodule.Quotient.mk (φ - φ') : singularCohomologyB ℤ X G 1) = 0 :=
    (Submodule.Quotient.mk_sub _).trans (sub_eq_zero.2 h)
  have h1 := (singularCoboundaries_one_eq ℤ X G).le (singularCohomologyB.mk_eq_zero_iff.1 h0)
  obtain ⟨ψ, hψ⟩ :=
    SingularCochain.mem_oneCoboundaries.1 ((SingularCochain.mem_oneCoboundariesSubmodule ℤ).1 h1)
  refine ⟨fun x => ψ (vertexAt x), fun e => ?_⟩
  have h2 := hψ (ofPath (edgePath e))
  rw [δ_zero_ofPath, δ_one_ofPath, ofPath_edgePath] at h2
  have h3 : (φ : singularCochain X G 1) e - (φ' : singularCochain X G 1) e =
      ψ (vertexAt (toMap e (stdSimplex.vertex 1))) -
        ψ (vertexAt (toMap e (stdSimplex.vertex 0))) := h2
  rw [← h3]
  abel

/-- Cocycles of degree one which agree on all loops are cohomologous. -/
theorem class_eq_of_forall_ofPath_eq {φ φ' : singularCocyclesB ℤ X G 1}
    (h : ∀ (x : X) (γ : Path x x),
      (φ : singularCochain X G 1) (ofPath γ) = (φ' : singularCochain X G 1) (ofPath γ)) :
    (Submodule.Quotient.mk φ : singularCohomologyB ℤ X G 1) = Submodule.Quotient.mk φ' := by
  refine sub_eq_zero.1 ((Submodule.Quotient.mk_sub _).symm.trans
    (singularCohomologyB.mk_eq_zero_iff.2 ?_))
  have hmem : ((φ - φ' : singularCocyclesB ℤ X G 1) : singularCochain X G 1) ∈
      SingularCochain.oneCocycles X G :=
    (SingularCochain.mem_oneCocyclesSubmodule ℤ).1 ((singularCocycles_one_eq ℤ X G).le (φ - φ').2)
  exact (singularCoboundaries_one_eq ℤ X G).ge ((SingularCochain.mem_oneCoboundariesSubmodule ℤ).2
    (SingularCochain.mem_oneCoboundaries_of_forall_ofPath_eq_zero ⟨_, hmem⟩ fun x γ =>
      sub_eq_zero.2 (h x γ)))

/-- **Gluing cocycles.**  Cochains which are cocycles on two open sets covering the space and
agree on their intersection come from one cocycle. -/
theorem exists_cocycle_of_isOpen_union {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : A ∪ B = univ) {k : ℕ} {α β : singularCochain X G k}
    (hα : IsVanishingOn (singularCoboundary ℤ X G k α) A)
    (hβ : IsVanishingOn (singularCoboundary ℤ X G k β) B) (hαβ : IsVanishingOn (α - β) (A ∩ B)) :
    ∃ ψ ∈ singularCocyclesB ℤ X G k, IsVanishingOn (ψ - α) A ∧ IsVanishingOn (ψ - β) B := by
  classical
  set ψ₀ : singularCochain X G k := fun σ => if (∀ t, toMap σ t ∈ A) then α σ else β σ
  have hψA : ∀ σ, (∀ t, toMap σ t ∈ A) → ψ₀ σ = α σ := fun σ h => if_pos h
  have hψB : ∀ σ, (∀ t, toMap σ t ∈ B) → ψ₀ σ = β σ := fun σ h => by
    show ite _ _ _ = _
    split_ifs with hA'
    · exact sub_eq_zero.1 (hαβ σ fun t => ⟨hA' t, h t⟩)
    · rfl
  have key : ∀ (V : Set X) (γ : singularCochain X G k),
      (∀ σ, (∀ t, toMap σ t ∈ V) → ψ₀ σ = γ σ) → IsVanishingOn (singularCoboundary ℤ X G k γ) V →
      ∀ τ, (∀ t, toMap τ t ∈ V) → singularCoboundary ℤ X G k ψ₀ τ = 0 := fun V γ hV hγ τ hτ => by
    rw [← hγ τ hτ, singularCoboundary_apply_eq_sum, singularCoboundary_apply_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hV _ fun t => ?_]
    rw [δ_eq_reindex, reindex, toMap_ofMap]
    exact hτ _
  obtain ⟨h1, -, -⟩ := exists_small_cochain_operators (R := ℤ) (A := G)
    (𝒰 := ({A, B} : Set (Set X))) (W := X) (by
      rw [biUnion_insert, biUnion_singleton, hA.interior_eq, hB.interior_eq, hAB])
  obtain ⟨ψ, hψ, hdiff⟩ := h1 k ψ₀ fun τ hτ => by
    obtain ⟨V, hV, hτV⟩ := hτ
    rcases hV with rfl | rfl
    · exact key _ α hψA hα τ fun t => hτV ⟨t, rfl⟩
    · exact key _ β hψB hβ τ fun t => hτV ⟨t, rfl⟩
  refine ⟨ψ, hψ, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · rw [Pi.sub_apply, ← hψA σ hσ]
    exact hdiff σ ⟨A, Or.inl rfl, range_subset_iff.2 hσ⟩
  · rw [Pi.sub_apply, ← hψB σ hσ]
    exact hdiff σ ⟨B, Or.inr rfl, range_subset_iff.2 hσ⟩

end AlgebraicTopology

namespace Knot.CassonGordon

variable {A P X : Type} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace P]
  [TopologicalSpace X] [T2Space X]

/-- **A piece is a retract of its union with a collar**, by a map constant along the outer
side of the collar. -/
theorem exists_retraction_of_collar_forall_nonneg {L : C(A, X)} (hL : Injective L) {β : C(ℝ × P, X)}
    (hβ : IsEmbedding β) {q : C(P, A)} (h0 : ∀ v, β (0, v) = L (q v)) {R : Set X}
    (hR : IsClosed R) (hLR : ∀ a, L a ∈ R → ∃ v, L a = β (0, v))
    (hβR : ∀ t v, β (t, v) ∈ R ↔ 0 ≤ t) (hneg : ∀ t < (0 : ℝ), ∀ v, β (t, v) ∈ range L) :
    ∃ ρ : C((range L ∪ range β : Set X), A),
      (∀ a, ρ ⟨L a, Or.inl ⟨a, rfl⟩⟩ = a) ∧
      ∀ t, 0 ≤ t → ∀ v, ρ ⟨β (t, v), Or.inr ⟨(t, v), rfl⟩⟩ = q v := by
  classical
  have hLc : IsClosedEmbedding L := L.continuous.isClosedEmbedding hL
  set eL := hLc.isEmbedding.toHomeomorph
  set eβ := hβ.toHomeomorph
  let F : (range L ∪ range β : Set X) → A := fun x =>
    if h : (x : X) ∈ range L then eL.symm ⟨x, h⟩
    else q (eβ.symm ⟨x, x.2.resolve_left h⟩).2
  have hRβ : ∀ x : (range L ∪ range β : Set X), (x : X) ∈ R → (x : X) ∈ range β := fun x hx => by
    rcases x.2 with ⟨a, ha⟩ | h
    · obtain ⟨v, hv⟩ := hLR a (ha ▸ hx)
      exact ⟨(0, v), hv.symm.trans ha⟩
    · exact h
  have hFL : ∀ a (h : L a ∈ range L ∪ range β), F ⟨L a, h⟩ = a := fun a h => by
    show dite _ _ _ = _
    rw [dif_pos (mem_range_self a)]
    exact eL.symm_apply_apply a
  have hFR : ∀ (x : (range L ∪ range β : Set X)) (hx : (x : X) ∈ R),
      F x = q (eβ.symm ⟨x, hRβ x hx⟩).2 := fun x hx => by
    show dite _ _ _ = _
    split_ifs with h
    · obtain ⟨a, ha⟩ := h
      obtain ⟨v, hv⟩ := hLR a (ha ▸ hx)
      rw [show (⟨(x : X), hRβ x hx⟩ : range β) = eβ (0, v) from Subtype.ext (ha.symm.trans hv),
        eβ.symm_apply_apply]
      exact (congrArg eL.symm (Subtype.ext (ha.symm.trans (hv.trans (h0 v))))).trans
        (eL.symm_apply_apply (q v))
    · rfl
  have hF : Continuous F := by
    rw [← continuousOn_univ, show (univ : Set (range L ∪ range β : Set X)) =
      Subtype.val ⁻¹' range L ∪ Subtype.val ⁻¹' R from Eq.symm (eq_univ_of_forall fun x => by
        rcases x.2 with h | ⟨⟨t, v⟩, hx⟩
        · exact Or.inl h
        · rcases lt_or_ge t 0 with ht | ht
          · exact Or.inl (show (x : X) ∈ range L from hx.symm ▸ hneg t ht v)
          · exact Or.inr (show (x : X) ∈ R from hx ▸ (hβR t v).2 ht))]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (hLc.isClosed_range.preimage continuous_subtype_val) (hR.preimage continuous_subtype_val)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr (f := fun x : (Subtype.val ⁻¹' range L :
        Set (range L ∪ range β : Set X)) => eL.symm ⟨x.1.1, x.2⟩) (by fun_prop) fun x => ?_
      show eL.symm _ = dite _ _ _
      rw [dif_pos (show (x.1 : X) ∈ range L from x.2)]
    · rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr (f := fun x : (Subtype.val ⁻¹' R :
        Set (range L ∪ range β : Set X)) => q (eβ.symm ⟨x.1.1, hRβ x.1 x.2⟩).2) (by fun_prop)
        fun x => (hFR x.1 x.2).symm
  refine ⟨⟨F, hF⟩, fun a => hFL a _, fun t ht v => ?_⟩
  refine (hFR ⟨β (t, v), Or.inr ⟨(t, v), rfl⟩⟩ ((hβR t v).2 ht)).trans ?_
  exact congrArg (fun p : ℝ × P => q p.2) (eβ.symm_apply_apply (t, v))

/-- **A piece is a retract of its union with a collar.** -/
theorem exists_retraction_of_collar {L : C(A, X)} (hL : Injective L) {β : C(ℝ × P, X)}
    (hβ : IsEmbedding β) {q : C(P, A)} (h0 : ∀ v, β (0, v) = L (q v)) {R : Set X}
    (hR : IsClosed R) (hLR : ∀ a, L a ∈ R → ∃ v, L a = β (0, v))
    (hβR : ∀ t v, β (t, v) ∈ R ↔ 0 ≤ t) (hneg : ∀ t < (0 : ℝ), ∀ v, β (t, v) ∈ range L) :
    ∃ ρ : C((range L ∪ range β : Set X), A),
      (∀ a, ρ ⟨L a, Or.inl ⟨a, rfl⟩⟩ = a) ∧
      ∀ v, ρ ⟨β (0, v), Or.inr ⟨(0, v), rfl⟩⟩ = q v :=
  let ⟨ρ, h1, h2⟩ := exists_retraction_of_collar_forall_nonneg hL hβ h0 hR hLR hβR hneg
  ⟨ρ, h1, h2 0 le_rfl⟩

end Knot.CassonGordon
