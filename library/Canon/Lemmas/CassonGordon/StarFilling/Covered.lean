/-
Sets covered by a finite quotient covering.
-/
import Canon.Lemmas.CassonGordon.Signature.QuotientCochains
import Canon.Lemmas.CassonGordon.StarFilling.Loops
import Canon.Lemmas.SingularCohomology.SphereClass

/-!
# Sets covered by a finite quotient covering

A closed rational cochain on a set in the image of a local homeomorphism, whose fibres are the
orbits of a free finite group, is exact on the set if its pull-back is exact on the preimage: a
primitive averaged over the group descends.

## Main results

* `CassonGordon.mem_coboundariesOn_of_covered`.
* `CassonGordon.subsingleton_singularCohomology_compl_zero`: the punctured space `ℝ⁴`.
-/

open Set Function Topology AlgebraicTopology

noncomputable section

namespace CassonGordon

variable {X E Γ : Type} [TopologicalSpace X] [TopologicalSpace E] [T2Space E]
  [LocallyCompactSpace E] [CommGroup Γ] [Finite Γ] [MulAction Γ E] [ContinuousConstSMul Γ E]
  [IsCancelSMul Γ E] (K : Subgroup Γ)

instance : ContinuousConstSMul K E := ⟨fun g => continuous_const_smul (g : Γ)⟩

/-- A local homeomorphism with the orbits as fibres is a quotient covering of its range. -/
theorem isQuotientCoveringMap_mapInto_range (P : C(E, X)) (hP : IsLocalHomeomorph P)
    (hfib : ∀ e e', P e = P e' ↔ ∃ g ∈ K, g • e' = e) :
    IsQuotientCoveringMap (mapInto (S := range P) P mem_range_self) K := by
  have hopen : IsOpenMap (mapInto (S := range P) P mem_range_self) := fun V hV => by
    refine isOpen_induced_iff.2 ⟨P '' V, hP.isOpenMap V hV, ?_⟩
    ext y
    exact ⟨fun ⟨v, hv, e⟩ => ⟨v, hv, Subtype.ext e⟩, fun ⟨v, hv, e⟩ => ⟨v, hv, congrArg Subtype.val e⟩⟩
  refine (hopen.isQuotientMap (mapInto (S := range P) P mem_range_self).continuous
    ?_).isQuotientCoveringMap_of_properlyDiscontinuousSMul fun {e e'} => ?_
  · rintro ⟨y, e, rfl⟩
    exact ⟨e, rfl⟩
  · refine ⟨fun h => ?_, fun ⟨g, h⟩ => Subtype.ext ((hfib e e').2 ⟨g, g.2, h⟩)⟩
    obtain ⟨g, hg, h'⟩ := (hfib e e').1 (congrArg Subtype.val h)
    exact ⟨⟨g, hg⟩, h'⟩

/-- **A closed cochain on a covered set is exact if its pull-back is.** -/
theorem mem_coboundariesOn_of_covered (P : C(E, X)) (hP : IsLocalHomeomorph P)
    (hfib : ∀ e e', P e = P e' ↔ ∃ g ∈ K, g • e' = e) {S : Set X} (hS : S ⊆ range P) {k : ℕ}
    {η : singularCochain X ℚ (k + 1)}
    (hb : singularCochainMap ℚ ℚ (k + 1) P η ∈ coboundariesOn (P ⁻¹' S) (k + 1)) :
    η ∈ coboundariesOn S (k + 1) := by
  have : Fintype K := Fintype.ofFinite _
  obtain ⟨b, hb⟩ := mem_coboundariesOn_succ.1 hb
  set p := mapInto (S := range P) P mem_range_self with hpdef
  have hp := isQuotientCoveringMap_mapInto_range K P hP hfib
  obtain ⟨ψ, hψ⟩ := exists_cochainMap_quotient_eq hp (φ := averageCochain hp k b)
    fun g => cochainMap_deck_average hp g b
  refine mem_coboundariesOn_succ.2 ⟨extendByZero (range P) ψ, fun σ hσ => ?_⟩
  obtain ⟨e₀, he₀⟩ := hS (hσ (stdSimplex.vertex 0))
  obtain ⟨τ, hτ, -⟩ := exists_lift_quotient hp (restrictSimplex σ fun s => hS (hσ s)) e₀
    (Subtype.ext (he₀.trans (toMap_restrictSimplex σ _ _).symm))
  have hσ' : singularSimplexMap (k + 1) P τ = σ := by
    rw [← singularSimplexMap_restrictSimplex σ (fun s => hS (hσ s)), ← hτ]
    exact SingularSimplex.ext_toMap fun _ => rfl
  have hτS : ∀ g : K, ∀ s, SingularSimplex.toMap τ s ∈ (fun e => g • e) ⁻¹' (P ⁻¹' S) :=
    fun g s => by
      show P (g • _) ∈ S
      rw [show P (g • SingularSimplex.toMap τ s) = P (SingularSimplex.toMap τ s) from
        (hfib _ _).2 ⟨g, g.2, rfl⟩]
      exact (congrArg (fun q => SingularSimplex.toMap q s) hσ').symm ▸ hσ s
  -- every translate of the primitive is one
  have hall : ∀ g : K, singularCochainMap ℚ ℚ (k + 1) P η τ =
      singularCochainMap ℚ ℚ (k + 1) (quotientDeck hp g) (singularCoboundary ℚ E ℚ k b) τ := by
    intro g
    have h := (hb.singularCochainMap ℚ (quotientDeck hp g)) τ (hτS g)
    rw [map_sub, Pi.sub_apply, sub_eq_zero] at h
    rw [← h, ← LinearMap.comp_apply, ← singularCochainMap_comp]
    refine congrArg η (SingularSimplex.ext_toMap fun s => ?_)
    exact ((hfib _ (SingularSimplex.toMap τ s)).2 ⟨g, g.2, rfl⟩).symm
  have hkey : singularCoboundary ℚ E ℚ k (averageCochain hp k b) τ =
      singularCochainMap ℚ ℚ (k + 1) P η τ := by
    rw [singularCoboundary_average, averageCochain_apply, Pi.smul_apply, Finset.sum_apply,
      Finset.sum_congr rfl fun g _ => (hall g).symm, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]
  rw [← hψ, ← singularCochainMap_singularCoboundary] at hkey
  rw [Pi.sub_apply, sub_eq_zero, ← hσ']
  refine hkey.symm.trans ?_
  have hext : singularCochainMap ℚ ℚ k P (extendByZero (range P) ψ) =
      singularCochainMap ℚ ℚ k p ψ := funext fun ρ =>
    (congrArg (extendByZero (range P) ψ) (SingularSimplex.ext_toMap fun _ => rfl)).trans
      (extendByZero_singularSimplexMap ψ (singularSimplexMap k p ρ))
  rw [singularCochainMap_singularCoboundary, ← hext, ← singularCochainMap_singularCoboundary]
  rfl

/-- The punctured space `ℝ⁴` has no rational cohomology in degrees one and two. -/
theorem subsingleton_singularCohomology_compl_zero {j : ℕ} (hj : j = 1 ∨ j = 2) :
    Subsingleton (singularCohomologyB ℚ ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) ℚ j) := by
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere ℚ 3
  obtain ⟨h⟩ := Metric.nonempty_homotopyEquiv_compl_zero_sphere (F := EuclideanSpace ℝ (Fin 4))
  have h0 : j ≠ 0 := by omega
  have := subsingleton_singularCohomology_of_subsingleton ℚ Unit ℚ h0
  refine ⟨fun a b => ?_⟩
  have hS : ∀ c : singularCohomologyB ℚ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ℚ j,
      c = 0 := fun c => by
    obtain ⟨u, hu⟩ := hx.low Unit j (by omega)
      (singularCohomologyB.map ℚ ℚ j (prodProjSnd Unit _) c)
    rw [@Subsingleton.elim _ this u 0, map_zero] at hu
    have h' := congrArg (singularCohomologyB.map ℚ ℚ j
      ((ContinuousMap.const _ ()).prodMk (ContinuousMap.id _))) hu
    rw [map_zero, singularCohomologyB.map_map] at h'
    refine Eq.trans ?_ h'.symm
    rw [show (prodProjSnd Unit (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).comp
      ((ContinuousMap.const _ ()).prodMk (ContinuousMap.id _)) = ContinuousMap.id _ from rfl,
      singularCohomologyB.map_id, LinearMap.id_apply]
  have hzero : ∀ a : singularCohomologyB ℚ ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) ℚ j,
      a = 0 := fun a => by
    have h' := singularCohomologyB.map_apply_eq_of_homotopic (R := ℚ) j h.left_inv a
    rw [← singularCohomologyB.map_map, hS (singularCohomologyB.map ℚ ℚ j _ a), map_zero,
      singularCohomologyB.map_id, LinearMap.id_apply] at h'
    exact h'.symm
  rw [hzero a, hzero b]

end CassonGordon
