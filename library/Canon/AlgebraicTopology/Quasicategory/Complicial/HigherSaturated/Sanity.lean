import Canon.AlgebraicTopology.Quasicategory.Complicial.HigherSaturated
import Canon.AlgebraicTopology.Quasicategory.Complicial.Saturated
import Canon.Lemmas.ComplementaryLemmas.IdentityMarkedNerve
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Tests for saturated complicial sets

A maximally marked simplicial set is saturated, and some complicial set is not. In a saturated
complicial set the equivalences between vertices are thin, so that it is 1-saturated.
-/

section

universe u

open CategoryTheory Simplicial MorphismProperty Opposite

namespace SSet.Stratified

/-- Where every simplex is thin, so is every equivalence. -/
theorem isSaturated_maximal (S : SSet.{u}) : (maximal S).IsSaturated := by
  rintro _ _ _ ⟨p⟩ f
  exact ⟨⟨f.hom, fun _ _ _ ↦ trivial⟩, Hom.ext (Category.id_comp _)⟩

/-- A complicial set need not be saturated: with two isomorphic objects and only the identities thin
there is an equivalence that is not thin. -/
theorem exists_isComplicial_not_isSaturated :
    ∃ X : Stratified.{0}, X.IsComplicial ∧ ¬ X.IsSaturated :=
  letI : Preorder Bool := Preorder.lift fun _ ↦ ()
  ⟨ComplementaryLemmas.identityMarkedNerve Bool, ComplementaryLemmas.isComplicial_identityMarkedNerve, fun h ↦
    Bool.false_ne_true (ComplementaryLemmas.isSaturated_identityMarkedNerve_iff.1 h _ _
      (le_refl ()) (le_refl ()))⟩

/-- If a non-degenerate simplex has a thin image, so has every simplex with the same vertices. -/
theorem app_mem_thin_of_range {X : Stratified.{u}} {A : SSet.{u}} {n k : ℕ} (i : A ⟶ Δ[n]) [Mono i]
    (f : A ⟶ X.toSSet) {φ : Δ[k + 1] ⟶ A} (hφ : StrictMono (yonedaEquiv (φ ≫ i)))
    (hf : yonedaEquiv (φ ≫ f) ∈ X.thin k) {m : ℕ} (x : A _⦋m + 1⦌)
    (hx : Set.range (i.app _ x) = Set.range (yonedaEquiv (φ ≫ i))) : f.app _ x ∈ X.thin m := by
  by_cases h : i.app _ x ∈ Δ[n].degenerate (m + 1)
  · exact X.degenerate_subset m (degenerate_app_apply ((degenerate_iff_of_mono i x).1 h) f)
  rw [mem_degenerate_iff_notMem_nonDegenerate, not_not,
    stdSimplex.mem_nonDegenerate_iff_strictMono] at h
  obtain rfl : m = k := by
    have h1 := Set.ncard_range_of_injective h.injective
    rw [hx, Set.ncard_range_of_injective hφ.injective] at h1
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    omega
  obtain rfl : x = yonedaEquiv φ :=
    (mono_iff_injective (i.app (op ⦋m + 1⦌))).1 inferInstance
      ((DFunLike.coe_injective (Set.range_injOn_strictMono h hφ hx)).trans (yonedaEquiv_comp φ i))
  exact hf

/-- If a face of a simplex has a thin image, then so has every simplex with the same vertices. -/
theorem app_mem_thin_of_face {X : Stratified.{u}} {A : SSet.{u}} (i : A ⟶ Δ[3]) [Mono i]
    (f : A ⟶ X.toSSet) {j : Fin 4} {φ : Δ[2] ⟶ A} (hφ : φ ≫ i = stdSimplex.δ j) {σ : X.toSSet _⦋2⦌}
    (hσ : σ ∈ X.thin 1) (hf : φ ≫ f = yonedaEquiv.symm σ) {m : ℕ} (x : A _⦋m + 1⦌)
    (hx : Set.range (i.app _ x) = {j}ᶜ) : f.app _ x ∈ X.thin m := by
  refine app_mem_thin_of_range i f (φ := φ) ?_ ?_ x (hx.trans ?_)
  · rw [hφ]
    exact Fin.strictMono_succAbove j
  · rwa [hf, Equiv.apply_symm_apply]
  · rw [hφ]
    exact (Fin.range_succAbove j).symm

/-- An equivalence `e` between vertices of a complicial set is the edge `{1, 2}` of a 3-simplex with
degenerate edges `{0, 2}` and `{1, 3}` whose faces are all thin. -/
theorem IsComplicial.exists_tetrahedron {X : Stratified.{u}} (hc : X.IsComplicial)
    {e : X.toSSet _⦋1⦌} (he : X.IsEquivalenceEdge e) :
    ∃ g : admissibleSimplex 3 1 Set.univ ⟶ X, ∃ σ τ : X.toSSet _⦋2⦌,
      stdSimplex.δ 0 ≫ g.hom = yonedaEquiv.symm σ ∧ stdSimplex.δ 3 ≫ g.hom = yonedaEquiv.symm τ ∧
        X.toSSet.δ 2 σ = e ∧ X.toSSet.δ 1 σ ∈ X.toSSet.degenerate 1 ∧
          X.toSSet.δ 1 τ ∈ X.toSSet.degenerate 1 := by
  obtain ⟨⟨σ, hσ, h2, h1⟩, τ, hτ, h0, h1'⟩ := he
  let s : X.toSSet _⦋2⦌ := X.toSSet.σ 1 (X.toSSet.δ 2 τ)
  obtain ⟨φ, hφ0, hφ2, hφ3⟩ := horn₃₁.exists_desc (yonedaEquiv.symm σ) (yonedaEquiv.symm s)
    (yonedaEquiv.symm τ) (by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, h2, h0]) (by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, h1]
      congr 1
      refine Eq.trans ?_ (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).symm
      congr 1
      exact (congrArg _ h0.symm).trans (δ_comp_δ_apply (i := 0) (j := 1) (by decide) τ).symm) (by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
      congr 1
      exact δ_comp_σ_succ_apply 1 _)
  obtain ⟨g, hg⟩ := hc _ (Or.inl (ofHoms.mk (f := fun p : (n : ℕ) × Fin (n + 2) ↦
    (admissibleSimplex.{u} (p.1 + 1) p.2).restrictι Λ[p.1 + 1, p.2]) ⟨2, 1⟩)) ⟨φ, by
      rintro m x (hx | hx | ⟨_, h, -⟩)
      · exact X.degenerate_subset m
          (degenerate_app_apply ((degenerate_iff_of_mono Λ[3, 1].ι x).1 hx) φ)
      · refine app_mem_thin_of_face Λ[3, 1].ι φ (horn.ι_ι _ _ _) hτ hφ3 x ?_
        obtain ⟨j, hj, hxj⟩ := (mem_horn_iff_notMem_range x.1 1).1 x.2
        have key : ∀ j : Fin 4, j = 3 ∨ (j : ℕ) + 1 = (1 : Fin 4) ∨ j = 1 ∨
            (j : ℕ) = (1 : Fin 4) + 1 := by decide
        obtain rfl := (key j).resolve_right fun h ↦ hxj (hx j h)
        exact Set.eq_of_subset_of_subset (fun i hi h ↦ hxj (h ▸ hi)) fun i hi ↦
          hx i ((key i).resolve_left hi)
      · exact h.elim⟩
  have hg' : Λ[3, 1].ι ≫ g.hom = φ := congrArg Hom.hom hg
  have hface {j : Fin 4} (hj : j ≠ 1) {ρ : X.toSSet _⦋2⦌}
      (h : horn.ι 1 j hj ≫ φ = yonedaEquiv.symm ρ) :
      stdSimplex.δ j ≫ g.hom = yonedaEquiv.symm ρ :=
    (congrArg (· ≫ g.hom) (horn.ι_ι 1 j hj)).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (horn.ι 1 j hj ≫ ·) hg').trans h))
  have hg0 := hface _ hφ0
  have hg2 := hface _ hφ2
  have hj : complicialThinnessExtensions
      (⟨𝟙 _, fun _ _ h ↦ Or.imp_right (Or.imp_right fun ⟨j, _, hj⟩ ↦ ⟨j, trivial, hj⟩) h⟩ :
        admissibleSimplex.{u} 3 1 {j | (j : ℕ) + 1 = (1 : Fin 4) ∨ (j : ℕ) = (1 : Fin 4) + 1} ⟶
          admissibleSimplex 3 1 Set.univ) := ofHoms.mk (⟨1, 1⟩ : (n : ℕ) × Fin (n + 3))
  obtain ⟨g', h'⟩ := hc _ (Or.inr hj) ⟨g.hom, by
      rintro m x (hx | hx | ⟨j, hj, hx⟩)
      · exact g.map_thin m x (Or.inl hx)
      · exact g.map_thin m x (Or.inr (Or.inl hx))
      · have hj' : j = 0 ∨ j = 2 := by
          revert hj
          clear hx
          revert j
          decide
        rcases hj' with rfl | rfl
        · exact app_mem_thin_of_face (𝟙 _) g.hom (Category.comp_id _) hσ hg0 x hx
        · exact app_mem_thin_of_face (𝟙 _) g.hom (Category.comp_id _)
            (X.degenerate_subset 1 (X.toSSet.σ_mem_degenerate _ _)) hg2 x hx⟩
  have h : g'.hom = g.hom := (Category.id_comp _).symm.trans (congrArg Hom.hom h')
  exact ⟨g', σ, τ, by rw [h, hg0], by rw [h, hface _ hφ3], h2,
    h1 ▸ X.toSSet.σ_mem_degenerate _ _, h1' ▸ X.toSSet.σ_mem_degenerate _ _⟩

/-- The edge of the 3-simplex that misses two given vertices. -/
theorem range_δ_comp_δ {i : Fin 3} {j k l : Fin 4} (hk : j.succAbove (i.succAbove 0) = k)
    (hl : j.succAbove (i.succAbove 1) = l) :
    StrictMono (yonedaEquiv ((stdSimplex.{u}.δ i ≫ stdSimplex.δ j) ≫ 𝟙 _)) ∧
      {k, l} = Set.range (yonedaEquiv ((stdSimplex.{u}.δ i ≫ stdSimplex.δ j) ≫ 𝟙 _)) := by
  refine ⟨(Fin.strictMono_succAbove j).comp (Fin.strictMono_succAbove i), ?_⟩
  ext m
  constructor
  · rintro (rfl | rfl)
    exacts [⟨0, hk⟩, ⟨1, hl⟩]
  · rintro ⟨t, rfl⟩
    fin_cases t
    exacts [Or.inl hk, Or.inr hl]

/-- In a saturated complicial set every equivalence between vertices is thin. -/
theorem IsSaturated.isOneSaturated {X : Stratified.{u}} (hX : X.IsSaturated)
    (hc : X.IsComplicial) : X.IsOneSaturated := by
  refine ⟨hc, fun e he ↦ ?_⟩
  obtain ⟨g, σ, τ, hσ, hτ, h2, h1, h1'⟩ := hc.exists_tetrahedron he
  have hedge (i : Fin 3) (j : Fin 4) {ρ : X.toSSet _⦋2⦌}
      (h : stdSimplex.δ j ≫ g.hom = yonedaEquiv.symm ρ) :
      yonedaEquiv ((stdSimplex.δ i ≫ stdSimplex.δ j) ≫ g.hom) = X.toSSet.δ i ρ :=
    (congrArg yonedaEquiv ((Category.assoc _ _ _).trans ((congrArg (stdSimplex.δ i ≫ ·) h).trans
      (stdSimplex.δ_comp_yonedaEquiv_symm ρ i)))).trans (Equiv.apply_symm_apply _ _)
  obtain ⟨g', h'⟩ := hX _ (ofHoms.mk (⟨0, 0⟩ : ℕ × ℕ)) ⟨g.hom, by
    rintro m x (hx | hx)
    · exact g.map_thin m x (Or.inl hx)
    · change (Δ[3] : SSet.{u}) _⦋m + 1⦌ at x
      have hr : {i : Fin 4 | (⟨0 + i, by omega⟩ : Fin 4) ∈ Set.range x} = Set.range x := by
        simp only [zero_add, Fin.eta, Set.ofPred_mem_eq]
      rcases hr ▸ hx with h | h | h
      · have hr := range_δ_comp_δ (i := 1) (j := 3) (k := 0) (l := 2) rfl rfl
        exact app_mem_thin_of_range (𝟙 _) g.hom hr.1
          ((hedge 1 3 hτ).symm ▸ X.degenerate_subset 0 h1') x (h.trans hr.2)
      · have hr := range_δ_comp_δ (i := 1) (j := 0) (k := 1) (l := 3) rfl rfl
        exact app_mem_thin_of_range (𝟙 _) g.hom hr.1
          ((hedge 1 0 hσ).symm ▸ X.degenerate_subset 0 h1) x (h.trans hr.2)
      · refine g.map_thin m x (Or.inr ?_)
        by_cases hj : ∃ j, j ∉ Set.range x
        · obtain ⟨j, hj⟩ := hj
          refine Or.inr ⟨j, trivial, Set.eq_of_subset_of_ncard_le (fun i hi h ↦ hj (h ▸ hi)) ?_⟩
          rw [Set.ncard_compl, Set.ncard_singleton]
          simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
          omega
        · push Not at hj
          exact Or.inl fun i _ ↦ hj i⟩
  have h : g'.hom = g.hom := (Category.id_comp _).symm.trans (congrArg Hom.hom h')
  have := g'.map_thin 0 (yonedaEquiv (stdSimplex.δ 2 ≫ stdSimplex.δ 0))
    (Or.inr ⟨1, ⟨0, rfl⟩, 2, ⟨1, rfl⟩, by decide⟩)
  rw [h] at this
  rw [← h2, ← hedge 2 0 hσ]
  exact this

end SSet.Stratified

end
