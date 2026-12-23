/-
Sums over the lifts of singular simplices to a regular covering of an open set.
-/
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.SingularHomology.CyclicCoveringWang
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Sums over lifts

Let `p : E → U` be the quotient covering of a group `G` that acts on `E`, where `U` is an open
subset of a space `X`.  A singular simplex of `X` has lifts to `E` exactly when it lies in `U`, and
only finitely many of them meet a given compact subset `K` of `E`.  The sum of a cochain which
vanishes off `K` over the lifts that meet `K` is the *transfer* of the cochain: it commutes with the
coboundary on the simplices in `U` and off the image of `K`.  On chains the lifts meeting `K` give a
map that commutes with the boundary up to chains off `K`.

## Main results

* `CassonGordon.coverProj`: the covering as a map to `X`.
* `CassonGordon.translate`: the translations of the group as maps.
* `CassonGordon.liftsMeeting`: the lifts of a simplex that meet a set.
* `CassonGordon.finite_liftsMeeting`: they are finitely many for a compact set.
* `CassonGordon.finsum_liftsMeeting_map`: compatibility with the face maps.
* `CassonGordon.singularCoboundary_liftSum`: the transfer and the coboundary.
* `CassonGordon.singularChainBoundary_liftChain`: the lift of chains and the boundary.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

noncomputable section

namespace CassonGordon

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {G : Type*} [AddGroup G]
  [AddAction G E] {U : Set X} {p : E → ↥U}

/-- A covering of a subset as a map to the ambient space. -/
def coverProj (hp : IsAddQuotientCoveringMap p G) : C(E, X) :=
  ⟨fun e => (p e : X), continuous_subtype_val.comp hp.continuous⟩

/-- The translation by an element of the group, as a continuous map. -/
def translate (hp : IsAddQuotientCoveringMap p G) (g : G) : C(E, E) :=
  ⟨fun e => g +ᵥ e, hp.continuous_const_vadd g⟩

variable (hp : IsAddQuotientCoveringMap p G)

/-- The projection takes values in `U`. -/
theorem coverProj_mem (e : E) : coverProj hp e ∈ U := (p e).2

/-- The projection does not see the deck transformations. -/
theorem coverProj_vadd (j : G) (e : E) : coverProj hp (j +ᵥ e) = coverProj hp e :=
  congrArg Subtype.val (hp.map_vadd j)

include hp in
/-- Only finitely many deck transformations carry a point of a compact set into it. -/
theorem finite_setOf_vadd_mem [T2Space X] {L : Set E} (hL : IsCompact L) :
    {j | ∃ x ∈ L, (j : G) +ᵥ x ∈ L}.Finite := by
  have hS : IsCompact {xy | (xy : E × E) ∈ L ×ˢ L ∧ coverProj hp xy.1 = coverProj hp xy.2} :=
    (hL.prod hL).inter_right (isClosed_eq ((coverProj hp).continuous.comp continuous_fst)
      ((coverProj hp).continuous.comp continuous_snd))
  have hnhd : ∀ xy ∈ {xy | (xy : E × E) ∈ L ×ˢ L ∧ coverProj hp xy.1 = coverProj hp xy.2},
      ∃ N ∈ nhds xy, {j | ∃ x, (x, (j : G) +ᵥ x) ∈ N}.Subsingleton := by
    rintro ⟨x, y⟩ ⟨-, hxy⟩
    obtain ⟨j, hj : j +ᵥ x = y⟩ := hp.apply_eq_iff_mem_orbit.1 (Subtype.ext hxy.symm)
    subst hj
    obtain ⟨V, hV, hV'⟩ := hp.disjoint x
    have hjV : (fun z => j +ᵥ z) '' V ∈ nhds (j +ᵥ x) := by
      refine Filter.mem_of_superset ((hp.continuous_const_vadd (-j)).continuousAt.preimage_mem_nhds
        (by rwa [neg_vadd_vadd])) fun z hz => ⟨(-j) +ᵥ z, hz, vadd_neg_vadd j z⟩
    refine ⟨V ×ˢ ((fun z => j +ᵥ z) '' V), prod_mem_nhds hV hjV, ?_⟩
    have key : ∀ i : G, (∃ a, (a, i +ᵥ a) ∈ V ×ˢ ((fun z => j +ᵥ z) '' V)) → i = j := by
      rintro i ⟨a, ha, b, hb, hab⟩
      have h1 : ((-j + i) +ᵥ a) = b := by
        rw [add_vadd]
        exact (congrArg ((-j) +ᵥ ·) hab.symm).trans (neg_vadd_vadd j b)
      exact (neg_add_eq_zero.1 (hV' (-j + i) ⟨b, ⟨a, ha, h1⟩, hb⟩)).symm
    exact fun i hi i' hi' => (key i hi).trans (key i' hi').symm
  choose! N hN hN' using hnhd
  obtain ⟨t, ht, hcov⟩ := hS.elim_nhds_subcover N hN
  refine (t.finite_toSet.biUnion fun xy hxy => (hN' xy (ht xy hxy)).finite).subset ?_
  rintro j ⟨x, hx, hjx⟩
  obtain ⟨xy, hxy, h⟩ := mem_iUnion₂.1
    (hcov (a := (x, j +ᵥ x)) ⟨⟨hx, hjx⟩, (coverProj_vadd hp j x).symm⟩)
  exact mem_iUnion₂.2 ⟨xy, hxy, x, h⟩

variable {n : ℕ}

/-- The singular simplices of `E` that lift the simplex `σ` and meet `K`. -/
def liftsMeeting (K : Set E) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    Set ((TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :=
  {σ' | singularSimplexMap n (coverProj hp) σ' = σ ∧ ∃ t, SingularSimplex.toMap σ' t ∈ K}

/-- Every simplex in `U` lifts, with any prescribed lift of one of its points. -/
theorem exists_lift_simplex (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (hσ : ∀ t, SingularSimplex.toMap σ t ∈ U) (t₀ : stdSimplex ℝ (Fin (n + 1))) (e₀ : E)
    (he₀ : coverProj hp e₀ = SingularSimplex.toMap σ t₀) :
    ∃ σ' : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌,
      singularSimplexMap n (coverProj hp) σ' = σ ∧ SingularSimplex.toMap σ' t₀ = e₀ := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    (⟨fun t => ⟨SingularSimplex.toMap σ t, hσ t⟩,
      (SingularSimplex.toMap σ).continuous.subtype_mk hσ⟩ :
      C(stdSimplex ℝ (Fin (n + 1)), ↥U)) t₀ e₀ (Subtype.ext he₀)
  refine ⟨SingularSimplex.ofMap F, SingularSimplex.ext_toMap fun t => ?_, ?_⟩
  · rw [toMap_singularSimplexMap, SingularSimplex.toMap_ofMap]
    exact congrArg Subtype.val (congrFun hF t)
  · rw [SingularSimplex.toMap_ofMap]
    exact hF0

/-- Two lifts of a simplex that agree at a point are equal. -/
theorem lift_simplex_unique {σ₁ σ₂ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌}
    (h : singularSimplexMap n (coverProj hp) σ₁ = singularSimplexMap n (coverProj hp) σ₂)
    {t₀ : stdSimplex ℝ (Fin (n + 1))}
    (h0 : SingularSimplex.toMap σ₁ t₀ = SingularSimplex.toMap σ₂ t₀) : σ₁ = σ₂ := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have h1 := hp.isCoveringMap.eq_of_comp_eq (SingularSimplex.toMap σ₁).continuous
    (SingularSimplex.toMap σ₂).continuous (funext fun t => Subtype.ext
      (congrArg (fun τ => SingularSimplex.toMap τ t) h)) t₀ h0
  exact SingularSimplex.ext_toMap fun t => congrFun h1 t

/-- Only finitely many lifts of a simplex meet a compact set. -/
theorem finite_liftsMeeting [T2Space X] {K : Set E} (hK : IsCompact K)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) : (liftsMeeting hp K σ).Finite := by
  by_cases hne : (liftsMeeting hp K σ).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact finite_empty
  obtain ⟨σ₀, hσ₀, -⟩ := hne
  have hL : IsCompact (range (SingularSimplex.toMap σ₀) ∪ K) :=
    (isCompact_range (SingularSimplex.toMap σ₀).continuous).union hK
  refine ((finite_setOf_vadd_mem hp hL).image fun j : G =>
    singularSimplexMap n (translate hp j) σ₀).subset ?_
  rintro σ' ⟨hσ', t, ht⟩
  have h : p (SingularSimplex.toMap σ' t) = p (SingularSimplex.toMap σ₀ t) :=
    Subtype.ext (congrArg (fun τ => SingularSimplex.toMap τ t) (hσ'.trans hσ₀.symm))
  obtain ⟨j, hj : j +ᵥ SingularSimplex.toMap σ₀ t = _⟩ := hp.apply_eq_iff_mem_orbit.1 h
  refine ⟨j, ⟨_, Or.inl (mem_range_self t), by rw [hj]; exact Or.inr ht⟩, ?_⟩
  refine lift_simplex_unique hp (SingularSimplex.ext_toMap fun s => ?_) (t₀ := t) ?_
  · rw [hσ', ← hσ₀]
    exact coverProj_vadd hp j _
  · exact hj

/-- **Lifts and face maps.**  The values, at a face of the lifts of a simplex `σ` in `U`, of a
function that vanishes on the simplices missing `K` add up to its values at the lifts of that
face. -/
theorem finsum_liftsMeeting_map {A : Type*} [AddCommMonoid A] {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    {K : Set E} (Φ : (TopCat.toSSet.obj (TopCat.of E)) _⦋m⦌ → A)
    (hΦ : ∀ ρ, (∀ t, SingularSimplex.toMap ρ t ∉ K) → Φ ρ = 0)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (hσ : ∀ t, SingularSimplex.toMap σ t ∈ U) :
    ∑ᶠ σ' ∈ liftsMeeting hp K σ, Φ ((TopCat.toSSet.obj (TopCat.of E)).map f.op σ') =
      ∑ᶠ ρ ∈ liftsMeeting hp K ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ), Φ ρ := by
  rw [← finsum_mem_inter_support, ← finsum_mem_inter_support Φ]
  refine finsum_mem_eq_of_bijOn (fun σ' => (TopCat.toSSet.obj (TopCat.of E)).map f.op σ')
    ⟨?_, ?_, ?_⟩ fun _ _ => rfl
  · rintro σ' ⟨⟨hσ', -⟩, hne⟩
    refine ⟨⟨?_, ?_⟩, hne⟩
    · rw [← hσ']
      exact NatTrans.naturality_apply (TopCat.toSSet.map (TopCat.ofHom (coverProj hp))) f.op σ'
    · by_contra hc
      exact hne (hΦ _ fun t ht => hc ⟨t, ht⟩)
  · rintro σ₁ ⟨⟨h₁, -⟩, -⟩ σ₂ ⟨⟨h₂, -⟩, -⟩ h
    refine lift_simplex_unique hp (h₁.trans h₂.symm)
      (t₀ := stdSimplex.map f.toOrderHom (stdSimplex.vertex 0)) ?_
    rw [← SingularSimplex.toMap_map_op_apply, ← SingularSimplex.toMap_map_op_apply]
    exact congrArg (fun τ => SingularSimplex.toMap τ (stdSimplex.vertex 0)) h
  · rintro ρ ⟨⟨hρ, t, ht⟩, hne⟩
    have hb : coverProj hp (SingularSimplex.toMap ρ t) =
        SingularSimplex.toMap σ (stdSimplex.map f.toOrderHom t) := by
      rw [← SingularSimplex.toMap_map_op_apply]
      exact congrArg (fun τ => SingularSimplex.toMap τ t) hρ
    obtain ⟨σ', hσ', hσ't⟩ := exists_lift_simplex hp σ hσ _ _ hb
    have he : (TopCat.toSSet.obj (TopCat.of E)).map f.op σ' = ρ := by
      refine lift_simplex_unique hp ?_ (t₀ := t) ?_
      · rw [hρ, ← hσ']
        exact (NatTrans.naturality_apply (TopCat.toSSet.map (TopCat.ofHom (coverProj hp))) f.op
          σ').symm.symm
      · rw [SingularSimplex.toMap_map_op_apply, hσ't]
    exact ⟨σ', ⟨⟨hσ', _, hσ't.symm ▸ ht⟩, show Φ _ ≠ 0 by rw [he]; exact hne⟩, he⟩

/-- A simplex that misses the image of `K` has no lift that meets `K`. -/
theorem liftsMeeting_eq_empty_of_forall_notMem {K : Set E}
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌}
    (hσ : ∀ t, SingularSimplex.toMap σ t ∉ coverProj hp '' K) : liftsMeeting hp K σ = ∅ := by
  refine eq_empty_of_forall_notMem fun σ' ⟨h, t, ht⟩ => hσ t ⟨_, ht, ?_⟩
  exact congrArg (fun τ => SingularSimplex.toMap τ t) h

/-- The **transfer** of a cochain: the sum of its values at the lifts that meet `K`. -/
def liftSum {R : Type*} [CommRing R] (K : Set E) (φ : singularCochain E R n) :
    singularCochain X R n :=
  fun σ => ∑ᶠ σ' ∈ liftsMeeting hp K σ, φ σ'

/-- The transfer vanishes off the image of `K`. -/
theorem isVanishingOn_liftSum {R : Type*} [CommRing R] (K : Set E) (φ : singularCochain E R n) :
    IsVanishingOn (liftSum hp K φ) (coverProj hp '' K)ᶜ := fun σ hσ => by
  rw [liftSum, liftsMeeting_eq_empty_of_forall_notMem hp hσ, finsum_mem_empty]

/-- The transfer of a cocycle which vanishes off the compact set `K` has coboundary zero on the
simplices in `U`. -/
theorem singularCoboundary_liftSum {R : Type*} [CommRing R] [T2Space X] {K : Set E}
    (hK : IsCompact K) {φ : singularCochain E R n} (hφK : IsVanishingOn φ Kᶜ)
    (hφ : singularCoboundary R E R n φ = 0) :
    IsVanishingOn (singularCoboundary R X R n (liftSum hp K φ)) U := fun σ hσ => by
  rw [singularCoboundary_apply_eq_sum]
  have h : ∀ i : Fin (n + 2), liftSum hp K φ ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
      ∑ᶠ σ' ∈ liftsMeeting hp K σ, φ ((TopCat.toSSet.obj (TopCat.of E)).δ i σ') := fun i =>
    (finsum_liftsMeeting_map hp (SimplexCategory.δ i) φ (fun ρ hρ => hφK ρ hρ) σ hσ).symm
  simp only [h]
  simp only [finsum_mem_eq_finite_toFinset_sum _ (finite_liftsMeeting hp hK σ), Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ' _ => ?_
  exact (singularCoboundary_apply_eq_sum R E R n φ σ').symm.trans (congrFun hφ σ')

/-- The lift of chains: each simplex goes to the sum of its lifts that meet `K`. -/
def liftChain (K : Set E) : singularChain X n →ₗ[ℤ] singularChain E n :=
  Finsupp.linearCombination ℤ fun σ => ∑ᶠ σ' ∈ liftsMeeting hp K σ, Finsupp.single σ' 1

/-- The value of a cochain on the lift of a simplex. -/
theorem linearCombination_liftChain_single {R : Type*} [CommRing R] [T2Space X] {K : Set E}
    (hK : IsCompact K) (φ : singularCochain E R n) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    Finsupp.linearCombination ℤ φ (liftChain hp K (Finsupp.single σ 1)) =
      liftSum hp K φ σ := by
  rw [liftChain, Finsupp.linearCombination_single, one_smul, liftSum,
    finsum_mem_eq_finite_toFinset_sum _ (finite_liftsMeeting hp hK σ),
    finsum_mem_eq_finite_toFinset_sum _ (finite_liftsMeeting hp hK σ), map_sum]
  exact Finset.sum_congr rfl fun σ' _ => by rw [Finsupp.linearCombination_single, one_smul]

/-- **The lift of chains commutes with the boundary** up to chains off the compact set. -/
theorem singularChainBoundary_liftChain [T2Space X] {K : Set E} (hK : IsCompact K)
    {c : singularChain X n} (hc : c ∈ singularChainsIn X U n) :
    singularChainBoundary E n (liftChain hp K c) - liftChain hp K (singularChainBoundary X n c) ∈
      singularChainsIn E Kᶜ (n - 1) := by
  classical
  have key : ∀ σ ∈ c.support,
      singularChainBoundary E n (liftChain hp K (Finsupp.single σ 1)) -
        liftChain hp K (singularChainBoundary X n (Finsupp.single σ 1)) ∈
          singularChainsIn E Kᶜ (n - 1) := by
    intro σ hσc
    cases n with
    | zero =>
      simp [singularChainBoundary]
    | succ m =>
      have hσ := (mem_singularChainsIn_iff c).1 hc σ hσc
      let Φ : (TopCat.toSSet.obj (TopCat.of E)) _⦋m⦌ → singularChain E m := fun ρ =>
        if ∀ t, SingularSimplex.toMap ρ t ∉ K then 0 else Finsupp.single ρ 1
      have hF := finite_liftsMeeting hp hK σ
      have h1 : ∀ i : Fin (m + 2),
          liftChain hp K (Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) 1) =
            ∑ᶠ σ' ∈ liftsMeeting hp K σ, Φ ((TopCat.toSSet.obj (TopCat.of E)).δ i σ') := by
        intro i
        refine Eq.trans ?_ (finsum_liftsMeeting_map hp (SimplexCategory.δ i) Φ
          (fun ρ hρ => if_pos hρ) σ hσ).symm
        rw [liftChain, Finsupp.linearCombination_single, one_smul]
        refine finsum_mem_congr rfl fun ρ hρ => ?_
        obtain ⟨t, ht⟩ := hρ.2
        exact (if_neg fun h => h t ht).symm
      rw [singularChainBoundary_single_succ, map_sum]
      simp only [map_zsmul, h1]
      rw [liftChain, Finsupp.linearCombination_single, one_smul,
        finsum_mem_eq_finite_toFinset_sum _ hF, map_sum]
      simp only [singularChainBoundary_single_succ, finsum_mem_eq_finite_toFinset_sum _ hF,
        Finset.smul_sum]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun σ' _ => ?_
      rw [← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      simp only [Φ]
      split_ifs with h
      · rw [sub_zero]
        exact single_mem_singularChainsIn_of_forall_mem _ h 1
      · rw [sub_self]
        exact Submodule.zero_mem _
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum, map_sum,
    ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  rw [← Finsupp.smul_single_one σ (c σ), map_smul, map_smul, map_smul, map_smul, ← smul_sub]
  exact Submodule.smul_mem _ _ (key σ hσ)

end CassonGordon
