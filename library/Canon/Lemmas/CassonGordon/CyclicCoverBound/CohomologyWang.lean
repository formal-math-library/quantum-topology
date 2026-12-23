/-
The Wang sequence of an infinite cyclic covering in rational cohomology.
-/
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.LinearAlgebra.Subquotient
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.SingularHomology.CyclicCoveringWang

/-!
# The Wang sequence in cohomology

For an infinite cyclic covering `p : E → Y` with deck transformation `t` the cochains of `Y` are
the `t`-invariant cochains of `E`, and `t^* - 1` is onto on cochains.  This gives an exact
sequence `→ H^k(Y) → H^k(E) → H^k(E) → H^{k+1}(Y) →`, natural in the covering.

## Main definitions

* `CassonGordon.wangConnecting`: the connecting map `H^k(E; ℚ) → H^{k+1}(Y; ℚ)`.

## Main results

* `CassonGordon.wangConnecting_eq_zero_iff`, `CassonGordon.map_proj_eq_zero_iff`,
  `CassonGordon.map_deck_eq_self_iff`: exactness.
* `CassonGordon.wangConnecting_map`: naturality.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set CyclicCovering Submodule

noncomputable section

namespace CassonGordon

/-- A function on the integers has a primitive. -/
theorem exists_forall_add_one_eq_add {A : Type*} [AddCommGroup A] (g : ℤ → A) :
    ∃ F : ℤ → A, ∀ j, F (j + 1) = F j + g j := by
  refine ⟨fun j => ∑ i ∈ Finset.Ico 0 j, g i - ∑ i ∈ Finset.Ico j 0, g i, fun j => ?_⟩
  rcases le_or_gt 0 j with h | h
  · have h1 : Finset.Ico (j + 1) (0 : ℤ) = ∅ := Finset.Ico_eq_empty (by omega)
    have h2 : Finset.Ico j (0 : ℤ) = ∅ := Finset.Ico_eq_empty (by omega)
    simp only [h1, h2, Finset.sum_empty, sub_zero]
    rw [Finset.sum_Ico_add_eq_sum_Ico_add_one h]
  · have h1 : Finset.Ico (0 : ℤ) (j + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    have h2 : Finset.Ico (0 : ℤ) j = ∅ := Finset.Ico_eq_empty (by omega)
    simp only [h1, h2, Finset.sum_empty, zero_sub]
    rw [← Finset.insert_Ico_add_one_left_eq_Ico h, Finset.sum_insert (by simp)]
    abel

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}
  (hp : IsAddQuotientCoveringMap p ℤ)

section Cochains

variable {n : ℕ}

/-- The action of the deck transformations on simplices. -/
theorem singularSimplexMap_deck_add (i j : ℤ) (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :
    singularSimplexMap n (deck hp (i + j)) σ =
      singularSimplexMap n (deck hp i) (singularSimplexMap n (deck hp j) σ) :=
  SingularSimplex.ext_toMap fun _ => add_vadd i j _

/-- The trivial deck transformation on simplices. -/
theorem singularSimplexMap_deck_zero (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :
    singularSimplexMap n (deck hp 0) σ = σ :=
  SingularSimplex.ext_toMap fun _ => zero_vadd ℤ _

/-- The projection forgets the deck transformations. -/
theorem singularSimplexMap_proj_deck (j : ℤ) (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :
    singularSimplexMap n (proj hp) (singularSimplexMap n (deck hp j) σ) =
      singularSimplexMap n (proj hp) σ :=
  SingularSimplex.ext_toMap fun _ => hp.map_vadd j

/-- Every simplex lifts. -/
theorem surjective_singularSimplexMap_proj :
    Function.Surjective (singularSimplexMap n (proj hp)) := fun σ => by
  obtain ⟨s, hs⟩ := surjective_proj_comp hp n (SingularSimplex.toMap σ)
  exact ⟨SingularSimplex.ofMap s, SingularSimplex.ext_toMap fun t => by
    rw [toMap_singularSimplexMap, SingularSimplex.toMap_ofMap]
    exact congrArg (fun f : C(stdSimplex ℝ (Fin (n + 1)), Y) => f t) hs⟩

/-- Two lifts of a simplex differ by a unique deck transformation. -/
theorem existsUnique_deck_of_proj_eq {σ σ' : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌}
    (h : singularSimplexMap n (proj hp) σ' = singularSimplexMap n (proj hp) σ) :
    ∃! j : ℤ, singularSimplexMap n (deck hp j) σ = σ' := by
  obtain ⟨j, hj⟩ := exists_deck_comp_eq_of_proj_comp_eq hp n (SingularSimplex.toMap σ)
    (SingularSimplex.toMap σ') (ContinuousMap.ext fun t =>
      (congrArg (fun τ => SingularSimplex.toMap τ t) h).symm)
  have hj' : singularSimplexMap n (deck hp j) σ = σ' :=
    SingularSimplex.ext_toMap fun t => (congrArg
      (fun f : C(stdSimplex ℝ (Fin (n + 1)), E) => f t) hj).symm
  refine ⟨j, hj', fun i hi => ?_⟩
  have h0 := eq_zero_of_deck_comp_eq hp n (SingularSimplex.toMap σ) (-j + i)
    (ContinuousMap.ext fun t => ?_)
  · omega
  · have h1 : i +ᵥ SingularSimplex.toMap σ t = j +ᵥ SingularSimplex.toMap σ t :=
      congrArg (fun τ => SingularSimplex.toMap τ t) (hi.trans hj'.symm)
    change (-j + i) +ᵥ SingularSimplex.toMap σ t = _
    rw [add_vadd, h1, neg_vadd_vadd]

/-- The pull-back of cochains along the covering is injective. -/
theorem injective_singularCochainMap_proj :
    Function.Injective (singularCochainMap ℚ ℚ n (proj hp)) := fun θ θ' h => funext fun σ => by
  obtain ⟨σ', rfl⟩ := surjective_singularSimplexMap_proj hp σ
  exact congrFun h σ'

/-- The pulled back cochains are invariant. -/
theorem singularCochainMap_deck_proj (j : ℤ) (θ : singularCochain Y ℚ n) :
    singularCochainMap ℚ ℚ n (deck hp j) (singularCochainMap ℚ ℚ n (proj hp) θ) =
      singularCochainMap ℚ ℚ n (proj hp) θ :=
  funext fun σ => congrArg θ (singularSimplexMap_proj_deck hp j σ)

/-- The invariant cochains are pulled back. -/
theorem exists_singularCochainMap_proj_eq {φ : singularCochain E ℚ n}
    (h : singularCochainMap ℚ ℚ n (deck hp 1) φ = φ) :
    ∃ θ, singularCochainMap ℚ ℚ n (proj hp) θ = φ := by
  choose s hs using surjective_singularSimplexMap_proj hp (n := n)
  refine ⟨fun σ => φ (s σ), funext fun σ' => ?_⟩
  obtain ⟨j, hj, -⟩ := existsUnique_deck_of_proj_eq hp
    (σ := σ') (σ' := s (singularSimplexMap n (proj hp) σ')) (hs _)
  have h1 : ∀ τ, φ (singularSimplexMap n (deck hp 1) τ) = φ τ := fun τ => congrFun h τ
  have hall : ∀ i : ℤ, φ (singularSimplexMap n (deck hp i) σ') = φ σ' := fun i => by
    induction i using Int.induction_on with
    | zero => rw [singularSimplexMap_deck_zero]
    | succ i ih => rw [add_comm, singularSimplexMap_deck_add, h1, ih]
    | pred i ih => rw [← ih, ← h1 (singularSimplexMap n (deck hp (-(i : ℤ) - 1)) σ'),
        ← singularSimplexMap_deck_add, show (1 : ℤ) + (-(i : ℤ) - 1) = -(i : ℤ) by ring]
  change φ (s (singularSimplexMap n (proj hp) σ')) = φ σ'
  rw [← hj, hall]

/-- The deck transformation minus the identity is onto on cochains. -/
theorem exists_singularCochainMap_deck_sub_eq (φ : singularCochain E ℚ n) :
    ∃ ψ, singularCochainMap ℚ ℚ n (deck hp 1) ψ - ψ = φ := by
  choose s hs using surjective_singularSimplexMap_proj hp (n := n)
  have hex : ∀ σ', ∃! j : ℤ,
      singularSimplexMap n (deck hp j) (s (singularSimplexMap n (proj hp) σ')) = σ' := fun σ' =>
    existsUnique_deck_of_proj_eq hp (hs _).symm
  choose J hJ hJu using hex
  choose F hF using fun σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌ =>
    exists_forall_add_one_eq_add fun j : ℤ => φ (singularSimplexMap n (deck hp j) (s σ))
  refine ⟨fun σ' => F (singularSimplexMap n (proj hp) σ') (J σ'), funext fun σ' => ?_⟩
  have hJ1 : J (singularSimplexMap n (deck hp 1) σ') = J σ' + 1 :=
    (hJu _ _ (show singularSimplexMap n (deck hp (J σ' + 1)) _ = _ by
      rw [singularSimplexMap_proj_deck, add_comm, singularSimplexMap_deck_add, hJ])).symm
  change F (singularSimplexMap n (proj hp) (singularSimplexMap n (deck hp 1) σ'))
      (J (singularSimplexMap n (deck hp 1) σ')) -
    F (singularSimplexMap n (proj hp) σ') (J σ') = φ σ'
  rw [hJ1, singularSimplexMap_proj_deck, hF, add_sub_cancel_left, hJ]

end Cochains

variable {k : ℕ}

/-- The relation of the connecting map: `ψ` is a primitive of `φ` for `t^* - 1` and `θ` pulls
back to the coboundary of `ψ`. -/
def IsWangLift (φ : singularCochain E ℚ k) (θ : singularCochain Y ℚ (k + 1)) : Prop :=
  ∃ ψ, singularCochainMap ℚ ℚ k (deck hp 1) ψ - ψ = φ ∧
    singularCochainMap ℚ ℚ (k + 1) (proj hp) θ = singularCoboundary ℚ E ℚ k ψ

/-- The relation is additive. -/
theorem IsWangLift.add {φ φ' : singularCochain E ℚ k} {θ θ' : singularCochain Y ℚ (k + 1)}
    (h : IsWangLift hp φ θ) (h' : IsWangLift hp φ' θ') : IsWangLift hp (φ + φ') (θ + θ') := by
  obtain ⟨ψ, h1, h2⟩ := h
  obtain ⟨ψ', h1', h2'⟩ := h'
  exact ⟨ψ + ψ', by rw [map_add, ← h1, ← h1']; abel, by rw [map_add, map_add, h2, h2']⟩

/-- The relation is homogeneous. -/
theorem IsWangLift.smul (c : ℚ) {φ : singularCochain E ℚ k} {θ : singularCochain Y ℚ (k + 1)}
    (h : IsWangLift hp φ θ) : IsWangLift hp (c • φ) (c • θ) := by
  obtain ⟨ψ, h1, h2⟩ := h
  exact ⟨c • ψ, by rw [map_smul, ← h1, smul_sub], by rw [map_smul, map_smul, h2]⟩

/-- Every cocycle is related to a cocycle. -/
theorem exists_isWangLift {φ : singularCochain E ℚ k} (hφ : φ ∈ singularCocyclesB ℚ E ℚ k) :
    ∃ θ ∈ singularCocyclesB ℚ Y ℚ (k + 1), IsWangLift hp φ θ := by
  obtain ⟨ψ, hψ⟩ := exists_singularCochainMap_deck_sub_eq hp φ
  obtain ⟨θ, hθ⟩ := exists_singularCochainMap_proj_eq hp
    (φ := singularCoboundary ℚ E ℚ k ψ) (by
      rw [singularCochainMap_singularCoboundary, ← sub_eq_zero, ← map_sub, hψ]
      exact mem_singularCocycles_iff.1 hφ)
  refine ⟨θ, mem_singularCocycles_iff.2 (injective_singularCochainMap_proj hp ?_), ψ, hψ, hθ⟩
  rw [singularCochainMap_singularCoboundary, hθ, singularCoboundary_sq_apply, map_zero]

/-- Coboundaries are only related to coboundaries. -/
theorem IsWangLift.mem_singularCoboundaries {φ : singularCochain E ℚ k}
    {θ : singularCochain Y ℚ (k + 1)} (h : IsWangLift hp φ θ)
    (hφ : φ ∈ singularCoboundariesB ℚ E ℚ k) : θ ∈ singularCoboundariesB ℚ Y ℚ (k + 1) := by
  obtain ⟨ψ, h1, h2⟩ := h
  -- `ψ` is invariant up to a coboundary
  obtain ⟨ψ', hψ', hd⟩ : ∃ ψ', singularCochainMap ℚ ℚ k (deck hp 1) ψ' = ψ' ∧
      singularCoboundary ℚ E ℚ k ψ' = singularCoboundary ℚ E ℚ k ψ := by
    cases k with
    | zero =>
      rw [mem_singularCoboundaries_zero_iff.1 hφ, sub_eq_zero] at h1
      exact ⟨ψ, h1, rfl⟩
    | succ m =>
      obtain ⟨α, rfl⟩ := mem_singularCoboundaries_succ_iff.1 hφ
      obtain ⟨β, rfl⟩ := exists_singularCochainMap_deck_sub_eq hp α
      refine ⟨ψ - singularCoboundary ℚ E ℚ m β, ?_, by
        rw [map_sub, singularCoboundary_sq_apply, sub_zero]⟩
      rw [map_sub, singularCochainMap_singularCoboundary] at *
      exact sub_eq_zero.1 (by rw [← sub_eq_zero.2 h1]; abel)
  obtain ⟨η, rfl⟩ := exists_singularCochainMap_proj_eq hp hψ'
  refine mem_singularCoboundaries_succ_iff.2 ⟨η, injective_singularCochainMap_proj hp ?_⟩
  rw [singularCochainMap_singularCoboundary, hd, h2]

/-- The **connecting map** `H^k(E; ℚ) → H^{k+1}(Y; ℚ)` of the Wang sequence. -/
def wangConnecting (k : ℕ) :
    singularCohomologyB ℚ E ℚ k →ₗ[ℚ] singularCohomologyB ℚ Y ℚ (k + 1) :=
  Subquotient.ofRel (Z := singularCocyclesB ℚ E ℚ k) (B := singularCoboundariesB ℚ E ℚ k)
    (Z' := singularCocyclesB ℚ Y ℚ (k + 1)) (B' := singularCoboundariesB ℚ Y ℚ (k + 1))
    (IsWangLift hp) (fun _ _ _ _ h h' => h.add hp h') (fun c _ _ h => h.smul hp c)
    (fun _ hφ => exists_isWangLift hp hφ)
    (fun _ _ _ hφ _ h => h.mem_singularCoboundaries hp hφ)

/-- The connecting map on representatives. -/
theorem wangConnecting_mk {φ : singularCochain E ℚ k} {θ : singularCochain Y ℚ (k + 1)}
    (hφ : φ ∈ singularCocyclesB ℚ E ℚ k) (hθ : θ ∈ singularCocyclesB ℚ Y ℚ (k + 1))
    (h : IsWangLift hp φ θ) :
    wangConnecting hp k (Submodule.Quotient.mk ⟨φ, hφ⟩) = Submodule.Quotient.mk ⟨θ, hθ⟩ :=
  Subquotient.ofRel_mk _ _ _ _ _ hφ hθ h

/-- **Exactness at `E`.**  The kernel of the connecting map is the image of `t^* - 1`. -/
theorem wangConnecting_eq_zero_iff (c : singularCohomologyB ℚ E ℚ k) :
    wangConnecting hp k c = 0 ↔
      ∃ b, singularCohomologyB.map ℚ ℚ k (deck hp 1) b - b = c := by
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := singularCohomologyB.exists_mk_eq c
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨θ, hθ, ψ, h1, h2⟩ := exists_isWangLift hp hφ
    rw [wangConnecting_mk hp hφ hθ ⟨ψ, h1, h2⟩, singularCohomologyB.mk_eq_zero_iff,
      mem_singularCoboundaries_succ_iff] at h
    obtain ⟨η, hη⟩ := h
    refine ⟨Submodule.Quotient.mk ⟨ψ - singularCochainMap ℚ ℚ k (proj hp) η,
      mem_singularCocycles_iff.2 ?_⟩, congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
    · rw [map_sub, ← singularCochainMap_singularCoboundary, hη, ← h2, sub_self]
    · change singularCochainMap ℚ ℚ k (deck hp 1) (ψ - singularCochainMap ℚ ℚ k (proj hp) η) -
        (ψ - singularCochainMap ℚ ℚ k (proj hp) η) = φ
      rw [map_sub, singularCochainMap_deck_proj, ← h1]
      abel
  · rintro ⟨b, hb⟩
    rw [← hb]
    obtain ⟨⟨β, hβ⟩, rfl⟩ := singularCohomologyB.exists_mk_eq b
    exact wangConnecting_mk hp ((singularCocyclesB ℚ E ℚ k).sub_mem
      (singularCocycleMap ℚ ℚ k (deck hp 1) ⟨β, hβ⟩).2 hβ) (Submodule.zero_mem _)
      ⟨β, rfl, by rw [map_zero]; exact (mem_singularCocycles_iff.1 hβ).symm⟩

/-- **Exactness at `Y`.**  The kernel of the pull-back is the image of the connecting map. -/
theorem map_proj_eq_zero_iff (c : singularCohomologyB ℚ Y ℚ (k + 1)) :
    singularCohomologyB.map ℚ ℚ (k + 1) (proj hp) c = 0 ↔ ∃ b, wangConnecting hp k b = c := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨⟨θ, hθ⟩, rfl⟩ := singularCohomologyB.exists_mk_eq c
    rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff,
      mem_singularCoboundaries_succ_iff] at h
    obtain ⟨ψ, hψ⟩ := h
    have hφ : singularCochainMap ℚ ℚ k (deck hp 1) ψ - ψ ∈ singularCocyclesB ℚ E ℚ k := by
      rw [mem_singularCocycles_iff, map_sub, ← singularCochainMap_singularCoboundary, hψ,
        coe_singularCocycleMap, singularCochainMap_deck_proj, sub_self]
    exact ⟨_, wangConnecting_mk hp hφ hθ ⟨ψ, rfl, hψ.symm⟩⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := singularCohomologyB.exists_mk_eq b
    obtain ⟨θ, hθ, h⟩ := exists_isWangLift hp hφ
    rw [wangConnecting_mk hp hφ hθ h, singularCohomologyB.map_mk,
      singularCohomologyB.mk_eq_zero_iff, mem_singularCoboundaries_succ_iff]
    exact h.imp fun _ h => h.2.symm

/-- **Exactness in the middle.**  The classes fixed by `t^*` are those pulled back from `Y`. -/
theorem map_deck_eq_self_iff (c : singularCohomologyB ℚ E ℚ (k + 1)) :
    singularCohomologyB.map ℚ ℚ (k + 1) (deck hp 1) c = c ↔
      ∃ b, singularCohomologyB.map ℚ ℚ (k + 1) (proj hp) b = c := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨⟨φ, hφ⟩, rfl⟩ := singularCohomologyB.exists_mk_eq c
    rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_mk_iff,
      mem_singularCoboundaries_succ_iff] at h
    obtain ⟨α, hα⟩ := h
    obtain ⟨β, rfl⟩ := exists_singularCochainMap_deck_sub_eq hp α
    obtain ⟨θ, hθ⟩ := exists_singularCochainMap_proj_eq hp
      (φ := φ - singularCoboundary ℚ E ℚ k β) (by
        rw [map_sub, ← singularCochainMap_singularCoboundary, coe_singularCocycleMap] at hα
        rw [map_sub, ← sub_eq_zero,
          show singularCochainMap ℚ ℚ (k + 1) (deck hp 1) φ -
              singularCochainMap ℚ ℚ (k + 1) (deck hp 1) (singularCoboundary ℚ E ℚ k β) -
              (φ - singularCoboundary ℚ E ℚ k β) =
            (singularCochainMap ℚ ℚ (k + 1) (deck hp 1) φ - φ) -
              (singularCochainMap ℚ ℚ (k + 1) (deck hp 1) (singularCoboundary ℚ E ℚ k β) -
                singularCoboundary ℚ E ℚ k β) by abel, hα, sub_self])
    have hθc : θ ∈ singularCocyclesB ℚ Y ℚ (k + 1) := by
      refine mem_singularCocycles_iff.2 (injective_singularCochainMap_proj hp ?_)
      rw [singularCochainMap_singularCoboundary, hθ, map_sub, mem_singularCocycles_iff.1 hφ,
        singularCoboundary_sq_apply, sub_self, map_zero]
    refine ⟨Submodule.Quotient.mk ⟨θ, hθc⟩, singularCohomologyB.mk_eq_mk_iff.2
      (mem_singularCoboundaries_succ_iff.2 ⟨-β, ?_⟩)⟩
    rw [coe_singularCocycleMap, hθ, map_neg]
    abel
  · rintro ⟨b, rfl⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show (proj hp).comp (deck hp 1) = proj hp from ContinuousMap.ext fun _ => hp.map_vadd 1]

/-- **Naturality.**  The connecting map commutes with a lift `G`, commuting with the deck
transformation, of a map `g` of the base. -/
theorem wangConnecting_map (g : C(Y, Y)) (G : C(E, E)) (hg : ∀ e, p (G e) = g (p e))
    (hG : ∀ e, G ((1 : ℤ) +ᵥ e) = (1 : ℤ) +ᵥ G e) (c : singularCohomologyB ℚ E ℚ k) :
    wangConnecting hp k (singularCohomologyB.map ℚ ℚ k G c) =
      singularCohomologyB.map ℚ ℚ (k + 1) g (wangConnecting hp k c) := by
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := singularCohomologyB.exists_mk_eq c
  obtain ⟨θ, hθ, ψ, h1, h2⟩ := exists_isWangLift hp hφ
  rw [wangConnecting_mk hp hφ hθ ⟨ψ, h1, h2⟩, singularCohomologyB.map_mk,
    singularCohomologyB.map_mk]
  refine wangConnecting_mk hp (singularCocycleMap ℚ ℚ k G ⟨φ, hφ⟩).2
    (singularCocycleMap ℚ ℚ (k + 1) g ⟨θ, hθ⟩).2 ⟨singularCochainMap ℚ ℚ k G ψ, ?_, ?_⟩
  · change _ = singularCochainMap ℚ ℚ k G φ
    rw [← h1, map_sub, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← singularCochainMap_comp, ← singularCochainMap_comp,
      show G.comp (deck hp 1) = (deck hp 1).comp G from ContinuousMap.ext hG]
  · change singularCochainMap ℚ ℚ (k + 1) (proj hp) (singularCochainMap ℚ ℚ (k + 1) g θ) = _
    rw [← singularCochainMap_singularCoboundary, ← h2,
      ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCochainMap_comp,
      ← singularCochainMap_comp,
      show g.comp (proj hp) = (proj hp).comp G from ContinuousMap.ext fun e => (hg e).symm]

end CassonGordon
