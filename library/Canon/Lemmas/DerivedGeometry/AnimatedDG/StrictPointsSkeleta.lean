import Canon.Lemmas.DerivedGeometry.AnimatedDG.PointsSkeleton

/-!
# Families of points from compatible families on all skeleta

A family of points on the whole shape is made of compatible families on the skeleta, and two
families on subcomplexes agree where both are defined when they agree at the nondegenerate
simplices.

* `DerivedGeometry.PointsFamily.exists_of_skeleta`: families built skeleton by skeleton.
* `DerivedGeometry.PointsFamilyOn.agree_skeleton_succ`: agreement on the next skeleton.
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K : SSet.{u}} {p : K ⟶ nerve (PolynomialAlgebraCat k)}
  {B : SimplicialObject (CommAlgCat.{u} k)}

namespace PointsFamilyOn

/-- Restricting the transport of a point is its transport along the composite operator. -/
theorem map_comp_transition {A : K.Subcomplex} (c : PointsFamilyOn p A B) {n l r : SimplexCategoryᵒᵖ}
    (θ : n ⟶ l) (θ' : l ⟶ r) (σ : K.obj n) (h : K.map θ σ ∈ A.obj l)
    (h' : K.map (θ ≫ θ') σ ∈ A.obj r) :
    (B.map θ').hom.comp ((c.value (K.map θ σ) h).comp (diagramTransition p θ σ)) =
      (c.value (K.map (θ ≫ θ') σ) h').comp (diagramTransition p (θ ≫ θ') σ) := by
  rw [← AlgHom.comp_assoc, c.map_value,
    c.value_congr (Functor.map_comp_apply K θ θ' σ).symm (A.map θ' h) h']
  exact congrArg (c.value _ h').comp (diagramTransition_comp p θ θ' σ).symm

theorem value_transition_congr {A : K.Subcomplex} (c : PointsFamilyOn p A B)
    {n l : SimplexCategoryᵒᵖ} {θ θ' : n ⟶ l} (e : θ = θ') (σ : K.obj n)
    (h : K.map θ σ ∈ A.obj l) (h' : K.map θ' σ ∈ A.obj l) :
    (c.value (K.map θ σ) h).comp (diagramTransition p θ σ) =
      (c.value (K.map θ' σ) h').comp (diagramTransition p θ' σ) := by
  subst e
  rfl

/-- Families that agree on a skeleton and at the nondegenerate simplices of the next dimension
agree on the next skeleton. -/
theorem agree_skeleton_succ {N : ℕ} {A : K.Subcomplex}
    (c : PointsFamilyOn p (K.skeleton (N + 1)) B) (a : PointsFamilyOn p A B)
    (h : ∀ {n : SimplexCategoryᵒᵖ} (σ : K.obj n) (hσ : σ ∈ (K.skeleton N).obj n)
      (ha : σ ∈ A.obj n),
        c.value σ (K.skeleton.monotone (Nat.le_succ N) _ hσ) = a.value σ ha)
    (h' : ∀ (τ : K.nonDegenerate N) (ha : τ.1 ∈ A.obj _),
      c.value τ.1 (SSet.mem_skeleton _ _ (by omega)) = a.value τ.1 ha)
    {n : SimplexCategoryᵒᵖ} (σ : K.obj n) (hσ : σ ∈ (K.skeleton (N + 1)).obj n)
    (ha : σ ∈ A.obj n) : c.value σ hσ = a.value σ ha := by
  by_cases hN : σ ∈ (K.skeleton N).obj n
  · exact h σ hN ha
  · obtain ⟨θ, τ, hs, rfl⟩ := exists_epi_of_mem_skeleton_succ hσ hN
    have : Epi θ.unop := SimplexCategory.epi_iff_surjective.2 hs
    obtain ⟨⟨s, hs'⟩⟩ := isSplitEpi_of_epi θ.unop
    have hτ : τ.1 ∈ A.obj _ := by
      have e : K.map s.op (K.map θ τ.1) = τ.1 := by
        rw [← Functor.map_comp_apply, ← θ.op_unop, ← op_comp, hs', op_id, Functor.map_id_apply]
      exact e ▸ A.map s.op ha
    have e := congrArg (B.map θ).hom.comp (h' τ hτ)
    rw [c.map_value, a.map_value,
      diagramTransition_of_zero p θ τ.1 (toOrderHom_zero_of_surjective hs)] at e
    exact comp_eqToHom_injective _ e

end PointsFamilyOn

namespace PointsFamily

open PointsFamilyOn in
/-- A family of points built skeleton by skeleton. -/
theorem exists_of_skeleta {P : ∀ N, PointsFamilyOn p (K.skeleton N) B → Prop}
    (h₀ : ∀ c, P 0 c)
    (hs : ∀ N (c : PointsFamilyOn p (K.skeleton N) B), P N c →
      ∃ c' : PointsFamilyOn p (K.skeleton (N + 1)) B,
        c'.mono (K.skeleton.monotone (Nat.le_succ N)) = c ∧ P (N + 1) c') :
    ∃ c : PointsFamily p B, ∀ N, P N (c.restrict (K.skeleton N).ι) := by
  have hne : ∀ {n : SimplexCategoryᵒᵖ} (σ : ((K.skeleton 0 : K.Subcomplex) : SSet).obj n),
      False := fun {n} σ => by
    have h : σ.1 ∈ (⊥ : K.Subcomplex).obj n := SSet.skeleton_zero (X := K) ▸ σ.2
    exact h
  let seq : ∀ N, {c : PointsFamilyOn p (K.skeleton N) B // P N c} := Nat.rec
    ⟨{ point := fun σ => (hne σ).elim, map_point := fun _ σ => (hne σ).elim }, h₀ _⟩
    fun N c => ⟨(hs N c.1 c.2).choose, (hs N c.1 c.2).choose_spec.2⟩
  have hseq : ∀ {M N} (hMN : M ≤ N) {n : SimplexCategoryᵒᵖ} (σ : K.obj n)
      (hM : σ ∈ (K.skeleton M).obj n) (hN : σ ∈ (K.skeleton N).obj n),
      (seq N).1.value σ hN = (seq M).1.value σ hM := by
    intro M N hMN n σ hM hN
    induction hMN with
    | refl => rfl
    | @step N hMN ih =>
      have hN' : σ ∈ (K.skeleton N).obj n := K.skeleton.monotone hMN _ hM
      refine Eq.trans ?_ (ih hN')
      exact congrArg (fun d : PointsFamilyOn p (K.skeleton N) B => d.value σ hN')
        (hs N (seq N).1 (seq N).2).choose_spec.1
  let val {n : SimplexCategoryᵒᵖ} (σ : K.obj n) := (seq (n.unop.len + 1)).1.value σ
    (SSet.mem_skeleton (X := K) (i := n.unop.len) σ (Nat.lt_succ_self _))
  have hval : ∀ {N : ℕ} {n : SimplexCategoryᵒᵖ} (σ : K.obj n)
      (hσ : σ ∈ (K.skeleton N).obj n), val σ = (seq N).1.value σ hσ := by
    intro N n σ hσ
    rcases le_total N (n.unop.len + 1) with h | h
    · exact hseq h σ hσ _
    · exact (hseq h σ _ hσ).symm
  refine ⟨{ point := val, map_point := fun {n l} θ σ => ?_ }, fun N => ?_⟩
  · have hσ := K.skeleton.monotone (Nat.le_add_right (n.unop.len + 1) (l.unop.len + 1)) _
      (SSet.mem_skeleton (X := K) (i := n.unop.len) σ (Nat.lt_succ_self _))
    rw [hval σ hσ, hval (K.map θ σ) ((K.skeleton _).map θ hσ)]
    exact (seq _).1.map_value θ σ hσ
  · refine (congrArg (P N) ?_).mpr (seq N).2
    exact PointsFamily.ext (funext fun n => funext fun σ => hval σ.1 σ.2)

end PointsFamily

end DerivedGeometry
