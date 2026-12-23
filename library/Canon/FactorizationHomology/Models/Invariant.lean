import Canon.FactorizationHomology.DiskOperad.Sanity
import Canon.FactorizationHomology.MfldOperad.Sanity
import Canon.Lemmas.FactorizationHomology.Invariant

/-!
# Symmetric monoidal functors from invariants of manifolds

The map `MfldOp.ofInvariant P hP` from `MfldOp n` to the symmetric monoidal ∞-category of truth
values, given by a property `P` of manifolds that is inherited along embeddings, is a
symmetric monoidal functor when a disjoint union has the property only if one of its members
has it.

## Main results

* `FactorizationHomology.isSymMonFunctor_ofInvariant`,
  `FactorizationHomology.isSymMonFunctor_ι_comp_ofInvariant`: when a disjoint union has the
  property `P` only if one of its members has it, the map of `P` and its restriction to disks
  are symmetric monoidal functors.  Two such properties: being non-empty, and admitting no
  injective continuous real function (`FactorizationHomology.exists_injective_sigma`).
* `FactorizationHomology.Mfld.nonempty_hom_euclidean`: a non-empty finitary manifold contains
  a chart.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Topology InfinityCat
  EnrichedCategory

namespace FactorizationHomology

section SymmetricMonoidal

variable {n : ℕ} (P : Mfld.{u} n → Prop) (hP : ∀ ⦃M N : Mfld.{u} n⦄, (M ⟶ N) → P M → P N)

/-- Let `P` be a property of manifolds, inherited along embeddings, that a disjoint union of
manifolds has only if one of them has it.  Let `j : K ⟶ MfldOp n` be a map through which the
morphisms from a family to the families of disjoint unions of its members lift.  Then the map
of `P` sends every edge of `K` that is coCartesian over the nerve of pointed finite sets to a
coCartesian edge of the symmetric monoidal ∞-category of truth values. -/
theorem isCoCartesianEdge_ofInvariant_app {K : SSet.{u + 1}} (j : K ⟶ MfldOp.{u} n)
    (hj : ∀ (k : K _⦋0⦌) {l : ℕ}
      (α : Fin (MfldOp.family (j.app _ k)).1 → Option (Fin l)),
      ∃ g : K _⦋1⦌, K.δ 1 g = k ∧ j.app _ g =
        (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (MfldOp.Fam.pushHom (MfldOp.family (j.app _ k)) α)))
    (hadd : ∀ (X : MfldOp.Fam.{u} n) {l : ℕ} (α : Fin X.1 → Option (Fin l)) (b : Fin l),
      P ((MfldOp.Fam.push X α).2 b) → ∃ i, α i = some b ∧ P (X.2 i))
    (e : K _⦋1⦌) (he : IsCoCartesianEdge (j ≫ MfldOp.proj n) e) :
    IsCoCartesianEdge PropFam.proj.{u + 1} ((j ≫ MfldOp.ofInvariant P hP).app _ e) := by
  obtain ⟨A, B, w, hw⟩ :=
    ComposableArrows.mk₁_surjective ((j ≫ MfldOp.ofInvariant P hP).app _ e)
  -- the source of the image edge is the family of propositions of the source family
  have hsrc : nerveEquiv.symm A = nerveEquiv.symm
      ((MfldOp.Fam.invariantFunctor P hP).obj (MfldOp.family (j.app _ (K.δ 1 e)))) := by
    have h1 := SSet.δ_naturality_apply (j ≫ MfldOp.ofInvariant P hP) (1 : Fin 2) e
    rw [hw] at h1
    have h2 : (j ≫ MfldOp.ofInvariant P hP).app _ (K.δ 1 e) = nerveEquiv.symm
        ((MfldOp.Fam.invariantFunctor P hP).obj (MfldOp.family (j.app _ (K.δ 1 e)))) := by
      rw [← MfldOp.ofInvariant_app_vertex, MfldOp.ofNerve_app_family]
      rfl
    have h0 : (nerve PropFam.{u + 1}).δ 1 (ComposableArrows.mk₁ w) = nerveEquiv.symm A :=
      ComposableArrows.ext₀ rfl
    exact h0.symm.trans (h1.symm.trans h2)
  obtain rfl : A = (MfldOp.Fam.invariantFunctor P hP).obj (MfldOp.family (j.app _ (K.δ 1 e))) :=
    nerveEquiv.symm.injective hsrc
  -- the competitor: the morphism to the family of disjoint unions along the index map of `e`
  obtain ⟨g, hg1, hg2⟩ := hj (K.δ 1 e) w.1
  have hpe : (j ≫ MfldOp.proj n).app _ e = ComposableArrows.mk₁ (PropFam.index.map w) := by
    have h1 : (j ≫ MfldOp.proj n).app _ e =
        PropFam.proj.app _ ((j ≫ MfldOp.ofInvariant P hP).app _ e) := rfl
    rw [h1, hw]
    exact nerveMap_app_mk₁ _ _
  have hpg : (j ≫ MfldOp.proj n).app _ g = ComposableArrows.mk₁ (PropFam.index.map w) := by
    change (MfldOp.proj n).app _ (j.app _ g) = _
    rw [hg2]
    exact MfldOp.proj_app_edge _
  let τ : NFin.{u + 1} _⦋2⦌ := ComposableArrows.mk₂ (PropFam.index.map w) (𝟙 _)
  have h₂ : SimplicialObject.δ NFin.{u + 1} 2 τ = (j ≫ MfldOp.proj n).app _ e :=
    (nerve.δ₂_mk₂_eq _ _).trans hpe.symm
  have h₁ : SimplicialObject.δ NFin.{u + 1} 1 τ = (j ≫ MfldOp.proj n).app _ g :=
    (nerve.δ₁_mk₂_eq _ _).trans
      ((congrArg ComposableArrows.mk₁ (Category.comp_id _)).trans hpg.symm)
  obtain ⟨σ, hσ2, hσ1, hστ⟩ := he.exists_two_simplex g hg1 τ h₂ h₁
  -- the image of the 2-simplex is a composable pair of morphisms of families of propositions
  obtain ⟨a₀, a₁, a₂, u', v', hs⟩ :=
    ComposableArrows.mk₂_surjective ((j ≫ MfldOp.ofInvariant P hP).app _ σ)
  have e2 : ComposableArrows.mk₁ w = ComposableArrows.mk₁ u' := by
    have h := SSet.δ_naturality_apply (j ≫ MfldOp.ofInvariant P hP) (2 : Fin 3) σ
    rw [hσ2, hw, hs] at h
    exact h.trans (nerve.δ₂_mk₂_eq _ _)
  have e1 : ComposableArrows.mk₁ ((MfldOp.Fam.invariantFunctor P hP).map
      (MfldOp.Fam.pushHom (MfldOp.family (j.app _ (K.δ 1 e))) w.1)) =
      ComposableArrows.mk₁ (u' ≫ v') := by
    have h := SSet.δ_naturality_apply (j ≫ MfldOp.ofInvariant P hP) (1 : Fin 3) σ
    rw [hσ1, hs] at h
    have h' : (j ≫ MfldOp.ofInvariant P hP).app _ g = _ :=
      (congrArg ((MfldOp.ofInvariant P hP).app _) hg2).trans (MfldOp.ofInvariant_app_edge P hP _)
    exact h'.symm.trans (h.trans (nerve.δ₁_mk₂_eq _ _))
  have e0 : ComposableArrows.mk₁ (PropFam.index.map v') =
      ComposableArrows.mk₁ (𝟙 (PropFam.index.obj B)) := by
    have h : PropFam.proj.app _ ((j ≫ MfldOp.ofInvariant P hP).app _ σ) = τ := hστ
    rw [hs] at h
    have h' := congrArg (SimplicialObject.δ NFin.{u + 1} 0) h
    exact ((nerveMap_app_mk₁ _ _).symm.trans
      ((congrArg (PropFam.proj.app _) (nerve.δ₀_mk₂_eq u' v')).symm.trans
        ((SSet.δ_naturality_apply PropFam.proj (0 : Fin 3) _).trans h'))).trans
      (nerve.δ₀_mk₂_eq _ _)
  obtain ⟨h₁, h₂, -⟩ := (mk₁_eq_mk₁_iff _ _).1 e2
  subst h₁ h₂
  obtain ⟨-, h₃, -⟩ := (mk₁_eq_mk₁_iff _ _).1 e1
  subst h₃
  obtain ⟨h₅, h₆, h₄⟩ := (mk₁_eq_mk₁_iff _ _).1 e0
  simp only [eqToHom_refl, Category.id_comp] at h₄
  rw [hw]
  refine PropFam.isCoCartesianEdge_of_forall_mem w fun b hb => ?_
  exact hadd _ w.1 b (v'.2 b b (congrFun h₄ b) hb)

/-- A property of manifolds that is inherited along embeddings, and that a disjoint union of
manifolds has only if one of them has it, gives a symmetric monoidal functor from finitary
manifolds to truth values. -/
theorem isSymMonFunctor_ofInvariant
    (hadd : ∀ (X : MfldOp.Fam.{u} n) {l : ℕ} (α : Fin X.1 → Option (Fin l)) (b : Fin l),
      P ((MfldOp.Fam.push X α).2 b) → ∃ i, α i = some b ∧ P (X.2 i)) :
    IsSymMonFunctor (MfldOp.proj n) PropFam.proj.{u + 1} (MfldOp.ofInvariant P hP) :=
  ⟨MfldOp.ofInvariant_comp_proj P hP, fun e he =>
    isCoCartesianEdge_ofInvariant_app P hP (𝟙 _)
      (fun k _ α => ⟨_,
        (MfldOp.δ_one_ofNerve_app_mk₁ (MfldOp.Fam.pushHom (MfldOp.family k) α)).trans
          (MfldOp.ofNerve_app_family k), rfl⟩) hadd e he⟩

/-- The restriction to disks of the map of such a property is a symmetric monoidal functor
from disks to truth values. -/
theorem isSymMonFunctor_ι_comp_ofInvariant
    (hadd : ∀ (X : MfldOp.Fam.{u} n) {l : ℕ} (α : Fin X.1 → Option (Fin l)) (b : Fin l),
      P ((MfldOp.Fam.push X α).2 b) → ∃ i, α i = some b ∧ P (X.2 i)) :
    IsSymMonFunctor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) PropFam.proj.{u + 1}
      ((DiskOp.{u} n).ι ≫ MfldOp.ofInvariant P hP) := by
  refine ⟨by rw [Category.assoc, MfldOp.ofInvariant_comp_proj], fun e he => ?_⟩
  refine isCoCartesianEdge_ofInvariant_app P hP (DiskOp.{u} n).ι (fun k l α => ?_) hadd e he
  have hsrc := (MfldOp.δ_one_ofNerve_app_mk₁ (MfldOp.Fam.pushHom (MfldOp.family k.1) α)).trans
    (MfldOp.ofNerve_app_family k.1)
  have hmem : ((CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (MfldOp.Fam.pushHom (MfldOp.family k.1) α)) :
        (MfldOp.{u} n) _⦋1⦌) ∈ (DiskOp.{u} n).obj (op ⦋1⦌) := by
    refine (mem_diskOp_iff_forall_vertex _).2 fun v => ?_
    obtain rfl | rfl : v = SimplexCategory.δ 1 ∨ v = SimplexCategory.δ 0 := by
      have h := SimplexCategory.eq_const_of_zero v
      have h1 := SimplexCategory.eq_const_of_zero (SimplexCategory.δ (1 : Fin 2))
      have h0 := SimplexCategory.eq_const_of_zero (SimplexCategory.δ (0 : Fin 2))
      generalize v.toOrderHom 0 = i at h
      subst h
      rw [h1, h0]
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have h1 : (MfldOp.{u} n).map (SimplexCategory.δ 1).op _ = _ := hsrc
      rw [h1]
      exact k.2
    · have h0 : (MfldOp.{u} n).map (SimplexCategory.δ 0).op _ = _ :=
        MfldOp.δ_zero_ofNerve_app_mk₁ (MfldOp.Fam.pushHom (MfldOp.family k.1) α)
      rw [h0]
      exact mem_diskOp_of_family_eq_push α rfl k.2
  exact ⟨⟨_, hmem⟩, Subtype.ext hsrc, rfl⟩

end SymmetricMonoidal

section NoInjection

/-- If finitely many spaces each have an injective continuous real function, then so does
their disjoint union: the summands are sent to pairwise disjoint bounded intervals. -/
theorem exists_injective_sigma {k : ℕ} {ι : Type*} (c : ι → Fin k) (hc : Function.Injective c)
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (h : ∀ i, ∃ g : C(X i, ℝ), Function.Injective g) :
    ∃ g : C(Σ i, X i, ℝ), Function.Injective g := by
  choose g hg using h
  obtain ⟨e⟩ := nonempty_homeomorph_Ioo (a := (-1 : ℝ)) (b := 1) (by norm_num)
  refine ⟨⟨fun p => 2 * ((c p.1 : ℕ) : ℝ) + (e.symm (g p.1 p.2) : ℝ),
    continuous_sigma fun i => by
      change Continuous fun a : X i => 2 * ((c i : ℕ) : ℝ) + (e.symm (g i a) : ℝ)
      exact continuous_const.add
        (continuous_subtype_val.comp (e.symm.continuous.comp (g i).continuous))⟩, ?_⟩
  rintro ⟨i, x⟩ ⟨j, y⟩ hxy
  have hxy' : 2 * ((c i : ℕ) : ℝ) + (e.symm (g i x) : ℝ) =
      2 * ((c j : ℕ) : ℝ) + (e.symm (g j y) : ℝ) := hxy
  have h1 := (e.symm (g i x)).2
  have h2 := (e.symm (g j y)).2
  have hij : (c i : ℕ) = (c j : ℕ) := by
    have h3 : |(((c i : ℕ) : ℤ) : ℝ) - (((c j : ℕ) : ℤ) : ℝ)| < 1 := by
      rw [abs_lt]
      push_cast
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h4 : |((c i : ℕ) : ℤ) - ((c j : ℕ) : ℤ)| < 1 := by exact_mod_cast h3
    have h5 : ((c i : ℕ) : ℤ) - ((c j : ℕ) : ℤ) = 0 := Int.abs_lt_one_iff.1 h4
    omega
  obtain rfl : i = j := hc (Fin.ext hij)
  have h6 : (e.symm (g i x) : ℝ) = (e.symm (g i y) : ℝ) := by linarith
  rw [hg i (e.symm.injective (Subtype.ext h6))]

/-- With values in truth values, the property of a manifold of admitting no injective
continuous real function is a symmetric monoidal functor: a disjoint union of manifolds with
injective real functions has one. -/
theorem isSymMonFunctor_ofInvariant_noInjection (n : ℕ) :
    IsSymMonFunctor (MfldOp.proj n) PropFam.proj.{u+1}
      (MfldOp.ofInvariant (fun M : Mfld.{u} n => ¬ ∃ g : C(M, ℝ), Function.Injective g)
        fun _ _ e h ⟨g, hg⟩ => h ⟨g.comp e.1, hg.comp e.2.injective⟩) := by
  refine isSymMonFunctor_ofInvariant _ _ fun X l α b h => ?_
  by_contra hcon
  refine h (exists_injective_sigma (k := X.1) (fun i : {i : Fin X.1 // α i = some b} => i.1)
    Subtype.val_injective fun i => ?_)
  by_contra hi
  exact hcon ⟨i.1, i.2, hi⟩

end NoInjection

section TruthValues

/-- A non-empty finitary manifold contains a chart: there is an embedding of `ℝ^n` in it. -/
theorem Mfld.nonempty_hom_euclidean {n : ℕ} (M : Mfld.{u} n) [Nonempty M] :
    Nonempty (Mfld.euclidean n ⟶ M) := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨U, -, ⟨e⟩⟩ := M.2.exists_chart x
  exact ⟨⟨⟨fun v => (e.symm v.down).1,
    continuous_subtype_val.comp (e.symm.continuous.comp continuous_uliftDown)⟩,
    IsEmbedding.subtypeVal.comp (e.symm.isEmbedding.comp Homeomorph.ulift.isEmbedding)⟩⟩

end TruthValues

end FactorizationHomology
