/-
Trivialisation of minimal fibrations over simplices.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.Minimal

/-!
# Minimal fibrations are trivial over a simplex

* `SSet.simplexContraction`: the contraction of `Δ[n]` to its vertex `0`.
* `SSet.IsMinimalKanFibration.exists_isPullback_prod`: over a simplex a minimal fibration is the
  product of the simplex with the fibre over its vertex `0`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial HomotopicalAlgebra Limits
  Opposite
open SSet.modelCategoryQuillen

namespace SSet

variable {E B : SSet.{u}} {p : E ⟶ B} {n : ℕ}

/-- The contraction of the standard simplex to its vertex `0`. -/
def simplexContraction (n : ℕ) : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] where
  app m := TypeCat.ofHom fun at' => stdSimplex.objMk
    { toFun := fun i => if stdSimplex.asOrderHom at'.2 i = 0 then 0
        else stdSimplex.asOrderHom at'.1 i
      monotone' := fun i j hij => by
        dsimp only
        split_ifs with h h' h'
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (le_antisymm (((stdSimplex.asOrderHom at'.2).monotone hij).trans h'.le)
            (Fin.zero_le _)) h
        · exact (stdSimplex.asOrderHom at'.1).monotone hij }
  naturality m k f := by
    ext x
    rfl

theorem ι₀_simplexContraction :
    ι₀ ≫ simplexContraction.{u} n = const (stdSimplex.obj₀Equiv.symm 0) := by
  refine hom_ext fun m => ?_
  obtain ⟨⟨k⟩⟩ := m
  refine ConcreteCategory.hom_ext _ _ fun a => SSet.stdSimplex.ext _ _ fun i => ?_
  rfl

theorem ι₁_simplexContraction : ι₁ ≫ simplexContraction.{u} n = 𝟙 _ := by
  refine hom_ext fun m => ?_
  obtain ⟨⟨k⟩⟩ := m
  refine ConcreteCategory.hom_ext _ _ fun a => SSet.stdSimplex.ext _ _ fun i => ?_
  rfl

theorem const_whiskerRight_simplexContraction (W : SSet.{u}) :
    (const (stdSimplex.obj₀Equiv.symm 0) : W ⟶ Δ[n]) ▷ Δ[1] ≫ simplexContraction n =
      const (stdSimplex.obj₀Equiv.symm 0) := by
  refine hom_ext fun m => ?_
  obtain ⟨⟨k⟩⟩ := m
  refine ConcreteCategory.hom_ext _ _ fun xt => ?_
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  exact ite_self _

theorem yonedaEquiv_lift {P Q : SSet.{u}} {m : SimplexCategory} (a : stdSimplex.obj m ⟶ P)
    (b : stdSimplex.obj m ⟶ Q) : yonedaEquiv (lift a b) = (yonedaEquiv a, yonedaEquiv b) :=
  rfl

theorem yonedaEquiv_symm_apply' {P : SSet.{u}} {m : SimplexCategoryᵒᵖ} (x : P.obj m) :
    yonedaEquiv ((yonedaEquiv (n := m.unop)).symm x) = x :=
  Equiv.apply_symm_apply _ _

/-- The fibre of `p` over the vertex `0` of a simplex. -/
def vertexZeroFibre (p : E ⟶ B) (σ : Δ[n] ⟶ B) : E.Subcomplex :=
  (Subcomplex.ofSimplex (σ.app _ (stdSimplex.obj₀Equiv.symm 0))).preimage p

theorem vertexZeroFibre_ι_comp (p : E ⟶ B) (σ : Δ[n] ⟶ B) :
    (vertexZeroFibre p σ).ι ≫ p = const (stdSimplex.obj₀Equiv.symm 0) ≫ σ := by
  rw [const_comp]
  refine hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  obtain ⟨x, ⟨f⟩, hf⟩ := x
  obtain rfl := Subsingleton.elim f (SimplexCategory.const _ _ 0)
  exact hf.symm

theorem range_le_vertexZeroFibre {Z : SSet.{u}} {e : Z ⟶ E} {σ : Δ[n] ⟶ B}
    (he : e ≫ p = const (stdSimplex.obj₀Equiv.symm 0) ≫ σ) :
    Subcomplex.range e ≤ vertexZeroFibre p σ := by
  rw [const_comp] at he
  rintro m _ ⟨z, rfl⟩
  exact ⟨(SimplexCategory.const _ _ 0).op,
    (ConcreteCategory.congr_hom (congr_app he m) z).symm⟩

namespace IsMinimalKanFibration

variable {Z Z' : SSet.{u}} {σ : Δ[n] ⟶ B}

/-- The path from the fibre coordinate to the transported point. -/
def transportPath (ρ : Δ[n] ⊗ (vertexZeroFibre p σ : SSet) ⟶ E) (s : Z ⟶ Δ[n])
    (x : Z ⟶ vertexZeroFibre p σ) : Z ⊗ Δ[1] ⟶ E :=
  lift (s ▷ Δ[1] ≫ simplexContraction n) (fst _ _ ≫ x) ≫ ρ

variable {ρ : Δ[n] ⊗ (vertexZeroFibre p σ : SSet) ⟶ E}

theorem transportPath_comp (φ : Z' ⟶ Z) (s : Z ⟶ Δ[n]) (x : Z ⟶ vertexZeroFibre p σ) :
    φ ▷ Δ[1] ≫ transportPath ρ s x = transportPath ρ (φ ≫ s) (φ ≫ x) := by
  simp only [transportPath, comp_lift_assoc, comp_whiskerRight, Category.assoc,
    whiskerRight_fst_assoc]

theorem ι₁_transportPath (s : Z ⟶ Δ[n]) (x : Z ⟶ vertexZeroFibre p σ) :
    ι₁ ≫ transportPath ρ s x = lift s x ≫ ρ := by
  simp only [transportPath, comp_lift_assoc, ι₁_comp_assoc, ι₁_simplexContraction,
    Category.comp_id, ι₁_fst_assoc]

theorem ι₀_transportPath (hj : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ ρ =
      (vertexZeroFibre p σ).ι) (s : Z ⟶ Δ[n]) (x : Z ⟶ vertexZeroFibre p σ) :
    ι₀ ≫ transportPath ρ s x = x ≫ (vertexZeroFibre p σ).ι := by
  rw [← hj]
  simp only [transportPath, comp_lift_assoc, ι₀_comp_assoc, ι₀_simplexContraction,
    ι₀_fst_assoc, comp_const, Category.comp_id]

theorem transportPath_proj (hρ : ρ ≫ p = fst _ _ ≫ σ) (s : Z ⟶ Δ[n])
    (x : Z ⟶ vertexZeroFibre p σ) :
    transportPath ρ s x ≫ p = s ▷ Δ[1] ≫ simplexContraction n ≫ σ := by
  rw [transportPath, Category.assoc, hρ, lift_fst_assoc, Category.assoc]

variable (hp : IsMinimalKanFibration p)
  (hj : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ ρ = (vertexZeroFibre p σ).ι)
  (hρ : ρ ≫ p = fst _ _ ≫ σ)
include hp hj hρ

theorem transport_injective {k : ℕ} (s : Δ[k] ⟶ Δ[n]) (x x' : Δ[k] ⟶ vertexZeroFibre p σ)
    (h : lift s x ≫ ρ = lift s x' ≫ ρ) : x = x' := by
  have := hp.fibration
  induction k with
  | zero =>
    rw [← cancel_mono (vertexZeroFibre p σ).ι]
    refine hp.eq_of_homotopicRel ?_
    obtain ⟨K, k₀, k₁, kA, kB⟩ := exists_homotopy_ends₀ ∂Δ[0] (transportPath ρ s x)
      (transportPath ρ s x') (by rw [ι₁_transportPath, ι₁_transportPath, h])
      (by rw [transportPath_comp, transportPath_comp,
        show ∂Δ[0].ι ≫ x = ∂Δ[0].ι ≫ x' from boundary.hom_ext₀])
      (by rw [transportPath_proj hρ, transportPath_proj hρ])
    rw [ι₀_transportPath hj] at k₀ k₁ kA
    exact ⟨K, k₀, k₁, kA, by rw [kB, reassoc_of% (ι₀_transportPath hj s x), Category.assoc]⟩
  | succ k ih =>
    have hb : ∂Δ[k + 1].ι ≫ x = ∂Δ[k + 1].ι ≫ x' := boundary.hom_ext fun i => by
      rw [boundary.ι_ι_assoc, boundary.ι_ι_assoc]
      refine ih (stdSimplex.δ i ≫ s) _ _ ?_
      rw [← comp_lift_assoc, h, comp_lift_assoc]
    rw [← cancel_mono (vertexZeroFibre p σ).ι]
    refine hp.eq_of_homotopicRel ?_
    obtain ⟨K, k₀, k₁, kA, kB⟩ := exists_homotopy_ends₀ ∂Δ[k + 1] (transportPath ρ s x)
      (transportPath ρ s x') (by rw [ι₁_transportPath, ι₁_transportPath, h])
      (by rw [transportPath_comp, transportPath_comp, hb])
      (by rw [transportPath_proj hρ, transportPath_proj hρ])
    rw [ι₀_transportPath hj] at k₀ k₁ kA
    exact ⟨K, k₀, k₁, kA, by rw [kB, reassoc_of% (ι₀_transportPath hj s x), Category.assoc]⟩

theorem transport_surjective_of_boundary {k : ℕ} (s : Δ[k] ⟶ Δ[n]) (z : Δ[k] ⟶ E)
    (hz : z ≫ p = s ≫ σ) (w : (∂Δ[k] : SSet) ⟶ vertexZeroFibre p σ)
    (hw : lift (∂Δ[k].ι ≫ s) w ≫ ρ = ∂Δ[k].ι ≫ z) :
    ∃ x, lift s x ≫ ρ = z := by
  have := hp.fibration
  obtain ⟨H, h₁, hA, hB⟩ := exists_lift_homotopy₁ ∂Δ[k] (p := p) z
    (transportPath ρ (∂Δ[k].ι ≫ s) w) (s ▷ Δ[1] ≫ simplexContraction n ≫ σ)
    (by rw [ι₁_transportPath, hw])
    (by rw [ι₁_comp_assoc, reassoc_of% ι₁_simplexContraction, hz])
    (by rw [transportPath_proj hρ, comp_whiskerRight, Category.assoc])
  let x : Δ[k] ⟶ vertexZeroFibre p σ := Subcomplex.lift (ι₀ ≫ H) (range_le_vertexZeroFibre (by
    rw [Category.assoc, hB, ι₀_comp_assoc, reassoc_of% ι₀_simplexContraction, ← Category.assoc s,
      comp_const]))
  have hx : x ≫ (vertexZeroFibre p σ).ι = ι₀ ≫ H := Subcomplex.lift_ι _ _
  have hxw : ∂Δ[k].ι ≫ x = w := by
    rw [← cancel_mono (vertexZeroFibre p σ).ι, Category.assoc, hx, ← ι₀_comp_assoc, hA,
      ι₀_transportPath hj]
  refine ⟨x, hp.eq_of_homotopicRel ?_⟩
  obtain ⟨K, k₀, k₁, kA, kB⟩ := exists_homotopy_ends₁ ∂Δ[k] (transportPath ρ s x) H
    (by rw [ι₀_transportPath hj, hx]) (by rw [transportPath_comp, hxw, hA])
    (by rw [transportPath_proj hρ, hB])
  rw [ι₁_transportPath] at k₀ kA
  rw [h₁] at k₁
  exact ⟨K, k₀, k₁, kA, by rw [kB, reassoc_of% (ι₁_transportPath (ρ := ρ) s x), Category.assoc]⟩

theorem transport_surjective {k : ℕ} (s : Δ[k] ⟶ Δ[n]) (z : Δ[k] ⟶ E) (hz : z ≫ p = s ≫ σ) :
    ∃ x, lift s x ≫ ρ = z := by
  induction k with
  | zero =>
    have h0 : ∀ (m : SimplexCategoryᵒᵖ) (y : (∂Δ[0] : SSet.{u}).obj m), False := fun m y => by
      have := y.2
      simp at this
    let w : (∂Δ[0] : SSet.{u}) ⟶ vertexZeroFibre p σ :=
      { app := fun m => TypeCat.ofHom fun y => (h0 m y).elim
        naturality := fun m m' f => ConcreteCategory.hom_ext _ _ fun y => (h0 m y).elim }
    exact transport_surjective_of_boundary hp hj hρ s z hz w boundary.hom_ext₀
  | succ k ih =>
    have key : ∀ (m : SimplexCategoryᵒᵖ) (y : (∂Δ[k + 1] : SSet.{u}).obj m),
        ∃ x : stdSimplex.obj m.unop ⟶ vertexZeroFibre p σ,
          lift (yonedaEquiv.symm y ≫ ∂Δ[k + 1].ι ≫ s) x ≫ ρ =
            yonedaEquiv.symm y ≫ ∂Δ[k + 1].ι ≫ z := by
      rintro ⟨⟨a⟩⟩ ⟨y, hy⟩
      have hy' := hy
      rw [boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hy'
      obtain ⟨i, hi⟩ := hy'
      rw [stdSimplex.face_singleton_compl, Subcomplex.mem_ofSimplex_obj_iff] at hi
      obtain ⟨f, rfl⟩ := hi
      obtain ⟨w, hw⟩ := ih (stdSimplex.δ i ≫ s) (stdSimplex.δ i ≫ z)
        (by rw [Category.assoc, hz, Category.assoc])
      refine ⟨stdSimplex.map f ≫ w, ?_⟩
      have e : yonedaEquiv.symm (⟨_, hy⟩ : (∂Δ[k + 1] : SSet.{u}).obj _) ≫ ∂Δ[k + 1].ι =
          stdSimplex.map f ≫ stdSimplex.δ i := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp]
        erw [Equiv.apply_symm_apply]
        rfl
      rw [reassoc_of% e, reassoc_of% e, ← comp_lift_assoc, hw]
    choose W hW using key
    let w : (∂Δ[k + 1] : SSet.{u}) ⟶ vertexZeroFibre p σ :=
      { app := fun m => TypeCat.ofHom fun y => yonedaEquiv (W m y)
        naturality := fun m m' f => ConcreteCategory.hom_ext _ _ fun y => by
          change yonedaEquiv (W m' ((∂Δ[k + 1] : SSet.{u}).map f y)) =
            (vertexZeroFibre p σ : SSet).map f (yonedaEquiv (W m y))
          obtain ⟨⟨a⟩⟩ := m'
          refine Eq.trans (congrArg yonedaEquiv ?_) (yonedaEquiv_naturality f.unop (W m y)).symm
          refine transport_injective hp hj hρ
            (yonedaEquiv.symm ((∂Δ[k + 1] : SSet.{u}).map f y) ≫ ∂Δ[k + 1].ι ≫ s) _ _ ?_
          rw [hW]
          have e := yonedaEquiv_symm_naturality_left f.unop y
          rw [Quiver.Hom.op_unop] at e
          rw [← e, Category.assoc, Category.assoc, ← comp_lift_assoc, hW] }
    refine transport_surjective_of_boundary hp hj hρ s z hz w ?_
    refine hom_ext fun m => ConcreteCategory.hom_ext _ _ fun y => ?_
    have h := congrArg yonedaEquiv (hW m y)
    rw [yonedaEquiv_comp, yonedaEquiv_comp] at h
    refine Eq.trans ?_ (h.trans ?_)
    · refine congrArg (ρ.app m) ?_
      refine Prod.ext ?_ rfl
      exact (congrArg (fun y' => s.app m (∂Δ[k + 1].ι.app m y'))
        (yonedaEquiv_symm_apply' y)).symm
    · exact congrArg (fun y' => (∂Δ[k + 1].ι ≫ z).app m y') (yonedaEquiv_symm_apply' y)

end IsMinimalKanFibration

/-- Over a simplex a minimal fibration is the product with the fibre over its vertex `0`. -/
theorem IsMinimalKanFibration.exists_isPullback_prod (hp : IsMinimalKanFibration p) (σ : Δ[n] ⟶ B) :
    ∃ ρ : Δ[n] ⊗ (vertexZeroFibre p σ : SSet) ⟶ E, IsPullback ρ (fst _ _) p σ ∧
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ ρ = (vertexZeroFibre p σ).ι := by
  have := hp.fibration
  let v : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let A : (Δ[n] ⊗ (vertexZeroFibre p σ : SSet)).Subcomplex :=
    (Subcomplex.ofSimplex v).preimage (fst _ _)
  have hA : A.ι ≫ fst _ _ = const v := by
    refine hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨x, ⟨f⟩, hf⟩ := x
    obtain rfl := Subsingleton.elim f (SimplexCategory.const _ _ 0)
    exact hf.symm
  obtain ⟨H, h₀, hH, hB⟩ := exists_lift_homotopy₀ A (p := p) (snd _ _ ≫ (vertexZeroFibre p σ).ι)
    (fst _ _ ≫ A.ι ≫ snd _ _ ≫ (vertexZeroFibre p σ).ι)
    (fst _ _ ▷ Δ[1] ≫ simplexContraction n ≫ σ)
    (by rw [ι₀_fst_assoc])
    (by rw [Category.assoc, vertexZeroFibre_ι_comp, ι₀_comp_assoc, reassoc_of% ι₀_simplexContraction,
      ← Category.assoc (snd _ _), ← Category.assoc (fst _ _), comp_const, comp_const])
    (by
      rw [← comp_whiskerRight_assoc, hA, reassoc_of% const_whiskerRight_simplexContraction]
      simp only [Category.assoc, vertexZeroFibre_ι_comp, const_comp, comp_const])
  have hρ : (ι₁ ≫ H) ≫ p = fst _ _ ≫ σ := by
    rw [Category.assoc, hB, ι₁_comp_assoc, reassoc_of% ι₁_simplexContraction]
  have hj : lift (const v) (𝟙 _) ≫ ι₁ ≫ H = (vertexZeroFibre p σ).ι := by
    let q : (vertexZeroFibre p σ : SSet) ⟶ A := Subcomplex.lift (lift (const v) (𝟙 _)) (by
      rintro m _ ⟨x, rfl⟩
      exact ⟨(SimplexCategory.const _ _ 0).op, rfl⟩)
    rw [show lift (const v) (𝟙 _) = q ≫ A.ι from (Subcomplex.lift_ι _ _).symm, Category.assoc,
      ← ι₁_comp_assoc, hH, ι₁_fst_assoc, ← Category.assoc q,
      show q ≫ A.ι = lift (const v) (𝟙 _) from Subcomplex.lift_ι _ _, lift_snd_assoc,
      Category.id_comp]
  refine ⟨ι₁ ≫ H, IsPullback.of_forall_isPullback_app fun m => ?_, hj⟩
  obtain ⟨⟨k⟩⟩ := m
  rw [Types.isPullback_iff]
  refine ⟨congr_app hρ _, ?_, ?_⟩
  · rintro ⟨s, x⟩ ⟨s', x'⟩ ⟨hz, hs⟩
    obtain rfl : s = s' := hs
    have := transport_injective hp hj hρ (yonedaEquiv.symm s) (yonedaEquiv.symm x)
      (yonedaEquiv.symm x') (yonedaEquiv.injective (by
        simp only [yonedaEquiv_comp]
        rw [yonedaEquiv_lift, yonedaEquiv_lift, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        exact hz))
    rw [yonedaEquiv.symm.injective this]
  · intro z s hzs
    obtain ⟨x, hx⟩ := transport_surjective hp hj hρ (yonedaEquiv.symm s) (yonedaEquiv.symm z)
      (yonedaEquiv.injective (by
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hzs))
    refine ⟨(s, yonedaEquiv x), ?_, rfl⟩
    have h := congrArg yonedaEquiv hx
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    refine Eq.trans ?_ h
    congr 1
    refine Prod.ext ?_ rfl
    exact (Equiv.apply_symm_apply yonedaEquiv s).symm

end SSet
