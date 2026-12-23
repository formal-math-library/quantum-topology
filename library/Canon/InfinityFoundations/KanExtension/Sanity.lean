import Canon.InfinityFoundations.KanExtension
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.NerveTypeColimit
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits
import Canon.Export.Higher.SliceForget.Sanity
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for pointwise left Kan extensions

* The tautological cone on a slice runs from the projection to the constant functor at its vertex.
* In nerves of preorders a pointwise left Kan extension consists of least upper bounds; the
  extensions of a point and along an identity are examples, a constant functor is not.
* Along the empty functor the values are the initial objects.
* The composite that witnesses the colimit may be chosen arbitrarily.
* The cocones use the transformation: in the nerve of a category an arrow that is no split
  monomorphism gives no extension along the identity of the point.
* The cocones use the image of the tautological cone: the functor of `0 < 1` that names the arrow
  `0` of the monoid `(ℕ, ·)` does not extend its value at `0`.
-/

namespace InfinityFoundations.KanExtensionSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

universe u

variable {C D E : SSet.{u}}

/-- The point is an ∞-category. -/
local instance quasicategoryKanPoint : (Δ[0] : SSet.{u}).Quasicategory where
  hornFilling' _ _ _ _ _ :=
    ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩


/-- The point `(id, *)` of the product of a simplex and the point. -/
noncomputable def basePoint (n : SimplexCategoryᵒᵖ) :
    (SSet.stdSimplex.{u}.obj n.unop ⊗ Δ[0]).obj n :=
  (SSet.stdSimplex.objEquiv.symm (𝟙 n.unop),
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0))

/-- A constant map does not depend on the simplex it is evaluated at. -/
lemma const_app {X Y : SSet.{u}} (y : Y _⦋0⦌) {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    (SSet.const y : X ⟶ Y).app n x = Y.map (SimplexCategory.const n.unop ⦋0⦌ 0).op y :=
  rfl

/-- The graph point over a constant end of the interval is the base point at that end. -/
lemma graphPoint_const {X : SSet.{u}} (i : Δ[1] _⦋0⦌) {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    graphPoint ((SSet.const i : X ⟶ Δ[1]).app n x) =
      (lift (𝟙 _) (SSet.const i) : SSet.stdSimplex.obj n.unop ⊗ Δ[0] ⟶ _).app n (basePoint n) := by
  refine Prod.ext rfl ?_
  exact (const_app i x).trans
    (const_app (X := SSet.stdSimplex.obj n.unop ⊗ Δ[0]) i (basePoint n)).symm

/-- The tautological cone starts at the projection of the slice. -/
theorem ι₀_sliceOverCone (d : D _⦋0⦌) :
    SSet.ι₀ ≫ sliceOverCone d = Export.sliceOverVertexForget d := by
  ext n s
  have h₁ := congrArg (((sliceOverToFat d).app n s).1.1.app n)
    (graphPoint_const (X := SSet.sliceOverVertex d) (SSet.stdSimplex.obj₀Equiv.symm 0) s)
  have h₂ := ConcreteCategory.congr_hom
    (NatTrans.congr_app ((sliceOverToFat d).app n s).2.1 n) (basePoint n)
  have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (sliceOverToFat_forget d) n) s
  exact h₁.trans (h₂.trans h₃)

/-- The tautological cone ends at the constant map at the vertex of the slice. -/
theorem ι₁_sliceOverCone (d : D _⦋0⦌) : SSet.ι₁ ≫ sliceOverCone d = SSet.const d := by
  ext n s
  have h₁ := congrArg (((sliceOverToFat d).app n s).1.1.app n)
    (graphPoint_const (X := SSet.sliceOverVertex d) (SSet.stdSimplex.obj₀Equiv.symm 1) s)
  have h₂ := ConcreteCategory.congr_hom
    (NatTrans.congr_app ((sliceOverToFat d).app n s).2.2 n) (basePoint n)
  exact h₁.trans (h₂.trans (const_app (X := Δ[0]) d
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0) : Δ[0].obj n)))

/-- The vertex `0` of the faces opposite to the vertices `1` and `2` of a triangle agree. -/
lemma ι₀_δ_one_eq_ι₀_δ_two (K : SSet.{u}) :
    SSet.ι₀ ≫ (K ◁ SSet.stdSimplex.δ (1 : Fin 3)) = SSet.ι₀ ≫ (K ◁ SSet.stdSimplex.δ 2) := by
  refine CartesianMonoidalCategory.hom_ext _ _ rfl (InfinityCat.stdSimplex_hom_ext fun x ↦ ?_)
  exact SSet.stdSimplex.obj₀Equiv.injective rfl

/-- The vertex `2` of the faces opposite to the vertices `0` and `1` of a triangle agree. -/
lemma ι₁_δ_zero_eq_ι₁_δ_one (K : SSet.{u}) :
    SSet.ι₁ ≫ (K ◁ SSet.stdSimplex.δ (0 : Fin 3)) = SSet.ι₁ ≫ (K ◁ SSet.stdSimplex.δ 1) := by
  refine CartesianMonoidalCategory.hom_ext _ _ rfl (InfinityCat.stdSimplex_hom_ext fun x ↦ ?_)
  exact SSet.stdSimplex.obj₀Equiv.injective rfl

/-- Two composites of the same transformations are colimit cocones together: the composite in the
definition of a pointwise left Kan extension may be chosen arbitrarily. -/
theorem isColimitCocone_composite_congr {K : SSet.{u}} [E.Quasicategory]
    (σ σ' : K ⊗ Δ[2] ⟶ E)
    (h₂ : (K ◁ SSet.stdSimplex.δ 2) ≫ σ = (K ◁ SSet.stdSimplex.δ 2) ≫ σ')
    (h₀ : (K ◁ SSet.stdSimplex.δ 0) ≫ σ = (K ◁ SSet.stdSimplex.δ 0) ≫ σ') {x : E _⦋0⦌}
    (hx : InfinityCat.IsColimitCocone ((K ◁ SSet.stdSimplex.δ 1) ≫ σ) x) :
    InfinityCat.IsColimitCocone ((K ◁ SSet.stdSimplex.δ 1) ≫ σ') x := by
  have hab : SSet.ι₁ ≫ (K ◁ SSet.stdSimplex.δ (2 : Fin 3)) =
      SSet.ι₀ ≫ (K ◁ SSet.stdSimplex.δ 0) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    simp only [Category.assoc, whiskerLeft_snd, SSet.ι₀_snd_assoc, SSet.ι₁_snd_assoc,
      SSet.const_comp]
    congr 1
  have s₀ : SSet.ι₀ ≫ (K ◁ SSet.stdSimplex.δ 1) ≫ σ =
      SSet.ι₀ ≫ (K ◁ SSet.stdSimplex.δ 2) ≫ σ := by
    rw [← Category.assoc, ι₀_δ_one_eq_ι₀_δ_two, Category.assoc]
  have s₀' : SSet.ι₀ ≫ (K ◁ SSet.stdSimplex.δ 1) ≫ σ' =
      SSet.ι₀ ≫ (K ◁ SSet.stdSimplex.δ 2) ≫ σ := by
    rw [h₂, ← Category.assoc, ι₀_δ_one_eq_ι₀_δ_two, Category.assoc]
  have b₀ : SSet.ι₀ ≫ (K ◁ SSet.stdSimplex.δ 0) ≫ σ =
      SSet.ι₁ ≫ (K ◁ SSet.stdSimplex.δ 2) ≫ σ := by
    rw [← Category.assoc, ← hab, Category.assoc]
  have b₁ : SSet.ι₁ ≫ (K ◁ SSet.stdSimplex.δ 0) ≫ σ = SSet.const x := by
    rw [← Category.assoc, ι₁_δ_zero_eq_ι₁_δ_one, Category.assoc]
    exact hx.choose
  have s₁' : SSet.ι₁ ≫ (K ◁ SSet.stdSimplex.δ 1) ≫ σ' = SSet.const x := by
    rw [← Category.assoc, ← ι₁_δ_zero_eq_ι₁_δ_one, Category.assoc, ← h₀]
    exact b₁
  refine hx.of_cls_comp_constCls_eq s₀ hx.choose s₀' s₁' (SSet.Edge.id x)
    (InfinityCat.isInvertibleEdge_id _) ?_
  rw [InfinityCat.constCls_id, Category.comp_id]
  exact ((InfinityCat.MapEdge.cls_comp_cls_iff _ _ _ rfl rfl b₀ b₁ _ _).2
      ⟨σ, rfl, rfl, rfl⟩).symm.trans
    ((InfinityCat.MapEdge.cls_comp_cls_iff _ _ _ rfl rfl b₀ b₁ _ _).2 ⟨σ', h₂.symm, h₀.symm, rfl⟩)

section Preorder

variable {Q R : Type u} [Preorder Q] [Preorder R]

/-- In the nerve of a preorder an edge joins two objects exactly when they are comparable. -/
theorem exists_edge_nerve_iff (q q' : Q) :
    (∃ e : (nerve Q) _⦋1⦌, (nerve Q).δ 1 e = nerveEquiv.symm q ∧
      (nerve Q).δ 0 e = nerveEquiv.symm q') ↔ q ≤ q' := by
  constructor
  · rintro ⟨e, h₁, h₀⟩
    simpa using leOfHom (nerve.homEquiv (SSet.Edge.mk e h₁ h₀))
  · intro h
    exact ⟨(nerve.homEquiv.symm (homOfLE h) : SSet.Edge (nerveEquiv.symm q) (nerveEquiv.symm q')).edge,
      SSet.Edge.src_eq _, SSet.Edge.tgt_eq _⟩

/-- Into the nerve of a preorder a composite of two transformations exists. -/
theorem exists_composite {K : SSet.{u}} (a b : K ⊗ Δ[1] ⟶ nerve R)
    (h : SSet.ι₁ ≫ a = SSet.ι₀ ≫ b) :
    ∃ σ : K ⊗ Δ[2] ⟶ nerve R,
      (K ◁ SSet.stdSimplex.δ 2) ≫ σ = a ∧ (K ◁ SSet.stdSimplex.δ 0) ≫ σ = b := by
  let v : Fin 3 → (K ⟶ nerve R) := ![SSet.ι₀ ≫ a, SSet.ι₁ ≫ a, SSet.ι₁ ≫ b]
  have hv : ∀ (i j : Fin 3), i ≤ j → ∀ x : K _⦋0⦌,
      nerveEquiv ((v i).app _ x) ≤ nerveEquiv ((v j).app _ x) := by
    intro i j hij x
    have h₁ := InfinityCat.nerve_homotopy_le a x
    have h₂ : nerveEquiv ((SSet.ι₁ ≫ a).app _ x) ≤ nerveEquiv ((SSet.ι₁ ≫ b).app _ x) :=
      h ▸ InfinityCat.nerve_homotopy_le b x
    fin_cases i <;> fin_cases j
    all_goals first
      | exact le_rfl
      | exact h₁
      | exact h₂
      | exact h₁.trans h₂
      | exact absurd hij (by decide)
  let g : (K ⊗ Δ[2]) _⦋0⦌ → R := fun w ↦
    nerveEquiv ((v (SSet.stdSimplex.obj₀Equiv w.2)).app _ w.1)
  have hg : ∀ e : (K ⊗ Δ[2]) _⦋1⦌, g ((K ⊗ Δ[2]).δ 1 e) ≤ g ((K ⊗ Δ[2]).δ 0 e) := by
    rintro ⟨e, t⟩
    have ht : SSet.stdSimplex.obj₀Equiv (Δ[2].δ 1 t) ≤ SSet.stdSimplex.obj₀Equiv (Δ[2].δ 0 t) :=
      SSet.stdSimplex.monotone_apply t (show (0 : Fin 2) ≤ 1 by decide)
    exact (hv _ _ ht _).trans (InfinityCat.nerve_le_of_edge _ e)
  have hf : ∀ (j : Fin 3) (i : Fin 2) (x : K _⦋0⦌),
      ((K ◁ SSet.stdSimplex.δ j) ≫ InfinityCat.nerveHomMk g hg).app _
        (x, SSet.stdSimplex.obj₀Equiv.symm i) = (v (j.succAbove i)).app _ x := by
    intro j i x
    refine (InfinityCat.nerveHomMk_app_zero g hg _).trans ?_
    exact (congrArg (fun k ↦ nerveEquiv.symm (nerveEquiv ((v k).app _ x)))
      (rfl : _ = j.succAbove i)).trans (nerveEquiv.symm_apply_apply _)
  refine ⟨InfinityCat.nerveHomMk g hg, InfinityCat.nerve_homotopy_ext ?_ ?_,
    InfinityCat.nerve_homotopy_ext ?_ ?_⟩
  all_goals refine InfinityCat.nerve_hom_ext fun x ↦ ?_
  · exact (congrArg (((K ◁ SSet.stdSimplex.δ 2) ≫ InfinityCat.nerveHomMk g hg).app _)
      (InfinityCat.ι₀_app_zero x)).trans (hf 2 0 x)
  · exact (congrArg (((K ◁ SSet.stdSimplex.δ 2) ≫ InfinityCat.nerveHomMk g hg).app _)
      (InfinityCat.ι₁_app_zero x)).trans (hf 2 1 x)
  · exact (congrArg (((K ◁ SSet.stdSimplex.δ 0) ≫ InfinityCat.nerveHomMk g hg).app _)
      (InfinityCat.ι₀_app_zero x)).trans ((hf 0 0 x).trans (by rw [← h]; rfl))
  · exact (congrArg (((K ◁ SSet.stdSimplex.δ 0) ≫ InfinityCat.nerveHomMk g hg).app _)
      (InfinityCat.ι₁_app_zero x)).trans (hf 0 1 x)

variable {P : Type u} [Preorder P]

/-- In nerves of preorders a pointwise left Kan extension of `φ` along `a` is given by the least
upper bounds of the values of `φ` at the `p` with `a p ≤ q`. -/
theorem isPointwiseLeftKanExtension_nerve_iff (f : nerve P ⟶ nerve Q) (F : nerve P ⟶ nerve R)
    (G : nerve Q ⟶ nerve R) (η : nerve P ⊗ Δ[1] ⟶ nerve R) :
    IsPointwiseLeftKanExtension f F G η ↔ SSet.ι₀ ≫ η = F ∧ SSet.ι₁ ≫ η = f ≫ G ∧
      ∀ q : (nerve Q) _⦋0⦌,
        IsLUB {r | ∃ p : (nerve P) _⦋0⦌,
            nerveEquiv (f.app _ p) ≤ nerveEquiv q ∧ nerveEquiv (F.app _ p) = r}
          (nerveEquiv (G.app _ q)) := by
  have range_eq : ∀ q : (nerve Q) _⦋0⦌,
      Set.range (fun k ↦ nerveEquiv
          ((pullback.fst f (Export.sliceOverVertexForget q) ≫ F).app (op ⦋0⦌) k)) =
        {r | ∃ p : (nerve P) _⦋0⦌,
            nerveEquiv (f.app _ p) ≤ nerveEquiv q ∧ nerveEquiv (F.app _ p) = r} := by
    intro q
    ext r
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨(pullback.fst f _ : _ ⟶ nerve P).app _ k, ?_, rfl⟩
      obtain ⟨e, h₁, h₀⟩ := (Export.SliceForgetSanity.exists_forget_eq_iff q _).1
        ⟨_, (ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition (f := f) (g := Export.sliceOverVertexForget q)) (op ⦋0⦌)) k).symm⟩
      exact (exists_edge_nerve_iff _ _).1
        ⟨e, h₁.trans (nerveEquiv.symm_apply_apply _).symm,
          h₀.trans (nerveEquiv.symm_apply_apply _).symm⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨e, h₁, h₀⟩ := (exists_edge_nerve_iff _ _).2 hp
      obtain ⟨v, hv⟩ := (Export.SliceForgetSanity.exists_forget_eq_iff q (f.app _ p)).2
        ⟨e, h₁.trans (nerveEquiv.symm_apply_apply _), h₀.trans (nerveEquiv.symm_apply_apply _)⟩
      let l : (Δ[0] : SSet.{u}) ⟶ pullback f (Export.sliceOverVertexForget q) :=
        pullback.lift (SSet.yonedaEquiv.symm p) (SSet.yonedaEquiv.symm v) (by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
          exact hv.symm)
      refine ⟨SSet.yonedaEquiv l, ?_⟩
      have hl : (pullback.fst f (Export.sliceOverVertexForget q)).app _ (SSet.yonedaEquiv l) = p := by
        rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
      exact congrArg (fun z : (nerve P) _⦋0⦌ ↦ nerveEquiv (F.app (op ⦋0⦌) z)) hl
  constructor
  · rintro ⟨hF, hG, h⟩
    refine ⟨hF, hG, fun q ↦ ?_⟩
    obtain ⟨σ, h₂, -, hc⟩ := h q
    obtain ⟨x, hx⟩ := nerveEquiv.symm.surjective (G.app _ q)
    rw [← hx, InfinityCat.isColimitCocone_nerve_iff] at hc
    have h0 : SSet.ι₀ ≫ (_ ◁ SSet.stdSimplex.δ 1) ≫ σ = pullback.fst f _ ≫ F := by
      rw [← hF, ← SSet.ι₀_comp_assoc, ← h₂, ← Category.assoc, ← Category.assoc,
        ι₀_δ_one_eq_ι₀_δ_two]
    rw [h0, range_eq] at hc
    rw [← hx, Equiv.apply_symm_apply]
    exact hc.2
  · rintro ⟨hF, hG, h⟩
    refine ⟨hF, hG, fun q ↦ ?_⟩
    have hmid : SSet.ι₁ ≫ (pullback.fst f (Export.sliceOverVertexForget q) ▷ Δ[1]) ≫ η =
        SSet.ι₀ ≫ (pullback.snd f _ ▷ Δ[1]) ≫ sliceOverCone q ≫ G := by
      rw [SSet.ι₁_comp_assoc, SSet.ι₀_comp_assoc, hG, ← Category.assoc SSet.ι₀ (sliceOverCone q),
        ι₀_sliceOverCone, pullback.condition_assoc]
    obtain ⟨σ, h₂, h₀⟩ := exists_composite _ _ hmid
    refine ⟨σ, h₂, h₀, ?_⟩
    obtain ⟨x, hx⟩ := nerveEquiv.symm.surjective (G.app _ q)
    have h0 : SSet.ι₀ ≫ (_ ◁ SSet.stdSimplex.δ 1) ≫ σ = pullback.fst f _ ≫ F := by
      rw [← hF, ← SSet.ι₀_comp_assoc, ← h₂, ← Category.assoc, ← Category.assoc,
        ι₀_δ_one_eq_ι₀_δ_two]
    have h1 : SSet.ι₁ ≫ (_ ◁ SSet.stdSimplex.δ 1) ≫ σ = SSet.const (G.app _ q) := by
      rw [← Category.assoc, ← ι₁_δ_zero_eq_ι₁_δ_one, Category.assoc, h₀, SSet.ι₁_comp_assoc,
        ← Category.assoc SSet.ι₁, ι₁_sliceOverCone, SSet.const_comp, SSet.comp_const]
    rw [← hx, InfinityCat.isColimitCocone_nerve_iff]
    refine ⟨hx ▸ h1, ?_⟩
    rw [h0, range_eq]
    have := h q
    rwa [← hx, Equiv.apply_symm_apply] at this

end Preorder

section Examples

/-- A functor of preorders is its own pointwise left Kan extension along the identity. -/
theorem isPointwiseLeftKanExtension_id {P R : Type u} [Preorder P] [Preorder R]
    (F : nerve P ⟶ nerve R) :
    IsPointwiseLeftKanExtension (𝟙 _) F F (fst (nerve P) Δ[1] ≫ F) := by
  rw [isPointwiseLeftKanExtension_nerve_iff]
  refine ⟨by simp, by simp, fun q ↦ ⟨?_, fun r hr ↦ hr ⟨q, le_rfl, rfl⟩⟩⟩
  rintro r ⟨p, hp, rfl⟩
  obtain ⟨e, h₁, h₀⟩ := (exists_edge_nerve_iff _ _).2 hp
  refine le_trans (le_of_eq ?_) ((InfinityCat.nerve_le_of_edge F e).trans (le_of_eq ?_))
  · exact congrArg (fun z : (nerve P) _⦋0⦌ ↦ nerveEquiv (F.app (op ⦋0⦌) z))
      (h₁.trans (nerveEquiv.symm_apply_apply _)).symm
  · exact congrArg (fun z : (nerve P) _⦋0⦌ ↦ nerveEquiv (F.app (op ⦋0⦌) z))
      (h₀.trans (nerveEquiv.symm_apply_apply _))

/-- The constant functor at `true` is not the pointwise left Kan extension of the identity of
`Bool` along the identity, whatever the transformation. -/
theorem not_isPointwiseLeftKanExtension_const (η : nerve Bool ⊗ Δ[1] ⟶ nerve Bool) :
    ¬ IsPointwiseLeftKanExtension (𝟙 _) (𝟙 _)
      (SSet.const (nerveEquiv.symm true)) η := by
  rw [isPointwiseLeftKanExtension_nerve_iff]
  rintro ⟨-, -, h⟩
  have hq := (h (nerveEquiv.symm false)).2 (show false ∈ _ by
    rintro r ⟨p, hp, rfl⟩
    simpa using hp)
  simp at hq
  exact absurd hq (by decide)

/-- For a full subcategory with the identity as transformation the notion gives back the left Kan
extensions along a full inclusion: in preorders `G q` is the least upper bound of the values of `G`
at the `p` in the subset below `q`. -/
theorem isPointwiseLeftKanExtension_inclusion_iff {Q R : Type u} [Preorder Q] [Preorder R]
    (S : Set Q) (hS : Monotone ((↑) : S → Q)) (G : nerve Q ⟶ nerve R) :
    IsPointwiseLeftKanExtension (nerveMap hS.functor) (nerveMap hS.functor ≫ G) G
        (fst _ Δ[1] ≫ nerveMap hS.functor ≫ G) ↔
      ∀ q : Q, IsLUB {r | ∃ p ∈ S, p ≤ q ∧
          nerveEquiv (G.app (op ⦋0⦌) (nerveEquiv.symm p)) = r}
        (nerveEquiv (G.app (op ⦋0⦌) (nerveEquiv.symm q))) := by
  rw [isPointwiseLeftKanExtension_nerve_iff]
  have hv : ∀ p : (nerve S) _⦋0⦌,
      (nerveMap hS.functor).app (op ⦋0⦌) p = nerveEquiv.symm ((nerveEquiv p : S) : Q) := by
    intro p
    obtain ⟨p, rfl⟩ := nerveEquiv.symm.surjective p
    exact (nerveMap_app_mk₀ hS.functor p).trans (by simp; rfl)
  have hset : ∀ q : (nerve Q) _⦋0⦌,
      {r | ∃ p : (nerve S) _⦋0⦌, nerveEquiv ((nerveMap hS.functor).app (op ⦋0⦌) p) ≤ nerveEquiv q ∧
          nerveEquiv ((nerveMap hS.functor ≫ G).app (op ⦋0⦌) p) = r} =
        {r | ∃ p ∈ S, p ≤ nerveEquiv q ∧
          nerveEquiv (G.app (op ⦋0⦌) (nerveEquiv.symm p)) = r} := by
    intro q
    ext r
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, (nerveEquiv p).2, (le_of_eq (congrArg nerveEquiv (hv p)).symm).trans hp |>.trans'
        (le_of_eq (Equiv.apply_symm_apply _ _).symm),
        congrArg (fun z : (nerve Q) _⦋0⦌ ↦ nerveEquiv (G.app (op ⦋0⦌) z)) (hv p).symm⟩
    · rintro ⟨p, hp, hle, rfl⟩
      refine ⟨nerveEquiv.symm ⟨p, hp⟩, ?_, congrArg
        (fun z : (nerve Q) _⦋0⦌ ↦ nerveEquiv (G.app (op ⦋0⦌) z))
        ((hv _).trans (by simp; rfl))⟩
      exact (le_of_eq ((congrArg nerveEquiv (hv _)).trans (by simp))).trans hle
  constructor
  · rintro ⟨-, -, h⟩ q
    have := (congrArg (IsLUB · _) (hset (nerveEquiv.symm q))).mp (h (nerveEquiv.symm q))
    rwa [Equiv.apply_symm_apply] at this
  · intro h
    refine ⟨by simp, by simp, fun q ↦ (congrArg (IsLUB · _) (hset q)).mpr ?_⟩
    obtain ⟨q, rfl⟩ := nerveEquiv.symm.surjective q
    rw [Equiv.apply_symm_apply]
    exact h q

/-- Extension along the inclusion of the point at `true` adds the least element at `false`. -/
theorem isPointwiseLeftKanExtension_point :
    ∃ η : nerve PUnit.{1} ⊗ Δ[1] ⟶ nerve Bool,
      IsPointwiseLeftKanExtension (SSet.const (nerveEquiv.symm true) : nerve PUnit.{1} ⟶ _)
        (SSet.const (nerveEquiv.symm true)) (𝟙 (nerve Bool)) η := by
  refine ⟨SSet.const (nerveEquiv.symm true), ?_⟩
  rw [isPointwiseLeftKanExtension_nerve_iff]
  refine ⟨SSet.comp_const _ _, (SSet.comp_const _ _).trans (Category.comp_id _).symm, fun q ↦ ?_⟩
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective q
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rintro r ⟨p, hp, rfl⟩
    exact le_trans (le_of_eq (by simp)) hp
  · change b ≤ r
    cases b
    · exact Bool.false_le r
    · exact hr ⟨nerveEquiv.symm PUnit.unit, by simp, rfl⟩

/-- The leg at a vertex of a composite of two transformations in the nerve of a category is the
composite of their legs. -/
lemma composite_leg {A : Type u} [Category.{u} A] {X Y Z : A} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    {K : SSet.{u}} (σ : K ⊗ Δ[2] ⟶ nerve A) (k : K _⦋0⦌)
    (h₂ : ((K ◁ SSet.stdSimplex.δ 2) ≫ σ).app _
      ((K.σ 0 k, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (K ⊗ Δ[1]) _⦋1⦌) =
        (nerve.edgeMk φ).edge)
    (h₀ : ((K ◁ SSet.stdSimplex.δ 0) ≫ σ).app _
      ((K.σ 0 k, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (K ⊗ Δ[1]) _⦋1⦌) =
        (nerve.edgeMk ψ).edge) :
    ((K ◁ SSet.stdSimplex.δ 1) ≫ σ).app _
      ((K.σ 0 k, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (K ⊗ Δ[1]) _⦋1⦌) =
        (nerve.edgeMk (φ ≫ ψ)).edge := by
  let s : (nerve A) _⦋2⦌ := σ.app (op ⦋2⦌)
    ((K.σ 0 (K.σ 0 k), SSet.yonedaEquiv (𝟙 (Δ[2] : SSet.{u}))) : (K ⊗ Δ[2]) _⦋2⦌)
  have face : ∀ j : Fin 3, (nerve A).δ j s = ((K ◁ SSet.stdSimplex.δ j) ≫ σ).app _
      ((K.σ 0 k, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (K ⊗ Δ[1]) _⦋1⦌) := by
    intro j
    refine (NatTrans.naturality_apply σ _ _).symm.trans (congrArg (σ.app _) (Prod.ext ?_ ?_))
    · change K.map (SimplexCategory.δ j).op (K.map (SimplexCategory.σ 0).op
        (K.map (SimplexCategory.σ 0).op k)) = K.map (SimplexCategory.σ 0).op k
      simp only [← Functor.map_comp_apply, ← op_comp]
      exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ K.map θ.op k)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))
    · exact SSet.stdSimplex.objEquiv.injective (by
        change SimplexCategory.δ j ≫ 𝟙 _ = 𝟙 _ ≫ SimplexCategory.δ j
        simp)
  have e₂ : (nerve A).δ 2 s = (nerve.edgeMk φ).edge := (face 2).trans h₂
  have e₀ : (nerve A).δ 0 s = (nerve.edgeMk ψ).edge := (face 0).trans h₀
  let e : SSet.Edge (nerveEquiv.symm X) (nerveEquiv.symm Z) :=
    SSet.Edge.mk ((nerve A).δ 1 s)
      ((ConcreteCategory.congr_hom ((nerve A).δ_comp_δ (i := 1) (j := 1) le_rfl) s).symm.trans
        ((congrArg ((nerve A).δ 1) e₂).trans (nerve.edgeMk φ).src_eq))
      ((ConcreteCategory.congr_hom ((nerve A).δ_comp_δ (i := 0) (j := 0) le_rfl) s).trans
        ((congrArg ((nerve A).δ 0) e₀).trans (nerve.edgeMk ψ).tgt_eq))
  have hc : nerve.homEquiv (nerve.edgeMk φ) ≫ nerve.homEquiv (nerve.edgeMk ψ) = nerve.homEquiv e :=
    (InfinityCat.nerve_nonempty_compStruct_iff _ _ _).1
      ⟨SSet.Edge.CompStruct.mk s e₂ e₀ rfl⟩
  rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk] at hc
  refine (face 1).symm.trans (congrArg SSet.Edge.edge (nerve.homEquiv.injective ?_ :
    e = nerve.edgeMk (φ ≫ ψ)))
  rw [nerve.homEquiv_edgeMk]
  exact hc.symm

/-- An edge in the image of a constant map to a nerve is an identity. -/
lemma const_app_edge {A : Type u} [Category.{u} A] (X : A) {K : SSet.{u}} (e : K _⦋1⦌) :
    (SSet.const (nerveEquiv.symm X) : K ⟶ nerve A).app (op ⦋1⦌) e = (nerve.edgeMk (𝟙 X)).edge :=
  InfinityCat.const_app_one_eq_mk₁_id X e

/-- Along the identity of the point a transformation in the nerve of a category that is not a
split monomorphism is no pointwise left Kan extension: the cocone uses the transformation. -/
theorem not_isPointwiseLeftKanExtension_of_not_split {A : Type u} [Category.{u} A] {X Y : A}
    (φ : X ⟶ Y) (hφ : ∀ g : Y ⟶ X, φ ≫ g ≠ 𝟙 X) :
    ¬ IsPointwiseLeftKanExtension (𝟙 (Δ[0] : SSet.{u})) (SSet.const (nerveEquiv.symm X))
      (SSet.const (nerveEquiv.symm Y))
      (snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge) := by
  rintro ⟨hF, hG, h⟩
  obtain ⟨σ, h₂, h₀, hc⟩ := h (SSet.stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨v, hv⟩ := Export.SliceForgetSanity.exists_forget_eq_self
    (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌)
  have h₀' := h₀.trans (((congrArg (fun g ↦ (pullback.snd _ _ ▷ Δ[1]) ≫ g)
    (SSet.comp_const _ _))).trans (SSet.comp_const _ _))
  have h₂' : (_ ◁ SSet.stdSimplex.δ 2) ≫ σ =
      snd _ Δ[1] ≫ SSet.yonedaEquiv.symm (nerve.edgeMk φ).edge := by
    rw [h₂, whiskerRight_snd_assoc]
  have leg := fun k ↦ (composite_leg φ (𝟙 Y) σ k
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h₂' _) _).trans
      (SSet.yonedaEquiv.apply_symm_apply ((nerve.edgeMk φ).edge : (nerve A) _⦋1⦌)))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h₀' _) _).trans (const_app_edge Y _))).trans
      (by rw [Category.comp_id])
  have hp : SSet.ι₀ ≫ (_ ◁ SSet.stdSimplex.δ 1) ≫ σ = SSet.const (nerveEquiv.symm X) := by
    rw [← Category.assoc, ι₀_δ_one_eq_ι₀_δ_two, Category.assoc, h₂, SSet.ι₀_comp_assoc, hF]
    exact SSet.comp_const _ _
  have hY : (SSet.const (nerveEquiv.symm Y) : (Δ[0] : SSet.{u}) ⟶ nerve A).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 0) = nerveEquiv.symm Y := InfinityCat.const_app_zero _ _
  replace hc := hY ▸ hc
  obtain ⟨hx, -⟩ := id hc
  obtain ⟨g, hg, -⟩ := (InfinityCat.isColimitCocone_nerve_iff_of_legs.{u, u}
    (p := SSet.const (nerveEquiv.symm X)) _ hp hx (α := fun _ ↦ φ) leg).1 hc X (fun _ ↦ 𝟙 X)
    (fun {k k'} e ↦ (Category.comp_id _).trans
      (InfinityCat.mk₁_injective ((InfinityCat.mk₁_homEquiv_map _ e).trans
        (InfinityCat.const_app_one_eq_mk₁_id X e.edge))))
  refine hφ g (hg (SSet.yonedaEquiv (pullback.lift
    (SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm 0)) (SSet.yonedaEquiv.symm v) ?_)))
  exact SSet.stdSimplex.ext₀

/-- In the category with one object of the multiplicative monoid of natural numbers the arrow `0`
is no pointwise left Kan extension along the identity of the point. -/
theorem not_isPointwiseLeftKanExtension_singleObj_zero :
    ¬ IsPointwiseLeftKanExtension (𝟙 (Δ[0] : SSet.{0}))
      (SSet.const (nerveEquiv.symm (SingleObj.star ℕ))) (SSet.const (nerveEquiv.symm (SingleObj.star ℕ)))
      (snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm
        (nerve.edgeMk (SingleObj.toEnd ℕ 0 : SingleObj.star ℕ ⟶ SingleObj.star ℕ)).edge) :=
  not_isPointwiseLeftKanExtension_of_not_split _ fun g hg ↦ by
    have h : (show ℕ from g) * 0 = (1 : ℕ) := hg
    exact absurd h (by simp)

/-- The functor of `0 < 1` to the monoid `(ℕ, ·)` that names the arrow `0`. -/
abbrev zeroArrow : Fin 2 ⥤ SingleObj ℕ :=
  ComposableArrows.mk₁ (SingleObj.toEnd ℕ 0 : SingleObj.star ℕ ⟶ SingleObj.star ℕ)

/-- The edge of the tautological cone at an object of the slice ends at `d`. -/
lemma δ_zero_sliceOverCone_edge (d : D _⦋0⦌) (s : (SSet.sliceOverVertex d) _⦋0⦌) :
    D.δ 0 ((sliceOverCone d).app (op ⦋1⦌) (((SSet.sliceOverVertex d).σ 0 s,
      SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (SSet.sliceOverVertex d ⊗ Δ[1]) _⦋1⦌)) = d := by
  refine (NatTrans.naturality_apply (sliceOverCone d)
    (SimplexCategory.δ (0 : Fin 2)).op _).symm.trans ?_
  refine Eq.trans (congrArg ((sliceOverCone d).app (op ⦋0⦌)) ?_)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_sliceOverCone d) _) s).trans
      (InfinityCat.const_app_zero _ _))
  refine Prod.ext ?_ (SSet.stdSimplex.obj₀Equiv.injective rfl)
  exact ConcreteCategory.congr_hom
    ((SSet.sliceOverVertex d).δ_comp_σ_self (n := 0) (i := 0)) s

/-- The edge of the tautological cone at an object of the slice starts at its source. -/
lemma δ_one_sliceOverCone_edge (d : D _⦋0⦌) (s : (SSet.sliceOverVertex d) _⦋0⦌) :
    D.δ 1 ((sliceOverCone d).app (op ⦋1⦌) (((SSet.sliceOverVertex d).σ 0 s,
      SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : (SSet.sliceOverVertex d ⊗ Δ[1]) _⦋1⦌)) =
        (Export.sliceOverVertexForget d).app _ s := by
  refine (NatTrans.naturality_apply (sliceOverCone d)
    (SimplexCategory.δ (1 : Fin 2)).op _).symm.trans ?_
  refine Eq.trans (congrArg ((sliceOverCone d).app (op ⦋0⦌)) ?_)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_sliceOverCone d) _) s)
  refine Prod.ext ?_ (SSet.stdSimplex.obj₀Equiv.injective rfl)
  exact ConcreteCategory.congr_hom
    ((SSet.sliceOverVertex d).δ_comp_σ_succ (n := 0) (i := 0)) s

/-- `zeroArrow` carries the edge from `0` to `1` to the arrow `0`. -/
lemma nerveMap_zeroArrow_edge {e : ComposableArrows (Fin 2) 1}
    (h₁ : (nerve (Fin 2)).δ 1 e = nerveEquiv.symm (0 : Fin 2))
    (h₀ : (nerve (Fin 2)).δ 0 e = nerveEquiv.symm (1 : Fin 2)) :
    (nerveMap zeroArrow).app (op ⦋1⦌) e =
      (nerve.edgeMk (SingleObj.toEnd ℕ 0 : SingleObj.star ℕ ⟶ SingleObj.star ℕ)).edge := by
  obtain rfl : e = (𝟭 (Fin 2) : ComposableArrows (Fin 2) 1) := by
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
    fin_cases i
    exacts [congrArg nerveEquiv h₁, congrArg nerveEquiv h₀]
  exact Functor.id_comp _

/-- The cone of the slice enters the cocone: along the inclusion of the start of `0 < 1` the
functor that names the arrow `0` does not extend its value at the start, since the leg at the end
is that arrow. -/
theorem not_isPointwiseLeftKanExtension_zeroArrow :
    ¬ IsPointwiseLeftKanExtension
      (SSet.const (nerveEquiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2))
      (SSet.const (nerveEquiv.symm (SingleObj.star ℕ))) (nerveMap zeroArrow)
      (SSet.const (nerveEquiv.symm (SingleObj.star ℕ))) := by
  rintro ⟨-, -, h⟩
  let X := SingleObj.star ℕ
  obtain ⟨σ, h₂, h₀, hc⟩ := h (nerveEquiv.symm 1)
  obtain ⟨v, hv⟩ := (Export.SliceForgetSanity.exists_forget_eq_iff
    (C := nerve (Fin 2)) (nerveEquiv.symm 1) (nerveEquiv.symm 0)).2
      ((exists_edge_nerve_iff (0 : Fin 2) 1).2 (Fin.zero_le _))
  let P := pullback (SSet.const (nerveEquiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2))
    (Export.sliceOverVertexForget (C := nerve (Fin 2)) (nerveEquiv.symm 1))
  let q : P ⟶ _ := pullback.snd (SSet.const (nerveEquiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2))
    (Export.sliceOverVertexForget (C := nerve (Fin 2)) (nerveEquiv.symm 1))
  have leg : ∀ k : P _⦋0⦌, ((P ◁ SSet.stdSimplex.δ 1) ≫ σ).app _
      ((P.σ 0 k, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))) : (P ⊗ Δ[1]) _⦋1⦌) =
      ComposableArrows.mk₁ (SingleObj.toEnd ℕ 0 : X ⟶ X) := fun k ↦ by
    refine (composite_leg (𝟙 X) (SingleObj.toEnd ℕ 0 : X ⟶ X) σ k
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (h₂.trans (SSet.comp_const _ _)) _) _).trans
        (const_app_edge X _))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) _).trans ?_)).trans
        (by rw [Category.id_comp]; rfl)
    have hq : (Export.sliceOverVertexForget (C := nerve (Fin 2)) (nerveEquiv.symm 1)).app _
        (q.app (op ⦋0⦌) k) = nerveEquiv.symm (0 : Fin 2) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition :
        (pullback.fst _ _ : P ⟶ _) ≫ _ = q ≫ _) (op ⦋0⦌)) k).symm.trans
          (InfinityCat.const_app_zero _ _)
    have hw : (q ▷ Δ[1]).app (op ⦋1⦌) ((P.σ 0 k, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))) :
          (P ⊗ Δ[1]) _⦋1⦌) =
        (((SSet.sliceOverVertex (C := nerve (Fin 2)) (nerveEquiv.symm 1)).σ 0 (q.app (op ⦋0⦌) k),
          SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))) : (_ ⊗ Δ[1] : SSet.{0}) _⦋1⦌) :=
      Prod.ext (by
        exact NatTrans.naturality_apply q (SimplexCategory.σ (0 : Fin 1)).op k) rfl
    exact (congrArg (fun w ↦ (nerveMap zeroArrow).app (op ⦋1⦌)
        ((sliceOverCone (D := nerve (Fin 2)) (nerveEquiv.symm 1)).app (op ⦋1⦌) w)) hw).trans
        (nerveMap_zeroArrow_edge ((δ_one_sliceOverCone_edge _ (q.app (op ⦋0⦌) k)).trans hq)
          (δ_zero_sliceOverCone_edge _ (q.app (op ⦋0⦌) k)))
  have hp : SSet.ι₀ ≫ (P ◁ SSet.stdSimplex.δ 1) ≫ σ = SSet.const (nerveEquiv.symm X) := by
    rw [← Category.assoc, ι₀_δ_one_eq_ι₀_δ_two, Category.assoc, h₂, SSet.ι₀_comp_assoc]
    exact (congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)
  have hX : (nerveMap zeroArrow).app (op ⦋0⦌) (nerveEquiv.symm 1) = nerveEquiv.symm X :=
    ComposableArrows.ext₀ rfl
  replace hc := hX ▸ hc
  obtain ⟨hx, -⟩ := id hc
  obtain ⟨g, hg, -⟩ := (InfinityCat.isColimitCocone_nerve_iff_of_legs.{0, 0}
    (p := SSet.const (nerveEquiv.symm X)) _ hp hx
    (α := fun _ ↦ (SingleObj.toEnd ℕ 0 : X ⟶ X)) leg).1 hc X (fun _ ↦ 𝟙 X)
    (fun {k k'} e ↦ (Category.comp_id _).trans
      (InfinityCat.mk₁_injective ((InfinityCat.mk₁_homEquiv_map _ e).trans
        (InfinityCat.const_app_one_eq_mk₁_id X e.edge))))
  let l : (Δ[0] : SSet.{0}) ⟶ P := pullback.lift (𝟙 _) (SSet.yonedaEquiv.symm v) (by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (InfinityCat.const_app_zero _ _).trans hv.symm)
  have h01 : (show ℕ from g) * 0 = (1 : ℕ) := hg (SSet.yonedaEquiv l)
  exact absurd h01 (by simp)

/-- Along the empty functor a pointwise left Kan extension takes initial objects as values. -/
theorem isPointwiseLeftKanExtension_isEmpty_iff {C D E : SSet.{u}} [D.Quasicategory]
    [E.Quasicategory] [IsEmpty (C _⦋0⦌)] (f : C ⟶ D) (F : C ⟶ E) (G : D ⟶ E) (η : C ⊗ Δ[1] ⟶ E) :
    IsPointwiseLeftKanExtension f F G η ↔
      ∀ d, InfinityCat.IsStronglyInitial (G.app _ d) := by
  have : ∀ d : D _⦋0⦌, IsEmpty ((pullback f (Export.sliceOverVertexForget d)) _⦋0⦌) :=
    fun d ↦ ⟨fun k ↦ isEmptyElim ((pullback.fst f _ : _ ⟶ C).app (op ⦋0⦌) k)⟩
  have : ∀ d : D _⦋0⦌,
      IsEmpty ((pullback f (Export.sliceOverVertexForget d) ⊗ Δ[1]) _⦋0⦌) :=
    fun d ↦ ⟨fun k ↦ isEmptyElim k.1⟩
  have : ∀ d : D _⦋0⦌,
      IsEmpty ((pullback f (Export.sliceOverVertexForget d) ⊗ Δ[2]) _⦋0⦌) :=
    fun d ↦ ⟨fun k ↦ isEmptyElim k.1⟩
  constructor
  · rintro ⟨-, -, h⟩ d
    obtain ⟨σ, -, -, hc⟩ := h d
    exact (InfinityCat.isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).1 hc
  · intro h
    refine ⟨InfinityCat.hom_ext_of_isEmpty_vertex _ _, InfinityCat.hom_ext_of_isEmpty_vertex _ _,
      fun d ↦ ⟨SSet.const (G.app _ d), InfinityCat.hom_ext_of_isEmpty_vertex _ _,
        InfinityCat.hom_ext_of_isEmpty_vertex _ _, ?_⟩⟩
    exact (InfinityCat.isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).2 (h d)

end Examples

end InfinityFoundations.KanExtensionSanity
