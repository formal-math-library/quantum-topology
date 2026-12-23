/-
Pinned paths of composable pairs of lax triangles.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainLifts
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CellFillers
import Canon.FusionFieldTheory.Proofs.LaxCoslice.LaxSpan
import Canon.Lemmas.HigherCat.Anodyne
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange

/-!
# Pins of paths of composable pairs

A path of triangles with squares has pins with given pins of the first sides of the triangles and
given pins at its end. So two pairs in one component, the second the image of pinned data, are
joined by pinned paths which end at these data and move the common middle only once. Where the
images of the columns at the start stand still, so do the pinned columns there.

## Main results

* `FusionFieldTheory.LaxSpan.exists_pinned_columnPath`: paths of columns with given ends.
* `FusionFieldTheory.LaxSpan.exists_pinned_spanPath`: pins of a path over its first sides.
* `FusionFieldTheory.LaxSpan.exists_pinned_pairPath`: pins of a path of pairs, from its end.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory
open HigherCat.Bridge (pinned pinnedι vertexApp pinnedι_vertexApp pinned_hom_ext exists_pinned_lift
  face_vertexApp)
open HigherCat (intervalVertex IsSegalSpace)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.LaxSpan

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}

/-- A face and a vertex of it. -/
theorem side_vertexApp (W : SimplicialObject (SimplicialObject SSet.{0})) (j : Fin 3) (i : Fin 2) :
    (W.map (SimplexCategory.δ j).op).app (op ⦋0⦌) ≫ vertexApp W (op ⦋1⦌) (op ⦋0⦌) i =
      vertexApp W (op ⦋2⦌) (op ⦋0⦌) ((SimplexCategory.δ j).toOrderHom i) :=
  face_vertexApp (op ⦋2⦌) (op ⦋0⦌) (a' := op ⦋1⦌) (SimplexCategory.δ j) W i

/-- A row and a vertex of it. -/
theorem row_vertexApp (W : SimplicialObject (SimplicialObject SSet.{0})) (j i : Fin 2) :
    row W j ≫ vertexApp W (op ⦋1⦌) (op ⦋0⦌) i =
      vertexApp W (op ⦋1⦌) (op ⦋1⦌) i ≫ (W _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op :=
  (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).naturality _

/-- The bottom of a column. -/
abbrev bottom (W : SimplicialObject (SimplicialObject SSet.{0})) :
    (W _⦋0⦌) _⦋1⦌ ⟶ (W _⦋0⦌) _⦋0⦌ :=
  (W _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op

/-- The column standing still at a vertex. -/
abbrev still (W : SimplicialObject (SimplicialObject SSet.{0})) :
    (W _⦋0⦌) _⦋0⦌ ⟶ (W _⦋0⦌) _⦋1⦌ :=
  (W _⦋0⦌).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op

/-- A column standing still has its vertex as bottom. -/
@[reassoc]
theorem still_bottom (W : SimplicialObject (SimplicialObject SSet.{0})) :
    still W ≫ bottom W = 𝟙 _ := by
  rw [← Functor.map_comp, ← op_comp,
    Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (_ ≫ _) (𝟙 _), op_id, CategoryTheory.Functor.map_id]

/-- The columns standing still are natural. -/
theorem still_pinnedι :
    still (pinned Y) ≫ ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌) =
      ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌) ≫ still Y :=
  ((pinnedι Y).app (op ⦋0⦌)).naturality _

/-- The ends of the boundary of the interval. -/
theorem intervalVertex_eq_boundary (i : Fin 2) :
    intervalVertex i = SSet.boundary.ι (1 - i) ≫ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι := by
  rw [SSet.boundary.ι_ι]
  fin_cases i
  · exact SSet.stdSimplex.δ_one_eq_const.symm
  · exact SSet.stdSimplex.δ_zero_eq_const.symm

/-- **Pinned paths of columns.** A path of columns has pins over a given path of bottoms with
given pins at both ends. -/
theorem exists_pinned_columnPath
    (hY : (MorphismProperty.monomorphisms SSet.{0}).rlp (bottom Y))
    (v : Δ[1] ⟶ (Y _⦋0⦌) _⦋1⦌) (b : Δ[1] ⟶ (pinned Y _⦋0⦌) _⦋0⦌)
    (hb : b ≫ ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌) = v ≫ bottom Y)
    (y : Fin 2 → (Δ[0] ⟶ (pinned Y _⦋0⦌) _⦋1⦌))
    (hy : ∀ i, y i ≫ ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌) = intervalVertex i ≫ v)
    (hy' : ∀ i, y i ≫ bottom (pinned Y) = intervalVertex i ≫ b) :
    ∃ c : Δ[1] ⟶ (pinned Y _⦋0⦌) _⦋1⦌,
      c ≫ ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌) = v ∧ c ≫ bottom (pinned Y) = b ∧
        ∀ i, intervalVertex i ≫ c = y i := by
  let y₀ := HigherCat.boundaryOneDesc (SSet.yonedaEquiv (y 0)) (SSet.yonedaEquiv (y 1))
  have e : ∀ i, SSet.boundary.ι (1 - i) ≫ y₀ = y i := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact (HigherCat.boundary_ι_one_comp_boundaryOneDesc _ _).trans
        (HigherCat.eq_const_yonedaEquiv _).symm
    · exact (HigherCat.boundary_ι_zero_comp_boundaryOneDesc _ _).trans
        (HigherCat.eq_const_yonedaEquiv _).symm
  have ext {X : SSet.{0}} {f g : ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ X}
      (h : ∀ i : Fin 2, SSet.boundary.ι (1 - i) ≫ f = SSet.boundary.ι (1 - i) ≫ g) : f = g :=
    SSet.boundary.hom_ext fun i ↦ by simpa using h (1 - i)
  obtain ⟨c, hc, hcb, hc₀⟩ := Extension.exists_pinned_column_family_of_part
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) hY v b hb
    (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι
    (fun _ ↦ Subtype.val_injective) y₀
    (ext fun i ↦ by
      rw [← Category.assoc, e, hy, intervalVertex_eq_boundary, Category.assoc])
    (ext fun i ↦ by
      rw [← Category.assoc, e, hy', intervalVertex_eq_boundary, Category.assoc])
  exact ⟨c, hc, hcb, fun i ↦ by rw [intervalVertex_eq_boundary, Category.assoc, hc₀, e]⟩

variable (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hY : (MorphismProperty.monomorphisms SSet.{0}).rlp
    ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op))

include hrows hY in
/-- **Pins over given first sides, from the end.** Where the images of the columns stand still at
the start, so do the pinned columns. -/
theorem exists_pinned_spanPath (γ : Δ[1] ⟶ span Y)
    (θ : Δ[0] ⟶ (pinned Y _⦋2⦌) _⦋0⦌) (k : Δ[0] ⟶ (pinned Y _⦋1⦌) _⦋1⦌)
    (hθ : θ ≫ ((pinnedι Y).app (op ⦋2⦌)).app (op ⦋0⦌) = intervalVertex 1 ≫ γ ≫ triangle Y)
    (hk : k ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌) = intervalVertex 1 ≫ γ ≫ square Y)
    (hglue : k ≫ row (pinned Y) 0 = θ ≫ longSide (pinned Y))
    (R : Δ[1] ⟶ (pinned Y _⦋1⦌) _⦋0⦌)
    (hR : R ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) = γ ≫ side Y)
    (hR₁ : intervalVertex 1 ≫ R =
      θ ≫ ((pinned Y).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌))
    (hstart : ∀ i : Fin 2, intervalVertex 0 ≫ γ ≫ square Y ≫ vertexApp Y (op ⦋1⦌) (op ⦋1⦌) i =
      (intervalVertex 0 ≫ γ ≫ square Y ≫ vertexApp Y (op ⦋1⦌) (op ⦋1⦌) i ≫ bottom Y) ≫ still Y) :
    ∃ (Γ : Δ[1] ⟶ (pinned Y _⦋2⦌) _⦋0⦌) (Q : Δ[1] ⟶ (pinned Y _⦋1⦌) _⦋1⦌),
      Γ ≫ ((pinnedι Y).app (op ⦋2⦌)).app (op ⦋0⦌) = γ ≫ triangle Y ∧
      Q ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌) = γ ≫ square Y ∧
      intervalVertex 1 ≫ Γ = θ ∧ intervalVertex 1 ≫ Q = k ∧
      Γ ≫ ((pinned Y).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌) = R ∧
      Q ≫ row (pinned Y) 0 = Γ ≫ longSide (pinned Y) ∧
      ∀ i : Fin 2, intervalVertex 0 ≫ Q ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) i =
        (intervalVertex 0 ≫ Q ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) i ≫ bottom (pinned Y)) ≫
          still (pinned Y) := by
  let τ := γ ≫ triangle Y
  let σ := γ ≫ square Y
  let ι₀ := ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌)
  let v : Fin 2 → (Δ[1] ⟶ (Y _⦋0⦌) _⦋1⦌) := fun i => σ ≫ vertexApp Y (op ⦋1⦌) (op ⦋1⦌) i
  have hσ : σ ≫ row Y 0 = τ ≫ longSide Y := by
    rw [Category.assoc, Category.assoc, condition]
  have hRv : ∀ i : Fin 2, (R ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) i) ≫ ι₀ =
      τ ≫ vertexApp Y (op ⦋2⦌) (op ⦋0⦌) ((SimplexCategory.δ (2 : Fin 3)).toOrderHom i) :=
    fun i => by
      rw [Category.assoc, pinnedι_vertexApp, ← Category.assoc, hR, Category.assoc, Category.assoc,
        side_vertexApp, ← Category.assoc]
  have hvτ : ∀ i : Fin 2, v i ≫ bottom Y =
      τ ≫ vertexApp Y (op ⦋2⦌) (op ⦋0⦌) ((SimplexCategory.δ (1 : Fin 3)).toOrderHom i) :=
    fun i => by
      refine (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (row_vertexApp Y 0 i).symm).trans ?_)
      rw [← Category.assoc, hσ, Category.assoc, side_vertexApp]
  have hkv : ∀ i : Fin 2, (k ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) i) ≫
      ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌) = intervalVertex 1 ≫ v i := fun i => by
    rw [Category.assoc, pinnedι_vertexApp, reassoc_of% hk]
    simp only [v, σ, Category.assoc]
  have hkb : ∀ i : Fin 2, (k ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) i) ≫ bottom (pinned Y) =
      θ ≫ vertexApp (pinned Y) (op ⦋2⦌) (op ⦋0⦌) ((SimplexCategory.δ (1 : Fin 3)).toOrderHom i) :=
    fun i => by rw [Category.assoc, ← row_vertexApp, reassoc_of% hglue, side_vertexApp]
  -- the path of the pins at the last vertex, from the end
  have := CobordismLow.DimensionTwo.DualPart.fibration_pinnedι_app hrows (op ⦋0⦌) (op ⦋0⦌)
  obtain ⟨b₁, hb₁e, hb₁⟩ := HigherCat.exists_path_lift_at ι₀ 1
    ((k ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) 1) ≫ bottom (pinned Y)) (v 1 ≫ bottom Y) (by
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      rw [((pinnedι Y).app (op ⦋0⦌)).naturality]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (hkv 1).symm).trans (Category.assoc _ _ _)))
  let b : Fin 2 → (Δ[1] ⟶ (pinned Y _⦋0⦌) _⦋0⦌) :=
    ![R ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) 0, b₁]
  have hb : ∀ i, b i ≫ ι₀ = v i ≫ bottom Y :=
    Fin.forall_fin_two.2 ⟨(hRv 0).trans (hvτ 0).symm, hb₁⟩
  have hbe : ∀ i, intervalVertex 1 ≫ b i =
      (k ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) i) ≫ bottom (pinned Y) := by
    refine Fin.forall_fin_two.2 ⟨?_, hb₁e⟩
    rw [hkb, show b 0 = R ≫ _ from rfl, reassoc_of% hR₁, side_vertexApp]
    rfl
  -- the columns, standing still at the start
  have hcol : ∀ i, ∃ y : Δ[1] ⟶ (pinned Y _⦋0⦌) _⦋1⦌,
      y ≫ ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌) = v i ∧ y ≫ bottom (pinned Y) = b i ∧
        ∀ j, intervalVertex j ≫ y = ![(intervalVertex 0 ≫ b i) ≫ still (pinned Y),
          k ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) i] j := fun i => by
    refine exists_pinned_columnPath hY (v i) (b i) (hb i) _ (Fin.forall_fin_two.2 ⟨?_, hkv i⟩)
      (Fin.forall_fin_two.2 ⟨?_, (hbe i).symm⟩)
    · change ((intervalVertex 0 ≫ b i) ≫ still (pinned Y)) ≫ _ = _
      rw [Category.assoc, Category.assoc, still_pinnedι, ← Category.assoc (b i)]
      change intervalVertex 0 ≫ (b i ≫ ι₀) ≫ still Y = _
      rw [hb]
      simpa only [v, σ, Category.assoc] using (hstart i).symm
    · change ((intervalVertex 0 ≫ b i) ≫ still (pinned Y)) ≫ _ = _
      rw [Category.assoc, still_bottom, Category.comp_id]
  choose y hy hyb hye using hcol
  obtain ⟨Γ, hΓ, hv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋2⦌) (b := op ⦋0⦌) τ
    ![R ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) 0, R ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) 1,
      b₁] fun u => by
    fin_cases u
    · exact hRv 0
    · exact hRv 1
    · exact (hb₁.trans (hvτ 1)).trans rfl
  obtain ⟨Q, hQ, hQv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋1⦌) (b := op ⦋1⦌) σ y hy
  have hΓ₁ : intervalVertex 1 ≫ Γ = θ := by
    refine pinned_hom_ext (by rw [Category.assoc, hΓ, hθ]) fun u => ?_
    rw [Category.assoc, hv]
    fin_cases u
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hR₁).trans
        ((Category.assoc _ _ _).trans (congrArg (θ ≫ ·) (side_vertexApp _ 2 0))))
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hR₁).trans
        ((Category.assoc _ _ _).trans (congrArg (θ ≫ ·) (side_vertexApp _ 2 1))))
    · exact hb₁e.trans ((hkb 1).trans rfl)
  have hQ₁ : intervalVertex 1 ≫ Q = k := by
    refine pinned_hom_ext (by rw [Category.assoc, hQ, hk]) fun u => ?_
    rw [Category.assoc, hQv]
    exact hye u 1
  refine ⟨Γ, Q, hΓ, hQ, hΓ₁, hQ₁, ?_, ?_, fun i => ?_⟩
  · refine pinned_hom_ext ?_ fun i => ?_
    · rw [Category.assoc, ← NatTrans.comp_app, (pinnedι Y).naturality, NatTrans.comp_app,
        ← Category.assoc, hΓ, hR, Category.assoc]
    · rw [Category.assoc, side_vertexApp, hv]
      fin_cases i <;> rfl
  · refine pinned_hom_ext ?_ fun i => ?_
    · rw [Category.assoc, Category.assoc, ((pinnedι Y).app (op ⦋1⦌)).naturality, ← Category.assoc,
        hQ, hσ, ← NatTrans.comp_app, (pinnedι Y).naturality, NatTrans.comp_app, ← Category.assoc,
        hΓ]
    · rw [Category.assoc, Category.assoc, row_vertexApp, ← Category.assoc, hQv, hyb,
        side_vertexApp, hv]
      fin_cases i <;> rfl
  · rw [reassoc_of% hQv, hQv, hyb]
    exact hye i 0

variable [Fibration (row Y 0)] [Fibration ((Y.map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌))]
  [SSet.KanComplex ((Y _⦋2⦌) _⦋0⦌)]

/-- Composable pairs form a Kan complex. -/
theorem kanComplex_pairs : SSet.KanComplex (pairs Y) := by
  have : Fibration (triangle Y) := Canon.fibration_pullback_fst (longSide Y) (row Y 0)
  have : SSet.KanComplex (span Y) := isFibrant_of_fibration (triangle Y)
  have : Fibration (side Y) := inferInstanceAs (Fibration (triangle Y ≫ _))
  have h : Fibration (pullback.fst (top Y) (side Y)) := Canon.fibration_pullback_fst _ _
  exact @isFibrant_of_fibration SSet.{0} _ _ _ _ _ _ (pullback.fst (top Y) (side Y)) h _

include hrows hY in
/-- **Pins of a path of pairs.** A pair in the component of the image of pinned data is joined to
them by pinned paths of both halves with one path of the middle. -/
theorem exists_pinned_pairPath (x y : Δ[0] ⟶ pairs Y)
    (h : SSet.π₀.mk (SSet.yonedaEquiv x) = SSet.π₀.mk (SSet.yonedaEquiv y))
    (θ : Fin 2 → (Δ[0] ⟶ (pinned Y _⦋2⦌) _⦋0⦌)) (k : Fin 2 → (Δ[0] ⟶ (pinned Y _⦋1⦌) _⦋1⦌))
    (hθ : ∀ j, θ j ≫ ((pinnedι Y).app (op ⦋2⦌)).app (op ⦋0⦌) = y ≫ half Y j ≫ triangle Y)
    (hk : ∀ j, k j ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌) = y ≫ half Y j ≫ square Y)
    (hglue : ∀ j, k j ≫ row (pinned Y) 0 = θ j ≫ longSide (pinned Y))
    (hmid : k 0 ≫ row (pinned Y) 1 =
      θ 1 ≫ ((pinned Y).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌))
    (hstart : ∀ (j : Fin 2) (i : Fin 2),
      x ≫ half Y j ≫ square Y ≫ vertexApp Y (op ⦋1⦌) (op ⦋1⦌) i =
        (x ≫ half Y j ≫ square Y ≫ vertexApp Y (op ⦋1⦌) (op ⦋1⦌) i ≫ bottom Y) ≫ still Y) :
    ∃ (Γ : Fin 2 → (Δ[1] ⟶ (pinned Y _⦋2⦌) _⦋0⦌)) (Q : Fin 2 → (Δ[1] ⟶ (pinned Y _⦋1⦌) _⦋1⦌)),
      (∀ j, (intervalVertex 0 ≫ Γ j) ≫ ((pinnedι Y).app (op ⦋2⦌)).app (op ⦋0⦌) =
        x ≫ half Y j ≫ triangle Y) ∧
      (∀ j, (intervalVertex 0 ≫ Q j) ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌) =
        x ≫ half Y j ≫ square Y) ∧
      (∀ j, intervalVertex 1 ≫ Γ j = θ j) ∧ (∀ j, intervalVertex 1 ≫ Q j = k j) ∧
      (∀ j, Q j ≫ row (pinned Y) 0 = Γ j ≫ longSide (pinned Y)) ∧
      Q 0 ≫ row (pinned Y) 1 =
        Γ 1 ≫ ((pinned Y).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌) ∧
      ∀ (j : Fin 2) (i : Fin 2),
        intervalVertex 0 ≫ Q j ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) i =
          (intervalVertex 0 ≫ Q j ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) i ≫
            bottom (pinned Y)) ≫ still (pinned Y) := by
  have := kanComplex_pairs (Y := Y)
  obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ h
  let γ : Δ[1] ⟶ pairs Y := SSet.yonedaEquiv.symm e.edge
  have hγ₀ : intervalVertex 0 ≫ γ = x :=
    (HigherCat.intervalVertex_zero_comp_edge e).trans (HigherCat.eq_const_yonedaEquiv x).symm
  have hγ₁ : intervalVertex 1 ≫ γ = y :=
    (HigherCat.intervalVertex_one_comp_edge e).trans (HigherCat.eq_const_yonedaEquiv y).symm
  have hs : ∀ j i, intervalVertex 0 ≫ (γ ≫ half Y j) ≫ square Y ≫
      vertexApp Y (op ⦋1⦌) (op ⦋1⦌) i = (intervalVertex 0 ≫ (γ ≫ half Y j) ≫ square Y ≫
        vertexApp Y (op ⦋1⦌) (op ⦋1⦌) i ≫ bottom Y) ≫ still Y := fun j i => by
    simpa only [Category.assoc, reassoc_of% hγ₀] using hstart j i
  have := CobordismLow.DimensionTwo.DualPart.fibration_pinnedι_app hrows (op ⦋1⦌) (op ⦋0⦌)
  obtain ⟨R₀, hR₀₁, hR₀⟩ := HigherCat.exists_path_lift_at
    (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)) 1
    (θ 0 ≫ ((pinned Y).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌))
    ((γ ≫ half Y 0) ≫ side Y) (by
      rw [Category.assoc (θ 0), ← NatTrans.comp_app, (pinnedι Y).naturality, NatTrans.comp_app,
        ← Category.assoc (θ 0), hθ]
      simp only [Category.assoc, reassoc_of% hγ₁])
  obtain ⟨Γ₀, Q₀, hΓ₀, hQ₀, hΓ₀₁, hQ₀₁, -, hg₀, hc₀⟩ := exists_pinned_spanPath hrows hY
    (γ ≫ half Y 0) (θ 0) (k 0) (by rw [hθ]; simp only [Category.assoc, reassoc_of% hγ₁])
    (by rw [hk]; simp only [Category.assoc, reassoc_of% hγ₁]) (hglue 0) R₀ hR₀ hR₀₁ (hs 0)
  obtain ⟨Γ₁, Q₁, hΓ₁, hQ₁, hΓ₁₁, hQ₁₁, hΓ₁R, hg₁, hc₁⟩ := exists_pinned_spanPath hrows hY
    (γ ≫ half Y 1) (θ 1) (k 1) (by rw [hθ]; simp only [Category.assoc, reassoc_of% hγ₁])
    (by rw [hk]; simp only [Category.assoc, reassoc_of% hγ₁]) (hglue 1) (Q₀ ≫ row (pinned Y) 1)
    (by
      rw [Category.assoc, ((pinnedι Y).app (op ⦋1⦌)).naturality, ← Category.assoc, hQ₀,
        Category.assoc, Category.assoc, Category.assoc, ← half_condition])
    (by rw [← Category.assoc, hQ₀₁, hmid]) (hs 1)
  refine ⟨![Γ₀, Γ₁], ![Q₀, Q₁], Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    Fin.forall_fin_two.2 ⟨hΓ₀₁, hΓ₁₁⟩, Fin.forall_fin_two.2 ⟨hQ₀₁, hQ₁₁⟩,
    Fin.forall_fin_two.2 ⟨hg₀, hg₁⟩, hΓ₁R.symm, Fin.forall_fin_two.2 ⟨hc₀, hc₁⟩⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hΓ₀).trans
      (by simp only [Category.assoc, reassoc_of% hγ₀]))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hΓ₁).trans
      (by simp only [Category.assoc, reassoc_of% hγ₀]))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hQ₀).trans
      (by simp only [Category.assoc, reassoc_of% hγ₀]))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hQ₁).trans
      (by simp only [Category.assoc, reassoc_of% hγ₀]))

end FusionFieldTheory.LaxSpan
