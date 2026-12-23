/-
Colimit cocones along cylinders of chains over a vertex.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.DiscCylinder

/-!
# Cylinders of diagrams continued by a vertex

Let `M` be a cylinder on the chains of an ordered set `T`, continued by a vertex `y` of a
simplicial set `X`, whose vertices before the last have a property `P`.  A section which inverts
the edges of the cylinder at the elements of `T` and whose cocone on the slice over `y` is a
colimit cocone has a colimit cocone along the chains of the first end as soon as those of the
second end are cofinal in the slice.  Such a cylinder comes from a natural transformation between
two diagrams in a category with a map of its nerve to `X`, for instance the category of finite
families of manifolds and the map of its nerve to `MfldOp n`.

See more: Lurie, *Higher algebra*, the proof of Theorem 5.5.2.5.

## Main definitions and results

* `HomologyTheories.isColimitCylinder_of_isCofinal`
* `HomologyTheories.isColimitCylinder_of_topCylinder`
* `HomologyTheories.transformationNerve`
* `HomologyTheories.isColimitCylinder_of_transformation`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite
open Canon.RelativeExtension (PartialSection sliceCocone sliceCylinder vertexValue vertexObj
  baseChain slice)
open FactorizationHomology.Mfld2Op (endToCylinder topToCylinder)

noncomputable section

namespace HomologyTheories

section Cylinder

variable {I : Type} [SmallCategory I] {X : SSet.{u + 1}}
  (p : X ⟶ SSet.uliftFunctor.{u + 1, 0}.obj (nerve I)) {F : I ⥤ SSet.{u + 1}}

/-- The cylinder of a slice at a simplex of `Δ[1]` with all vertices `0` has the simplex itself
as its underlying simplex. -/
theorem exists_sliceCylinder_eq_mk_of_zero {P : X _⦋0⦌ → Prop} {x : X _⦋0⦌} {c : I}
    (h : vertexObj p x ⟶ c) {m : SimplexCategoryᵒᵖ} (σ : (slice P x : SSet.{u + 1}).obj m)
    (a : (Δ[1] : SSet.{u + 1}).obj m) (ha : ∀ i, (SSet.stdSimplex.objEquiv a).toOrderHom i = 0) :
    ∃ k, (sliceCylinder p h).app m (σ, a) =
      Canon.RelativeExtension.mk p ((SSet.overVertex.forget x).app m σ.1) k := by
  have hc : SSet.overVertex.collapseMap m.unop (SSet.stdSimplex.objEquiv a) =
      SSet.overVertex.initialFace m.unop :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => if_pos (ha i)))
  show ∃ k, (Canon.RelativeExtension.over p c : SSet.{u + 1}).map
    (SSet.overVertex.collapseMap m.unop (SSet.stdSimplex.objEquiv a)).op _ = _
  rw [hc]
  exact ⟨_, Canon.RelativeExtension.map_mk _ _ _⟩

variable {P : X _⦋0⦌ → Prop} (Φ : PartialSection p F fun {_} _ ↦ True) {y : X _⦋0⦌} {c : I}
  [SSet.Quasicategory (F.obj c)] (h : vertexObj p y ⟶ c)
  (hcol : SSet.IsColimitCylinder (sliceCocone p (P := P) Φ y h) (vertexValue p Φ y h))

include hcol in
/-- Along a map with the same simplices as a cofinal map to a slice, a colimit cocone on the
slice restricts to a colimit cocone. -/
theorem isColimitCylinder_of_isCofinal {K : SSet.{u + 1}} {ρ τ : K ⟶ (slice P y : SSet.{u + 1})}
    (hρ : SSet.IsCofinal ρ)
    (hτ : ∀ (m : SimplexCategoryᵒᵖ) (t : K.obj m), (τ.app m t).1.1 = (ρ.app m t).1.1) :
    SSet.IsColimitCylinder (τ ▷ Δ[1] ≫ sliceCocone p Φ y h) (vertexValue p Φ y h) := by
  obtain rfl : τ = ρ := SSet.overVertex.slice_hom_ext hτ
  exact (hρ.isColimitCylinder_precomp_iff
    (Canon.RelativeExtension.ι₁_comp_sliceCocone Φ _ h)).2 hcol

variable {T : Type (u + 1)} [Preorder T] (M : nerve (Fin 2 × WithTop T) ⟶ X)
  (hy : M.app (op ⦋0⦌) (ComposableArrows.mk₀ (1, ⊤)) = y)
  (hM : ∀ (v : Fin 2) (t : T), P (M.app (op ⦋0⦌) (ComposableArrows.mk₀ (v, (t : WithTop T)))))

include hcol hy hM in
/-- A cylinder of chains continued by a vertex, whose edges at the elements are inverted by the
section and whose second end is cofinal in the slice over the vertex, gives a colimit cocone
along its first end continued by the vertex. -/
theorem isColimitCylinder_of_topCylinder
    (hinv : ∀ (t : T) (e : X _⦋1⦌) (d : ComposableArrows (Fin 2 × WithTop T) 1),
      d.obj 0 = (0, (t : WithTop T)) → d.obj 1 = (1, (t : WithTop T)) →
      M.app (op ⦋1⦌) d = e → ∀ k : (baseChain p e).obj (Fin.last 1) ⟶ c,
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c
          (Canon.RelativeExtension.mk p (m := op ⦋1⦌) e k) trivial)))
    {ρ : nerve T ⟶ (slice P y : SSet.{u + 1})} (hρ : SSet.IsCofinal ρ)
    (hρM : ∀ (m : SimplexCategoryᵒᵖ) (t : (nerve T).obj m), (ρ.app m t).1.1 =
      M.app (op ⦋m.unop.len + 1⦌) (SSet.topChain t ⋙ endToCylinder 1))
    (τ : nerve T ⟶ (slice P y : SSet.{u + 1}))
    (hτ : ∀ (m : SimplexCategoryᵒᵖ) (t : (nerve T).obj m), (τ.app m t).1.1 =
      M.app (op ⦋m.unop.len + 1⦌) (SSet.topChain t ⋙ topToCylinder)) :
    SSet.IsColimitCylinder (τ ▷ Δ[1] ≫ sliceCocone p Φ y h) (vertexValue p Φ y h) := by
  let H : nerve T ⊗ Δ[1] ⟶ (slice P y : SSet.{u + 1}) :=
    SSet.overVertex.ofTopCylinderSlice M hy hM
  have hH₀' : ∀ (m : SimplexCategoryᵒᵖ) (t : (nerve T).obj m),
      ((SSet.ι₀ ≫ H).app m t).1.1 = (τ.app m t).1.1 := fun m t =>
    (SSet.overVertex.ι₀_comp_ofTopCylinderSlice_app M hy hM
      (f := topToCylinder) (fun _ => rfl) rfl t).trans (hτ m t).symm
  have hH₀ : SSet.ι₀ ≫ H = τ := SSet.overVertex.slice_hom_ext hH₀'
  have hH₁ : ∀ (m : SimplexCategoryᵒᵖ) (t : (nerve T).obj m),
      ((SSet.ι₁ ≫ H).app m t).1.1 = (ρ.app m t).1.1 := fun m t =>
    (SSet.overVertex.ι₁_comp_ofTopCylinderSlice_app M hy hM
      (f := endToCylinder 1) (fun _ => rfl) rfl t).trans (hρM m t).symm
  have h₁ := isColimitCylinder_of_isCofinal p Φ h hcol hρ hH₁
  rw [← hH₀]
  refine (SSet.isColimitCylinder_ends_iff H (sliceCocone p Φ y h)
    (Canon.RelativeExtension.ι₁_comp_sliceCocone Φ _ h) fun t => ?_).2 h₁
  let σ := H.app (op ⦋1⦌) ((nerve T).σ 0 t, SSet.stdSimplex.objMk₁ 1)
  obtain ⟨k, hk⟩ := exists_sliceCylinder_eq_mk_of_zero p h σ
    ((Δ[1] : SSet.{u + 1}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 0)) fun _ => rfl
  obtain ⟨d, hd, hd₀, hd₁⟩ : ∃ d : ComposableArrows (Fin 2 × WithTop T) 1,
      M.app (op ⦋1⦌) d = (SSet.overVertex.forget y).app (op ⦋1⦌) σ.1 ∧
        d.obj 0 = (0, (t.obj 0 : WithTop T)) ∧ d.obj 1 = (1, (t.obj 0 : WithTop T)) :=
    ⟨_, NatTrans.naturality_apply M _ _, SSet.topCylinderChain_obj_castSucc _ 0,
      SSet.topCylinderChain_obj_castSucc _ 1⟩
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
    (hinv (t.obj 0) _ d hd₀ hd₁ hd k)
  exact (Φ.val_congr hk trivial trivial).symm

end Cylinder

section Transformation

variable {D : Type (u + 1)} [Category.{u} D] {X : SSet.{u + 1}} (N : nerve D ⟶ X)
  {T : Type (u + 1)} [Preorder T] {G₀ G₁ : WithTop T ⥤ D} (η : G₀ ⟶ G₁)

/-- The cylinder of chains of a natural transformation of diagrams in a category, in a
simplicial set with a map from the nerve of the category. -/
def transformationNerve : nerve (Fin 2 × WithTop T) ⟶ X :=
  { app := fun _ ↦ ↾fun d ↦ d ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ η)
    naturality := fun _ _ _ ↦ rfl } ≫ N

/-- The vertices of the cylinder of a transformation are the values of its two diagrams. -/
theorem transformationNerve_app_mk₀ (v : Fin 2) (a : WithTop T) :
    (transformationNerve N η).app (op ⦋0⦌) (ComposableArrows.mk₀ (v, a)) =
      N.app (op ⦋0⦌) (ComposableArrows.mk₀ ((![G₀, G₁] v).obj a)) :=
  congrArg (N.app (op ⦋0⦌)) (ComposableArrows.ext₀ (by fin_cases v <;> rfl))

/-- The chains at the first end of the cylinder are those of the first diagram. -/
theorem transformationNerve_app_end_zero {m : ℕ} (d : ComposableArrows (WithTop T) m) :
    (transformationNerve N η).app (op ⦋m⦌) (d ⋙ endToCylinder 0) =
      N.app (op ⦋m⦌) (d ⋙ G₀) := by
  have h : endToCylinder 0 ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ η) = G₀ :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun a b f =>
      (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg (N.app (op ⦋m⦌)) ((Functor.assoc _ _ _).trans (congrArg (d ⋙ ·) h))

/-- The chains at the second end of the cylinder are those of the second diagram. -/
theorem transformationNerve_app_end_one {m : ℕ} (d : ComposableArrows (WithTop T) m) :
    (transformationNerve N η).app (op ⦋m⦌) (d ⋙ endToCylinder 1) =
      N.app (op ⦋m⦌) (d ⋙ G₁) := by
  have h : endToCylinder 1 ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ η) = G₁ :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun a b f =>
      (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg (N.app (op ⦋m⦌)) ((Functor.assoc _ _ _).trans (congrArg (d ⋙ ·) h))

/-- The edge of the cylinder at an element is the component of the transformation. -/
theorem transformationNerve_app_mk₁ {a : WithTop T}
    {d : ComposableArrows (Fin 2 × WithTop T) 1} (h₀ : d.obj 0 = (0, a))
    (h₁ : d.obj 1 = (1, a)) :
    (transformationNerve N η).app (op ⦋1⦌) d =
      N.app (op ⦋1⦌) (ComposableArrows.mk₁ (η.app a)) := by
  obtain rfl : d = ComposableArrows.mk₁ (X₀ := ((0 : Fin 2), a)) (X₁ := ((1 : Fin 2), a))
      (homOfLE (Fin.zero_le _), 𝟙 a) :=
    SSet.cylinderChain_ext fun i => by fin_cases i <;> assumption
  refine congrArg (N.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (η.app a ≫ ·) (G₁.map_id a)).trans (Category.comp_id _)

variable {I : Type} [SmallCategory I] (p : X ⟶ SSet.uliftFunctor.{u + 1, 0}.obj (nerve I))
  {F : I ⥤ SSet.{u + 1}} {P : X _⦋0⦌ → Prop} (Φ : PartialSection p F fun {_} _ ↦ True)
  {y : X _⦋0⦌} {c : I} [SSet.Quasicategory (F.obj c)] (h : vertexObj p y ⟶ c)
  (hcol : SSet.IsColimitCylinder (sliceCocone p (P := P) Φ y h) (vertexValue p Φ y h))

include hcol in
/-- A natural transformation of diagrams with property `P`, continued by a vertex, whose
components are inverted by the section and whose target is cofinal in the slice over the vertex,
gives a colimit cocone along its source continued by the vertex. -/
theorem isColimitCylinder_of_transformation
    (hy : N.app (op ⦋0⦌) (ComposableArrows.mk₀ (G₁.obj ⊤)) = y)
    (hG₀ : ∀ t : T, P (N.app (op ⦋0⦌) (ComposableArrows.mk₀ (G₀.obj (t : WithTop T)))))
    (hG₁ : ∀ t : T, P (N.app (op ⦋0⦌) (ComposableArrows.mk₀ (G₁.obj (t : WithTop T)))))
    (hη : ∀ (t : T) (e : X _⦋1⦌),
      N.app (op ⦋1⦌) (ComposableArrows.mk₁ (η.app (t : WithTop T))) = e →
      ∀ k : (baseChain p e).obj (Fin.last 1) ⟶ c,
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c
          (Canon.RelativeExtension.mk p (m := op ⦋1⦌) e k) trivial)))
    {ρ : nerve T ⟶ (slice P y : SSet.{u + 1})} (hρ : SSet.IsCofinal ρ)
    (hρN : ∀ (m : SimplexCategoryᵒᵖ) (t : (nerve T).obj m), (ρ.app m t).1.1 =
      N.app (op ⦋m.unop.len + 1⦌) (SSet.topChain t ⋙ G₁))
    (τ : nerve T ⟶ (slice P y : SSet.{u + 1}))
    (hτ : ∀ (m : SimplexCategoryᵒᵖ) (t : (nerve T).obj m), (τ.app m t).1.1 =
      (transformationNerve N η).app (op ⦋m.unop.len + 1⦌) (SSet.topChain t ⋙ topToCylinder)) :
    SSet.IsColimitCylinder (τ ▷ Δ[1] ≫ sliceCocone p Φ y h) (vertexValue p Φ y h) := by
  refine isColimitCylinder_of_topCylinder p Φ h hcol (transformationNerve N η) ?_ ?_
    (fun t e d h₀ h₁ he => hη t e ((transformationNerve_app_mk₁ N η h₀ h₁).symm.trans he))
    hρ (fun m t => (hρN m t).trans (transformationNerve_app_end_one N η _).symm) τ hτ
  · exact (transformationNerve_app_mk₀ N η 1 ⊤).trans hy
  · intro v t
    rw [transformationNerve_app_mk₀]
    fin_cases v
    · exact hG₀ t
    · exact hG₁ t

end Transformation

end HomologyTheories
