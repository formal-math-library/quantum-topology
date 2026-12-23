import Canon.Topology.Homotopy.MappingCone
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Category.TopCat.Limits.Basic


universe u

open CategoryTheory Opposite Simplicial unitInterval Limits ContinuousMap

namespace CategoryTheory.ComposableArrows
def iteratedMappingCylinder : {n : ℕ} → (F : ComposableArrows TopCat.{u} n) →
    Σ M : TopCat.{u}, (M ⟶ F.right)
  | 0, F => ⟨F.left, 𝟙 _⟩
  | n + 1, F =>
    let g : C((iteratedMappingCylinder F.δlast).1, F.right) :=
      ((iteratedMappingCylinder F.δlast).2 ≫ F.map' n (n + 1)).hom
    ⟨TopCat.of g.AttachingMappingCylinder, TopCat.ofHom (AttachingMappingCylinder.proj g)⟩
end CategoryTheory.ComposableArrows

namespace CategoryTheory.SemiSimplicialObject
variable (Γ : SemiSimplexCategoryᵒᵖ ⥤ Type u)

def OneSkeleton : Type u := Γ.obj (op ⦋0⦌ₛ)

def vertex {n : ℕ} (s : Γ.obj (op ⦋n⦌ₛ)) (i : Fin (n + 1)) : OneSkeleton Γ :=
  Γ.map (SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono (fun _ : Fin 1 ↦ i)
    fun a b h ↦ (h.ne (Subsingleton.elim (α := Fin 1) a b)).elim)).op s

instance : Quiver.{u} (OneSkeleton Γ) where
  Hom v w := {e : Γ.obj (op ⦋1⦌ₛ) // vertex Γ e 0 = v ∧ vertex Γ e 1 = w}

def oneSkeletonEdge {n : ℕ} (s : Γ.obj (op ⦋n⦌ₛ)) (i j : Fin (n + 1)) (h : i < j) :
    vertex Γ s i ⟶ vertex Γ s j :=
  let e := OrderEmbedding.ofStrictMono ![i, j]
    (Fin.strictMono_iff_lt_succ.2 fun k ↦ by fin_cases k; exact h)
  ⟨Γ.map (SemiSimplexCategory.homEquiv.symm e).op s, by
    unfold vertex
    constructor <;>
    · refine (Functor.map_comp_apply Γ _ _ s).symm.trans (congrArg (fun m ↦ Γ.map m s) ?_)
      apply Quiver.Hom.unop_inj
      ext x
      simp only [Nat.reduceAdd, Nat.succ_eq_add_one, Fin.isValue, unop_comp, Quiver.Hom.unop_op,
        SemiSimplexCategory.homEquiv_comp, Equiv.apply_symm_apply, RelEmbedding.coe_trans,
        OrderEmbedding.coe_ofStrictMono, Function.comp_apply, e]
      rfl⟩

def orderComplex (P : Type u) [Preorder P] : SemiSimplexCategoryᵒᵖ ⥤ Type u where
  obj n := Fin (n.unop.len + 1) ↪o P
  map f := TypeCat.ofHom fun c ↦ (SemiSimplexCategory.homEquiv f.unop).trans c
  map_id _ := by
    ext c x
    simp only [unop_id, SemiSimplexCategory.homEquiv_id, RelEmbedding.refl_trans,
      TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, id_apply]
  map_comp _ _ := by
    ext c x
    simp only [unop_comp, SemiSimplexCategory.homEquiv_comp, TypeCat.hom_ofHom,
      TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, RelEmbedding.coe_trans, Function.comp_apply,
      comp_apply]

def classifyingSpace (G : Type u) [Group G] : SemiSimplexCategoryᵒᵖ ⥤ Type u where
  obj n := {x : Fin (n.unop.len + 1) → G // x 0 = 1}
  map f := TypeCat.ofHom fun x ↦ ⟨fun k ↦ x.1 (SemiSimplexCategory.homEquiv f.unop k) *
    (x.1 (SemiSimplexCategory.homEquiv f.unop 0))⁻¹, mul_inv_cancel _⟩
  map_id _ := by
    ext x k
    simp only [unop_id, SemiSimplexCategory.homEquiv_id, RelEmbedding.refl_apply,
      TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, x.2, inv_one, mul_one,
      Subtype.coe_eta, id_apply]
  map_comp _ _ := by
    ext x k
    simp only [unop_comp, SemiSimplexCategory.homEquiv_comp, RelEmbedding.coe_trans,
      Function.comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk,
      comp_apply, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
end CategoryTheory.SemiSimplicialObject

open CategoryTheory.SemiSimplicialObject

def Set.nerve {ι : Type*} {X : Type*} (U : ι → Set X) : PreAbstractSimplicialComplex ι where
  faces := {S | S.Nonempty ∧ (⋂ i ∈ S, U i).Nonempty}
  isRelLowerSet_faces := fun _ hS ↦ ⟨hS.1, fun _ hTS hT ↦ ⟨hT, hS.2.mono fun _ hx ↦
    Set.mem_iInter₂.2 fun i hi ↦ Set.mem_iInter₂.1 hx i (hTS hi)⟩⟩

namespace TopCat
structure ComplexOfSpaces (Γ : SemiSimplexCategoryᵒᵖ ⥤ Type u) extends
    Prefunctor (OneSkeleton Γ) TopCat.{u} where
  map_comp_map : ∀ s : Γ.obj (op ⦋2⦌ₛ), map (oneSkeletonEdge Γ s 0 1 (by decide)) ≫
    map (oneSkeletonEdge Γ s 1 2 (by decide)) = map (oneSkeletonEdge Γ s 0 2 (by decide))

structure ComplexOfSpaces.Hom {Γ : SemiSimplexCategoryᵒᵖ ⥤ Type u}
    (X Y : ComplexOfSpaces Γ) where
  app : ∀ v, X.obj v ⟶ Y.obj v
  naturality : ∀ {v w : OneSkeleton Γ} (e : v ⟶ w), X.map e ≫ app w = app v ≫ Y.map e

def ComplexOfSpaces.ofMulAction (G X : Type u) [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] : ComplexOfSpaces (classifyingSpace G) where
  obj _ := TopCat.of X
  map e := TopCat.ofHom ⟨(e.1.1 1 • ·), ContinuousConstSMul.continuous_const_smul _⟩
  map_comp_map s := by
    ext p
    change (s.1 2 * (s.1 1)⁻¹) • (s.1 1 * (s.1 0)⁻¹) • p = (s.1 2 * (s.1 0)⁻¹) • p
    rw [smul_smul, mul_assoc, inv_mul_cancel_left]

def ComplexOfSpaces.ofCover {ι X : Type u} [TopologicalSpace X] (U : ι → Set X) :
    ComplexOfSpaces (orderComplex (↥(Set.nerve U))ᵒᵈ) where
  obj v := TopCat.of ↥(⋂ i ∈ (OrderDual.ofDual ((show Fin 1 ↪o _ from v) 0)).1, U i)
  map e := TopCat.ofHom ⟨Set.inclusion (by
    obtain ⟨c, rfl, rfl⟩ := e
    exact fun x hx ↦ Set.mem_iInter₂.2 fun i hi ↦
      Set.mem_iInter₂.1 hx i (c.monotone (by decide : (0 : Fin 2) ≤ 1) hi)),
    continuous_inclusion _⟩
  map_comp_map _ := rfl

variable {V : Type u} [Quiver.{u} V]

inductive DiagramRealization.Rel (X : V ⥤q TopCat.{u}) :
    (Σ v, X.obj v) ⊕ (Σ e : Σ v w : V, v ⟶ w, X.obj e.1 × I) →
      (Σ v, X.obj v) ⊕ (Σ e : Σ v w : V, v ⟶ w, X.obj e.1 × I) → Prop
  | source {v w : V} (e : v ⟶ w) (x : X.obj v) : Rel X (.inr ⟨⟨v, w, e⟩, x, 0⟩) (.inl ⟨v, x⟩)
  | target {v w : V} (e : v ⟶ w) (x : X.obj v) :
      Rel X (.inr ⟨⟨v, w, e⟩, x, 1⟩) (.inl ⟨w, X.map e x⟩)

def DiagramRealization (X : V ⥤q TopCat.{u}) : Type u := Quot (DiagramRealization.Rel X)

instance (X : V ⥤q TopCat.{u}) : TopologicalSpace (DiagramRealization X) :=
  inferInstanceAs (TopologicalSpace (Quot (DiagramRealization.Rel X)))

noncomputable def DiagramRealization.toColimit (X : V ⥤q TopCat.{u}) :
    C(DiagramRealization X, ↑(colimit (Paths.lift X))) where
  toFun := Quot.lift (Sum.elim (fun p ↦ colimit.ι (Paths.lift X) p.1 p.2)
      fun p ↦ colimit.ι (Paths.lift X) p.1.2.1 (X.map p.1.2.2 p.2.1)) (by
    rintro _ _ (⟨e, x⟩ | ⟨e, x⟩)
    · have h := ConcreteCategory.congr_hom (colimit.w (Paths.lift X) e.toPath) x
      rw [Paths.lift_toPath] at h
      exact h
    · rfl)
  continuous_toFun := continuous_quot_lift _ (Continuous.sumElim
    (continuous_sigma fun v ↦ (colimit.ι (Paths.lift X) v).hom.continuous)
    (continuous_sigma fun e ↦ (colimit.ι (Paths.lift X) e.2.1).hom.continuous.comp
      ((X.map e.2.2).hom.continuous.comp continuous_fst)))
end TopCat
