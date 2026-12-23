import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.SimplexGlue

/-!
# Strict adjunctions give adjunction cells

An adjoint pair of the library `Canon.MultiSimplicialSpace`, written with simplices having the
required faces exactly, is presented in the bisimplicial space of its first two directions by a
4-simplex `ω` with spine `g, f, g, f`: it is glued from the two 3-simplices of the adjunction,
its two outer triangles are the same, and the unit, the counit and their whiskerings are the
cells of the adjunction themselves.

## Main definitions and results

* `HigherCat.Bridge.firstTwo X`: the bisimplicial space of the first two directions.
* `HigherCat.Bridge.firstTwoIso X`: it is the bisimplicial space of 1- and 2-morphisms.
* `HigherCat.Bridge.exists_isAdjunctionCell`: a strict adjoint pair is presented by a
  4-simplex.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open Canon.MultiSimplicialSpace (Hom homι face degeneracy degenerate subsimplex horizontalFace
  identityCell identity)

namespace HigherCat.Bridge

variable {N : ℕ}

/-- Two simplices put in front of the multi-index zero. -/
def firstTwoIndex (N : ℕ) : SimplexCategory × SimplexCategory ⥤ (Fin (N + 2) → SimplexCategory) :=
  Functor.prod' (CategoryTheory.Prod.fst _ _)
      (CategoryTheory.Prod.snd _ _ ⋙ Prod.sectL SimplexCategory (Canon.MultiSimplex.zero N) ⋙
        Canon.MultiSimplex.cons N) ⋙
    Canon.MultiSimplex.cons (N + 1)

/-- The bisimplicial space of the first two directions, the other indices being zero. -/
def firstTwo (X : NUpleSimplicialSpace.{0} (N + 2)) :
    SimplicialObject (SimplicialObject SSet.{0}) :=
  Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ (firstTwoIndex N).op ⋙ X)

/-- The multi-index of two simplices followed by zeros, written in the two ways. -/
def firstTwoIndexIso (N : ℕ) : firstTwoIndex N ≅ cellIndexFunctor 1 (N + 2) :=
  NatIso.ofComponents
    (fun p => CategoryTheory.Pi.isoMk (X := (firstTwoIndex N).obj p)
      (Y := (cellIndexFunctor 1 (N + 2)).obj p) fun i => eqToIso (by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> rfl))
    fun {p q} f => by
      funext i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · change f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1
        simp
      · change f.2 ≫ 𝟙 _ = 𝟙 _ ≫ f.2
        simp
      · exact Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _

/-- The bisimplicial space of the first two directions is that of 1- and 2-morphisms. -/
def firstTwoIso (X : NUpleSimplicialSpace.{0} (N + 2)) : firstTwo X ≅ X.cells 1 :=
  Functor.curry.mapIso (Functor.isoWhiskerLeft _
    (Functor.isoWhiskerRight (NatIso.op (firstTwoIndexIso N)).symm X))

variable {X : Canon.MultiSimplicialSpace.{0} (N + 2)}

/-- The operators of the first direction in the two descriptions of the first two. -/
theorem firstTwo_map {a b : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌) (c : SimplexCategory) :
    ((firstTwo X).map θ.op).app (op c) = (X.slice.map θ.op).app
      (op ((Canon.MultiSimplex.cons N).obj (c, Canon.MultiSimplex.zero N))) := by
  refine congrArg (fun r => X.map (Quiver.Hom.op r)) ?_
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · exact Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _

/-- A simplex of the first direction as a simplex of the bisimplicial space of the first two. -/
def cellVertex {a : ℕ} (s : X.Simplices a) : (((firstTwo X) _⦋a⦌) _⦋0⦌) _⦋0⦌ :=
  degenerate s ((Canon.MultiSimplex.cons N).obj (⦋0⦌, Canon.MultiSimplex.zero N))

/-- Operators of the first direction commute with `cellVertex`. -/
theorem map_cellVertex {a b : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌) (s : X.Simplices a) :
    (((firstTwo X).map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) (cellVertex s) =
      cellVertex (subsimplex θ s) := by
  rw [firstTwo_map]
  exact Canon.MultiSimplicialSpace.map_degenerate (X.slice.map θ.op) s _

/-- The identity cell of a morphism is the degenerate 2-morphism on it. -/
theorem identityCell_eq_σ {x y : X.Object} (f : (Hom x y).Object) :
    identityCell f = (((firstTwo X) _⦋1⦌).σ 0).app (op ⦋0⦌) (cellVertex f.1) :=
  (Canon.MultiSimplicialSpace.map_degenerate_self (X := X.slice.obj (op ⦋1⦌)) f.1 _).symm

section Composite

variable {Z : SimplicialObject SSet.{0}}

/-- An arrow given by an edge, preceded by the identity of its source, is itself. -/
theorem isComposite_id_ofEdge (e : (Z _⦋1⦌) _⦋0⦌) {x : (Z _⦋0⦌) _⦋0⦌}
    (hx : edgeSource Z e = x) :
    HoArrow.IsComposite (HoArrow.id x) (HoArrow.ofEdge e) (HoArrow.ofEdge e) := by
  subst hx
  have key : ∀ (j : Fin 3) (θ : ⦋1⦌ ⟶ ⦋1⦌),
      SimplexCategory.δ j ≫ SimplexCategory.σ 0 = θ →
      (Z.δ j).app (op ⦋0⦌) ((Z.σ 0).app (op ⦋0⦌) e) = (Z.map θ.op).app (op ⦋0⦌) e := by
    rintro j θ rfl
    rw [SimplicialObject.δ, SimplicialObject.σ, op_comp, Z.map_comp]
    rfl
  have hid : ∀ z : (Z _⦋1⦌) _⦋0⦌, (Z.map (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).op).app (op ⦋0⦌) z = z := fun z => by
    rw [op_id, Z.map_id]
    rfl
  have h := HoArrow.isComposite_of_triangle ((Z.σ 0).app (op ⦋0⦌) e)
  rw [key 0 (𝟙 _) (by decide), key 1 (𝟙 _) (by decide),
    key 2 (SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (by decide), hid] at h
  rw [HoArrow.id_eq_ofEdge]
  have e' : (Z.map (SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) e =
      (Z.σ 0).app (op ⦋0⦌) (edgeSource Z e) := by
    rw [op_comp, Z.map_comp]
    rfl
  rwa [e'] at h

/-- The source of the arrow of an edge is its first face. -/
theorem src_ofEdge_eq_δ (e : (Z _⦋1⦌) _⦋0⦌) :
    (HoArrow.ofEdge e).src = (Z.δ 1).app (op ⦋0⦌) e := by
  rw [SimplicialObject.δ, SimplexCategory.δ_one_eq_const]
  rfl

/-- The target of the arrow of an edge is its zeroth face. -/
theorem tgt_ofEdge_eq_δ (e : (Z _⦋1⦌) _⦋0⦌) :
    (HoArrow.ofEdge e).tgt = (Z.δ 0).app (op ⦋0⦌) e := by
  rw [SimplicialObject.δ, SimplexCategory.δ_zero_eq_const]
  rfl

end Composite

/-- A simplex of a space of morphisms between `a` and `a` has both end points constant at `a`. -/
theorem ends_homι {M : ℕ} {W : Canon.MultiSimplicialSpace.{0} (M + 1)} (a : W.Object)
    (k : Canon.MultiSimplex M) :
    (homι a a).app (op k) ≫ (W.slice.map (SimplexCategory.δ 1).op).app (op k) =
        SSet.const (Canon.MultiSimplicialSpace.objectSimplex a k) ∧
      (homι a a).app (op k) ≫ (W.slice.map (SimplexCategory.δ 0).op).app (op k) =
        SSet.const (Canon.MultiSimplicialSpace.objectSimplex a k) := by
  constructor <;> refine SSet.hom_ext fun l => ?_ <;> ext σ
  · obtain ⟨θ, hθ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 σ.2.1
    refine hθ.symm.trans ?_
    exact congrArg (fun g : l.unop ⟶ ⦋0⦌ => ((W.slice.obj _).obj _).map g.op _)
      (Subsingleton.elim _ _)
  · obtain ⟨θ, hθ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 σ.2.2
    refine hθ.symm.trans ?_
    exact congrArg (fun g : l.unop ⟶ ⦋0⦌ => ((W.slice.obj _).obj _).map g.op _)
      (Subsingleton.elim _ _)

/-- Cells composing to an identity in the sense of a strict adjunction compose to the identity
arrow in the homotopy category of 1- and 2-morphisms. -/
theorem isComposite_of_composesToIdentity {x y : X.Object} {f : (Hom x y).Object}
    {U V : Canon.MultiSimplicialSpace.Simplices (X.slice.obj (op ⦋1⦌)) 1}
    (h : Canon.MultiSimplicialSpace.ComposesToIdentity f U V) :
    HoArrow.IsComposite (X := (firstTwo X) _⦋1⦌) (HoArrow.ofEdge U) (HoArrow.ofEdge V)
      (HoArrow.id (cellVertex f.1)) := by
  obtain ⟨P, w, h₂, h₀, h₁, hw⟩ := h
  have ht := HoArrow.isComposite_of_triangle (X := (firstTwo X) _⦋1⦌) P
  let Z : SimplicialObject SSet.{0} := (firstTwo X) _⦋1⦌
  let ι : (Hom f f).obj (op (Canon.MultiSimplex.zero N)) ⟶ Z _⦋1⦌ :=
    (homι f f).app (op (Canon.MultiSimplex.zero N)) ≫
      (homι x y).app (op ((Canon.MultiSimplex.cons N).obj (⦋1⦌, Canon.MultiSimplex.zero N)))
  have hends : ∀ i : Fin 2, ι ≫ Z.map (SimplexCategory.δ i).op =
      SSet.const (cellVertex f.1) := by
    intro i
    have e : (homι f f).app (op (Canon.MultiSimplex.zero N)) ≫
        (((Hom x y).slice.map (SimplexCategory.δ i).op).app (op (Canon.MultiSimplex.zero N))) =
        SSet.const (Canon.MultiSimplicialSpace.objectSimplex f (Canon.MultiSimplex.zero N)) := by
      fin_cases i
      · exact (ends_homι f _).2
      · exact (ends_homι f _).1
    refine ((Category.assoc _ _ _).trans ((congrArg ((homι f f).app _ ≫ ·)
      ((homι x y).naturality _).symm).trans (Category.assoc _ _ _).symm)).trans ?_
    refine (congrArg (· ≫ _) e).trans ((SSet.const_comp _ _).trans (congrArg SSet.const ?_))
    exact Canon.MultiSimplicialSpace.map_degenerate (homι x y) f _
  have comm : ι ≫ lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫
          lift (SSet.const (cellVertex f.1)) (SSet.const (cellVertex f.1)) := by
    rw [comp_lift, comp_lift, ← SimplexCategory.δ_one_eq_const, ← SimplexCategory.δ_zero_eq_const,
      hends, hends, SSet.comp_const]
  let ψ : (Hom f f).obj (op (Canon.MultiSimplex.zero N)) ⟶
      mapSpace Z (cellVertex f.1) (cellVertex f.1) := hoPullback.lift comm
  have key : ∀ z : (Hom f f).Object, ∀ hx hy, ψ.app (op ⦋0⦌) z =
      mapSpace.point Z (ι.app (op ⦋0⦌) z) hx hy := by
    intro z hx hy
    unfold mapSpace.point
    refine (congrArg (ψ.app (op ⦋0⦌)) (SSet.yonedaEquiv_const z).symm).trans
      ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_))
    exact (hoPullback.comp_lift comm _).trans (hoPullback.lift_congr _
      (SSet.const_comp _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  have src : ∀ z : (Hom f f).Object, edgeSource Z (ι.app (op ⦋0⦌) z) = cellVertex f.1 := fun z => by
    rw [edgeSource, ← SimplexCategory.δ_one_eq_const]
    exact (congrArg (fun φ : (Hom f f).obj (op (Canon.MultiSimplex.zero N)) ⟶ Z _⦋0⦌ =>
      φ.app (op ⦋0⦌) z) (hends 1)).trans (const_app_vertex _ _)
  have tgt : ∀ z : (Hom f f).Object, edgeTarget Z (ι.app (op ⦋0⦌) z) = cellVertex f.1 := fun z => by
    rw [edgeTarget, ← SimplexCategory.δ_zero_eq_const]
    exact (congrArg (fun φ : (Hom f f).obj (op (Canon.MultiSimplex.zero N)) ⟶ Z _⦋0⦌ =>
      φ.app (op ⦋0⦌) z) (hends 0)).trans (const_app_vertex _ _)
  have hclass : ∀ z : (Hom f f).Object,
      (⟨cellVertex f.1, cellVertex f.1, SSet.mapπ₀ ψ (SSet.π₀.mk z)⟩ : HoArrow Z) =
        HoArrow.ofEdge (ι.app (op ⦋0⦌) z) := fun z => by
    refine Eq.trans ?_ (HoArrow.mk_point_eq_ofEdge _ (src z) (tgt z))
    exact congrArg (fun c : SSet.π₀ (mapSpace Z (cellVertex f.1) (cellVertex f.1)) =>
      (⟨_, _, c⟩ : HoArrow Z)) ((SSet.mapπ₀_mk ψ z).trans (congrArg SSet.π₀.mk
        (key z (src z) (tgt z))))
  have hid : (HoArrow.id (cellVertex f.1) : HoArrow Z) =
      HoArrow.ofEdge (ι.app (op ⦋0⦌) (identity f)) := by
    rw [HoArrow.id_eq_ofEdge]
    exact congrArg HoArrow.ofEdge ((identityCell_eq_σ f).symm.trans
      (Canon.MultiSimplicialSpace.map_degenerate (homι x y) f _).symm)
  have e₁ : HoArrow.ofEdge ((Z.δ 1).app (op ⦋0⦌) P) = HoArrow.id (cellVertex f.1) := by
    refine (congrArg HoArrow.ofEdge (h₁ : (Z.δ 1).app (op ⦋0⦌) P = ι.app (op ⦋0⦌) w)).trans ?_
    refine (hclass w).symm.trans (Eq.trans ?_ ((hclass (identity f)).trans hid.symm))
    exact congrArg (fun c : SSet.π₀ ((Hom f f).obj (op (Canon.MultiSimplex.zero N))) =>
      (⟨cellVertex f.1, cellVertex f.1, SSet.mapπ₀ ψ c⟩ : HoArrow Z)) hw
  rw [← e₁, ← h₂, ← h₀]
  exact ht

section Pair

variable (hX : Canon.IsInjectivelyFibrant X)
  (hS : ∀ l, (Canon.MultiSimplicialSpace.direction X 0 l).IsSegalSpace)

include hX hS

/-- A strict adjoint pair is presented, on the nose, by a 4-simplex. -/
theorem exists_isAdjunctionCell {x y : X.Object} {f : (Hom x y).Object} {g : (Hom y x).Object}
    (h : Canon.MultiSimplicialSpace.IsAdjointPair f g) :
    ∃ ω, AdmitsAdjoints.IsAdjunctionCell (firstTwo X) ω ∧
      edgeOf (firstTwo X) ω 1 2 = cellVertex f.1 ∧ edgeOf (firstTwo X) ω 2 3 = cellVertex g.1 := by
  obtain ⟨b, a, β, α, u, v, hβ, hα, ⟨T, W₁, V₁, hT₃, hT₀, hW₁, hV₁, hf⟩,
    ⟨T', W₂, V₂, hT₃', hT₀', hW₂, hV₂, hg⟩⟩ := h
  obtain ⟨Q, hQ₁, hQ₂⟩ := Canon.MultiSimplicialSpace.exists_glue hX hS 1 2 1 T' T
    ((congrArg (subsimplex · T') (show Canon.MultiSimplicialSpace.frontOverlap 1 2 =
        SimplexCategory.δ (0 : Fin 4) by decide)).trans (hT₀'.trans (hT₃.symm.trans
      (congrArg (subsimplex · T) (show SimplexCategory.δ (3 : Fin 4) =
        Canon.MultiSimplicialSpace.backOverlap 2 1 by decide)))))
  let Y := firstTwo X
  let ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌ := cellVertex Q
  have part : ∀ {k m : ℕ} (θ : ⦋k⦌ ⟶ ⦋4⦌) (ψ : ⦋k⦌ ⟶ ⦋m⦌) (ρ : ⦋m⦌ ⟶ ⦋4⦌), ψ ≫ ρ = θ →
      ((Y.map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) ω = cellVertex (subsimplex ψ (subsimplex ρ Q)) :=
    fun θ ψ ρ e => by
      rw [map_cellVertex, Canon.MultiSimplicialSpace.subsimplex_subsimplex, e]
  have front : ∀ {k : ℕ} (θ : ⦋k⦌ ⟶ ⦋4⦌) (ψ : ⦋k⦌ ⟶ ⦋3⦌),
      ψ ≫ Canon.MultiSimplicialSpace.frontPart 1 2 1 = θ →
      ((Y.map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) ω = cellVertex (subsimplex ψ T') :=
    fun θ ψ e => (part θ ψ _ e).trans (congrArg (fun t => cellVertex (subsimplex ψ t)) hQ₁)
  have back : ∀ {k : ℕ} (θ : ⦋k⦌ ⟶ ⦋4⦌) (ψ : ⦋k⦌ ⟶ ⦋3⦌),
      ψ ≫ Canon.MultiSimplicialSpace.backPart 1 2 1 = θ →
      ((Y.map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) ω = cellVertex (subsimplex ψ T) :=
    fun θ ψ e => (part θ ψ _ e).trans (congrArg (fun t => cellVertex (subsimplex ψ t)) hQ₂)
  -- the edges of the spine
  have two : ∀ {k : ℕ} (ψ : ⦋k⦌ ⟶ ⦋2⦌) (i : Fin 4) (t : X.Simplices 3),
      subsimplex (ψ ≫ SimplexCategory.δ i) t = subsimplex ψ (face i t) := fun ψ i t =>
    (Canon.MultiSimplicialSpace.subsimplex_subsimplex _ _ t).symm
  have l₀₁ : subsimplex (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)) T' = g.1 :=
    (two _ 3 T').trans ((congrArg (subsimplex _) hT₃').trans hα.1)
  have l₁₂ : subsimplex (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)) T = f.1 :=
    (two _ 3 T).trans ((congrArg (subsimplex _) hT₃).trans hβ.1)
  have l₂₃ : subsimplex (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) T' = g.1 :=
    (two _ 0 T').trans ((congrArg (subsimplex _) hT₀').trans hβ.2.1)
  have l₃₄ : subsimplex (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) T = f.1 :=
    (two _ 0 T).trans ((congrArg (subsimplex _) hT₀).trans hα.2.1)
  have e₀₁ : edgeOf Y ω 0 1 = cellVertex g.1 :=
    (front _ _ (by decide)).trans (congrArg cellVertex l₀₁)
  have e₁₂ : edgeOf Y ω 1 2 = cellVertex f.1 :=
    (back _ _ (by decide)).trans (congrArg cellVertex l₁₂)
  have e₂₃ : edgeOf Y ω 2 3 = cellVertex g.1 :=
    (front _ _ (by decide)).trans (congrArg cellVertex l₂₃)
  have e₃₄ : edgeOf Y ω 3 4 = cellVertex f.1 :=
    (back _ _ (by decide)).trans (congrArg cellVertex l₃₄)
  -- the triangles
  have s₀₁₂ : triangleOf Y ω 0 1 2 = cellVertex α :=
    (front _ (SimplexCategory.δ 3) (by decide)).trans (congrArg cellVertex hT₃')
  have s₂₃₄ : triangleOf Y ω 2 3 4 = cellVertex α :=
    (back _ (SimplexCategory.δ 0) (by decide)).trans (congrArg cellVertex hT₀)
  have s₁₃₄ : triangleOf Y ω 1 3 4 = cellVertex (face 1 T) := back _ _ (by decide)
  have s₁₂₄ : triangleOf Y ω 1 2 4 = cellVertex (face 2 T) := back _ _ (by decide)
  have s₀₁₃ : triangleOf Y ω 0 1 3 = cellVertex (face 2 T') := front _ _ (by decide)
  have s₀₂₃ : triangleOf Y ω 0 2 3 = cellVertex (face 1 T') := front _ _ (by decide)
  have s₃₃₄ : triangleOf Y ω 3 3 4 = cellVertex (degeneracy 0 f.1) := by
    refine (back _ (SimplexCategory.σ 0 ≫ SimplexCategory.δ (0 : Fin 3) ≫
      SimplexCategory.δ (0 : Fin 4)) (by decide)).trans (congrArg cellVertex ?_)
    rw [← Canon.MultiSimplicialSpace.subsimplex_subsimplex, l₃₄]
    rfl
  have s₁₂₂ : triangleOf Y ω 1 2 2 = cellVertex (degeneracy 1 f.1) := by
    refine (back _ (SimplexCategory.σ 1 ≫ SimplexCategory.δ (2 : Fin 3) ≫
      SimplexCategory.δ (3 : Fin 4)) (by decide)).trans (congrArg cellVertex ?_)
    rw [← Canon.MultiSimplicialSpace.subsimplex_subsimplex, l₁₂]
    rfl
  have s₀₁₁ : triangleOf Y ω 0 1 1 = cellVertex (degeneracy 1 g.1) := by
    refine (front _ (SimplexCategory.σ 1 ≫ SimplexCategory.δ (2 : Fin 3) ≫
      SimplexCategory.δ (3 : Fin 4)) (by decide)).trans (congrArg cellVertex ?_)
    rw [← Canon.MultiSimplicialSpace.subsimplex_subsimplex, l₀₁]
    rfl
  have s₂₂₃ : triangleOf Y ω 2 2 3 = cellVertex (degeneracy 0 g.1) := by
    refine (front _ (SimplexCategory.σ 0 ≫ SimplexCategory.δ (0 : Fin 3) ≫
      SimplexCategory.δ (0 : Fin 4)) (by decide)).trans (congrArg cellVertex ?_)
    rw [← Canon.MultiSimplicialSpace.subsimplex_subsimplex, l₂₃]
    rfl
  -- arrows given by cells
  have arrow : ∀ (W : Canon.MultiSimplicialSpace.Simplices (X.slice.obj (op ⦋2⦌)) 1) (i : Fin 3),
      (HoArrow.ofEdge (X := Y _⦋2⦌) W).map (Y.δ i) = HoArrow.ofEdge (horizontalFace i W) :=
    fun W i => (HoArrow.map_ofEdge (Y.δ i) W).trans (congrArg HoArrow.ofEdge
      (congrArg (fun φ => φ.app (op ⦋0⦌) W) (firstTwo_map (SimplexCategory.δ i) ⦋1⦌)))
  have idCell : ∀ {p q : X.Object} (k : (Hom p q).Object),
      (HoArrow.ofEdge (X := Y _⦋1⦌) (identityCell k)) = HoArrow.id (cellVertex k.1) := fun k => by
    rw [HoArrow.id_eq_ofEdge, identityCell_eq_σ]
  refine ⟨ω, (unitCounitCell_iff_adjunctionArrows ω).2 ⟨HoArrow.ofEdge W₁, HoArrow.ofEdge V₁,
    HoArrow.ofEdge W₂, HoArrow.ofEdge V₂, HoArrow.id (cellVertex α), HoArrow.id (cellVertex α),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, HoArrow.isComposite_id _, HoArrow.isComposite_id _,
    ?_, ?_, ?_, ?_, ?_, ?_, ⟨HoArrow.id (cellVertex f.1), ?_, ?_⟩,
    ⟨HoArrow.id (cellVertex g.1), ?_, ?_⟩⟩, e₁₂, e₂₃⟩
  · exact (src_ofEdge_eq_δ (Z := Y _⦋2⦌) W₁).trans
      (hW₁.2.2.1.trans s₃₃₄.symm)
  · exact (tgt_ofEdge_eq_δ (Z := Y _⦋2⦌) W₁).trans
      (hW₁.2.2.2.trans s₁₃₄.symm)
  · exact (src_ofEdge_eq_δ (Z := Y _⦋2⦌) V₁).trans
      (hV₁.2.2.1.trans s₁₂₄.symm)
  · exact (tgt_ofEdge_eq_δ (Z := Y _⦋2⦌) V₁).trans
      (hV₁.2.2.2.trans s₁₂₂.symm)
  · exact (src_ofEdge_eq_δ (Z := Y _⦋2⦌) W₂).trans
      (hW₂.2.2.1.trans s₀₁₁.symm)
  · exact (tgt_ofEdge_eq_δ (Z := Y _⦋2⦌) W₂).trans
      (hW₂.2.2.2.trans s₀₁₃.symm)
  · exact (src_ofEdge_eq_δ (Z := Y _⦋2⦌) V₂).trans
      (hV₂.2.2.1.trans s₀₂₃.symm)
  · exact (tgt_ofEdge_eq_δ (Z := Y _⦋2⦌) V₂).trans
      (hV₂.2.2.2.trans s₂₂₃.symm)
  · rw [HoArrow.src_id, s₀₁₂]
  · rw [HoArrow.tgt_id, s₂₃₄]
  · exact ((arrow W₁ 0).trans (congrArg HoArrow.ofEdge hW₁.2.1)).trans
      ((idCell f).trans (congrArg HoArrow.id e₃₄.symm))
  · exact ((arrow V₁ 2).trans (congrArg HoArrow.ofEdge hV₁.1)).trans
      ((idCell f).trans (congrArg HoArrow.id e₁₂.symm))
  · exact ((arrow W₂ 2).trans (congrArg HoArrow.ofEdge hW₂.1)).trans
      ((idCell g).trans (congrArg HoArrow.id e₀₁.symm))
  · exact ((arrow V₂ 0).trans (congrArg HoArrow.ofEdge hV₂.2.1)).trans
      ((idCell g).trans (congrArg HoArrow.id e₂₃.symm))
  · refine Eq.mpr (congrArg₂ (HoArrow.IsComposite _)
      ((arrow W₂ 0).trans (congrArg HoArrow.ofEdge hW₂.2.1))
      ((arrow W₁ 2).trans (congrArg HoArrow.ofEdge hW₁.1))) ?_
    rw [HoArrow.map_id_arrow, HoArrow.map_id_arrow, HoArrow.map_id_arrow]
    refine isComposite_id_ofEdge (Z := Y _⦋1⦌) _ ?_
    refine ((congrArg HoArrow.src
      ((arrow W₂ 0).trans (congrArg HoArrow.ofEdge hW₂.2.1))).symm.trans ?_)
    refine (congrArg (((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌))
      ((src_ofEdge_eq_δ (Z := Y _⦋2⦌) W₂).trans (hW₂.2.2.1.trans s₀₁₁.symm))).trans ?_
    refine (δ_zero_triangleOf ω (by decide) (by decide)).trans ?_
    refine Eq.trans ?_ (congrArg (fun e => ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) (((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) e))) s₀₁₂)
    refine (σ_zero_δ_one_edgeOf ω 1 2).symm.trans ?_
    exact congrArg (fun e => ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) e)) (δ_zero_triangleOf ω (by decide) (by decide)).symm
  · refine Eq.mpr (congrArg₂ (HoArrow.IsComposite _)
      ((arrow V₂ 2).trans (congrArg HoArrow.ofEdge hV₂.1))
      ((arrow V₁ 0).trans (congrArg HoArrow.ofEdge hV₁.2.1))) ?_
    rw [HoArrow.map_id_arrow]
    refine isComposite_id_ofEdge (Z := Y _⦋1⦌) _ ?_
    refine ((congrArg HoArrow.src
      ((arrow V₂ 2).trans (congrArg HoArrow.ofEdge hV₂.1))).symm.trans ?_)
    refine (congrArg (((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌))
      ((src_ofEdge_eq_δ (Z := Y _⦋2⦌) V₂).trans (hV₂.2.2.1.trans s₀₂₃.symm))).trans ?_
    refine (δ_two_triangleOf ω 0 2 3).trans ?_
    exact ((δ_one_triangleOf ω (by decide) (by decide)).symm.trans
      (congrArg (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌)) s₀₁₂))
  · exact Eq.mpr (congrArg₂ (fun p q => HoArrow.IsComposite p q _) (arrow W₁ 1) (arrow V₁ 1))
      (isComposite_of_composesToIdentity hf)
  · rw [HoArrow.map_id_arrow, e₁₂, ← s₀₁₂, δ_zero_triangleOf ω (by decide) (by decide), e₁₂]
    exact HoArrow.isComposite_id _
  · exact Eq.mpr (congrArg₂ (fun p q => HoArrow.IsComposite p q _) (arrow W₂ 1) (arrow V₂ 1))
      (isComposite_of_composesToIdentity hg)
  · rw [HoArrow.map_id_arrow, e₀₁, ← s₀₁₂, δ_two_triangleOf, e₀₁]
    exact HoArrow.isComposite_id _

end Pair

end HigherCat.Bridge
