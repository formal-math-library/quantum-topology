import Canon.InfinityCat.InfinityOperad
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalFiller
import Canon.Lemmas.SSet.ArrowTriangle

/-!
# Relative products and equivalences

Let edges out of a vertex exhibit it as a product relative to an inner fibration over a
quasicategory.  Other edges out of this vertex that become the given ones after equivalences in the
fibres exhibit it as a product as well.  The lifting problems of the two families correspond: a
horn whose last edge is `e'` is moved along a triangle with the edges `e'`, `u` and `e` to a horn
whose last edge is `e`, without a change on the face opposite to the last vertex.

## Main results

* `ComplementaryLemmas.RelativeProduct.exists_push`: the movement of a horn.
* `ComplementaryLemmas.RelativeProduct.isRelativeProduct_of_triangle`: the relative product.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.SegalFiller SSet.ArrowVertex

noncomputable section

namespace ComplementaryLemmas.RelativeProduct

variable {E S : SSet.{u}} {p : E ⟶ S} {k : ℕ}

/-- A triangle as a homotopy of edges: from its first edge to its long edge, constant at the
source. -/
def slide (t : E _⦋2⦌) : Δ[1] ⊗ Δ[1] ⟶ E :=
  lift (snd _ _) (fst _ _) ≫ squareToTriangle ≫ SSet.yonedaEquiv.symm t

/-- The homotopy of a triangle starts at the first edge. -/
theorem atEnd_zero_slide (t : E _⦋2⦌) : atEnd 0 (slide t) = SSet.yonedaEquiv.symm (E.δ 2 t) := by
  rw [slide, atEnd, ← Category.assoc, comp_lift, lift_snd, lift_fst,
    reassoc_of% lift_id_const_zero_squareToTriangle, stdSimplex.δ_comp_yonedaEquiv_symm]

/-- The homotopy of a triangle ends at the long edge. -/
theorem atEnd_one_slide (t : E _⦋2⦌) : atEnd 1 (slide t) = SSet.yonedaEquiv.symm (E.δ 1 t) := by
  rw [slide, atEnd, ← Category.assoc, comp_lift, lift_snd, lift_fst,
    reassoc_of% lift_id_const_one_squareToTriangle, stdSimplex.δ_comp_yonedaEquiv_symm]

/-- At the target the homotopy of a triangle moves along its second edge. -/
theorem component_slide_one (t : E _⦋2⦌) :
    component (slide t) (stdSimplex.obj₀Equiv.symm 1) = E.δ 0 t := by
  rw [slide, component, ← Category.assoc, comp_lift, lift_snd, lift_fst,
    reassoc_of% lift_const_one_id_squareToTriangle, stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.apply_symm_apply]

/-- The homotopy of a triangle over a degenerate triangle lies over a constant homotopy. -/
theorem slide_comp (t : E _⦋2⦌) (h : p.app _ t = S.σ 1 (p.app _ (E.δ 2 t))) :
    slide t ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (E.δ 2 t) ≫ p := by
  have hs : lift (snd Δ[1] Δ[1]) (fst _ _) ≫ squareToTriangle.{u} ≫ SSet.stdSimplex.σ 1 =
      snd _ _ := by
    have key : ∀ i j : Fin 2, Fin.predAbove 1 (squareToTriangleFun i j) = i := by decide
    ext d ⟨r, s⟩
    exact SSet.stdSimplex.ext _ _ fun l ↦ key _ _
  rw [slide, Category.assoc, Category.assoc, yonedaEquiv_symm_comp, h, yonedaEquiv_symm_comp,
    ← stdSimplex.σ_comp_yonedaEquiv_symm, ← Category.assoc squareToTriangle, ← Category.assoc, hs]

/-- A vertex of the horn other than the last one lies on the face. -/
theorem vertex_mem_range (b : (lastHorn.{u} k : SSet.{u}) _⦋0⦌)
    (hb : SSet.stdSimplex.asOrderHom b.1 0 ≠ Fin.last _) :
    b ∈ (Subcomplex.range (faceToHorn.{u} k)).obj (op ⦋0⦌) := by
  refine ⟨⟨stdSimplex.obj₀Equiv.symm (Fin.castPred _ hb), by simp [boundary_obj_eq_univ]⟩,
    Subtype.ext (SSet.stdSimplex.ext _ _ fun l ↦ ?_)⟩
  obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) l 0
  exact (asOrderHom_lastFace _ _).trans (Fin.castSucc_castPred _ hb)

/-- The vertices of the last edge. -/
theorem lastEdge_app (l : Fin 2) :
    SSet.stdSimplex.asOrderHom (lastEdge.{u} k).1 l = if l = 0 then (Fin.last (k + 1)).castSucc
      else Fin.last (k + 2) := by
  fin_cases l <;> rfl

/-- At the source the homotopy does not move. -/
theorem slide_app_of_eq_zero (t : E _⦋2⦌) {d : SimplexCategoryᵒᵖ}
    (r r' s : (Δ[1] : SSet.{u}).obj d) (hs : ∀ l, SSet.stdSimplex.asOrderHom s l = 0) :
    (slide t).app d (r, s) = (slide t).app d (r', s) := by
  refine congrArg ((SSet.yonedaEquiv.symm t).app d) (SSet.stdSimplex.ext _ _ fun l ↦ ?_)
  exact (if_pos (hs l)).trans (if_pos (hs l)).symm

/-- **Moving a horn along a triangle**: a homotopy on the horn of last index that is constant on the
face opposite to the last vertex and on the images in the base, and that moves the last edge along
the triangle `t`. -/
theorem exists_push [InnerFibration p] [Quasicategory S] (σ : (lastHorn.{u} k : SSet.{u}) ⟶ E)
    (t : E _⦋2⦌) (h₂ : E.δ 2 t = σ.app _ (lastEdge k))
    (hp : p.app _ t = S.σ 1 (p.app _ (σ.app _ (lastEdge k)))) :
    ∃ l : Δ[1] ⊗ (lastHorn.{u} k : SSet.{u}) ⟶ E,
      Δ[1] ◁ faceToHorn k ≫ l = snd _ _ ≫ faceToHorn k ≫ σ ∧ atEnd 0 l = σ ∧
        l ≫ p = snd _ _ ≫ σ ≫ p ∧ (atEnd 1 l).app _ (lastEdge.{u} k) = E.δ 1 t ∧
          component l ((lastHorn.{u} k : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
            (lastEdge k)) = E.δ 0 t := by
  have hm {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] : Mono (Δ[1] ◁ f) :=
    (NatTrans.mono_iff_mono_app _).2 fun d ↦ (mono_iff_injective _).2 fun a b e ↦
      Prod.ext (congrArg (·.1) e :) ((mono_iff_injective (f.app d)).1 inferInstance
        (congrArg (·.2) e :))
  let j : Δ[1] ⟶ (lastHorn.{u} k : SSet.{u}) := SSet.yonedaEquiv.symm (lastEdge k)
  have hj {d : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj d) (l : Fin (d.unop.len + 1)) :
      SSet.stdSimplex.asOrderHom (j.app d s).1 l =
        if SSet.stdSimplex.asOrderHom s l = 0 then (Fin.last (k + 1)).castSucc
          else Fin.last (k + 2) := lastEdge_app.{u} _
  have hjσ : j ≫ σ = SSet.yonedaEquiv.symm (E.δ 2 t) := by rw [h₂, yonedaEquiv_symm_comp]
  have : Mono j := (NatTrans.mono_iff_mono_app _).2 fun d ↦ (mono_iff_injective _).2 fun a b e ↦ by
    refine SSet.stdSimplex.ext _ _ fun l ↦ ?_
    have h := (hj a l).symm.trans
      ((congrArg (fun z ↦ SSet.stdSimplex.asOrderHom (Subtype.val z) l) e).trans (hj b l))
    have key : ∀ x y : Fin 2, (if x = 0 then (Fin.last (k + 1)).castSucc else Fin.last (k + 2)) =
        (if y = 0 then (Fin.last (k + 1)).castSucc else Fin.last (k + 2)) → x = y := by
      have h₀ := (Fin.castSucc_lt_last (Fin.last (k + 1))).ne
      intro x y
      fin_cases x <;> fin_cases y <;> simp [h₀, h₀.symm]
    exact key _ _ h
  have := hm (faceToHorn.{u} k)
  have := hm j
  obtain ⟨w, hw₁, hw₂⟩ := exists_map_on_union (Δ[1] ◁ faceToHorn.{u} k) (Δ[1] ◁ j)
    (snd _ _ ≫ faceToHorn k ≫ σ) (slide t) (by
    rintro d ⟨r, y⟩ ⟨r', s⟩ e
    obtain rfl : r = r' := (congrArg Prod.fst e :)
    have e' : (faceToHorn k).app d y = j.app d s := (congrArg Prod.snd e :)
    have hs l : SSet.stdSimplex.asOrderHom s l = 0 := by
      by_contra h
      have h' := (asOrderHom_lastFace y.1 l).symm.trans
        ((congrArg (fun z ↦ SSet.stdSimplex.asOrderHom (Subtype.val z) l) e').trans (hj s l))
      exact (Fin.castSucc_lt_last _).ne (h'.trans (if_neg h))
    refine (congrArg (σ.app d) e').trans ?_
    rw [slide_app_of_eq_zero t r (endSimplex d 0) s hs]
    exact congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ E ↦ φ.app d s)
      (hjσ.trans (atEnd_zero_slide t).symm))
  let A : (lastHorn.{u} k : SSet.{u}).Subcomplex :=
    Subcomplex.range (faceToHorn k) ⊔ Subcomplex.range j
  let g : Δ[1] ⊗ (A : SSet.{u}) ⟶ E := Subcomplex.lift (Δ[1] ◁ A.ι) (by
    rintro d _ ⟨⟨r, y⟩, rfl⟩
    rcases y.2 with ⟨y', hy'⟩ | ⟨y', hy'⟩
    · exact Or.inl ⟨(r, y'), Prod.ext rfl hy'⟩
    · exact Or.inr ⟨(r, y'), Prod.ext rfl hy'⟩) ≫ w
  have hg₁ : ∀ d r y hy, g.app d (r, ⟨(faceToHorn k).app d y, hy⟩) =
      σ.app d ((faceToHorn k).app d y) := fun d r y hy ↦ hw₁ d (r, y) _
  have hg₂ : ∀ d r y hy, g.app d (r, ⟨j.app d y, hy⟩) = (slide t).app d (r, y) :=
    fun d r y hy ↦ hw₂ d (r, y) _
  have hA : ∀ b : (lastHorn.{u} k : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b ↦ by
    by_cases hb : SSet.stdSimplex.asOrderHom b.1 0 = Fin.last _
    · refine Or.inr ⟨stdSimplex.obj₀Equiv.symm 1, Subtype.ext (SSet.stdSimplex.ext _ _ fun l ↦ ?_)⟩
      obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) l 0
      exact (hj _ _).trans hb.symm
    · exact Or.inl (vertex_mem_range b hb)
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift_homotopy_zero (p := p) A hA g σ (snd _ _ ≫ σ ≫ p)
    (by
      ext d ⟨_, ⟨y, rfl⟩ | ⟨y, rfl⟩⟩
      · exact hg₁ d _ y _
      · refine (hg₂ d _ y _).trans ?_
        exact congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ E ↦ φ.app d y)
          ((atEnd_zero_slide t).trans hjσ.symm))
    (by
      ext d ⟨r, ⟨_, ⟨y, rfl⟩ | ⟨y, rfl⟩⟩⟩
      · exact congrArg (p.app d) (hg₁ d r y _)
      · refine (congrArg (p.app d) (hg₂ d r y _)).trans ?_
        refine (congrArg (fun φ : Δ[1] ⊗ Δ[1] ⟶ S ↦ φ.app d (r, y))
          (slide_comp t (hp.trans (congrArg _ (congrArg _ h₂.symm))))).trans ?_
        exact congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ E ↦ p.app d (φ.app d y)) hjσ.symm)
    (by rw [lift_snd_assoc, Category.id_comp])
    (fun n b _ hb ↦ by
      have hb₀ : SSet.stdSimplex.asOrderHom b.1 0 ≠ Fin.last _ := fun h ↦ by
        refine hb (Or.inr ⟨endSimplex _ 1, Subtype.ext (SSet.stdSimplex.ext _ _ fun l ↦ ?_)⟩)
        exact (hj _ _).trans (le_antisymm
          (h.symm.trans_le ((SSet.stdSimplex.asOrderHom b.1).monotone (Fin.zero_le l)))
          (Fin.le_last _))
      obtain ⟨y, hy⟩ := vertex_mem_range
        ((lastHorn.{u} k : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b) hb₀
      have hc : lift (𝟙 Δ[1]) (const (Y := (A : SSet.{u})) ⟨(lastHorn.{u} k : SSet.{u}).map
            (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hA _⟩) ≫ g =
          lift (𝟙 Δ[1]) (const ((lastHorn.{u} k : SSet.{u}).map
            (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b)) ≫ snd _ _ ≫ σ := by
        generalize (lastHorn.{u} k : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b = v at hy ⊢
        subst hy
        ext d r
        exact hg₁ d r ((∂Δ[k + 1] : SSet.{u}).map (d.unop.const ⦋0⦌ 0).op y) _
      rw [hc]
      refine cast (congrArg (IsCoCartesianEdge p) (component_snd σ _).symm) ?_
      exact isCoCartesianEdge_σ inferInstance _)
  have hl₄ : Δ[1] ◁ j ≫ l = slide t := by
    ext d ⟨r, y⟩
    exact (congrArg (fun φ : Δ[1] ⊗ (A : SSet.{u}) ⟶ E ↦
      φ.app d (r, ⟨j.app d y, Or.inr ⟨y, rfl⟩⟩)) hl₁).trans (hg₂ d r y _)
  refine ⟨l, ?_, hl₂, hl₃, ?_, ?_⟩
  · ext d ⟨r, y⟩
    exact (congrArg (fun φ : Δ[1] ⊗ (A : SSet.{u}) ⟶ E ↦
      φ.app d (r, ⟨(faceToHorn k).app d y, Or.inl ⟨y, rfl⟩⟩)) hl₁).trans (hg₁ d r y _)
  · have h := congrArg SSet.yonedaEquiv ((atEnd_whiskerLeft 1 j l).symm.trans
      ((congrArg (atEnd 1) hl₄).trans (atEnd_one_slide t)))
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  · refine Eq.trans ?_ ((component_whiskerLeft l j (stdSimplex.obj₀Equiv.symm 1)).symm.trans
      ((congrArg (fun φ ↦ component φ (stdSimplex.obj₀Equiv.symm 1)) hl₄).trans
        (component_slide_one t)))
    refine congrArg (component l) (Subtype.ext (SSet.stdSimplex.ext _ _ fun i ↦ ?_))
    exact (lastEdge_app.{u} 1).trans (hj (stdSimplex.obj₀Equiv.symm 1) i).symm

/-- **Equivalences do not change relative products**: let the edges `e i` exhibit `x` as a product
relative to the inner fibration `p`, and let `t i` be triangles with the edges `e' i`, `u i` and
`e i`, over a degenerate triangle, with `u i` invertible. Then the `e' i` exhibit `x` as a product
as well. -/
theorem isRelativeProduct_of_triangle [InnerFibration p] [Quasicategory S] {x : E _⦋0⦌} {n : ℕ}
    {e e' : Fin n → E _⦋1⦌} (h : IsRelativeProduct p x e) (t : Fin n → E _⦋2⦌)
    (h₂ : ∀ i, E.δ 2 (t i) = e' i) (h₁ : ∀ i, E.δ 1 (t i) = e i)
    (h₀ : ∀ i, Nonempty (Edge.mk' (E.δ 0 (t i))).InvStruct)
    (hp : ∀ i, p.app _ (t i) = S.σ 1 (p.app _ (e' i))) : IsRelativeProduct p x e' := by
  intro k ω₀ σ τ₀ τ hx hσ hω hτ₀ hτ hδ
  have hσ' i : (σ i).app _ (lastEdge k) = e' i := hσ i
  have hω' i : faceToHorn k ≫ σ i = ω₀ := by
    ext d s
    exact hω i d s _ rfl
  choose l hl₁ hl₂ hl₃ hl₄ hl₅ using fun i ↦ exists_push (p := p) (σ i) (t i)
    ((h₂ i).trans (hσ' i).symm) ((hp i).trans (by rw [hσ' i]))
  have hend i : faceToHorn k ≫ atEnd 1 (l i) = ω₀ :=
    (atEnd_whiskerLeft 1 _ (l i)).symm.trans
      ((congrArg (atEnd 1) (hl₁ i)).trans ((atEnd_snd _ _).trans (hω' i)))
  obtain ⟨ω, hω₁, hω₂, hθ⟩ := h k ω₀ (fun i ↦ atEnd 1 (l i)) τ₀ τ hx
    (fun i ↦ (hl₄ i).trans (h₁ i))
    (fun i d s s' hs ↦ by
      obtain rfl : s' = (faceToHorn k).app d s := Subtype.ext hs
      exact congrArg (fun φ : (∂Δ[k + 1] : SSet.{u}) ⟶ E ↦ φ.app d s) (hend i))
    hτ₀ (fun i ↦ (hτ i).trans
      ((atEnd_snd 1 _).symm.trans ((congrArg (atEnd 1) (hl₃ i)).symm.trans
        (Category.assoc _ _ _).symm))) hδ
  refine ⟨ω, hω₁, hω₂, fun i ↦ ?_⟩
  obtain ⟨θ, hθ₁, hθ₂, hθ₃⟩ := hθ i
  obtain ⟨θ', h₁', h₂', h₃'⟩ := exists_pullback (p := p) (snd _ _ ≫ τ i) (l i) (snd _ _ ≫ ω)
    ((hl₁ i).trans (by rw [whiskerLeft_snd_assoc, hω₁, hω' i]))
    ((hl₃ i).trans (by rw [whiskerLeft_snd_assoc, hτ i]))
    (by rw [whiskerLeft_snd_assoc, hδ i, Category.assoc, hω₂])
    θ hθ₁ (hθ₃.trans (atEnd_snd 1 ω).symm) (hθ₂.trans (atEnd_snd 1 _).symm)
    (by rw [hl₅ i]; exact h₀ i)
  exact ⟨θ', h₁'.trans (hl₂ i), h₃'.trans (atEnd_snd 0 _), h₂'.trans (atEnd_snd 0 _)⟩

end ComplementaryLemmas.RelativeProduct
