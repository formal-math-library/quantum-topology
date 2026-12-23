/-
The class at a point of an arrow along the long sides of a path of triangles.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.PointDetection
import Canon.FusionFieldTheory.Proofs.Extension.RowPaths
import Canon.FusionFieldTheory.Proofs.RotationSphere.TriangleArrows

/-!
# The class of an arrow along the long sides of triangles

An arrow into an object given by an edge and a path of its start is, after the cell of that path,
the class of the edge. When the path runs along the long sides of triangles which move to the
degenerate triangle on their last side `b` and keep that side, the cell of the path pastes a cell
of the first sides with the identity of `b`. So the class out of `b` is the value of the lax
triangle at the start, read through the left unitor.

## Main results

* `FusionFieldTheory.RotationSphere.exists_pathArrow_comp`: the class after the cell of the path.
* `FusionFieldTheory.RotationSphere.exists_firstCell_comp_eq`: the class as a value of a triangle.
* `FusionFieldTheory.RotationSphere.exists_value_of_class`: so the class is such a value, up to
  an identification of its target.
* `FusionFieldTheory.RotationSphere.exists_arrowClass`: **the class at a vertex** of a family of
  arrows moved along a homotopy of triangles.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge CobordismLow CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Extension (triangleValue)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.RotationSphere

/-- A curried family of paths at a vertex. -/
theorem const_comp_curry {S Z : SSet.{0}} (t : S _⦋0⦌) (f : Δ[1] ⊗ S ⟶ Z) :
    SSet.const t ≫ MonoidalClosed.curry f =
      pathSpace.ofHom (lift (𝟙 Δ[1]) (SSet.const t) ≫ f) := by
  rw [← MonoidalClosed.curry_natural_left, pathSpace.ofHom, ← Category.assoc, comp_lift,
    Category.comp_id, SSet.comp_const]
  refine congrArg (fun k ↦ MonoidalClosed.curry (k ≫ f)) ?_
  ext : 1
  · simp
  · simp [SSet.comp_const]

section Segal

variable {Y : SimplicialObject SSet.{0}} {hY : IsSegalSpace Y}

/-- **The class of an arrow into an object at a point.** The class of an arrow whose path is along
`P` follows the cell of `P` to the class of its edge. -/
theorem exists_pathArrow_comp {d : (Y _⦋0⦌) _⦋0⦌} {x : (arrowsInto Y d) _⦋0⦌}
    {P : Δ[1] ⟶ Y _⦋0⦌} (hP : (hoPullback.path _ _).app _ x =
      SSet.yonedaEquiv (pathSpace.ofHom (lift P (SSet.const d))))
    {p q : HoPoint hY} (hp : SSet.const p.point = intervalVertex 0 ≫ P)
    (hq : SSet.const q.point = intervalVertex 1 ≫ P)
    (hs : edgeSource Y ((hoPullback.fst _ _).app _ x) = p.point)
    (ht : edgeTarget Y ((hoPullback.fst _ _).app _ x) = d)
    {r : (HigherCat.mapSpace Y q.point d) _⦋0⦌} (hr : (sourceIncl Y d q.point).app _ r = x)
    {v : q ⟶ ⟨d⟩} (hv : HoPoint.arrow v = ⟨q.point, d, SSet.π₀.mk r⟩) :
    ∃ u : p ⟶ q, IsIso u ∧ HoPoint.arrow u = (pathArrow P).map (constMap Y) ∧
      u ≫ v = HoPoint.edgeHom _ hs ht := by
  obtain ⟨u, hu⟩ := HoPoint.exists_arrow_eq (hZ := hY) ((pathArrow P).map (constMap Y))
    (p := p) (q := q)
    ((constMap_app_zero_apply _ _).trans
      ((congrArg SSet.yonedaEquiv hp.symm).trans (SSet.yonedaEquiv_const _)))
    ((constMap_app_zero_apply _ _).trans
      ((congrArg SSet.yonedaEquiv hq.symm).trans (SSet.yonedaEquiv_const _)))
  subst hr
  have hv' : v = SSet.π₀.mk r := HoPoint.arrow_injective hv
  exact ⟨u, isIso_of_arrow_pathArrow _ _ hu, hu, pathArrow_comp_eq v hv' rfl hP _
    (HoPoint.arrow_edgeHom _ _ _) u hu⟩

end Segal

section Marked

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}

/-- **The class as a value of a triangle.** Let a path `Γ` of triangles run to the degenerate
triangle on `b` with last sides `b`, and let the cell of its long sides followed by `v` be `g`.
Then `v`, followed by any cell, is the value of the first triangle with the cell `g`, read through
the left unitor. -/
theorem exists_firstCell_comp_eq {ω : levelPoint W 2} {b d : levelPoint W 1}
    {Γ : (Δ[1] : SSet.{0}) ⟶ (W _⦋2⦌) _⦋0⦌} (hΓ₀ : intervalVertex 0 ≫ Γ = SSet.const ω)
    (hΓ₁ : intervalVertex 1 ≫ Γ =
      SSet.const (Bridge.levelMap (SimplexCategory.σ (0 : Fin 2)) b))
    (hΓ : Γ ≫ (W.map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌) = SSet.const b)
    {u : h.isPinned.Cell (edgeOf W ω 0 2) b} (hu : HoPoint.arrow u = (pathArrow (Γ ≫
      (W.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌))).map (constMap (W _⦋1⦌)))
    {g : h.isPinned.Cell (edgeOf W ω 0 2) d} {v : h.isPinned.Cell b d} (hv : u ≫ v = g)
    {a c : MarkedBicat h} (ha : markAt σ b 0 = a.mark) (e : edgeOf W ω 1 2 = b) :
    ∃ c₀ : h.isPinned.Cell (edgeOf W ω 0 1) (idArr a).edge, ∃ _ : IsIso c₀,
      ∀ {f F' : a ⟶ c} (c₁ : h.isPinned.Cell b f.edge) [IsIso c₁]
        (d' : h.isPinned.Cell d F'.edge),
        v ≫ d' = c₁ ≫ CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1))
          (Bicategory.leftUnitor f).inv
            (triangleValue (F := idArr a) (g := f) (i := 0) (j := 1) (k := 2)
            (by decide) (by decide) c₀ (eqToHom (congrArg HoPoint.mk e) ≫ c₁) (g ≫ d')) := by
  obtain ⟨T, hface⟩ := exists_cell_of_trianglePath h.isPinned hΓ₀ hΓ₁
  revert T
  rw [show triangleOf W (Bridge.levelMap (SimplexCategory.σ (0 : Fin 2)) b) 0 1 2 =
      triangleOf W b 0 0 1 by
    rw [triangleOf_self]
    exact congrArg (fun θ : ⦋2⦌ ⟶ ⦋1⦌ ↦ Bridge.levelMap θ b) (by decide)]
  intro T hface
  let u₀ : h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W b 0 0) :=
    h.isPinned.face _ (IsPinned.levelMap_δ_two ω 0 1 2) (IsPinned.levelMap_δ_two b 0 0 1) T
  let e₂ : h.isPinned.Cell (edgeOf W ω 1 2) (edgeOf W b 0 1) :=
    h.isPinned.face _ (IsPinned.levelMap_δ_zero ω (by decide) (by decide))
      (IsPinned.levelMap_δ_zero b (by decide) (by decide)) T
  have hu₀ : IsIso u₀ := isIso_of_arrow_pathArrow _ _ (hface _ _ _)
  have hself : edgeOf W b 0 1 = b := DimensionTwo.DualPart.edgeOf_self b
  have hw : edgeOf W ω 1 2 = edgeOf W b 0 1 := e.trans hself.symm
  have he₂ : e₂ = eqToHom (congrArg HoPoint.mk hw) := by
    refine HoPoint.arrow_injective ((hface _ _ _).trans ?_)
    rw [HoPoint.arrow_eqToHom, hΓ, pathArrow_const, HoArrow.map_id_arrow,
      constMap_app_zero_apply]
    exact congrArg HoArrow.id e.symm
  have hu' : u = paste h.isPinned (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 0) (k' := 1)
      (by decide) (by decide) le_rfl (by decide) u₀ e₂ ≫
        eqToHom (congrArg HoPoint.mk hself) := by
    rw [paste_eq_face h.isPinned T rfl rfl]
    refine HoPoint.arrow_injective (hu.trans ?_)
    rw [← Category.id_comp (h.isPinned.face _ _ _ T ≫ eqToHom _), ← eqToHom_refl _ rfl,
      HoPoint.arrow_eqToHom_comp_comp_eqToHom]
    exact (hface _ _ _).symm
  refine ⟨u₀ ≫ unitCell b 0 ha, inferInstance, fun {f F'} c₁ _ d' ↦ ?_⟩
  let c₀ := u₀ ≫ unitCell b 0 ha
  let c₁' : h.isPinned.Cell (edgeOf W ω 1 2) f.edge := eqToHom (congrArg HoPoint.mk e) ≫ c₁
  have hc₁ : c₁' = e₂ ≫ eqToHom (congrArg HoPoint.mk hself) ≫ c₁ := by
    rw [he₂, ← Category.assoc, eqToHom_trans]

  -- the bracket of the first triangle, followed by the unitor, is the cell of the path
  have key : bracket (i := 0) (j := 1) (k := 2) (f := idArr a) (g := f) (by decide) (by decide)
      c₀ c₁' ≫ (leftUnitorIso f).hom = u ≫ c₁ := by
    rw [hc₁, ← paste_bracket (hij' := le_rfl) (hjk' := (by decide : (0 : Fin 2) ≤ 1)),
      Category.assoc, bracket_leftUnitor, hu', Category.assoc]
  have : IsIso (bracket (i := 0) (j := 1) (k := 2) (f := idArr a) (g := f) (by decide)
      (by decide) c₀ c₁') := isIso_bracket _ _
  have : IsIso u := isIso_of_arrow_pathArrow _ _ hu
  refine (cancel_epi u).1 ?_
  rw [← Category.assoc, hv, ← Category.assoc u c₁, ← key, Category.assoc]
  refine Eq.trans ?_ (congrArg (bracket (i := 0) (j := 1) (k := 2) (f := idArr a) (g := f) _ _
    c₀ c₁' ≫ ·) (Iso.hom_inv_id_assoc (leftUnitorIso f) _)).symm
  exact (FusionFieldTheory.Extension.bracket_comp_triangleValue _ _ c₀ c₁' _).symm

/-- A class out of an edge which is read through a value of a triangle is, after any invertible
cell to a 1-morphism, a cell of that value to a 1-morphism with the edge of its target. -/
theorem exists_value_of_class {b d : levelPoint W 1} {v : h.isPinned.Cell b d}
    {a c : MarkedBicat h} {f : a ⟶ c} (c₁ : h.isPinned.Cell b f.edge) [IsIso c₁]
    {V : ∀ (F' : a ⟶ c), h.isPinned.Cell d F'.edge → (f.point ⟶ F'.point)}
    (hV : ∀ (F' : a ⟶ c) (d' : h.isPinned.Cell d F'.edge), v ≫ d' = c₁ ≫ V F' d') :
    ∃ (F' : a ⟶ c) (hF : F'.edge = d),
      v = c₁ ≫ V F' (eqToHom (congrArg HoPoint.mk hF.symm)) ≫
        eqToHom (congrArg HoPoint.mk hF) := by
  obtain ⟨F', -, hF, -⟩ := exists_markedArr_arrow f (HoPoint.arrow (inv c₁ ≫ v)) rfl
  have hF' : F'.edge = d := hF
  refine ⟨F', hF', ?_⟩
  rw [← Category.assoc c₁, ← hV F', Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

end Marked

section Family

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S' : Type}
  {σ : pinned W _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ} {S : SSet.{0}}
  {d : ((pinned W _⦋1⦌) _⦋0⦌) _⦋0⦌} {Φ : S ⟶ arrowsInto (pinned W _⦋1⦌) d}
  {T : S ⟶ (W _⦋2⦌) _⦋0⦌} {G : Δ[1] ⊗ S ⟶ (W _⦋2⦌) _⦋0⦌}
  {H : Δ[1] ⊗ S ⟶ (pinned W _⦋1⦌) _⦋0⦌} {y : ((pinned W _⦋0⦌) _⦋0⦌) _⦋0⦌}

/-- A map out of the cylinder at a vertex, at an end. -/
theorem intervalVertex_comp_lift {Z : SSet.{0}} (t : S _⦋0⦌) (f : Δ[1] ⊗ S ⟶ Z) (i : Fin 2) :
    intervalVertex i ≫ lift (𝟙 Δ[1]) (SSet.const t) ≫ f =
      SSet.const t ≫ pathSpace.incl S i ≫ f := by
  rw [← Category.assoc, ← Category.assoc (SSet.const t)]
  refine congrArg (· ≫ f) ?_
  rw [pathSpace.incl, comp_lift, comp_lift, Category.comp_id, Category.comp_id, SSet.comp_const,
    SSet.comp_const]

/-- **The class at a vertex of a family of arrows along triangles.** Let the paths of the family
run along the long sides of triangles moving from `T` to the degenerate triangles on their last
sides, with these sides and the last pins fixed. Then at each vertex the class of the arrow out
of `b` is the value of a pinned triangle over `T` with last side `b` and the edge of the arrow,
read through the left unitor. -/
theorem exists_arrowClass
    (hΦ : Φ ≫ hoPullback.path _ _ = MonoidalClosed.curry (lift H (SSet.const d)))
    (hH : H ≫ ((pinnedι W).app (op ⦋1⦌)).app (op ⦋0⦌) =
      G ≫ (W.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌))
    (hG₀ : pathSpace.incl S 0 ≫ G = T)
    (hG₁ : pathSpace.incl S 1 ≫ G = T ≫ (W.map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌) ≫
      (W.map (SimplexCategory.σ (0 : Fin 2)).op).app (op ⦋0⦌))
    (hGt : G ≫ (W.map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌) =
      snd _ _ ≫ T ≫ (W.map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌))
    (hHv : H ≫ vertexApp (pinned W) (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2) = SSet.const y)
    (t : S _⦋0⦌) {b : levelPoint (pinned W) 1}
    {r : (HigherCat.mapSpace (pinned W _⦋1⦌) b d) _⦋0⦌}
    (hr : (sourceIncl (pinned W _⦋1⦌) d b).app (op ⦋0⦌) r = Φ.app (op ⦋0⦌) t)
    {v : h.isPinned.Cell b d} (hv : HoPoint.arrow v = ⟨b, d, SSet.π₀.mk r⟩) :
    ∃ (ω : levelPoint (pinned W) 2) (e : edgeOf (pinned W) ω 1 2 = b)
      (g : h.isPinned.Cell (edgeOf (pinned W) ω 0 2) d),
      mapPoint (pinnedι W) ω = T.app (op ⦋0⦌) t ∧
      HoPoint.arrow g = HoArrow.ofEdge ((hoPullback.fst _ _).app _ (Φ.app (op ⦋0⦌) t)) ∧
      ∀ {a c : MarkedBicat h}, markAt σ b 0 = a.mark →
        ∃ c₀ : h.isPinned.Cell (edgeOf (pinned W) ω 0 1) (idArr a).edge, ∃ _ : IsIso c₀,
          ∀ {f F' : a ⟶ c} (c₁ : h.isPinned.Cell b f.edge) [IsIso c₁]
            (d' : h.isPinned.Cell d F'.edge),
            v ≫ d' = c₁ ≫ CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1))
              (Bicategory.leftUnitor f).inv (triangleValue (F := idArr a) (g := f) (i := 0) (j := 1)
                (k := 2) (by decide) (by decide) c₀ (eqToHom (congrArg HoPoint.mk e) ≫ c₁)
                (g ≫ d')) := by
  let P : Δ[1] ⟶ (pinned W _⦋1⦌) _⦋0⦌ := lift (𝟙 Δ[1]) (SSet.const t) ≫ H
  let Gt : Δ[1] ⟶ (W _⦋2⦌) _⦋0⦌ := lift (𝟙 Δ[1]) (SSet.const t) ≫ G
  let x := Φ.app (op ⦋0⦌) t
  let xc : Δ[0] ⟶ arrowsInto (pinned W _⦋1⦌) d := SSet.const x
  have hxc : xc = SSet.const t ≫ Φ := (SSet.const_comp _ _).symm
  have hpath : xc ≫ hoPullback.path _ _ = pathSpace.ofHom (lift P (SSet.const d)) := by
    rw [hxc, Category.assoc, hΦ, const_comp_curry, comp_lift, SSet.comp_const]
  have hP : (hoPullback.path _ _).app _ x =
      SSet.yonedaEquiv (pathSpace.ofHom (lift P (SSet.const d))) := by
    rw [← hpath, SSet.const_comp, SSet.yonedaEquiv_const]
  have hev : ∀ i : Fin 2, xc ≫ hoPullback.path _ _ ≫ pathSpace.ev _ i =
      lift (intervalVertex i ≫ P) (SSet.const d) := fun i => by
    rw [← Category.assoc, hpath, pathSpace.ofHom_ev]
    exact (comp_lift _ _ _).trans (congrArg₂ lift
      (congrArg (· ≫ P) (SSet.yonedaEquiv_symm_zero _).symm) (SSet.comp_const _ _))
  -- the path runs from the start of the edge to `b`
  have hsnd : xc ≫ hoPullback.snd _ _ = SSet.const b := by
    rw [SSet.const_comp, show x = _ from hr.symm]
    exact congrArg SSet.const ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (sourceIncl_snd (pinned W _⦋1⦌) d b) _) r).trans (const_app_vertex _ _))
  have h₁ := (congrArg (xc ≫ ·) (hoPullback.condition₁ (arrowEnds (pinned W _⦋1⦌))
    (lift (𝟙 ((pinned W _⦋1⦌) _⦋0⦌)) (SSet.const d)))).trans (hev 1)
  have h₀ := (congrArg (xc ≫ ·) (hoPullback.condition₀ (arrowEnds (pinned W _⦋1⦌))
    (lift (𝟙 ((pinned W _⦋1⦌) _⦋0⦌)) (SSet.const d)))).trans (hev 0)
  have hb : intervalVertex 1 ≫ P = SSet.const b := by
    have h' := congrArg (· ≫ CartesianMonoidalCategory.fst _ _) h₁
    simp only [Category.assoc, lift_fst, Category.comp_id] at h'
    exact h'.symm.trans hsnd
  -- the pins of the path
  have hPb : P ≫ vertexApp (pinned W) (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2) =
      SSet.const ((vertexApp (pinned W) (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2)).app _ b) := by
    rw [Category.assoc, hHv, SSet.comp_const]
    refine congrArg SSet.const (eq_of_const_eq (?_ : (SSet.const y : Δ[0] ⟶ _) = _))
    rw [← SSet.const_comp, ← hb, Category.assoc, Category.assoc, hHv, SSet.comp_const,
      SSet.comp_const]
  have hδ : ∀ (X : SimplicialObject (SimplicialObject SSet.{0})) (j : Fin 3) (i : Fin 2),
      (X.map (SimplexCategory.δ j).op).app (op ⦋0⦌) ≫ vertexApp X (op ⦋1⦌) (op ⦋0⦌) i =
        vertexApp X (op ⦋2⦌) (op ⦋0⦌) ((SimplexCategory.δ j).toOrderHom i) := fun X j i =>
    (face_vertexApp (op ⦋2⦌) (op ⦋0⦌) (a' := op ⦋1⦌) (SimplexCategory.δ j) X i)
  have hPι : P ≫ ((pinnedι W).app (op ⦋1⦌)).app (op ⦋0⦌) =
      Gt ≫ (W.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) := by
    rw [Category.assoc, hH, ← Category.assoc]
  have hbT : (SSet.const ((((pinnedι W).app (op ⦋1⦌)).app (op ⦋0⦌)).app _ b) : Δ[0] ⟶ _) =
      SSet.const t ≫ T ≫ (W.map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌) := by
    rw [← SSet.const_comp, ← hb, Category.assoc, hPι, Category.assoc,
      intervalVertex_comp_lift, reassoc_of% hG₁, ← NatTrans.comp_app, ← Functor.map_comp,
      ← op_comp, show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by
        decide, op_id, CategoryTheory.Functor.map_id]
    exact congrArg (SSet.const t ≫ ·) (congrArg (T ≫ ·) (Category.comp_id _))
  have hGt₀ : Gt ≫ (W.map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌) =
      SSet.const ((((pinnedι W).app (op ⦋1⦌)).app (op ⦋0⦌)).app _ b) := by
    rw [Category.assoc, hGt, ← Category.assoc, lift_snd, SSet.const_comp]
    rw [SSet.const_comp] at hbT
    exact congrArg SSet.const (eq_of_const_eq hbT).symm
  -- the pinned triangles
  obtain ⟨Γ, hΓι, hΓv⟩ := exists_pinned_lift (Y := W) (a := op ⦋2⦌) (b := op ⦋0⦌) Gt
    ![P ≫ vertexApp (pinned W) (op ⦋1⦌) (op ⦋0⦌) 0,
      SSet.const ((vertexApp (pinned W) (op ⦋1⦌) (op ⦋0⦌) (0 : Fin 2)).app _ b),
      SSet.const ((vertexApp (pinned W) (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2)).app _ b)] fun v => by
    fin_cases v
    · refine (Category.assoc _ _ _).trans ?_
      rw [pinnedι_vertexApp, ← Category.assoc, hPι, Category.assoc, hδ]
      rfl
    · refine Eq.trans ?_ (congrArg (Gt ≫ ·) (hδ W 0 0))
      refine (SSet.const_comp _ _).trans ?_
      rw [← Category.assoc, hGt₀, SSet.const_comp]
      exact congrArg SSet.const (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pinnedι_vertexApp (Y := W) (op ⦋1⦌) (op ⦋0⦌) 0) _) b)
    · refine Eq.trans ?_ (congrArg (Gt ≫ ·) (hδ W 0 1))
      refine (SSet.const_comp _ _).trans ?_
      rw [← Category.assoc, hGt₀, SSet.const_comp]
      exact congrArg SSet.const (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pinnedι_vertexApp (Y := W) (op ⦋1⦌) (op ⦋0⦌) 1) _) b)
  have hface : ∀ j : Fin 3, (Γ ≫ ((pinned W).map (SimplexCategory.δ j).op).app (op ⦋0⦌)) ≫
      ((pinnedι W).app (op ⦋1⦌)).app (op ⦋0⦌) =
        Gt ≫ (W.map (SimplexCategory.δ j).op).app (op ⦋0⦌) := fun j => by
    rw [Category.assoc, ← NatTrans.comp_app, (pinnedι W).naturality, NatTrans.comp_app,
      ← Category.assoc, hΓι]
  have hΓt : Γ ≫ ((pinned W).map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌) =
      SSet.const b := by
    refine pinned_hom_ext ?_ fun i => ?_
    · rw [hface, hGt₀, SSet.const_comp]
    · rw [Category.assoc, hδ, hΓv, SSet.const_comp]
      fin_cases i <;> rfl
  have hΓP : Γ ≫ ((pinned W).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) = P := by
    refine pinned_hom_ext ?_ fun i => ?_
    · rw [hface, hPι]
    · rw [Category.assoc, hδ, hΓv]
      fin_cases i
      · rfl
      · exact hPb.symm
  have hΓ₁ : intervalVertex 1 ≫ Γ =
      SSet.const (Bridge.levelMap (SimplexCategory.σ (0 : Fin 2)) b) := by
    refine Eq.trans ?_ (SSet.const_comp b (((pinned W).map (SimplexCategory.σ
      (0 : Fin 2)).op).app (op ⦋0⦌)))
    refine pinned_hom_ext ?_ fun i => ?_
    · rw [Category.assoc, hΓι, Category.assoc (SSet.const b), ← NatTrans.comp_app,
        (pinnedι W).naturality, NatTrans.comp_app, ← Category.assoc (SSet.const b),
        SSet.const_comp b, hbT]
      change intervalVertex 1 ≫ lift (𝟙 Δ[1]) (SSet.const t) ≫ G = _
      rw [intervalVertex_comp_lift, hG₁, Category.assoc, Category.assoc]
    · rw [Category.assoc, hΓv, Category.assoc (SSet.const b), face_vertexApp (op ⦋1⦌) (op ⦋0⦌)
        (a' := op ⦋2⦌) (SimplexCategory.σ (0 : Fin 2)) (pinned W) i, SSet.const_comp b]
      fin_cases i
      · refine (Category.assoc _ _ _).symm.trans ?_
        rw [hb, SSet.const_comp]
        rfl
      · exact SSet.comp_const _ _
      · exact SSet.comp_const _ _
  let ω := SSet.yonedaEquiv (intervalVertex 0 ≫ Γ)
  have hω : intervalVertex 0 ≫ Γ = SSet.const ω := eq_const_yonedaEquiv _
  have hωside : ∀ (j : Fin 3) {c : levelPoint (pinned W) 1},
      intervalVertex 0 ≫ Γ ≫ ((pinned W).map (SimplexCategory.δ j).op).app (op ⦋0⦌) =
        SSet.const c → Bridge.levelMap (SimplexCategory.δ j) ω = c := fun j c hc => by
    rw [← Category.assoc, hω, SSet.const_comp] at hc
    exact eq_of_const_eq hc
  have hside : ∀ (j : Fin 3), Bridge.levelMap (SimplexCategory.δ j)
      (triangleOf (pinned W) ω 0 1 2) = Bridge.levelMap (SimplexCategory.δ j) ω := fun j =>
    congrArg (Bridge.levelMap _) (triangleOf_self ω)
  have he : edgeOf (pinned W) ω 1 2 = b :=
    ((IsPinned.levelMap_δ_zero ω (by decide) (by decide)).symm.trans (hside 0)).trans
      (hωside 0 ((congrArg (intervalVertex 0 ≫ ·) hΓt).trans (SSet.comp_const _ _)))
  have hl : SSet.const (edgeOf (pinned W) ω 0 2) = intervalVertex 0 ≫ P := by
    rw [show edgeOf (pinned W) ω 0 2 = Bridge.levelMap (SimplexCategory.δ (1 : Fin 3)) ω from
        (IsPinned.levelMap_δ_one ω (by decide : (0 : Fin 3) ≤ 1) (by decide)).symm.trans (hside 1),
      ← hΓP, ← Category.assoc, hω, SSet.const_comp]
  let e₀ := (hoPullback.fst _ _).app _ x
  have hs : edgeSource (pinned W _⦋1⦌) e₀ = edgeOf (pinned W) ω 0 2 := by
    have h' := congrArg (· ≫ CartesianMonoidalCategory.fst _ _) h₀
    simp only [Category.assoc, lift_fst, ← hl] at h'
    rw [← Category.assoc, SSet.const_comp, SSet.const_comp] at h'
    exact eq_of_const_eq h'
  have ht : edgeTarget (pinned W _⦋1⦌) e₀ = d := by
    have h' := congrArg (· ≫ CartesianMonoidalCategory.snd _ _) h₀
    simp only [Category.assoc, lift_snd] at h'
    rw [← Category.assoc, SSet.const_comp, SSet.const_comp] at h'
    exact eq_of_const_eq h'
  obtain ⟨u, -, hu, huv⟩ := exists_pathArrow_comp (hY := h.isPinned.segal 1) hP
    (p := ⟨edgeOf (pinned W) ω 0 2⟩) (q := ⟨b⟩) hl hb.symm hs ht hr hv
  refine ⟨ω, he, HoPoint.edgeHom _ hs ht, ?_, HoPoint.arrow_edgeHom _ _ _, fun {a c} ha => ?_⟩
  · refine eq_of_const_eq ((SSet.const_comp ω (((pinnedι W).app (op ⦋2⦌)).app (op ⦋0⦌))).symm.trans
      ?_)
    rw [← hω, Category.assoc, hΓι, intervalVertex_comp_lift, hG₀, SSet.const_comp]
  · exact exists_firstCell_comp_eq hω hΓ₁ hΓt (hu.trans (by rw [hΓP])) huv ha he

end Family

end FusionFieldTheory.RotationSphere
