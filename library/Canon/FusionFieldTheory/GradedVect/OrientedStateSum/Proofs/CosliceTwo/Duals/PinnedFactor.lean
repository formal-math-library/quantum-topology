import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Product
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedSquares
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism

/-!
# Factors of a cell over a pinned triangle

Along a map of bisimplicial spaces, a pinned triangle and a triangle of the image which have the
same image and the same long side are the two faces of a tetrahedron whose middle edge is
degenerate. So a cell from the long side of the triangle becomes one from the composite of its
short sides, over the composite of the short sides of the second triangle.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_pinned_tetrahedron`
* `FusionFieldTheory.CosliceTwo.exists_factor_of_triangles`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace FusionFieldTheory.CosliceTwo

section Cells

variable {W : SimplicialObject (SimplicialObject SSet.{u})} (hW : IsPinned W)

/-- The face of an identification is an identification. -/
theorem face_eqToHom {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y : levelPoint W a} (e : x = y)
    {x' y' : levelPoint W c} (h₁ : levelMap θ x = x') (h₂ : levelMap θ y = y') :
    hW.face θ h₁ h₂ (eqToHom (congrArg HoPoint.mk e)) =
      eqToHom (congrArg HoPoint.mk (h₁.symm.trans ((congrArg (levelMap θ) e).trans h₂))) := by
  subst e h₁ h₂
  exact hW.face_id θ rfl

/-- An identification before a face is absorbed by the face. -/
theorem eqToHom_comp_face {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y : levelPoint W a}
    {x' x'' y' : levelPoint W c} (e : x'' = x') (h₁ : levelMap θ x = x')
    (h₂ : levelMap θ y = y') (w : hW.Cell x y) :
    eqToHom (congrArg HoPoint.mk e) ≫ hW.face θ h₁ h₂ w =
      hW.face θ (h₁.trans e.symm) h₂ w := by
  subst e
  exact Category.id_comp _

variable {N M : ℕ} {ω : levelPoint W N} {ω' : levelPoint W M} {i j k : Fin (N + 1)}
  {i' j' k' : Fin (M + 1)}

/-- The sides of a triangle of a simplex, read in the triangle. -/
theorem sides_of_triangle (hij : i ≤ j) (hjk : j ≤ k) {x : levelPoint W 2}
    (hx : triangleOf W ω i j k = x) :
    levelMap (SimplexCategory.δ (2 : Fin 3)) x = edgeOf W ω i j ∧
      levelMap (SimplexCategory.δ (0 : Fin 3)) x = edgeOf W ω j k ∧
      levelMap (SimplexCategory.δ (1 : Fin 3)) x = edgeOf W ω i k :=
  hx ▸ ⟨IsPinned.levelMap_δ_two ω i j k, IsPinned.levelMap_δ_zero ω hij hjk,
    IsPinned.levelMap_δ_one ω hij hjk⟩

/-- Pasting the short sides of a cell between triangles gives its long side. -/
theorem paste_face (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j') (hjk' : j' ≤ k')
    {x y : levelPoint W 2} (hx : triangleOf W ω i j k = x) (hy : triangleOf W ω' i' j' k' = y)
    (w : hW.Cell x y) :
    paste hW hij hjk hij' hjk'
        (hW.face _ (sides_of_triangle hij hjk hx).1 (sides_of_triangle hij' hjk' hy).1 w)
        (hW.face _ (sides_of_triangle hij hjk hx).2.1 (sides_of_triangle hij' hjk' hy).2.1 w) =
      hW.face _ (sides_of_triangle hij hjk hx).2.2 (sides_of_triangle hij' hjk' hy).2.2 w := by
  subst hx hy
  exact paste_eq_face hW w rfl rfl

end Cells

section Bracket

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}
  {N M : ℕ} {ω : levelPoint W N} {ω' : levelPoint W M} {i j k : Fin (N + 1)}
  {i' j' k' : Fin (M + 1)} {f : MarkedArr h a b} {g : MarkedArr h b c}

/-- Brackets in one triangle of two simplices agree. -/
theorem bracket_eqToHom (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j') (hjk' : j' ≤ k')
    (e : triangleOf W ω i j k = triangleOf W ω' i' j' k')
    (e₁ : edgeOf W ω i j = edgeOf W ω' i' j') (e₂ : edgeOf W ω j k = edgeOf W ω' j' k')
    (e₃ : edgeOf W ω i k = edgeOf W ω' i' k')
    (α : h.isPinned.Cell (edgeOf W ω' i' j') f.edge)
    (β : h.isPinned.Cell (edgeOf W ω' j' k') g.edge) :
    bracket hij hjk (eqToHom (congrArg HoPoint.mk e₁) ≫ α)
        (eqToHom (congrArg HoPoint.mk e₂) ≫ β) =
      eqToHom (congrArg HoPoint.mk e₃) ≫ bracket hij' hjk' α β := by
  have hp : paste h.isPinned hij hjk hij' hjk' (eqToHom (congrArg HoPoint.mk e₁))
      (eqToHom (congrArg HoPoint.mk e₂)) = eqToHom (congrArg HoPoint.mk e₃) := by
    refine (paste_eq_face h.isPinned (eqToHom (congrArg HoPoint.mk e)) ?_ ?_).trans ?_ <;>
      exact face_eqToHom h.isPinned _ e _ _
  rw [← hp, paste_bracket]

/-- The bracket of the short sides of a cell to a chosen triangle is its long side. -/
theorem bracket_face (hij : i ≤ j) (hjk : j ≤ k) {x : levelPoint W 2}
    (hx : triangleOf W ω i j k = x) (w : h.isPinned.Cell x (filler f g)) :
    bracket hij hjk
        (h.isPinned.face _ (sides_of_triangle hij hjk hx).1
          (sides_of_triangle (by decide : (0 : Fin 3) ≤ 1) (by decide) (triangleOf_self _)).1 w ≫
          (fillerFirst f g).hom)
        (h.isPinned.face _ (sides_of_triangle hij hjk hx).2.1
          (sides_of_triangle (by decide : (0 : Fin 3) ≤ 1) (by decide) (triangleOf_self _)).2.1 w ≫
          (fillerSecond f g).hom) =
      h.isPinned.face _ (sides_of_triangle hij hjk hx).2.2
        (sides_of_triangle (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)
          (triangleOf_self _)).2.2 w := by
  rw [bracket, Category.assoc, Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id, Category.comp_id,
    Category.comp_id]
  exact paste_face h.isPinned _ _ _ _ hx (triangleOf_self _) w

/-- **The comparisons of a tetrahedron.** Cells from its triangle on the first, third and fourth
vertices to a composite `k ≫ l`, and from two sides through the second vertex to `f` and `g`,
give `f ≫ v ≅ k` and `g ≅ v ≫ l` through the middle edge `v`. -/
theorem exists_comparisons_of_tetrahedron {a b c d : MarkedBicat h} {ω : levelPoint W 3}
    {f : MarkedArr h a b} {g : MarkedArr h b c} {k : MarkedArr h a d} {l : MarkedArr h d c}
    (u : h.isPinned.Cell (edgeOf W ω 0 1) f.edge) (z : h.isPinned.Cell (edgeOf W ω 1 3) g.edge)
    [IsIso u] [IsIso z] {x : levelPoint W 2} (hx : triangleOf W ω 0 2 3 = x)
    (w : h.isPinned.Cell x (filler k l)) [IsIso w]
    (h₁ : levelMap (SimplexCategory.δ (1 : Fin 3)) x = edgeOf W ω 0 3)
    (h₂ : levelMap (SimplexCategory.δ (1 : Fin 3)) (filler k l) = (compArr k l).edge) :
    ∃ (v : MarkedArr h b d) (γ : (compArr f v).point ≅ k.point)
      (δ : g.point ≅ (compArr v l).point),
      v.edge = edgeOf W ω 1 2 ∧
        bracket (i := (0 : Fin 4)) (j := 1) (k := 3) (by decide) (by decide) u z ≫
          horCell (𝟙 f.point) δ.hom ≫ (assocIso f v l).inv ≫ horCell γ.hom (𝟙 l.point) =
        h.isPinned.face _ h₁ h₂ w := by
  have q₀ := sides_of_triangle (by decide : (0 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3) hx
  have q₁ := sides_of_triangle (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)
    (triangleOf_self (filler k l))
  let xc : h.isPinned.Cell (edgeOf W ω 0 2) k.edge :=
    h.isPinned.face _ q₀.1 q₁.1 w ≫ (fillerFirst k l).hom
  let yc : h.isPinned.Cell (edgeOf W ω 2 3) l.edge :=
    h.isPinned.face _ q₀.2.1 q₁.2.1 w ≫ (fillerSecond k l).hom
  have : IsIso xc := IsIso.comp_isIso' (IsPinned.isIso_face _ _ _ _ _) inferInstance
  have : IsIso yc := IsIso.comp_isIso' (IsPinned.isIso_face _ _ _ _ _) inferInstance
  let v : MarkedArr h b d := ⟨edgeOf W ω 1 2,
    (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex ω (by decide)).1).trans
      (markAt_eq_of_cell (by decide) u).2,
    (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex ω (by decide)).2).trans
      (markAt_eq_of_cell (by decide) xc).2⟩
  let vc : h.isPinned.Cell (edgeOf W ω 1 2) v.edge := 𝟙 v.point
  have : IsIso vc := inferInstanceAs (IsIso (𝟙 v.point))
  let buv := bracket (i := (0 : Fin 4)) (j := 1) (k := 2) (by decide) (by decide) u vc
  let bvy := bracket (i := (1 : Fin 4)) (j := 2) (k := 3) (by decide) (by decide) vc yc
  have : IsIso buv := isIso_bracket u vc
  have : IsIso bvy := isIso_bracket vc yc
  refine ⟨v, (asIso buv).symm ≪≫ asIso xc, (asIso z).symm ≪≫ asIso bvy, rfl, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom]
  rw [← Category.assoc, bracket_horCell, Category.comp_id, IsIso.hom_inv_id_assoc,
    ← bracket_bracket_associator (hij := (by decide : (0 : Fin 4) ≤ 1))
      (hjl := (by decide : (1 : Fin 4) ≤ 2)) (hlm := (by decide : (2 : Fin 4) ≤ 3)) u vc yc,
    Category.assoc, Iso.hom_inv_id_assoc, bracket_horCell, Category.comp_id,
    IsIso.hom_inv_id_assoc]
  exact bracket_face _ _ hx w

end Bracket

section Factor

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})} {S S' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
  {h' : IsMarked σ'} (F : MarkMap h h')

/-- A cell out of an edge over the long side of a triangle gives one out of the composite of its
short sides, over the comparisons of a tetrahedron with that triangle as a face. -/
theorem exists_factor_of_tetrahedron {a m : MarkedBicat h} {d : MarkedBicat h'} {e : a ⟶ a}
    {f : a ⟶ m} {g : m ⟶ a} {k : F.obj a ⟶ d} {l : d ⟶ F.obj a} {t : levelPoint W 2}
    (α₁ : h.isPinned.Cell (edgeOf W t 0 1) f.edge) (α₂ : h.isPinned.Cell (edgeOf W t 1 2) g.edge)
    [IsIso α₁] [IsIso α₂] {ω : levelPoint W' 3} {x : levelPoint W' 2}
    (hy : levelMap (SimplexCategory.δ (2 : Fin 4)) ω = mapPoint F.space t)
    (hωx : levelMap (SimplexCategory.δ (1 : Fin 4)) ω = x)
    (κ : h.isPinned.Cell (edgeOf W t 0 2) e.edge)
    (lam : h'.isPinned.Cell x (filler k l)) [IsIso lam]
    {j : F.pseudofunctor.map e ⟶ k ≫ l}
    (hx : levelMap (SimplexCategory.δ (1 : Fin 3)) x = edgeOf W' (mapPoint F.space t) 0 2)
    (hq : levelMap (SimplexCategory.δ (1 : Fin 3)) (filler k l) = (compArr k l).edge)
    (hj : F.toArr κ ≫ j = h'.isPinned.face _ hx hq lam) (φ₀ : e ⟶ 𝟙 a)
    {ε : k ≫ l ⟶ 𝟙 _} (hφ₀ : F.pseudofunctor.map₂ φ₀ = j ≫ ε ≫ (F.pseudofunctor.mapId a).inv) :
    ∃ (v : F.pseudofunctor.obj m ⟶ d) (γ : F.pseudofunctor.map f ≫ v ≅ k)
      (δ : F.pseudofunctor.map g ≅ v ≫ l) (ψ : f ≫ g ⟶ 𝟙 a),
      MarkedArr.edge v = edgeOf W' ω 1 2 ∧
      F.pseudofunctor.map₂ ψ = (F.pseudofunctor.mapComp f g).hom ≫
        Bicategory.whiskerLeft _ δ.hom ≫ (Bicategory.associator _ _ _).inv ≫
          Bicategory.whiskerRight γ.hom l ≫ ε ≫ (F.pseudofunctor.mapId a).inv := by
  let y := mapPoint F.space t
  have tri₁ : triangleOf W' ω 0 1 3 = triangleOf W' y 0 1 2 :=
    Eq.trans (congrArg (fun θ : ⦋2⦌ ⟶ ⦋3⦌ ↦ levelMap θ ω) (by decide))
      (hy.trans (triangleOf_self y).symm)
  have tri₂ : triangleOf W' ω 0 2 3 = x :=
    Eq.trans (congrArg (fun θ : ⦋2⦌ ⟶ ⦋3⦌ ↦ levelMap θ ω) (by decide)) hωx
  obtain ⟨s₁, s₂, s₃⟩ := sides_of_triangle (by decide : (0 : Fin 4) ≤ 1)
    (by decide : (1 : Fin 4) ≤ 3) tri₁
  have e₀₁ : edgeOf W' ω 0 1 = edgeOf W' y 0 1 :=
    s₁.symm.trans (IsPinned.levelMap_δ_two y 0 1 2)
  have e₁₃ : edgeOf W' ω 1 3 = edgeOf W' y 1 2 :=
    s₂.symm.trans (IsPinned.levelMap_δ_zero y (by decide) (by decide))
  have e₀₃ : edgeOf W' ω 0 3 = edgeOf W' y 0 2 :=
    s₃.symm.trans (IsPinned.levelMap_δ_one y (by decide) (by decide))
  let u : h'.isPinned.Cell (edgeOf W' ω 0 1) (F.arr f).edge :=
    eqToHom (congrArg HoPoint.mk e₀₁) ≫ F.toArr α₁
  let z : h'.isPinned.Cell (edgeOf W' ω 1 3) (F.arr g).edge :=
    eqToHom (congrArg HoPoint.mk e₁₃) ≫ F.toArr α₂
  have : IsIso u := IsIso.comp_isIso' inferInstance (F.isIso_toArr _)
  have : IsIso z := IsIso.comp_isIso' inferInstance (F.isIso_toArr _)
  have h₀₃ := (sides_of_triangle (by decide : (0 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3)
    tri₂).2.2
  obtain ⟨v, γ, δ, hve, hkey⟩ :=
    exists_comparisons_of_tetrahedron (h := h') u z tri₂ lam h₀₃ hq
  let β : h.isPinned.Cell (edgeOf W t 0 2) (compArr f g).edge :=
    bracket (i := (0 : Fin 3)) (j := 1) (k := 2) (by decide) (by decide) α₁ α₂
  have : IsIso β := isIso_bracket α₁ α₂
  let φ₀' : e.point ⟶ (idArr a).point := φ₀
  let ψ : (compArr f g).point ⟶ (idArr a).point := inv β ≫ κ ≫ φ₀'
  refine ⟨v, isoOfCell γ, isoOfCell δ, ψ, hve, ?_⟩
  have hd : eqToHom (congrArg (HoPoint.mk (hZ := h'.isPinned.segal 1)) e₀₃) ≫
      F.toArr β ≫ F.compCell f g =
      bracket (i := (0 : Fin 4)) (j := 1) (k := 3) (by decide) (by decide) u z := by
    refine (congrArg (_ ≫ ·) (F.toArr_bracket (f := f) (g := g) (by decide : (0 : Fin 3) ≤ 1)
      (by decide : (1 : Fin 3) ≤ 2) α₁ α₂)).trans ?_
    exact (bracket_eqToHom (hij := (by decide : (0 : Fin 4) ≤ 1))
      (hjk := (by decide : (1 : Fin 4) ≤ 3)) (hij' := (by decide : (0 : Fin 3) ≤ 1))
      (hjk' := (by decide : (1 : Fin 3) ≤ 2)) tri₁ e₀₁ e₁₃ e₀₃ _ _).symm
  have hβ : F.toArr β ≫ F.compCell f g ≫ horCell (𝟙 (F.arr f).point) δ.hom ≫
      (assocIso (F.arr f) v l).inv ≫ horCell γ.hom (𝟙 (MarkedArr.point l)) = F.toArr κ ≫ j := by
    refine (cancel_epi (eqToHom (congrArg (HoPoint.mk (hZ := h'.isPinned.segal 1)) e₀₃))).1 ?_
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) hj).trans
      (eqToHom_comp_face h'.isPinned _ e₀₃ hx hq lam)).symm
    refine Eq.trans ?_ hkey
    rw [← hd]
    simp only [Category.assoc]
  have := F.isIso_toArr β
  refine (cancel_epi (F.toArr β)).1 ?_
  change F.toArr β ≫ F.cell ψ = _
  rw [← F.toArr_comp, show β ≫ ψ = κ ≫ φ₀' from IsIso.hom_inv_id_assoc β _, F.toArr_comp]
  refine (congrArg (F.toArr κ ≫ ·) hφ₀).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) hβ.symm).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (F.toArr β ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (F.compCell f g ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (horCell _ δ.hom ≫ ·) (Category.assoc _ _ _))))))

end Factor

variable {Y Y₁ : SimplicialObject (SimplicialObject SSet.{u})}

/-- Two pinned triangles over one triangle with one long side are two faces of a tetrahedron
whose middle edge lies over a degenerate one. -/
theorem exists_pinned_tetrahedron {x y : levelPoint (pinned Y) 2}
    (hι : mapPoint (pinnedι Y) y = mapPoint (pinnedι Y) x)
    (hδ : levelMap (SimplexCategory.δ (1 : Fin 3)) y =
      levelMap (SimplexCategory.δ (1 : Fin 3)) x) :
    ∃ ω : levelPoint (pinned Y) 3, levelMap (SimplexCategory.δ (2 : Fin 4)) ω = y ∧
      levelMap (SimplexCategory.δ (1 : Fin 4)) ω = x ∧
      mapPoint (pinnedι Y) (edgeOf (pinned Y) ω 1 2) = levelMap (SimplexCategory.σ (0 : Fin 1))
        (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (mapPoint (pinnedι Y) x)) := by
  let z := levelMap (SimplexCategory.σ (1 : Fin 3)) (mapPoint (pinnedι Y) x)
  have hv : ∀ (v : Fin 4) (w : Fin 3), (SimplexCategory.σ (1 : Fin 3)).toOrderHom v = w →
      levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ v) z =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ w) (mapPoint (pinnedι Y) x) := fun v w e ↦
    IsPinned.levelMap_levelMap ((SimplexCategory.const_comp _ _ _).trans
      (congrArg (SimplexCategory.const _ _) e)) _
  obtain ⟨ω, hω, hωv⟩ := exists_pinned_point z
    ![levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) x, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) y,
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) x, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) x]
    fun v ↦ by
      fin_cases v
      · exact (levelMap_mapPoint _ _ x).symm.trans (hv 0 0 rfl).symm
      · exact (levelMap_mapPoint _ _ y).symm.trans
          ((congrArg _ hι).trans (hv 1 1 rfl).symm)
      · exact (levelMap_mapPoint _ _ x).symm.trans (hv 2 1 rfl).symm
      · exact (levelMap_mapPoint _ _ x).symm.trans (hv 3 2 rfl).symm
  have key : ∀ (θ : ⦋2⦌ ⟶ ⦋3⦌) (s : levelPoint (pinned Y) 2),
      θ ≫ SimplexCategory.σ (1 : Fin 3) = 𝟙 _ →
      mapPoint (pinnedι Y) s = mapPoint (pinnedι Y) x →
      (∀ v, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) (levelMap θ ω) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) s) → levelMap θ ω = s := by
    intro θ s hθ hs hv'
    refine pinned_point_ext ?_ hv'
    refine (levelMap_mapPoint _ θ ω).symm.trans ((congrArg (levelMap θ) hω).trans ?_)
    refine (IsPinned.levelMap_levelMap hθ (mapPoint (pinnedι Y) x)).trans (Eq.trans ?_ hs.symm)
    exact congrArg (fun g ↦ (g.app (op ⦋0⦌)).app (op ⦋0⦌) (mapPoint (pinnedι Y) x))
      (Y.map_id (op ⦋2⦌))
  have vert : ∀ (θ : ⦋2⦌ ⟶ ⦋3⦌) (v : Fin 3) (w : Fin 4), θ.toOrderHom v = w →
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) (levelMap θ ω) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ w) ω := fun θ v w e ↦
    IsPinned.levelMap_levelMap ((SimplexCategory.const_comp _ _ _).trans
      (congrArg (SimplexCategory.const _ _) e)) _
  have hxy : ∀ (v : Fin 2) (w : Fin 3), (SimplexCategory.δ (1 : Fin 3)).toOrderHom v = w →
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ w) x =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ w) y := fun v w e ↦ by
    have h := congrArg (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)) hδ
    have hc : SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.δ (1 : Fin 3) =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ w :=
      (SimplexCategory.const_comp _ _ _).trans (congrArg (SimplexCategory.const _ _) e)
    rwa [IsPinned.levelMap_levelMap hc, IsPinned.levelMap_levelMap hc, eq_comm] at h
  refine ⟨ω, key _ y (by decide) hι fun v ↦ ?_, key _ x (by decide) rfl fun v ↦ ?_, ?_⟩
  · fin_cases v
    · exact (vert _ 0 0 rfl).trans ((hωv 0).trans (hxy 0 0 rfl))
    · exact (vert _ 1 1 rfl).trans (hωv 1)
    · exact (vert _ 2 3 rfl).trans ((hωv 3).trans (hxy 1 2 rfl))
  · fin_cases v
    · exact (vert _ 0 0 rfl).trans (hωv 0)
    · exact (vert _ 1 2 rfl).trans (hωv 2)
    · exact (vert _ 2 3 rfl).trans (hωv 3)
  · refine (IsPinned.mapPoint_edgeOf _ ω 1 2).trans
      ((congrArg (fun s ↦ edgeOf Y s 1 2) hω).trans ?_)
    refine (IsPinned.levelMap_levelMap rfl _).trans (IsPinned.levelMap_levelMap ?_ _).symm
    decide

variable (φ : Y ⟶ Y₁) {hr : ∀ a, IsSegalSpace (Y.obj a)}
  {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  {hr₁ : ∀ a, IsSegalSpace (Y₁.obj a)} {hc₁ : ∀ b, IsSegalSpace (Y₁ ⋙ (evaluation _ _).obj b)}

/-- **Factors of a cell over a pinned triangle.** A cell out of an endomorphism over the long
side of a pinned triangle gives one out of the composite of the short sides, over the composite
of the short sides of a second triangle with the same image and long side. -/
theorem exists_factor_of_triangles {a b : MarkedBicat (isMarked_pinned hr hc)}
    {k : (pinnedMarkMap φ hr hc hr₁ hc₁).obj a ⟶ (pinnedMarkMap φ hr hc hr₁ hc₁).obj b}
    {h : (pinnedMarkMap φ hr hc hr₁ hc₁).obj b ⟶ (pinnedMarkMap φ hr hc hr₁ hc₁).obj a}
    {e : a ⟶ a} (t : levelPoint (pinned Y) 2) (x : levelPoint (pinned Y₁) 2)
    (hι : mapPoint (pinnedι Y₁) (mapPoint (pinnedMap φ) t) = mapPoint (pinnedι Y₁) x)
    (hδ : levelMap (SimplexCategory.δ (1 : Fin 3)) (mapPoint (pinnedMap φ) t) =
      levelMap (SimplexCategory.δ (1 : Fin 3)) x)
    (κ : (isMarked_pinned hr hc).isPinned.Cell (edgeOf (pinned Y) t 0 2) e.edge) [IsIso κ]
    (lam : (isMarked_pinned hr₁ hc₁).isPinned.Cell x (filler k h)) [IsIso lam]
    {j : (pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.map e ⟶ k ≫ h}
    (hx : levelMap (SimplexCategory.δ (1 : Fin 3)) x =
      edgeOf (pinned Y₁) (mapPoint (pinnedMap φ) t) 0 2)
    (hq : levelMap (SimplexCategory.δ (1 : Fin 3)) (filler k h) = (compArr k h).edge)
    (hj : (pinnedMarkMap φ hr hc hr₁ hc₁).toArr κ ≫ j =
      (isMarked_pinned hr₁ hc₁).isPinned.face _ hx hq lam)
    (φ₀ : e ⟶ 𝟙 a) {ε : k ≫ h ⟶ 𝟙 _}
    (hφ₀ : (pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.map₂ φ₀ =
      j ≫ ε ≫ ((pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.mapId a).inv) :
    ∃ (m : MarkedBicat (isMarked_pinned hr hc)) (f : a ⟶ m) (g : m ⟶ a)
      (v : (pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.obj m ⟶
        (pinnedMarkMap φ hr hc hr₁ hc₁).obj b)
      (γ : (pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.map f ≫ v ≅ k)
      (δ : (pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.map g ≅ v ≫ h)
      (ψ : f ≫ g ⟶ 𝟙 a),
      f.edge = edgeOf (pinned Y) t 0 1 ∧ IsInvertible v ∧
      (pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.map₂ ψ =
        ((pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.mapComp f g).hom ≫
          Bicategory.whiskerLeft _ δ.hom ≫ (Bicategory.associator _ _ _).inv ≫
          Bicategory.whiskerRight γ.hom h ≫ ε ≫
          ((pinnedMarkMap φ hr hc hr₁ hc₁).pseudofunctor.mapId a).inv := by
  let H := isMarked_pinned hr hc
  let H' := isMarked_pinned hr₁ hc₁
  let F := pinnedMarkMap φ hr hc hr₁ hc₁
  obtain ⟨ω, hωy, hωx, hω⟩ := exists_pinned_tetrahedron hι hδ
  -- the short sides
  obtain ⟨mt₀, mt₂⟩ := markAt_eq_of_cell (h := H) (by decide : (0 : Fin 3) ≤ 2) κ
  let m : MarkedBicat H := ⟨markAt (pinnedMark Y) t 1⟩
  let f : a ⟶ m := ⟨edgeOf (pinned Y) t 0 1,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex t (by decide)).1).trans mt₀,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex t (by decide)).2⟩
  let g : m ⟶ a := ⟨edgeOf (pinned Y) t 1 2,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex t (by decide)).1,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex t (by decide)).2).trans mt₂⟩
  have : IsIso (show H.isPinned.Cell (edgeOf (pinned Y) t 0 1) f.edge from 𝟙 f.point) :=
    (inferInstance : IsIso (𝟙 f.point))
  have : IsIso (show H.isPinned.Cell (edgeOf (pinned Y) t 1 2) g.edge from 𝟙 g.point) :=
    (inferInstance : IsIso (𝟙 g.point))
  obtain ⟨v, γ, δ, ψ, hve, hψ⟩ := exists_factor_of_tetrahedron F (f := f) (g := g) (t := t)
    (show H.isPinned.Cell (edgeOf (pinned Y) t 0 1) f.edge from 𝟙 f.point)
    (show H.isPinned.Cell (edgeOf (pinned Y) t 1 2) g.edge from 𝟙 g.point)
    hωy hωx κ lam hx hq hj φ₀ hφ₀
  refine ⟨m, f, g, v, γ, δ, ψ, rfl, ?_, hψ⟩
  obtain ⟨w, ⟨i₁⟩, ⟨i₂⟩⟩ := exists_inverse_of_π₀_mk_eq_σ hr₁ hc₁ v _
    (congrArg SSet.π₀.mk ((congrArg (mapPoint (pinnedι Y₁)) hve).trans hω))
  exact ⟨w, ⟨(isoOfCell i₁).symm⟩, ⟨isoOfCell i₂⟩⟩

end FusionFieldTheory.CosliceTwo
