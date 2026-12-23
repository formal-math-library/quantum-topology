/-
Loops of pinned edges with other pins.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.FusionFieldTheory.Proofs.Boundary.TriangleLoops

/-!
# Loops of pinned edges with other pins

Two lifts of one family of edges to pinned edges, with constant pins at the ends, differ at each
end by the pinned edge over the degenerate one between their pins, which is invertible. So along
one comparison the cells of their loops are conjugate by these two 1-morphisms.

## Main results

* `FusionFieldTheory.Boundary.exists_conj_of_repinned`: **the conjugation.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {S : SSet.{0}}

/-- The operators of levels commute with taking vertices of families. -/
theorem map_app_vertexApp {X : SimplicialObject (SimplicialObject SSet.{0})} {n n' : ℕ}
    (θ : ⦋n'⦌ ⟶ ⦋n⦌) (v : Fin (n' + 1)) :
    (X.map θ.op).app (op ⦋0⦌) ≫ vertexApp X (op ⦋n'⦌) (op ⦋0⦌) v =
      vertexApp X (op ⦋n⦌) (op ⦋0⦌) (θ.toOrderHom v) := by
  refine (congrArg (fun t ↦ t.app (op ⦋0⦌)) ((X.map_comp θ.op
    (SimplexCategory.const ⦋0⦌ ⦋n'⦌ v).op).symm.trans (congrArg (fun α ↦ X.map α) ?_)))
  rw [← op_comp, SimplexCategory.const_comp]

/-- A family of edges degenerate to triangles lifts with given pins at the three vertices. -/
theorem exists_pinned_triangles (m : S ⟶ (Y _⦋1⦌) _⦋0⦌) {x : Fin 2 → levelPoint Y 0}
    (hm : ∀ v : Fin 2, m ≫ vertexApp Y (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (x v)) (θ : ⦋2⦌ ⟶ ⦋1⦌)
    (z : Fin 3 → levelPoint (pinned Y) 0)
    (hz : ∀ v, mapPoint (pinnedι Y) (z v) = x (θ.toOrderHom v)) :
    ∃ T : S ⟶ (pinned Y _⦋2⦌) _⦋0⦌,
      ∀ (α : ⦋1⦌ ⟶ ⦋2⦌) (m' : S ⟶ (Y _⦋1⦌) _⦋0⦌) (Φ : S ⟶ (pinned Y _⦋1⦌) _⦋0⦌),
        Φ ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) = m' →
        m ≫ (Y.map (α ≫ θ).op).app (op ⦋0⦌) = m' →
        (∀ v : Fin 2,
          Φ ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (z (α.toOrderHom v))) →
        T ≫ ((pinned Y).map α.op).app (op ⦋0⦌) = Φ := by
  obtain ⟨T, hT, hTv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋2⦌) (b := op ⦋0⦌)
    (m ≫ (Y.map θ.op).app (op ⦋0⦌)) (fun v : Fin 3 ↦ (SSet.const (z v) : S ⟶ _)) fun v ↦ by
      rw [Category.assoc, map_app_vertexApp, hm]
      exact (SSet.const_comp _ _).trans (congrArg SSet.const (hz v))
  refine ⟨T, fun α m' Φ hΦ hm' hv ↦ pinned_hom_ext ?_ fun v ↦ ?_⟩
  · rw [hΦ, ← hm', Category.assoc, show ((pinned Y).map α.op).app (op ⦋0⦌) ≫
        ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) =
          ((pinnedι Y).app (op ⦋2⦌)).app (op ⦋0⦌) ≫ (Y.map α.op).app (op ⦋0⦌) from
      congrArg (fun t ↦ t.app (op ⦋0⦌)) ((pinnedι Y).naturality α.op), reassoc_of% hT]
    refine congrArg (m ≫ ·) ?_
    rw [op_comp, Y.map_comp]
    rfl
  · rw [Category.assoc, map_app_vertexApp, hTv, hv]

variable {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  {a a' b b' : MarkedBicat (isMarked_pinned hrows hcols)}

/-- The arrow of a constant loop is that of the identity. -/
theorem map_constMap_pathArrow_const {Z : SimplicialObject SSet.{0}} (hZ : IsSegalSpace Z)
    (p : HoPoint hZ) :
    HoPoint.arrow (𝟙 p) =
      (pathArrow (SSet.const p.point : Δ[1] ⟶ Z _⦋0⦌)).map (constMap Z) := by
  have : SSet.KanComplex (Z _⦋0⦌) := hZ.1 0
  refine Eq.trans ?_ (congrArg (HoArrow.map (constMap Z)) (pathArrow_const p.point).symm)
  let q : HoPoint (isSegalSpace_const (Z _⦋0⦌)) := ⟨p.point⟩
  refine Eq.trans ?_ (HoPoint.arrow_map (hZ' := hZ) (constMap Z) (𝟙 q))
  rw [CategoryTheory.Functor.map_id, HoPoint.arrow_id, HoPoint.arrow_id]
  exact congrArg HoArrow.id (constMap_app_zero_apply Z p.point).symm

/-- **Loops with other pins.** For two lifts of one family with constant pins there are invertible
1-morphisms between the marks of their pins and one comparison along which the cells of the loops
of the two lifts are conjugate. -/
theorem exists_conj_of_repinned {m : S ⟶ (Y _⦋1⦌) _⦋0⦌}
    {Φ Ψ : S ⟶ (pinned Y _⦋1⦌) _⦋0⦌} {y y' : Fin 2 → levelPoint (pinned Y) 0}
    (hΦ : Φ ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) = m)
    (hΨ : Ψ ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) = m)
    (hy : ∀ v : Fin 2, Φ ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y v))
    (hy' : ∀ v : Fin 2, Ψ ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y' v))
    (s : S _⦋0⦌) {f : a ⟶ b} {f' : a' ⟶ b'} (hf : f.edge = Φ.app (op ⦋0⦌) s)
    (hf' : f'.edge = Ψ.app (op ⦋0⦌) s) :
    ∃ (D₀ : a ⟶ a') (D₁ : b ⟶ b') (κ : f ≫ D₁ ≅ D₀ ≫ f'),
      IsInvertible D₀ ∧ IsInvertible D₁ ∧
        ∀ (l : Δ[1] ⟶ S), (∀ i, intervalVertex i ≫ l = SSet.const s) →
          ∀ (φ : f ⟶ f) (φ' : f' ⟶ f'),
            HoPoint.arrow (p := f.point) (q := f.point) φ =
              (pathArrow (l ≫ Φ)).map (constMap (pinned Y _⦋1⦌)) →
            HoPoint.arrow (p := f'.point) (q := f'.point) φ' =
              (pathArrow (l ≫ Ψ)).map (constMap (pinned Y _⦋1⦌)) →
            φ ▷ D₁ ≫ κ.hom = κ.hom ≫ D₀ ◁ φ' := by
  -- the two ends of the family, and the pins over them
  let x : Fin 2 → levelPoint Y 0 := fun v ↦ mapPoint (pinnedι Y) (y v)
  have hι : ∀ (v : Fin 2), ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) ≫
      vertexApp Y (op ⦋1⦌) (op ⦋0⦌) v = vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) v ≫
        ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌) := fun v ↦
    (congrArg (fun t ↦ t.app (op ⦋0⦌))
      ((pinnedι Y).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)).symm
  have hm : ∀ v : Fin 2, m ≫ vertexApp Y (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (x v) := fun v ↦ by
    rw [← hΦ, Category.assoc, hι, reassoc_of% (hy v)]
    exact SSet.const_comp _ _
  have hx : ∀ v : Fin 2, mapPoint (pinnedι Y) (y' v) = x v := fun v ↦ by
    have e := hm v
    rw [← hΨ, Category.assoc, hι, reassoc_of% (hy' v), SSet.const_comp] at e
    exact (const_app_vertex (K := S) _ s).symm.trans
      ((congrArg (fun t ↦ t.app (op ⦋0⦌) s) e).trans (const_app_vertex _ s))
  have hend : ∀ {Φ : S ⟶ (pinned Y _⦋1⦌) _⦋0⦌} {y : Fin 2 → levelPoint (pinned Y) 0},
      (∀ v : Fin 2, Φ ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y v)) →
      startOf (Φ.app (op ⦋0⦌) s) = y 0 ∧ endOf (Φ.app (op ⦋0⦌) s) = y 1 := fun {Φ y} h ↦ by
    refine ⟨?_, ?_⟩
    · rw [startOf, show SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide]
      exact (congrArg (fun t ↦ t.app (op ⦋0⦌) s) (h 0)).trans (const_app_vertex _ s)
    · rw [endOf, show SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide]
      exact (congrArg (fun t ↦ t.app (op ⦋0⦌) s) (h 1)).trans (const_app_vertex _ s)
  have mf₀ : markOf (pinnedMark Y) (y 0) = a.mark := by
    rw [← (hend hy).1, ← hf, f.start_eq]
  have mf₁ : markOf (pinnedMark Y) (y 1) = b.mark := by
    rw [← (hend hy).2, ← hf, f.end_eq]
  have mf'₀ : markOf (pinnedMark Y) (y' 0) = a'.mark := by
    rw [← (hend hy').1, ← hf', f'.start_eq]
  have mf'₁ : markOf (pinnedMark Y) (y' 1) = b'.mark := by
    rw [← (hend hy').2, ← hf', f'.end_eq]
  -- the diagonal lift and the two families of triangles
  obtain ⟨Γ, hΓ, hΓv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋1⦌) (b := op ⦋0⦌) m
    (fun v : Fin 2 ↦ (SSet.const (![y 0, y' 1] v) : S ⟶ _))
    (Fin.forall_fin_two.2 ⟨(SSet.const_comp _ _).trans (hm 0).symm,
      ((SSet.const_comp _ _).trans (congrArg SSet.const (hx 1))).trans (hm 1).symm⟩)
  obtain ⟨p₀, p₀', -, -, hp₀, -⟩ := exists_equivalence_of_pins (hrows := hrows)
    (hcols := hcols) (a := a) (a' := a') (hx 0).symm
    mf₀ mf'₀
  obtain ⟨p₁, p₁', -, -, hp₁, -⟩ := exists_equivalence_of_pins (hrows := hrows)
    (hcols := hcols) (a := b) (a' := b') (hx 1).symm
    mf₁ mf'₁
  obtain ⟨T₁, hT₁⟩ := exists_pinned_triangles m hm (SimplexCategory.σ (1 : Fin 2))
    ![y 0, y 1, y' 1] fun v ↦ by fin_cases v; exacts [rfl, rfl, hx 1]
  obtain ⟨T₀, hT₀⟩ := exists_pinned_triangles m hm (SimplexCategory.σ (0 : Fin 2))
    ![y 0, y' 0, y' 1] fun v ↦ by fin_cases v; exacts [rfl, hx 0, hx 1]
  -- the constant sides
  have hcst : ∀ v : Fin 2, SimplexCategory.const ⦋1⦌ ⦋1⦌ v =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ v := by decide
  have side : ∀ (v : Fin 2) {q q' : levelPoint (pinned Y) 0} {D : levelPoint (pinned Y) 1},
      IsPinPath q q' D → mapPoint (pinnedι Y) q = x v →
      (SSet.const D : S ⟶ _) ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) =
          m ≫ (Y.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ v).op).app (op ⦋0⦌) ∧
        ∀ w : Fin 2, (SSet.const D : S ⟶ _) ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) w =
          SSet.const (![q, q'] w) := by
    intro v q q' D hD hq
    refine ⟨?_, Fin.forall_fin_two.2 ⟨(SSet.const_comp _ _).trans (congrArg SSet.const ?_),
      (SSet.const_comp _ _).trans (congrArg SSet.const ?_)⟩⟩
    · rw [hcst v, op_comp, Y.map_comp, NatTrans.comp_app, reassoc_of% (hm v), SSet.const_comp,
        SSet.const_comp]
      exact congrArg SSet.const (hD.1.trans (congrArg (levelMap _) hq))
    · exact (congrArg (levelMap · D) (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 =
        SimplexCategory.δ (1 : Fin 2))).trans hD.2.1
    · exact (congrArg (levelMap · D) (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 =
        SimplexCategory.δ (0 : Fin 2))).trans hD.2.2
  have hid : ∀ {α : ⦋1⦌ ⟶ ⦋1⦌}, α = 𝟙 _ → m ≫ (Y.map α.op).app (op ⦋0⦌) = m := fun h ↦ by
    rw [h, op_id, Y.map_id, NatTrans.id_app, Category.comp_id]
  have e₁₂ : T₁ ≫ ((pinned Y).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌) = Φ :=
    hT₁ _ _ _ hΦ (hid (by decide)) fun v ↦ (hy v).trans (by fin_cases v <;> rfl)
  have e₁₁ : T₁ ≫ ((pinned Y).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) = Γ :=
    hT₁ _ _ _ hΓ (hid (by decide)) fun v ↦ (hΓv v).trans (by fin_cases v <;> rfl)
  have e₁₀ : T₁ ≫ ((pinned Y).map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌) =
      SSet.const p₁.edge :=
    hT₁ _ _ _ (side 1 hp₁ rfl).1
      (congrArg (fun α : ⦋1⦌ ⟶ ⦋1⦌ ↦ m ≫ (Y.map α.op).app (op ⦋0⦌)) (by decide))
      fun v ↦ ((side 1 hp₁ rfl).2 v).trans (by fin_cases v <;> rfl)
  have e₀₂ : T₀ ≫ ((pinned Y).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌) =
      SSet.const p₀.edge :=
    hT₀ _ _ _ (side 0 hp₀ rfl).1
      (congrArg (fun α : ⦋1⦌ ⟶ ⦋1⦌ ↦ m ≫ (Y.map α.op).app (op ⦋0⦌)) (by decide))
      fun v ↦ ((side 0 hp₀ rfl).2 v).trans (by fin_cases v <;> rfl)
  have e₀₁ : T₀ ≫ ((pinned Y).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) = Γ :=
    hT₀ _ _ _ hΓ (hid (by decide)) fun v ↦ (hΓv v).trans (by fin_cases v <;> rfl)
  have e₀₀ : T₀ ≫ ((pinned Y).map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌) = Ψ :=
    hT₀ _ _ _ hΨ (hid (by decide)) fun v ↦ (hy' v).trans (by fin_cases v <;> rfl)
  let k : a ⟶ b' := ⟨Γ.app (op ⦋0⦌) s,
    (congrArg (markOf _) (hend hΓv).1).trans mf₀, (congrArg (markOf _) (hend hΓv).2).trans mf'₁⟩
  have edge : ∀ {T : S ⟶ (pinned Y _⦋2⦌) _⦋0⦌} {α : ⦋1⦌ ⟶ ⦋2⦌} {i j : Fin 3} {n : ℕ}
      {G : S ⟶ (pinned Y _⦋1⦌) _⦋0⦌}, T ≫ ((pinned Y).map α.op).app (op ⦋0⦌) = G →
      SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left = α →
      edgeOf (pinned Y) (T.app (op ⦋0⦌) s) i j = G.app (op ⦋0⦌) s := by
    rintro T α i j n G rfl rfl
    rfl
  have c : ∀ p : levelPoint (pinned Y) 1, (SSet.const p : S ⟶ _).app (op ⦋0⦌) s = p :=
    fun p ↦ const_app_vertex _ s
  obtain ⟨ι₁, h₁⟩ := exists_conj_of_triangleLoop (h := isMarked_pinned hrows hcols)
    (T₁.app (op ⦋0⦌) s) (f := f) (g := p₁) (k := k)
    (hf.trans (edge (n := 0) e₁₂ (by decide)).symm)
    ((c p₁.edge).symm.trans (edge (n := 0) e₁₀ (by decide)).symm)
    (edge (n := 0) e₁₁ (by decide)).symm
  obtain ⟨ι₀, h₀⟩ := exists_conj_of_triangleLoop (h := isMarked_pinned hrows hcols)
    (T₀.app (op ⦋0⦌) s) (f := p₀) (g := f') (k := k)
    ((c p₀.edge).symm.trans (edge (n := 0) e₀₂ (by decide)).symm)
    (hf'.trans (edge (n := 0) e₀₀ (by decide)).symm)
    (edge (n := 0) e₀₁ (by decide)).symm
  refine ⟨p₀, p₁, ι₁.symm ≪≫ ι₀,
    isInvertible_of_π₀_eq_degenerate hrows hcols p₀ (x 0) (congrArg SSet.π₀.mk hp₀.1),
    isInvertible_of_π₀_eq_degenerate hrows hcols p₁ (x 1) (congrArg SSet.π₀.mk hp₁.1),
    fun l hl φ φ' hφ hφ' ↦ ?_⟩
  have hpath : ∀ (T : S ⟶ (pinned Y _⦋2⦌) _⦋0⦌) (i : Fin 2),
      pathEnd (l ≫ T) i = T.app (op ⦋0⦌) s := fun T i ↦
    (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ T) (hl i)).trans (SSet.const_comp _ _)))).trans (SSet.yonedaEquiv_const _)
  obtain ⟨χ, hχ⟩ := HoPoint.exists_arrow_eq (hZ := (isMarked_pinned hrows hcols).isPinned.segal 1)
    ((pathArrow (l ≫ Γ)).map (constMap (pinned Y _⦋1⦌))) (p := k.point) (q := k.point)
    ((constMap_app_zero_apply _ _).trans ((congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Γ) (hl 0)).trans
        (SSet.const_comp _ _)))).trans (SSet.yonedaEquiv_const _)))
    ((constMap_app_zero_apply _ _).trans ((congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Γ) (hl 1)).trans
        (SSet.const_comp _ _)))).trans (SSet.yonedaEquiv_const _)))
  let E₀ : levelPoint (pinned Y) 1 := p₀.edge
  let E₁ : levelPoint (pinned Y) 1 := p₁.edge
  have hconst : ∀ p : levelPoint (pinned Y) 1,
      l ≫ (SSet.const p : S ⟶ _) = SSet.const p := fun p ↦ SSet.comp_const _ _
  have k₁ := h₁ (l ≫ T₁) (hpath T₁) φ (𝟙 p₁) χ (by rw [Category.assoc, e₁₂, hφ])
    (by
      rw [Category.assoc, e₁₀, hconst]
      exact map_constMap_pathArrow_const ((isMarked_pinned hrows hcols).isPinned.segal 1) ⟨E₁⟩)
    (by rw [Category.assoc, e₁₁, hχ])
  have k₀ := h₀ (l ≫ T₀) (hpath T₀) (𝟙 p₀) φ' χ
    (by
      rw [Category.assoc, e₀₂, hconst]
      exact map_constMap_pathArrow_const ((isMarked_pinned hrows hcols).isPinned.segal 1) ⟨E₀⟩)
    (by rw [Category.assoc, e₀₀, hφ']) (by rw [Category.assoc, e₀₁, hχ])
  rw [Bicategory.whiskerLeft_id, Category.comp_id] at k₁
  rw [Bicategory.id_whiskerRight, Category.id_comp] at k₀
  have hφ₁ : φ ▷ p₁ = ι₁.inv ≫ χ ≫ ι₁.hom := by rw [k₁, Iso.inv_hom_id_assoc]
  rw [Iso.trans_hom, Iso.symm_hom, hφ₁]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, k₀]

end FusionFieldTheory.Boundary
