import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Sides

/-!
# Moving pins along idle rows

The pin of either end column of a row which is idle in the middle direction gives one of the other
column, so that the pinned row is idle.  Two pinned edges over one edge with the same pin at the
end differ by an invertible 1-morphism at the start.

## Main results

* `CobordismGeneral.Exchange.exists_pinned_idle`: the pins of an idle row.
* `CobordismGeneral.Exchange.exists_iso_twist`: two pins of the start.
-/

universe w v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

section Idle

variable {Y : SimplicialObject (SimplicialObject SSet.{w})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  {b : ℕ}

include hrows in
/-- A pin of either end column of a row in the component of a
degenerate one gives a pinned row in the component of a degenerate one, with one mark. -/
theorem exists_pinned_idle (e : ((Y _⦋1⦌) _⦋b⦌) _⦋0⦌) {u : ((Y _⦋0⦌) _⦋b⦌) _⦋0⦌}
    (he : SSet.π₀.mk e = SSet.π₀.mk (faceAt (SimplexCategory.σ (0 : Fin 1)) u)) (i : Fin 2)
    (c : ((pinned Y _⦋0⦌) _⦋b⦌) _⦋0⦌) (hc : imageAt (pinnedι Y) c = columnAt i e) :
    ∃ (T : ((pinned Y _⦋1⦌) _⦋b⦌) _⦋0⦌) (c' : ((pinned Y _⦋0⦌) _⦋b⦌) _⦋0⦌),
      imageAt (pinnedι Y) T = e ∧ columnAt i T = c ∧
        (∀ v, columnMark (columnAt v T) = columnMark c) ∧
        SSet.π₀.mk T = SSet.π₀.mk (faceAt (SimplexCategory.σ (0 : Fin 1)) c') := by
  have : SSet.KanComplex ((Y _⦋1⦌) _⦋b⦌) := (hrows _).kanComplex_obj _
  obtain ⟨P⟩ := nonempty_edge_of_π₀_mk_eq _ he
  have hend : ∀ v, columnAt v (faceAt (SimplexCategory.σ (0 : Fin 1)) u) = u := fun v =>
    (columnAt_faceAt _ v u).trans (columnAt_self _ u)
  obtain ⟨γ, hγ, hγ₁, -, hmark⟩ := exists_path_lift hrows 1 (columnAt i P.edge) c
    ((SSet.δ_naturality_apply _ 1 P.edge).symm.trans
      ((congrArg (columnAt i) P.src_eq).trans hc.symm))
  let c' := ((pinned Y _⦋0⦌) _⦋b⦌).δ 0 γ
  have hc' : imageAt (pinnedι Y) c' = u :=
    (SSet.δ_naturality_apply _ 0 γ).trans ((congrArg _ hγ).trans
      ((SSet.δ_naturality_apply _ 0 P.edge).symm.trans ((congrArg (columnAt i) P.tgt_eq).trans
        (hend i))))
  choose p hp hp₁ hpm hpδ using fun v => exists_path_lift hrows 0 (columnAt v P.edge) c'
    ((SSet.δ_naturality_apply _ 0 P.edge).symm.trans ((congrArg (columnAt v) P.tgt_eq).trans
      ((hend v).trans hc'.symm)))
  let p' := Function.update p i γ
  have hp' : ∀ v, imageAt (pinnedι Y) (p' v) = columnAt v P.edge ∧
      ((pinned Y _⦋0⦌) _⦋b⦌).δ 0 (p' v) = c' ∧
      columnMark (((pinned Y _⦋0⦌) _⦋b⦌).δ 1 (p' v)) = columnMark c := fun v => by
    by_cases hv : v = i
    · subst hv
      simp only [p', Function.update_self]
      exact ⟨hγ, rfl, hmark 1⟩
    · simp only [p', Function.update_of_ne hv]
      exact ⟨hp v, hp₁ v, (hpδ v 1).trans (hmark 0)⟩
  obtain ⟨Γ, hΓ, hΓc⟩ := exists_pinned_columns (a := op ⦋1⦌) (b := op ⦋b⦌) P.edge p'
    fun v => (hp' v).1
  have hcol : ∀ v, columnAt v (((pinned Y _⦋1⦌) _⦋b⦌).δ 1 Γ) =
      ((pinned Y _⦋0⦌) _⦋b⦌).δ 1 (p' v) := fun v =>
    (SSet.δ_naturality_apply _ 1 Γ).trans (congrArg _ (hΓc v))
  refine ⟨((pinned Y _⦋1⦌) _⦋b⦌).δ 1 Γ, c', (SSet.δ_naturality_apply _ 1 Γ).trans
      ((congrArg _ hΓ).trans P.src_eq), (hcol i).trans ?_,
    fun v => (congrArg columnMark (hcol v)).trans (hp' v).2.2,
    SSet.π₀.sound (SSet.Edge.mk Γ rfl ?_)⟩
  · simp only [p', Function.update_self]
    exact hγ₁
  · refine pinned_columns_ext ?_ fun v => ?_
    · exact (SSet.δ_naturality_apply _ 0 Γ).trans ((congrArg _ hΓ).trans (P.tgt_eq.trans
        ((congrArg (faceAt _) hc').symm.trans (faceAt_imageAt _ _ c'))))
    · exact (SSet.δ_naturality_apply _ 0 Γ).trans ((congrArg _ (hΓc v)).trans
        ((hp' v).2.1.trans ((columnAt_faceAt _ v c').trans (columnAt_self _ c')).symm))

end Idle

variable {K : Type u} [Category.{v} K] {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})}
  {hY : IsSegalFamily Y} {k : K} {x y : ShapeBicat hY k}

/-- The long edge of a triangle is the composite of the short ones. -/
theorem nonempty_iso_comp_of_triangle {z : ShapeBicat hY k} (T : levelPoint (pinned (Y.obj k)) 2)
    {f : x ⟶ y} {g : y ⟶ z} {l : x ⟶ z} (hf : edgeOf _ T 0 1 = f.edge)
    (hg : edgeOf _ T 1 2 = g.edge) (hl : edgeOf _ T 0 2 = l.edge) : Nonempty (l ≅ f ≫ g) := by
  let h := isMarked_shape hY k
  let cf : h.isPinned.Cell (edgeOf _ T 0 1) f.edge := eqToHom (congrArg HoPoint.mk hf)
  let cg : h.isPinned.Cell (edgeOf _ T 1 2) g.edge := eqToHom (congrArg HoPoint.mk hg)
  have := isIso_bracket (hij := (by decide : (0 : Fin 3) ≤ 1))
    (hjk := (by decide : (1 : Fin 3) ≤ 2)) cf cg
  exact ⟨isoOfCell (eqToIso (congrArg HoPoint.mk hl).symm ≪≫
    asIso (bracket (i := 0) (j := 1) (k := 2) _ _ cf cg))⟩

/-- **Two pins of the start.** Two pinned edges over one edge with the same pin at the end differ
by an invertible 1-morphism at the start. -/
theorem exists_iso_twist {f f' : x ⟶ y}
    (he : mapPoint (pinnedι (Y.obj k)) f.edge = mapPoint (pinnedι (Y.obj k)) f'.edge)
    (hend : columnAt 1 f.edge = columnAt 1 f'.edge) :
    ∃ (ε ε' : x ⟶ x) (_ : ε ≫ ε' ≅ 𝟙 x) (_ : ε' ≫ ε ≅ 𝟙 x), Nonempty (f' ≅ ε ≫ f) := by
  let e := mapPoint (pinnedι (Y.obj k)) f.edge
  let θ : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ (0 : Fin 2)
  let c : Fin 3 → levelPoint (pinned (Y.obj k)) 0 :=
    ![columnAt 0 f'.edge, columnAt 0 f.edge, columnAt 1 f.edge]
  obtain ⟨T, hT, hTc⟩ := exists_pinned_columns (a := op ⦋2⦌) (b := op ⦋0⦌)
    (levelMap θ e) c fun v => by
      refine Eq.trans ?_ (columnAt_faceAt θ v e).symm
      fin_cases v
      · exact (columnAt_imageAt _ _ f'.edge).symm.trans (congrArg (columnAt 0) he.symm)
      · exact (columnAt_imageAt _ _ f.edge).symm
      · exact (columnAt_imageAt _ _ f.edge).symm
  have edgeCol : ∀ {i j : Fin 3}, i ≤ j → ∀ v : Fin 2,
      columnAt v (edgeOf _ T i j) = c (![i, j] v) := fun {i j} hij v => by
    refine ((columnAt_faceAt _ v T).trans (congrArg (fun w => columnAt w T) ?_)).trans (hTc _)
    fin_cases v <;> simp [SimplexCategory.mkOfLe, sup_of_le_right hij]
  have edgeMap : ∀ {i j : Fin 3}, mapPoint (pinnedι (Y.obj k)) (edgeOf _ T i j) =
      edgeOf _ (levelMap θ e) i j := fun {i j} =>
    (IsPinned.mapPoint_edgeOf (pinnedι (Y.obj k)) T i j).trans
      (congrArg (fun w => edgeOf _ w i j) hT)
  have h02 : edgeOf _ T 0 2 = f'.edge := by
    refine pinned_columns_ext ?_ fun v => (edgeCol (by decide) v).trans ?_
    · exact edgeMap.trans ((IsPinned.levelMap_levelMap (ψ := 𝟙 _) (by decide) e).trans
        ((show levelMap (𝟙 (⦋1⦌ : SimplexCategory)) e = e by simp [levelMap]).trans he))
    · fin_cases v
      exacts [rfl, hend]
  have h12 : edgeOf _ T 1 2 = f.edge := by
    refine pinned_columns_ext ?_ fun v => (edgeCol (by decide) v).trans ?_
    · exact edgeMap.trans ((IsPinned.levelMap_levelMap (ψ := 𝟙 _) (by decide) e).trans
        (show levelMap (𝟙 (⦋1⦌ : SimplexCategory)) e = e by simp [levelMap]))
    · fin_cases v <;> rfl
  have mark : ∀ g : x ⟶ y, columnMark (columnAt 0 g.edge) = x.mark := fun g =>
    (congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark (Y.obj k)) (levelMap φ g.edge))
      (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2))).trans
        g.start_eq
  let ε : x ⟶ x :=
    { edge := edgeOf _ T 0 1
      start_eq := ((congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ =>
        markOf (pinnedMark (Y.obj k)) (levelMap φ (edgeOf _ T 0 1)))
        (by decide : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans
          (congrArg columnMark (edgeCol (by decide) 0))).trans (mark f')
      end_eq := ((congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ =>
        markOf (pinnedMark (Y.obj k)) (levelMap φ (edgeOf _ T 0 1)))
        (by decide : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).trans
          (congrArg columnMark (edgeCol (by decide) 1))).trans (mark f) }
  obtain ⟨ε', ⟨l⟩, ⟨r⟩⟩ := exists_inverse_of_π₀_mk_eq_σ (hY.row k) (hY.column k) ε
    (columnAt 0 e) (congrArg SSet.π₀.mk (edgeMap.trans
      ((IsPinned.levelMap_levelMap rfl e).trans (IsPinned.levelMap_levelMap (by decide) e).symm)))
  exact ⟨ε, ε', isoOfCell l, isoOfCell r, nonempty_iso_comp_of_triangle T rfl h12 h02⟩

end CobordismGeneral.Exchange
