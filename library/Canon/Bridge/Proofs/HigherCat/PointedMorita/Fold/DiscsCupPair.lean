import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsCupEdge
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsEdgeCurve

/-!
# The two sides of a cup and the reversed points before the fold

When all vertices of a reversed pair lie in the lower set, the points of the reversed folded grids
are the pairs of edges in two copies, one for each sign. Over the vertex `1` of the cup these are
the two directions side by side, the downward one first with the tag of the negative sign.

## Main definitions

* `Canon.FoldGrid.cupSideCurve`
* `Canon.FoldGrid.reversedPairLabel`, `Canon.FoldGrid.reversedPairLabelAlong`

## Main results

* `Canon.FoldGrid.afterValue_cupSideCurve_iff`
* `Canon.FoldGrid.reversedPairLabelAlong_comp_signFold`
* `Canon.FoldGrid.rideOver_cupSideCurve`
-/

open CategoryTheory Opposite Simplicial

universe u

noncomputable section

namespace Canon.FoldGrid

open MultiSimplex Planar

/-- The two directions side by side, downward first, with the tags of their signs. -/
abbrev cupSideCurve : Curve (SegalGamma.mk 1) (SegalGamma.mk 2) ⦋0⦌ :=
  Curve.pair false (sideTag false) (sideTag true)

/-- The two sides of the cup folded are the cup restricted to its target. -/
def cupSideRestricts : Curve.Restricts (cupSideCurve.push signFold) cupCurve
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _) where
  under := id
  vertex_eq t := by fin_cases t <;> rfl
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by fin_cases t <;> exact SegalGamma.Hom.ext (funext fun c ↦ by fin_cases c; rfl)
  order _ _ h := Or.inl h
  cover s _ h := ⟨s, rfl, Subsingleton.elim (α := Fin 1) _ _⟩

variable {l : SimplexCategory} {ξ : l ⟶ ⦋0⦌} {j : ℕ} {c : Fin 1}

theorem card_cupSideCurve (ξ : l ⟶ ⦋0⦌) :
    cupSideCurve.card ξ = cupCurve.card (ξ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :=
  ((congrArg cupSideCurve.card (Category.comp_id ξ).symm).trans
    ((Curve.Restricts.ofPush cupSideCurve signFold).card_eq ξ).symm).trans
      (cupSideRestricts.card_eq ξ)

/-- The lifts of the two sides are those of the cup, visit by visit. -/
theorem idx_enum_cupSideCurve (ξ : l ⟶ ⦋0⦌) (i : Fin (cupSideCurve.card ξ)) :
    ((cupSideCurve.enum ξ i).idx : ℕ) =
      (cupCurve.enum _ (Fin.cast (card_cupSideCurve ξ) i)).idx := by
  have h₂ := (Curve.Restricts.ofPush cupSideCurve signFold).card_eq ξ
  let i' : Fin ((cupSideCurve.push signFold).card ξ) :=
    Fin.cast (((congrArg cupSideCurve.card (Category.comp_id ξ)).symm).trans h₂.symm) i
  have e₁ := (Curve.Restricts.ofPush cupSideCurve signFold).enum_eq ξ i'
  have e₂ := cupSideRestricts.enum_eq ξ i'
  have key : ∀ (ζ : l ⟶ ⦋0⦌) (h : ζ = ξ) (k : Fin (cupSideCurve.card ζ)), (k : ℕ) = i →
      ((cupSideCurve.enum ζ k).idx : ℕ) = (cupSideCurve.enum ξ i).idx := by
    rintro ζ rfl k hk
    rw [Fin.ext hk]
  refine (key _ (Category.comp_id ξ)
    (Fin.cast ((Curve.Restricts.ofPush cupSideCurve signFold).card_eq ξ) i') rfl).symm.trans ?_
  rw [e₁]
  refine Eq.trans ?_ (congrArg (fun x : cupCurve.Point _ ↦ (x.idx : ℕ)) e₂).symm
  rfl

/-- The copy of a cell of the two sides is that of its side. -/
theorem side_of_afterValue_cupSideCurve {d : Fin 2} {t : Fin l.len}
    (h : cupSideCurve.afterValue ξ j c = some (d, t)) :
    d = if j ≤ cupSize (ξ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) then 1 else 0 := by
  unfold Curve.afterValue at h
  split_ifs at h with hj
  obtain ⟨i, -, hi⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e, he, h'⟩ := Option.map_eq_some_iff.1 hi
  obtain ⟨rfl, -⟩ := Prod.ext_iff.1 h'
  have hidx := idx_enum_cupSideCurve ξ ⟨j - 1, by omega⟩
  have hK := card_cupCurve (ξ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
  have hcard := card_cupSideCurve ξ
  have hf := enum_cupCurve (ξ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ⟨j - 1, by omega⟩
  rw [show Fin.cast (card_cupSideCurve ξ) ⟨j - 1, _⟩ = Fin.cast hK.symm ⟨j - 1, by omega⟩ from rfl,
    hf] at hidx
  have hp := cupPoint_val (ξ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ⟨j - 1, by omega⟩
  generalize cupSideCurve.enum ξ ⟨j - 1, _⟩ = x at he hidx
  obtain ⟨⟨v, hv⟩, z, hz⟩ := x
  change v = _ at hidx
  simp only at hp
  by_cases hle : j ≤ cupSize (ξ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
  · obtain rfl : v = 0 := by omega
    rw [if_pos hle]
    exact (Option.some.inj he).symm
  · obtain rfl : v = 1 := by omega
    rw [if_neg hle]
    exact (Option.some.inj he).symm

/-- **The values of the two sides of the cup**: those of the cup, in the copy of the side. -/
theorem afterValue_cupSideCurve_iff {d : Fin 2} {t : Fin l.len} :
    cupSideCurve.afterValue ξ j c = some (d, t) ↔
      cupCurve.afterValue (ξ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) j c = some ((0 : Fin 1), t) ∧
        d = if j ≤ cupSize (ξ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) then 1 else 0 := by
  have h₂ : (cupSideCurve.push signFold).afterValue ξ j c =
      (cupSideCurve.afterValue ξ j c).map fun d ↦ ((0 : Fin 1), d.2) := by
    rw [(Curve.Restricts.ofPush cupSideCurve signFold).afterValue_eq, Category.comp_id]
    cases hv : cupSideCurve.afterValue ξ j c with
    | none => exact (congrArg (Option.bind · _) hv).trans rfl
    | some w => exact (congrArg (Option.bind · _) hv).trans rfl
  have h₁ : (cupSideCurve.push signFold).afterValue ξ j c =
      cupCurve.afterValue (ξ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) j c := by
    rw [cupSideRestricts.afterValue_eq]
    cases hv : cupCurve.afterValue (ξ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) j c with
    | none => exact (congrArg (Option.bind · _) hv).trans rfl
    | some w => exact (congrArg (Option.bind · _) hv).trans rfl
  rw [← h₁, h₂]
  refine ⟨fun h ↦ ⟨congrArg (Option.map _) h, side_of_afterValue_cupSideCurve h⟩,
    fun ⟨h, hd⟩ ↦ ?_⟩
  obtain ⟨⟨d', t'⟩, h', e⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 e
  rw [h', hd, side_of_afterValue_cupSideCurve h']

variable {k k₀ k' : MultiSimplex 2} {r : k ⟶ k₀} {d : Fin 2} {a : k d ⟶ ⦋1⦌} {g : k' ⟶ k}
  {a' : k' d ⟶ ⦋0⦌}

/-- **A cell of the two sides folds as that of the cup, to the copy of its side.** -/
theorem folds_cupSideCurve_iff (sq : a' ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = g d ≫ a)
    (z : Over k')
    (j' : MultiSimplex.Cell ((piOver (rideFamily cupSideCurve (g ≫ r) d a')).obj z).left)
    (j : MultiSimplex.Cell ((piOver (rideFamily cupCurve r d a)).obj ((Over.map g).obj z)).left)
    (hj : ∀ i, (j' i : ℕ) = j i) (b : Fin 2) (t : MultiSimplex.Cell z.left) :
    Folds cupSideCurve (g ≫ r) d a' z (0 : Fin 1) j' (b, t) ↔
      Folds cupCurve r d a ((Over.map g).obj z) (0 : Fin 1) j ((0 : Fin 1), t) ∧
        b = if (j d : ℕ) ≤ cupSize (((Over.map g).obj z).hom d ≫ a) then 1 else 0 := by
  have hξ : (z.hom d ≫ a') ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 =
      ((Over.map g).obj z).hom d ≫ a := by
    rw [Category.assoc, sq, ← Category.assoc]
    rfl
  unfold Folds
  rw [afterValue_cupSideCurve_iff, hj d, hξ]
  simp only [hj]
  exact ⟨fun ⟨⟨h₁, h₃⟩, h₂⟩ ↦ ⟨⟨h₁, h₂⟩, h₃⟩, fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨⟨h₁, h₃⟩, h₂⟩⟩

/-- The lines of the two sides are those of the cup restricted to its target. -/
theorem rideOver_cupSideCurve (sq : a' ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = g d ≫ a) :
    rideOver cupSideCurve (g ≫ r) d a' = (Over.map g).op ⋙ rideOver cupCurve r d a := by
  have e₁ := rideOver_restricts (h := g) (r := r) (g₀ := 𝟙 k₀) (a := a) (a' := a') cupSideRestricts
    sq rfl
  have e₂ := rideOver_restricts (h := 𝟙 k') (r := g ≫ r) (g₀ := 𝟙 k₀) (a := a') (a' := a')
    (Curve.Restricts.ofPush cupSideCurve signFold)
    ((Category.comp_id _).trans (Category.id_comp _).symm) rfl
  rw [Category.comp_id] at e₁
  rw [Category.id_comp, Category.comp_id, e₁] at e₂
  simp only [Over.mapId_eq] at e₂
  exact (e₂.symm.trans rfl)

section

variable (U : LowerSet (∀ i, Fin (((revAll 2).obj k i).len + 1)))

theorem mem_inner_reversedGrids (hU : ∀ x, x ∈ U) (c : (Over k)ᵒᵖ)
    (q : ((reversedGrids U).obj c).Cell) : q.1 ∈ ((reversedGrids U).obj c).inner :=
  mem_inner_of_forall U hU ((Over.post (revAll 2)).op.obj c) q

/-- The points onto two copies of the renumbered pairs of edges, by their signs. -/
def reversedPairLabel (hU : ∀ x, x ∈ U) :
    reversedGrids U ⋙ count ⟶ (Over.forget k).op ⋙ levelIndex (SegalGamma.mk 2) 2 :=
  signedPointsTo (reversedGrids U) ((Over.forget k).op ⋙ SegalGamma.ofSimplices 2) (reversedEdge U)
    (fun f q ↦ map_reversedEdge U f ((Over.post (revAll 2)).op.map f) rfl q)
    (mem_inner_reversedGrids U hU)

theorem mem_inner_reversedGrids_map (g : k' ⟶ k)
    (hU : ∀ x, x ∈ pullLower U ((revAll 2).map g)) (c : (Over k')ᵒᵖ)
    (q : (((Over.map g).op ⋙ reversedGrids U).obj c).Cell) :
    q.1 ∈ (((Over.map g).op ⋙ reversedGrids U).obj c).inner := by
  refine (mem_inner_iff (c := Over.mk ((revAll 2).map (c.unop.hom ≫ g)))
    (q : (lowerGrid U _).Cell)).2 ?_
  have key : ∀ (h : (revAll 2).obj c.unop.left ⟶ (revAll 2).obj k),
      h = (revAll 2).map c.unop.hom ≫ (revAll 2).map g →
        ∀ γ : Fin (∏ i, ((revAll 2).obj c.unop.left i).len), high (Over.mk h) γ ∈ U := by
    rintro _ rfl γ
    exact hU (high (Over.mk ((revAll 2).map c.unop.hom)) γ)
  exact key _ ((revAll 2).map_comp c.unop.hom g) _

/-- The points of the grids of a pulled back pair onto two copies of the renumbered pairs of
edges, by their signs. -/
def reversedPairLabelAlong (g : k' ⟶ k) (hU : ∀ x, x ∈ pullLower U ((revAll 2).map g)) :
    (Over.map g).op ⋙ reversedGrids U ⋙ count ⟶
      (Over.forget k').op ⋙ levelIndex (SegalGamma.mk 2) 2 :=
  signedPointsTo ((Over.map g).op ⋙ reversedGrids U)
    ((Over.forget k').op ⋙ SegalGamma.ofSimplices 2)
    (fun c ↦ reversedEdge U ((Over.map g).op.obj c))
    (fun f q ↦ map_reversedEdge U ((Over.map g).op.map f)
      ((Over.post (revAll 2)).op.map ((Over.map g).op.map f)) rfl q)
    (mem_inner_reversedGrids_map U g hU)

/-- **The fold of the two copies folds the points onto the renumbered edges.** -/
theorem reversedPairLabelAlong_comp_signFold (g : k' ⟶ k)
    (hU : ∀ x, x ∈ pullLower U ((revAll 2).map g)) (c : (Over k')ᵒᵖ) :
    (reversedPairLabelAlong U g hU).app c ≫ levelPush signFold c.unop.left =
      (reversedEdges U).app ((Over.map g).op.obj c) ≫ SegalGamma.oneSmashInv _ := by
  refine Eq.trans ?_ (signedPointsTo_comp_signFold ((Over.map g).op ⋙ reversedGrids U)
    ((Over.forget k').op ⋙ SegalGamma.ofSimplices 2)
    (fun c ↦ reversedEdge U ((Over.map g).op.obj c))
    (fun f q ↦ map_reversedEdge U ((Over.map g).op.map f)
      ((Over.post (revAll 2)).op.map ((Over.map g).op.map f)) rfl q)
    (mem_inner_reversedGrids_map U g hU) c)
  rw [levelPush, CategoryTheory.Functor.map_id]
  rfl

end

end Canon.FoldGrid
