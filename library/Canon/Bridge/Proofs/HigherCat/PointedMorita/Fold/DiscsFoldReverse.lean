import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldInert
import Mathlib.AlgebraicTopology.SimplexCategory.Rev

/-!
# Reversed foldings

Reversing the edges of both simplices turns a lower set of vertices into an upper one and
renumbers the pairs of edges. So the folded grids of a lower set of the reversed pair give
sections over the maps into a pair which vanish below an upper set; these send inert maps to
equivalences and commute with changes of the pair as the folded sections do.

## Main definitions

* `Canon.MultiSimplex.revAll`, `Canon.SegalGamma.revEdges`
* `Canon.FoldGrid.reversedSection`

## Main results

* `Canon.FoldGrid.preservesCocartesian_reversedSection`
* `Canon.FoldGrid.pullback_reversedSection`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplex

/-- The reversal of all indices of a multi-simplex. -/
def revAll (n : ℕ) : MultiSimplex n ⥤ MultiSimplex n where
  obj k i := SimplexCategory.rev.obj (k i)
  map f i := SimplexCategory.rev.map (f i)
  map_id _ := funext fun _ ↦ SimplexCategory.rev.map_id _
  map_comp _ _ := funext fun _ ↦ SimplexCategory.rev.map_comp _ _

theorem rev_map_val {a b : SimplexCategory} (θ : a ⟶ b) (x : Fin (a.len + 1)) :
    ((SimplexCategory.rev.map θ).toOrderHom x : ℕ) = b.len - (θ.toOrderHom x.rev : ℕ) := by
  show b.len + 1 - ((θ.toOrderHom x.rev : ℕ) + 1) = _
  omega

theorem isInert_revAll_map {n : ℕ} {k l : MultiSimplex n} {g : k ⟶ l} (hg : IsInert g) :
    IsInert ((revAll n).map g) := fun i j ↦ by
  let j' : Fin (k i).len := j
  have h := hg i j'.rev
  have h₁ := ((g i).toOrderHom j'.rev.succ).isLt
  show ((SimplexCategory.rev.map (g i)).toOrderHom j'.succ : ℕ) =
    ((SimplexCategory.rev.map (g i)).toOrderHom j'.castSucc : ℕ) + 1
  rw [rev_map_val, rev_map_val, Fin.rev_succ, Fin.rev_castSucc]
  omega

end MultiSimplex

namespace SegalGamma

/-- A tuple of edges with every edge reversed. -/
def revTuple {n : ℕ} (v : MultiSimplex n) :
    Fin (∏ i, ((MultiSimplex.revAll n).obj v i).len) ≃ Fin (∏ i, (v i).len) :=
  finPiFinEquiv.symm.trans ((Equiv.piCongrRight fun _ ↦ Fin.revPerm).trans finPiFinEquiv)

theorem symm_revTuple {n : ℕ} (v : MultiSimplex n)
    (β : Fin (∏ i, ((MultiSimplex.revAll n).obj v i).len)) (i : Fin n) :
    finPiFinEquiv.symm (revTuple v β) i = (finPiFinEquiv.symm β i).rev :=
  by exact congrFun (finPiFinEquiv.symm_apply_apply fun j ↦ (finPiFinEquiv.symm β j).rev) i

theorem covers_rev_iff {a b : SimplexCategory} (θ : a ⟶ b) (i : Fin a.len) (j : Fin b.len) :
    Covers (SimplexCategory.rev.map θ) i j ↔ Covers θ i.rev j.rev := by
  have h₁ := (θ.toOrderHom i.rev.castSucc).isLt
  have h₂ := (θ.toOrderHom i.rev.succ).isLt
  have := j.isLt
  show ((SimplexCategory.rev.map θ).toOrderHom i.castSucc : ℕ) ≤ j ∧
      (j : ℕ) < ((SimplexCategory.rev.map θ).toOrderHom i.succ : ℕ) ↔
    (θ.toOrderHom i.rev.castSucc : ℕ) ≤ j.rev ∧ (j.rev : ℕ) < θ.toOrderHom i.rev.succ
  rw [MultiSimplex.rev_map_val, MultiSimplex.rev_map_val, Fin.rev_succ, Fin.rev_castSucc,
    Fin.val_rev]
  omega

theorem revTuple_natural {n : ℕ} {a b : MultiSimplex n} (θ : a ⟶ b)
    (β : Fin (∏ i, ((MultiSimplex.revAll n).obj b i).len)) :
    ((ofSimplicesHom ((MultiSimplex.revAll n).map θ)).toFun β).map (revTuple a) =
      (ofSimplicesHom θ).toFun (revTuple b β) := by
  refine Option.ext fun γ ↦ ?_
  refine Option.map_eq_some_iff.trans (Iff.trans ?_ (ofSimplicesHom_eq_some_iff _ _ _).symm)
  constructor
  · rintro ⟨γ', h, rfl⟩ i
    rw [symm_revTuple, symm_revTuple]
    exact (covers_rev_iff _ _ _).1 ((ofSimplicesHom_eq_some_iff _ _ _).1 h i)
  · intro h
    refine ⟨(revTuple a).symm γ, (ofSimplicesHom_eq_some_iff _ _ _).2 fun i ↦ ?_,
      (revTuple a).apply_symm_apply γ⟩
    refine (covers_rev_iff _ _ _).2 ?_
    have e := symm_revTuple a ((revTuple a).symm γ) i
    rw [Equiv.apply_symm_apply] at e
    exact Eq.mp (congrArg₂ (Covers (θ i)) e (symm_revTuple b β i)) (h i)

/-- Reversing the edges renumbers the tuples of edges, naturally. -/
noncomputable def revEdges (n : ℕ) :
    (MultiSimplex.revAll n).op ⋙ ofSimplices n ⟶ ofSimplices n where
  app v := ⟨fun β ↦ some (revTuple v.unop β)⟩
  naturality a b f := Hom.ext (funext fun β ↦ by
    show ((ofSimplicesHom ((MultiSimplex.revAll n).map f.unop)).toFun β).bind
        (fun γ ↦ some (revTuple b.unop γ)) =
      (some (revTuple a.unop β)).bind (ofSimplicesHom f.unop).toFun
    refine Eq.trans ?_ (revTuple_natural f.unop β)
    cases (ofSimplicesHom ((MultiSimplex.revAll n).map f.unop)).toFun β <;> rfl)

end SegalGamma

namespace FoldGrid

variable {k k' : MultiSimplex 2} {S : SymmetricMonoidalQuasicategory.{u}}
  (A : NerveSection (nerveMap count) S.diagram)

/-- A section over folded grids read along a functor and pushed onto the pairs of edges. -/
noncomputable def foldedAlong (K : (Over k)ᵒᵖ ⥤ FoldGrid)
    (η : K ⋙ count ⟶ (Over.forget k).op ⋙ SegalGamma.ofSimplices 2) :
    NerveSection (nerveMap (Over.forget k).op) ((S.gridDiagram 2).obj (SegalGamma.mk 1)) :=
  (NerveSection.toComp (q := nerveMap (Over.forget k).op) (G₀ := SegalGamma.ofSimplices 2)
    (NerveSection.pushAlong (K := 𝟭 SegalGamma) (G := K ⋙ count)
      (A.restrictAlong K rfl) η)).push (inv (S.oneLabel 2))

theorem foldedAlong_congr {K K' : (Over k)ᵒᵖ ⥤ FoldGrid}
    {e : ∀ c, (K.obj c).Cell → Fin (((Over.forget k).op ⋙ SegalGamma.ofSimplices 2).obj c).card}
    {e' : ∀ c, (K'.obj c).Cell → Fin (((Over.forget k).op ⋙ SegalGamma.ofSimplices 2).obj c).card}
    (he : ∀ {c d} (g : c ⟶ d) q, ((K.map g).toFun q).map (e d) =
      (((Over.forget k).op ⋙ SegalGamma.ofSimplices 2).map g).toFun (e c q))
    (he' : ∀ {c d} (g : c ⟶ d) q, ((K'.map g).toFun q).map (e' d) =
      (((Over.forget k).op ⋙ SegalGamma.ofSimplices 2).map g).toFun (e' c q))
    (hK : K = K') (h : ∀ c, e c ≍ e' c) :
    foldedAlong A K (pointsTo K _ e he) = foldedAlong A K' (pointsTo K' _ e' he') := by
  subst hK
  obtain rfl : e = e' := funext fun c ↦ eq_of_heq (h c)
  rfl

theorem pullback_foldedAlong (g : k' ⟶ k) (K : (Over k)ᵒᵖ ⥤ FoldGrid)
    (e : ∀ c, (K.obj c).Cell → Fin (((Over.forget k).op ⋙ SegalGamma.ofSimplices 2).obj c).card)
    (he : ∀ {c d} (f : c ⟶ d) q, ((K.map f).toFun q).map (e d) =
      (((Over.forget k).op ⋙ SegalGamma.ofSimplices 2).map f).toFun (e c q)) :
    ((foldedAlong A K (pointsTo K _ e he)).pullback (nerveMap (Over.map g).op) :
      NerveSection (nerveMap (Over.forget k').op) ((S.gridDiagram 2).obj (SegalGamma.mk 1))) =
      foldedAlong A ((Over.map g).op ⋙ K) (pointsTo _ ((Over.forget k').op ⋙ _)
        (fun c ↦ e ((Over.map g).op.obj c)) fun f q ↦ he ((Over.map g).op.map f) q) :=
  NerveSection.ext (funext fun _ ↦ funext fun _ ↦ rfl)

theorem cellEdge_pull_heq {T : Type} {w : MultiSimplex 2}
    (U : LowerSet (∀ i, Fin ((k i).len + 1))) (g : k' ⟶ k) {h' : w ⟶ k} {h : w ⟶ k'}
    (e : h' = h ≫ g) (E : Fin (∏ i, (w i).len) → T) :
    (fun q : (lowerGrid U (Over.mk h')).Cell ↦ E (cellEdge (c := Over.mk h') q)) ≍
      fun q : (lowerGrid (pullLower U g) (Over.mk h)).Cell ↦
        E (cellEdge (c := Over.mk h) q) := by
  subst e
  rfl

variable (U : LowerSet (∀ i, Fin (((MultiSimplex.revAll 2).obj k i).len + 1)))

/-- The folded grids of the reversed maps into a reversed pair. -/
noncomputable abbrev reversedGrids : (Over k)ᵒᵖ ⥤ FoldGrid :=
  (Over.post (MultiSimplex.revAll 2)).op ⋙ ofLower U

/-- The pair of edges of a cell of the reversed folded grids. -/
noncomputable def reversedEdge (c : (Over k)ᵒᵖ)
    (q : (lowerGrid U (Over.mk ((MultiSimplex.revAll 2).map c.unop.hom))).Cell) :
    Fin (∏ i, (c.unop.left i).len) :=
  SegalGamma.revTuple c.unop.left
    (cellEdge (c := Over.mk ((MultiSimplex.revAll 2).map c.unop.hom)) q)

theorem map_reversedEdge {c d : (Over k)ᵒᵖ} (g : c ⟶ d)
    (f : op (Over.mk ((MultiSimplex.revAll 2).map c.unop.hom)) ⟶
      op (Over.mk ((MultiSimplex.revAll 2).map d.unop.hom)))
    (hf : f.unop.left = (MultiSimplex.revAll 2).map g.unop.left)
    (q : (lowerGrid U (Over.mk ((MultiSimplex.revAll 2).map c.unop.hom))).Cell) :
    (lowerMap U f q).map (reversedEdge U d) =
      (SegalGamma.ofSimplicesHom g.unop.left).toFun (reversedEdge U c q) := by
  have e := SegalGamma.revTuple_natural g.unop.left
    (cellEdge (c := Over.mk ((MultiSimplex.revAll 2).map c.unop.hom)) q)
  rw [← hf] at e
  refine Eq.trans ?_ e
  refine Eq.trans ?_ (congrArg (Option.map (SegalGamma.revTuple d.unop.left))
    (map_lowerMap U f q))
  exact (Option.map_map _ _ _).symm

/-- The points of reversed folded grids go to the pairs of edges. -/
noncomputable def reversedEdges :
    reversedGrids U ⋙ count ⟶ (Over.forget k).op ⋙ SegalGamma.ofSimplices 2 :=
  pointsTo (reversedGrids U) _ (reversedEdge U) fun g q ↦
    map_reversedEdge U g ((Over.post (MultiSimplex.revAll 2)).op.map g) rfl q

/-- The section cut out by a lower set of the reversed pair, read over the maps into the pair. -/
noncomputable def reversedSection :
    NerveSection (nerveMap (Over.forget k).op) ((S.gridDiagram 2).obj (SegalGamma.mk 1)) :=
  foldedAlong A (reversedGrids U) (reversedEdges U)

/-- A reversed section sends inert maps to equivalences when the section over folded grids
does. -/
theorem preservesCocartesian_reversedSection
    (hA : ∀ e : ComposableArrows FoldGrid 1, SegalGamma.IsInert (count.map e.hom) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (A.app (m := op ⦋1⦌) e))) :
    (reversedSection A U).PreservesCocartesian (MultiSimplex.inert 2) := fun e _ he ↦
  SSet.isEquivalenceEdge_mk'_app (SSet.isEquivalenceEdge_mk'_app
    (hA (e ⋙ reversedGrids U) (isInert_count_map U
      ((Over.post (MultiSimplex.revAll 2)).op.map e.hom)
      (MultiSimplex.isInert_revAll_map he))) _) _

theorem map_comp_post (g : k' ⟶ k) :
    Over.map g ⋙ Over.post (MultiSimplex.revAll 2) =
      Over.post (MultiSimplex.revAll 2) ⋙ Over.map ((MultiSimplex.revAll 2).map g) :=
  CategoryTheory.Functor.hext
    (fun c ↦ congrArg (fun h ↦ Over.mk h) ((MultiSimplex.revAll 2).map_comp c.hom g))
    fun a b f ↦ by
      have key : ∀ {v w : MultiSimplex 2} (h₁ h₁' : v ⟶ (MultiSimplex.revAll 2).obj k)
          (h₂ h₂' : w ⟶ (MultiSimplex.revAll 2).obj k) (φ : v ⟶ w) (p : φ ≫ h₂ = h₁)
          (p' : φ ≫ h₂' = h₁'), h₁ = h₁' → h₂ = h₂' →
            (Over.homMk φ p : Over.mk h₁ ⟶ Over.mk h₂) ≍
              (Over.homMk φ p' : Over.mk h₁' ⟶ Over.mk h₂') := by
        rintro v w h₁ _ h₂ _ φ p p' rfl rfl
        rfl
      exact key _ _ _ _ _ (Over.w ((Over.map g ⋙ Over.post (MultiSimplex.revAll 2)).map f))
        (Over.w ((Over.post (MultiSimplex.revAll 2) ⋙
          Over.map ((MultiSimplex.revAll 2).map g)).map f))
        ((MultiSimplex.revAll 2).map_comp a.hom g) ((MultiSimplex.revAll 2).map_comp b.hom g)

theorem op_comp_assoc {C D E : Type} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    (F : C ⥤ D) (H : D ⥤ E) (K : Eᵒᵖ ⥤ FoldGrid) : F.op ⋙ H.op ⋙ K = (F ⋙ H).op ⋙ K :=
  rfl

theorem reversedGrids_comp_map (g : k' ⟶ k) :
    (Over.map g).op ⋙ reversedGrids U =
      reversedGrids (pullLower U ((MultiSimplex.revAll 2).map g)) := by
  rw [reversedGrids, reversedGrids, ← ofLower_comp_map U ((MultiSimplex.revAll 2).map g),
    op_comp_assoc, op_comp_assoc, map_comp_post]

/-- **Reversed sections commute with changes of the pair.** -/
theorem pullback_reversedSection (g : k' ⟶ k) :
    ((reversedSection A U).pullback (nerveMap (Over.map g).op) :
      NerveSection (nerveMap (Over.forget k').op) ((S.gridDiagram 2).obj (SegalGamma.mk 1))) =
      reversedSection A (pullLower U ((MultiSimplex.revAll 2).map g)) := by
  refine (pullback_foldedAlong A g (reversedGrids U) (reversedEdge U) fun f q ↦
    map_reversedEdge U f ((Over.post (MultiSimplex.revAll 2)).op.map f) rfl q).trans
      (foldedAlong_congr A _
    (fun f q ↦ map_reversedEdge _ f ((Over.post (MultiSimplex.revAll 2)).op.map f) rfl q)
    (reversedGrids_comp_map U g) fun c ↦ ?_)
  exact cellEdge_pull_heq U ((MultiSimplex.revAll 2).map g)
    ((MultiSimplex.revAll 2).map_comp c.unop.hom g) (SegalGamma.revTuple c.unop.left)

end FoldGrid

end Canon
