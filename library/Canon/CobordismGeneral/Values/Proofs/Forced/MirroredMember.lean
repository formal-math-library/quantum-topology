import Canon.CobordismGeneral.Values.Proofs.Forced.FirstBirths
import Canon.CobordismGeneral.Values.Proofs.Reverse.Index

/-!
# Mirrored members from members of the reversed diagram

A configuration of a cancelling pair in the diagram opposite in the first of the last two
directions is a mirrored configuration in the diagram itself, with the same boxes and idle edges.
So the mirrored member of a birth may be given in the standard shape, read backwards.

## Main definitions

* `CobordismGeneral.Values.mirrorMap`: the mirrored configuration of one read backwards.
* `CobordismGeneral.Values.mirroredReading`: the same for members times the cube.

## Main results

* `CobordismGeneral.Values.isMirroredMember_mirrorMap`, `isMirroredMember_mirroredReading`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

section

variable {R Y : Local.Diagram 2}

/-- Reading a face backwards reverses its cuts. -/
theorem revIndex_map_pairFace {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) :
    (revIndex (0 : Fin 2)).map (pairFace α β) = pairFace (SimplexCategory.rev.map α) β := by
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i => ?_))
  fin_cases i <;> rfl

/-- A face of the mirrored configuration read backwards lies in the configuration. -/
theorem face_revIndex_map_mem {d : Local.Index 2} (g : Local.Index.mk 1 Local.pairIndex ⟶ d)
    (hg : Local.face g ∈ mirrorRegion) :
    Local.face ((revIndex (0 : Fin 2)).map g) ∈ Local.pairRegion := by
  obtain ⟨⟨⟨h₁, h₁'⟩, h₂⟩, h₂'⟩ := hg
  have cut : ∀ x : Fin 4, x ∈ (Local.face ((revIndex (0 : Fin 2)).map g)).1 0 →
      x.rev ∈ (Local.face g).1 0 := fun x hx => by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image.2 ⟨Fin.rev q, Finset.mem_univ _, (Fin.rev_rev _).symm⟩
  have level : (Local.face ((revIndex (0 : Fin 2)).map g)).1 1 ⊆ (Local.face g).1 1 :=
    fun x hx => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩
  have key : ∀ {x : Fin 4} {s : Finset (Fin 3)},
      Local.face g ∈ Local.avoiding (k := Local.pairIndex) ({x.rev} : Finset (Fin 4)) s →
        Local.face ((revIndex (0 : Fin 2)).map g) ∈
          Local.avoiding (k := Local.pairIndex) ({x} : Finset (Fin 4)) s :=
    fun {x _} h e => h ⟨e.1, Finset.singleton_subset_iff.2 (cut x (Finset.singleton_subset_iff.1
      e.2.1)), e.2.2.trans level⟩
  exact ⟨⟨⟨key (x := (2 : Fin 4)) h₁, key (x := (2 : Fin 4)) h₁'⟩, key (x := (1 : Fin 4)) h₂⟩,
    key (x := (1 : Fin 4)) h₂'⟩

/-- **The mirrored configuration of a configuration read backwards.** -/
def mirrorMap (v : (Local.part Local.pairRegion).toDiagram ⟶ revIndex (0 : Fin 2) ⋙ Y) :
    (Local.part mirrorRegion).toDiagram ⟶ Y where
  app d :=
    { app := fun l => ↾fun z => (v.app d).app l
        ⟨(revIndex (0 : Fin 2)).map (z.1 : Local.Index.mk 1 Local.pairIndex ⟶ d),
          face_revIndex_map_mem _ z.2⟩
      naturality := fun l l' f => ConcreteCategory.hom_ext _ _ fun z =>
        ConcreteCategory.congr_hom ((v.app d).naturality f)
          ⟨(revIndex (0 : Fin 2)).map (z.1 : Local.Index.mk 1 Local.pairIndex ⟶ d),
            face_revIndex_map_mem _ z.2⟩ }
  naturality d d' u := by
    ext l z
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (v.naturality ((revIndex (0 : Fin 2)).map u)) l)
      ⟨(revIndex (0 : Fin 2)).map (z.1 : Local.Index.mk 1 Local.pairIndex ⟶ d),
        face_revIndex_map_mem _ z.2⟩
    rw [show (revIndex (0 : Fin 2) ⋙ Y).map ((revIndex (0 : Fin 2)).map u) = Y.map u from
      congrArg Y.map (revIndex_map_revIndex_map _ u)] at h
    refine Eq.trans ?_ h
    exact congrArg ((v.app d').app l) (Subtype.ext ((revIndex (0 : Fin 2)).map_comp
      (z.1 : Local.Index.mk 1 Local.pairIndex ⟶ d) u))

/-- The values of the mirrored configuration. -/
theorem mirrorMap_app_pairFace (v : (Local.part Local.pairRegion).toDiagram ⟶ revIndex 0 ⋙ Y)
    {a b : ℕ} {α α' : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌} (e : SimplexCategory.rev.map α = α')
    {h} {h'} :
    ((mirrorMap v).app (Local.Index.mk 1 (cellIndex a b))).app (op ⦋0⦌) ⟨pairFace α β, h⟩ =
      (v.app (Local.Index.mk 1 (cellIndex a b))).app (op ⦋0⦌) ⟨pairFace α' β, h'⟩ :=
  congrArg ((v.app (Local.Index.mk 1 (cellIndex a b))).app (op ⦋0⦌))
    (Subtype.ext ((revIndex_map_pairFace α β).trans (congrArg (pairFace · β) e)))

/-- The degeneracy of an edge in the first direction is its own reverse. -/
theorem revIndex_map_σ :
    (revIndex (0 : Fin 2)).map (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
        ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
          ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)))) =
      Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
        ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
          ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌))) := by
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i => ?_))
  fin_cases i
  · exact SimplexCategory.isTerminalZero.hom_ext _ _
  · rfl

/-- **A configuration read backwards gives a mirrored member.** -/
theorem isMirroredMember_mirrorMap {g : R ⟶ Y}
    {v : (Local.part Local.pairRegion).toDiagram ⟶ revIndex (0 : Fin 2) ⋙ Y}
    (hv : IsBirthMember v (Functor.whiskerLeft (revIndex (0 : Fin 2)) g)) :
    IsMirroredMember (mirrorMap v) g := by
  have idle : ∀ {α α' : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋0⦌ ⟶ ⦋2⦌} {h} {h'},
      SimplexCategory.rev.map α = α' → HasIdleEdge v α' β h' →
        HasIdleEdge (mirrorMap v) α β h := fun {_ _ _ _ h'} e ⟨x, hx⟩ =>
    ⟨x, (congrArg SSet.π₀.mk (mirrorMap_app_pairFace v e (h' := h'))).trans (hx.trans
      (congrArg (fun t => SSet.π₀.mk ((Y.map t).app (op ⦋0⦌) x)) revIndex_map_σ))⟩
  constructor
  · obtain ⟨z, hz⟩ := hv.left
    exact ⟨z, (congrArg SSet.π₀.mk (mirrorMap_app_pairFace v (by decide)
      (h' := pairFace_mem (by decide) (by decide)))).trans hz⟩
  · obtain ⟨z, hz⟩ := hv.right
    exact ⟨z, (congrArg SSet.π₀.mk (mirrorMap_app_pairFace v (by decide)
      (h' := pairFace_mem (by decide) (by decide)))).trans hz⟩
  · obtain ⟨z, hz⟩ := hv.long
    exact ⟨z, (congrArg SSet.π₀.mk (mirrorMap_app_pairFace v (by decide)
      (h' := pairFace_mem (by decide) (by decide)))).trans hz⟩
  · exact idle (by decide) hv.bottom
  · exact idle (by decide) hv.top

end

/-- Reversing commutes with fixing the first index. -/
theorem revIndex_succ_map_fixIndex {m : ℕ} (i : Fin m) {d d' : Local.Index m} (u : d ⟶ d') :
    (revIndex i.succ).map ((fixIndex (.mk 1) m).map u) =
      (fixIndex (.mk 1) m).map ((revIndex i).map u) := by
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun l => ?_))
  change revMap i.succ (Quiver.Hom.unop ((fixIndex (.mk 1) m).map u).2) l =
    Quiver.Hom.unop ((fixIndex (.mk 1) m).map ((revIndex i).map u)).2 l
  induction l using Fin.cases with
  | zero =>
    rw [revMap_of_ne _ _ (Fin.succ_ne_zero i).symm]
    rfl
  | succ l =>
    by_cases h : l = i
    · subst h
      rw [revMap_self]
      exact (revMap_self l u.2.unop).symm
    · rw [revMap_of_ne _ _ (fun e => h (Fin.succ_injective _ e))]
      exact (revMap_of_ne i u.2.unop h).symm

/-- Reversing the first of the last two directions, read in them. -/
theorem revIndex_map_lastTwo (j : ℕ) {d d' : Local.Index 2} (u : d ⟶ d') :
    (revIndex (⟨j, by omega⟩ : Fin (j + 2))).map ((lastTwo j).map u) =
      (lastTwo j).map ((revIndex (0 : Fin 2)).map u) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (revIndex (⟨j, by omega⟩ : Fin (j + 2)).succ).map
        ((fixIndex (.mk 1) (j + 2)).map ((lastTwo j).map u)) = _
    rw [revIndex_succ_map_fixIndex, ih]
    rfl

variable {j : ℕ} {R Y : Local.Diagram (j + 2)}

/-- A diagram opposite in the first of the last two directions, read in them. -/
def lastTwoReversed (Y : Local.Diagram (j + 2)) :
    lastTwo j ⋙ revIndex (⟨j, by omega⟩ : Fin (j + 2)) ⋙ Y ⟶
      revIndex (0 : Fin 2) ⋙ lastTwo j ⋙ Y where
  app d := 𝟙 (Y.obj ((lastTwo j).obj d))
  naturality _ _ u := (Category.comp_id _).trans
    ((congrArg Y.map (revIndex_map_lastTwo j u)).trans (Category.id_comp _).symm)

/-- **The mirrored member of a member times the cube read backwards.** -/
def mirroredReading
    (v : cubePart j Local.pairRegion ⟶ revIndex (⟨j, by omega⟩ : Fin (j + 2)) ⋙ Y) :
    (Local.part mirrorRegion).toDiagram ⟶ lastTwo j ⋙ Y :=
  mirrorMap (toLastTwo j v ≫ lastTwoReversed Y)

/-- A birth member read backwards gives a mirrored one. -/
theorem isMirroredMember_mirroredReading {g : R ⟶ Y}
    {v : cubePart j Local.pairRegion ⟶ revIndex (⟨j, by omega⟩ : Fin (j + 2)) ⋙ Y}
    (hv : IsBirthMember (toLastTwo j v) (Functor.whiskerLeft (lastTwo j)
      (Functor.whiskerLeft (revIndex (⟨j, by omega⟩ : Fin (j + 2))) g))) :
    IsMirroredMember (mirroredReading v) (Functor.whiskerLeft (lastTwo j) g) := by
  have same : ∀ {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌} {h},
      (((toLastTwo j v ≫ lastTwoReversed Y).app (Local.Index.mk 1 (cellIndex a b))).app (op ⦋0⦌))
          (⟨pairFace α β, h⟩) =
        ((toLastTwo j v).app (Local.Index.mk 1 (cellIndex a b))).app (op ⦋0⦌) ⟨pairFace α β, h⟩ :=
    fun {_ _ _ _ _} => rfl
  refine isMirroredMember_mirrorMap ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hv.left
    exact ⟨z, (congrArg SSet.π₀.mk same).trans hz⟩
  · obtain ⟨z, hz⟩ := hv.right
    exact ⟨z, (congrArg SSet.π₀.mk same).trans hz⟩
  · obtain ⟨z, hz⟩ := hv.long
    exact ⟨z, (congrArg SSet.π₀.mk same).trans hz⟩
  · obtain ⟨x, hx⟩ := hv.bottom
    exact ⟨x, (congrArg SSet.π₀.mk same).trans (hx.trans
      (congrArg (fun t => SSet.π₀.mk ((Y.map t).app (op ⦋0⦌) x)) (revIndex_map_lastTwo j _)))⟩
  · obtain ⟨x, hx⟩ := hv.top
    exact ⟨x, (congrArg SSet.π₀.mk same).trans (hx.trans
      (congrArg (fun t => SSet.π₀.mk ((Y.map t).app (op ⦋0⦌) x)) (revIndex_map_lastTwo j _)))⟩

end CobordismGeneral.Values

end
