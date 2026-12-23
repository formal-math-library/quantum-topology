import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.CellSection
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.CollagePart
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.JoinChains

/-!
# Filling a boundary over the inert arrows into a chain

For a chain of finite pointed sets, values over the pointed sets on the boundary of its joins with
the inert arrows into partial grids, coCartesian at the legs, extend to the joins.

## Main results

* `Canon.PartialGrid.exists_values_of_inertBoundary`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open scoped CategoryTheory.Join

universe u

namespace Canon.PartialGrid

open RelativeExtension RelativeJoin InertLimit

variable {n k : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} (ω : ComposableArrows SegalGamma k)
  {c : ComposableArrows SegalGammaᵒᵖ k}

/-- Values on the boundary of the joins of a chain with the inert arrows into it, lying over the
pointed sets and coCartesian at legs, extend to the joins, over the pointed sets. -/
theorem exists_values_of_inertBoundary (hω : reverseChain c = ω)
    (bd : Boundary (SSet.uliftFunctor.{u, 0}.obj (nerve (InertArrows n ω.right)ᵒᵖ))
      (valueSpace S) k)
    (top : ∀ {b : SimplexCategory} (s : b ⟶ ⦋k⦌), (∃ j, ∀ l, s.toOrderHom l ≠ j) →
      (valueSpace S).obj (op b))
    (htop : ∀ {b b' : SimplexCategory} (g : b' ⟶ b) (s : b ⟶ ⦋k⦌) h h',
      top (g ≫ s) h' = (valueSpace S).map g.op (top s h))
    (hbdtop : ∀ {a b : SimplexCategory} κ (s : b ⟶ ⦋k⦌) h (hm : MissesRight (s ≫ rightIncl k a)),
      bd.val κ (s ≫ rightIncl k a) hm = top s h)
    (hbase : ∀ {a b : SimplexCategory}
      (κ : (SSet.uliftFunctor.{u, 0}.obj (nerve (InertArrows n ω.right)ᵒᵖ)).obj (op a))
      (y : b ⟶ joinObj k a) (hy : MissesRight y),
      (RelativeNerve.reversedBase S.diagram).app (op b) (bd.val κ y hy) =
        ⟨joinFace κ y ⋙ cellBase ω⟩)
    (hbase' : ∀ {b : SimplexCategory} (s : b ⟶ ⦋k⦌) h,
      (RelativeNerve.reversedBase S.diagram).app (op b) (top s h) =
        ⟨s.toOrderHom.monotone.functor ⋙ c⟩)
    (hlegs : ∀ {a : SimplexCategory}
      (κ : (SSet.uliftFunctor.{u, 0}.obj (nerve (InertArrows n ω.right)ᵒᵖ)).obj (op a))
      (y : ⦋1⦌ ⟶ joinObj k a) (hy : MissesRight y) (i : Fin (a.len + 1)),
      y.toOrderHom 0 = RelativeJoin.left i →
      (y.toOrderHom 1 = RelativeJoin.right 0 ∨ ∃ j, y.toOrderHom 1 = RelativeJoin.left j) →
      SegalGamma.IsInert (ComposableArrows.hom (n := 1) (joinFace κ y ⋙ cellBase ω)).unop →
      RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv (bd.val κ y hy))) :
    ∃ (h : SSet.uliftFunctor.{u, 0}.obj (nerve (InertArrows n ω.right)ᵒᵖ) ⟶
        joinShift k (valueSpace S)) (z : (valueSpace S) _⦋k⦌),
      (∀ {a b : SimplexCategory}
        (κ : (SSet.uliftFunctor.{u, 0}.obj (nerve (InertArrows n ω.right)ᵒᵖ)).obj (op a))
        (y : b ⟶ joinObj k a) (hy : MissesRight y),
          (valueSpace S).map y.op (h.app (op a) κ) = bd.val κ y hy) ∧
      (∀ {a : SimplexCategory}
        (κ : (SSet.uliftFunctor.{u, 0}.obj (nerve (InertArrows n ω.right)ᵒᵖ)).obj (op a)),
          (valueSpace S).map (rightIncl k a).op (h.app (op a) κ) = z) ∧
      (∀ {b : SimplexCategory} (s : b ⟶ ⦋k⦌) hs, (valueSpace S).map s.op z = top s hs) ∧
      (RelativeNerve.reversedBase S.diagram).app _ z = ⟨c⟩ := by
  let E := InertArrows n ω.right
  let K := SSet.uliftFunctor.{u, 0}.obj (nerve Eᵒᵖ)
  obtain ⟨M, hM, hM'⟩ := exists_hom_missingRight bd (fun {b} s hs ↦ top s hs)
    (fun g s h h' ↦ htop g s h h') (fun κ s hs hm ↦ hbdtop κ s hs hm)
  have hc : Join.inclRight Eᵒᵖ (Fin (k + 1)) ⋙ cellBase ω = c := inclRight_comp_cellBase ω hω
  have hMbase : ∀ {m : SimplexCategoryᵒᵖ} (d : (missingRight k Eᵒᵖ : SSet.{0}).obj m),
      (RelativeNerve.reversedBase S.diagram).app m (M.app m ⟨d⟩) =
        ⟨(d.1 : ComposableArrows (Eᵒᵖ ⋆ Fin (k + 1)) m.unop.len) ⋙ cellBase ω⟩ := by
    intro m d
    obtain ⟨b⟩ := m
    obtain ⟨d, hd⟩ := d
    obtain ⟨κ, y, hy, rfl⟩ | ⟨s, hs, rfl⟩ := exists_joinChain_or_right.{u} (b := b) d hd
    · rw [hM κ y hy hd]
      exact hbase κ y hy
    · rw [hM' s hs hd]
      refine (hbase' s hs).trans (congrArg ULift.up ?_)
      show s.toOrderHom.monotone.functor ⋙ c = _
      rw [← hc]
      rfl
  have hMlegs : ∀ e : (missingChains k E : SSet.{0}) _⦋1⦌, IsLeg e.1 →
      RelativeNerve.IsCocartesianEdge ((unrevChains M).app _ ⟨e⟩) := by
    intro e he
    let G := InertLimit.joinFunctor ω (inertUnderFunctor (n := n) ω.right)
    let e₀ : ComposableArrows (Fin (k + 1) ⋆ E) 1 := e.1
    let d : ComposableArrows (Eᵒᵖ ⋆ Fin (k + 1)) 1 := opChain e₀ ⋙ unreverseJoin E k
    have hd : d ∈ (missingRight k Eᵒᵖ).obj (op ⦋1⦌) := opChain_unreverseJoin_mem e
    show RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv (M.app _ ⟨⟨d, hd⟩⟩))
    obtain ⟨U, hU, hV⟩ := he
    have hd₀ : d.obj 0 = .left (op U) := congrArg (fun x ↦ (unreverseJoin E k).obj (op x)) hU
    have hd₁ : d.obj 1 = .right 0 ∨ ∃ V, d.obj 1 = .left (op V) := hV.imp
      (fun h ↦ by
        have e₁ : (unreverseJoin E k).obj (op (.left (Fin.last k))) = .right 0 :=
          congrArg Join.right (Fin.rev_last k)
        exact (congrArg (fun x ↦ (unreverseJoin E k).obj (op x)) h).trans e₁)
      fun ⟨V, h⟩ ↦ ⟨V, congrArg (fun x ↦ (unreverseJoin E k).obj (op x)) h⟩
    obtain ⟨κ, y, hy, hκ⟩ | ⟨s', hs', hκ⟩ := exists_joinChain_or_right.{u} (b := ⦋1⦌) d hd
    · have hl : ∀ (l : Fin 2), (∃ V, d.obj l = .left V) →
          ∃ j, y.toOrderHom l = RelativeJoin.left j := fun l ⟨V, hV⟩ ↦ by
        obtain hj | ⟨j, hj⟩ := exists_left_or_right (y.toOrderHom l)
        · exact hj
        · rw [← hκ, joinFace_obj_right κ y hj] at hV
          exact nomatch hV
      obtain ⟨i₀, hi₀⟩ := hl 0 ⟨_, hd₀⟩
      have hy₁ : y.toOrderHom 1 = RelativeJoin.right 0 ∨
          ∃ j, y.toOrderHom 1 = RelativeJoin.left j := hd₁.imp (fun h ↦ by
        obtain ⟨j, hj⟩ | ⟨j, hj⟩ := exists_left_or_right (y.toOrderHom 1)
        · rw [← hκ, joinFace_obj_left κ y hj] at h
          exact nomatch h
        · rw [← hκ, joinFace_obj_right κ y hj] at h
          rw [hj, Join.right.inj h]) fun ⟨V, h⟩ ↦ hl 1 ⟨_, h⟩
      have hval : M.app (op ⦋1⦌) ⟨⟨d, hd⟩⟩ = bd.val κ y hy :=
        (congrArg (fun x ↦ M.app _ x) (congrArg ULift.up (Subtype.ext hκ.symm))).trans
          (hM κ y hy (hκ ▸ hd))
      rw [hval]
      refine hlegs κ y hy i₀ hi₀ hy₁ ?_
      have hb : joinFace κ y ⋙ cellBase ω = opChain (e₀ ⋙ G) := by
        rw [hκ]
        show opChain e₀ ⋙ (unreverseJoin E k ⋙ reverseJoin E k) ⋙ G.op = _
        rw [unreverseJoin_reverseJoin]
        rfl
      rw [hb]
      exact isInert_map_leg (fun U ↦ U.2) e₀ ⟨U, hU, hV⟩
    · have h := congrArg (fun c : ComposableArrows (Eᵒᵖ ⋆ Fin (k + 1)) 1 ↦ c.obj 0) hκ
      exact nomatch hd₀.symm.trans h
  obtain ⟨N, hN, hNbase, -⟩ := InertLimit.exists_extension_missingRight
    (inertUnderFunctor (n := n) ω.right) S (fun U ↦ U.2)
    (fun t ↦ isWeakEquivalence_keptArrows n ω.right t) M hMbase hMlegs
  let h : K ⟶ joinShift k (valueSpace S) := joinChain k _ ≫ Functor.whiskerLeft _ N
  let z : (valueSpace S) _⦋k⦌ := N.app _ ⟨Join.inclRight Eᵒᵖ (Fin (k + 1))⟩
  have hh : ∀ {a b : SimplexCategory} (κ : K.obj (op a)) (y : b ⟶ joinObj k a),
      (valueSpace S).map y.op (h.app (op a) κ) = N.app (op b) ⟨joinFace κ y⟩ := fun κ y ↦
    (NatTrans.naturality_apply N y.op _).symm
  refine ⟨h, z, fun {a b} κ y hy ↦ ?_, fun {a} κ ↦ ?_, fun {b} s hs ↦ ?_, ?_⟩
  · rw [hh κ y]
    exact (hN ⟨_, joinFace_mem_missingRight κ y hy⟩).trans
      (hM κ y hy (joinFace_mem_missingRight κ y hy))
  · rw [hh κ, joinFace_rightIncl]
  · refine (NatTrans.naturality_apply N s.op ⟨Join.inclRight Eᵒᵖ (Fin (k + 1))⟩).symm.trans ?_
    have hm : (s.toOrderHom.monotone.functor ⋙ Join.inclRight Eᵒᵖ (Fin (k + 1)) :
        ComposableArrows _ b.len) ∈ (missingRight k Eᵒᵖ).obj (op b) :=
      hs.imp fun j hj l e ↦ hj l (Join.right.inj e)
    exact (hN ⟨_, hm⟩).trans (hM' s hs hm)
  · exact (hNbase (m := op ⦋k⦌) _).trans (congrArg ULift.up hc)

end Canon.PartialGrid
