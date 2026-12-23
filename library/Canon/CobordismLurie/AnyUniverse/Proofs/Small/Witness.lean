import Canon.HigherCat.Core
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.KanEdge
import Canon.CobordismLurie.AnyUniverse.Proofs.Descent.SymmetricMonoidal
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Duals

/-!
# A small witness of full dualizability

A fully dualizable object of a symmetric monoidal complete n-fold Segal space of any universe is,
up to a path, the image of an object of a symmetric monoidal Γ-object with duals, complete or
not.  A small subdiagram of the latter holding the object, onto which countable diagrams retract,
is again one.  So above a small subdiagram holding the object, the image and the path, every
complete subdiagram has a small witness that the object is fully dualizable in it.

## Main results

* `CobordismLurie.AnyUniverse.exists_small_fullyDualizable_witness`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismLurie.AnyUniverse

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The index of the objects of the value at `⟨1⟩`, with a simplicial dimension. -/
abbrev objIndex (n l : ℕ) :
    (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) × SimplexCategoryᵒᵖ :=
  (((1 : ℕ), op (zeroIndex n)), op ⦋l⦌)

/-- **Small witnesses of full dualizability**: an object fully dualizable in a large target lies
in a small subdiagram above which each complete subdiagram has a small witness that the object is
fully dualizable in it. -/
theorem exists_small_fullyDualizable_witness (hn : 0 < n) (hC : IsSymmetricMonoidalComplete C)
    {x : (C.obj (1 : ℕ)).Obj} (h : IsFullyDualizable C x) :
    ∃ T : SubDiagram (Functor.uncurry.obj C), T.IsSmall ∧ x ∈ T.obj (objIndex n 0) ∧
      ∀ Y : SubDiagram (Functor.uncurry.obj C), T ≤ Y → IsSymmetricMonoidalComplete Y.curried →
        ∀ y : NUpleSimplicialSpace.Obj (Y.curried.obj (1 : ℕ)),
          (((Y.curriedIncl.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) y) = x →
          ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (F : D ⟶ Y.curried)
            (d : (D.obj (1 : ℕ)).Obj),
            (∀ m k l, Small.{0} (((D.obj m).obj k).obj l)) ∧ IsSymmetricMonoidal D ∧
              HasDuals D ∧ IsEquivalentObj (Y.curried.obj (1 : ℕ))
                (((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) d) y := by
  obtain ⟨D, F, d, hD, hd, he⟩ := h
  have : SSet.KanComplex (C.obj (1 : ℕ)).core := (hC.2 _).2.1 (zeroIndex n)
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (C.obj (1 : ℕ)).core
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).1 he)
  obtain ⟨S₀, hS₀, hdS₀⟩ := exists_small_subDiagram_mem (X := Functor.uncurry.obj D)
    (fun _ : Unit ↦ objIndex n 0) fun _ ↦ d
  obtain ⟨S, hle, hSs, hS⟩ := exists_small_retractsCountable_gamma S₀ hS₀
  let f : S.diagram ⟶ Functor.uncurry.obj C := S.incl ≫ Functor.uncurry.map F
  obtain ⟨T₀, hT₀, heT₀⟩ := exists_small_subDiagram_mem (X := Functor.uncurry.obj C)
    (fun _ : Unit ↦ objIndex n 1) fun _ ↦ e.edge
  refine ⟨SubDiagram.range f ⊔ T₀, (isSmall_range f hSs.isSmallDiagram).sup hT₀, ?_,
    fun Y hTY hY y hy ↦ ?_⟩
  · rw [Subfunctor.max_obj]
    refine Or.inr ?_
    have hm := T₀.map ((𝟙 _, (SimplexCategory.δ (0 : Fin 2)).op) :
      objIndex n 1 ⟶ objIndex n 0) (heT₀ ())
    rw [← e.tgt_eq]
    simp [total] at hm
    exact hm
  · have hf : ∀ K m (z : (S.diagram.obj K).obj m), (f.app K).app m z ∈ Y.obj (K, m) :=
      fun K m z ↦ hTY (K, m) (by
        rw [Subfunctor.max_obj]
        exact Or.inl ⟨z, rfl⟩)
    obtain ⟨g, hg⟩ := Y.exists_lift f hf
    let d' : NUpleSimplicialSpace.Obj (S.curried.obj (1 : ℕ)) := ⟨d, hle _ (hdS₀ ())⟩
    refine ⟨S.curried, Functor.curry.map g, d', hSs.small_curried,
      hS.isSymmetricMonoidal_curried_of_pos hn hD, hS.hasDuals hd,
      (isEquivalentObj_iff_of_isCompleteNFoldSegal (hY.2 _) _ _).2 ?_⟩
    let ed : (NUpleSimplicialSpace.core (Y.curried.obj (1 : ℕ))) _⦋1⦌ :=
      ⟨e.edge, hTY (objIndex n 1) (by
        rw [Subfunctor.max_obj]
        exact Or.inr (heT₀ ()))⟩
    have hinj := Y.curriedIncl_injective (1 : ℕ) (op (zeroIndex n)) (op ⦋0⦌)
    refine SSet.π₀.sound
      { edge := ed
        src_eq := hinj ?_
        tgt_eq := hinj ?_ }
    · refine Eq.trans ?_ ((congrArg (fun t : S.diagram ⟶ Functor.uncurry.obj C ↦
        (t.app ((1 : ℕ), op (zeroIndex n))).app (op ⦋0⦌) d') hg).symm)
      refine (NatTrans.naturality_apply
        ((Y.curriedIncl.app (1 : ℕ)).app (op (zeroIndex n))) _ ed).trans ?_
      exact e.src_eq
    · refine (NatTrans.naturality_apply
        ((Y.curriedIncl.app (1 : ℕ)).app (op (zeroIndex n))) _ ed).trans ?_
      exact e.tgt_eq.trans hy.symm

end CobordismLurie.AnyUniverse

end
