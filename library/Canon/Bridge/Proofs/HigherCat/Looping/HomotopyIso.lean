import Canon.Bridge.Proofs.HigherCat.HoEquivalence.Replacement
import Canon.Lemmas.HigherCat.LoopingSlice
import Canon.Lemmas.HigherCat.LoopingCell
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.LoopingPi

/-!
# Homotopic maps and cell maps on homotopy categories

A levelwise weak homotopy equivalence between diagrams of Kan complexes, one of which is a Segal
space, induces an equivalence of homotopy categories. Hence maps into a Segal space that are
joined by homotopies natural in the level induce isomorphic functors, and the cells of the
`k`-fold looping of a diagram with weakly contractible faces give an equivalence of the homotopy
category of the looping with that of the slice.

## Main results

* `HigherCat.isEquivalence_hoCat_map_of_levelwise`
* `HigherCat.nonempty_hoCat_map_iso_of_homotopy`
* `HigherCat.isEquivalence_hoCat_map_cells`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace HoCatSanity

/-- A levelwise weak homotopy equivalence between diagrams of Kan complexes preserves and reflects
the Segal condition of the zero slices and, between Segal spaces, induces an equivalence of
homotopy categories. -/
theorem isEquivalence_hoCat_map_of_levelwise {X Y : NUpleSimplicialSpace.{u} 1} (f : X ⟶ Y)
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (hf : ∀ K, IsWeakEquivalence (f.app K)) :
    (IsSegalSpace X.zeroSlice ↔ IsSegalSpace Y.zeroSlice) ∧
      (IsSegalSpace Y.zeroSlice → (hoCat.map f).IsEquivalence) := by
  have h := isSegalSpace_iff_of_levelwise
    (Functor.whiskerRight (curryMap f) ((evaluation _ _).obj (op (zeroIndex 0))))
    (fun _ => kX _) (fun _ => kY _) fun _ => hf _
  exact ⟨h, fun hY => hoCat.map_isEquivalence_of_isDwyerKanEquivalence (h.2 hY) hY f
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence f kX kY hf)⟩

/-- Maps into a Segal space with Kan levels that are joined by homotopies natural in the level
induce isomorphic functors of homotopy categories. -/
theorem nonempty_hoCat_map_iso_of_homotopy {D T : NUpleSimplicialSpace.{u} 1} (f₀ f₁ : D ⟶ T)
    (hT : IsSegalSpace T.zeroSlice) (kT : ∀ K, SSet.KanComplex (T.obj K))
    (H : ∀ K, Δ[1] ⊗ D.obj K ⟶ T.obj K)
    (hH : ∀ {K K'} (φ : K ⟶ K'), (Δ[1] ◁ D.map φ) ≫ H K' = H K ≫ T.map φ)
    (h₀ : ∀ K, pathSpace.incl (D.obj K) 0 ≫ H K = f₀.app K)
    (h₁ : ∀ K, pathSpace.incl (D.obj K) 1 ≫ H K = f₁.app K) :
    Nonempty (hoCat.map f₀ ≅ hoCat.map f₁) := by
  let P : NUpleSimplicialSpace.{u} 1 := T ⋙ ihom Δ[1]
  let c : T ⟶ P :=
    { app := fun K => pathSpace.const (T.obj K)
      naturality := fun K K' φ => by
        change _ ≫ MonoidalClosed.curry _ = MonoidalClosed.curry _ ≫ (ihom Δ[1]).map _
        rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right,
          whiskerLeft_snd] }
  let e : Fin 2 → (P ⟶ T) := fun i =>
    { app := fun K => pathSpace.ev (T.obj K) i
      naturality := fun _ _ φ => pathSpace.map_ev (T.map φ) i }
  let g : D ⟶ P :=
    { app := fun K => MonoidalClosed.curry (H K)
      naturality := fun K K' φ => by
        change _ ≫ MonoidalClosed.curry _ = MonoidalClosed.curry _ ≫ (ihom Δ[1]).map _
        rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right, hH] }
  have hc : (hoCat.map c).IsEquivalence := by
    obtain ⟨hS, hE⟩ := isEquivalence_hoCat_map_of_levelwise c kT
      (fun K => @kanComplex_pathSpace _ (kT K)) fun K => isWeakEquivalence_pathSpace_const _
    exact hE (hS.1 hT)
  -- both evaluations invert the constant paths
  have he : ∀ i, hoCat.map c ⋙ hoCat.map (e i) = 𝟭 _ := fun i => by
    have h : c ≫ e i = 𝟙 T := NatTrans.ext (funext fun K => pathSpace.const_ev (T.obj K) i)
    rw [← hoCat.map_comp, h, hoCat.map_id]
  have hi : ∀ i, Nonempty (hoCat.map (e i) ≅ (hoCat.map c).inv) := fun i =>
    ⟨(Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (hoCat.map c).asEquivalence.counitIso.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (eqToIso (he i)) ≪≫
      Functor.rightUnitor _⟩
  obtain ⟨i₀⟩ := hi 0
  obtain ⟨i₁⟩ := hi 1
  have hg : ∀ (i : Fin 2) (f : D ⟶ T), (∀ K, pathSpace.incl (D.obj K) i ≫ H K = f.app K) →
      hoCat.map f = hoCat.map g ⋙ hoCat.map (e i) := fun i f h => by
    have hf : g ≫ e i = f := NatTrans.ext (funext fun K => by
      simp [g, e, pathSpace.comp_ev, h K])
    rw [← hoCat.map_comp, hf]
  exact ⟨eqToIso (hg 0 f₀ h₀) ≪≫ Functor.isoWhiskerLeft _ (i₀ ≪≫ i₁.symm) ≪≫
    eqToIso (hg 1 f₁ h₁).symm⟩

/-- The cells of a `k`-fold looping whose face levels are weakly contractible give an equivalence
of the homotopy category of the looping with that of the slice, a Segal space. -/
theorem isEquivalence_hoCat_map_cells {k : ℕ} (X : NUpleSimplicialSpace.{u} (1 + k)) (x : X.Obj)
    (kX : ∀ M, SSet.KanComplex (X.obj M))
    (hX : ∀ (L : Fin (1 + k) → SimplexCategory) (i : Fin (1 + k)), (i : ℕ) < k → L i = ⦋0⦌ →
      (∀ a : Fin (1 + k), a < i → L a = ⦋1⦌) → IsWeakEquivalence (toUnit (X.obj (op L))))
    (hS : IsSegalSpace (iteratedLooping k X x).zeroSlice) :
    IsSegalSpace (loopSlice k X).zeroSlice ∧ (hoCat.map (loopCells k X x)).IsEquivalence := by
  obtain ⟨hS', hE⟩ := isEquivalence_hoCat_map_of_levelwise (loopCells k X x)
    (fun M => kanComplex_iteratedLooping_obj k kX x M) (fun M => kX _)
    fun K => isWeakEquivalence_toCell k X x kX hX K.unop
  exact ⟨hS'.1 hS, hE (hS'.1 hS)⟩

end HigherCat
