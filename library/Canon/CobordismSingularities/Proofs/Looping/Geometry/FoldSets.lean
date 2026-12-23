import Canon.CobordismSingularities.Proofs.Looping.Geometry.FoldCoordinates
import Canon.HigherCat.GammaSmash

/-!
# Folded tuples of graphs

A tuple of graphs that avoid the intervals of the first direction folds to the tuple of the
parts in the gaps, indexed by the smash product of the gaps and the members.  This commutes with
preimages along maps of parameters, and carries selections of intervals and unions along pointed
maps to the unions along the smash product of the maps.

## Main definitions

* `CobordismSingularities.Looping.foldSets p I G`: the folded parts.

## Main results

* `CobordismSingularities.Looping.smash_map_succ_eq_iff`: the smash product of two maps.
* `CobordismSingularities.Looping.foldSets_preimage_map`
* `CobordismSingularities.Looping.foldSets_reindex`
-/

open HigherBord HigherCat Bundle CategoryTheory

namespace CobordismSingularities.Looping

/-- The smash product of two pointed maps sends a pair to a pair exactly when the maps send the
members. -/
theorem smash_map_succ_eq_iff {a a' j j' : ℕ} (h : @Quiver.Hom SegalGamma _ a a')
    (f : @Quiver.Hom SegalGamma _ j j') (γ : Fin (a * j)) (γ' : Fin (a' * j')) :
    (SegalGamma.smash.map ((h, f) : ((a, j) : SegalGamma × SegalGamma) ⟶ (a', j'))).hom.toFun
        γ.succ = γ'.succ ↔
      h.hom.toFun (finProdFinEquiv.symm γ).1.succ = (finProdFinEquiv.symm γ').1.succ ∧
        f.hom.toFun (finProdFinEquiv.symm γ).2.succ = (finProdFinEquiv.symm γ').2.succ := by
  show ((InfinityCat.FinPtd.ofGamma.{0}.map h (finProdFinEquiv.symm γ).1).bind fun x =>
      (InfinityCat.FinPtd.ofGamma.{0}.map f (finProdFinEquiv.symm γ).2).map fun y =>
        finProdFinEquiv (x, y)).elim 0 Fin.succ = γ'.succ ↔ _
  obtain ⟨⟨x', y'⟩, rfl⟩ := finProdFinEquiv.surjective γ'
  obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective γ
  simp only [Equiv.symm_apply_apply]
  show ((if hx : h.hom.toFun x.succ = 0 then none else some ((h.hom.toFun x.succ).pred hx)).bind
      fun u => (if hy : f.hom.toFun y.succ = 0 then none
        else some ((f.hom.toFun y.succ).pred hy)).map fun v => finProdFinEquiv (u, v)).elim 0
      Fin.succ = _ ↔ _
  by_cases hx : h.hom.toFun x.succ = 0
  · rw [dif_pos hx]
    exact iff_of_false (Fin.succ_ne_zero _).symm fun e => Fin.succ_ne_zero x' (e.1.symm.trans hx)
  · rw [dif_neg hx]
    by_cases hy : f.hom.toFun y.succ = 0
    · rw [dif_pos hy]
      exact iff_of_false (Fin.succ_ne_zero _).symm fun e => Fin.succ_ne_zero y' (e.2.symm.trans hy)
    · rw [dif_neg hy]
      simp only [Option.bind_some, Option.map_some, Option.elim_some, Fin.succ_inj,
        finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, Fin.pred_eq_iff_eq_succ]

variable {n d l m j j' : ℕ} {K K' : Fin (d + 1) → ℕ} {X : Type} {F : Type} {E : X → Type}

/-- The folded parts of a tuple of graphs in the gaps of the first direction. -/
def foldSets (p : ℕ) (I : ∀ i : Fin (d + 1), IntSimplex (K i) l)
    (G : Fin j → Set (GraphInf F E (d + 1) l)) :
    Fin (K 0 * j) → Set (GraphInf F E d l) :=
  fun γ => foldGraph p '' (G (finProdFinEquiv.symm γ).2 ∩ gapSet (I 0) (finProdFinEquiv.symm γ).1)

/-- Folding commutes with preimages along maps of parameters. -/
theorem foldSets_preimage_map (p : ℕ) (I : ∀ i : Fin (d + 1), IntSimplex (K i) l)
    (G : Fin j → Set (GraphInf F E (d + 1) l)) (f : Fin (m + 1) → Fin (l + 1))
    (γ : Fin (K 0 * j)) :
    foldSets p (fun i => (I i).spatial f) (fun β => GraphInf.map f ⁻¹' G β) γ =
      GraphInf.map f ⁻¹' foldSets p I G γ := by
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hg⟩, rfl⟩
    exact ⟨GraphInf.map f w, ⟨hw, hg⟩, (map_foldGraph p f w).symm⟩
  · rintro ⟨w, ⟨hw, hg⟩, hwz⟩
    have h1 : (foldGraph p w).1.1.2.2 = ExtSimplex.map f z.1.1.2.2 :=
      congrArg (fun y => y.1.1.2.2) hwz
    let w' : GraphInf F E (d + 1) m := (((w.1.1.1, w.1.1.2.1, z.1.1.2.2), w.1.2), w.2)
    have hmap : GraphInf.map f w' = w :=
      Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl h1.symm)) rfl) rfl
    refine ⟨w', ⟨?_, ?_⟩, ?_⟩
    · show GraphInf.map f w' ∈ G _
      rw [hmap]
      exact hw
    · have hg' : Gap (I 0) (finProdFinEquiv.symm γ).1 (w.1.1.2.1 0) w.1.1.2.2 := hg
      rw [show w.1.1.2.2 = ExtSimplex.map f z.1.1.2.2 from h1] at hg'
      exact hg'
    · have h2 : (GraphInf.map f z).1.1 = (foldGraph p w).1.1 := congrArg (fun y => y.1.1) hwz.symm
      refine Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) ?_) ?_
      · exact (congrArg Prod.fst h2).symm
      · exact (congrArg (fun y => y.2.1) h2).symm
      · exact congrArg (fun y => y.1.2) hwz
      · show w.2 = z.2
        exact congrArg (fun y => y.2) hwz

/-- Folding carries selections of intervals to unions along the smash product of Segal's map of
the first selection and the identity, cut down to the boxes of the other selections. -/
theorem foldSets_reindex (p : ℕ) {I : ∀ i : Fin (d + 1), IntSimplex (K i) l}
    {G : Fin j → Set (GraphInf F E (d + 1) l)} (hG : ∀ β, Avoids I (G β))
    (g : ∀ i : Fin (d + 1), Fin (K' i + 1) →o Fin (K i + 1))
    (h : @Quiver.Hom SegalGamma _ (K 0) (K' 0)) (hh : ∀ x, h.hom.toFun x = cutIndex (g 0) x)
    (f : @Quiver.Hom SegalGamma _ j j') (γ : Fin (K' 0 * j')) :
    foldSets p (fun i => (I i).reindex (g i))
        (fun β' => (⋃ β : Fin j, ⋃ (_ : f.hom.toFun β.succ = β'.succ), G β) ∩
          {z | z.1.1.2 ∈ boxFamily fun i => (I i).reindex (g i)}) γ =
      (⋃ γ' : Fin (K 0 * j), ⋃ (_ : (SegalGamma.smash.map
          ((h, f) : ((K 0, j) : SegalGamma × SegalGamma) ⟶ (K' 0, j'))).hom.toFun γ'.succ = γ.succ),
        foldSets p I G γ') ∩
        {z | z.1.1.2 ∈ boxFamily fun i : Fin d => (I i.succ).reindex (g i.succ)} := by
  ext z
  simp only [foldSets, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨w, ⟨⟨⟨β, hβ, hw⟩, hbox⟩, hg⟩, rfl⟩
    obtain ⟨a, ha⟩ := (hG β).exists_gap hw
    refine ⟨⟨finProdFinEquiv (a, β), (smash_map_succ_eq_iff h f _ γ).2 ⟨?_, ?_⟩, w, ?_, rfl⟩,
      fun i => hbox i.succ⟩
    · simp only [Equiv.symm_apply_apply]
      exact (hh _).trans ((gap_reindex_iff (I 0) (g 0) _ ha).1 hg)
    · simp only [Equiv.symm_apply_apply]
      exact hβ
    · simp only [Equiv.symm_apply_apply]
      exact ⟨hw, ha⟩
  · rintro ⟨⟨γ', hs, w, ⟨hw, ha⟩, rfl⟩, hbox⟩
    obtain ⟨ha', hβ⟩ := (smash_map_succ_eq_iff h f γ' γ).1 hs
    have hg : Gap ((I 0).reindex (g 0)) (finProdFinEquiv.symm γ).1 (w.1.1.2.1 0) w.1.1.2.2 :=
      (gap_reindex_iff (I 0) (g 0) _ ha).2 ((hh _).symm.trans ha')
    refine ⟨w, ⟨⟨⟨_, hβ, hw⟩, ?_⟩, hg⟩, rfl⟩
    intro i
    refine Fin.cases ?_ (fun i => hbox i) i
    exact ⟨((((I 0).reindex (g 0)).lt 0 _).trans hg.mem_box.1),
      hg.mem_box.2.trans (((I 0).reindex (g 0)).lt _ _)⟩

end CobordismSingularities.Looping
