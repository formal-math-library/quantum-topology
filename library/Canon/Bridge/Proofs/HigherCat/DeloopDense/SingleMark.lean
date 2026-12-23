import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bridge.Proofs.HigherCat.DeloopDense.SingleMark.Square
import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.UnderlyingEmKMonoidal

/-!
# Transformations out of a single mark

For a symmetric monoidal `(∞, k)`-category `C` and a multi-index `B` whose first `m` entries are
`⦋1⦌`, evaluation at `B` identifies the coherent transformations out of the diagram of morphisms
out of the image of `B` with the level of `C` there: the faces and the morphisms missing the cells
only see levels with no cell, which are contractible.

## Main results

* `HigherCat.Bridge.isWeakEquivalence_evalAt_singleMark`
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.Bridge

open InfinityCat

variable {m k : ℕ} {B : Fin (m + k) → SimplexCategory}

/-- A simplicial set contractible in one library is contractible in the other. -/
theorem isWeakEquivalence_from_of_toUnit {A : SSet.{0}} (h : IsWeakEquivalence (toUnit A)) :
    Canon.IsWeakEquivalence (terminal.from A) := by
  let e := (isTerminalTensorUnit (C := SSet.{0})).uniqueUpToIso terminalIsTerminal
  have h₁ := ((isWeakEquivalence_iff _).2 h).comp (Canon.IsWeakEquivalence.of_isIso e.hom)
  rwa [terminal.hom_ext (toUnit A ≫ e.hom) (terminal.from A)] at h₁

/-- A contractible level stays contractible in the cobar construction. -/
theorem isWeakEquivalence_from_replacement {J : Type} [SmallCategory J] {G : J ⥤ SSet.{0}} {d : J}
    (h : IsWeakEquivalence (toUnit (G.obj d))) :
    Canon.IsWeakEquivalence
      (terminal.from ((Canon.InjectiveReplacement.obj G).obj d)) := by
  have hu := Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit G d
  refine (Canon.IsWeakEquivalence.comp_iff_right hu).1 ?_
  have e := terminal.comp_from ((Canon.InjectiveReplacement.unit G).app d)
  rw [e]
  exact isWeakEquivalence_from_of_toUnit h

/-- The second component of the index functor on a morphism from the unit to the cells. -/
theorem pointedIndex_map_snd_le {K K' : (Fin (m + k) → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
    (a : (0 : Fin 2) ⟶ 1) :
    ((pointedIndex m k).map ((a, g) : ((0 : Fin 2), K) ⟶ ((1 : Fin 2), K'))).2 =
      (tailIndex m k).op.map g :=
  Category.id_comp _

section

variable (hB : ∀ i : Fin m, (B (Fin.castAdd k i)).len = 1)
variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k} (hC : IsSymmetricMonoidalComplete C)

/-- The diagram of levels of `C` over the pointed index. -/
abbrev markLevels (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k) :
    PointedIndex m k ⥤ SSet.{0} :=
  pointedIndex m k ⋙ Functor.uncurry.obj C

include hC

/-- The levels are Kan complexes. -/
theorem kanComplex_markLevels (d : PointedIndex m k) :
    SSet.KanComplex ((markLevels m C).obj d) :=
  (hC.2 _).2.1 _

/-- The maps out of the morphisms that miss the cells are contractible. -/
theorem isContractibleOn_markBase :
    Canon.mapSpace.IsContractibleOn (markBase B).toFunctor
      (Canon.InjectiveReplacement.obj (markLevels m C)) := by
  classical
  obtain ⟨t, r, htr, -, hfix⟩ := exists_collapse_lift (B := B)
    (Set.range (Fin.castAdd k : Fin m → _)) fun _ => 0
  let T := collapseIndex B (Set.range (Fin.castAdd k : Fin m → _))
  let f : (markDiagram B).obj ((0 : Fin 2), op T) :=
    Prod.mkHom (InducedCategory.homMk ⟨fun _ => (0 : Fin 1), rfl⟩) ((tailIndex m k).map t).op
  refine Canon.mapSpace.isContractibleOn_of_bijective
    (j := ((0 : Fin 2), op T)) ⟨f, fun _ _ => rfl⟩
    (fun d => ⟨fun θ θ' h => ?_, fun p => ?_⟩)
    (isWeakEquivalence_from_replacement (hC.1.isWeakEquivalence_toUnit_obj_zero _))
  · obtain ⟨ε, ⟨K⟩⟩ := d
    have h₂ : ∀ j : Fin k, θ.2.unop (Fin.natAdd m j) ≫ t (Fin.natAdd m j) =
        θ'.2.unop (Fin.natAdd m j) ≫ t (Fin.natAdd m j) := fun j => by
      have e := congrArg (fun p : (markBase B).toFunctor.obj (ε, op K) => p.1.2) h
      obtain ⟨a, g⟩ := θ
      obtain ⟨a', g'⟩ := θ'
      obtain rfl | rfl : ε = 0 ∨ ε = 1 := by fin_cases ε <;> simp
      · obtain rfl : a = 𝟙 _ := Subsingleton.elim _ _
        obtain rfl : a' = 𝟙 _ := Subsingleton.elim _ _
        change f.2 ≫ ((pointedIndex m k).map ((𝟙 _, g) : (((0 : Fin 2), op T) : PointedIndex m k) ⟶
            ((0 : Fin 2), op K))).2 =
          f.2 ≫ ((pointedIndex m k).map ((𝟙 _, g') : (((0 : Fin 2), op T) : PointedIndex m k) ⟶
            ((0 : Fin 2), op K))).2 at e
        erw [pointedIndex_map_snd_zero, pointedIndex_map_snd_zero] at e
        exact congrFun (congrArg Quiver.Hom.unop e) j
      · change f.2 ≫ ((pointedIndex m k).map ((a, g) : (((0 : Fin 2), op T) : PointedIndex m k) ⟶
            ((1 : Fin 2), op K))).2 =
          f.2 ≫ ((pointedIndex m k).map ((a', g') : (((0 : Fin 2), op T) : PointedIndex m k) ⟶
            ((1 : Fin 2), op K))).2 at e
        erw [pointedIndex_map_snd_le, pointedIndex_map_snd_le] at e
        exact congrFun (congrArg Quiver.Hom.unop e) j
    refine Prod.ext (Subsingleton.elim _ _) (Quiver.Hom.unop_inj (funext fun i => ?_))
    induction i using Fin.addCases with
    | left i =>
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
      have : Subsingleton (Fin ((T (Fin.castAdd k i)).len + 1)) := by
        rw [show T (Fin.castAdd k i) = _ from collapseIndex_of_mem ⟨i, rfl⟩]
        exact inferInstanceAs (Subsingleton (Fin 1))
      exact Subsingleton.elim _ _
    | right j =>
      have e := congrArg (· ≫ r (Fin.natAdd m j)) (h₂ j)
      simp only [Category.assoc] at e
      rw [show t (Fin.natAdd m j) ≫ r (Fin.natAdd m j) = 𝟙 _ from congrFun htr _] at e
      exact (Category.comp_id _).symm.trans (e.trans (Category.comp_id _))
  · obtain ⟨ε, ⟨K⟩⟩ := d
    obtain ⟨p, hp⟩ := p
    have hval : ∀ (σ : K ⟶ B), (∀ i, σ (Fin.castAdd k i) = (K (Fin.castAdd k i)).const _ 0) →
        σ ≫ r ≫ t = σ := fun σ hσ => hfix K σ (by
      rintro _ ⟨i, rfl⟩ x
      rw [hσ i]
      rfl)
    have hzero : ∀ (q : (markDiagram B).obj (ε, op K)), q ∈ (markBase B).obj (ε, op K) →
        q.1 = p.1 := fun q hq => InducedCategory.hom_ext (Pointed.Hom.ext (funext fun i =>
      ((hq i _).trans q.1.hom.map_point).trans ((hp i _).trans p.1.hom.map_point).symm))
    obtain rfl | rfl : ε = 0 ∨ ε = 1 := by fin_cases ε <;> simp
    · let σ : K ⟶ B := Fin.addCases (fun i => (K (Fin.castAdd k i)).const _ 0) fun j => p.2.unop j
      refine ⟨(𝟙 _, (σ ≫ r).op), Subtype.ext (CategoryTheory.Prod.hom_ext
        (hzero _ (Subtype.property _)) ?_)⟩
      change f.2 ≫ ((pointedIndex m k).map ((𝟙 _, (σ ≫ r).op) :
        (((0 : Fin 2), op T) : PointedIndex m k) ⟶ ((0 : Fin 2), op K))).2 = p.2
      erw [pointedIndex_map_snd_zero]
      refine Quiver.Hom.unop_inj (funext fun j => ?_)
      refine Eq.trans ?_ ((congrFun (hval σ fun i => Fin.addCases_left i)
        (Fin.natAdd m j)).trans (Fin.addCases_right j))
      exact Category.assoc (σ (Fin.natAdd m j)) (r (Fin.natAdd m j)) (t (Fin.natAdd m j))
    · let σ : K ⟶ B := Fin.addCases (fun i => (K (Fin.castAdd k i)).const _ 0) fun j => p.2.unop j
      refine ⟨(homOfLE (Fin.zero_le _), (σ ≫ r).op), Subtype.ext (CategoryTheory.Prod.hom_ext
        (hzero _ (Subtype.property _)) ?_)⟩
      change f.2 ≫ ((pointedIndex m k).map ((homOfLE (Fin.zero_le _), (σ ≫ r).op) :
        (((0 : Fin 2), op T) : PointedIndex m k) ⟶ ((1 : Fin 2), op K))).2 = p.2
      erw [pointedIndex_map_snd_le]
      refine Quiver.Hom.unop_inj (funext fun j => ?_)
      refine Eq.trans ?_ ((congrFun (hval σ fun i => Fin.addCases_left i)
        (Fin.natAdd m j)).trans (Fin.addCases_right j))
      exact Category.assoc (σ (Fin.natAdd m j)) (r (Fin.natAdd m j)) (t (Fin.natAdd m j))

include hB

/-- The maps out of a meet of faces are contractible. -/
theorem isContractibleOn_inf_markFace (R : Finset (Fin m × Fin 2)) (hR : R.Nonempty) :
    Canon.mapSpace.IsContractibleOn (R.inf (markFace B)).toFunctor
      (Canon.InjectiveReplacement.obj (markLevels m C)) := by
  classical
  by_cases hc : ∀ p ∈ R, ∀ q ∈ R, p.1 = q.1 → p.2 = q.2
  · let v : ∀ i, Fin ((B i).len + 1) := fun l =>
      if ∃ p ∈ R, Fin.castAdd k p.1 = l ∧ p.2 = 1 then Fin.last _ else 0
    have hv : ∀ p ∈ R, (v (Fin.castAdd k p.1) : ℕ) = p.2 := fun p hp => by
      dsimp only [v]
      split_ifs with h
      · obtain ⟨q, hq, he, h1⟩ := h
        rw [hc p hp q hq (Fin.castAdd_injective _ _ he).symm, h1]
        exact hB p.1
      · have : p.2 = 0 := (Fin.exists_fin_two (p := fun e => p.2 = e)).1 ⟨_, rfl⟩ |>.resolve_right
          fun h1 => h ⟨p, hp, rfl, h1⟩
        rw [this]
        rfl
    obtain ⟨t, r, htr, hval, hfix⟩ := exists_collapse_lift (B := B)
      {l | ∃ p ∈ R, Fin.castAdd k p.1 = l} v
    let T := collapseIndex B {l | ∃ p ∈ R, Fin.castAdd k p.1 = l}
    let f : (((1 : Fin 2), op B) : PointedIndex m k) ⟶ ((1 : Fin 2), op T) := (𝟙 _, t.op)
    have hf : f ∈ (R.inf (markFace B)).obj ((1 : Fin 2), op T) := by
      rw [Canon.mapSpace.mem_finset_inf]
      intro p hp x
      exact (congrArg Fin.val (hval _ ⟨p, hp, rfl⟩ x)).trans (hv p hp)
    refine Canon.mapSpace.isContractibleOn_of_bijective (j := ((1 : Fin 2), op T)) ⟨f, hf⟩
      (fun d => ⟨fun θ θ' h => ?_, fun p => ?_⟩) (isWeakEquivalence_from_replacement ?_)
    · have e := congrArg (fun p : (R.inf (markFace B)).toFunctor.obj d => p.1.2) h
      change t.op ≫ θ.2 = t.op ≫ θ'.2 at e
      have hs : r.op ≫ t.op = 𝟙 (op T) := by rw [← op_comp, htr, op_id]
      have e' := congrArg (r.op ≫ ·) e
      simp only [← Category.assoc, hs] at e'
      exact Prod.ext (Subsingleton.elim _ _)
        ((Category.id_comp _).symm.trans (e'.trans (Category.id_comp _)))
    · obtain ⟨g, hg⟩ := p
      obtain ⟨ε, ⟨K⟩⟩ := d
      obtain ⟨rfl, σ, rfl⟩ := exists_hom_eq g
      rw [Canon.mapSpace.mem_finset_inf] at hg
      have hσ : σ ≫ r ≫ t = σ := hfix K σ (by
        rintro _ ⟨p, hp, rfl⟩ x
        exact Fin.ext ((hg p hp x).trans (hv p hp).symm))
      refine ⟨(𝟙 _, (σ ≫ r).op), Subtype.ext (Prod.ext (Subsingleton.elim _ _) ?_)⟩
      exact congrArg Quiver.Hom.op ((Category.assoc _ _ _).trans hσ)
    · obtain ⟨p, hp⟩ := hR
      refine underlyingEm.isWeakEquivalence_toUnit_obj hC.1 T p.1 ?_
      exact congrArg SimplexCategory.len (collapseIndex_of_mem ⟨p, hp, rfl⟩)
  · simp only [not_forall] at hc
    obtain ⟨p, hp, q, hq, he, hne⟩ := hc
    refine Canon.mapSpace.isContractibleOn_of_isEmpty fun d => ⟨fun g => hne ?_⟩
    obtain ⟨g, hg⟩ := g
    rw [Canon.mapSpace.mem_finset_inf] at hg
    obtain ⟨i, e⟩ := p
    obtain ⟨i', e'⟩ := q
    subst he
    exact Fin.ext ((hg _ hp 0).symm.trans (hg _ hq 0))

/-- Restriction to the morphisms out of the multi-index is a weak equivalence. -/
theorem isWeakEquivalence_precomp_markMap :
    IsWeakEquivalence (coherentNat.precomp
      (Functor.whiskerRight (markMap B) discrete.{0}) (markLevels m C)) := by
  have hY := Canon.InjectiveReplacement.isInjectivelyFibrant
    (kanComplex_markLevels (m := m) hC)
  have hP : Canon.mapSpace.IsContractibleOn ((markBase B).preimage (markMap B)).toFunctor
      (Canon.InjectiveReplacement.obj (markLevels m C)) := by
    rw [preimage_markBase_eq hB]
    exact Canon.mapSpace.isContractibleOn_finset_sup hY _ _
      fun R _ hR => isContractibleOn_inf_markFace hB hC R hR
  have h := (isWeakEquivalence_iff _).1 (Canon.mapSpace.isWeakEquivalence_precomp_of_isPushout hY
    (isPushout_markSquare hB) hP (isContractibleOn_markBase hC))
  rw [precomp_eq]
  exact (isWeakEquivalence_of_isIso _).comp (h.comp (isWeakEquivalence_of_isIso _))

/-- Evaluation at a single mark is a weak equivalence. -/
theorem isWeakEquivalence_evalAt_singleMark {x : SegalGamma × (Fin k → SimplexCategory)ᵒᵖ}
    (u : x ⟶ (pointedIndex m k).obj ((1 : Fin 2), op B)) [IsIso u] :
    IsWeakEquivalence (coherentNat.evalAt (F := pointedIndex m k ⋙ Canon.mapSpace.corep x)
      (G := markLevels m C) ((1 : Fin 2), op B) u) := by
  let w : UniversalElement (coyoneda.obj (op (((1 : Fin 2), op B) : PointedIndex m k)))
      ((1 : Fin 2), op B) :=
    { elt := 𝟙 _
      arrow := fun p => p
      map_arrow := fun p => Category.id_comp p
      arrow_map := fun f => Category.id_comp f }
  have h₁ := (isWeakEquivalence_precomp_markMap hB hC).comp
    (w.isWeakEquivalence_evalAt (markLevels m C))
  rw [coherentNat.precomp_evalAt] at h₁
  let α : pointedIndex m k ⋙ Canon.mapSpace.corep
      ((pointedIndex m k).obj ((1 : Fin 2), op B)) ⟶ pointedIndex m k ⋙ Canon.mapSpace.corep x :=
    Functor.whiskerLeft (pointedIndex m k) (Canon.mapSpace.corepMap u)
  have hα : ∀ d, IsWeakEquivalence (α.app d) := fun d => by
    have : IsIso (α.app d) := by dsimp only [α]; infer_instance
    exact isWeakEquivalence_of_isIso _
  have h₂ := (isWeakEquivalence_precomp hα (kanComplex_markLevels hC)).comp h₁
  rw [coherentNat.precomp_evalAt] at h₂
  convert h₂ using 2
  change u = u ≫ (pointedIndex m k).map (𝟙 _)
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

end

end HigherCat.Bridge
