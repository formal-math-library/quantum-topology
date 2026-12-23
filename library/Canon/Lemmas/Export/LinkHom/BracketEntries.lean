/-
Chain maps between Khovanov brackets by their entries.
-/
import Canon.Lemmas.BarNatan.BracketHom
import Canon.Lemmas.BarNatan.BracketMapHom

/-!
# Every chain map between brackets is given by entries

A chain map between the Khovanov brackets of two tangle diagrams, regarded modulo the local
relations, is the chain map of a family of entries between the states of the two diagrams.

## Main result

* `BarNatan.exists_eq_bracketMap`.
-/

open CategoryTheory

namespace BarNatan

variable {s : List Bool} {X Y : OrientedTangleDiagram s} {so : LinearOrder X.State}
  {so' : LinearOrder Y.State}

/-- A chain map between the cube complexes of two diagrams has entries that commute with the
differentials and vanish between states of different degrees. -/
theorem exists_eq_cubeMatrix
    (g : cubeComplex X.cubeEdgeMap
        (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable X.toTangleDiagram).1 inferInstance so
        X.numNegative ⟶
      cubeComplex Y.cubeEdgeMap
        (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable Y.toTangleDiagram).1 inferInstance so'
        Y.numNegative) :
    ∃ f : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶
      Cob3l.of (Y.smoothing a'),
      IsChainMap X Y f ∧
        (∀ j, g.f j = cubeMatrix f so X.numNegative j so' Y.numNegative j) ∧
        ∀ a a', (cubeHeight a : ℤ) - X.numNegative ≠ cubeHeight a' - Y.numNegative →
          f a a' = 0 := by
  classical
  let f : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶
      Cob3l.of (Y.smoothing a') :=
    fun a a' =>
      if h : ∃ j p q, cubeVertex so X.numNegative j p = a ∧
          cubeVertex so' Y.numNegative j q = a' then
        eqToHom (congrArg (fun t => Cob3l.of (X.smoothing t))
            h.choose_spec.choose_spec.choose_spec.1.symm) ≫
          g.f h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose ≫
          eqToHom (congrArg (fun t => Cob3l.of (Y.smoothing t))
            h.choose_spec.choose_spec.choose_spec.2)
      else 0
  have hg : ∀ j, g.f j = cubeMatrix f so X.numNegative j so' Y.numNegative j := by
    intro j
    funext p q
    have key : ∀ j' p' q', j' = j →
        cubeVertex so X.numNegative j' p' = cubeVertex so X.numNegative j p →
        cubeVertex so' Y.numNegative j' q' = cubeVertex so' Y.numNegative j q →
        ∀ (h₁ : Cob3l.of (X.smoothing (cubeVertex so X.numNegative j p)) =
            Cob3l.of (X.smoothing (cubeVertex so X.numNegative j' p')))
          (h₂ : Cob3l.of (Y.smoothing (cubeVertex so' Y.numNegative j' q')) =
            Cob3l.of (Y.smoothing (cubeVertex so' Y.numNegative j q))),
          eqToHom h₁ ≫ g.f j' p' q' ≫ eqToHom h₂ = g.f j p q := by
      rintro j' p' q' rfl hp hq
      obtain rfl := cubeVertex_injective _ _ _ hp
      obtain rfl := cubeVertex_injective _ _ _ hq
      intro h₁ h₂
      exact (Category.id_comp _).trans (Category.comp_id _)
    show g.f j p q = f _ _
    have h : ∃ j' p' q', cubeVertex so X.numNegative j' p' = cubeVertex so X.numNegative j p ∧
        cubeVertex so' Y.numNegative j' q' = cubeVertex so' Y.numNegative j q :=
      ⟨j, p, q, rfl, rfl⟩
    simp only [f, dif_pos h]
    refine (key _ _ _ ?_ h.choose_spec.choose_spec.choose_spec.1
      h.choose_spec.choose_spec.choose_spec.2 _ _).symm
    have h₁ := (mem_cubeLayer_iff _ _ _).1
      (cubeVertex_mem so X.numNegative h.choose h.choose_spec.choose)
    rw [h.choose_spec.choose_spec.choose_spec.1,
      (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so X.numNegative j p)] at h₁
    omega
  have hsupp : ∀ a a', (cubeHeight a : ℤ) - X.numNegative ≠ cubeHeight a' - Y.numNegative →
      f a a' = 0 := by
    intro a a' h
    refine dif_neg ?_
    rintro ⟨j, p, q, rfl, rfl⟩
    have h₁ := (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so X.numNegative j p)
    have h₂ := (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so' Y.numNegative j q)
    omega
  have hzero : ∀ j a a', a ∈ cubeLayer X.Crossing X.numNegative j →
      a' ∉ cubeLayer Y.Crossing Y.numNegative j → f a a' = 0 := fun j a a' ha ha' =>
    hsupp a a' fun h => ha' ((mem_cubeLayer_iff _ _ _).2 (by
      have := (mem_cubeLayer_iff _ _ _).1 ha
      omega))
  have hzero' : ∀ j a a', a ∉ cubeLayer X.Crossing X.numNegative j →
      a' ∈ cubeLayer Y.Crossing Y.numNegative j → f a a' = 0 := fun j a a' ha ha' =>
    hsupp a a' fun h => ha ((mem_cubeLayer_iff _ _ _).2 (by
      have := (mem_cubeLayer_iff _ _ _).1 ha'
      omega))
  refine ⟨f, fun j a ha a' ha' => ?_, hg, hsupp⟩
  obtain ⟨p, rfl⟩ := exists_cubeVertex_eq so X.numNegative j a ha
  obtain ⟨q, rfl⟩ := exists_cubeVertex_eq so' Y.numNegative (j + 1) a' ha'
  have hc := g.comm j (j + 1)
  rw [hg, hg, cubeComplex_d_eq_cubeMatrix _ _ _ _ _ rfl,
    cubeComplex_d_eq_cubeMatrix _ _ _ _ _ rfl] at hc
  have hc' := (cubeMatrix_comp _ _ _ _ _ _ _ _ _ _ _).symm.trans
    (hc.trans (cubeMatrix_comp _ _ _ _ _ _ _ _ _ _ _))
  refine Eq.trans ?_ ((congrFun₂ hc' p q).trans ?_)
  · exact (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => by
      rw [hzero j _ t ha ht, Limits.zero_comp]).symm
  · exact Finset.sum_subset (Finset.subset_univ _) fun t _ ht => by
      rw [hzero' (j + 1) t _ ht ha', Limits.comp_zero]

/-- The components of the chain map of a family of entries are those entries. -/
theorem bracketMap_hom_f_apply
    (f : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
    (hf : IsChainMap X Y f) (r : ℤ) (a b) :
    (bracketMap X Y so so' f hf).hom.f r a b =
      f (cubeVertex so X.numNegative r a) (cubeVertex so' Y.numNegative r b) :=
  congrFun₂ ((bracketMap_hom_f X Y so so' f hf r).trans
    ((Category.id_comp _).trans (Category.comp_id _))) a b

/-- **Every chain map between brackets is the map of its entries**, which can be taken to vanish
between states of different degrees. -/
theorem exists_eq_bracketMap
    (ψ : (toKob s.length).obj (khovanovBracket X Fin.instLinearOrder so) ⟶
      (toKob s.length).obj (khovanovBracket Y Fin.instLinearOrder so')) :
    ∃ (f : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶
        Cob3l.of (Y.smoothing a'))
      (hf : IsChainMap X Y f), ψ = bracketMap X Y so so' f hf ∧
        (∀ r a b, ψ.hom.f r a b =
          f (cubeVertex so X.numNegative r a) (cubeVertex so' Y.numNegative r b)) ∧
        ∀ a a', (cubeHeight a : ℤ) - X.numNegative ≠ cubeHeight a' - Y.numNegative →
          f a a' = 0 := by
  obtain ⟨f, hf, hg, hsupp⟩ := exists_eq_cubeMatrix
    (eqToHom (toKob_obj_khovanovBracket_obj X inferInstance so).symm ≫ ψ.hom ≫
      eqToHom (toKob_obj_khovanovBracket_obj Y inferInstance so'))
  have he : ψ.hom = eqToHom (toKob_obj_khovanovBracket_obj X inferInstance so) ≫
      cubeComplexHom _ _ inferInstance so X.numNegative inferInstance so' Y.numNegative f hf ≫
        eqToHom (toKob_obj_khovanovBracket_obj Y inferInstance so').symm := by
    have h : eqToHom (toKob_obj_khovanovBracket_obj X inferInstance so).symm ≫ ψ.hom ≫
        eqToHom (toKob_obj_khovanovBracket_obj Y inferInstance so') =
        cubeComplexHom _ _ inferInstance so X.numNegative inferInstance so' Y.numNegative f hf :=
      HomologicalComplex.hom_ext _ _ fun j => hg j
    rw [← h]
    simp
  have hψ : ψ = bracketMap X Y so so' f hf := ObjectProperty.hom_ext _ he
  exact ⟨f, hf, hψ, fun r a b => hψ ▸ bracketMap_hom_f_apply f hf r a b, hsupp⟩

/-- The entries of a chain map between brackets are determined between states of one degree. -/
theorem entry_eq_of_bracketMap_eq
    {f g : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')}
    {hf : IsChainMap X Y f} {hg : IsChainMap X Y g}
    (h : bracketMap X Y so so' f hf = bracketMap X Y so so' g hg) {a : X.State} {a' : Y.State}
    (ha : (cubeHeight a : ℤ) - X.numNegative = cubeHeight a' - Y.numNegative) :
    f a a' = g a a' := by
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (cubeHeight a : ℤ) - X.numNegative = j := ⟨_, rfl⟩
  obtain ⟨p, rfl⟩ := exists_cubeVertex_eq so X.numNegative j a
    ((mem_cubeLayer_iff _ _ _).2 (by omega))
  obtain ⟨q, rfl⟩ := exists_cubeVertex_eq so' Y.numNegative j a'
    ((mem_cubeLayer_iff _ _ _).2 (by omega))
  exact (bracketMap_hom_f_apply f hf j p q).symm.trans
    ((congrArg (fun z => z.hom.f j p q) h).trans (bracketMap_hom_f_apply g hg j p q))

end BarNatan
