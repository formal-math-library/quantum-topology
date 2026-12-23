import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.CategoryTheory.InfinityOne.Cat
import Canon.Lemmas.Quasicategory.OverUnder

/-!
# Tests for the over-category and the under-category of a diagram

The restrictions `ev₀`, `ev₁` of arrows of diagrams, the constant diagrams `δ`, and the fibre
products `C/F` and `C_{F/}` of Gaitsgory–Rozenblyum §1.3.5 are tested on their values at vertices,
on the universal property of the iterated fibre product, on the standard simplices (the objects
of `Δ[n]/j` are the vertices `i ≤ j`, those of `Δ[n]_{j/}` the vertices `i ≥ j`) and against the
cone and cocone complexes of `Canon.AlgebraicTopology.Quasicategory.Colimit`.
-/

namespace SSet

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

/-- The over-category of a diagram `F` is, over `C`, the complex of cones on `F`: currying
identifies arrows of diagrams `Δ[1] ⊗ I ⟶ C` with diagrams of arrows `I ⟶ C^{Δ[1]}`, the
restrictions to the two ends with the evaluations at the two vertices, and `C` with
`C^{Δ[0]}`. -/
theorem exists_overCategory_iso_coneSpace {I C : SSet.{u}} (F : I ⟶ C) :
    ∃ e : overCategory F ≅ coneSpace F, e.hom ≫ pullback.snd _ _ = overCategory.π F :=
  OverUnder.exists_iso_coneForm (OverUnder.constMap_comp_map I C) (OverUnder.pointMap_comp_map F)

/-- The under-category of a diagram `F` is, over `C`, the complex of cocones on `F`. -/
theorem exists_underCategory_iso_coconeSpace {I C : SSet.{u}} (F : I ⟶ C) :
    ∃ e : underCategory F ≅ coconeSpace F, e.hom ≫ pullback.snd _ _ = underCategory.π F :=
  OverUnder.exists_iso_coneForm (OverUnder.pointMap_comp_map F) (OverUnder.constMap_comp_map I C)

namespace OverCategorySanity

/-! ### Restriction to the ends -/

/-- Value: the restriction of an arrow of diagrams to the end `i` takes at a vertex `x` of `I`
the value of the arrow at `(i, x)`. -/
theorem arrowEval_app_ev (I C : SSet.{u}) (i : Fin 2) (x : I _⦋0⦌)
    (g : ((ihom (Δ[1] ⊗ I)).obj C) _⦋0⦌) :
    ((ihom.ev I).app C).app _ (x, (arrowEval I C i).app _ g) =
      ((ihom.ev (Δ[1] ⊗ I)).app C).app _ ((stdSimplex.obj₀Equiv.symm i, x), g) :=
  OverUnder.ev_restr I C i x g

/-- Characterisation: on a family of arrows of diagrams `(Δ[1] ⊗ I) ⊗ T ⟶ C`, the restriction to
the end `i` is restriction along `{i} × I ⊗ T`. -/
theorem curry_comp_arrowEval {I C T : SSet.{u}} (h : (Δ[1] ⊗ I) ⊗ T ⟶ C) (i : Fin 2) :
    curry h ≫ arrowEval I C i =
      curry (lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 I) ▷ T ≫ h) :=
  OverUnder.curry_comp_restr h i

/-- Example: an edge `e` of `C` is an arrow between constant diagrams of shape `I`; its end `i`
is the constant diagram at the vertex `i` of `e` (fails if the two ends are exchanged). -/
theorem edge_comp_arrowEval (I : SSet.{u}) {C : SSet.{u}} (e : Δ[1] ⟶ C) (i : Fin 2) :
    curry (fst (Δ[1] ⊗ I) Δ[0] ≫ fst Δ[1] I ≫ e) ≫ arrowEval I C i =
      const (e.app _ (stdSimplex.obj₀Equiv.symm i)) ≫ constDiagram I C :=
  OverUnder.constArrow_comp_restr I e i

/-- Example: the identity arrow of a constant diagram has both ends that constant diagram. -/
theorem constDiagram_comp_arrowEval (I C : SSet.{u}) (i : Fin 2) :
    constDiagram (Δ[1] ⊗ I) C ≫ arrowEval I C i = constDiagram I C :=
  OverUnder.constMap_comp_pre C _

/-- Non-example: the two restrictions differ, already for arrows of `Δ[1]`. -/
theorem arrowEval_zero_ne_one :
    arrowEval (Δ[0] : SSet.{u}) Δ[1] 0 ≠ arrowEval (Δ[0] : SSet.{u}) Δ[1] 1 := fun h ↦ by
  have h₀ := edge_comp_arrowEval (Δ[0] : SSet.{u}) (𝟙 Δ[1]) 0
  have h₁ := edge_comp_arrowEval (Δ[0] : SSet.{u}) (𝟙 Δ[1]) 1
  rw [h] at h₀
  have key := h₀.symm.trans h₁
  have e : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌,
      ((ihom.ev Δ[0]).app (Δ[1] : SSet.{u})).app _ (OverUnder.pt,
        ((const (NatTrans.app (𝟙 (Δ[1] : SSet.{u})) _ v) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          constDiagram Δ[0] Δ[1]).app (op ⦋0⦌) OverUnder.pt) = v := fun v ↦
    (congrArg (fun z ↦ ((ihom.ev Δ[0]).app (Δ[1] : SSet.{u})).app (op ⦋0⦌) (OverUnder.pt,
      (constDiagram Δ[0] Δ[1]).app (op ⦋0⦌) z)) (InitialVertex.const_app_zero _ _)).trans
        (OverUnder.ev_constMap Δ[0] OverUnder.pt v)
  have h01 : (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) =
      stdSimplex.obj₀Equiv.symm 1 :=
    (e _).symm.trans ((congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[0]).obj Δ[1] ↦
      ((ihom.ev Δ[0]).app (Δ[1] : SSet.{u})).app (op ⦋0⦌) (OverUnder.pt,
        k.app (op ⦋0⦌) OverUnder.pt)) key).trans (e _))
  exact absurd (stdSimplex.obj₀Equiv.symm.injective h01) (by decide)

/-! ### Constant diagrams -/

/-- Value: the constant diagram at `c` takes the value `c` at every vertex of `I`. -/
theorem constDiagram_app_ev (I : SSet.{u}) {C : SSet.{u}} (x : I _⦋0⦌) (c : C _⦋0⦌) :
    ((ihom.ev I).app C).app _ (x, (constDiagram I C).app _ c) = c :=
  OverUnder.ev_constMap I x c

/-- Example: `C` is the complex of diagrams of shape the point. -/
theorem isIso_constDiagram_point (C : SSet.{u}) : IsIso (constDiagram Δ[0] C) :=
  OverUnder.isIso_constMap_point C

/-- The source's form: the constant diagrams are the composite of `C ≅ C^{Δ[0]}` with the
restriction along the map `I ⟶ Δ[0]`. -/
theorem constDiagram_eq_point_comp_pre (I C : SSet.{u}) :
    constDiagram I C =
      constDiagram Δ[0] C ≫ (MonoidalClosed.pre (stdSimplex.isTerminalObj₀.from I)).app C :=
  (OverUnder.constMap_comp_pre C _).symm

/-- Characterisation: restricting a constant diagram along a map of shapes gives the constant
diagram. -/
theorem constDiagram_comp_pre {I J : SSet.{u}} (C : SSet.{u}) (g : J ⟶ I) :
    constDiagram I C ≫ (MonoidalClosed.pre g).app C = constDiagram J C :=
  OverUnder.constMap_comp_pre C g

/-- Non-example: not every diagram is constant: the identity of `Δ[1]` is not, so the constant
diagrams of shape `Δ[1]` in `Δ[1]` are not all diagrams. -/
theorem not_isIso_constDiagram_interval : ¬ IsIso (constDiagram (Δ[1] : SSet.{u}) Δ[1]) :=
  OverUnder.not_isIso_constMap_interval

/-! ### The over-category -/

section Over

variable {I C : SSet.{u}} (F : I ⟶ C)

/-- The `C`-leg: the end `0` of the arrow of an object `(c, φ)` of `C/F` is the constant diagram
at `c`. -/
theorem overCategory_toArrow_arrowEval_zero :
    overCategory.toArrow F ≫ arrowEval I C 0 = overCategory.π F ≫ constDiagram I C := by
  have h := pullback.condition (f := lift (arrowEval I C 0) (arrowEval I C 1))
    (g := lift (constDiagram I C) (curry (fst I C ≫ F))) =≫ fst _ _
  simp only [Category.assoc, lift_fst] at h
  exact h

/-- The `{F}`-leg: the end `1` of the arrow of an object of `C/F` is the diagram `F`, the vertex
`Δ[0] ⟶ C^I` of `F`. -/
theorem overCategory_toArrow_arrowEval_one :
    overCategory.toArrow F ≫ arrowEval I C 1 =
      stdSimplex.isTerminalObj₀.from _ ≫ curry (fst I Δ[0] ≫ F) := by
  have h := pullback.condition (f := lift (arrowEval I C 0) (arrowEval I C 1))
    (g := lift (constDiagram I C) (curry (fst I C ≫ F))) =≫ snd _ _
  simp only [Category.assoc, lift_snd] at h
  exact h.trans ((OverUnder.comp_pointMap F _).trans (OverUnder.from_comp_curry F _).symm)

/-- A map to `C/F` is determined by its object and its arrow. -/
theorem overCategory_hom_ext {T : SSet.{u}} {f g : T ⟶ overCategory F}
    (h₁ : f ≫ overCategory.toArrow F = g ≫ overCategory.toArrow F)
    (h₂ : f ≫ overCategory.π F = g ≫ overCategory.π F) : f = g :=
  pullback.hom_ext h₁ h₂

/-- The source's form, the iterated fibre product `C ×_{C^I} C^{Δ[1] ⊗ I} ×_{C^I} {F}`: a family of
objects `c` of `C` with a family of arrows of diagrams `φ` whose end `0` is the constant diagram
at `c` and whose end `1` is `F` is a unique map to `C/F`. -/
theorem overCategory_existsUnique_lift {T : SSet.{u}} (c : T ⟶ C)
    (φ : T ⟶ (ihom (Δ[1] ⊗ I)).obj C) (h₀ : φ ≫ arrowEval I C 0 = c ≫ constDiagram I C)
    (h₁ : φ ≫ arrowEval I C 1 = stdSimplex.isTerminalObj₀.from T ≫ curry (fst I Δ[0] ≫ F)) :
    ∃! f : T ⟶ overCategory F, f ≫ overCategory.toArrow F = φ ∧ f ≫ overCategory.π F = c := by
  have cond : φ ≫ lift (arrowEval I C 0) (arrowEval I C 1) =
      c ≫ lift (constDiagram I C) (curry (fst I C ≫ F)) := by
    rw [comp_lift, comp_lift, h₀, h₁, OverUnder.from_comp_curry, OverUnder.comp_pointMap]
  exact ⟨pullback.lift φ c cond, ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩,
    fun f hf ↦ pullback.hom_ext (hf.1.trans (pullback.lift_fst _ _ _).symm)
      (hf.2.trans (pullback.lift_snd _ _ _).symm)⟩

end Over

/-- Example: the objects of `Δ[n]/j` are the vertices `c ≤ j` (those with an arrow `c → j`; fails
if arrows went from `F` to the constant diagram, or if both legs were taken at one end). -/
theorem overCategory_stdSimplex_range_proj (n : ℕ) (j : Fin (n + 1)) :
    Set.range ((overCategory.π
      (const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[n])).app (op ⦋0⦌)) =
        {c | stdSimplex.obj₀Equiv c ≤ j} :=
  OverUnder.range_snd_over j

/-- Example: an object of `Δ[n]/j` is determined by its vertex of `Δ[n]`: there is one arrow
`c → j`. -/
theorem overCategory_stdSimplex_proj_injective (n : ℕ) (j : Fin (n + 1)) :
    Function.Injective ((overCategory.π
      (const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[n])).app (op ⦋0⦌)) :=
  OverUnder.snd_injective (by decide)

/-- Non-example: the vertex `1` of `Δ[1]` is not an object of `Δ[1]/0`. -/
theorem overCategory_stdSimplex_one_zero (v : (overCategory
    (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) _⦋0⦌) :
    (overCategory.π _).app (op ⦋0⦌) v = stdSimplex.obj₀Equiv.symm 0 := by
  have h : (overCategory.π (const (stdSimplex.obj₀Equiv.symm 0) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (op ⦋0⦌) v ∈ {c | stdSimplex.obj₀Equiv c ≤ 0} :=
    (overCategory_stdSimplex_range_proj 1 0) ▸ Set.mem_range_self v
  exact stdSimplex.obj₀Equiv.injective (le_antisymm h (Fin.zero_le _))

/-! ### The under-category -/

section Under

variable {I C : SSet.{u}} (F : I ⟶ C)

/-- The `{F}`-leg: the end `0` of the arrow of an object of `C_{F/}` is the diagram `F`. -/
theorem underCategory_toArrow_arrowEval_zero :
    underCategory.toArrow F ≫ arrowEval I C 0 =
      stdSimplex.isTerminalObj₀.from _ ≫ curry (fst I Δ[0] ≫ F) := by
  have h := pullback.condition (f := lift (arrowEval I C 0) (arrowEval I C 1))
    (g := lift (curry (fst I C ≫ F)) (constDiagram I C)) =≫ fst _ _
  simp only [Category.assoc, lift_fst] at h
  exact h.trans ((OverUnder.comp_pointMap F _).trans (OverUnder.from_comp_curry F _).symm)

/-- The `C`-leg: the end `1` of the arrow of an object `(c, φ)` of `C_{F/}` is the constant
diagram at `c`. -/
theorem underCategory_toArrow_arrowEval_one :
    underCategory.toArrow F ≫ arrowEval I C 1 = underCategory.π F ≫ constDiagram I C := by
  have h := pullback.condition (f := lift (arrowEval I C 0) (arrowEval I C 1))
    (g := lift (curry (fst I C ≫ F)) (constDiagram I C)) =≫ snd _ _
  simp only [Category.assoc, lift_snd] at h
  exact h

/-- A map to `C_{F/}` is determined by its object and its arrow. -/
theorem underCategory_hom_ext {T : SSet.{u}} {f g : T ⟶ underCategory F}
    (h₁ : f ≫ underCategory.toArrow F = g ≫ underCategory.toArrow F)
    (h₂ : f ≫ underCategory.π F = g ≫ underCategory.π F) : f = g :=
  pullback.hom_ext h₁ h₂

/-- The source's form, the iterated fibre product `{F} ×_{C^I} C^{Δ[1] ⊗ I} ×_{C^I} C`: a family of
objects `c` of `C` with a family of arrows of diagrams `φ` whose end `0` is `F` and whose end `1`
is the constant diagram at `c` is a unique map to `C_{F/}`. -/
theorem underCategory_existsUnique_lift {T : SSet.{u}} (c : T ⟶ C)
    (φ : T ⟶ (ihom (Δ[1] ⊗ I)).obj C)
    (h₀ : φ ≫ arrowEval I C 0 = stdSimplex.isTerminalObj₀.from T ≫ curry (fst I Δ[0] ≫ F))
    (h₁ : φ ≫ arrowEval I C 1 = c ≫ constDiagram I C) :
    ∃! f : T ⟶ underCategory F,
      f ≫ underCategory.toArrow F = φ ∧ f ≫ underCategory.π F = c := by
  have cond : φ ≫ lift (arrowEval I C 0) (arrowEval I C 1) =
      c ≫ lift (curry (fst I C ≫ F)) (constDiagram I C) := by
    rw [comp_lift, comp_lift, h₀, h₁, OverUnder.from_comp_curry, OverUnder.comp_pointMap]
  exact ⟨pullback.lift φ c cond, ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩,
    fun f hf ↦ pullback.hom_ext (hf.1.trans (pullback.lift_fst _ _ _).symm)
      (hf.2.trans (pullback.lift_snd _ _ _).symm)⟩

end Under

/-- Example: the objects of `Δ[n]_{j/}` are the vertices `c ≥ j` (those with an arrow `j → c`;
fails if arrows went from the constant diagram to `F`). -/
theorem underCategory_stdSimplex_range_proj (n : ℕ) (j : Fin (n + 1)) :
    Set.range ((underCategory.π
      (const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[n])).app (op ⦋0⦌)) =
        {c | j ≤ stdSimplex.obj₀Equiv c} :=
  OverUnder.range_snd_under j

/-- Example: an object of `Δ[n]_{j/}` is determined by its vertex of `Δ[n]`. -/
theorem underCategory_stdSimplex_proj_injective (n : ℕ) (j : Fin (n + 1)) :
    Function.Injective ((underCategory.π
      (const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[n])).app (op ⦋0⦌)) :=
  OverUnder.snd_injective (by decide)

/-- Non-example: the vertex `0` of `Δ[1]` is not an object of `Δ[1]_{1/}`. -/
theorem underCategory_stdSimplex_one_one (v : (underCategory
    (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) _⦋0⦌) :
    (underCategory.π _).app (op ⦋0⦌) v = stdSimplex.obj₀Equiv.symm 1 := by
  have h : (underCategory.π (const (stdSimplex.obj₀Equiv.symm 1) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (op ⦋0⦌) v ∈ {c | 1 ≤ stdSimplex.obj₀Equiv c} :=
    (underCategory_stdSimplex_range_proj 1 1) ▸ Set.mem_range_self v
  exact stdSimplex.obj₀Equiv.injective (le_antisymm (Fin.le_last _) h)

end OverCategorySanity

end SSet
