import Canon.AlgebraicTopology.Spectrum.Diagram.LevelModel
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import Mathlib.AlgebraicTopology.ModelCategory.Homotopy
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.Topology.CWComplex.Abstract.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic

universe w v v₁ u u₁

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra

section Relative

variable {C : Type u} [Category.{v} C] {E : Type u₁} [Category.{v₁} E] {D : Type w}
  (ev : D → E ⥤ C)

/-- Relative to the empty subcategory every map is a level equivalence. -/
theorem levelEquivalencesOn_empty [CategoryWithWeakEquivalences C] :
    levelEquivalencesOn ev ∅ = ⊤ := by
  ext X Y f
  exact ⟨fun _ => trivial, fun _ c => absurd c.2 (Set.notMem_empty _)⟩

/-- Relative to the empty subcategory every map is a level fibration. -/
theorem levelFibrationsOn_empty [CategoryWithFibrations C] :
    levelFibrationsOn ev ∅ = ⊤ := by
  ext X Y f
  exact ⟨fun _ => trivial, fun _ c => absurd c.2 (Set.notMem_empty _)⟩

/-- Relative to the empty subcategory the q-cofibrations are isomorphisms: such a map lifts
against itself. -/
theorem isIso_of_qCofibrationsOn_empty [CategoryWithWeakEquivalences C]
    [CategoryWithFibrations C] {X Y : E} (f : X ⟶ Y) (hf : qCofibrationsOn ev ∅ f) :
    IsIso f := by
  have : HasLiftingProperty f f := hf f ((inf_iff _ _ _).2
    ⟨fun c => absurd c.2 (Set.notMem_empty _), fun c => absurd c.2 (Set.notMem_empty _)⟩)
  let sq : CommSq (𝟙 X) f f (𝟙 Y) := ⟨by simp⟩
  exact ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩

/-- On diagram categories, if `P` contains a skeleton of `D` (every object is
isomorphic to one in `P`), the relative level equivalences are the absolute ones. -/
theorem levelEquivalencesOn_eq_of_skeleton {D : Type u₁} [Category.{v₁} D]
    [CategoryWithWeakEquivalences C] [(weakEquivalences C).RespectsIso] (P : Set D)
    (hP : ∀ d, ∃ c ∈ P, Nonempty (c ≅ d)) :
    levelEquivalencesOn (evaluation D C).obj P =
      levelWeakEquivalences (evaluation D C).obj := by
  ext X Y f
  refine ⟨fun h d => ?_, fun h c => h c⟩
  obtain ⟨c, hc, ⟨e⟩⟩ := hP d
  exact ((weakEquivalences C).arrow_mk_iso_iff
    (Arrow.isoMk (f := Arrow.mk (f.app c)) (g := Arrow.mk (f.app d)) (X.mapIso e) (Y.mapIso e)
      (f.naturality e.hom))).1 (h ⟨c, hc⟩)

/-- On diagram categories, if `P` contains a skeleton of `D` (every object is
isomorphic to one in `P`), the relative level fibrations are the absolute ones. -/
theorem levelFibrationsOn_eq_of_skeleton {D : Type u₁} [Category.{v₁} D]
    [CategoryWithFibrations C] [(fibrations C).RespectsIso] (P : Set D)
    (hP : ∀ d, ∃ c ∈ P, Nonempty (c ≅ d)) :
    levelFibrationsOn (evaluation D C).obj P = levelFibrations (evaluation D C).obj := by
  ext X Y f
  refine ⟨fun h d => ?_, fun h c => h c⟩
  obtain ⟨c, hc, ⟨e⟩⟩ := hP d
  exact ((fibrations C).arrow_mk_iso_iff
    (Arrow.isoMk (f := Arrow.mk (f.app c)) (g := Arrow.mk (f.app d)) (X.mapIso e) (Y.mapIso e)
      (f.naturality e.hom))).1 (h ⟨c, hc⟩)

/-- On diagram categories, with `F_d` the left adjoint of evaluation, the generators relative to
all of `D` are Riehl's projective generators `J_D`. -/
theorem generatingMapsOn_univ {D : Type u₁} [Category.{v₁} D]
    {K : Type u} [Category.{v} K] [HasCoproducts.{v₁} K] (J : MorphismProperty K) :
    generatingMapsOn (evaluation D K).obj Set.univ
      (fun d => evaluationLeftAdjoint K d) (fun d => evaluationAdjunctionRight K d) J =
      J.projectiveGenerators D := by
  ext X Y f
  exact ⟨fun ⟨d, _, h⟩ => ⟨d, h⟩, fun ⟨d, h⟩ => ⟨d, trivial, h⟩⟩

/-- Relative to the empty subcategory there are no generating maps. -/
theorem generatingMapsOn_empty (F : D → C ⥤ E) (adj : ∀ d, F d ⊣ ev d)
    (I : MorphismProperty C) : generatingMapsOn ev ∅ F adj I = ⊥ := by
  ext X Y f
  exact ⟨fun ⟨c, hc, _⟩ => absurd hc (Set.notMem_empty c), fun h => False.elim h⟩

/-- The localisation functor to `Ho_ℓ` inverts the relative level equivalences. -/
theorem isIso_levelHomotopyCategory_map [CategoryWithWeakEquivalences C] (P : Set D) {X Y : E}
    (f : X ⟶ Y) (hf : levelEquivalencesOn ev P f) :
    IsIso ((MorphismProperty.Q _ : E ⥤ LevelHomotopyCategory ev P).map f) :=
  MorphismProperty.Q_inverts _ f hf

/-- Relative to the empty subcategory every map becomes an isomorphism in `Ho_ℓ`. -/
theorem isIso_levelHomotopyCategory_empty [CategoryWithWeakEquivalences C] {X Y : E}
    (f : X ⟶ Y) : IsIso ((MorphismProperty.Q _ : E ⥤ LevelHomotopyCategory ev ∅).map f) :=
  MorphismProperty.Q_inverts _ f fun c => absurd c.2 (Set.notMem_empty _)

end Relative

/-- For `D` a point (`D`-spaces = spaces, `F = ev = 𝟭`), FI-CW complexes are Mathlib's relative
CW complexes. -/
theorem fiCWComplex_unit {X Y : TopCat.{u}} (f : X ⟶ Y) :
    FICWComplex (D := Unit) (fun _ => 𝟭 TopCat.{u}) (fun _ => 𝟭 TopCat.{u})
      (fun _ => Adjunction.id) f = TopCat.RelativeCWComplex f :=
  rfl

/-- For `D` empty an FI-CW complex attaches no cells. -/
theorem isEmpty_cells_fiCWComplex {D : Type w} [IsEmpty D] {E : Type u₁} [Category.{v₁} E]
    (ev : D → E ⥤ TopCat.{u}) (F : D → TopCat.{u} ⥤ E) (adj : ∀ d, F d ⊣ ev d) {X Y : E}
    (f : X ⟶ Y) (c : FICWComplex ev F adj f) : IsEmpty c.Cells :=
  ⟨fun γ => isEmptyElim (α := D) γ.i⟩

section CylinderHomotopyClass

open MonoidalCategory

variable {D : Type u₁} [Category.{v₁} D] {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- For the trivial interval (`I = 𝟙_ V`, `i₀ = i₁ = π = 𝟙`) only equal maps are homotopic, so
`π(X, Y)` is the set of maps `X ⟶ Y`. -/
theorem nonempty_cylinderHomotopyClass_trivial_equiv (X Y : D ⥤ V) :
    Nonempty (CylinderHomotopyClass
      ({ I := 𝟙_ V, i₀ := 𝟙 _, i₁ := 𝟙 _, π := 𝟙 _ } : Precylinder (𝟙_ V)) X Y ≃ (X ⟶ Y)) :=
  ⟨{ toFun := Quot.lift id fun _ _ ⟨h⟩ => h.h₀.symm.trans h.h₁
     invFun := Quot.mk _
     left_inv := Quot.ind fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- `[X, Y] ≃ π(X, Y)` for `X` relatively q-cofibrant, when the relative level classes
are the weak equivalences and fibrations of a model structure on `D`-spaces, `Y` is fibrant and
the cylinder `X ∧ I` is a good cylinder of `X` (MMSS: Theorem 6.5, every `D`-space is level
fibrant, and `X ∧ I₊` for `X` cofibrant). -/
theorem nonempty_levelHomotopyCategory_homEquiv [CategoryWithWeakEquivalences V]
    [CategoryWithFibrations V] [ModelCategory (D ⥤ V)] (S : Set D)
    (hW : weakEquivalences (D ⥤ V) = levelEquivalencesOn (evaluation D V).obj S)
    (hF : fibrations (D ⥤ V) = levelFibrationsOn (evaluation D V).obj S)
    (P : Precylinder (𝟙_ V)) (X Y : D ⥤ V)
    (hX : qCofibrationsOn (evaluation D V).obj S (initial.to X)) [IsFibrant Y]
    [WeakEquivalence (X.levelwisePrecylinder P).π] [Cofibration (X.levelwisePrecylinder P).i] :
    Nonempty (((levelEquivalencesOn (evaluation D V).obj S).Q.obj X ⟶
      (levelEquivalencesOn (evaluation D V).obj S).Q.obj Y) ≃
        CylinderHomotopyClass P X Y) := by
  have : IsCofibrant X := by
    rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp, trivialFibrations, hW, hF]
    exact hX
  have : (levelEquivalencesOn (evaluation D V).obj S).Q.IsLocalization
      (weakEquivalences (D ⥤ V)) := by
    rw [hW]; infer_instance
  let Q : Cylinder X := { toPrecylinder := X.levelwisePrecylinder P }
  have : Q.IsGood := ⟨inferInstanceAs (Cofibration (X.levelwisePrecylinder P).i)⟩
  let e : LeftHomotopyClass X Y ≃ CylinderHomotopyClass P X Y :=
    { toFun := Quot.lift (Quot.mk _) fun _ _ h => Quot.sound ⟨h.leftHomotopy Q⟩
      invFun := Quot.lift (Quot.mk _) fun _ _ ⟨h⟩ => Quot.sound ⟨Q, ⟨h⟩⟩
      left_inv := Quot.ind fun _ => rfl
      right_inv := Quot.ind fun _ => rfl }
  exact ⟨(Equiv.ofBijective _ (bijective_leftHomotopyClassToHom
    (levelEquivalencesOn (evaluation D V).obj S).Q X Y)).symm.trans e⟩

end CylinderHomotopyClass

end HomotopicalAlgebra

namespace MatrixGroupSpectrum

open HomotopicalAlgebra

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}

/-- The space evaluations `Ev_n` jointly detect equality of maps of `D`-spectra. -/
theorem spaceEval_hom_ext {X Y : MatrixGroupSpectrum.{u} ℝ G} {φ ψ : X ⟶ Y}
    (h : ∀ n, (spaceEval n).map φ = (spaceEval n).map ψ) : φ = ψ := by
  obtain ⟨f, _, _, _, _⟩ := φ
  obtain ⟨g, _, _, _, _⟩ := ψ
  obtain rfl : f = g := funext fun n => funext fun x => ConcreteCategory.congr_hom (h n) x
  rfl

/-- For `D = N` (`G n = {1}`) a `D`-spectrum carries no symmetry: `N^S` is prespectra. -/
theorem natGroup_act_eq (X : MatrixGroupSpectrum.{u} ℝ natGroup) (n : ℕ) (A : natGroup n)
    (x : X.X n) : X.act n A x = x := by
  obtain ⟨A, hA⟩ := A
  obtain rfl := Submonoid.mem_bot.1 hA
  exact X.act_one n x

/-- Restriction to prespectra does not change the level spaces. -/
theorem toPrespectrum_comp_spaceEval (n : ℕ) :
    toPrespectrum (G := G) ⋙ spaceEval.{u} n = spaceEval n :=
  rfl

/-- The chain `I^S → Σ^S → P` composes to the restriction `I^S → P`. -/
theorem toSymmetric_comp_toPrespectrum :
    OrthogonalSpectrum.toSymmetric.{u} ⋙ toPrespectrum = toPrespectrum :=
  rfl

/-- For `D = N` (`G = natGroup`) restriction to `N^S = P` is the identity functor. -/
theorem toPrespectrum_natGroup :
    toPrespectrum (G := natGroup) = 𝟭 (MatrixGroupSpectrum.{u} ℝ natGroup) :=
  rfl

end MatrixGroupSpectrum

namespace HomotopicalAlgebra

/-- Relative to the empty subcategory every map of `ℕ`-valued diagrams over a point is a level
equivalence, although no map of `ℕ` is a weak equivalence. -/
theorem levelEquivalencesOn_empty_nat :
    @levelEquivalencesOn ℕ _ ℕ _ Unit (fun _ => 𝟭 ℕ) ∅ ⟨⊥⟩ = ⊤ := by
  ext X Y f
  exact ⟨fun _ => trivial, fun _ c => absurd c.2 (Set.notMem_empty _)⟩

/-- Relative to the empty subcategory every map of `ℕ`-valued diagrams over a point is a level
fibration, although no map of `ℕ` is a fibration. -/
theorem levelFibrationsOn_empty_nat :
    @levelFibrationsOn ℕ _ ℕ _ Unit (fun _ => 𝟭 ℕ) ∅ ⟨⊥⟩ = ⊤ := by
  ext X Y f
  exact ⟨fun _ => trivial, fun _ c => absurd c.2 (Set.notMem_empty _)⟩

/-- Relative to the empty subcategory the non-invertible map `0 ⟶ 1` of `ℕ` is not a
q-cofibration. -/
theorem not_qCofibrationsOn_empty_nat :
    ¬ @qCofibrationsOn ℕ _ ℕ _ Unit (fun _ => 𝟭 ℕ) ∅ ⟨⊥⟩ ⟨⊥⟩ 0 1
      (homOfLE (Nat.zero_le 1)) := by
  intro h
  have : HasLiftingProperty (homOfLE (Nat.zero_le 1)) (homOfLE (Nat.zero_le 1)) :=
    h _ ((inf_iff _ _ _).2
      ⟨fun c => absurd c.2 (Set.notMem_empty _), fun c => absurd c.2 (Set.notMem_empty _)⟩)
  let sq : CommSq (𝟙 (0 : ℕ)) (homOfLE (Nat.zero_le 1)) (homOfLE (Nat.zero_le 1)) (𝟙 1) :=
    ⟨Subsingleton.elim _ _⟩
  exact Nat.not_succ_le_zero 0 (leOfHom sq.lift)

/-- Built from the empty class of maps, there are no generating q-cofibrations, even relative to
all of `D`. -/
theorem generatingMapsOn_bot_nat :
    generatingMapsOn (fun _ : Unit => 𝟭 ℕ) Set.univ (fun _ => 𝟭 ℕ)
      (fun _ => Adjunction.id) ⊥ = ⊥ := by
  ext X Y f
  refine ⟨fun ⟨_, _, h⟩ => ?_, fun h => h.elim⟩
  cases h with
  | map hf => exact hf.elim

/-- Relative to the empty subcategory the map `0 ⟶ 1` of `ℕ` becomes invertible in `Ho_ℓ`. -/
theorem isIso_levelHomotopyCategory_empty_nat :
    IsIso ((MorphismProperty.Q _ :
      ℕ ⥤ @LevelHomotopyCategory ℕ _ ℕ _ Unit (fun _ => 𝟭 ℕ) ∅ ⟨⊥⟩).map
        (homOfLE (Nat.zero_le 1))) :=
  MorphismProperty.Q_inverts _ _ fun c => absurd c.2 (Set.notMem_empty _)

/-- The same check as `isIso_levelHomotopyCategory_empty_nat`, stated so that it also elaborates
when `LevelHomotopyCategory` takes no subcategory `P`: relative to the empty subcategory the map
`0 ⟶ 1` of `ℕ` becomes invertible in `Ho_ℓ`. Catches a level homotopy category that localises
at the absolute level equivalences (it ignores `P`), where `0 ⟶ 1` stays non-invertible.
Catalogue: ht-con-homotopy-category-of-a-model-category. -/
theorem isIso_levelHomotopyCategory_empty_zero_le_one :
    IsIso ((MorphismProperty.Q _ : ℕ ⥤ (by
      first
        | exact @LevelHomotopyCategory ℕ _ ℕ _ Unit (fun _ => 𝟭 ℕ) ∅ ⟨⊥⟩
        | exact @LevelHomotopyCategory ℕ _ ℕ _ Unit (fun _ => 𝟭 ℕ) ⟨⊥⟩ : Type)).map
      (homOfLE (Nat.zero_le 1))) :=
  MorphismProperty.Q_inverts _ _ fun c => absurd c.2 (Set.notMem_empty _)

/-- For `D`-spaces valued in the poset `Prop`, with any free functors, a cell attached at step
`0` has false (empty) source `F_d(∂𝔻⁰)`: step `n` attaches `n`-cells. -/
theorem fiCWComplex_prop_cell_zero :
    ∀ (ev : Unit → Prop ⥤ TopCat.{0}) (F : Unit → TopCat.{0} ⥤ Prop) (adj : ∀ d, F d ⊣ ev d)
      (c : FICWComplex ev F adj (𝟙 True)) (γ : c.Cells), γ.j = 0 →
        ¬ (Arrow.mk ((c.attachCells γ.j γ.hj).cofan₁.inj γ.k)).left := by
  intro ev F adj c γ hγ h
  have : IsEmpty (TopCat.diskBoundary.{0} γ.j) := by
    rw [hγ]
    exact ⟨fun ⟨⟨x, hx⟩⟩ => by rw [Subsingleton.elim x 0] at hx; simp at hx⟩
  exact leOfHom (((adj _).homEquiv (TopCat.diskBoundary γ.j) False).symm
    (TopCat.ofHom ⟨fun x => (this.false x).elim,
      ⟨fun s _ => by convert isOpen_empty; ext x; exact (this.false x).elim⟩⟩)) h

section CylinderHomotopyClass

open MonoidalCategory

/-- For the trivial interval the identity and the negation of the constant diagram `Bool` are
different homotopy classes. -/
theorem cylinderHomotopyClass_trivial_id_ne_not :
    (Quot.mk _ (𝟙 ((Functor.const (Discrete PUnit.{1})).obj Bool)) :
      CylinderHomotopyClass ({ I := 𝟙_ Type, i₀ := 𝟙 _, i₁ := 𝟙 _, π := 𝟙 _ } :
        Precylinder (𝟙_ Type)) ((Functor.const (Discrete PUnit.{1})).obj Bool)
          ((Functor.const (Discrete PUnit.{1})).obj Bool)) ≠
      Quot.mk _ ((Functor.const (Discrete PUnit.{1})).map (TypeCat.ofHom not)) := by
  intro h
  have := congrArg (Quot.lift (fun φ => φ.app ⟨⟨⟩⟩ true) fun _ _ ⟨hh⟩ => by
    rw [hh.h₀.symm.trans hh.h₁]) h
  have h2 : true = false := this
  exact absurd h2 (by decide)

end CylinderHomotopyClass

end HomotopicalAlgebra

namespace MatrixGroupSpectrum

open HomotopicalAlgebra

/-- `Ev_0` of a prespectrum is its space in level `0`. -/
theorem spaceEval_zero_obj_natGroup (X : MatrixGroupSpectrum.{0} ℝ natGroup) :
    (spaceEval 0).obj X = TopCat.of (X.X 0) :=
  rfl

/-- Restriction to prespectra keeps the space in level `0`. -/
theorem toPrespectrum_obj_X_zero (X : MatrixGroupSpectrum.{0} ℝ natGroup) :
    (toPrespectrum.obj X).X 0 = X.X 0 :=
  rfl

end MatrixGroupSpectrum
