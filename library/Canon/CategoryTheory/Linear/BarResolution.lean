import Canon.CategoryTheory.Linear.ModuleOverCategory
import Canon.AlgebraicTopology.NormalizedChains
import Canon.AlgebraicTopology.SimplicialObject.Bar
import Canon.Algebra.Homology.TensorProduct
import Mathlib.AlgebraicTopology.DoldKan.Normalized

universe v u u₁ u₂ u₃

open CategoryTheory Limits MonoidalCategory Simplicial

namespace CategoryTheory.EnrichedLeftModule

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- Evaluation `N ↦ N a`; a simplicial module `X` yields the simplicial object `X ⋙ eval a`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, proof of
Theorem 4.3.2, p. 24, unnumbered.
Catalogue: qt-con-bar-resolution. -/
def eval {A : Type u₁} [EnrichedCategory V A] (a : A) : EnrichedLeftModule V A ⥤ V where
  obj N := N.obj a
  map g := g.app a
  map_id _ := rfl
  map_comp _ _ := rfl

variable {S : Type u₁} [EnrichedCategory V S] {A : Type u₂} [EnrichedCategory V A]
  (f : EnrichedFunctor V S A)
  [∀ (N : EnrichedLeftModule V S) (b : A),
    HasMulticoequalizer ((f.homBimodule.rightAt b).coendIndex N)]
  [∀ (N : EnrichedLeftModule V S) (Z : V) (b : A),
    PreservesColimit ((f.homBimodule.rightAt b).coendIndex N).multispan (tensorRight Z)]

/-- The action map `A ⊗_S M ⟶ M`, `M(f s) ⊗ A(f s, b) ⟶ M b` on each leg of the coend: the counit
of `f_* ⊣ f^*` (`extendScalarsAdj`) for a general `V`-functor `f`. The proof of Theorem 4.3.2
(p. 24) uses it at the inclusion `SymObK A ⊂ A`, in the face maps and the augmentation; that
instance is not built here. The module factor comes first, where the print puts `A` first; `V`
has no braiding here, so no sign enters.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, p. 23,
unnumbered (its instance: proof of Theorem 4.3.2, p. 24).
Catalogue: qt-con-bar-construction. -/
noncomputable def barCounit (M : EnrichedLeftModule V A) :
    (extendScalars f).obj ((restrictScalars f).obj M) ⟶ M where
  app b := Multicoequalizer.desc ((f.homBimodule.rightAt b).coendIndex ((restrictScalars f).obj M))
    _ (fun s => M.act (f.obj s) b) fun p => by
      show M.obj (f.obj p.1) ◁ (f.map p.1 p.2 ▷ _ ≫ eComp V _ _ b) ≫ M.act (f.obj p.1) b =
        ((α_ _ _ _).inv ≫ (M.obj (f.obj p.1) ◁ f.map p.1 p.2 ≫ M.act _ _) ▷ _) ≫ M.act _ b
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      rw [← associator_inv_naturality_middle_assoc, M.act_comp]
  comm X Y := Multicofork.IsColimit.hom_ext
      (f.homBimodule.isColimitCoendTensorWhiskerRight _ X (X ⟶[V] Y)) fun s => by
    change f.homBimodule.coendTensorπ _ X s ▷ _ ≫ f.homBimodule.coendTensorAct _ X Y ≫ _ =
      f.homBimodule.coendTensorπ _ X s ▷ _ ≫ _
    have hact : f.homBimodule.coendTensorπ ((restrictScalars f).obj M) X s ▷ (X ⟶[V] Y) ≫
        f.homBimodule.coendTensorAct _ X Y = (α_ _ _ _).hom ≫
          _ ◁ (f.homBimodule.left s).act X Y ≫ f.homBimodule.coendTensorπ _ Y s :=
      Multicofork.IsColimit.fac
        (f.homBimodule.isColimitCoendTensorWhiskerRight _ X (X ⟶[V] Y)) _ _ s
    rw [reassoc_of% hact]
    erw [← comp_whiskerRight_assoc]
    simp only [EnrichedBimodule.coendTensorπ]
    erw [Multicoequalizer.π_desc, Multicoequalizer.π_desc]
    show (α_ _ _ _).hom ≫ M.obj (f.obj s) ◁ eComp V (f.obj s) X Y ≫ M.act (f.obj s) Y = _
    rw [← M.act_comp, Iso.hom_inv_id_assoc]
    rfl

/-- The unit `N ⟶ f^* f_* N` of `S`-modules: `N s ≅ N s ⊗ 𝟙 ⟶ N s ⊗ A(f s, f s)`, the identity
of `f s`, followed by the leg at `s` of the coend `(A ⊗_S N)(f s)`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, proof of
Theorem 4.3.2, p. 24, unnumbered.
Catalogue: qt-con-bar-construction. -/
noncomputable def barUnit (N : EnrichedLeftModule V S) :
    N ⟶ (restrictScalars f).obj ((extendScalars f).obj N) where
  app s := (ρ_ _).inv ≫ N.obj s ◁ eId V (f.obj s) ≫ f.homBimodule.coendTensorπ N (f.obj s) s
  comm X Y := by
    change _ = _ ≫ _ ◁ f.map X Y ≫ f.homBimodule.coendTensorAct N (f.obj X) (f.obj Y)
    have hact : f.homBimodule.coendTensorπ N (f.obj X) X ▷ (f.obj X ⟶[V] f.obj Y) ≫
        f.homBimodule.coendTensorAct N (f.obj X) (f.obj Y) = (α_ _ _ _).hom ≫
          N.obj X ◁ eComp V (f.obj X) (f.obj X) (f.obj Y) ≫
            f.homBimodule.coendTensorπ N (f.obj Y) X :=
      Multicofork.IsColimit.fac (f.homBimodule.isColimitCoendTensorWhiskerRight N (f.obj X)
        (f.obj X ⟶[V] f.obj Y)) _ _ X
    have hcond : N.obj X ◁ (f.map X Y ▷ _ ≫ eComp V (f.obj X) (f.obj Y) (f.obj Y)) ≫
        f.homBimodule.coendTensorπ N (f.obj Y) X =
          (α_ (N.obj X) (X ⟶[V] Y) (f.obj Y ⟶[V] f.obj Y)).inv ≫
            N.act X Y ▷ (f.obj Y ⟶[V] f.obj Y) ≫ f.homBimodule.coendTensorπ N (f.obj Y) Y :=
      (Multicoequalizer.condition ((f.homBimodule.rightAt (f.obj Y)).coendIndex N) (X, Y)).trans
        (Category.assoc _ _ _)
    have hB : (ρ_ _).inv ≫ (X ⟶[V] Y) ◁ eId V (f.obj Y) ≫ f.map X Y ▷ _ ≫
        eComp V (f.obj X) (f.obj Y) (f.obj Y) = f.map X Y := by
      rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]
    calc N.act X Y ≫ (ρ_ _).inv ≫ N.obj Y ◁ eId V (f.obj Y) ≫
          f.homBimodule.coendTensorπ N (f.obj Y) Y
        = (ρ_ _).inv ≫ _ ◁ eId V (f.obj Y) ≫ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
            N.act X Y ▷ _ ≫ f.homBimodule.coendTensorπ N (f.obj Y) Y := by
          rw [Iso.hom_inv_id_assoc, rightUnitor_inv_naturality_assoc]
          exact congrArg ((ρ_ _).inv ≫ ·)
            (whisker_exchange_assoc (N.act X Y) (eId V (f.obj Y)) _).symm
      _ = N.obj X ◁ ((ρ_ _).inv ≫ _ ◁ eId V (f.obj Y) ≫ f.map X Y ▷ _ ≫
            eComp V (f.obj X) (f.obj Y) (f.obj Y)) ≫ f.homBimodule.coendTensorπ N (f.obj Y) X := by
          rw [← hcond]
          monoidal
      _ = N.obj X ◁ f.map X Y ≫ N.obj X ◁ ((λ_ _).inv ≫ eId V (f.obj X) ▷ _ ≫
            eComp V (f.obj X) (f.obj X) (f.obj Y)) ≫ f.homBimodule.coendTensorπ N (f.obj Y) X := by
          rw [hB, e_id_comp, whiskerLeft_id]
          erw [Category.id_comp]
      _ = _ := by
          symm
          erw [← whisker_exchange_assoc, comp_whiskerRight, comp_whiskerRight, Category.assoc,
            Category.assoc, hact]
          monoidal

/-- The adjunction between extension and restriction of scalars along `f`, `f_* ⊣ f^*`,
with unit `barUnit` and counit the action map `barCounit`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, proof of
Theorem 4.3.2, p. 24, unnumbered.
Catalogue: qt-con-bar-construction. -/
noncomputable def extendScalarsAdj : extendScalars f ⊣ restrictScalars f :=
  have hε (M : EnrichedLeftModule V A) (b : A) (s : S) :
      Multicoequalizer.π ((f.homBimodule.rightAt b).coendIndex ((restrictScalars f).obj M)) s ≫
        (barCounit f M).app b = M.act (f.obj s) b :=
    Multicoequalizer.π_desc _ _ _ _ _
  have hw {N N' : EnrichedLeftModule V S} (g : N ⟶ N') (b : A) (s : S) :
      Multicoequalizer.π ((f.homBimodule.rightAt b).coendIndex N) s ≫
        (f.homBimodule.rightAt b).coendTensorWhiskerLeft g =
      g.app s ▷ _ ≫ Multicoequalizer.π ((f.homBimodule.rightAt b).coendIndex N') s :=
    Multicoequalizer.π_desc _ _ _ _ _
  { unit :=
      { app := barUnit f
        naturality N N' g := EnrichedLeftModule.Hom.ext (funext fun s => by
          have key : g.app s ≫ (ρ_ _).inv ≫ N'.obj s ◁ eId V (f.obj s) ≫
              Multicoequalizer.π ((f.homBimodule.rightAt (f.obj s)).coendIndex N') s =
            ((ρ_ _).inv ≫ N.obj s ◁ eId V (f.obj s) ≫
              Multicoequalizer.π ((f.homBimodule.rightAt (f.obj s)).coendIndex N) s) ≫
              (f.homBimodule.rightAt (f.obj s)).coendTensorWhiskerLeft g := by
            erw [Category.assoc, Category.assoc, hw, rightUnitor_inv_naturality_assoc,
              ← whisker_exchange_assoc]
            rfl
          exact key) }
    counit :=
      { app := barCounit f
        naturality M M' g := EnrichedLeftModule.Hom.ext (funext fun b =>
          Multicoequalizer.hom_ext _ _ _ fun s => by
            have key : Multicoequalizer.π ((f.homBimodule.rightAt b).coendIndex
                ((restrictScalars f).obj M)) s ≫ (f.homBimodule.rightAt b).coendTensorWhiskerLeft
                  ((restrictScalars f).map g) ≫ (barCounit f M').app b =
              Multicoequalizer.π ((f.homBimodule.rightAt b).coendIndex
                ((restrictScalars f).obj M)) s ≫ (barCounit f M).app b ≫ g.app b := by
              erw [reassoc_of% hw, hε]
              exact (g.comm (f.obj s) b).symm.trans
                ((congrArg (· ≫ g.app b) (hε M b s)).symm.trans (Category.assoc _ _ _))
            exact key) }
    left_triangle_components N := EnrichedLeftModule.Hom.ext (funext fun b =>
      Multicoequalizer.hom_ext _ _ _ fun s => by
        have hact : f.homBimodule.coendTensorπ N (f.obj s) s ▷ (f.obj s ⟶[V] b) ≫
            f.homBimodule.coendTensorAct N (f.obj s) b = (α_ _ _ _).hom ≫
              N.obj s ◁ eComp V (f.obj s) (f.obj s) b ≫ f.homBimodule.coendTensorπ N b s :=
          Multicofork.IsColimit.fac (f.homBimodule.isColimitCoendTensorWhiskerRight N (f.obj s)
            (f.obj s ⟶[V] b)) _ _ s
        have key : Multicoequalizer.π ((f.homBimodule.rightAt b).coendIndex N) s ≫
            (f.homBimodule.rightAt b).coendTensorWhiskerLeft (barUnit f N) ≫
              (barCounit f ((extendScalars f).obj N)).app b =
            Multicoequalizer.π ((f.homBimodule.rightAt b).coendIndex N) s ≫ 𝟙 _ := by
          erw [reassoc_of% hw, hε, Category.comp_id]
          change ((ρ_ _).inv ≫ N.obj s ◁ eId V (f.obj s) ≫
              f.homBimodule.coendTensorπ N (f.obj s) s) ▷ _ ≫
            f.homBimodule.coendTensorAct N (f.obj s) b = f.homBimodule.coendTensorπ N b s
          erw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, hact]
          calc _ = N.obj s ◁ ((λ_ _).inv ≫ eId V (f.obj s) ▷ _ ≫
                eComp V (f.obj s) (f.obj s) b) ≫ f.homBimodule.coendTensorπ N b s := by
                monoidal
            _ = _ := by
                rw [e_id_comp, whiskerLeft_id]
                exact Category.id_comp _
        exact key)
    right_triangle_components M := EnrichedLeftModule.Hom.ext (funext fun s => by
      have key : ((ρ_ _).inv ≫ M.obj (f.obj s) ◁ eId V (f.obj s) ≫
          Multicoequalizer.π ((f.homBimodule.rightAt (f.obj s)).coendIndex
            ((restrictScalars f).obj M)) s) ≫ (barCounit f M).app (f.obj s) = 𝟙 _ := by
        erw [Category.assoc, Category.assoc, hε]
        exact M.act_id (f.obj s)
      exact key) }

/-- The iterate `Gᵏ M = A ⊗_S ⋯ ⊗_S A ⊗_S M` (`k` copies of `A`) of `G = f_* f^*`, the comonad of
`extendScalarsAdj f`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, proof of
Theorem 4.3.2, p. 24, unnumbered.
Catalogue: qt-con-bar-construction. -/
noncomputable abbrev barObj (M : EnrichedLeftModule V A) (k : ℕ) : EnrichedLeftModule V A :=
  (extendScalarsAdj f).toComonad.barObj M k

/-- The face `dᵢ : Gᵏ⁺¹ M ⟶ Gᵏ M`, the counit at the `i`-th copy of `A` from the outside (`d₀`
multiplies the first two factors, `d_k` is the action on `M`).
See more: Costello, Topological conformal field theories and Calabi–Yau categories, proof of
Theorem 4.3.2, p. 24, unnumbered.
Catalogue: qt-con-bar-construction. -/
noncomputable abbrev barFace (M : EnrichedLeftModule V A) (k : ℕ) (i : Fin (k + 1)) :
    barObj f M (k + 1) ⟶ barObj f M k :=
  (extendScalarsAdj f).toComonad.barFace M k i

/-- The degeneracy `sⱼ : Gᵏ⁺¹ M ⟶ Gᵏ⁺² M`, the unit `f^* ⟶ f^* f_* f^*` inserted after the `j`-th
copy of `A` from the outside (at the source's instance, the map `SymObK A → A` of p. 24).
See more: Costello, Topological conformal field theories and Calabi–Yau categories, proof of
Theorem 4.3.2, p. 24, unnumbered.
Catalogue: qt-con-bar-construction. -/
noncomputable abbrev barDegeneracy (M : EnrichedLeftModule V A) (k : ℕ) (j : Fin (k + 1)) :
    barObj f M (k + 1) ⟶ barObj f M (k + 2) :=
  (extendScalarsAdj f).toComonad.barDegeneracy M k j

/-- The map `Gᵏ g : Gᵏ M ⟶ Gᵏ M'` induced by a module map `g : M ⟶ M'`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, proof of
Theorem 4.3.2, p. 24, unnumbered.
Catalogue: qt-con-bar-construction. -/
noncomputable def barMap {M M' : EnrichedLeftModule V A} (g : M ⟶ M') (k : ℕ) :
    barObj f M k ⟶ barObj f M' k :=
  match k with
  | 0 => g
  | k + 1 => (extendScalarsAdj f).toComonad.map (barMap g k)

/-- The simplicial bar construction `Bar^Δ_A M → M` relative to `f : S → A`: the comonadic bar
resolution of `M` for `f_* ⊣ f^*`, an augmented simplicial left `A`-module with
`Bar^Δ{n} ≅ Gⁿ⁺¹ M`, faces `barFace`, degeneracies `barDegeneracy` and augmentation `barCounit`.
Costello's `Bar^Δ_A M` is the instance at the inclusion `SymObK A ⊂ A`, not built here.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, proof of
Theorem 4.3.2, p. 24, unnumbered.
Catalogue: qt-con-bar-construction. -/
abbrev BarConstruction (M : EnrichedLeftModule V A) : Type _ :=
  (extendScalarsAdj f).BarResolution M

end CategoryTheory.EnrichedLeftModule

namespace CategoryTheory.EnrichedLeftModule

open AlgebraicTopology AlgebraicTopology.DoldKan HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
  [∀ X₁ X₂ : GradedObject ℤ C, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂ : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ K : HomologicalComplex₂ C (.down ℕ) (.down ℤ), K.HasTotal (.down ℤ)]
  {S : Type u₁} [EnrichedCategory (ChainComplex C ℤ) S] {A : Type u₂}
  [EnrichedCategory (ChainComplex C ℤ) A] {f : EnrichedFunctor (ChainComplex C ℤ) S A}
  [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) S) (b : A),
    HasMulticoequalizer ((f.homBimodule.rightAt b).coendIndex N)]
  [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) S) (Z : ChainComplex C ℤ) (b : A),
    PreservesColimit ((f.homBimodule.rightAt b).coendIndex N).multispan (tensorRight Z)]

/-- The bar resolution `Bar_A N = |Bar^Δ_A N|` with its augmentation, as a functor of `N`, for
`f` surjective on objects and a choice `B N` of bar constructions: `Bar_A N (a) ≅ |Bar^Δ_A N (a)|`;
on the cell `(p, q)` of `|Bar^Δ_A N (a)|`, the map `Bar_A g` is `Gᵖ⁺¹ g` and the action of
`A(a, b)` is the levelwise action of `Bar^Δ_A N {p}`, each followed by the Dold–Kan retraction onto
the normalized part; the augmentation `Bar_A N ⟶ N` is the action `A ⊗_S N ⟶ N` on the column
`Bar^Δ{0}` and vanishes on the columns `n ≥ 1`. Surjectivity is needed because the extra
degeneracy exists only after `f^*`: without it the augmentation is a quasi-isomorphism only at
objects in the image of `f` (and `Bar_A N = 0` for every `N` only when `S` is empty). Costello's
`Bar_A` is the instance at `SymObK A ⊂ A`, on underlying plain modules and up to the comparison,
not proved here, of the Moore complex with his quotient by degenerates; its flatness
(Lemma 4.3.4) is not claimed for other `f`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, proof of
Theorem 4.3.2, p. 24, unnumbered.
Catalogue: qt-con-bar-resolution. -/
structure BarResolution (_hf : Function.Surjective f.obj)
    (B : ∀ N : EnrichedLeftModule (ChainComplex C ℤ) A, BarConstruction f N) where
  /-- The functor `N ↦ Bar_A N`. -/
  toFunctor : EnrichedLeftModule (ChainComplex C ℤ) A ⥤ EnrichedLeftModule (ChainComplex C ℤ) A
  /-- `Bar_A N (a) ≅ |Bar^Δ_A N (a)|`, the total complex of the normalized Moore complex
  (`normalizedChains`, unfolded so that the cells below are those of the Moore complex). -/
  objIso (N : EnrichedLeftModule (ChainComplex C ℤ) A) (a : A) :
    (toFunctor.obj N).obj a ≅
      total ((normalizedMooreComplex _).obj ((B N).toAugmented.left ⋙ eval a)) (.down ℤ)
  /-- On the cell `(p, q)`, `Bar_A g` is `Gᵖ⁺¹ g` followed by the retraction onto `N(−)`. -/
  map_eq {N N' : EnrichedLeftModule (ChainComplex C ℤ) A} (g : N ⟶ N') (a : A) (p : ℕ) (q n : ℤ)
      (h : ComplexShape.π (.down ℕ) (.down ℤ) (.down ℤ) (p, q) = n) :
    ιTotal ((normalizedMooreComplex _).obj ((B N).toAugmented.left ⋙ eval a)) (.down ℤ) p q n h ≫
        (objIso N a).inv.f n ≫ ((toFunctor.map g).app a).f n =
      ((inclusionOfMooreComplexMap ((B N).toAugmented.left ⋙ eval a)).f p ≫
          (((B N).iso p).hom ≫ barMap f g (p + 1) ≫ ((B N').iso p).inv).app a ≫
          (PInftyToNormalizedMooreComplex ((B N').toAugmented.left ⋙ eval a)).f p).f q ≫
        ιTotal ((normalizedMooreComplex _).obj ((B N').toAugmented.left ⋙ eval a)) (.down ℤ) p q
          n h ≫ (objIso N' a).inv.f n
  /-- On the cell `(p, q)`, the action of `A(a, b)` is that of `Bar^Δ{p}`, followed by the
  retraction onto `N(−)` (no sign: `ε₂ (p, q) = (-1)^p` on both sides). -/
  act_eq (N : EnrichedLeftModule (ChainComplex C ℤ) A) (a b : A) (p : ℕ) (q i j n : ℤ)
      (hi : ComplexShape.π (.down ℕ) (.down ℤ) (.down ℤ) (p, q) = i) (hn : i + j = n)
      (hn' : ComplexShape.π (.down ℕ) (.down ℤ) (.down ℤ) (p, q + j) = n) :
    (ιTotal ((normalizedMooreComplex _).obj ((B N).toAugmented.left ⋙ eval a)) (.down ℤ) p q i
        hi ≫ (objIso N a).inv.f i) ▷ (a ⟶[ChainComplex C ℤ] b).X j ≫
        HomologicalComplex.ιTensorObj ((toFunctor.obj N).obj a) (a ⟶[ChainComplex C ℤ] b)
          i j n hn ≫ ((toFunctor.obj N).act a b).f n =
      ((inclusionOfMooreComplexMap ((B N).toAugmented.left ⋙ eval a)).f p).f q ▷
          (a ⟶[ChainComplex C ℤ] b).X j ≫
        HomologicalComplex.ιTensorObj (((B N).toAugmented.left _⦋p⦌).obj a)
          (a ⟶[ChainComplex C ℤ] b) q j (q + j) rfl ≫
        (((B N).toAugmented.left _⦋p⦌).act a b).f (q + j) ≫
        ((PInftyToNormalizedMooreComplex ((B N).toAugmented.left ⋙ eval b)).f p).f (q + j) ≫
        ιTotal ((normalizedMooreComplex _).obj ((B N).toAugmented.left ⋙ eval b)) (.down ℤ) p
          (q + j) n hn' ≫ (objIso N b).inv.f n
  /-- The augmentation `Bar_A ⟶ 𝟭`. -/
  augmentation : toFunctor ⟶ 𝟭 _
  /-- On the column `Bar^Δ{0} ≅ A ⊗_S N`, the augmentation is the action. -/
  augmentation_zero (N : EnrichedLeftModule (ChainComplex C ℤ) A) (a : A) (q : ℤ) :
    ιTotal ((normalizedMooreComplex _).obj ((B N).toAugmented.left ⋙ eval a)) (.down ℤ) 0 q q
      (zero_add q) ≫ (objIso N a).inv.f q ≫ ((augmentation.app N).app a).f q =
    ((inclusionOfMooreComplexMap ((B N).toAugmented.left ⋙ eval a)).f 0 ≫
      ((B N).iso 0).hom.app a ≫ (barCounit f N).app a).f q
  /-- On the columns `Bar^Δ{n + 1}`, the augmentation vanishes. -/
  augmentation_succ (N : EnrichedLeftModule (ChainComplex C ℤ) A) (a : A) (n : ℕ) (q q' : ℤ)
      (h : ComplexShape.π (.down ℕ) (.down ℤ) (.down ℤ) (n + 1, q) = q') :
    ιTotal ((normalizedMooreComplex _).obj ((B N).toAugmented.left ⋙ eval a)) (.down ℤ) (n + 1)
      q q' h ≫ (objIso N a).inv.f q' ≫ ((augmentation.app N).app a).f q' = 0

variable {hf : Function.Surjective f.obj}
  {B : ∀ N : EnrichedLeftModule (ChainComplex C ℤ) A, BarConstruction f N}
  {A' : Type u₃} [EnrichedCategory (ChainComplex C ℤ) A']

/-- The derived tensor product `P ⊗^L_A − = P ⊗_A Bar_A −` of an `A' − A` bimodule `P`, a functor
from left `A`-modules to left `A'`-modules. It computes the derived functor when `Bar_A N` is
flat, as for `SymObK A ⊆ A` in characteristic zero.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, p. 25,
unnumbered.
Catalogue: qt-def-derived-tensor-product. -/
noncomputable def derivedTensor (R : BarResolution hf B)
    (P : EnrichedBimodule (ChainComplex C ℤ) A' A)
    [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) a,
      HasMulticoequalizer ((P.rightAt a).coendIndex N)]
    [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) (Z : ChainComplex C ℤ) a,
      PreservesColimit ((P.rightAt a).coendIndex N).multispan (tensorRight Z)] :
    EnrichedLeftModule (ChainComplex C ℤ) A ⥤ EnrichedLeftModule (ChainComplex C ℤ) A' :=
  R.toFunctor ⋙ P.tensorLeft

/-- The derived pushforward `Lφ_* = φ_* ∘ Bar_A = A' ⊗^L_A −` along `φ : A → A'`, with `Bar_A`
relative to the general `f` of `R`; the print's is at `SymObK A ⊂ A`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.4, p. 25,
unnumbered.
Catalogue: qt-def-left-derived-functor-of-extension-of-scalars. -/
noncomputable def leftDerivedExtendScalars (R : BarResolution hf B)
    (φ : EnrichedFunctor (ChainComplex C ℤ) A A')
    [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) a,
      HasMulticoequalizer ((φ.homBimodule.rightAt a).coendIndex N)]
    [∀ (N : EnrichedLeftModule (ChainComplex C ℤ) A) (Z : ChainComplex C ℤ) a, PreservesColimit
      ((φ.homBimodule.rightAt a).coendIndex N).multispan (tensorRight Z)] :
    EnrichedLeftModule (ChainComplex C ℤ) A ⥤ EnrichedLeftModule (ChainComplex C ℤ) A' :=
  R.toFunctor ⋙ extendScalars φ

end CategoryTheory.EnrichedLeftModule
