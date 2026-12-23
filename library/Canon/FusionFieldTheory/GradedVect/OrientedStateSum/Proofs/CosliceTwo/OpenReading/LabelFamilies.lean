/-
Families of diagrams over a category of labels, and their maps up to natural homotopy.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RelativePaths
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectivelyFibrantLines
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.SliceSpread

/-!
# Families of diagrams over labels

A family of diagrams over labels is fibrant when its uncurried diagram is injectively fibrant, and
two of its maps are in one class when the uncurried maps are.  Lifts, paths, homotopies and
homotopy fibre products of fibrant families are then natural in the label.

## Main definitions and results

* `FusionFieldTheory.IsFibrantFamily`, `FusionFieldTheory.SameFamily`.
* `FusionFieldTheory.IsFibrantFamily.exists_extension`: **lifts natural in the label.**
* `FusionFieldTheory.hoFamily`: levelwise homotopy fibre products of families.
* `FusionFieldTheory.sameFamily_app`: classes of families are classes at every label.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (lift fst snd)

noncomputable section

namespace FusionFieldTheory

section Diagram

variable {J : Type} [SmallCategory J] {A Y : J ⥤ SSet.{0}}

/-- The two ends of a homotopy lie in one component. -/
theorem sameClass_of_homotopy (hY : Canon.IsInjectivelyFibrant Y) {f g : A ⟶ Y}
    (H : A ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Y)
    (h₀ : ∀ j, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H.app j = f.app j)
    (h₁ : ∀ j, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H.app j = g.app j) :
    SameClass f g := by
  have e₀ : pathsOf H ≫ Canon.pathDiagram.eval Y 0 = f :=
    NatTrans.ext (funext fun j ↦ (pathsOf_eval H 0 j).trans (h₀ j))
  have e₁ : pathsOf H ≫ Canon.pathDiagram.eval Y 1 = g :=
    NatTrans.ext (funext fun j ↦ (pathsOf_eval H 1 j).trans (h₁ j))
  exact e₀ ▸ e₁ ▸ sameClass_of_paths hY (pathsOf H)

/-- Maps in one component of the mapping space of a fibrant diagram are the ends of a homotopy. -/
theorem exists_homotopy_of_sameClass (hY : Canon.IsInjectivelyFibrant Y) {f g : A ⟶ Y}
    (h : SameClass f g) :
    ∃ H : A ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Y,
      (∀ j, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H.app j = f.app j) ∧
        ∀ j, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H.app j = g.app j := by
  have := Canon.mapSpace.kanComplex (X := A) hY
  obtain ⟨e⟩ := Canon.nonempty_edge_of_π₀_mk_eq h
  have hv : ∀ (j : J) (i k : Fin 2), k ≠ i →
      lift (𝟙 (A.obj j)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm k)) =
        lift (𝟙 (A.obj j)) (SSet.stdSimplex.isTerminalObj₀.from (A.obj j)) ≫
          A.obj j ◁ SSet.stdSimplex.map (SimplexCategory.δ i) := fun j i k hk ↦ by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    ext l z
    fin_cases i <;> fin_cases k
    · exact absurd rfl hk
    · simp; rfl
    · simp; rfl
    · exact absurd rfl hk
  refine ⟨e.edge, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [hv j 1 0 (by decide), Category.assoc]
    refine (congrArg (lift (𝟙 (A.obj j)) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ ·)
      (congrArg (fun t : (Canon.mapSpace A Y) _⦋0⦌ ↦ t.app j) e.src_eq)).trans ?_
    exact CartesianMonoidalCategory.lift_fst_assoc _ _ _ |>.trans (Category.id_comp _)
  · rw [hv j 0 1 (by decide), Category.assoc]
    refine (congrArg (lift (𝟙 (A.obj j)) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ ·)
      (congrArg (fun t : (Canon.mapSpace A Y) _⦋0⦌ ↦ t.app j) e.tgt_eq)).trans ?_
    exact CartesianMonoidalCategory.lift_fst_assoc _ _ _ |>.trans (Category.id_comp _)

end Diagram

variable {J K : Type} [SmallCategory J] [SmallCategory K]
  {A B F G H : J ⥤ K ⥤ SSet.{0}}

/-- A family of diagrams is fibrant when its uncurried diagram is injectively fibrant. -/
abbrev IsFibrantFamily (G : J ⥤ K ⥤ SSet.{0}) : Prop :=
  Canon.IsInjectivelyFibrant (Functor.uncurry.obj G)

/-- Two maps of families lie in one component, naturally in the label. -/
abbrev SameFamily (α β : F ⟶ G) : Prop :=
  SameClass (Functor.uncurry.map α) (Functor.uncurry.map β)

/-- The values of a map of families at one index. -/
abbrev valuesAt (α : F ⟶ G) (k : K) : F.flip.obj k ⟶ G.flip.obj k :=
  ((flipFunctor J K SSet.{0}).map α).app k

/-- Equal maps of families lie in one component. -/
theorem SameFamily.of_eq {α β : F ⟶ G} (e : α = β) : SameFamily α β := e ▸ rfl

/-- Classes of families pass to composites with a map before. -/
theorem SameFamily.comp_left (i : A ⟶ F) {α β : F ⟶ G} (h : SameFamily α β) :
    SameFamily (i ≫ α) (i ≫ β) := by
  rw [SameFamily, Functor.map_comp, Functor.map_comp]
  exact Canon.mapSpace.π₀_mk_ofHom_comp_left _ h

/-- Classes of families pass to composites with a map after. -/
theorem SameFamily.comp_right {α β : F ⟶ G} (h : SameFamily α β) (γ : G ⟶ H) :
    SameFamily (α ≫ γ) (β ≫ γ) := by
  rw [SameFamily, Functor.map_comp, Functor.map_comp]
  exact Canon.mapSpace.π₀_mk_ofHom_comp_right h _

/-- An injective map of families is injective on uncurried diagrams. -/
theorem mono_uncurry_map (i : A ⟶ B) (hi : ∀ j k, Mono ((i.app j).app k)) :
    Mono (Functor.uncurry.map i) :=
  have : ∀ p, Mono ((Functor.uncurry.map i).app p) := fun p ↦ hi p.1 p.2
  NatTrans.mono_of_mono_app _

/-- A fibrant family is fibrant at every label. -/
theorem IsFibrantFamily.obj (hG : IsFibrantFamily G) (j : J) :
    Canon.IsInjectivelyFibrant (G.obj j) :=
  (Canon.IsInjectivelyFibrant.sectR hG j).of_diagramIso (NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun {k k'} u ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      change (G.map (𝟙 j)).app k ≫ (G.obj j).map u = (G.obj j).map u
      rw [CategoryTheory.Functor.map_id]
      exact Category.id_comp _)

/-- **Lifts natural in the label.** -/
theorem IsFibrantFamily.exists_extension (hG : IsFibrantFamily G) (i : A ⟶ B)
    (hi : ∀ j k, Mono ((i.app j).app k))
    (hw : ∀ j, Canon.IsLevelwiseWeakEquivalence (i.app j)) (u : A ⟶ G) :
    ∃ v : B ⟶ G, i ≫ v = u := by
  obtain ⟨v, hv⟩ := hG (Functor.uncurry.map i) (mono_uncurry_map i hi) (fun p ↦ hw p.1 p.2)
    (Functor.uncurry.map u)
  exact ⟨Functor.uncurry.preimage v, Functor.uncurry.map_injective
    (by rw [Functor.map_comp, Functor.map_preimage, hv])⟩

/-- A levelwise weak equivalence of families cancels on the left. -/
theorem sameFamily_of_precomp (hG : IsFibrantFamily G) {i : A ⟶ B}
    (hw : ∀ j, Canon.IsLevelwiseWeakEquivalence (i.app j)) {α β : B ⟶ G}
    (h : SameFamily (i ≫ α) (i ≫ β)) : SameFamily α β := by
  rw [SameFamily, Functor.map_comp, Functor.map_comp] at h
  exact sameClass_of_precomp (i := Functor.uncurry.map i) hG (fun p ↦ hw p.1 p.2) h

/-- **Moving a map of families to a given restriction.** -/
theorem exists_sameFamily_restrict_eq (hG : IsFibrantFamily G) (i : A ⟶ B)
    (hi : ∀ j k, Mono ((i.app j).app k)) (Φ : B ⟶ G) {φ : A ⟶ G} (h : SameFamily (i ≫ Φ) φ) :
    ∃ Φ' : B ⟶ G, i ≫ Φ' = φ ∧ SameFamily Φ Φ' := by
  rw [SameFamily, Functor.map_comp] at h
  have := mono_uncurry_map i hi
  obtain ⟨v, hv, hv'⟩ := exists_sameClass_restrict_eq hG (Functor.uncurry.map i) _ h
  refine ⟨Functor.uncurry.preimage v, Functor.uncurry.map_injective
    (by rw [Functor.map_comp, Functor.map_preimage, hv]), ?_⟩
  rw [SameFamily, Functor.map_preimage]
  exact hv'

section Paths

/-- The paths in the values of a family. -/
abbrev pathFamily (G : J ⥤ K ⥤ SSet.{0}) : J ⥤ K ⥤ SSet.{0} :=
  G ⋙ (Functor.whiskeringRight K SSet.{0} SSet.{0}).obj (ihom (Δ[1] : SSet.{0}))

/-- The ends of the paths of a family. -/
def pathFamilyEval (G : J ⥤ K ⥤ SSet.{0}) (e : Fin 2) : pathFamily G ⟶ G where
  app j := Canon.pathDiagram.eval (G.obj j) e
  naturality _ _ f :=
    NatTrans.ext (funext fun k ↦ (Canon.pathDiagram.eval (G.flip.obj k) e).naturality f)

/-- The constant paths of a family. -/
def constPathFamily (G : J ⥤ K ⥤ SSet.{0}) : G ⟶ pathFamily G where
  app j := constPaths (G.obj j)
  naturality _ _ f :=
    NatTrans.ext (funext fun k ↦ (constPaths (G.flip.obj k)).naturality f)

/-- The ends of paths are natural in the family. -/
theorem pathFamilyEval_naturality (α : F ⟶ G) (e : Fin 2) :
    Functor.whiskerRight α ((Functor.whiskeringRight K SSet.{0} SSet.{0}).obj
        (ihom (Δ[1] : SSet.{0}))) ≫ pathFamilyEval G e = pathFamilyEval F e ≫ α :=
  NatTrans.ext (funext fun j ↦ NatTrans.ext (funext fun k ↦
    Canon.ihom_map_evalVertex ((α.app j).app k) (SSet.stdSimplex.obj₀Equiv.symm e)))

/-- The uncurried paths of a family are those of the uncurried family. -/
def pathFamilyIso (G : J ⥤ K ⥤ SSet.{0}) :
    Functor.uncurry.obj (pathFamily G) ≅ Canon.pathDiagram (Functor.uncurry.obj G) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {_ _} _ ↦
    (Category.comp_id _).trans (((ihom (Δ[1] : SSet.{0})).map_comp _ _).symm.trans
      (Category.id_comp _).symm)

/-- The ends of uncurried paths. -/
theorem pathFamilyIso_eval (G : J ⥤ K ⥤ SSet.{0}) (e : Fin 2) :
    (pathFamilyIso G).hom ≫ Canon.pathDiagram.eval _ e =
      Functor.uncurry.map (pathFamilyEval G e) :=
  NatTrans.ext (funext fun _ ↦ Category.id_comp _)

/-- Constant uncurried paths. -/
theorem pathFamilyIso_const (G : J ⥤ K ⥤ SSet.{0}) :
    Functor.uncurry.map (constPathFamily G) ≫ (pathFamilyIso G).hom =
      constPaths (Functor.uncurry.obj G) :=
  NatTrans.ext (funext fun _ ↦ Category.comp_id _)

/-- The two ends of a family of paths natural in the label lie in one component. -/
theorem sameFamily_of_paths (hG : IsFibrantFamily G) (P : B ⟶ pathFamily G) :
    SameFamily (P ≫ pathFamilyEval G 0) (P ≫ pathFamilyEval G 1) := by
  have h := sameClass_of_paths hG (Functor.uncurry.map P ≫ (pathFamilyIso G).hom)
  rwa [Category.assoc, Category.assoc, pathFamilyIso_eval, pathFamilyIso_eval,
    ← Functor.map_comp, ← Functor.map_comp] at h

/-- **Paths constant on a retract, natural in the label.** -/
theorem exists_familyPaths_retraction (hG : IsFibrantFamily G) (i : A ⟶ B)
    (hi : ∀ j k, Mono ((i.app j).app k)) (r : B ⟶ A) (hr : i ≫ r = 𝟙 A) (f : B ⟶ G) (φ : A ⟶ G)
    (hf : i ≫ f = φ) (h : SameFamily f (r ≫ φ)) :
    ∃ q : B ⟶ pathFamily G, q ≫ pathFamilyEval G 0 = f ∧
      q ≫ pathFamilyEval G 1 = r ≫ φ ∧ i ≫ q = φ ≫ constPathFamily G := by
  rw [SameFamily, Functor.map_comp] at h
  have := mono_uncurry_map i hi
  obtain ⟨q, q₀, q₁, hq⟩ := exists_paths_retraction hG (Functor.uncurry.map i)
    (Functor.uncurry.map r) (by rw [← Functor.map_comp, hr, CategoryTheory.Functor.map_id]) _
    (Functor.uncurry.map φ) (by rw [← Functor.map_comp, hf]) h
  refine ⟨Functor.uncurry.preimage (q ≫ (pathFamilyIso G).inv), ?_, ?_, ?_⟩
  all_goals refine Functor.uncurry.map_injective ?_
  · rw [Functor.map_comp, Functor.map_preimage, ← pathFamilyIso_eval, Category.assoc,
      Iso.inv_hom_id_assoc, q₀]
  · rw [Functor.map_comp, Functor.map_preimage, ← pathFamilyIso_eval, Category.assoc,
      Iso.inv_hom_id_assoc, q₁, Functor.map_comp]
  · rw [Functor.map_comp, Functor.map_preimage, ← Category.assoc, hq, Category.assoc,
      ← pathFamilyIso_const, Functor.map_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **Paths with prescribed ends, natural in the label.** -/
theorem exists_familyPaths_extension (hG : IsFibrantFamily G) (i : A ⟶ B)
    (hi : ∀ j k, Mono ((i.app j).app k))
    (hw : ∀ j, Canon.IsLevelwiseWeakEquivalence (i.app j)) (u : A ⟶ pathFamily G)
    (w : Fin 2 → (B ⟶ G)) (hu : ∀ e, u ≫ pathFamilyEval G e = i ≫ w e) :
    ∃ q : B ⟶ pathFamily G, i ≫ q = u ∧ ∀ e, q ≫ pathFamilyEval G e = w e := by
  have := mono_uncurry_map i hi
  obtain ⟨q, hq, he⟩ := exists_paths_extension hG (Functor.uncurry.map i)
    (fun p ↦ hw p.1 p.2) (Functor.uncurry.map u ≫ (pathFamilyIso G).hom)
    (fun e ↦ Functor.uncurry.map (w e)) fun e ↦ by
      rw [Category.assoc, pathFamilyIso_eval, ← Functor.map_comp, hu, Functor.map_comp]
  refine ⟨Functor.uncurry.preimage (q ≫ (pathFamilyIso G).inv), ?_, fun e ↦ ?_⟩
  all_goals refine Functor.uncurry.map_injective ?_
  · rw [Functor.map_comp, Functor.map_preimage, ← Category.assoc, hq, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  · rw [Functor.map_comp, Functor.map_preimage, ← pathFamilyIso_eval, Category.assoc,
      Iso.inv_hom_id_assoc, he]

/-- The ends of constant paths of a family. -/
theorem constPathFamily_eval (G : J ⥤ K ⥤ SSet.{0}) (e : Fin 2) :
    constPathFamily G ≫ pathFamilyEval G e = 𝟙 G :=
  NatTrans.ext (funext fun j ↦ constPaths_eval (G.obj j) e)

/-- Maps of families in one component are the ends of a homotopy natural in the label. -/
theorem exists_familyHomotopy_of_sameFamily (hG : IsFibrantFamily G) {α β : A ⟶ G}
    (h : SameFamily α β) :
    ∃ P : A ⋙ (Functor.whiskeringRight K SSet.{0} SSet.{0}).obj (tensorRight (Δ[1] : SSet.{0})) ⟶
        G,
      (∀ j k, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ (P.app j).app k =
          (α.app j).app k) ∧
        ∀ j k, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ (P.app j).app k =
          (β.app j).app k := by
  obtain ⟨P, h₀, h₁⟩ := exists_homotopy_of_sameClass hG h
  let e : Functor.uncurry.obj (A ⋙ (Functor.whiskeringRight K SSet.{0} SSet.{0}).obj
      (tensorRight (Δ[1] : SSet.{0}))) ≅
      Functor.uncurry.obj A ⋙ tensorRight (Δ[1] : SSet.{0}) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {_ _} _ ↦
      (Category.comp_id _).trans (((tensorRight (Δ[1] : SSet.{0})).map_comp _ _).symm.trans
        (Category.id_comp _).symm)
  have he : ∀ j k, ((Functor.uncurry.preimage (e.hom ≫ P)).app j).app k = P.app (j, k) :=
    fun j k ↦ (NatTrans.congr_app (Functor.map_preimage (F := Functor.uncurry) (e.hom ≫ P))
      (j, k)).trans (Category.id_comp _)
  exact ⟨Functor.uncurry.preimage (e.hom ≫ P), fun j k ↦ by rw [he]; exact h₀ (j, k),
    fun j k ↦ by rw [he]; exact h₁ (j, k)⟩

/-- **Homotopies constant on a subfamily, natural in the label**: two maps into a fibrant family
which agree on a levelwise trivial cofibration are the ends of a homotopy which is constant
there. -/
theorem exists_constant_homotopy (hG : IsFibrantFamily G) (i : A ⟶ B)
    (hi : ∀ j k, Mono ((i.app j).app k))
    (hw : ∀ j, Canon.IsLevelwiseWeakEquivalence (i.app j)) (α β : B ⟶ G) (h : i ≫ α = i ≫ β) :
    ∃ P : ∀ j, B.obj j ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ G.obj j,
      (∀ j k, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ (P j).app k =
          (α.app j).app k) ∧
      (∀ j k, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ (P j).app k =
          (β.app j).app k) ∧
      (∀ j k, (i.app j).app k ▷ Δ[1] ≫ (P j).app k = fst _ _ ≫ ((i ≫ α).app j).app k) ∧
        ∀ {j j' : J} (f : j ⟶ j'),
          Functor.whiskerRight (B.map f) (tensorRight (Δ[1] : SSet.{0})) ≫ P j' =
            P j ≫ G.map f := by
  obtain ⟨q, hq, he⟩ := exists_familyPaths_extension hG i hi hw ((i ≫ α) ≫ constPathFamily G)
    ![α, β] fun e ↦ by
      rw [Category.assoc, constPathFamily_eval, Category.comp_id]
      fin_cases e
      · rfl
      · exact h
  exact ⟨fun j ↦ homotopyOf (q.app j),
    fun j k ↦ (homotopyOf_vertex (q.app j) 0 k).trans
      (NatTrans.congr_app (NatTrans.congr_app (he 0) j) k),
    fun j k ↦ (homotopyOf_vertex (q.app j) 1 k).trans
      (NatTrans.congr_app (NatTrans.congr_app (he 1) j) k),
    fun j k ↦ (whiskerRight_homotopyOf (i.app j) (q.app j) k).trans ((congrArg
      (fun t ↦ (homotopyOf t).app k) (NatTrans.congr_app hq j)).trans
        (homotopyOf_constPaths ((i ≫ α).app j) k)),
    fun f ↦ NatTrans.ext (funext fun k ↦ (homotopyOf (Y := G.flip.obj k)
      (valuesAt q k : B.flip.obj k ⟶ Canon.pathDiagram (G.flip.obj k))).naturality f)⟩

/-- **Classes of families are classes at every label.** -/
theorem sameFamily_app (hG : IsFibrantFamily G) {α β : A ⟶ G} (h : SameFamily α β) (j : J) :
    SameClass (α.app j) (β.app j) := by
  obtain ⟨P, h₀, h₁⟩ := exists_familyHomotopy_of_sameFamily hG h
  exact sameClass_of_homotopy (hG.obj j) (P.app j) (h₀ j) (h₁ j)

end Paths

section HoPullback

variable (f : F ⟶ H) (g : G ⟶ H)

/-- **The levelwise homotopy fibre product of families.** -/
def hoFamily : J ⥤ K ⥤ SSet.{0} where
  obj j := HigherCat.hoPullbackFunctor (f.app j) (g.app j)
  map u := HigherCat.hoPullbackFunctor.map (F.map u) (G.map u) (H.map u)
    (f.naturality u).symm (g.naturality u).symm
  map_id j := NatTrans.ext (funext fun k ↦
    (HigherCat.hoPullbackFunctor (valuesAt f k) (valuesAt g k)).map_id j)
  map_comp u v := NatTrans.ext (funext fun k ↦
    (HigherCat.hoPullbackFunctor (valuesAt f k) (valuesAt g k)).map_comp u v)

/-- The first part of a homotopy fibre product of families. -/
def hoFamilyFst : hoFamily f g ⟶ F where
  app _ := HigherCat.hoPullbackFunctor.fst _ _
  naturality _ _ u := NatTrans.ext (funext fun k ↦
    (HigherCat.hoPullbackFunctor.fst (valuesAt f k) (valuesAt g k)).naturality u)

/-- The paths of a homotopy fibre product of families. -/
def hoFamilyPaths : hoFamily f g ⟶ pathFamily H where
  app _ := hoPullbackPaths _ _
  naturality _ _ u := NatTrans.ext (funext fun k ↦
    (hoPullbackPaths (valuesAt f k) (valuesAt g k)).naturality u)

/-- The paths of a homotopy fibre product of families start at the first part. -/
theorem hoFamilyPaths_eval_zero :
    hoFamilyPaths f g ≫ pathFamilyEval H 0 = hoFamilyFst f g ≫ f :=
  NatTrans.ext (funext fun j ↦ NatTrans.ext (funext fun k ↦
    (HigherCat.hoPullback.condition₀ ((f.app j).app k) ((g.app j).app k)).symm))

variable {f g}

/-- A map into a homotopy fibre product of families given by its three parts. -/
def hoFamilyMk (a : A ⟶ F) (b : A ⟶ G) (q : A ⟶ pathFamily H)
    (h₀ : q ≫ pathFamilyEval H 0 = a ≫ f) (h₁ : q ≫ pathFamilyEval H 1 = b ≫ g) :
    A ⟶ hoFamily f g where
  app j := hoPullbackMk (a.app j) (b.app j) (q.app j) (NatTrans.congr_app h₀ j)
    (NatTrans.congr_app h₁ j)
  naturality _ _ u := NatTrans.ext (funext fun k ↦
    (hoPullbackMk (f := valuesAt f k) (g := valuesAt g k) (valuesAt a k) (valuesAt b k)
      (valuesAt q k : A.flip.obj k ⟶ Canon.pathDiagram (H.flip.obj k))
      (NatTrans.ext (funext fun j ↦ NatTrans.congr_app (NatTrans.congr_app h₀ j) k))
      (NatTrans.ext (funext fun j ↦ NatTrans.congr_app (NatTrans.congr_app h₁ j) k))).naturality u)

variable (f g)

/-- The homotopy fibre product of fibrant families is fibrant. -/
theorem isFibrantFamily_hoFamily (hF : IsFibrantFamily F) (hG : IsFibrantFamily G)
    (hH : IsFibrantFamily H) : IsFibrantFamily (hoFamily f g) :=
  (isInjectivelyFibrant_hoPullbackFunctor (f := Functor.uncurry.map f)
    (g := Functor.uncurry.map g) hF hG hH).of_diagramIso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {p q} u ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact (HigherCat.hoPullback.map_comp _ _ _ (NatTrans.congr_app (f.naturality u.1).symm p.2)
        (NatTrans.congr_app (g.naturality u.1).symm p.2) _ _ _ ((f.app q.1).naturality u.2).symm
        ((g.app q.1).naturality u.2).symm).symm)

end HoPullback

/-- The product of fibrant families is fibrant. -/
theorem isFibrantFamily_tensor (hF : IsFibrantFamily F) (hG : IsFibrantFamily G) :
    IsFibrantFamily (F ⊗ G) :=
  (Canon.isInjectivelyFibrant_tensor hF hG).of_diagramIso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {_ _} _ ↦
      (Category.comp_id _).trans (Eq.trans
        (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm (Category.id_comp _).symm))

/-- The family with one point everywhere is fibrant. -/
theorem isFibrantFamily_unit : IsFibrantFamily (𝟙_ (J ⥤ K ⥤ SSet.{0})) := fun _ B _ _ _ _ ↦
  ⟨{ app := fun p ↦ CartesianMonoidalCategory.toUnit (B.obj p)
     naturality := fun _ _ _ ↦ CartesianMonoidalCategory.toUnit_unique _ _ },
    NatTrans.ext (funext fun _ ↦ CartesianMonoidalCategory.toUnit_unique _ _)⟩

end FusionFieldTheory
