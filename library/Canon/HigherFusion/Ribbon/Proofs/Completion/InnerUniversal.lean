import Canon.Bridge.Proofs.HigherCat.Completion.Transfer
import Canon.Bridge.Proofs.HigherCat.Completion.Universal
import Canon.HigherFusion.Ribbon.Proofs.Completion.Homotopy

/-!
# The universal property of inner completions

Let `c : X ⟶ T` complete the inner parts and let `θ : X ⟶ R` go to a fibrant diagram with
complete inner parts and be inverted by `R` and by the replacement of `T`.  Then `R` is the
replacement of `T` up to a levelwise weak equivalence under `X`: completing the inner parts
functorially gives a map back, and the universal properties make it inverse up to homotopy.

## Main results

* `StatementNotions.RibbonCompletion.exists_comparison_innerCompletion`
-/

open CategoryTheory Simplicial Opposite HigherCat
open Canon (mapSpace IsLevelwiseWeakEquivalence)
open Canon.MultiSimplicialSpace (innerParts ofInnerParts ofInnerPartsIso innerPart
  IsInnerCompletion)

noncomputable section

namespace StatementNotions.RibbonCompletion

variable {k n : ℕ}

section InnerParts

variable {X Y : Canon.MultiSimplicialSpace.{0} (k + n)}

/-- The map of inner parts of a map, functorially in the first indices. -/
def innerPartsMap (f : X ⟶ Y) : innerParts X ⟶ innerParts Y :=
  Functor.whiskerLeft (Canon.MultiSimplex.innerIncls k n).op (Functor.whiskerLeft _
    ((Functor.whiskeringRight _ _ _).map f))

/-- A space is naturally the one with its inner parts. -/
theorem ofInnerPartsIso_hom_naturality (f : X ⟶ Y) :
    Canon.MultiSimplicialSpace.outerInnerEquiv.functor.map (innerPartsMap f) ≫
        (ofInnerPartsIso Y).hom = (ofInnerPartsIso X).hom ≫ f :=
  NatTrans.ext (funext fun _ => (f.naturality _).symm)

/-- A levelwise equivalence of inner parts gives one of spaces. -/
theorem isLevelwiseWeakEquivalence_ofInnerParts
    {P Q : (Canon.MultiSimplex k)ᵒᵖ ⥤ Canon.MultiSimplicialSpace.{0} n} (τ : P ⟶ Q)
    (h : ∀ a, IsLevelwiseWeakEquivalence (τ.app a)) :
    IsLevelwiseWeakEquivalence (Canon.MultiSimplicialSpace.outerInnerEquiv.functor.map τ) :=
  fun _ => h _ _

end InnerParts

/-- A levelwise equivalence after an isomorphism is one. -/
theorem isLevelwiseWeakEquivalence_iso_comp {J : Type} [SmallCategory J] {A B C : J ⥤ SSet.{0}}
    (i : A ≅ B) {g : B ⟶ C} (hg : IsLevelwiseWeakEquivalence g) :
    IsLevelwiseWeakEquivalence (i.hom ≫ g) := fun l =>
  (Canon.IsWeakEquivalence.of_isIso (i.hom.app l)).comp (hg l)

/-- Naturality of a map through a natural isomorphism, in the abstract. -/
theorem comp_inv_comp_map {C D : Type*} [Category C] [Category D] (E : C ⥤ D) {a b a' b' : C}
    {x y : D} (i : E.obj a ≅ x) (j : E.obj b ≅ y) {f : x ⟶ y} {f' : a ⟶ b} {f'' : a' ⟶ b'}
    {t : a ⟶ a'} {t' : b ⟶ b'} (h : E.map f' ≫ j.hom = i.hom ≫ f) (h' : f' ≫ t' = t ≫ f'') :
    f ≫ j.inv ≫ E.map t' = (i.inv ≫ E.map t) ≫ E.map f'' := by
  rw [Category.assoc, ← E.map_comp, ← h', E.map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ E.map t') ((Iso.eq_inv_comp _).2
    ((Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 h.symm)))

/-- Every multi-index is a pair of first and last indices. -/
theorem exists_innerIncl_obj (l : Canon.MultiSimplex (k + n)) :
    ∃ a b, l = (Canon.MultiSimplex.innerIncl a).obj b :=
  ⟨fun i => l (Fin.castAdd n i), fun i => l (Fin.natAdd k i), funext fun j => by
    induction j using Fin.addCases <;> simp⟩

section CompleteParts

variable (L : Canon.MultiSimplicialSpace.{0} n ⥤ Canon.MultiSimplicialSpace.{0} n) (η : 𝟭 _ ⟶ L)

/-- The space whose inner parts are the values of `L` at those of a space. -/
def completeParts (A : Canon.MultiSimplicialSpace.{0} (k + n)) :
    Canon.MultiSimplicialSpace.{0} (k + n) :=
  Canon.MultiSimplicialSpace.outerInnerEquiv.functor.obj (innerParts A ⋙ L)

/-- Applying `L` to the inner parts of a map. -/
def completePartsMap {A B : Canon.MultiSimplicialSpace.{0} (k + n)} (f : A ⟶ B) :
    completeParts L A ⟶ completeParts L B :=
  Canon.MultiSimplicialSpace.outerInnerEquiv.functor.map
    (Functor.whiskerRight (innerPartsMap f) L)

/-- The unit at every inner part. -/
def unitParts (A : Canon.MultiSimplicialSpace.{0} (k + n)) : innerParts A ⟶ innerParts A ⋙ L :=
  Functor.whiskerLeft (innerParts A) η

/-- The map to the space with the new inner parts. -/
def toCompleteParts (A : Canon.MultiSimplicialSpace.{0} (k + n)) : A ⟶ completeParts L A :=
  (ofInnerPartsIso A).inv ≫
    Canon.MultiSimplicialSpace.outerInnerEquiv.functor.map (unitParts L η A)

/-- The map to the space with the new inner parts is natural. -/
theorem comp_toCompleteParts {A B : Canon.MultiSimplicialSpace.{0} (k + n)} (f : A ⟶ B) :
    f ≫ toCompleteParts L η B = toCompleteParts L η A ≫ completePartsMap L f :=
  comp_inv_comp_map _ (ofInnerPartsIso A) (ofInnerPartsIso B)
    (ofInnerPartsIso_hom_naturality f)
    (NatTrans.ext (funext fun a => η.naturality ((innerPartsMap f).app a)))

/-- The map to the space with the new inner parts is a levelwise equivalence when the unit is one
at every inner part. -/
theorem isLevelwiseWeakEquivalence_toCompleteParts (A : Canon.MultiSimplicialSpace.{0} (k + n))
    (h : ∀ a : Canon.MultiSimplex k, IsLevelwiseWeakEquivalence (η.app (innerPart A a))) :
    IsLevelwiseWeakEquivalence (toCompleteParts L η A) :=
  isLevelwiseWeakEquivalence_iso_comp (ofInnerPartsIso A).symm
    (isLevelwiseWeakEquivalence_ofInnerParts (unitParts L η A) fun a => h a.unop)

end CompleteParts

/-- Maps into a fibrant diagram with complete inner parts extend along inner completions. -/
theorem exists_extension_innerCompletion {X T R : NUpleSimplicialSpace.{0} (k + n)}
    {c : X ⟶ T} (hc : IsInnerCompletion c) (hR : Canon.IsInjectivelyFibrant R)
    (hR' : ∀ a : Canon.MultiSimplex k,
      Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace (innerPart R a)) (θ : X ⟶ R) :
    ∃ g : T ⟶ R, SSet.π₀.mk (mapSpace.ofHom (c ≫ g)) = SSet.π₀.mk (mapSpace.ofHom θ) := by
  obtain ⟨L, η, hL⟩ := Canon.MultiSimplicialSpace.exists_completion_functor.{0} n
  have hcell : ∀ {A : Canon.MultiSimplicialSpace.{0} n}, A.IsNFoldSegalSpace →
      Canon.MultiSimplicialSpace.IsCompletion (η.app A) := fun hA =>
    Canon.MultiSimplicialSpace.isCompletion_of_completionCells hA (hL _).1 (hL _).2
  have conv : ∀ {A B : Canon.MultiSimplicialSpace.{0} n} {f : A ⟶ B},
      Canon.MultiSimplicialSpace.IsCompletion f → HigherCat.IsCompletion f := fun hf =>
    ⟨Bridge.isNFoldSegal_of_canon hf.isNFold,
      Bridge.isCompleteNFoldSegal_of_canon hf.isComplete,
      HigherCat.isDwyerKanEquivalence_of_universal hf⟩
  have hη : ∀ {A : Canon.MultiSimplicialSpace.{0} n}, A.IsCompleteNFoldSegalSpace →
      IsLevelwiseWeakEquivalence (η.app A) := fun hA b =>
    have h := conv (hcell hA.toIsNFoldSegalSpace)
    (Bridge.isWeakEquivalence_iff _).2 (h.2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal
      (Bridge.isCompleteNFoldSegal_of_canon hA) h.2.1 b)
  have hPc : IsLevelwiseWeakEquivalence (completePartsMap (k := k) L c) :=
    isLevelwiseWeakEquivalence_ofInnerParts _ fun a b => (Bridge.isWeakEquivalence_iff _).2
      ((conv (hc.level a.unop)).isWeakEquivalence_app_map_completion η
        (conv (hcell (hc.level a.unop).isNFold))
        (conv (hcell (hc.level a.unop).isComplete.toIsNFoldSegalSpace)) b)
  have hζR : IsLevelwiseWeakEquivalence (toCompleteParts (k := k) L η R) :=
    isLevelwiseWeakEquivalence_toCompleteParts L η R fun a => hη (hR' a)
  obtain ⟨r, hr⟩ := exists_extension
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hζR hR) (𝟙 R)
  obtain ⟨s, hs⟩ := exists_extension
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hPc hR)
    (completePartsMap (k := k) L θ ≫ r)
  refine ⟨toCompleteParts (k := k) L η T ≫ s, ?_⟩
  rw [← Category.assoc, comp_toCompleteParts, Category.assoc]
  refine (Canon.mapSpace.π₀_mk_ofHom_comp_left _ hs).trans ?_
  rw [← Category.assoc, ← comp_toCompleteParts, Category.assoc]
  exact (Canon.mapSpace.π₀_mk_ofHom_comp_left _ hr).trans (by rw [Category.comp_id])

/-- **The universal property of inner completions.** -/
theorem exists_comparison_innerCompletion {X T R : NUpleSimplicialSpace.{0} (k + n)}
    {c : X ⟶ T} (hc : IsInnerCompletion c)
    (hR : Canon.IsInjectivelyFibrant R)
    (hR' : ∀ a : Canon.MultiSimplex k,
      Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace (innerPart R a))
    {θ : X ⟶ R} (hθR : Canon.IsWeakEquivalence (mapSpace.precomp θ R))
    (hθT : Canon.IsWeakEquivalence
      (mapSpace.precomp θ (Canon.InjectiveReplacement.obj T))) :
    ∃ p : R ⟶ Canon.InjectiveReplacement.obj T, IsLevelwiseWeakEquivalence p ∧
      SSet.π₀.mk (mapSpace.ofHom (θ ≫ p)) =
        SSet.π₀.mk (mapSpace.ofHom (c ≫ Canon.InjectiveReplacement.unit T)) := by
  obtain ⟨g, hg⟩ := exists_extension_innerCompletion hc hR hR' θ
  have kT : ∀ l, SSet.KanComplex (T.obj l) := fun l => by
    obtain ⟨a, b, e⟩ := exists_innerIncl_obj (k := k) (n := n) l.unop
    rw [show l = op ((Canon.MultiSimplex.innerIncl a).obj b) from
      congrArg op e]
    exact (hc.level a).isComplete.isKan (op b)
  let u := Canon.InjectiveReplacement.unit T
  have hu := Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit T
  have hRT := Canon.InjectiveReplacement.isInjectivelyFibrant kT
  obtain ⟨p, hp⟩ := exists_extension hθT (c ≫ u)
  obtain ⟨g', hg'⟩ := exists_extension
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hu hR) g
  refine ⟨p, fun l => isWeakEquivalence_of_comp (g := g'.app l) ?_ ?_, hp⟩
  · obtain ⟨a, b, e⟩ := exists_innerIncl_obj (k := k) (n := n) l.unop
    obtain rfl : l = op ((Canon.MultiSimplex.innerIncl a).obj b) := congrArg op e
    have h₁ : SSet.π₀.mk (mapSpace.ofHom (c ≫ g ≫ p)) =
        SSet.π₀.mk (mapSpace.ofHom (c ≫ u)) := by
      rw [← Category.assoc]
      exact (Canon.mapSpace.π₀_mk_ofHom_comp_right hg p).trans hp
    let F := (Canon.MultiSimplex.innerIncl (n := n) a).op
    let ρ := Canon.InjectiveReplacement.reindex F T
    have hZ := Canon.InjectiveReplacement.isInjectivelyFibrant (Y := F ⋙ T) fun j => kT _
    have h₂ := Canon.mapSpace.π₀_mk_ofHom_comp_right
      (Canon.mapSpace.π₀_mk_ofHom_whiskerLeft F hRT h₁) ρ
    simp only [Functor.whiskerLeft_comp, Category.assoc] at h₂
    have h₃ := π₀_eq_of_precomp ((hc.level a).universal _
      ((hc.level a).isComplete.of_levelwise
        (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _)
        fun _ => hZ.kanComplex_obj _) hZ) h₂
    have hh := Canon.mapSpace.isHomotopic_app_of_π₀_eq hZ h₃ (op b)
    have hub : Canon.IsWeakEquivalence ((Functor.whiskerLeft F u ≫ ρ).app (op b)) := by
      rw [Canon.InjectiveReplacement.whiskerLeft_unit_reindex]
      exact Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ _
    have hρ : Canon.IsWeakEquivalence (ρ.app (op b)) :=
      (Canon.IsWeakEquivalence.comp_iff_right (hu (F.obj (op b)))).1 hub
    have hgp : Canon.IsWeakEquivalence ((g ≫ p).app (F.obj (op b))) :=
      (Canon.IsWeakEquivalence.comp_iff_left hρ).1
        (isWeakEquivalence_of_isHomotopic hh.symm hub)
    refine (Canon.IsWeakEquivalence.comp_iff_right (hu (F.obj (op b)))).1 ?_
    exact isWeakEquivalence_of_isHomotopic
      (Canon.mapSpace.isHomotopic_app_of_π₀_eq hRT
        (Canon.mapSpace.π₀_mk_ofHom_comp_right hg' p) (F.obj (op b))).symm hgp
  · have h : SSet.π₀.mk (mapSpace.ofHom (p ≫ g')) = SSet.π₀.mk (mapSpace.ofHom (𝟙 R)) := by
      refine π₀_eq_of_precomp hθR ?_
      rw [← Category.assoc, Category.comp_id]
      refine (Canon.mapSpace.π₀_mk_ofHom_comp_right hp g').trans ?_
      rw [Category.assoc]
      exact (Canon.mapSpace.π₀_mk_ofHom_comp_left c hg').trans hg
    exact isWeakEquivalence_of_isHomotopic
      (Canon.mapSpace.isHomotopic_app_of_π₀_eq hR h l).symm (Canon.IsWeakEquivalence.id _)

end StatementNotions.RibbonCompletion

end
