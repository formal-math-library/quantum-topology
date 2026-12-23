/-
Two different arrows under closing beside a boundary.
-/
import Canon.FusionFieldTheory.Proofs.Extension.BoundaryBend
import Canon.FusionFieldTheory.Proofs.Extension.CellRelation
import Canon.FusionFieldTheory.Proofs.Extension.EvaluationMap

/-!
# Two different arrows under closing beside a boundary

Putting a cell beside a boundary `fz` and closing it with the value `α` of an elbow is bending it,
whiskering it by `fz` and composing with a cell out of a composite with `fz`. When the bendings of
the target and of the target of arrows are fully faithful, `fz` has a left adjoint and `α` is
universal, each step keeps and reflects having two different arrows: adjunctions map to the target
of arrows and both ends of an arrow transpose along the image as the arrow does. So nothing is
asked of closing in the target of arrows, and no comparison of the two closings is needed.

## Main results

* `FusionFieldTheory.Extension.hasTwoCells_homEquiv₁_iff`: transposes.
* `FusionFieldTheory.Extension.hasTwoCells_bendBefore_iff`: bending.
* `FusionFieldTheory.Extension.hasTwoCells_whiskerLeft_comp_iff`: universal cells.
* `FusionFieldTheory.Extension.hasTwoCells_bendValue_iff_of_universal`,
  `hasTwoCells_bendValue_iff_of_isEvaluation`: closing.
-/

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.Extension

section Image

universe w v u w' v' u'

variable {B : Type u} [Bicategory.{w, v} B] {D : Type u'} [Bicategory.{w', v'} D]
  (F : Pseudofunctor B D) {b c d : B} {b₀ c₀ d₀ : D}
  (hb : F.obj b = b₀) (hc : F.obj c = c₀) (hd : F.obj d = d₀)
  {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) {g : b ⟶ d} {h : c ⟶ d}

/-- Transposing along the image of an adjunction from cells into composites with the left
adjoint, between images of 1-morphisms. -/
def leftTransposeImage : ((homImage F hb hd).obj g ⟶ (homImage F hb hd).obj (l ≫ h)) ≃
    ((homImage F hc hd).obj (r ≫ g) ⟶ (homImage F hc hd).obj h) :=
  ((Iso.refl _).homCongr (homImageComp F hb hc hd l h)).trans
    ((homImageAdjunction F hb hc adj).homEquiv₁.trans
      ((homImageComp F hc hb hd r g).symm.homCongr (Iso.refl _)))

/-- These transposes, written out. -/
theorem leftTransposeImage_apply (θ : (homImage F hb hd).obj g ⟶ (homImage F hb hd).obj (l ≫ h)) :
    leftTransposeImage F hb hc hd adj θ = (homImageComp F hc hb hd r g).hom ≫
      (homImageAdjunction F hb hc adj).homEquiv₁ (θ ≫ (homImageComp F hb hc hd l h).hom) := by
  simp [leftTransposeImage]

/-- The image of a transpose is the transpose of the image. -/
theorem homImage_map_homEquiv₁ (θ : g ⟶ l ≫ h) :
    (homImage F hc hd).map (adj.homEquiv₁ θ) =
      leftTransposeImage F hb hc hd adj ((homImage F hb hd).map θ) := by
  rw [leftTransposeImage_apply]
  subst hb hc hd
  show F.map₂ (adj.homEquiv₁ θ) = (F.mapComp r g).hom ≫
    (F.mapAdjunction adj).homEquiv₁ (F.map₂ θ ≫ (F.mapComp l h).hom)
  simp [Adjunction.homEquiv₁_apply, F.map₂_iso_inv]

end Image

universe w v u' w' v' u''

/-- Transposing from cells into composites with the left adjoint keeps and reflects two different
arrows over pseudofunctors back. -/
theorem hasTwoArrowsOver_homEquiv₁_iff {B : Type u'} [Bicategory.{w, v} B] {D : Type u''}
    [Bicategory.{w', v'} D] (F : Pseudofunctor B D) (S T : Pseudofunctor D B) {b c d : B}
    (eSb : S.obj (F.obj b) = b) (eSc : S.obj (F.obj c) = c) (eSd : S.obj (F.obj d) = d)
    (eTb : T.obj (F.obj b) = b) (eTc : T.obj (F.obj c) = c) (eTd : T.obj (F.obj d) = d)
    {Db : (b ⟶ d) ⥤ (F.obj b ⟶ F.obj d)} (hDb : Db = homImage F rfl rfl)
    {Dc : (c ⟶ d) ⥤ (F.obj c ⟶ F.obj d)} (hDc : Dc = homImage F rfl rfl)
    {Sb : (F.obj b ⟶ F.obj d) ⥤ (b ⟶ d)} (hSb : Sb = homImage S eSb eSd)
    {Sc : (F.obj c ⟶ F.obj d) ⥤ (c ⟶ d)} (hSc : Sc = homImage S eSc eSd)
    {Tb : (F.obj b ⟶ F.obj d) ⥤ (b ⟶ d)} (hTb : Tb = homImage T eTb eTd)
    {Tc : (F.obj c ⟶ F.obj d) ⥤ (c ⟶ d)} (hTc : Tc = homImage T eTc eTd)
    (iSb : Db ⋙ Sb ≅ 𝟭 _) (iTb : Db ⋙ Tb ≅ 𝟭 _) (iSc : Dc ⋙ Sc ≅ 𝟭 _) (iTc : Dc ⋙ Tc ≅ 𝟭 _)
    {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) {g : b ⟶ d} {h : c ⟶ d} (p q : g ⟶ l ≫ h) :
    HasTwoArrowsOver iSc iTc (adj.homEquiv₁ p) (adj.homEquiv₁ q) ↔
      HasTwoArrowsOver iSb iTb p q := by
  subst hDb hDc hSb hSc hTb hTc
  have key : ∀ (U : Pseudofunctor D B) (eb : U.obj (F.obj b) = b) (ec : U.obj (F.obj c) = c)
      (ed : U.obj (F.obj d) = d)
      (θ θ' : (homImage F rfl rfl).obj g ⟶ (homImage F rfl rfl).obj (l ≫ h)),
      (homImage U eb ed).map θ = (homImage U eb ed).map θ' →
      (homImage U ec ed).map (leftTransposeImage F rfl rfl rfl adj θ) =
        (homImage U ec ed).map (leftTransposeImage F rfl rfl rfl adj θ') := by
    intro U eb ec ed θ θ' hθ
    rw [leftTransposeImage_apply, leftTransposeImage_apply, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, homImage_map_homEquiv₁ U eb ec ed,
      homImage_map_homEquiv₁ U eb ec ed, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, hθ]
  exact hasTwoArrowsOver_iff_of_map iSb iTb iSc iTc adj.homEquiv₁.injective
    (Φ' := leftTransposeImage F rfl rfl rfl adj) (leftTransposeImage F rfl rfl rfl adj).bijective
    (key S eSb eSc eSd) (key T eTb eTc eTd)
    (fun r ↦ (homImage_map_homEquiv₁ F rfl rfl rfl adj r).symm) p q

section Cells

universe x

variable {C AR : SegalGamma ⥤ NUpleSimplicialSpace.{x} 2} {hC : IsSymmetricMonoidalComplete C}
  {hA : IsSymmetricMonoidalComplete AR} {i : C ⟶ AR} {s t : AR ⟶ C} (hs : i ≫ s = 𝟙 C)
  (ht : i ≫ t = 𝟙 C)

/-- **Transposes.** Transposing from cells into composites with a left adjoint keeps two different
arrows. -/
theorem hasTwoCells_homEquiv₁_iff {b c d : LabelBicat hC oneLabel} {l : b ⟶ c} {r : c ⟶ b}
    (adj : l ⊣ r) {g : b ⟶ d} {h : c ⟶ d} (p q : g ⟶ l ≫ h) :
    HasTwoCells hA hs ht (adj.homEquiv₁ p) (adj.homEquiv₁ q) ↔ HasTwoCells hA hs ht p q :=
  hasTwoArrowsOver_homEquiv₁_iff (targetMap hC hA i oneLabel) (targetMap hA hC s oneLabel)
    (targetMap hA hC t oneLabel) (end_obj hs b) (end_obj hs c) (end_obj hs d) (end_obj ht b)
    (end_obj ht c) (end_obj ht d) (targetHom_eq_homImage _ _ _) (targetHom_eq_homImage _ _ _)
    (targetHom_eq_homImage _ _ _) (targetHom_eq_homImage _ _ _) (targetHom_eq_homImage _ _ _)
    (targetHom_eq_homImage _ _ _) (endIso hA hs b d) (endIso hA ht b d) (endIso hA hs c d)
    (endIso hA ht c d) adj p q

/-- **Universal cells.** If `r` has a left adjoint and `c` is universal among the cells out of
composites with `r`, whiskering by `r` followed by `c` keeps two different arrows. -/
theorem hasTwoCells_whiskerLeft_comp_iff {a b d : LabelBicat hC oneLabel} {l : b ⟶ a} {r : a ⟶ b}
    (adj : l ⊣ r) {g : b ⟶ d} {h : a ⟶ d} (c : r ≫ g ⟶ h)
    (huniv : ∀ n : b ⟶ d, Function.Bijective fun η : n ⟶ g ↦ r ◁ η ≫ c) {n : b ⟶ d}
    (η η' : n ⟶ g) :
    HasTwoCells hA hs ht (r ◁ η ≫ c) (r ◁ η' ≫ c) ↔ HasTwoCells hA hs ht η η' := by
  let j : g ⟶ l ≫ h := adj.homEquiv₁.symm c
  have hj : ∀ {m : b ⟶ d} (ξ : m ⟶ g), adj.homEquiv₁ (ξ ≫ j) = r ◁ ξ ≫ c := fun {m} ξ ↦ by
    have hc : adj.homEquiv₁ j = c := adj.homEquiv₁.apply_symm_apply c
    rw [← hc, Adjunction.homEquiv₁_apply, Adjunction.homEquiv₁_apply, whiskerLeft_comp,
      Category.assoc]
  obtain ⟨k, hk⟩ := (huniv (l ≫ h)).2 (adj.homEquiv₁ (𝟙 (l ≫ h)))
  have hkj : k ≫ j = 𝟙 (l ≫ h) := adj.homEquiv₁.injective ((hj k).trans hk)
  have hjk : j ≫ k = 𝟙 g := (huniv g).1 ((hj _).symm.trans (by
    rw [Category.assoc, hkj, Category.comp_id]
    exact ((congrArg adj.homEquiv₁ (Category.id_comp j)).symm.trans (hj (𝟙 g)))))
  let J : g ≅ l ≫ h := ⟨j, k, hjk, hkj⟩
  rw [← hj η, ← hj η', hasTwoCells_homEquiv₁_iff hs ht adj]
  have := hasTwoCells_conj_iff (hA := hA) hs ht (Iso.refl n) J η η'
  simpa [J] using this

/-- **Bending.** When bending is fully faithful in the target of arrows and faithful in the
target, it keeps two different arrows. -/
theorem hasTwoCells_bendBefore_iff {s' b y t' q o : LabelBicat hC oneLabel}
    (w : TensorObj hC s' y t') (v : TensorObj hC b y q) (R : q ⟶ o)
    [(TensorObj.bendBefore w v R).Faithful]
    [(TensorObj.bendBefore (targetTensor (hC' := hA) i w) (targetTensor i v)
      ((idCells hA i q o).obj R)).Full]
    [(TensorObj.bendBefore (targetTensor (hC' := hA) i w) (targetTensor i v)
      ((idCells hA i q o).obj R)).Faithful]
    {U V : s' ⟶ b} (Y Y' : U ⟶ V) :
    HasTwoCells hA hs ht ((TensorObj.bendBefore w v R).map Y)
        ((TensorObj.bendBefore w v R).map Y') ↔ HasTwoCells hA hs ht Y Y' := by
  let B' := TensorObj.bendBefore (targetTensor (hC' := hA) i w) (targetTensor i v)
    ((idCells hA i q o).obj R)
  let δ : TensorObj.bendBefore w v R ⋙ idCells hA i t' o ≅ idCells hA i s' b ⋙ B' :=
    bendBeforeTargetIso i w v _ _ rfl rfl rfl rfl rfl rfl rfl rfl R (Iso.refl _)
  have key := hasTwoArrowsOver_map_comp_iff (endIso hA hs s' b) (endIso hA ht s' b)
    (endIso hA hs t' o) (endIso hA ht t' o)
    (bendBeforeTargetIso s _ _ w v (end_obj hs w.pair) (end_obj hs v.pair) (end_obj hs s')
      (end_obj hs b) (end_obj hs y) (end_obj hs t') (end_obj hs q) (end_obj hs o) _
      ((endIso hA hs q o).app R))
    (bendBeforeTargetIso t _ _ w v (end_obj ht w.pair) (end_obj ht v.pair) (end_obj ht s')
      (end_obj ht b) (end_obj ht y) (end_obj ht t') (end_obj ht q) (end_obj ht o) _
      ((endIso hA ht q o).app R))
    δ (𝟙 _) ?_ ?_ Y Y'
  · simpa [HasTwoCells] using key
  · exact fun p p' h ↦ (TensorObj.bendBefore w v R).map_injective (by simpa using h)
  · exact (((δ.app V).symm ≪≫ (idCells hA i t' o).mapIso (Iso.refl _)).homToEquiv.bijective).comp
      ((Functor.FullyFaithful.ofFullyFaithful B').map_bijective _ _)

variable {e P z T o : LabelBicat hC oneLabel} (ue : TensorObj hC e e e) {uz : TensorObj hC e z z}
  (wP : TensorObj hC P z T) (R : T ⟶ o) {fz : e ⟶ z}
  (split : (TensorObj.tensor ue uz).obj (𝟙 e, fz) ≅ fz)

/-- **Closing keeps two different arrows.** If the bendings are fully faithful, the boundary has
a left adjoint and the value `α` of the elbow is universal, two parallel values have two different
arrows between them exactly when their bendings do. -/
theorem hasTwoCells_bendValue_iff_of_universal [(TensorObj.bendBefore uz wP R).Faithful]
    [(TensorObj.bendBefore (targetTensor (hC' := hA) i uz) (targetTensor i wP)
      ((idCells hA i T o).obj R)).Full]
    [(TensorObj.bendBefore (targetTensor (hC' := hA) i uz) (targetTensor i wP)
      ((idCells hA i T o).obj R)).Faithful]
    {l : z ⟶ e} (adj : l ⊣ fz) (fP : e ⟶ P) {fo : e ⟶ o}
    (α : (sideBend ue wP R fz).obj fP ⟶ fo)
    (huniv : ∀ n : z ⟶ o, Function.Bijective fun η : n ⟶ (TensorObj.bendBefore uz wP R).obj fP ↦
      fz ◁ η ≫ ((sideBendIso ue wP R split).app fP).inv ≫ α)
    {θ : P ⟶ P} (Y Y' : fP ≫ θ ⟶ fP) :
    HasTwoCells hA hs ht (bendValue ue wP R fP α Y) (bendValue ue wP R fP α Y') ↔
      HasTwoCells hA hs ht Y Y' := by
  let ν := sideBendIso ue wP R split
  have hν : ∀ Z : fP ≫ θ ⟶ fP, (sideBend ue wP R fz).map Z ≫ α = (ν.app (fP ≫ θ)).hom ≫
      fz ◁ (TensorObj.bendBefore uz wP R).map Z ≫ (ν.app fP).inv ≫ α := fun Z ↦ by
    have h : (sideBend ue wP R fz).map Z = (ν.app (fP ≫ θ)).hom ≫
        fz ◁ (TensorObj.bendBefore uz wP R).map Z ≫ (ν.app fP).inv := by
      refine (NatIso.naturality_2 ν Z).symm.trans (congrArg (ν.hom.app _ ≫ ·) ?_)
      refine congrArg (· ≫ ν.inv.app fP) ?_
      simp [Bicategory.compose]
    exact (congrArg (· ≫ α) h).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
  refine (hasTwoCells_comp_iff hs ht ((precompSideBendIso ue wP R fP).app θ).symm
    ((sideBend ue wP R fz).map Y ≫ α) ((sideBend ue wP R fz).map Y' ≫ α)).trans ?_
  refine (Iff.of_eq (congrArg₂ (HasTwoCells hA hs ht) (hν Y) (hν Y'))).trans ?_
  exact (hasTwoCells_comp_iff hs ht (ν.app (fP ≫ θ)) _ _).trans
    ((hasTwoCells_whiskerLeft_comp_iff hs ht adj _ huniv _ _).trans
      (hasTwoCells_bendBefore_iff hs ht uz wP R Y Y'))

omit split in
/-- **Closing by an evaluation keeps two different arrows.** The bendings are fully faithful when
the elbow is an evaluation beside an invertible strand, in the target and so in the target of
arrows. -/
theorem hasTwoCells_bendValue_iff_of_isEvaluation
    (split : (TensorObj.tensor ue uz).obj (𝟙 e, fz) ≅ fz) {y m u : LabelBicat hC oneLabel}
    {p : TensorObj hC y z m} {ev : m ⟶ u} (h : IsEvaluation p ev) {b : LabelBicat hC oneLabel}
    {pB : TensorObj hC b y P} {pBm : TensorObj hC b m T} {pbo : TensorObj hC o u o}
    {tr : TripleObj hC b y z} (hz : TripleObj.Bracketing tr pB wP p pBm) {jb : b ⟶ o}
    (hjb : IsInvertible jb) (hR : R ≅ (TensorObj.tensor pBm pbo).obj (jb, ev))
    {l : z ⟶ e} (adj : l ⊣ fz) (fP : e ⟶ P) {fo : e ⟶ o}
    (α : (sideBend ue wP R fz).obj fP ⟶ fo)
    (huniv : ∀ n : z ⟶ o, Function.Bijective fun η : n ⟶ (TensorObj.bendBefore uz wP R).obj fP ↦
      fz ◁ η ≫ ((sideBendIso ue wP R split).app fP).inv ≫ α)
    {θ : P ⟶ P} (Y Y' : fP ≫ θ ⟶ fP) :
    HasTwoCells hA hs ht (bendValue ue wP R fP α Y) (bendValue ue wP R fP α Y') ↔
      HasTwoCells hA hs ht Y Y' := by
  have := h.isEquivalence_bendBefore uz wP hz hjb hR
  have := isEquivalence_bendBefore_targetHom (hC' := hA) i h uz wP hz hjb hR
  exact hasTwoCells_bendValue_iff_of_universal hs ht ue wP R split adj fP α huniv Y Y'

end Cells

end FusionFieldTheory.Extension
