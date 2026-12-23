/-
The cases of cancellation for the standard pieces of a model.
-/
import Canon.Lemmas.BordismPresentation.Model.Proofs.Assembly
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Cancel.Cells
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Cancel.First
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Cancel.Translate
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Cancel.Value
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Cells
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Pieces

/-!
# The cases of cancellation

A birth followed by a handle of index one which is with it the class of a diffeomorphism is
translated into the standard birth and join, and the reversed pair into the standard split and
death.  Handles of index one and two whose circles cross once are translated into a handle
inserted, a diffeomorphism and a handle removed, given such a standard triple with trivial value.

## Main results

* `BordismPresentation.StandardPiece.el_comp_el_birth`, `el_comp_el_crossing`,
  `el_comp_el_death`: indices zero and one, one and two, two and three.
-/

open scoped Manifold ContDiff
open Set Topology CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation Surgery
open BordismPresentation.Model
open StandardAction (IsComponentAction componentMod)

variable {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {J : BuildInput} {hI : J.IsCircleInput}
  {ι : J.mul.carrier → ℂ}
  {hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι}
  {ρ : ∀ g, componentMod (builtModel hI.isAnomalyFree_data) g →*
    Aut (φ.sentence (closedComponentSentence g))}
  (H : IsComponentAction (builtModel hI.isAnomalyFree_data) φ ρ)
  {cover : ∀ L : ClosedOrientedManifold 2, ∃ (hs : List ℕ)
    (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface (builtModel hI.isAnomalyFree_data) hs).carrier),
    L.orientation.Preserves (standardSurface (builtModel hI.isAnomalyFree_data) hs).orientation f}
  {exists_translate : ∀ {L M : ClosedOrientedManifold 2} {x : L ⟶ M} (p : Piece x), ∃ (c : Cell)
    (f : (standardSurface (builtModel hI.isAnomalyFree_data) c.src).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      L.carrier)
    (hf : (standardSurface (builtModel hI.isAnomalyFree_data) c.src).orientation.Preserves
      L.orientation f)
    (g : (standardSurface (builtModel hI.isAnomalyFree_data) c.tgt).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      M.carrier)
    (hg : (standardSurface (builtModel hI.isAnomalyFree_data) c.tgt).orientation.Preserves
      M.orientation g),
    (pieceOf hI hI.isAnomalyFree_data hι c).IsTranslate f hf g hg p}
  {natural : ∀ {c c' : Cell}
    (f : (standardSurface (builtModel hI.isAnomalyFree_data) c.src).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface (builtModel hI.isAnomalyFree_data) c'.src).carrier)
    (hf : (standardSurface (builtModel hI.isAnomalyFree_data) c.src).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) c'.src).orientation f)
    (g : (standardSurface (builtModel hI.isAnomalyFree_data) c.tgt).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSurface (builtModel hI.isAnomalyFree_data) c'.tgt).carrier)
    (hg : (standardSurface (builtModel hI.isAnomalyFree_data) c.tgt).orientation.Preserves
      (standardSurface (builtModel hI.isAnomalyFree_data) c'.tgt).orientation g),
    (pieceOf hI hI.isAnomalyFree_data hι c).IsTranslate f hf g hg
      (pieceOf hI hI.isAnomalyFree_data hι c') →
    φ.paragraph c.para ≫ StandardAction.map H _ (diffeoClasses.ofDiffeo g hg) =
      StandardAction.map H _ (diffeoClasses.ofDiffeo f hf) ≫ φ.paragraph c'.para}

variable (cover exists_translate natural) in
/-- The standard pieces of the model of the input with the values of the action. -/
abbrev actionPieces : StandardPieces (φ.word .unit ⟶ φ.word .unit)
    (standardSurface (builtModel hI.isAnomalyFree_data)) :=
  standardPieces (builtModel hI.isAnomalyFree_data) φ (fun x hx => StandardAction.map H x hx)
    (StandardAction.map_id H) (fun hx hy => StandardAction.map_comp H hx hy)
    (pieceOf hI hI.isAnomalyFree_data hι) cover exists_translate natural

include hI in
/-- The belt of a standard join lies in the first component. -/
theorem joinBelt_mem_range_inFirst (a b : ℕ) (hs : List ℕ) (u : Circle) :
    joinBelt hI hI.isAnomalyFree_data a b hs u ∈
      range (inFirst (componentValue (builtModel hI.isAnomalyFree_data) (b + a))
        (closedValue (builtModel hI.isAnomalyFree_data) hs)) := by
  obtain ⟨W, d, -, -, -, -, -, -, h, hc, h0, -, h1⟩ :=
    joinBelt_spec hI hI.isAnomalyFree_data a b hs
  have hm : h 1 (joinBelt hI hI.isAnomalyFree_data a b hs u) ∈ range (inFirst
      (componentValue (builtModel hI.isAnomalyFree_data) (b + a))
      (closedValue (builtModel hI.isAnomalyFree_data) hs)) := by
    obtain ⟨_, ⟨w, -, rfl⟩, hw⟩ := h1.le (mem_image_of_mem (h 1) (mem_range_self u))
    exact ⟨w, hw⟩
  refine mem_range_inFirst_of_mem_connectedComponent ?_ hm
  refine (isPreconnected_range (f := fun t => h t (joinBelt hI hI.isAnomalyFree_data a b hs u))
    (hc.comp (continuous_id.prodMk continuous_const))).subset_connectedComponent ⟨1, rfl⟩ ⟨0, ?_⟩
  simp [h0]

/-- **Indices zero and one cancel.** -/
theorem el_comp_el_birth {L M P : ClosedOrientedManifold 2} {x : L ⟶ M} {y : M ⟶ P}
    (hx : IsBirth x) {γ : C(Circle, P.carrier)} (hy : IsBelt y γ)
    (hxy : diffeoClasses 2 (x ≫ y)) :
    (actionPieces H cover exists_translate natural).el (Piece.zero hx) ≫
      (actionPieces H cover exists_translate natural).el (Piece.one γ hy) =
    (actionPieces H cover exists_translate natural).mapOf _ hxy := by
  let T := (actionPieces H cover exists_translate natural)
  obtain ⟨χ, hχ, e⟩ := id hxy
  obtain ⟨b, hs, f, hf, hfu⟩ := exists_point_first (fun a => (H.isOfType a).connectedSpace)
    (fun L => exists_diffeomorph_standardSurface hI hI.isAnomalyFree_data L) L (χ.symm (γ 1))
  let Z := standardSurface (builtModel hI.isAnomalyFree_data)
  let r := Diffeomorph.refl (𝓡 2) (Z (0 :: b :: hs)).carrier ∞
  have hr : (Z (0 :: b :: hs)).orientation.Preserves (Z (0 :: b :: hs)).orientation r :=
    preserves_refl _
  have hv : φ.paragraph (birthPara (b :: hs)) ≫ mapValue H r hr ≫
      φ.paragraph (joinPara 0 b hs) = 𝟙 (φ.sentence (closedStandard (b :: hs))) := by
    rw [show mapValue H r hr = 𝟙 _ from T.mapD_refl r hr fun _ => rfl, Category.id_comp]
    exact paragraph_birth_join φ b hs
  have hcls := comp_eq_id_of_value H (Cell.toClass_cls _ (.birth (b :: hs)))
    (Cell.toClass_cls _ (.join 0 b hs)) r hr hv
  have hd : diffeoClasses 2 (Cell.cls (builtModel hI.isAnomalyFree_data) (.birth (b :: hs)) ≫
      Hom.ofDiffeo r hr ≫ Cell.cls (builtModel hI.isAnomalyFree_data) (.join 0 b hs)) :=
      ⟨_, preserves_refl _, hcls.trans (Hom.ofDiffeo_refl _).symm⟩
  have hcls₀ : Cell.cls _ (.birth (b :: hs)) ≫ Cell.cls _ (.join 0 b hs) =
      Hom.ofDiffeo (Diffeomorph.refl (𝓡 2) (Z (b :: hs)).carrier ∞) (preserves_refl _) := by
    have e1 : (Hom.ofDiffeo r hr : Z (0 :: b :: hs) ⟶ Z (0 :: b :: hs)) = 𝟙 (Z (0 :: b :: hs)) :=
      Hom.ofDiffeo_refl (Z (0 :: b :: hs))
    refine (congrArg (CategoryStruct.comp _) ?_).trans (hcls.trans (Hom.ofDiffeo_refl _).symm)
    exact (Category.id_comp _).symm.trans (congrArg (fun m => CategoryStruct.comp m _) e1.symm)
  have := (H.isOfType b).connectedSpace
  obtain ⟨a, ha, g, hg, h, hh, h₁, h₂⟩ := exists_isTranslate_birth_pair hx
    (isBirth_cls hI hI.isAnomalyFree_data (b :: hs)) hy
    (γ₀ := joinBelt hI hI.isAnomalyFree_data 0 b hs)
    (let ⟨_, _, h, _, hγ, _⟩ := joinBelt_spec hI hI.isAnomalyFree_data 0 b hs;
      isBelt_of_isBeltAt h hγ)
    e hcls₀ f hf
    (mem_connectedComponent_of_range_inFirst (joinBelt_mem_range_inFirst (hI := hI) 0 b hs 1) hfu)
  refine T.el_comp_el_of_pair (c := .birth (b :: hs)) (c' := .join 0 b hs) r hr
    (h := h) (hh := hh) h₁ ?_
    hd ?_ hxy
  · have key : ∀ g' hg', g' = g →
        (Piece.one γ hy).IsTranslate g' hg' h hh
          (pieceOf hI hI.isAnomalyFree_data hι (.join 0 b hs)) := by
      rintro g' hg' rfl
      exact h₂
    exact key _ _ (Diffeomorph.ext fun _ => rfl)
  · exact hv.trans ((T.map_congr hcls _ _).trans (T.map_id _)).symm

/-- **Indices two and three cancel.** -/
theorem el_comp_el_death {L M P : ClosedOrientedManifold 2} {x : L ⟶ M} {y : M ⟶ P}
    {γ : C(Circle, L.carrier)} (hx : IsBelt (Hom.reverse x : M ⟶ L) γ)
    (hy : IsBirth (Hom.reverse y : P ⟶ M)) (hxy : diffeoClasses 2 (x ≫ y)) :
    (actionPieces H cover exists_translate natural).el (Piece.two γ hx) ≫
      (actionPieces H cover exists_translate natural).el (Piece.three hy) =
    (actionPieces H cover exists_translate natural).mapOf _ hxy := by
  let T := (actionPieces H cover exists_translate natural)
  obtain ⟨χ, hχ, e⟩ := id hxy
  obtain ⟨b, hs, f, hf, hfu⟩ := exists_point_first (fun a => (H.isOfType a).connectedSpace)
    (fun L => exists_diffeomorph_standardSurface hI hI.isAnomalyFree_data L) P (χ (γ 1))
  let Z := standardSurface (builtModel hI.isAnomalyFree_data)
  let r := Diffeomorph.refl (𝓡 2) (Z (0 :: b :: hs)).carrier ∞
  have hr : (Z (0 :: b :: hs)).orientation.Preserves (Z (0 :: b :: hs)).orientation r :=
    preserves_refl _
  have hv : φ.paragraph (splitPara 0 b hs) ≫ mapValue H r hr ≫
      φ.paragraph (deathPara (b :: hs)) = 𝟙 (φ.sentence (closedStandard (b :: hs))) := by
    rw [show mapValue H r hr = 𝟙 _ from T.mapD_refl r hr fun _ => rfl, Category.id_comp]
    exact paragraph_split_death φ b hs
  have hcls := comp_eq_id_of_value H (Cell.toClass_cls _ (.split 0 b hs))
    (Cell.toClass_cls _ (.death (b :: hs))) r hr hv
  have hd : diffeoClasses 2 (Cell.cls (builtModel hI.isAnomalyFree_data) (.split 0 b hs) ≫
      Hom.ofDiffeo r hr ≫ Cell.cls (builtModel hI.isAnomalyFree_data) (.death (b :: hs))) :=
      ⟨_, preserves_refl _, hcls.trans (Hom.ofDiffeo_refl _).symm⟩
  have hcls₀ : Cell.cls _ (.split 0 b hs) ≫ Cell.cls _ (.death (b :: hs)) =
      Hom.ofDiffeo (Diffeomorph.refl (𝓡 2) (Z (b :: hs)).carrier ∞) (preserves_refl _) := by
    have e1 : (Hom.ofDiffeo r hr : Z (0 :: b :: hs) ⟶ Z (0 :: b :: hs)) = 𝟙 (Z (0 :: b :: hs)) :=
      Hom.ofDiffeo_refl (Z (0 :: b :: hs))
    refine (congrArg (CategoryStruct.comp _) ?_).trans (hcls.trans (Hom.ofDiffeo_refl _).symm)
    exact (Category.id_comp _).symm.trans (congrArg (fun m => CategoryStruct.comp m _) e1.symm)
  have := (H.isOfType b).connectedSpace
  obtain ⟨a, ha, g, hg, h, hh, h₁, h₂⟩ := exists_isTranslate_death_pair hx
    (γ₀ := joinBelt hI hI.isAnomalyFree_data 0 b hs)
    (let ⟨_, _, _, h, hγ, _⟩ := joinBelt_spec hI hI.isAnomalyFree_data 0 b hs;
      isBelt_of_isBeltAt h hγ)
    hy (isBirth_reverse_cls hI hI.isAnomalyFree_data (b :: hs)) e hcls₀ f hf
    (mem_connectedComponent_of_range_inFirst (joinBelt_mem_range_inFirst (hI := hI) 0 b hs 1) hfu)
  refine T.el_comp_el_of_pair (c := .split 0 b hs) (c' := .death (b :: hs)) r hr
    (h := h) (hh := hh) h₁ ?_
    hd ?_ hxy
  · have key : ∀ g' hg', g' = g →
        (Piece.three hy).IsTranslate g' hg' h hh
          (pieceOf hI hI.isAnomalyFree_data hι (.death (b :: hs))) := by
      rintro g' hg' rfl
      exact h₂
    exact key _ _ (Diffeomorph.ext fun _ => rfl)
  · exact hv.trans ((T.map_congr hcls _ _).trans (T.map_id _)).symm

/-- **Indices one and two cancel**, given on every first component with a handle a standard
triple with trivial value. -/
theorem el_comp_el_crossing
    (hpair : ∀ (a : ℕ) (hs : List ℕ), ∃ (w : (standardSurface (builtModel hI.isAnomalyFree_data)
        ((a + 1) :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          (standardSurface (builtModel hI.isAnomalyFree_data) ((a + 1) :: hs)).carrier)
      (hw : (standardSurface (builtModel hI.isAnomalyFree_data)
        ((a + 1) :: hs)).orientation.Preserves
          (standardSurface (builtModel hI.isAnomalyFree_data) ((a + 1) :: hs)).orientation w)
      (γ δ : C(Circle, (standardSurface (builtModel hI.isAnomalyFree_data)
        ((a + 1) :: hs)).carrier)),
      IsEmbedding γ ∧ IsEmbedding δ ∧ Surface.CrossOnce (range γ) (range δ) ∧
      SameCircle (genusBelt hI hI.isAnomalyFree_data hι a hs) γ ∧
      SameCircle ((w.toHomeomorph : C(_, _)).comp δ)
        (genusBelt hI hI.isAnomalyFree_data hι a hs) ∧
      φ.paragraph (genusPara a hs) ≫ mapValue H w hw ≫ φ.paragraph (lowerPara a hs) = 𝟙 _)
    {L M P : ClosedOrientedManifold 2} {x : L ⟶ M} {y : M ⟶ P} {γ δ : C(Circle, M.carrier)}
    (hx : IsBelt x γ) (hy : IsBelt (Hom.reverse y : P ⟶ M) δ)
    (hxy : diffeoClasses 2 (x ≫ y)) (hc : CrossesOnce (some γ) (some δ)) :
    (actionPieces H cover exists_translate natural).el (Piece.one γ hx) ≫
      (actionPieces H cover exists_translate natural).el (Piece.two δ hy) =
    (actionPieces H cover exists_translate natural).mapOf _ hxy := by
  let T := (actionPieces H cover exists_translate natural)
  obtain ⟨γ', δ', hγ, hδ, hγe, hδe, hcross⟩ := hc γ rfl δ rfl
  obtain ⟨k, hs, f, hf, hfu⟩ := exists_point_first (fun a => (H.isOfType a).connectedSpace)
    (fun L => exists_diffeomorph_standardSurface hI hI.isAnomalyFree_data L) M (γ' 1)
  let Z := standardSurface (builtModel hI.isAnomalyFree_data)
  let F : C(M.carrier, (Z (k :: hs)).carrier) := f.toHomeomorph
  have hcross' : Surface.CrossOnce (range (F.comp γ')) (range (F.comp δ')) := by
    rw [ContinuousMap.coe_comp, ContinuousMap.coe_comp, range_comp, range_comp]
    exact hcross.image f.toHomeomorph.isOpenEmbedding
  have hin : ∀ u, F (γ' u) ∈ range (inFirst (componentValue _ k) (closedValue _ hs)) :=
    fun u => mem_range_inFirst_of_mem_connectedComponent
      ((isPreconnected_range (F.comp γ').continuous).subset_connectedComponent ⟨1, rfl⟩ ⟨u, rfl⟩)
      hfu
  have hin' : ∀ u, F (δ' u) ∈ range (inFirst (componentValue _ k) (closedValue _ hs)) := by
    obtain ⟨_, -, hp, -, -⟩ := id hcross'
    obtain ⟨⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩⟩ := hp.ge rfl
    exact fun u => mem_range_inFirst_of_mem_connectedComponent
      ((isPreconnected_range (F.comp δ').continuous).subset_connectedComponent ⟨v₀, rfl⟩
        ⟨u, rfl⟩) (hv₀.trans hu₀.symm ▸ hin u₀)
  cases k with
  | zero =>
    exact absurd hcross' (not_crossOnce_inFirst (H.isOfType 0)
      (f.toHomeomorph.isEmbedding.comp hγe) (f.toHomeomorph.isEmbedding.comp hδe) hin hin')
  | succ a =>
    obtain ⟨w, hw, γs, δs, hγse, hδse, hcs, hγs, hδs, hv⟩ := hpair a hs
    have := (H.isOfType (a + 1)).connectedSpace
    have hs1 : γs 1 ∈ range (inFirst (componentValue _ (a + 1)) (closedValue _ hs)) := by
      obtain ⟨_, _, -, -, -, -, -, hr⟩ := genusBelt_spec hI hI.isAnomalyFree_data hι a hs
      have hb : ∀ u, genusBelt hI hI.isAnomalyFree_data hι a hs u ∈
          range (inFirst (componentValue _ (a + 1)) (closedValue _ hs)) := fun u => by
        obtain ⟨_, ⟨v, -, rfl⟩, hv'⟩ := hr.le (mem_range_self u)
        exact ⟨v, hv'⟩
      rcases hγs with h | h
      · exact mem_of_homotopic h (isClopen_range_inFirst _ _) (z := (1 : Circle)) (hb _)
      · have h' := mem_of_homotopic h (isClopen_range_inFirst _ _) (z := (1 : Circle)) (hb _)
        exact (congrArg γs (inv_one (G := Circle))) ▸ h'
    obtain ⟨e, he, he1, he2⟩ := CrossingPair.exists_diffeomorph_sameCircle
      (γ := F.comp γ') (δ := F.comp δ') (f.toHomeomorph.isEmbedding.comp hγe)
      (f.toHomeomorph.isEmbedding.comp hδe) hγse hδse hcross' hcs
      (mem_connectedComponent_of_range_inFirst hs1 (hin 1))
    let G : C(M.carrier, (Z ((a + 1) :: hs)).carrier) := (f.trans e).toHomeomorph
    have hg₁ : SameCircle (G.comp γ) (genusBelt hI hI.isAnomalyFree_data hι a hs) :=
      ((hγ.map G).trans he1).trans hγs.symm
    have hg₂ : SameCircle ((((f.trans e).trans w).toHomeomorph :
        C(M.carrier, (Z ((a + 1) :: hs)).carrier)).comp δ)
        (genusBelt hI hI.isAnomalyFree_data hι a hs) := by
      let Wc : C((Z ((a + 1) :: hs)).carrier, (Z ((a + 1) :: hs)).carrier) := w.toHomeomorph
      show SameCircle ((Wc.comp G).comp δ) _
      exact (((hδ.map G).trans he2).map Wc).trans hδs
    obtain ⟨A, hA, h₁⟩ := exists_isTranslate_one_of_sameCircle hx
      (let ⟨_, _, h, _, hγ, _⟩ := genusBelt_spec hI hI.isAnomalyFree_data hι a hs;
        isBelt_of_isBeltAt h hγ) (f.trans e) (preserves_trans hf he) hg₁
    obtain ⟨B, hB, h₂⟩ := exists_isTranslate_two_of_sameCircle hy
      (let ⟨_, _, _, h, hγ, _⟩ := genusBelt_spec hI hI.isAnomalyFree_data hι a hs;
        isBelt_of_isBeltAt h hγ) ((f.trans e).trans w)
      (preserves_trans (preserves_trans hf he) hw) hg₂
    have hcls := comp_eq_id_of_value H (Cell.toClass_cls _ (.genus a hs))
      (Cell.toClass_cls _ (.lower a hs)) w hw hv
    have hd : diffeoClasses 2 (Cell.cls (builtModel hI.isAnomalyFree_data) (.genus a hs) ≫
        Hom.ofDiffeo w hw ≫ Cell.cls (builtModel hI.isAnomalyFree_data) (.lower a hs)) :=
      ⟨_, preserves_refl _, hcls.trans (Hom.ofDiffeo_refl _).symm⟩
    exact T.el_comp_el_of_pair (c := .genus a hs) (c' := .lower a hs) w hw h₁ h₂
      hd
      (hv.trans ((T.map_congr hcls _ _).trans (T.map_id _)).symm) hxy

end BordismPresentation.StandardPiece
