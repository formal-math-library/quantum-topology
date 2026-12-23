import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.BaseAdjoints
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Horizontal
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.HorizontalLeft
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.StrictLift
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.StrictSection
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsObjects
import Canon.Lemmas.HigherCat.InvertibleComponent

/-!
# Left adjoints of horizontal edges of the strict line

At a point of the grid the strict line of the levels over that of the bases is the undercategory
over its base. So horizontal edges lift triangles, complete triangles and are unique over the
base there, and over a base with left adjoints every horizontal edge has one.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_leftAdjoint_of_section`: along a section at the points.
* `FusionFieldTheory.CosliceTwo.exists_leftAdjoint_horizontal`: **left adjoints of horizontal
  edges of the strict line.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (colLevels)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Section

variable {Y Y₁ : SimplicialObject (SimplicialObject SSet.{0})} (φ : Y ⟶ Y₁)
  {hr : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  {hr₁ : ∀ a, IsSegalSpace (Y₁.obj a)} {hc₁ : ∀ b, IsSegalSpace (Y₁ ⋙ (evaluation _ _).obj b)}
  {L L₁ : SimplicialObject SSet.{0}} {q : L ⟶ L₁}
  (s : L ⟶ Y ⋙ (evaluation _ _).obj (op ⦋0⦌)) (s₁ : L₁ ⟶ Y₁ ⋙ (evaluation _ _).obj (op ⦋0⦌))
  (hsq : ∀ n, s.app n ≫ (φ.app n).app (op ⦋0⦌) = q.app n ≫ s₁.app n)
  (hs : ∀ n, IsWeakEquivalence (s.app n)) (hs₁ : ∀ n, IsWeakEquivalence (s₁.app n))
  (hL : ∀ n, SSet.KanComplex (L.obj n)) (hL₁ : ∀ n, SSet.KanComplex (L₁.obj n))
  {Hor₀ : (L _⦋1⦌) _⦋0⦌ → Prop}
  (hHor₀ : ∀ e e', SSet.π₀.mk e = SSet.π₀.mk e' → Hor₀ e → Hor₀ e')
  (hid₀ : ∀ x, Hor₀ ((L.σ 0).app (op ⦋0⦌) x))
  (hA₀ : ∀ p : (hoPullback (q.app (op ⦋1⦌)) (L₁.δ (1 : Fin 3))) _⦋0⦌,
    ∃ T : (L _⦋2⦌) _⦋0⦌, Hor₀ ((L.δ (2 : Fin 3)).app (op ⦋0⦌) T) ∧
      SSet.π₀.mk ((hoPullback.lift (q.naturality (SimplexCategory.δ (1 : Fin 3)).op)).app
        (op ⦋0⦌) T) = SSet.π₀.mk p)
  (hI₀ : ∀ T : (L _⦋2⦌) _⦋0⦌, Hor₀ ((L.δ (2 : Fin 3)).app (op ⦋0⦌) T) →
    Hor₀ ((L.δ (1 : Fin 3)).app (op ⦋0⦌) T) → Hor₀ ((L.δ (0 : Fin 3)).app (op ⦋0⦌) T))
  (hU₀ : ∀ e e', Hor₀ e → Hor₀ e' →
    SSet.π₀.mk ((hoPullback.lift (q.naturality (SimplexCategory.δ (1 : Fin 2)).op)).app
        (op ⦋0⦌) e) =
      SSet.π₀.mk ((hoPullback.lift (q.naturality (SimplexCategory.δ (1 : Fin 2)).op)).app
        (op ⦋0⦌) e') →
    ∃ T : (L _⦋2⦌) _⦋0⦌,
      SSet.π₀.mk ((L.δ (2 : Fin 3)).app (op ⦋0⦌) T) = SSet.π₀.mk e ∧
      SSet.π₀.mk ((L.δ (1 : Fin 3)).app (op ⦋0⦌) T) = SSet.π₀.mk e' ∧
      HigherCat.IsInvertible L ((L.δ (0 : Fin 3)).app (op ⦋0⦌) T))
  (hk : ∀ a, IsCompleteSegalSpace (Y.obj a)) (hk₁ : ∀ a, IsCompleteSegalSpace (Y₁.obj a))
  (h₁ : IsHomotopyPullback ((Y _⦋1⦌).δ (n := 0) 0) ((φ.app (op ⦋1⦌)).app (op ⦋1⦌))
    ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) ((Y₁ _⦋1⦌).δ (n := 0) 0))
  (h₀ : IsHomotopyPullback ((Y _⦋0⦌).δ (n := 0) 0) ((φ.app (op ⦋0⦌)).app (op ⦋1⦌))
    ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) ((Y₁ _⦋0⦌).δ (n := 0) 0))

include hsq hs hs₁ hL hL₁ hHor₀ hid₀ hA₀ hI₀ hU₀ hk hk₁ h₁ h₀ in
/-- **Left adjoints along a section at the points.** -/
theorem exists_leftAdjoint_of_section
    (hleft : ∀ {x y : MarkedBicat (isMarked_pinned hr₁ hc₁)} (g : x ⟶ y),
      ∃ h : y ⟶ x, Nonempty (Bicategory.Adjunction h g))
    {a b : MarkedBicat (isMarked_pinned hr hc)} (c : a ⟶ b) {e : (L _⦋1⦌) _⦋0⦌} (he : Hor₀ e)
    (hce : SSet.π₀.mk ((s.app (op ⦋1⦌)).app (op ⦋0⦌) e) =
      SSet.π₀.mk (mapPoint (pinnedι Y) c.edge)) :
    ∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l c) := by
  have kY : ∀ n, SSet.KanComplex ((Y ⋙ (evaluation _ _).obj (op ⦋0⦌)).obj n) := fun n =>
    (hr n).1 0
  have kY₁ : ∀ n, SSet.KanComplex ((Y₁ ⋙ (evaluation _ _).obj (op ⦋0⦌)).obj n) := fun n =>
    (hr₁ n).1 0
  -- the section reaches every component once
  have surj : ∀ {n} (x : ((Y.obj n).obj (op ⦋0⦌)) _⦋0⦌),
      ∃ x₀, SSet.π₀.mk ((s.app n).app (op ⦋0⦌) x₀) = SSet.π₀.mk x := fun {n} x => by
    obtain ⟨u, hu⟩ := (hs n).bijective_mapπ₀.2 (SSet.π₀.mk x)
    obtain ⟨x₀, rfl⟩ := SSet.π₀.mk_surjective u
    exact ⟨x₀, (SSet.mapπ₀_mk _ _).symm.trans hu⟩
  have inj : ∀ {n} {x x' : (L.obj n) _⦋0⦌},
      SSet.π₀.mk ((s.app n).app (op ⦋0⦌) x) = SSet.π₀.mk ((s.app n).app (op ⦋0⦌) x') →
      SSet.π₀.mk x = SSet.π₀.mk x' := fun {n x x'} h =>
    (hs n).bijective_mapπ₀.1 ((SSet.mapπ₀_mk _ _).trans (h.trans (SSet.mapπ₀_mk _ _).symm))
  have face : ∀ {n n' : SimplexCategoryᵒᵖ} (u : n ⟶ n') (x : (L.obj n) _⦋0⦌),
      (s.app n').app (op ⦋0⦌) ((L.map u).app (op ⦋0⦌) x) =
        ((Y.map u).app (op ⦋0⦌)).app (op ⦋0⦌) ((s.app n).app (op ⦋0⦌) x) := fun u x =>
    congrArg (fun k => k.app (op ⦋0⦌) x) (s.naturality u)
  -- the two comparisons with the fibre products
  let M (u : op (⦋1⦌ : SimplexCategory) ⟶ op ⦋0⦌) :
      hoPullback (q.app (op ⦋0⦌)) (L₁.map u) ⟶
        hoPullback ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) ((Y₁.map u).app (op ⦋0⦌)) :=
    hoPullback.map (s.app _) (s₁.app _) (s₁.app _) (hsq _).symm (s₁.naturality u)
  let M' (u : op (⦋2⦌ : SimplexCategory) ⟶ op ⦋1⦌) :
      hoPullback (q.app (op ⦋1⦌)) (L₁.map u) ⟶
        hoPullback ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) ((Y₁.map u).app (op ⦋0⦌)) :=
    hoPullback.map (s.app _) (s₁.app _) (s₁.app _) (hsq _).symm (s₁.naturality u)
  let Hor (x : levelPoint Y 1) : Prop :=
    ∃ x₀, Hor₀ x₀ ∧ SSet.π₀.mk ((s.app (op ⦋1⦌)).app (op ⦋0⦌) x₀) = SSet.π₀.mk x
  have hor : ∀ {x} {x₀ : (L _⦋1⦌) _⦋0⦌}, Hor x →
      SSet.π₀.mk ((s.app (op ⦋1⦌)).app (op ⦋0⦌) x₀) = SSet.π₀.mk x → Hor₀ x₀ :=
    fun ⟨_, h, h'⟩ h'' => hHor₀ _ _ (inj (h'.trans h''.symm)) h
  refine exists_leftAdjoint_of_horizontal φ (hr := hr) (hc := hc) (hr₁ := hr₁) (hc₁ := hc₁) hk hk₁ h₁ h₀ (Hor := Hor)
    (fun x x' h ⟨x₀, h', h''⟩ => ⟨x₀, h', h''.trans h⟩) (fun x => ?_) (fun p => ?_)
    (fun T h₂ h₁' => ?_) (fun x x' hx hx' h => ?_) hleft c ⟨e, he, hce⟩
  · obtain ⟨x₀, hx₀⟩ := surj x
    exact ⟨_, hid₀ x₀, (congrArg SSet.π₀.mk (face _ x₀)).trans
      (π₀_mk_app_eq ((Y.map (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌)) hx₀)⟩
  · let u := (SimplexCategory.δ (1 : Fin 3)).op
    have := hL (op ⦋1⦌)
    have := hL₁ (op ⦋1⦌)
    have := hL₁ (op ⦋2⦌)
    have := kY (op ⦋1⦌)
    have := kY₁ (op ⦋1⦌)
    have := kY₁ (op ⦋2⦌)
    have hM : IsWeakEquivalence (M' u) :=
      isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hs _) (hs₁ _) (hs₁ _) _ _
    obtain ⟨z, hz⟩ := hM.bijective_mapπ₀.2 (SSet.π₀.mk p)
    obtain ⟨p₀, rfl⟩ := SSet.π₀.mk_surjective z
    obtain ⟨T, hT, hTp⟩ := hA₀ p₀
    refine ⟨(s.app (op ⦋2⦌)).app (op ⦋0⦌) T, ⟨_, hT, congrArg SSet.π₀.mk (face _ T)⟩, ?_⟩
    refine Eq.trans ?_ ((π₀_mk_app_eq (M' u) hTp).trans ((SSet.mapπ₀_mk _ _).symm.trans hz))
    refine congrArg SSet.π₀.mk
      (congrArg (fun k => k.app (op ⦋0⦌) T) (?_ : s.app _ ≫ _ = hoPullback.lift _ ≫ M' u))
    refine (hoPullback.comp_lift _ _).trans (Eq.trans ?_ (hoPullback.lift_map _ _ _ _ _ _).symm)
    exact hoPullback.lift_congr _ (s.naturality u).symm (hsq _)
  · obtain ⟨T₀, hT₀⟩ := surj T
    have hT : ∀ i : Fin 3, SSet.π₀.mk ((s.app (op ⦋1⦌)).app (op ⦋0⦌)
        ((L.δ i).app (op ⦋0⦌) T₀)) = SSet.π₀.mk (levelMap (SimplexCategory.δ i) T) := fun i =>
      (congrArg SSet.π₀.mk (face _ T₀)).trans
        (π₀_mk_app_eq ((Y.map (SimplexCategory.δ i).op).app (op ⦋0⦌)) hT₀)
    exact ⟨_, hI₀ T₀ (hor h₂ (hT 2)) (hor h₁' (hT 1)), hT 0⟩
  · obtain ⟨x₀, h₀x, hx₀⟩ := hx
    obtain ⟨x₀', h₀x', hx₀'⟩ := hx'
    let u := (SimplexCategory.δ (1 : Fin 2)).op
    have := hL (op ⦋0⦌)
    have := hL₁ (op ⦋0⦌)
    have := hL₁ (op ⦋1⦌)
    have := kY (op ⦋0⦌)
    have := kY₁ (op ⦋0⦌)
    have := kY₁ (op ⦋1⦌)
    have hM : IsWeakEquivalence (M u) :=
      isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hs _) (hs₁ _) (hs₁ _) _ _
    have hl : hoPullback.lift (q.naturality u) ≫ M u = s.app _ ≫ sourceImage φ := by
      refine (hoPullback.lift_map _ _ _ _ _ _).trans (Eq.trans ?_ (hoPullback.comp_lift _ _).symm)
      exact hoPullback.lift_congr _ (s.naturality u) (hsq _).symm
    have hl' : ∀ z, SSet.π₀.mk ((M u).app (op ⦋0⦌)
        ((hoPullback.lift (q.naturality u)).app (op ⦋0⦌) z)) =
          SSet.π₀.mk ((sourceImage φ).app (op ⦋0⦌) ((s.app _).app (op ⦋0⦌) z)) := fun z =>
      congrArg SSet.π₀.mk (congrArg (fun k => k.app (op ⦋0⦌) z) hl)
    obtain ⟨T, hT₂, hT₁, hT₀⟩ := hU₀ x₀ x₀' h₀x h₀x' (hM.bijective_mapπ₀.1
      ((SSet.mapπ₀_mk _ _).trans ((hl' x₀).trans ((π₀_mk_app_eq (sourceImage φ) hx₀).trans
        (h.trans ((π₀_mk_app_eq (sourceImage φ) hx₀'.symm).trans
          ((hl' x₀').symm.trans (SSet.mapπ₀_mk _ _).symm)))))))
    refine ⟨(s.app (op ⦋2⦌)).app (op ⦋0⦌) T, ?_, ?_, ?_⟩
    · exact ((congrArg SSet.π₀.mk (face _ T)).symm.trans
        (π₀_mk_app_eq (s.app (op ⦋1⦌)) hT₂)).trans hx₀
    · exact ((congrArg SSet.π₀.mk (face _ T)).symm.trans
        (π₀_mk_app_eq (s.app (op ⦋1⦌)) hT₁)).trans hx₀'
    · exact (congrArg (HigherCat.IsInvertible (Y ⋙ (evaluation _ _).obj (op ⦋0⦌)))
        (face (SimplexCategory.δ (0 : Fin 3)).op T)).mp (HigherCat.IsInvertible.map s hT₀)

end Section

/-- The vertical side of a degenerate edge is invertible. -/
theorem isHorizontalEdge_degenerate {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {r : ℕ}
    (x : ((Codiagonal.total (Codiagonal.decalage C) r) _⦋0⦌) _⦋0⦌) :
    IsHorizontalEdge C r
      (((Codiagonal.total (Codiagonal.decalage C) r).σ 0).app (op ⦋0⦌) x) := by
  refine (congrArg (HigherCat.IsInvertible (Codiagonal.vertical (Codiagonal.decalage C) r))
    ?_).mp (isInvertible_degenerate _ ((Codiagonal.restrict (Codiagonal.decalage C) r
      (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)).app (op ⦋0⦌) x))
  refine congrArg (fun k => k.app (op ⦋0⦌) x) (((Codiagonal.restrict_levMap _ _ _
    (𝟙 ⦋0⦌) (SimplexCategory.σ (0 : Fin 1))).trans ?_).trans
      (Codiagonal.map_restrict (SimplexCategory.σ (0 : Fin 1)) _ _ _).symm)
  congr 1; decide

/-- Horizontality only depends on the component. -/
theorem isHorizontalEdge_congr {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {r : ℕ}
    (hC : CobordismLow.Local.IsTarget C)
    {x x' : ((Codiagonal.total (Codiagonal.decalage C) r) _⦋1⦌) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk x') (hx : IsHorizontalEdge C r x) : IsHorizontalEdge C r x' :=
  (isInvertible_congr_of_π₀_mk_eq
    (fun _ => Codiagonal.kanComplex_level (Codiagonal.isTarget_decalage hC) _)
    (π₀_mk_app_eq (Codiagonal.verEdge (Codiagonal.decalage C) r) h)).1 hx

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ}
  (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ'

/-- Without chains the strict line of the bases does not change with the height. -/
theorem isWeakEquivalence_baseLine_zero_δ :
    IsWeakEquivalence (((lineCells (baseLevels Z) (m : SegalGamma) 1) _⦋0⦌).δ (n := 0) 0) := by
  let X := (HigherCat.Bridge.ofGammaSpace Z).obj (m : SegalGamma)
  let W := NUpleSimplicialSpace.cells 1 X
  have hw : IsWeakEquivalence ((W _⦋0⦌).map
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) := by
    let F := freezeFunctor (0 : Fin 3) (zeroIndex 3)
    let k : Fin 3 → SimplexCategory := (cellIndexFunctor 1 3).obj (⦋0⦌, ⦋1⦌)
    have e₁ : k = F.obj k := funext fun j => by fin_cases j <;> rfl
    have e₀ : F.obj (zeroIndex 3) = (cellIndexFunctor 1 3).obj (⦋0⦌, ⦋0⦌) :=
      funext fun j => by fin_cases j <;> rfl
    have h := (((Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ).2 (m : SegalGamma)).1.2
      (0 : Fin 3) (zeroIndex 3)).isWeakEquivalence_map rfl (toZero k)
    have hf : (cellIndexFunctor 1 3).map ((𝟙 ⦋0⦌, SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :
        ((⦋0⦌, ⦋1⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌)) =
        eqToHom e₁ ≫ F.map (toZero k) ≫ eqToHom e₀ :=
      funext fun j => by fin_cases j <;> exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
    have h' : IsWeakEquivalence (X.map ((cellIndexFunctor 1 3).map
        ((𝟙 ⦋0⦌, SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :
          ((⦋0⦌, ⦋1⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌))).op) := by
      rw [hf, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
      exact ((isWeakEquivalence_of_isIso _).comp h).comp (isWeakEquivalence_of_isIso _)
    exact h'
  have hδ : IsWeakEquivalence ((W _⦋0⦌).δ (n := 0) 0) := by
    refine IsWeakEquivalence.of_comp_left hw ?_
    rw [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
      show SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 _ from
        Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
    exact isWeakEquivalence_id _
  refine IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_cellsToBase m hZ hZ' (op ⦋0⦌) (op ⦋1⦌)) ?_
  exact (congrArg IsWeakEquivalence (((cellsToBase Z m).app (op ⦋0⦌)).naturality
    (SimplexCategory.δ (0 : Fin 2)).op)).mp
    (hδ.comp (isWeakEquivalence_cellsToBase m hZ hZ' (op ⦋0⦌) (op ⦋0⦌)))

omit hZ hZ' in
/-- A map of simplicial spaces with last faces of edges weak equivalences is cartesian along
them. -/
theorem isHomotopyPullback_δ_zero_of_isWeakEquivalence {T T' : SimplicialObject SSet.{0}}
    (α : T ⟶ T') [SSet.KanComplex (T _⦋0⦌)] [SSet.KanComplex (T' _⦋0⦌)]
    [SSet.KanComplex (T' _⦋1⦌)] (hT : IsWeakEquivalence (T.δ (n := 0) 0))
    (hT' : IsWeakEquivalence (T'.δ (n := 0) 0)) :
    IsHomotopyPullback (T.δ (n := 0) 0) (α.app (op ⦋1⦌)) (α.app (op ⦋0⦌)) (T'.δ (n := 0) 0) :=
  .of_isWeakEquivalence_lift (α.naturality (SimplexCategory.δ (0 : Fin 2)).op)
    (IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _ hT')
      ((congrArg IsWeakEquivalence (hoPullback.lift_fst _)).mpr hT))

omit hZ hZ' in
/-- A line of a family does not change along the line where the family is essentially constant. -/
theorem isWeakEquivalence_lineCells_δ
    {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)} {r : SegalGamma} {i : Fin 2}
    {n : SimplexCategoryᵒᵖ} (h : IsEssentiallyConstant ((T.obj n).obj r)) :
    IsWeakEquivalence (((lineCells T r i).obj n).δ (n := 0) 0) :=
  h.isWeakEquivalence_map_op _

omit hZ hZ' in
/-- A map of lines is cartesian along last faces that are weak equivalences. -/
theorem IsStrictLineSquare.of_isWeakEquivalence
    {T T' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)} (α : T ⟶ T')
    (r : SegalGamma) (i : Fin 2) (a : SimplexCategoryᵒᵖ)
    (h₁ : SSet.KanComplex (((lineCells T r i).obj a).obj (op ⦋0⦌)))
    (h₂ : SSet.KanComplex (((lineCells T' r i).obj a).obj (op ⦋0⦌)))
    (h₃ : SSet.KanComplex (((lineCells T' r i).obj a).obj (op ⦋1⦌)))
    (hT : IsWeakEquivalence (((lineCells T r i).obj a).δ (n := 0) 0))
    (hT' : IsWeakEquivalence (((lineCells T' r i).obj a).δ (n := 0) 0)) :
    IsStrictLineSquare α r i a :=
  @isHomotopyPullback_δ_zero_of_isWeakEquivalence _ _ ((lineMap α r i).app a) h₁ h₂ h₃ hT hT'

/-- **Without chains the square of the strict line at the end of the height is cartesian.** -/
theorem isHomotopyPullback_strictLine_δ_zero_zero :
    IsStrictLineSquare (toBase Z) (m : SegalGamma) 1 (op ⦋0⦌) :=
  IsStrictLineSquare.of_isWeakEquivalence (toBase Z) (m : SegalGamma) 1 (op ⦋0⦌)
    ((isSegalSpace_levelsLine_column hZ hZ' m (op ⦋0⦌)).1 0)
    ((isSegalSpace_baseLine_column hZ hZ' m (op ⦋0⦌)).1 0)
    ((isSegalSpace_baseLine_column hZ hZ' m (op ⦋0⦌)).1 1)
    (isWeakEquivalence_lineCells_δ (isEssentiallyConstant_levels_zero (Z := Z) m))
    (isWeakEquivalence_baseLine_zero_δ hZ hZ')

omit hZ hZ' in
/-- A family of maps to the points of a strict line, natural in the length, as one map. -/
def lineSection {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)} {r : SegalGamma}
    {L : SimplicialObject SSet.{0}}
    (f : ∀ n : SimplexCategory, L.obj (op n) ⟶ ((T.obj (op n)).obj r).obj (op pointGridIndex))
    (hf : ∀ {n n' : SimplexCategory} (u : n ⟶ n'),
      L.map u.op ≫ f n = f n' ≫ ((T.map u.op).app r).app (op pointGridIndex)) :
    L ⟶ lineCells T r 1 ⋙ (evaluation _ _).obj (op ⦋0⦌) where
  app n := f n.unop
  naturality _ _ u := hf u.unop

section Family

variable {T T' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)} (α : T ⟶ T')
  {r : SegalGamma} {L L₁ : SimplicialObject SSet.{0}} {q : L ⟶ L₁}
  (f : ∀ n : SimplexCategory, L.obj (op n) ⟶ ((T.obj (op n)).obj r).obj (op pointGridIndex))
  (f₁ : ∀ n : SimplexCategory, L₁.obj (op n) ⟶ ((T'.obj (op n)).obj r).obj (op pointGridIndex))
  {hr : ∀ a, IsSegalSpace ((lineCells T r 1).obj a)}
  {hc : ∀ b, IsSegalSpace (lineCells T r 1 ⋙ (evaluation _ _).obj b)}
  {hr₁ : ∀ a, IsSegalSpace ((lineCells T' r 1).obj a)}
  {hc₁ : ∀ b, IsSegalSpace (lineCells T' r 1 ⋙ (evaluation _ _).obj b)}

omit hZ hZ' in
/-- Left adjoints along a section at the point of a family. -/
theorem exists_leftAdjoint_lineMap
    (hf : ∀ {n n' : SimplexCategory} (u : n ⟶ n'),
      L.map u.op ≫ f n = f n' ≫ ((T.map u.op).app r).app (op pointGridIndex))
    (hf₁ : ∀ {n n' : SimplexCategory} (u : n ⟶ n'),
      L₁.map u.op ≫ f₁ n = f₁ n' ≫ ((T'.map u.op).app r).app (op pointGridIndex))
    (hsq : ∀ n : SimplexCategory, f n ≫ ((α.app (op n)).app r).app (op pointGridIndex) =
      q.app (op n) ≫ f₁ n)
    (hw : ∀ n, IsWeakEquivalence (f n) ∧ IsWeakEquivalence (f₁ n))
    (hL : ∀ n, SSet.KanComplex (L.obj n)) (hL₁ : ∀ n, SSet.KanComplex (L₁.obj n))
    {Hor₀ : (L _⦋1⦌) _⦋0⦌ → Prop}
    (hHor₀ : ∀ e e', SSet.π₀.mk e = SSet.π₀.mk e' → Hor₀ e → Hor₀ e')
    (hid₀ : ∀ x, Hor₀ ((L.σ 0).app (op ⦋0⦌) x))
    (hA₀ : ∀ p : (hoPullback (q.app (op ⦋1⦌)) (L₁.δ (1 : Fin 3))) _⦋0⦌,
      ∃ S : (L _⦋2⦌) _⦋0⦌, Hor₀ ((L.δ (2 : Fin 3)).app (op ⦋0⦌) S) ∧
        SSet.π₀.mk ((hoPullback.lift (q.naturality (SimplexCategory.δ (1 : Fin 3)).op)).app
          (op ⦋0⦌) S) = SSet.π₀.mk p)
    (hI₀ : ∀ S : (L _⦋2⦌) _⦋0⦌, Hor₀ ((L.δ (2 : Fin 3)).app (op ⦋0⦌) S) →
      Hor₀ ((L.δ (1 : Fin 3)).app (op ⦋0⦌) S) → Hor₀ ((L.δ (0 : Fin 3)).app (op ⦋0⦌) S))
    (hU₀ : ∀ e e', Hor₀ e → Hor₀ e' →
      SSet.π₀.mk ((hoPullback.lift (q.naturality (SimplexCategory.δ (1 : Fin 2)).op)).app
          (op ⦋0⦌) e) =
        SSet.π₀.mk ((hoPullback.lift (q.naturality (SimplexCategory.δ (1 : Fin 2)).op)).app
          (op ⦋0⦌) e') →
      ∃ S : (L _⦋2⦌) _⦋0⦌,
        SSet.π₀.mk ((L.δ (2 : Fin 3)).app (op ⦋0⦌) S) = SSet.π₀.mk e ∧
        SSet.π₀.mk ((L.δ (1 : Fin 3)).app (op ⦋0⦌) S) = SSet.π₀.mk e' ∧
        HigherCat.IsInvertible L ((L.δ (0 : Fin 3)).app (op ⦋0⦌) S))
    (hk : ∀ a, IsCompleteSegalSpace ((lineCells T r 1).obj a))
    (hk₁ : ∀ a, IsCompleteSegalSpace ((lineCells T' r 1).obj a))
    (h₁ : IsHomotopyPullback (((lineCells T r 1) _⦋1⦌).δ (n := 0) 0)
      (((lineMap α r 1).app (op ⦋1⦌)).app (op ⦋1⦌)) (((lineMap α r 1).app (op ⦋1⦌)).app (op ⦋0⦌))
      (((lineCells T' r 1) _⦋1⦌).δ (n := 0) 0))
    (h₀ : IsHomotopyPullback (((lineCells T r 1) _⦋0⦌).δ (n := 0) 0)
      (((lineMap α r 1).app (op ⦋0⦌)).app (op ⦋1⦌)) (((lineMap α r 1).app (op ⦋0⦌)).app (op ⦋0⦌))
      (((lineCells T' r 1) _⦋0⦌).δ (n := 0) 0))
    (hleft : ∀ {x y : MarkedBicat (isMarked_pinned hr₁ hc₁)} (g : x ⟶ y),
      ∃ h : y ⟶ x, Nonempty (Bicategory.Adjunction h g))
    {a b : MarkedBicat (isMarked_pinned hr hc)} (c : a ⟶ b) {e : levelPoint (lineCells T r 1) 1}
    (he : mapPoint (pinnedι (lineCells T r 1)) c.edge = e) {e₀ : (L _⦋1⦌) _⦋0⦌} (he₀ : Hor₀ e₀)
    (hce : SSet.π₀.mk ((f ⦋1⦌).app (op ⦋0⦌) e₀) = SSet.π₀.mk (lineEdge T r 1 e)) :
    ∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l c) :=
  exists_leftAdjoint_of_section (lineMap α r 1) (hr := hr) (hc := hc) (hr₁ := hr₁) (hc₁ := hc₁)
    (lineSection f hf) (lineSection f₁ hf₁)
    (fun n => hsq n.unop) (fun n => (hw n.unop).1) (fun n => (hw n.unop).2) hL hL₁ hHor₀ hid₀ hA₀
    hI₀ hU₀ hk hk₁ h₁ h₀ hleft c he₀ (hce.trans (congrArg SSet.π₀.mk he.symm))

omit hZ hZ' in
/-- An edge of a line is one of a section up to homotopy, with the properties of its retraction. -/
theorem exists_point_of_lineEdge {B : SSet.{0}}
    {j : B ⟶ ((T.obj (op ⦋1⦌)).obj r).obj (op pointGridIndex)}
    {u : ((T.obj (op ⦋1⦌)).obj r).obj (op pointGridIndex) ⟶ B} (hj : IsWeakEquivalence j)
    (h : j ≫ u = 𝟙 B) {P : B _⦋0⦌ → Prop}
    (hP : ∀ z z', SSet.π₀.mk z = SSet.π₀.mk z' → P z → P z')
    (e : levelPoint (lineCells T r 1) 1) (he : P (u.app (op ⦋0⦌) (lineEdge T r 1 e))) :
    ∃ z, P z ∧ SSet.π₀.mk (j.app (op ⦋0⦌) z) = SSet.π₀.mk (lineEdge T r 1 e) := by
  obtain ⟨v, hv⟩ := hj.bijective_mapπ₀.2 (SSet.π₀.mk (lineEdge T r 1 e))
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective v
  rw [SSet.mapπ₀_mk] at hv
  refine ⟨z, hP _ _ ((π₀_mk_app_eq u hv).symm.trans ?_) he, hv⟩
  exact congrArg SSet.π₀.mk (congrArg (fun k => k.app (op ⦋0⦌) z) h)

end Family

/-- The strict line of the bases is complete in the height. -/
theorem isCompleteSegalSpace_baseLine (n : SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace ((lineCells (baseLevels Z) (m : SegalGamma) 1).obj n) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = op ⦋k⦌ := ⟨n.unop.len, rfl⟩
  exact isCompleteSegalSpace_strictBase hZ hZ' 1 (zeroIndex 2) m k

/-- The strict line of the levels is complete in the height. -/
theorem isCompleteSegalSpace_levelsLine (n : SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace ((lineCells (levels Z) (m : SegalGamma) 1).obj n) :=
  isCompleteSegalSpace_slice_levels hZ hZ' n m 1 (zeroIndex 2)

/-- **Horizontal edges of the strict line have left adjoints over a base with left adjoints.** -/
theorem exists_leftAdjoint_horizontal
    {hS : ∀ a, IsSegalSpace ((lineCells (levels Z) (m : SegalGamma) 1).obj a)}
    {hS' : ∀ b, IsSegalSpace (lineCells (levels Z) (m : SegalGamma) 1 ⋙ (evaluation _ _).obj b)}
    {hB : ∀ a, IsSegalSpace ((lineCells (baseLevels Z) (m : SegalGamma) 1).obj a)}
    {hB' : ∀ b, IsSegalSpace (lineCells (baseLevels Z) (m : SegalGamma) 1 ⋙
      (evaluation _ _).obj b)}
    (hleft : ∀ {x y : MarkedBicat (isMarked_pinned hB hB')} (g : x ⟶ y),
      ∃ h : y ⟶ x, Nonempty (Bicategory.Adjunction h g))
    {a b : MarkedBicat (isMarked_pinned hS hS')} (c : a ⟶ b)
    {e : levelPoint (lineCells (levels Z) (m : SegalGamma) 1) 1}
    (he : mapPoint (pinnedι (lineCells (levels Z) (m : SegalGamma) 1)) c.edge = e)
    (hc : IsHorizontalLine Z m e) :
    ∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l c) := by
  let C := pointGrid Z
  have hC : IsSymmetricMonoidalComplete C :=
    (congrArg (fun k => IsSymmetricMonoidalComplete ((gridPower Z).obj (op k)))
      pointGridIndex_eq).mpr (isSymmetricMonoidalComplete_gridPower_zero hZ hZ')
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hD := Codiagonal.isTarget_decalage hT
  obtain ⟨sec, secBase, hn, hn', hsq, hw⟩ := exists_strictSection m hZ hZ'
  obtain ⟨e₀, he₀, hce⟩ := exists_point_of_lineEdge (hw ⦋1⦌).1 (hw ⦋1⦌).2.2
    (P := IsHorizontalEdge C m) (fun _ _ h hx => isHorizontalEdge_congr hT h hx) e
    (by delta IsHorizontalLine underEdge at hc; with_reducible exact hc)
  refine exists_leftAdjoint_lineMap (toBase Z) (r := (m : SegalGamma))
    (L := Codiagonal.total (Codiagonal.decalage C) m)
    (L₁ := Codiagonal.total (Codiagonal.constantColumns (Codiagonal.rowCells C)) m)
    (q := chainProj C m) sec secBase (hr := hS) (hc := hS') (hr₁ := hB) (hc₁ := hB') hn hn' hsq
    (fun n => ⟨(hw n).1, (hw n).2.1⟩)
    (fun n => Codiagonal.kanComplex_obj hD (Codiagonal.lineIndex m n.unop))
    (fun n => Codiagonal.kanComplex_obj (Codiagonal.isTarget_constantColumns
      (isSymmetricMonoidal_rowCells hT)) (Codiagonal.lineIndex m n.unop))
    (Hor₀ := IsHorizontalEdge C m) (fun _ _ h hx => isHorizontalEdge_congr hT h hx)
    (fun x => isHorizontalEdge_degenerate x)
    (fun p => exists_triangle_over hC p) (fun T h₂ h₁ => (isHorizontalEdge_iff hC T h₂).1 h₁)
    (fun x x' hx hx' h => exists_triangle_of_horizontal hC hx hx' h)
    (isCompleteSegalSpace_levelsLine hZ hZ') (isCompleteSegalSpace_baseLine hZ hZ')
    (isHomotopyPullback_strictLine_δ_zero hZ hZ') (isHomotopyPullback_strictLine_δ_zero_zero hZ hZ')
    hleft c he he₀ hce

end FusionFieldTheory.CosliceTwo
