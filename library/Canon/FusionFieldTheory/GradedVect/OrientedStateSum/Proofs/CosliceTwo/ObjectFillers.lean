import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.FirstRow
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsTarget
import Canon.FusionFieldTheory.Proofs.Core.Presentation
import Canon.FusionFieldTheory.Proofs.FixedPoints.RetractFibres

/-!
# Fillers in the objects of the two-level lax coslice

In a presented 3-category of finite tensor categories the spaces of objects and of 1-morphisms
fill the boundaries of dimension at least five, so do those of its unions of components and of
targets weakly equivalent to these, and hence so does the space of objects of the two-level lax
coslice: up to weak equivalence it is the space of 1-morphisms out of the unit.

## Main results

* `FusionFieldTheory.CosliceTwo.liftsFrom_endsMap`: the spaces of arrows of a presented target.
* `FusionFieldTheory.CosliceTwo.exists_filler_zeroSlice`: fillers in the objects and arrows of a
  presented target.
* `FusionFieldTheory.CosliceTwo.exists_filler_objectIndex_levels`: **fillers in the objects of the
  two-level lax coslice.**
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HigherCat HomotopicalAlgebra TensorCat
open scoped SSet.modelCategoryQuillen
open CobordismLow.DualLink (IsComponentInclusion)
open FusionFieldTheory.Codiagonal (pairIndex decalage)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

universe u

variable {X Y Z : SSet.{u}}

/-- A map which lifts against boundaries to a space which fills them has a source which fills
them. -/
theorem exists_filler_of_liftsFrom {p : X ⟶ Y} {N : ℕ} (hp : LiftsFrom p N)
    (hY : ∀ n, N ≤ n → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ Y, ∃ s, ∂Δ[n].ι ≫ s = F) (n : ℕ) (hn : N ≤ n)
    (F : (∂Δ[n] : SSet.{u}) ⟶ X) : ∃ s, ∂Δ[n].ι ≫ s = F := by
  have := hp n hn
  obtain ⟨σ, hσ⟩ := hY n hn (F ≫ p)
  have sq : CommSq F (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p σ := ⟨hσ.symm⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- A homotopy fibre product fills boundaries that its factors fill and that, one dimension up,
its base fills. -/
theorem exists_filler_hoPullback [SSet.KanComplex X] [SSet.KanComplex Z] (f : X ⟶ Z) (g : Y ⟶ Z)
    {N : ℕ} (hX : ∀ n, N ≤ n → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ X, ∃ s, ∂Δ[n].ι ≫ s = F)
    (hY : ∀ n, N ≤ n → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ Y, ∃ s, ∂Δ[n].ι ≫ s = F)
    (hZ : ∀ n, N + 1 ≤ n → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ Z, ∃ s, ∂Δ[n].ι ≫ s = F) :
    ∀ n, N ≤ n → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ hoPullback f g, ∃ s, ∂Δ[n].ι ≫ s = F :=
  exists_filler_of_liftsFrom (LiftsFrom.of_isPullback
    (isPullback_hoPullback_map_snd_of_eq g f (𝟙 Z) (g' := g) (by simp))
    (liftsFrom_hoPullback_snd_of_fillers f hX hZ)) hY

/-- A product fills the boundaries that both factors fill. -/
theorem exists_filler_tensor {n : ℕ}
    (hX : ∀ F : (∂Δ[n] : SSet.{u}) ⟶ X, ∃ s, ∂Δ[n].ι ≫ s = F)
    (hY : ∀ F : (∂Δ[n] : SSet.{u}) ⟶ Y, ∃ s, ∂Δ[n].ι ≫ s = F)
    (F : (∂Δ[n] : SSet.{u}) ⟶ X ⊗ Y) : ∃ s, ∂Δ[n].ι ≫ s = F := by
  obtain ⟨a, ha⟩ := hX (F ≫ fst X Y)
  obtain ⟨b, hb⟩ := hY (F ≫ snd X Y)
  exact ⟨lift a b, CartesianMonoidalCategory.hom_ext _ _ (by simp [ha]) (by simp [hb])⟩

variable {k : Type} [Field k] [PerfectField k] {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)

/-- The objects of the target as those of its first direction. -/
def coreZeroSliceIso (X : NUpleSimplicialSpace.{0} 3) : X.core ≅ X.zeroSlice _⦋0⦌ :=
  X.mapIso (Iso.op
    (⟨toZero ((consFunctor 2).obj (⦋0⦌, zeroIndex 2)),
      fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i, by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _,
      hom_zeroIndex_ext _ _⟩ : (consFunctor 2).obj (⦋0⦌, zeroIndex 2) ≅ zeroIndex 3))

include P in
/-- **The ends of the arrows of a presented target.** The spaces of arrows in the first direction
fill the boundaries of dimension at least four. -/
theorem liftsFrom_endsMap :
    LiftsFrom (hoPullback.snd (Core.endsMap (A.obj (1 : ℕ)).zeroSlice) (𝟙 _)) 4 := by
  let V := (A.obj (1 : ℕ)).zeroSlice
  have hV : IsCompleteSegalSpace V := isCompleteSegalSpace_zeroSlice P.complete
  have := hV.1.1 0
  have := hV.1.1 1
  let e : (A.obj (1 : ℕ)).core ≅ V _⦋0⦌ := coreZeroSliceIso (A.obj (1 : ℕ))
  have := kanComplex_tensor (V _⦋0⦌) (V _⦋0⦌)
  let p := hoPullback.snd (Core.endsMap V) (𝟙 (V _⦋0⦌ ⊗ V _⦋0⦌))
  have : Fibration p := fibration_hoPullback_snd _ _
  refine fun j hj => ⟨fun {a σ} sq => ?_⟩
  let w := σ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hobj : ∀ x : (V _⦋0⦌) _⦋0⦌, ∃ C, SSet.π₀.mk ((A.obj (1 : ℕ)).objZero (P.obj C)) =
      SSet.π₀.mk x := by
    intro x
    obtain ⟨C, hC⟩ := P.obj_essSurj (e.inv.app (op ⦋0⦌) x)
    exact ⟨C, ((π₀_mk_objZero_eq_iff _ _ _).2
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 hC)).trans
        (congrArg SSet.π₀.mk (congrArg (fun φ => φ.app (op ⦋0⦌) x) e.inv_hom_id))⟩
  obtain ⟨C₁, h₁⟩ := hobj w.1
  obtain ⟨C₂, h₂⟩ := hobj w.2
  let x := (A.obj (1 : ℕ)).objZero (P.obj C₁)
  let y := (A.obj (1 : ℕ)).objZero (P.obj C₂)
  let c : (Δ[0] : SSet.{0}) ⟶ V _⦋0⦌ ⊗ V _⦋0⦌ := lift (SSet.const x) (SSet.const y)
  have hc : SSet.const (X := (Δ[0] : SSet.{0})) ((x, y) : (V _⦋0⦌ ⊗ V _⦋0⦌) _⦋0⦌) = c := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [c] <;> rfl
  obtain ⟨d, hd, hdp⟩ := Core.exists_boundary_lift a σ sq.w
    (b := ((x, y) : (V _⦋0⦌ ⊗ V _⦋0⦌) _⦋0⦌)) (π₀_mk_prod_eq h₁ h₂) fun a' ha' => by
    have sq' := isPullback_hoPullback_map_snd_of_eq c (Core.endsMap V) (𝟙 _) (g' := c) (by simp)
    obtain ⟨l, hl⟩ := (Core.isTruncatedSpace_oneHom_core P C₁ C₂).2 j hj
      (sq'.lift a' (SSet.stdSimplex.isTerminalObj₀.from _)
        (ha'.trans ((SSet.comp_const _ _).symm.trans (congrArg (_ ≫ ·) hc))))
    refine ⟨l ≫ hoPullback.map (f := Core.endsMap V) (g := c) (f' := Core.endsMap V)
      (g' := 𝟙 _) (𝟙 _) c (𝟙 _) (by simp) (by simp), ?_, ?_⟩
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans (sq'.lift_fst _ _ _))
    · exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (hoPullback.map_snd _ _ _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (_ ≫ ·) hc.symm).trans
          (SSet.comp_const _ _))))
  exact CommSq.HasLift.mk' { l := d, fac_left := hd, fac_right := hdp }

include P in
/-- The objects and the arrows in the first direction of a presented target fill the boundaries
of dimension at least five. -/
theorem exists_filler_zeroSlice (m : ℕ) (hm : m ≤ 1) (n : ℕ) (hn : 5 ≤ n)
    (F : (∂Δ[n] : SSet.{0}) ⟶ (A.obj (1 : ℕ)).zeroSlice _⦋m⦌) : ∃ s, ∂Δ[n].ι ≫ s = F := by
  let V := (A.obj (1 : ℕ)).zeroSlice
  have hV : IsCompleteSegalSpace V := isCompleteSegalSpace_zeroSlice P.complete
  have := hV.1.1 0
  have := hV.1.1 1
  let e : (A.obj (1 : ℕ)).core ≅ V _⦋0⦌ := coreZeroSliceIso (A.obj (1 : ℕ))
  have hc := Core.isTruncatedSpace_core P
  have := hc.1
  have h₀ : ∀ n, 5 ≤ n → ∀ F : (∂Δ[n] : SSet.{0}) ⟶ V _⦋0⦌, ∃ s, ∂Δ[n].ι ≫ s = F :=
    fun n hn => ((isWeakEquivalence_of_isIso e.hom).exists_comp_eq_iff _).1 (hc.2 n hn)
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · exact h₀ n hn F
  have := kanComplex_tensor (V _⦋0⦌) (V _⦋0⦌)
  have := kanComplex_hoPullback (Core.endsMap V) (𝟙 (V _⦋0⦌ ⊗ V _⦋0⦌))
  obtain ⟨s, hs⟩ := ((isWeakEquivalence_hoPullback_lift_id (Core.endsMap V)).exists_comp_eq_iff _).2
    (exists_filler_of_liftsFrom (fun j hj => liftsFrom_endsMap P j (by omega : 4 ≤ j))
      (fun j hj => exists_filler_tensor (h₀ j hj) (h₀ j hj)) n hn) F
  exact ⟨s, hs⟩

/-- A union of components fills the boundaries that the whole space fills. -/
theorem exists_filler_of_isComponentInclusion {X Y : SSet.{u}} {i : X ⟶ Y}
    (hi : IsComponentInclusion i) {n : ℕ} (hn : 2 ≤ n)
    (hY : ∀ F : (∂Δ[n] : SSet.{u}) ⟶ Y, ∃ s, ∂Δ[n].ι ≫ s = F)
    (F : (∂Δ[n] : SSet.{u}) ⟶ X) : ∃ s, ∂Δ[n].ι ≫ s = F := by
  obtain ⟨g, hg⟩ := hY (F ≫ i)
  obtain ⟨g', hg'⟩ := hi.exists_lift g fun v => by
    have hv : v ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      simp [SSet.boundary_obj_eq_univ 0 n (by omega)]
    exact ⟨_, (congrArg (fun f => f.app (op ⦋0⦌) ⟨v, hv⟩) hg).symm⟩
  have := hi.mono
  exact ⟨g', (cancel_mono i).1 (by rw [Category.assoc, hg', hg])⟩

variable {Z : Canon.GammaSpace.{0} 3}

include P in
/-- **Fillers in the objects of the two-level lax coslice.** Let the target be weakly equivalent
to a union of components of a presented one. Then the boundaries of dimension at least five fill
in the objects of the two-level lax coslice. -/
theorem exists_filler_objectIndex_levels (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) (hD : IsSymmetricMonoidalComplete D) {ι : D ⟶ A}
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K)) (Φ : D ⟶ Bridge.ofGammaSpace Z)
    (hΦ : ∀ m K, IsWeakEquivalence ((Φ.app m).app K)) :
    ∀ n, 5 ≤ n → ∀ F : (∂Δ[n] : SSet.{0}) ⟶
        (Functor.uncurry.obj (familyObj (levels Z))).obj (CobordismLow.objectIndex 2),
      ∃ s, ∂Δ[n].ι ≫ s = F := by
  intro n hn
  let C := firstTwo.obj Z
  have hC : IsSymmetricMonoidalComplete C :=
    CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation
      (Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ)
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  -- the objects and the arrows of the target
  have cells : ∀ m, m ≤ 1 → ∀ q : Fin 2 → SimplexCategory,
      (appendZeroFunctor 2 1).obj q = (consFunctor 2).obj (⦋m⦌, zeroIndex 2) →
      ∀ j, 5 ≤ j → ∀ F : (∂Δ[j] : SSet.{0}) ⟶ (C.obj (1 : ℕ)).obj (op q),
        ∃ s, ∂Δ[j].ι ≫ s = F := by
    intro m hm q hq j hj
    suffices h : ∀ K, K = (consFunctor 2).obj (⦋m⦌, zeroIndex 2) →
        ∀ F : (∂Δ[j] : SSet.{0}) ⟶ ((Bridge.ofGammaSpace Z).obj (1 : ℕ)).obj (op K),
          ∃ s, ∂Δ[j].ι ≫ s = F from h _ hq
    rintro K rfl
    have : SSet.KanComplex ((D.obj (1 : ℕ)).obj (op ((consFunctor 2).obj (⦋m⦌, zeroIndex 2)))) :=
      (hD.2 _).2.1 _
    have : SSet.KanComplex (((Bridge.ofGammaSpace Z).obj (1 : ℕ)).obj
        (op ((consFunctor 2).obj (⦋m⦌, zeroIndex 2)))) :=
      ((Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ).2 _).2.1 _
    exact ((hΦ _ _).exists_comp_eq_iff _).1 (exists_filler_of_isComponentInclusion (hι _ _)
      (by omega) (exists_filler_zeroSlice P m hm j hj))
  -- the undercategory at the unit
  let d : CobordismLow.Local.Index 2 := CobordismLow.Local.Index.mk 1 (pairIndex ⦋0⦌ ⦋0⦌)
  have hK := fun K ↦ Codiagonal.kanComplex_cellsAt hT K d
  have := hK Codiagonal.shiftLevels; have := hK (𝟭 _); have := hK Codiagonal.colLevels
  let E := (C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)
  have : SSet.KanComplex E := hT.kan ((0 : ℕ), op Codiagonal.pointIndex)
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have hE : ∀ j, 5 ≤ j → ∀ F : (∂Δ[j] : SSet.{0}) ⟶ E, ∃ s, ∂Δ[j].ι ≫ s = F := fun j _ ↦
    ((Codiagonal.isWeakEquivalence_unitCells hT).exists_comp_eq_iff _).2 fun _ ↦
      ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have : SSet.KanComplex
      (((Codiagonal.cellsAt C (𝟭 _)) ⊗ (Codiagonal.cellsAt C Codiagonal.colLevels)).obj d) :=
    kanComplex_tensor ((Codiagonal.cellsAt C (𝟭 _)).obj d)
      ((Codiagonal.cellsAt C Codiagonal.colLevels).obj d)
  have hpair : ∀ j, 5 ≤ j → ∀ F : (∂Δ[j] : SSet.{0}) ⟶
      ((decalage C).obj ((1 : ℕ) : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋0⦌)),
      ∃ s, ∂Δ[j].ι ≫ s = F :=
    exists_filler_hoPullback ((Codiagonal.decalageLeg C).app d) ((Codiagonal.unitLeg C).app d)
      (cells 1 le_rfl _ (funext fun i ↦ by fin_cases i <;> rfl))
      (fun j hj ↦ exists_filler_tensor
        (cells 0 zero_le_one _ (funext fun i ↦ by fin_cases i <;> rfl) j hj) (hE j hj))
      (fun j hj ↦ exists_filler_tensor
        (cells 0 zero_le_one _ (funext fun i ↦ by fin_cases i <;> rfl) j (by omega))
        (cells 0 zero_le_one _ (funext fun i ↦ by fin_cases i <;> rfl) j (by omega)))
  -- the first row
  have hD' := Codiagonal.isTarget_decalage hT
  have : SSet.KanComplex (((decalage C).obj ((1 : ℕ) : SegalGamma)).obj
      (op (pairIndex ⦋0⦌ ⦋0⦌))) := hD'.kan (((1 : ℕ) : SegalGamma), op (pairIndex ⦋0⦌ ⦋0⦌))
  have := Codiagonal.kanComplex_level (r := 1) hD' (op (pairIndex ⦋0⦌ ⦋0⦌))
  have : SSet.KanComplex ((Codiagonal.total (decalage C) 1) _⦋0⦌) :=
    Codiagonal.kanComplex_obj hD' _
  have : SSet.KanComplex (((Codiagonal.obj (decalage C)).obj ((1 : ℕ) : SegalGamma)).obj
      (op (zeroIndex 1))) := Codiagonal.kanComplex_obj hD' _
  have hlevel := ((Codiagonal.isWeakEquivalence_toLevels (decalage C) 1
    (op (pairIndex ⦋0⦌ ⦋0⦌))).exists_comp_eq_iff _).1 (hpair n hn)
  have := Codiagonal.isIso_restrict_zero (decalage C) 1
  have hsource := ((isWeakEquivalence_of_isIso (Codiagonal.restrict (decalage C) 1 (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
    (Codiagonal.isBelow_point _ _))).exists_comp_eq_iff _).2 hlevel
  have : SSet.KanComplex (((familyObj (levels Z) ⋙ (Functor.whiskeringLeft _ _ _).obj
      Codiagonal.rowPlace.op).obj ((1 : ℕ) : SegalGamma)).obj (op (zeroIndex 1))) :=
    Codiagonal.kanComplex_obj (isTarget_levels hZ hZ' _) _
  have htarget := ((isWeakEquivalence_firstRow Z 1 (op (zeroIndex 1))).exists_comp_eq_iff _).1
    hsource
  have key : ∀ G : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2,
      (∀ F : (∂Δ[n] : SSet.{0}) ⟶ ((G ⋙ (Functor.whiskeringLeft _ _ _).obj
          Codiagonal.rowPlace.op).obj ((1 : ℕ) : SegalGamma)).obj (op (zeroIndex 1)),
        ∃ s, ∂Δ[n].ι ≫ s = F) →
      ∀ F : (∂Δ[n] : SSet.{0}) ⟶ (Functor.uncurry.obj G).obj (CobordismLow.objectIndex 2),
        ∃ s, ∂Δ[n].ι ≫ s = F := fun G hG ↦
    Eq.rec (motive := fun K _ ↦ ∀ F : (∂Δ[n] : SSet.{0}) ⟶ (G.obj ((1 : ℕ) : SegalGamma)).obj
      (op K), ∃ s, ∂Δ[n].ι ≫ s = F) hG
      (show Codiagonal.rowPlace.obj (zeroIndex 1) = zeroIndex 2 from
        funext fun i ↦ by fin_cases i <;> rfl)
  exact key (familyObj (levels Z)) htarget

end FusionFieldTheory.CosliceTwo
