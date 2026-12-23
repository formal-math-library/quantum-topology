import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Parts
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Special
import Canon.Lemmas.HigherCat.OneFoldSegal

/-!
# Completeness of the total simplicial space

The arrows of the total simplicial space of a cartesian target both of whose sides are invertible
form the fibre product of the invertible horizontal and vertical edges, weakly equivalent to the
objects when these two lines are complete.  These are exactly the invertible arrows, so the total
simplicial space is complete.

## Main results

* `FusionFieldTheory.Codiagonal.isCompleteSegalSpace_total`
* `FusionFieldTheory.Codiagonal.isCompleteNFoldSegal_obj`
* `FusionFieldTheory.Codiagonal.isSymmetricMonoidalComplete_obj`
-/

open CategoryTheory Limits Simplicial Opposite HigherCat HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (Index IsTarget model)

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {r : ℕ}

/-- The arrows with invertible sides. -/
def sidesInvertible (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) :
    ((total C r) _⦋1⦌).Subcomplex :=
  (invSpace (horizontal C r)).preimage (horEdge C r) ⊓
    (invSpace (vertical C r)).preimage (verEdge C r)

/-- A simplex of arrows has invertible sides exactly when its vertices have. -/
theorem mem_sidesInvertible_iff {l : SimplexCategoryᵒᵖ} (s : ((total C r) _⦋1⦌).obj l) :
    s ∈ (sidesInvertible C r).obj l ↔ ∀ i : Fin (l.unop.len + 1),
      IsInvertible (horizontal C r) ((horEdge C r).app (op ⦋0⦌)
          (((total C r) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ l.unop i).op s)) ∧
        IsInvertible (vertical C r) ((verEdge C r).app (op ⦋0⦌)
          (((total C r) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ l.unop i).op s)) := by
  have nh := fun i ↦ NatTrans.naturality_apply (horEdge C r)
    (SimplexCategory.const ⦋0⦌ l.unop i).op s
  have nv := fun i ↦ NatTrans.naturality_apply (verEdge C r)
    (SimplexCategory.const ⦋0⦌ l.unop i).op s
  exact ⟨fun h i ↦ ⟨(congrArg (IsInvertible (horizontal C r)) (nh i)).mpr (h.1 i),
    (congrArg (IsInvertible (vertical C r)) (nv i)).mpr (h.2 i)⟩,
    fun h ↦ ⟨fun i ↦ (congrArg (IsInvertible (horizontal C r)) (nh i)).mp (h i).1,
      fun i ↦ (congrArg (IsInvertible (vertical C r)) (nv i)).mp (h i).2⟩⟩

variable (hC : IsTarget C) (hcart : IsCartesian C)
  (hH : IsCompleteSegalSpace (horizontal C r)) (hV : IsCompleteSegalSpace (vertical C r))
  (hL : IsSegalSpace (total C r))

include hC hH hV in
/-- The degeneracy from the objects to the arrows with invertible sides is a weak equivalence. -/
theorem exists_isWeakEquivalence_sidesInvertible :
    ∃ φ : (total C r) _⦋0⦌ ⟶ (sidesInvertible C r : SSet.{0}),
      φ ≫ (sidesInvertible C r).ι = (total C r).σ 0 ∧ IsWeakEquivalence φ := by
  have hK := fun a b ↦ kanComplex_level (r := r) hC (op (pairIndex a b))
  have := hK ⦋0⦌ ⦋0⦌; have := hK ⦋0⦌ ⦋1⦌; have := hK ⦋1⦌ ⦋0⦌
  have := kanComplex_invSpace hH.1.1
  have := kanComplex_invSpace hV.1.1
  let f := (invSpace (horizontal C r)).ι ≫
    levMap C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)
  let g := (invSpace (vertical C r)).ι ≫
    levMap C r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  let pH : (sidesInvertible C r : SSet.{0}) ⟶ (invSpace (horizontal C r) : SSet.{0}) :=
    SSet.Subcomplex.lift ((sidesInvertible C r).ι ≫ horEdge C r) (by
      rintro l _ ⟨t, rfl⟩
      exact t.2.1)
  let pV : (sidesInvertible C r : SSet.{0}) ⟶ (invSpace (vertical C r) : SSet.{0}) :=
    SSet.Subcomplex.lift ((sidesInvertible C r).ι ≫ verEdge C r) (by
      rintro l _ ⟨t, rfl⟩
      exact t.2.2)
  have P := isPullback_edge C r
  have sq : IsPullback pH pV f g := by
    refine IsPullback.of_forall_isPullback_app fun l ↦ ?_
    have Pl := (Types.isPullback_iff _ _ _ _).1
      (P.map ((evaluation SimplexCategoryᵒᵖ (Type)).obj l))
    refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
    · ext s
      exact congrArg (fun h ↦ h.app l s.1) P.w
    · exact fun s s' hs ↦ Subtype.ext (Pl.2.1 _ _ ⟨congrArg Subtype.val hs.1,
        congrArg Subtype.val hs.2⟩)
    · intro x y hxy
      obtain ⟨s, hs, hs'⟩ := Pl.2.2 x.1 y.1 hxy
      have hs₁ : (horEdge C r).app l s = x.1 := hs
      have hs₂ : (verEdge C r).app l s = y.1 := hs'
      refine ⟨⟨s, ?_, ?_⟩, Subtype.ext hs₁, Subtype.ext hs₂⟩
      · change (horEdge C r).app l s ∈ (invSpace (horizontal C r)).obj l
        rw [hs₁]; exact x.2
      · change (verEdge C r).app l s ∈ (invSpace (vertical C r)).obj l
        rw [hs₂]; exact y.2
  have : Fibration (levMap C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)) :=
    fibration_levMap_vertex hC 1
  have := fibration_invSpace_ι_of_kanComplex hH.1.1
  have : Fibration f := by
    have h₁ := (fibration_iff (invSpace (horizontal C r)).ι).1 inferInstance
    have h₂ := (fibration_iff (levMap C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌))).1
      inferInstance
    exact (fibration_iff f).2 ((fibrations SSet).comp_mem _ _ h₁ h₂)
  have hpV : IsWeakEquivalence pV :=
    isWeakEquivalence_of_isPullback_fibration sq (isWeakEquivalence_horizontal_end hH 1)
  let v := pV ≫ (invSpace (vertical C r)).ι ≫
    levMap C r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
  have hv : IsWeakEquivalence v := hpV.comp (isWeakEquivalence_vertical_end hV 1)
  have hr : SSet.Subcomplex.range ((total C r).σ 0) ≤ sidesInvertible C r := by
    rintro l _ ⟨y, rfl⟩
    refine (mem_sidesInvertible_iff _).2 fun i ↦ ?_
    rw [← NatTrans.naturality_apply ((total C r).σ 0) (SimplexCategory.const ⦋0⦌ l.unop i).op y]
    exact ⟨isInvertible_horEdge_σ _, isInvertible_verEdge_σ _⟩
  refine ⟨SSet.Subcomplex.lift _ hr, SSet.Subcomplex.lift_ι _ _, hv.of_comp_right ?_⟩
  have e : SSet.Subcomplex.lift _ hr ≫ v =
      restrict C r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _) := by
    have e₁ : pV ≫ (invSpace (vertical C r)).ι = (sidesInvertible C r).ι ≫ verEdge C r :=
      SSet.Subcomplex.lift_ι _ _
    let m := levMap C r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    refine (congrArg (SSet.Subcomplex.lift _ hr ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ m) e₁).trans (Category.assoc _ _ _)))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ verEdge C r ≫ m) (SSet.Subcomplex.lift_ι _ hr)).trans ?_
    refine (congrArg ((total C r).σ 0 ≫ ·) (restrict_levMap _ _ _ _ _)).trans ?_
    refine (map_restrict _ _ _ _).trans ?_
    exact restrict_congr (Subsingleton.elim _ _) (Subsingleton.elim _ _) _
  rw [e]
  have := isIso_restrict_zero C r
  exact isWeakEquivalence_of_isIso _

include hC hcart hH hV hL in
/-- An arrow is invertible exactly when both its sides are. -/
theorem isInvertible_total_iff (e : ((total C r) _⦋1⦌) _⦋0⦌) :
    IsInvertible (total C r) e ↔
      IsInvertible (horizontal C r) ((horEdge C r).app (op ⦋0⦌) e) ∧
        IsInvertible (vertical C r) ((verEdge C r).app (op ⦋0⦌) e) := by
  refine ⟨fun he ↦ ⟨isInvertible_horEdge hC hcart hH hL he,
    isInvertible_verEdge hC hcart hV hL he⟩, fun he ↦ ?_⟩
  obtain ⟨φ, hφ, hw⟩ := exists_isWeakEquivalence_sidesInvertible hC hH hV
  have hmem : e ∈ (sidesInvertible C r).obj (op ⦋0⦌) := by
    refine (mem_sidesInvertible_iff _).2 fun i ↦ ?_
    have : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ := Subsingleton.elim _ _
    simpa [this] using he
  obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk ⟨e, hmem⟩)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  have := congrArg (SSet.mapπ₀ (sidesInvertible C r).ι) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, hφ] at this
  exact (isInvertible_congr_of_π₀_mk_eq hL.1 this).1 (isInvertible_degenerate _ x)

include hC hcart hH hV hL in
/-- The arrows with invertible sides are the invertible arrows. -/
theorem invSpace_total_eq : invSpace (total C r) = sidesInvertible C r := by
  refine Subfunctor.ext (funext fun l ↦ Set.ext fun s ↦ ?_)
  rw [mem_sidesInvertible_iff]
  exact forall_congr' fun i ↦ isInvertible_total_iff hC hcart hH hV hL _

include hC hcart hL in
/-- The total simplicial space of a cartesian target with complete horizontal and vertical lines
is a complete Segal space. -/
theorem isCompleteSegalSpace_total
    (hh : IsCompleteSegalSpace ((C.obj (r : SegalGamma)).slice 0 (zeroIndex 2)))
    (hv : IsCompleteSegalSpace ((C.obj (r : SegalGamma)).slice 1 (zeroIndex 2))) :
    IsCompleteSegalSpace (total C r) := by
  have hH := isCompleteSegalSpace_horizontal hC hh
  have hV := isCompleteSegalSpace_vertical hC hv
  obtain ⟨φ, hφ, hw⟩ := exists_isWeakEquivalence_sidesInvertible hC hH hV
  obtain ⟨ψ, hψ, hψw⟩ : ∃ ψ : (total C r) _⦋0⦌ ⟶ (invSpace (total C r) : SSet.{0}),
      ψ ≫ (invSpace (total C r)).ι = (total C r).σ 0 ∧ IsWeakEquivalence ψ := by
    rw [invSpace_total_eq hC hcart hH hV hL]
    exact ⟨φ, hφ, hw⟩
  exact IsCompleteSegalSpace.of_comp_ι hL hψ hψw

include hC hcart hL in
/-- The total simplicial space of a cartesian target with complete horizontal and vertical lines
is a complete one-fold Segal space. -/
theorem isCompleteNFoldSegal_obj
    (hh : IsCompleteSegalSpace ((C.obj (r : SegalGamma)).slice 0 (zeroIndex 2)))
    (hv : IsCompleteSegalSpace ((C.obj (r : SegalGamma)).slice 1 (zeroIndex 2))) :
    IsCompleteNFoldSegal ((obj C).obj (r : SegalGamma)) := by
  let e' : NUpleSimplicialSpace.ofSimplicial.obj (total C r) ≅ (obj C).obj (r : SegalGamma) :=
    Functor.isoWhiskerRight (NatIso.op lineIso) ((obj C).obj (r : SegalGamma))
  exact IsCompleteNFoldSegal.of_iso e'
    ((NUpleSimplicialSpace.isCompleteNFoldSegal_ofSimplicial_iff (total C r)).2
      (isCompleteSegalSpace_total hC hcart hL hh hv))

omit hL in
include hC hcart in
/-- The total simplicial space of a cartesian target is a Segal space. -/
theorem isSegalSpace_total : IsSegalSpace (total C r) := by
  have h : sliceFunctor (0 : Fin 1) (zeroIndex 1) = lineFunctor :=
    congrArg Functor.pi' (funext fun j ↦ if_pos (Subsingleton.elim j 0))
  have := isSegalSpace_slice_obj hC hcart r (zeroIndex 1)
  rwa [NUpleSimplicialSpace.slice, h] at this

omit hL in
include hC hcart in
/-- The total simplicial space of a cartesian target whose horizontal and vertical lines are
complete is a symmetric monoidal complete Segal space. -/
theorem isSymmetricMonoidalComplete_obj
    (hh : ∀ r : ℕ, IsCompleteSegalSpace ((C.obj (r : SegalGamma)).slice 0 (zeroIndex 2)))
    (hv : ∀ r : ℕ, IsCompleteSegalSpace ((C.obj (r : SegalGamma)).slice 1 (zeroIndex 2))) :
    IsSymmetricMonoidalComplete (obj C) :=
  ⟨isSymmetricMonoidal_obj hC hcart, fun r ↦
    isCompleteNFoldSegal_obj hC hcart (isSegalSpace_total hC hcart) (hh r) (hv r)⟩

end FusionFieldTheory.Codiagonal
