import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceEdges
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# The arrows out of a point are a left fibration

The arrows of a quasicategory out of a point are a left fibration over their ends, as a retract of
the slice under the point, and so is their full simplicial subset on a set of arrows closed under
composition with further arrows.

## Main results

* `InfinityCat.LeftLocalization.leftFibrations_sliceEnd`: the end is a left fibration.
* `InfinityCat.LeftLocalization.leftFibrations_fullSubcomplex_ι`: a full simplicial subset closed
  under edges is one.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

variable {S X : SSet.{u}}

/-- The cylinder on the slice, in the shape of a family of cocones under a point. -/
def toCylinder (Z : SSet.{u}) : (Δ[0] ⊗ Z) ⊗ Δ[1] ⟶ Δ[1] ⊗ Z :=
  ((snd Δ[0] Z) ▷ Δ[1]) ≫ (β_ Z Δ[1]).hom

/-- A family of cocones under a point, in the shape of the cylinder on the slice. -/
def ofCylinder (Z : SSet.{u}) : Δ[1] ⊗ Z ⟶ (Δ[0] ⊗ Z) ⊗ Δ[1] :=
  lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (snd _ _)) (fst _ _)

/-- The two shapes of the cylinder agree. -/
theorem ofCylinder_toCylinder (Z : SSet.{u}) : ofCylinder Z ≫ toCylinder Z = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [toCylinder, ofCylinder]

/-- The two ends of the cylinder agree. -/
theorem ι_toCylinder (Z : SSet.{u}) :
    SSet.ι₀ ≫ toCylinder Z = snd _ _ ≫ endIncl 0 Z ∧
      SSet.ι₁ ≫ toCylinder Z = snd _ _ ≫ endIncl 1 Z :=
  ⟨CartesianMonoidalCategory.hom_ext _ _ (by simp [endIncl, toCylinder]) (by simp [endIncl, toCylinder]),
    CartesianMonoidalCategory.hom_ext _ _ (by simp [endIncl, toCylinder]) (by simp [endIncl, toCylinder])⟩

/-- The ends of the cylinder, in the other direction. -/
theorem endIncl_ofCylinder (Z : SSet.{u}) :
    endIncl 0 Z ≫ ofCylinder Z =
        lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ SSet.ι₀ ∧
      endIncl 1 Z ≫ ofCylinder Z =
        lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ SSet.ι₁ := by
  constructor
  all_goals
    refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) ?_ <;>
      simp [endIncl, ofCylinder, SSet.comp_const]

/-- Passing to a family along a map commutes with the change of shape. -/
theorem whiskerLeft_ofCylinder {Z Z' : SSet.{u}} (t : Z ⟶ Z') :
    (Δ[1] ◁ t) ≫ ofCylinder Z' = ofCylinder Z ≫ ((Δ[0] ◁ t) ▷ Δ[1]) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) ?_ <;> simp [ofCylinder]

/-- **The arrows out of a point of a quasicategory are a left fibration over their ends.** -/
theorem leftFibrations_sliceEnd [SSet.Quasicategory S] (s : S _⦋0⦌) :
    SSet.leftFibrations (sliceEnd s) := by
  let p : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  let t : slice s ⟶ altSlice p := altSlice.lift (toCylinder _ ≫ sliceEval s) (sliceEnd s)
    (by rw [reassoc_of% (ι_toCylinder (slice s)).1, endIncl_zero_sliceEval, SSet.comp_const,
      SSet.comp_const])
    (by rw [reassoc_of% (ι_toCylinder (slice s)).2, endIncl_one_sliceEval])
  obtain ⟨G, v, h₀, h₁, hid⟩ := altSlice.exists_lift_eq (𝟙 (altSlice p))
  have hv : v = altSlice.forget p := by
    rw [← altSlice.lift_forget' G v h₀ h₁, hid, Category.id_comp]
  have hend : ∀ {Z : SSet.{u}} (H : Δ[1] ⊗ Z ⟶ S) (i : Fin 2),
      MonoidalClosed.curry H ≫ SSet.evalAt S (SSet.stdSimplex.obj₀Equiv.symm i) =
        endIncl i Z ≫ H := fun {Z} H i ↦ by
    dsimp only [SSet.evalAt, endIncl]
    rw [comp_lift_assoc, SSet.comp_const, Category.comp_id]
    conv_rhs => rw [← MonoidalClosed.uncurry_curry H]
    rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
  let f : altSlice p ⟶ slice s := pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
    (MonoidalClosed.curry (ofCylinder _ ≫ G)) (by
      refine Eq.trans ?_ (hend (ofCylinder _ ≫ G) 0).symm
      rw [reassoc_of% (endIncl_ofCylinder (altSlice p)).1, h₀, lift_fst_assoc])
  have hf : f ≫ sliceEnd s = altSlice.forget p := by
    refine (pullback.lift_snd_assoc _ _ _ _).trans ((hend (ofCylinder _ ≫ G) 1).trans ?_)
    rw [reassoc_of% (endIncl_ofCylinder (altSlice p)).2, h₁,
      lift_snd_assoc, Category.id_comp, hv]
  have htf : t ≫ f = 𝟙 _ := by
    have e := congrArg (t ≫ ·) hid
    simp only [t, altSlice.comp_lift, Category.comp_id] at e
    obtain ⟨eG, -⟩ := altSlice.eq_of_lift_eq e
    refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← MonoidalClosed.curry_natural_left,
      reassoc_of% (whiskerLeft_ofCylinder t), eG, reassoc_of% (ofCylinder_toCylinder (slice s)),
      sliceEval, MonoidalClosed.curry_uncurry]
  refine MorphismProperty.of_retract (P := SSet.leftHornInclusions.{u}.rlp)
    (f := sliceEnd s) (g := altSlice.forget p) ?_ (altSlice.leftFibrations_forget p)
  exact { i := Arrow.homMk t (𝟙 _) (by simp [t, altSlice.lift_forget'])
          r := Arrow.homMk f (𝟙 _) (by simp [hf])
          retract := by ext <;> simp [htf] }

/-- The full simplicial subset on a set of vertices closed under edges is a left fibration. -/
theorem leftFibrations_fullSubcomplex_ι (P : Set (X _⦋0⦌))
    (h : ∀ {a b : X _⦋0⦌}, SSet.Edge a b → a ∈ P → b ∈ P) :
    SSet.leftFibrations (fullSubcomplex X P).ι := by
  intro _ _ _ ⟨k, hk⟩
  rename_i n
  refine ⟨fun {σ τ} sq ↦ ?_⟩
  have hrange : SSet.Subcomplex.range τ ≤ fullSubcomplex X P := by
    refine range_le_fullSubcomplex _ fun y ↦ ?_
    let j : Fin (n + 2) := SSet.stdSimplex.obj₀Equiv y
    let z : (Δ[n + 1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.mkHom (n := 1) (m := n + 1)
        ⟨![0, j], Fin.monotone_iff_le_succ.2 fun i ↦ by fin_cases i; exact Fin.zero_le _⟩)
    let w : (Δ[n + 1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
    have h₁ : (Δ[n + 1] : SSet.{u}).δ 1 z = w :=
      SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl
    have h₀ : (Δ[n + 1] : SSet.{u}).δ 0 z = y :=
      SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl
    refine h ((SSet.Edge.mk z h₁ h₀).map τ) ?_
    have hw : w ∈ (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      simp only [SSet.horn, Set.mem_ofPred_eq]
      intro e
      have hlast := (e ▸ Set.mem_univ (Fin.last (n + 1)) :
        Fin.last (n + 1) ∈ Set.range (SSet.stdSimplex.asOrderHom w) ∪ {k})
      rcases hlast with ⟨i, hi⟩ | hi
      · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        exact Fin.last_pos.ne hi
      · exact hk.ne hi.symm
    exact Set.mem_of_eq_of_mem
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) ⟨w, hw⟩).symm
      ((vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨w, hw⟩).2)
  refine ⟨⟨⟨SSet.Subcomplex.lift τ hrange, ?_, SSet.Subcomplex.lift_ι _ _⟩⟩⟩
  rw [← cancel_mono (fullSubcomplex X P).ι, Category.assoc, SSet.Subcomplex.lift_ι, sq.w]

end InfinityCat.LeftLocalization
