import Canon.AlgebraicTopology.Quasicategory.Calculus.Excisive
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.NonzeroSpectrum
import Canon.Lemmas.FoundationalLemmas.SpectrificationBelow.PointedSpacesExample
import Canon.Lemmas.InfinityCat.EdgeColimit
import Canon.Lemmas.Quasicategory.SpectrumModels
import Canon.Lemmas.Quasicategory.StaircaseGrid

/-!
# A nonzero spectrum whose infinite loop space is a point

A sequence of spaces, each the loop space of the next one, is the sequence of terms of a spectrum.
So the Eilenberg–MacLane spectrum of a group with two elements can be delayed by one place: its
term `0` is then a point and its term `1` has two components.  On the grid it is a spectrum object
that is not final although its value under `Ω^∞` is.

## Main results

* `AdditionalLemmas.exists_spectrum_of_loopSquares`.
* `AdditionalLemmas.exists_spectrumObject_not_final`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet InfinityCat
  InfinityCat.EilenbergMacLaneSquares HomotopicalAlgebra SSet.modelCategoryQuillen

open InfinityFoundations (spectra staircase staircaseSquare staircaseVertex)

noncomputable section

namespace AdditionalLemmas

section Fibration

variable (A : Type u) [AddCommGroup A]

/-- The cochains of all degrees beside the zero cocycle of degree `0`. -/
def besideZero : SSet.cofreeCochains.allDegrees A ⟶
    cocycleSpace A 0 ⊗ SSet.cofreeCochains.allDegrees A :=
  CartesianMonoidalCategory.lift (cocycleSpace.lift 0 coboundary_zero) (𝟙 _)

/-- The inclusion beside the zero cocycle is a Kan fibration: the cocycles of degree `0` are a
discrete space. -/
theorem fibration_besideZero : Fibration (besideZero A) := by
  refine (fibration_iff _).2 fun X Y j hj => ?_
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨m, ⟨k⟩⟩ := hj
  refine ⟨fun {f g} sq => ⟨⟨⟨g ≫ CartesianMonoidalCategory.snd _ _, ?_, ?_⟩⟩⟩⟩
  · rw [← reassoc_of% sq.w, besideZero, CartesianMonoidalCategory.lift_snd, Category.comp_id]
  · refine CartesianMonoidalCategory.hom_ext _ _ (cocycleSpace.hom_ext ?_) ?_
    · have hk : (stdSimplex.obj₀Equiv.symm k : (Δ[m + 1] : SSet.{u}) _⦋0⦌) ∈
          (Λ[m + 1, k]).obj _ := by
        rw [mem_horn_iff, ne_eq, Set.eq_univ_iff_forall, not_forall]
        obtain ⟨l, hl⟩ := exists_ne k
        refine ⟨l, ?_⟩
        rintro (⟨i, hi⟩ | h)
        · exact hl hi.symm
        · exact hl h
      have hg := cocycleSpace.coboundary_pullCochain_gen (A := A)
        (g ≫ CartesianMonoidalCategory.fst _ _)
      have hx : pullCochain (g ≫ CartesianMonoidalCategory.fst _ _) cocycleSpace.gen
          (stdSimplex.obj₀Equiv.symm k) = (0 : A) := by
        have h := congrArg (fun φ : (Λ[m + 1, k] : SSet.{u}) ⟶ _ =>
          pullCochain (φ ≫ CartesianMonoidalCategory.fst _ _) cocycleSpace.gen ⟨_, hk⟩) sq.w
        rw [besideZero, Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
          pullCochain_comp, cocycleSpace.pullCochain_lift] at h
        exact h.symm
      funext y
      rw [cocycle_zero_apply_eq _ hg y (stdSimplex.obj₀Equiv.symm k), hx, besideZero,
        Category.assoc, CartesianMonoidalCategory.lift_fst, pullCochain_comp,
        cocycleSpace.pullCochain_lift]
      rfl
    · rw [Category.assoc, besideZero, CartesianMonoidalCategory.lift_snd, Category.comp_id]

/-- **The loop square of the discrete space on `A`**: the loop space of a discrete space is a
point. -/
theorem exists_loopSquare_zero :
    ∃ s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{u},
      IsPullbackSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) ∧
        IsHomTerminal _ (s.app _ (unitSquareVertex 1 0)) ∧
        IsHomTerminal _ (s.app _ (unitSquareVertex 0 1)) ∧
        s.app _ (unitSquareVertex 0 0) = CoherentNerve.vertexOf (total A) ∧
        s.app _ (unitSquareVertex 1 1) = CoherentNerve.vertexOf (stage A 0) := by
  let p : total A ⟶ stage A 0 := ObjectProperty.homMk (besideZero A)
  have : Fibration p.hom := fibration_besideZero A
  have hp : besideZero A ≫ CartesianMonoidalCategory.snd _ _ = 𝟙 _ :=
    CartesianMonoidalCategory.lift_snd _ _
  have : Mono p.hom := (SplitMono.mk _ hp).mono
  obtain ⟨s, hs, h₀₀, h₁₀, h₀₁, h₁₁⟩ := exists_isPullbackSquare_spaces p p (X := total A) (𝟙 _)
    (𝟙 _) (IsKernelPair.id_of_mono p.hom)
  exact ⟨s, hs, h₁₀.symm ▸ isHomTerminal_total A, h₀₁.symm ▸ isHomTerminal_total A, h₀₀, h₁₁⟩

end Fibration

/-- **A sequence of spaces, each the loop space of the next one, is the sequence of terms of a
spectrum.** -/
theorem exists_spectrum_of_loopSquares (v : ℕ → infinityCategoryOfSpaces.{u} _⦋0⦌)
    (e : Edge (X := infinityCategoryOfSpaces.{u}) kanComplexNerve.point.{u} (v 0))
    (h : ∀ n, ∃ s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{u},
      IsPullbackSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) ∧
        IsHomTerminal _ (s.app _ (unitSquareVertex 1 0)) ∧
        IsHomTerminal _ (s.app _ (unitSquareVertex 0 1)) ∧
        s.app _ (unitSquareVertex 0 0) = v n ∧ s.app _ (unitSquareVertex 1 1) = v (n + 1)) :
    ∃ E : spectra.{u} _⦋0⦌, ∀ n, (pointedObjectCategory.forget infinityCategoryOfSpaces.{u}).app _
      ((evalAt _ (staircaseVertex n)).app _ E.1) = v n := by
  let P : SSet.{u + 1} := pointedObjectCategory infinityCategoryOfSpaces.{u}
  let π : P ⟶ infinityCategoryOfSpaces.{u} := pointedObjectCategory.forget _
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory P := fullSubcomplex_isQuasicategory _
  let x₀ : P _⦋0⦌ := ⟨diagramVertex (yonedaEquiv.symm e.edge),
    (InfinityCat.mem_pointedObjectCategory_iff _).2 ((congrArg (IsHomTerminal _)
      ((congrArg (fun φ : Δ[1] ⟶ infinityCategoryOfSpaces.{u} ↦
        φ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) (homOfVertex_diagramVertex_eq _)).trans
          ((yonedaEquiv_symm_app_vertex_zero _).trans e.src_eq))).mpr isHomTerminal_pt)⟩
  have hx₀ : π.app _ x₀ = v 0 :=
    (evalAt_app_diagramVertex _ _).trans ((yonedaEquiv_symm_app_vertex_one _).trans e.tgt_eq)
  have step : ∀ n (x : {x : P _⦋0⦌ // π.app _ x = v n}),
      ∃ s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ P,
        (IsZeroVertex P (s.app _ (unitSquareVertex 0 1)) ∧
          IsZeroVertex P (s.app _ (unitSquareVertex 1 0)) ∧
          IsPullbackSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s)) ∧
        s.app _ (unitSquareVertex 0 0) = x.1 ∧
          π.app _ (s.app _ (unitSquareVertex 1 1)) = v (n + 1) := by
    intro n x
    obtain ⟨s, hs, h₁₀, h₀₁, h₀₀, h₁₁⟩ := h n
    obtain ⟨s', hs', hz₁₀, hz₀₁, h', h''⟩ :=
      exists_pointedSquare_of_isPullbackSquare s hs h₁₀ h₀₁ x.1 (x.2.trans h₀₀.symm)
    exact ⟨s', ⟨hz₀₁, hz₁₀, hs'⟩, h', h''.trans h₁₁⟩
  choose sq hl h₀ h₁ using step
  let x : (n : ℕ) → {x : P _⦋0⦌ // π.app _ x = v n} := Nat.rec ⟨x₀, hx₀⟩ fun n x ↦ ⟨_, h₁ n x⟩
  obtain ⟨G, hG⟩ := InfinityFoundations.staircase.exists_desc (T := Δ[0])
    (fun n => CartesianMonoidalCategory.fst _ _ ≫ sq n (x n)) (fun n => by
      rw [CartesianMonoidalCategory.whiskerRight_fst_assoc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, SSet.const_comp, SSet.const_comp]
      exact congrArg (_ ≫ SSet.const ·) (h₀ (n + 1) (x (n + 1))).symm)
  let J : (staircase.{u + 1} : SSet.{u + 1}) ⟶ staircase.{u + 1} ⊗ Δ[0] :=
    CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have hJ : ∀ n, staircaseSquare n ≫ J ≫ G = sq n (x n) := fun n => by
    have e : staircaseSquare n ≫ J = CartesianMonoidalCategory.lift (𝟙 _)
        (stdSimplex.isTerminalObj₀.from _) ≫ staircaseSquare n ▷ Δ[0] := by
      rw [CartesianMonoidalCategory.lift_whiskerRight]
      exact (CartesianMonoidalCategory.comp_lift _ _ _).trans (by
        rw [Category.comp_id, Category.id_comp, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) _])
    rw [reassoc_of% e, hG, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  refine ⟨⟨diagramVertex (J ≫ G), (InfinityFoundations.spectra.objects.mem_iff _).2 fun n => by
    rw [homOfVertex_diagramVertex_eq, hJ]
    exact hl n (x n)⟩, fun n => (congrArg (π.app _) ?_).trans (x n).2⟩
  refine (evalAt_app_diagramVertex _ _).trans ?_
  have hv : (staircaseSquare.{u + 1} n).app _ (unitSquareVertex 0 0) = staircaseVertex n :=
    Subtype.ext (ComposableArrows.ext₀ rfl)
  rw [← hv]
  exact (congrArg (fun φ => φ.app _ (unitSquareVertex 0 0)) (hJ n)).trans (h₀ n (x n))

/-- A functor that takes one final object to a final object takes every one to a final object. -/
theorem isHomTerminal_app {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (F : X ⟶ Y)
    {x x' : X _⦋0⦌} (hx : IsHomTerminal X x) (hx' : IsHomTerminal X x')
    (h : IsHomTerminal Y (F.app _ x)) : IsHomTerminal Y (F.app _ x') := by
  rw [← isStronglyFinal_iff_isHomTerminal] at hx hx' h ⊢
  obtain ⟨e⟩ := hx'.nonempty_edge x
  exact isStronglyFinal_of_isInvertibleEdge h ((hx.isInvertibleEdge hx' e).map F)

/-- An object with a property is its own reflection among the objects with the property. -/
theorem exists_isReflection_self {X : SSet.{u}} [Quasicategory X] (S : X _⦋0⦌ → Prop) {x : X _⦋0⦌}
    (hx : S x) : ∃ c : (coconeSpace (yonedaEquiv.symm x)) _⦋0⦌, coconeApex c = x ∧
      IsReflection S c := by
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := yonedaEquiv.symm x)
    (SSet.const x : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X) x (by
      rw [SSet.comp_const]
      exact yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]))
    (SSet.comp_const _ _)
  have h : SSet.IsColimitCocone c :=
    IsColimitCocone.sset (by rw [hc, ha]; exact isColimitCocone_const_stdSimplex_zero x)
  exact ⟨c, ha, (vertex_mem_fullSubcomplex_iff_pred _ _).2 (by rw [ha]; exact hx),
    (isFullInclusion_fullSubcomplex _).isHomInitial_of_app h⟩

section Grid

variable {C : SSet.{u}} [Quasicategory C]

/-- The square that is constant at a final object is cartesian. -/
theorem isCartesianCube_const {t : C _⦋0⦌} (ht : IsHomTerminal C t) :
    IsCartesianCube (SSet.const t : cube.{u} 2 ⟶ C) := by
  rw [isCartesianCube_iff_isPullbackSquare, SSet.comp_const]
  exact isPullbackSquare_map_of_isHomTerminal _ fun i j => by
    rw [SSet.const_app_vertex]
    exact ht

/-- The diagram on the grid that is constant at a final object is a spectrum object. -/
theorem const_mem_spectrumObjects {t : C _⦋0⦌} (ht : IsHomTerminal C t) :
    diagramVertex (SSet.const t : nerve (ULift.{u} (ℤ × ℤ)) ⟶ C) ∈
      (spectrumObjects C).obj (op ⦋0⦌) := by
  refine (vertex_mem_fullSubcomplex_iff_pred _ _).2 ?_
  rw [homOfVertex_diagramVertex_eq]
  have hv : ∀ k : (nerve (ULift.{u} (ℤ × ℤ))) _⦋0⦌, IsHomTerminal C ((SSet.const t).app _ k) :=
    fun k => by rw [SSet.const_app_vertex]; exact ht
  refine ⟨fun i j _ => hv _, fun i => ?_⟩
  rw [SSet.comp_const]
  exact isCartesianCube_const ht

/-- The values of a final spectrum object are final. -/
theorem isHomTerminal_value {t : C _⦋0⦌} (ht : IsHomTerminal C t)
    {E : (spectrumObjects C : SSet.{u}) _⦋0⦌}
    (hE : IsHomTerminal (spectrumObjects C : SSet.{u}) E) (p : (nerve (ULift.{u} (ℤ × ℤ))) _⦋0⦌) :
    IsHomTerminal C ((homOfVertex E.1).app _ p) := by
  have : Quasicategory (spectrumObjects C : SSet.{u}) := fullSubcomplex_isQuasicategory _
  let T : (spectrumObjects C : SSet.{u}) _⦋0⦌ := ⟨_, const_mem_spectrumObjects ht⟩
  have hT : IsHomTerminal (spectrumObjects C : SSet.{u}) T :=
    (isFullInclusion_fullSubcomplex _).isHomTerminal_of_app (isHomTerminal_of_evalAt fun k => by
      refine (congrArg (IsHomTerminal C) ?_).mpr ht
      exact (evalAt_app_diagramVertex _ _).trans (SSet.const_app_vertex _ _))
  rw [← evalAt_app_eq_homOfVertex_app]
  refine isHomTerminal_app ((spectrumObjects C).ι ≫ evalAt C p) hT hE ?_
  change IsHomTerminal C ((evalAt C p).app _ (diagramVertex (SSet.const t)))
  rw [evalAt_app_diagramVertex, SSet.const_app_vertex]
  exact ht

end Grid

/-- A pointed object is final when the object beneath it is. -/
theorem isHomTerminal_of_forget {C : SSet.{u}} [Quasicategory C]
    {x : (pointedObjectCategory C : SSet.{u}) _⦋0⦌}
    (hx : IsHomTerminal C ((pointedObjectCategory.forget C).app _ x)) :
    IsHomTerminal (pointedObjectCategory C : SSet.{u}) x := by
  refine (isFullInclusion_fullSubcomplex _).isHomTerminal_of_app
    (isHomTerminal_of_evalAt fun k => ?_)
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  fin_cases i
  · exact isHomTerminal_evalAt_zero x
  · exact hx

/-- **A nonzero spectrum whose infinite loop space is a point**: the Eilenberg–MacLane spectrum of a
group with two elements, delayed by one place. -/
theorem exists_spectrumObject_not_final :
    ∃ E : (spectrumObjects infinityCategoryOfPointedSpaces.{u} : SSet.{u + 1}) _⦋0⦌,
      IsHomTerminal infinityCategoryOfPointedSpaces.{u} ((omegaInfty _).app _ E) ∧
        ¬ IsHomTerminal (spectrumObjects infinityCategoryOfPointedSpaces.{u} : SSet.{u + 1}) E := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory infinityCategoryOfPointedSpaces.{u} := fullSubcomplex_isQuasicategory _
  have ht : IsHomTerminal infinityCategoryOfSpaces.{u} kanComplexNerve.point.{u} := isHomTerminal_pt
  let A := ULift.{u} (ZMod 2)
  let v : ℕ → infinityCategoryOfSpaces.{u} _⦋0⦌ := fun n => Nat.casesOn n
    (CoherentNerve.vertexOf (total A)) fun n => CoherentNerve.vertexOf (stage A n)
  obtain ⟨e⟩ := ((isStronglyFinal_iff_isHomTerminal _).2 (isHomTerminal_total A)).nonempty_edge
    kanComplexNerve.point.{u}
  obtain ⟨E₀, hE₀⟩ := exists_spectrum_of_loopSquares v e fun n => by
    cases n with
    | zero => exact exists_loopSquare_zero A
    | succ n => exact exists_loopSquare A n
  obtain ⟨Z, hZ, hΩ⟩ := InfinityFoundations.exists_stabilization_extension
    FoundationalLemmas.SpectrificationBelow.hasFiniteColimits_op_pointedSpaces.{u}
    (isZeroVertex_constPointedObject ht) E₀
  let E : (spectrumObjects infinityCategoryOfPointedSpaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    ⟨Z.1, by rw [spectrumObjects_eq_stabilization]; exact Z.2⟩
  refine ⟨E, ?_, fun hE => ?_⟩
  · refine isHomTerminal_of_forget ?_
    have h : (omegaInfty infinityCategoryOfPointedSpaces.{u}).app _ E =
        (evalAt _ (staircaseVertex 0)).app _ E₀.1 := hΩ
    rw [h, hE₀ 0]
    exact isHomTerminal_total A
  · have h := isHomTerminal_value (isZeroVertex_constPointedObject ht).2 hE
      ((FoundationalLemmas.Spectrification.squareMap 0).app _ (unitSquareVertex 1 1))
    have h₁ : (homOfVertex Z.1).app _
        ((FoundationalLemmas.Spectrification.squareMap 0).app _ (unitSquareVertex 1 1)) =
          (evalAt _ (staircaseVertex 1)).app _ E₀.1 := by
      refine (congrArg (fun φ => φ.app (op ⦋0⦌) (unitSquareVertex 1 1)) (hZ 0)).trans ?_
      rw [evalAt_app_eq_homOfVertex_app]
      exact congrArg ((homOfVertex E₀.1).app _) (Subtype.ext (ComposableArrows.ext₀ rfl))
    refine not_isHomTerminal_stage_zero.{u} ?_
    rw [show CoherentNerve.vertexOf (stage A 0) = v 1 from rfl, ← hE₀ 1, ← h₁]
    exact isHomTerminal_app (pointedObjectCategory.forget infinityCategoryOfSpaces.{u})
      (isZeroVertex_constPointedObject ht).2 h (by
        refine (congrArg (IsHomTerminal _) ?_).mpr ht
        exact (evalAt_app_diagramVertex
          (SSet.const kanComplexNerve.point.{u} : Δ[1] ⟶ infinityCategoryOfSpaces.{u})
          (SSet.stdSimplex.obj₀Equiv.symm 1)).trans (SSet.const_app_vertex _ _))

end AdditionalLemmas
