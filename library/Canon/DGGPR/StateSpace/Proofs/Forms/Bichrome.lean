import Canon.DGGPR.StateSpace.Proofs.Closed.Values
import Canon.DGGPR.StateSpace.Proofs.Forms.Family
import Canon.DGGPR.StateSpace.Proofs.Forms.Union
import Canon.DGGPR.StateSpace.Proofs.Bichrome.Values
import Canon.Lemmas.DGGPR.Bichrome.BlueOperations
import Canon.Lemmas.DGGPR.Bichrome.Map

/-!
# The forms of bichrome cofillings

The pairings of blue fillings with bichrome cofillings are a family of forms.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory Set DGGPR.Spanning DGGPR.Universal DGGPR.StateSpace Canon
  FieldTheoryResults.DGGPR Canon.SpinTQFT

universe v

noncomputable section

namespace DGGPR

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D dm : k}
  {L : CobordismLaws C}

variable (θ hF Λ t D dm) in
/-- A function on closed bichrome cobordisms with the values of the renormalised invariant. -/
structure IsBichromeExtension
    (Z : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k) : Prop where
  /-- The values of admissible cobordisms. -/
  closed X (hX : X.IsAdmissible) z :
    IsClosedValue k θ hF Λ t D (D / dm) X z ↔ z = Z X
  /-- Diffeomorphic cobordisms have the same value. -/
  congr X X' (h : X.toDecorated.IsDiffeomorphic X'.toDecorated) : Z X = Z X'
  /-- The values of composites are products. -/
  mul M N X (h : M.toDecorated.IsGluing N.toDecorated X.toDecorated) : Z X = Z M * Z N

/-- The pairings of the fillings with the bichrome cofillings, for the values `Z` of closed bichrome
cobordisms. -/
def bichromeForms (Z : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k) (S : Cob L) : Set ((𝟙_ (Cob L) ⟶ S) → k) :=
  {l | ∃ M' : BichromeCobordism i S.surface DecoratedSurface.empty, M'.IsAdmissible ∧
    ∀ (N : DecoratedCobordism DecoratedSurface.empty S.surface) (hN : N.IsAdmissible)
      (X : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty),
      N.blue.IsGluing M'.toDecorated X.toDecorated →
        l (Cob.homMk (S := 𝟙_ (Cob L)) N hN) = Z X}

variable {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  {Z' : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

/-- The values of blue closed cobordisms. -/
theorem IsBichromeExtension.apply_ofBlue [Nontrivial C]
    (hZ' : IsBichromeExtension θ hF Λ t D dm Z') (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (hX : X.IsAdmissible) : Z' (.ofBlue i X) = Z X := by
  induction X using DecoratedCobordism.induction_on_components with
  | empty X h =>
    exact ((hZ'.closed _ (BichromeCobordism.isAdmissible_ofBlue_iff.2 hX) _).1
      (.empty _ h)).symm.trans ((isClosedValue_iff hZ hX).1 (.empty X h))
  | connected X h =>
    obtain ⟨T, hT, hex, hval⟩ := hZ.closed X hX h
    obtain ⟨e, he, -, hP⟩ := X.isAdmissible_iff.1 hX h.toNonempty.some
      (disjoint_right.2 fun _ ⟨p, _⟩ => isEmptyElim p)
    obtain ⟨z, ⟨dp, dm', ⟨-, -, -, -, -, -, hp, hm⟩, hD, hδ⟩, -⟩ :=
      hex e ((congrArg Prod.fst hT).ge he) hP
    obtain ⟨T', V, y, hT', hy, e'⟩ := (((hZ'.closed _
      (BichromeCobordism.isAdmissible_ofBlue_iff.2 hX) _).2 rfl).eq_or_exists (hδ ▸ div_ne_zero
        (fun h => mul_ne_zero hp hm (by rw [← hD, h]; simp)) hm)).2 h
    exact e'.trans (hval V y ((isRenormalizedValueAt_iff (hT'.trans
      (X.graph.figure_blue.trans (congrArg BordismFigure.blue hT.symm))) V y).1 hy)).symm
  | glue P Q X h hP hQ =>
    obtain ⟨j₁, j₂, h₁, h₂, -⟩ := h.exists_isPart
    rw [hZ.mul P Q X (h₁.isAdmissible hX) (h₂.isAdmissible hX) h, ← hP (h₁.isAdmissible hX),
      ← hQ (h₂.isAdmissible hX)]
    exact hZ'.mul _ _ _ h.blue

omit [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] in
/-- Forms are stable under composition. -/
theorem comp_mem_bichromeForms {R S : Cob L} (f : R ⟶ S) (l : (𝟙_ (Cob L) ⟶ S) → k)
    (hl : l ∈ bichromeForms Z' S) : (fun x => l (x ≫ f)) ∈ bichromeForms Z' R := by
  obtain ⟨M', hM', hl⟩ := hl
  obtain ⟨E, hE, rfl⟩ := Cob.exists_homMk f
  obtain ⟨EM', h⟩ := (BichromeCobordism.ofBlue i E).exists_isGluing M'
  refine ⟨EM', (BichromeCobordism.isAdmissible_ofBlue_iff.2 hE).of_isGluing hM' h,
    fun N hN X hX => ?_⟩
  obtain ⟨NE, hNE⟩ := N.exists_isGluing E
  have hNEa := hNE.isAdmissible hN hE
  exact (congrArg l (Cob.homMk_comp (S := 𝟙_ (Cob L)) hN hE hNEa hNE)).trans
    (hl NE hNEa X (hNE.blue.assoc_symm h hX))

/-- The values of the composites with a blue cofilling are a form. -/
theorem value_mem_bichromeForms [Nontrivial C] (hZ' : IsBichromeExtension θ hF Λ t D dm Z')
    (hZ : IsInvariantExtension θ hF Λ t D dm Z) {S : Cob L} (y : S ⟶ 𝟙_ (Cob L)) :
    (fun x => value hZ.congr (x ≫ y)) ∈ bichromeForms Z' S := by
  obtain ⟨Y, hY, rfl⟩ := Cob.exists_homMk y
  refine ⟨.ofBlue i Y, BichromeCobordism.isAdmissible_ofBlue_iff.2 hY,
    fun N hN X hX => ?_⟩
  obtain ⟨NY, hNY⟩ := N.exists_isGluing Y
  have hNYa := hNY.isAdmissible hN hY
  refine (congrArg (value hZ.congr)
    (Cob.homMk_comp (S := 𝟙_ (Cob L)) (U := 𝟙_ (Cob L)) hN hY hNYa hNY)).trans ?_
  exact (hZ'.apply_ofBlue hZ hNYa).symm.trans (hZ'.congr _ _ (hNY.blue.isDiffeomorphic hX))

/-- Every bichrome cofilling has a form. -/
theorem exists_bichromeForm (hZ' : IsBichromeExtension θ hF Λ t D dm Z') {S : Cob L}
    (U : BichromeCobordism i S.surface DecoratedSurface.empty) :
    ∃ l : (𝟙_ (Cob L) ⟶ S) → k,
      ∀ (N : DecoratedCobordism DecoratedSurface.empty S.surface) (hN : N.IsAdmissible)
        (X : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty),
        N.blue.IsGluing U.toDecorated X.toDecorated →
          l (Cob.homMk (S := 𝟙_ (Cob L)) N hN) = Z' X := by
  choose N hN h using fun x : 𝟙_ (Cob L) ⟶ S => Cob.exists_homMk x
  choose X hX using fun x => (BichromeCobordism.ofBlue i (N x)).exists_isGluing U
  refine ⟨fun x => Z' (X x), fun N' hN' X' hX' => hZ'.congr _ _ ?_⟩
  have h' : (N _).IsDiffeomorphic N' := Quotient.exact (h (Cob.homMk (S := 𝟙_ (Cob L)) N' hN'))
  exact (hX _).isDiffeomorphic_congr h'.blue (DecoratedCobordism.isDiffeomorphic_refl _) hX'

/-- **Products of forms** are forms: the disjoint union of two bichrome cofillings. -/
theorem exists_mul_mem_bichromeForms (hZ' : IsBichromeExtension θ hF Λ t D dm Z') {X Y : Cob L}
    {l : (𝟙_ (Cob L) ⟶ X) → k} (hl : l ∈ bichromeForms Z' X) {l' : (𝟙_ (Cob L) ⟶ Y) → k}
    (hl' : l' ∈ bichromeForms Z' Y) :
    ∃ l'' ∈ bichromeForms Z' (X ⊗ Y), ∀ x y, l'' (FillingKernel.beside x y) = l x * l' y := by
  obtain ⟨M, hM, hl⟩ := hl
  obtain ⟨N, hN, hl'⟩ := hl'
  obtain ⟨U, hU, hUMN⟩ := M.exists_union N hM hN
  obtain ⟨l'', hl''⟩ := exists_bichromeForm (L := L) hZ' (S := X ⊗ Y) U
  refine ⟨l'', ⟨U, hU, hl''⟩, fun x y => ?_⟩
  obtain ⟨A, hA, rfl⟩ := Cob.exists_homMk x
  obtain ⟨B, hB, rfl⟩ := Cob.exists_homMk y
  obtain ⟨V, hVa, hV⟩ := A.exists_isDisjointUnion B
  obtain ⟨P, hP⟩ := (BichromeCobordism.ofBlue i A).exists_isGluing M
  obtain ⟨Q, hQ⟩ := (BichromeCobordism.ofBlue i B).exists_isGluing N
  obtain ⟨R, hR⟩ := P.exists_isGluing Q
  obtain ⟨W, hW⟩ := (BichromeCobordism.ofBlue i (V.relabelIn
    (SurfaceIso.emptySum DecoratedSurface.empty).symm)).exists_isGluing U
  rw [beside_homMk hA hB (hVa hA hB) hV, hl'' _ _ W hW, hl A hA P hP, hl' B hB Q hQ,
    ← hZ'.mul _ _ _ hR]
  exact hZ'.congr _ _ (hUMN hV hP hQ hR hW)

end DGGPR

end
