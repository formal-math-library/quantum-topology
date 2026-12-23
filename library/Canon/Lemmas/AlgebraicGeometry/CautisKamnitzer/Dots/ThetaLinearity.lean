/-
The dots are linear in the direction.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.Theta
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.TwoParameterDiagram
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Deformation.TwoParameters

/-!
# The dots are linear in the direction

The modules on the deformation of `Y_n` in two directions `c`, `c'` are a thickening of those on
`Y_n` in two parameters, and restrict to the deformation in every combined direction
`a c + b c'` with the twists combined by `a` and `b`.  So the obstruction classes are combined in
the same way.

## Main results

* `CautisKamnitzer.deformedTheta_combination`, `CautisKamnitzer.deformedTheta_zero`
-/

noncomputable section

open DualNumber TrivSqZeroExt LaurentPolynomial LaurentCoaction AlgebraicGeometry GradedRingDiagram
  CategoryTheory

namespace CautisKamnitzer

variable {N n : ℕ} (hn : n < N) (c c' : Fin n → ℂ) (d : ℤ) (w : Fin 2 → ℤ)

/-- The first parameter. -/
def firstParam (U : ChartSet n) : Pair (chartOverlap hn.le U) := inr (1, 0)

/-- The second parameter. -/
def secondParam (U : ChartSet n) : Pair (chartOverlap hn.le U) := inr (0, 1)

/-- Both parameters have weight `-d`. -/
theorem firstParam_mem_piece (U : ChartSet n) :
    firstParam hn U ∈ (twoParameterDeformation hn c c' d w).piece U (-d) :=
  Pair.coaction_inr_one_zero (chartCoaction hn.le d w U) (-d)

theorem secondParam_mem_piece (U : ChartSet n) :
    secondParam hn U ∈ (twoParameterDeformation hn c c' d w).piece U (-d) :=
  Pair.coaction_inr_zero_one (chartCoaction hn.le d w U) (-d)

/-- Restriction keeps the parameters. -/
theorem twoParameterRes_inr {U V : ChartSet n} (h : U ≤ V) (p : ℂ × ℂ) :
    twoParameterRes hn c c' h (inr (algebraMap ℂ _ p.1, algebraMap ℂ _ p.2)) =
      inr (algebraMap ℂ _ p.1, algebraMap ℂ _ p.2) := by
  refine Pair.ext_proj ?_ ?_
  · rw [proj_one_zero_twoParameterRes, Pair.proj_inr, Pair.proj_inr, map_mul, deformedRes_eps]
    simp only [one_smul, zero_smul, add_zero]
    rw [← TrivSqZeroExt.algebraMap_eq_inl' (S := ℂ), AlgHom.commutes,
      TrivSqZeroExt.algebraMap_eq_inl' (S := ℂ)]
  · rw [proj_zero_one_twoParameterRes, Pair.proj_inr, Pair.proj_inr, map_mul, deformedRes_eps]
    simp only [one_smul, zero_smul, zero_add]
    rw [← TrivSqZeroExt.algebraMap_eq_inl' (S := ℂ), AlgHom.commutes,
      TrivSqZeroExt.algebraMap_eq_inl' (S := ℂ)]

theorem twoParameterRes_firstParam {U V : ChartSet n} (h : U ≤ V) :
    twoParameterRes hn c c' h (firstParam hn U) = firstParam hn V := by
  have := twoParameterRes_inr hn c c' h (1, 0)
  simpa only [map_one, map_zero, firstParam] using this

theorem twoParameterRes_secondParam {U V : ChartSet n} (h : U ≤ V) :
    twoParameterRes hn c c' h (secondParam hn U) = secondParam hn V := by
  have := twoParameterRes_inr hn c c' h (0, 1)
  simpa only [map_one, map_zero, secondParam] using this

/-- The multiples of the first parameter. -/
theorem proj_zero_one_eq_zero_iff (U : ChartSet n) (f : Pair (chartOverlap hn.le U)) :
    Pair.proj 0 1 f = 0 ↔ ∃ g, g * firstParam hn U = f := by
  constructor
  · intro hf
    have h0 := congrArg TrivSqZeroExt.fst hf
    have h2 := congrArg TrivSqZeroExt.snd hf
    simp [Pair.fst_proj, Pair.snd_proj] at h0 h2
    exact ⟨inl f.snd.1, by ext <;> simp [firstParam, h0, h2]⟩
  · rintro ⟨g, rfl⟩
    rw [map_mul, firstParam, Pair.proj_inr]
    simp

/-- The multiples of the second parameter. -/
theorem proj_one_zero_eq_zero_iff (U : ChartSet n) (f : Pair (chartOverlap hn.le U)) :
    Pair.proj 1 0 f = 0 ↔ ∃ g, g * secondParam hn U = f := by
  constructor
  · intro hf
    have h0 := congrArg TrivSqZeroExt.fst hf
    have h2 := congrArg TrivSqZeroExt.snd hf
    simp [Pair.fst_proj, Pair.snd_proj] at h0 h2
    exact ⟨inl f.snd.2, by ext <;> simp [secondParam, h0, h2]⟩
  · rintro ⟨g, rfl⟩
    rw [map_mul, secondParam, Pair.proj_inr]
    simp

/-- Relations between the parameters are trivial. -/
theorem exists_of_relation (U : ChartSet n) (f g : Pair (chartOverlap hn.le U))
    (h : f * firstParam hn U + g * secondParam hn U = 0) :
    (∃ a b, a * firstParam hn U + b * secondParam hn U = f) ∧
      ∃ a b, a * firstParam hn U + b * secondParam hn U = g := by
  have h2 := congrArg TrivSqZeroExt.snd h
  simp [firstParam, secondParam, Prod.ext_iff] at h2
  exact ⟨⟨inl f.snd.1, inl f.snd.2, by ext <;> simp [firstParam, secondParam, h2]⟩,
    ⟨inl g.snd.1, inl g.snd.2, by ext <;> simp [firstParam, secondParam, h2]⟩⟩

/-- Dividing out the first parameter. -/
theorem isPrincipalThickening_first :
    IsPrincipalThickening (W := twoParameterDeformation hn c c' d w)
      (A := chartDeformation hn c' d w) (fun _ => Pair.proj 0 1) (firstParam hn) (-d) where
  natural h f := deformedRes_proj hn c c' 0 1 (e := c') (by simp) h f
  app_mem_piece hf := deformedCoaction_proj hn d w c' 0 1 hf
  mem_piece := firstParam_mem_piece hn c c' d w
  res_eta h := twoParameterRes_firstParam hn c c' h
  surjective _ := Pair.surjective_proj (Or.inr one_ne_zero)
  app_eq_zero_iff := proj_zero_one_eq_zero_iff hn

/-- Dividing out the second parameter. -/
theorem isPrincipalThickening_second :
    IsPrincipalThickening (W := twoParameterDeformation hn c c' d w)
      (A := chartDeformation hn c d w) (fun _ => Pair.proj 1 0) (secondParam hn) (-d) where
  natural h f := deformedRes_proj hn c c' 1 0 (e := c) (by simp) h f
  app_mem_piece hf := deformedCoaction_proj hn d w c 1 0 hf
  mem_piece := secondParam_mem_piece hn c c' d w
  res_eta h := twoParameterRes_secondParam hn c c' h
  surjective _ := Pair.surjective_proj (Or.inl one_ne_zero)
  app_eq_zero_iff := proj_one_zero_eq_zero_iff hn

/-- The parameters project to multiples of `ε`. -/
theorem proj_firstParam (a b : ℂ) (U : ChartSet n) :
    Pair.proj a b (firstParam hn U) = a • (ε : (chartOverlap hn.le U)[ε]) := by
  ext <;> simp [firstParam, Pair.fst_proj, Pair.snd_proj]

theorem proj_secondParam (a b : ℂ) (U : ChartSet n) :
    Pair.proj a b (secondParam hn U) = b • (ε : (chartOverlap hn.le U)[ε]) := by
  ext <;> simp [secondParam, Pair.fst_proj, Pair.snd_proj]

theorem proj_zero_one_secondParam (U : ChartSet n) :
    Pair.proj 0 1 (secondParam hn U) = (ε : (chartOverlap hn.le U)[ε]) :=
  (proj_secondParam hn 0 1 U).trans (one_smul ℂ _)

/-- **The modules on the deformation in two directions**, as a thickening. -/
def twoParameterThickening :
    SquareZeroThickening (chartDiagram hn.le d w).Modules
      (twoParameterDeformation hn c c' d w).Modules :=
  (isPrincipalThickening_first hn c c' d w).pairThickening
    (isPrincipalThickening_second hn c c' d w) (isPrincipalThickening_chartDeformation hn c' d w)
    (proj_zero_one_secondParam hn)

/-- The free cover for two directions. -/
def twoParameterFreeCover : (twoParameterThickening hn c c' d w).Cover :=
  (isPrincipalThickening_first hn c c' d w).pairFreeCover
    (isPrincipalThickening_second hn c c' d w) (isPrincipalThickening_chartDeformation hn c' d w)
    (proj_zero_one_secondParam hn) (exists_of_relation hn)

/-- Restriction to a combined direction. -/
def combinationRestriction {e : Fin n → ℂ} (a b : ℂ) (he : e = a • c + b • c') :
    SquareZeroThickening.Restriction (twoParameterThickening hn c c' d w)
      (deformedThickening hn e d w) :=
  (isPrincipalThickening_first hn c c' d w).pairRestriction
    (isPrincipalThickening_second hn c c' d w) (isPrincipalThickening_chartDeformation hn c' d w)
    (proj_zero_one_secondParam hn) (isPrincipalThickening_chartDeformation hn e d w)
    (fun _ => Pair.proj a b) (fun h f => deformedRes_proj hn c c' a b he h f)
    (fun hf => deformedCoaction_proj hn d w e a b hf)
    (fun _ f => (Pair.fst_proj a b f).trans (Pair.fst_proj 0 1 f).symm) a b
    (proj_firstParam hn a b) (proj_secondParam hn a b)

/-- The maps of twists combine. -/
theorem desc_smul_id_combination (a b : ℂ) (X : (chartDiagram hn.le d w).Modules) :
    Limits.biprod.desc (a • 𝟙 X) (b • 𝟙 X) =
      a • Limits.biprod.desc ((1 : ℂ) • 𝟙 X) ((0 : ℂ) • 𝟙 X) +
        b • Limits.biprod.desc ((0 : ℂ) • 𝟙 X) ((1 : ℂ) • 𝟙 X) := by
  refine Limits.biprod.hom_ext' _ _ ?_ ?_ <;> simp [Linear.comp_smul]

/-- **The dots are linear in the direction.** -/
theorem deformedTheta_combination (a b : ℂ) :
    deformedTheta hn (a • c + b • c') d w =
      a • deformedTheta hn c d w + b • deformedTheta hn c' d w := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) fun K => ?_
  rw [NatTrans.app_add, NatTrans.app_smul, NatTrans.app_smul]
  let 𝔠 (e : Fin n → ℂ) := (deformedFreeCover hn e d w).mapComplexes (ComplexShape.up ℤ)
  rw [deformedTheta_app hn _ d w ((𝔠 _).presentation K),
    deformedTheta_app hn c d w ((𝔠 c).presentation K),
    deformedTheta_app hn c' d w ((𝔠 c').presentation K)]
  let R {e : Fin n → ℂ} (r s : ℂ) (he : e = r • c + s • c') :=
    (combinationRestriction hn c c' d w r s he).mapComplexes (ComplexShape.up ℤ)
  let Y : CochainComplex (chartDiagram hn.le d w).Modules ℤ :=
    (((chartDiagram hn.le d w).twist (-d)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  have h := SquareZeroThickening.classNatTrans_combination (R a b rfl) (𝔠 _)
    (R 1 0 (e := c) (by simp)) (R 0 1 (e := c') (by simp)) (𝔠 c) (𝔠 c') a b (N := K) (Y := Y)
    (𝟙 Y) (𝟙 Y) (𝟙 Y) (HomologicalComplex.hom_ext _ _ fun i => by
      show Limits.biprod.desc (a • 𝟙 (Y.X i)) (b • 𝟙 (Y.X i)) ≫ 𝟙 (Y.X i) =
        a • (Limits.biprod.desc ((1 : ℂ) • 𝟙 (Y.X i)) ((0 : ℂ) • 𝟙 (Y.X i)) ≫ 𝟙 (Y.X i)) +
          b • (Limits.biprod.desc ((0 : ℂ) • 𝟙 (Y.X i)) ((1 : ℂ) • 𝟙 (Y.X i)) ≫ 𝟙 (Y.X i))
      rw [Category.comp_id, Category.comp_id, Category.comp_id]
      exact desc_smul_id_combination hn d w a b (Y.X i))
    ((twoParameterFreeCover hn c c' d w).mapComplexes (ComplexShape.up ℤ))
  have hu {Z : DerivedCategory (chartDiagram hn.le d w).Modules}
      (f : Z ⟶ (DerivedCategory.Q.obj Y)⟦(2 : ℤ)⟧) :
      f ≫ (DerivedCategory.Q.map (𝟙 Y))⟦(2 : ℤ)⟧' = f := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
  refine (congrArg (· ≫ _) ((hu _).symm.trans (h.trans
    (congrArg₂ (fun x y => a • x + b • y) (hu _) (hu _))))).trans ?_
  exact (Preadditive.add_comp _ _ _ _ _ _).trans (congrArg₂ (· + ·)
    (Linear.smul_comp _ _ _ _ _ _) (Linear.smul_comp _ _ _ _ _ _))

/-- **The dot of the zero direction vanishes.** -/
theorem deformedTheta_zero : deformedTheta hn (0 : Fin n → ℂ) d w = 0 := by
  have h := deformedTheta_combination hn (0 : Fin n → ℂ) 0 d w 0 0
  simpa using h

end CautisKamnitzer

end
