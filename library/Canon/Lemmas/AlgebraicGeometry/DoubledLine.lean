import Canon.Lemmas.AlgebraicGeometry.GeometricallyReducedExamples
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.PolynomialAlgebra

/-!
# The affine line with a doubled origin

Over a field `k`, two copies of the affine line `Spec k[T]` are glued along the complement of the
origin by the identity. The result `doubledLine k` is covered by two affine lines (`chart`), so it
is locally of finite type, quasi-compact and geometrically reduced over `k`; its two charts agree
away from the origin and send the origin to two different points, and it is not separated over
`k`.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.DoubledLine

variable (k : Type u) [Field k]

/-- The affine line `Spec k[T]`. -/
noncomputable abbrev line : Scheme.{u} := Spec (CommRingCat.of (Polynomial k))

/-- The structure morphism of the affine line. -/
noncomputable abbrev lineToSpec : line k ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))

/-- The affine line without the origin, the open subscheme `T ≠ 0`. -/
noncomputable abbrev punctured : (line k).Opens :=
  PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k)

lemma false_of_ne_of_ne_of_ne {i j l : ULift.{u} Bool} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) : False := by
  rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩ <;> rcases l with ⟨_ | _⟩ <;> simp_all

/-- Two copies of the line and, as their overlap, the line without the origin, included in
both by the identity. -/
noncomputable abbrev glueData' : GlueData' Scheme.{u} where
  J := ULift.{u} Bool
  U _ := line k
  V _ _ _ := punctured k
  f _ _ _ := (punctured k).ι
  t _ _ _ := 𝟙 _
  t' _ _ _ hij hil hjl := (false_of_ne_of_ne_of_ne hij hil hjl).elim
  t_fac _ _ _ hij hil hjl := (false_of_ne_of_ne_of_ne hij hil hjl).elim
  t_inv _ _ _ := Category.comp_id _
  cocycle _ _ _ hij hil hjl := (false_of_ne_of_ne_of_ne hij hil hjl).elim

/-- The glue data of the line with a doubled origin. -/
noncomputable def glueData : Scheme.GlueData.{u} where
  toGlueData := GlueData.ofGlueData' (glueData' k)
  f_open i j := by
    change IsOpenImmersion ((glueData' k).f' i j)
    dsimp [GlueData'.f']
    split_ifs with h
    · infer_instance
    · have : IsOpenImmersion ((glueData' k).f i j h) :=
        inferInstanceAs (IsOpenImmersion (punctured k).ι)
      infer_instance

/-- The affine line with a doubled origin: two copies of the affine line glued along the
complement of the origin. -/
noncomputable abbrev doubledLine : Scheme.{u} := (glueData k).glued

/-- The two indices of the glue data. -/
def idx (b : Bool) : (glueData k).J := ULift.up b

/-- The two charts of the line with a doubled origin. -/
noncomputable def chart (b : Bool) : line k ⟶ doubledLine k := (glueData k).ι (idx k b)

instance (b : Bool) : IsOpenImmersion (chart k b) :=
  Scheme.GlueData.ι_isOpenImmersion (glueData k) (idx k b)

/-- The structure morphism of a chart, as a morphism from a member of the glue data. -/
noncomputable def chartToSpec (i : (glueData k).J) : (glueData k).U i ⟶ Spec (CommRingCat.of k) :=
  lineToSpec k

lemma t_f_chartToSpec (i j : (glueData k).J) :
    (glueData k).t i j ≫ (glueData k).f j i ≫ chartToSpec k j =
      (glueData k).f i j ≫ chartToSpec k i := by
  rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩ <;>
    simp [glueData, GlueData.ofGlueData', GlueData'.f', chartToSpec]

/-- The structure morphism of the line with a doubled origin. -/
noncomputable def toSpec : doubledLine k ⟶ Spec (CommRingCat.of k) :=
  Multicoequalizer.desc (glueData k).diagram _ (chartToSpec k)
    (by
      rintro ⟨i, j⟩
      exact ((Category.assoc _ _ _).trans (t_f_chartToSpec k i j)).symm)

@[reassoc (attr := simp)]
lemma chart_toSpec (b : Bool) : chart k b ≫ toSpec k = lineToSpec k :=
  Multicoequalizer.π_desc (glueData k).diagram _ (chartToSpec k) _ (idx k b)

lemma f_idx :
    (glueData k).f (idx k true) (idx k false) =
      eqToHom (by simp [glueData, GlueData.ofGlueData', idx]) ≫ (punctured k).ι := by
  simp [glueData, GlueData.ofGlueData', GlueData'.f', idx]

lemma t_f_idx :
    (glueData k).t (idx k true) (idx k false) ≫ (glueData k).f (idx k false) (idx k true) =
      eqToHom (by simp [glueData, GlueData.ofGlueData', idx]) ≫ (punctured k).ι := by
  simp [glueData, GlueData.ofGlueData', GlueData'.f', idx]

/-- The two charts agree away from the origin. -/
lemma punctured_ι_chart :
    (punctured k).ι ≫ chart k true = (punctured k).ι ≫ chart k false := by
  have h := (glueData k).glue_condition (idx k true) (idx k false)
  rw [← Category.assoc, t_f_idx, f_idx] at h
  exact ((cancel_epi (eqToHom _)).mp
    ((Category.assoc _ _ _).symm.trans (h.trans (Category.assoc _ _ _)))).symm

/-- The origin of the affine line, the point `T = 0`. -/
noncomputable def origin : line k :=
  (⟨RingHom.ker (Polynomial.evalRingHom (0 : k)), RingHom.ker_isPrime _⟩ :
    PrimeSpectrum (Polynomial k))

lemma origin_notMem_punctured : origin k ∉ punctured k := by
  change ¬ (Polynomial.X : Polynomial k) ∉ RingHom.ker (Polynomial.evalRingHom (0 : k))
  simp [RingHom.mem_ker]

/-- The two origins of the doubled line are different points. -/
lemma chart_origin_ne : chart k true (origin k) ≠ chart k false (origin k) := by
  intro h
  obtain ⟨z, hz, -⟩ :=
    ((glueData k).ι_eq_iff (idx k true) (idx k false) (origin k) (origin k)).mp h
  apply origin_notMem_punctured k
  rw [f_idx] at hz
  have hV : (glueData k).V (idx k true, idx k false) = (punctured k : Scheme.{u}) := by
    simp [glueData, GlueData.ofGlueData', idx]
  have hz' : (punctured k).ι ((eqToHom hV) z) = origin k := hz
  rw [← hz']
  exact ((eqToHom hV) z).2

lemma openCover_f_toSpec (i : (glueData k).openCover.I₀) :
    (glueData k).openCover.f i ≫ toSpec k = chartToSpec k i :=
  Multicoequalizer.π_desc (glueData k).diagram _ (chartToSpec k) _ i

/-- The affine line is geometrically reduced over `k`. -/
lemma geometricallyReduced_lineToSpec : GeometricallyReduced (lineToSpec k) :=
  (FieldExamples.geometricallyReduced_Spec_map_iff _).mpr fun K _ _ =>
    isReduced_of_injective (polyEquivTensor k K).symm.toRingHom (polyEquivTensor k K).symm.injective

/-- The line with a doubled origin is locally of finite type over `k`. -/
theorem locallyOfFiniteType_toSpec : LocallyOfFiniteType (toSpec k) := by
  refine (@IsZariskiLocalAtSource.iff_of_openCover @LocallyOfFiniteType.{u}
    HasRingHomProperty.instIsZariskiLocalAtSource _ _ _ (glueData k).openCover).mpr fun i => ?_
  rw [openCover_f_toSpec]
  exact (FieldExamples.locallyOfFiniteType_Spec_map_iff _).mpr inferInstance

/-- The line with a doubled origin is quasi-compact: two affine lines cover it. -/
theorem compactSpace_doubledLine : CompactSpace (doubledLine k) := by
  have : Finite (glueData k).openCover.I₀ := inferInstanceAs (Finite (ULift.{u} Bool))
  have : ∀ i, CompactSpace ((glueData k).openCover.X i) :=
    fun _ => inferInstanceAs (CompactSpace (line k))
  exact (glueData k).openCover.compactSpace

/-- The line with a doubled origin is geometrically reduced over `k`. -/
theorem geometricallyReduced_toSpec : GeometricallyReduced (toSpec k) := by
  refine FieldExamples.geometricallyReduced_of_openCover _ (glueData k).openCover fun i => ?_
  rw [openCover_f_toSpec]
  exact geometricallyReduced_lineToSpec k

/-- The line with a doubled origin is not separated over `k`: its two charts agree away from the
origin and differ at the origin. -/
theorem not_isSeparated_toSpec : ¬ IsSeparated (toSpec k) := by
  intro h
  have hne : ((punctured k : (line k).Opens) : Set (line k)).Nonempty :=
    ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial k)), by
      change (Polynomial.X : Polynomial k) ∉ (⊥ : Ideal (Polynomial k))
      simp⟩
  have hdense : Dense ((punctured k : (line k).Opens) : Set (line k)) :=
    (punctured k).2.dense hne
  have : IsDominant (punctured k).ι := Opens.isDominant_ι hdense
  have heq : chart k true = chart k false :=
    ext_of_isDominant_of_isSeparated (toSpec k) (by simp) (punctured k).ι (punctured_ι_chart k)
  exact chart_origin_ne k (by rw [heq])

end AlgebraicGeometry.DoubledLine
