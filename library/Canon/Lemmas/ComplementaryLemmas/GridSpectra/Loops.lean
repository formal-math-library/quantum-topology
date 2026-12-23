import Canon.Lemmas.ComplementaryLemmas.GridSpectra.Restriction
import Canon.Lemmas.FoundationalLemmas.SpectrificationBelow.LeftExtensionZero
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.RightComplete.CompletionTStructure
import Canon.Lemmas.InfinityCat.Stable.CofibreArrows
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.LoopShift

/-!
# Loop squares of spectrum objects on the grid

Every point `p` of `ℤ × ℤ` is the first corner of a square whose middle corners lie off the
diagonal: `p`, `(max p₁ (p₂ + 1), p₂)`, `(p₁, max p₂ (p₁ + 1))` and
`(max p₁ (p₂ + 1), max p₂ (p₁ + 1))`.  Restriction along these maps gives a square of spectrum
objects that begins with a given one.

## Main definitions and results

* `ComplementaryLemmas.gridCorners`: the squares.
* `ComplementaryLemmas.stabilizationFamily`: restriction of spectrum objects along a family of maps.
* `ComplementaryLemmas.gridCorners_comp_mem_stabilization`: the corners are spectrum objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open MonoidalClosed (pre)
open FoundationalLemmas.Spectrification

noncomputable section

namespace ComplementaryLemmas

variable {W X : SSet.{u}}

/-- The corners of a square that begins at a point of the grid: the two middle ones lie off the
diagonal. -/
def cornerPoint (p : ℤ × ℤ) (a b : Fin 2) : ℤ × ℤ :=
  (if a = 0 then p.1 else max p.1 (p.2 + 1), if b = 0 then p.2 else max p.2 (p.1 + 1))

/-- The corners are monotone. -/
theorem cornerPoint_mono {p q : ℤ × ℤ} (h : p ≤ q) {a a' b b' : Fin 2} (ha : a ≤ a') (hb : b ≤ b') :
    cornerPoint p a b ≤ cornerPoint q a' b' := by
  obtain ⟨h₁, h₂⟩ := h
  unfold cornerPoint
  refine ⟨?_, ?_⟩
  · show ite _ _ _ ≤ ite _ _ _
    split_ifs <;> omega
  · show ite _ _ _ ≤ ite _ _ _
    split_ifs <;> omega

/-- The squares at the points of the grid. -/
def gridCorners :
    nerve (ULift.{u} (ℤ × ℤ)) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ nerve (ULift.{u} (ℤ × ℤ)) where
  app _ := ↾fun p => Monotone.functor
    (f := fun i => ULift.up (cornerPoint (p.1.obj i).down (stdSimplex.asOrderHom p.2.1 i)
      (stdSimplex.asOrderHom p.2.2 i)))
    fun _ _ h => ULift.up_le.2 (cornerPoint_mono (p.1.map (homOfLE h)).le
      ((stdSimplex.asOrderHom p.2.1).monotone h) ((stdSimplex.asOrderHom p.2.2).monotone h))
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => gridChain_ext fun _ => rfl

/-- Off the diagonal all corners lie off the diagonal, and the middle ones always do. -/
theorem cornerPoint_ne {p : ℤ × ℤ} {a b : Fin 2} (h : p.1 ≠ p.2 ∨ a ≠ b) :
    (cornerPoint p a b).1 ≠ (cornerPoint p a b).2 := by
  unfold cornerPoint
  fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> omega

/-- The corners of the square at a point of the diagonal. -/
theorem cornerPoint_diag (k : ℤ) (a b : Fin 2) :
    cornerPoint (k, k) a b = (k + (a : ℤ), k + (b : ℤ)) := by
  unfold cornerPoint
  fin_cases a <;> fin_cases b <;> simp

/-- The last corner transposes the squares on the diagonal. -/
theorem cornerPoint_one_one (k : ℤ) (a b : Fin 2) :
    cornerPoint (k + (a : ℤ), k + (b : ℤ)) 1 1 = (k + 1 + (b : ℤ), k + 1 + (a : ℤ)) := by
  unfold cornerPoint
  fin_cases a <;> fin_cases b <;> simp <;> omega

/-- The maps of the family of corners. -/
theorem lift_const_gridCorners (i j : Fin 2) :
    lift (𝟙 _) (const (unitSquareVertex i j)) ≫ gridCorners.{u} =
      gridMap (f := fun p => cornerPoint p i j) fun _ _ h => cornerPoint_mono h le_rfl le_rfl :=
  grid_hom_ext fun _ _ => rfl

/-- The first corners are the points. -/
theorem lift_const_gridCorners_zero :
    lift (𝟙 _) (const (unitSquareVertex 0 0)) ≫ gridCorners.{u} = 𝟙 _ :=
  grid_hom_ext fun _ _ => rfl

/-- At a point of the diagonal the corners are the square. -/
theorem lift_const_gridCorners_diag (k : ℤ) :
    lift (const (gridVertex.{u} (k, k))) (𝟙 _) ≫ gridCorners.{u} = squareMap k :=
  grid_hom_ext fun s l => (cornerPoint_diag k _ _).trans (stageSquare_obj k s l).symm

/-- A map to diagrams whose vertices are spectrum objects lands in the spectrum objects. -/
theorem range_le_stabilization {Y : SSet.{u}} (f : Y ⟶ (ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj X)
    (hf : ∀ y : Y _⦋0⦌, f.app _ y ∈ (stabilization X).obj (op ⦋0⦌)) :
    Subcomplex.range f ≤ stabilization X := by
  rw [stabilization, sset_fullSubcomplex_eq]
  exact range_le_fullSubcomplex _ fun y => (SSet.vertex_mem_fullSubcomplex_iff_pred _ _).1 (hf y)

section

variable {H : nerve (ULift.{u} (ℤ × ℤ)) ⊗ W ⟶ nerve (ULift.{u} (ℤ × ℤ))}
  (hH : ∀ (v : W _⦋0⦌) (F : (stabilization X : SSet.{u}) _⦋0⦌),
    diagramVertex ((lift (𝟙 _) (const v) ≫ H) ≫ homOfVertex F.1) ∈ (stabilization X).obj (op ⦋0⦌))

include hH in
/-- Restriction along a family of maps of the grid keeps the spectrum objects. -/
theorem range_restrictDiagrams_le :
    Subcomplex.range ((W ◁ (stabilization X).ι) ≫ restrictDiagrams H X) ≤ stabilization X := by
  refine range_le_stabilization _ fun p => ?_
  obtain ⟨v, F⟩ := p
  exact (congrArg (· ∈ (stabilization X).obj (op ⦋0⦌))
    (restrictDiagrams_app_vertex H v F.1)).mpr (hH v F)

/-- Restriction of spectrum objects along a family of maps of the grid. -/
def stabilizationFamily : W ⊗ (stabilization X : SSet.{u}) ⟶ (stabilization X : SSet.{u}) :=
  Subcomplex.lift ((W ◁ (stabilization X).ι) ≫ restrictDiagrams H X) (range_restrictDiagrams_le hH)

/-- The diagrams of the family. -/
theorem stabilizationFamily_ι :
    stabilizationFamily hH ≫ (stabilization X).ι =
      (W ◁ (stabilization X).ι) ≫ restrictDiagrams H X :=
  Subcomplex.lift_ι _ _

/-- A member of the family is restriction along a map. -/
theorem lift_const_stabilizationFamily (v : W _⦋0⦌) :
    (lift (const v) (𝟙 _) ≫ stabilizationFamily hH) ≫ (stabilization X).ι =
      (stabilization X).ι ≫ (pre (lift (𝟙 _) (const v) ≫ H)).app X := by
  rw [Category.assoc, stabilizationFamily_ι, ← lift_const_restrictDiagrams, lift_whiskerLeft_assoc,
    Category.id_comp, comp_lift_assoc, SSet.comp_const, Category.comp_id]

/-- The values of the family at a spectrum object. -/
theorem stabilizationFamily_value (F : (stabilization X : SSet.{u}) _⦋0⦌)
    (p : (nerve (ULift.{u} (ℤ × ℤ))) _⦋0⦌) :
    (lift (𝟙 W) (const F) ≫ stabilizationFamily hH) ≫ (stabilization X).ι ≫ evalAt X p =
      (lift (const p) (𝟙 W) ≫ H) ≫ homOfVertex F.1 := by
  rw [Category.assoc, ← Category.assoc (stabilizationFamily hH), stabilizationFamily_ι,
    comp_evalAt, MonoidalClosed.uncurry_natural_left, restrictDiagrams,
    MonoidalClosed.uncurry_curry]
  ext m s
  rfl

end

/-- Every vertex of the grid is a point. -/
theorem eq_gridVertex (q : (nerve (ULift.{u} (ℤ × ℤ))) _⦋0⦌) :
    q = gridVertex ((q : ComposableArrows _ 0).obj 0).down :=
  gridChain_ext fun l => by
    obtain rfl := Subsingleton.elim (α := Fin 1) l 0
    rfl

variable [Quasicategory X]

/-- The values of a spectrum object off the diagonal are zero objects. -/
theorem isZeroVertex_value (h₀ : ∃ z, IsZeroVertex X z) (F : (stabilization X : SSet.{u}) _⦋0⦌)
    {p : ℤ × ℤ} (hp : p.1 ≠ p.2) : IsZeroVertex X ((homOfVertex F.1).app _ (gridVertex p)) :=
  isZeroVertex_of_isStronglyFinal h₀
    ((isStronglyFinal_iff_isHomTerminal _).2 (((mem_stabilization_iff _).1 F.2).1 p.1 p.2 hp))

/-- The corners of a spectrum object are spectrum objects. -/
theorem gridCorners_comp_mem_stabilization (h₀ : ∃ z, IsZeroVertex X z)
    (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) (F : (stabilization X : SSet.{u}) _⦋0⦌) :
    diagramVertex ((lift (𝟙 _) (const v) ≫ gridCorners) ≫ homOfVertex F.1) ∈
      (stabilization X).obj (op ⦋0⦌) := by
  obtain ⟨i, j, rfl⟩ : ∃ i j, v = unitSquareVertex i j := ⟨_, _, eq_unitSquareVertex v⟩
  have hF : diagramVertex (homOfVertex F.1) ∈ (stabilization X).obj (op ⦋0⦌) := by
    rw [diagramVertex_homOfVertex_eq]
    exact F.2
  by_cases hij : i = j
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rwa [← hij, lift_const_gridCorners_zero, Category.id_comp]
    · rw [← hij, lift_const_gridCorners]
      exact gridMap_comp_mem_stabilization _ (fun p hp => cornerPoint_ne (Or.inl hp))
        cornerPoint_one_one hF
  · refine mem_stabilization_of_isZeroVertex fun q => ?_
    rw [homOfVertex_diagramVertex_eq, lift_const_gridCorners]
    exact (congrArg (fun x => IsZeroVertex X ((homOfVertex F.1).app _ x)) (eq_gridVertex
      ((gridMap _).app _ q))).mpr (isZeroVertex_value h₀ F (cornerPoint_ne (Or.inr hij)))

end ComplementaryLemmas
