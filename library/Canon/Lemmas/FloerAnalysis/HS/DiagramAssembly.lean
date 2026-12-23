/-
Two diagrams of a quadruple have equivalent hat complexes.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HS.TriangleEquivalence
import Canon.Lemmas.FloerAnalysis.ISO.GradedHomotopy

/-!
# Equivalence of the hat complexes of two pairs of a quadruple

Levels on one diagram are carried to the other along the pairs of generators joined by a triangle
with the top generator: the total multiplicity of the triangle is the difference.  With the
equations of the quadruple for these levels and for none, and the inequalities of dimensions,
the two hat complexes are equivalent.

## Main results

* `FloerAnalysis.HS.exists_isLevel_of_values`: levels with prescribed values along a relation.
* `FloerAnalysis.HS.areEquivalent_of_quadrupleMaps`: the equivalence of hat complexes.
-/

noncomputable section

open scoped Manifold TensorProduct

namespace FloerAnalysis.HS

open HeegaardFloer

variable (D : PointedDiagram)

/-- Generators are joined when a class of discs between them has one multiplicity at all the
basepoints. -/
def Joined (x y : D.Generator) : Prop :=
  ∃ (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) y) (c : ℤ),
    ∀ i, IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) (D.w i) φ c

variable {D}

/-- Being joined is an equivalence relation on generators that have degree zero over themselves
by classes avoiding the basepoints. -/
theorem joined_equivalence (hrefl : ∀ x : D.Generator, Joined D x x) :
    Equivalence (Joined D) where
  refl := hrefl
  symm := by
    rintro x y ⟨φ, c, hc⟩
    obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨ψ, -, -, hψ, -⟩ := exists_inverse_class D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses x.2 y.2 φ
    refine ⟨ψ, -c, fun i => (hψ f hf (D.w i) (D.w_notMem i) _).2 ?_⟩
    rw [Pi.neg_apply, ← (hf (D.w i) (D.w_notMem i) c).1 (hc i)]
  trans := by
    rintro x y v ⟨φ, c, hc⟩ ⟨ψ, c', hc'⟩
    exact ⟨juxtapose φ ψ, c + c', fun i =>
      isClassMultiplicity_juxtapose (D.w_notMem i) x.2 y.2 v.2 (hc i) (hc' i)⟩

/-- Levels with prescribed values along a relation exist, when the prescribed values differ at
joined generators as given levels do. -/
theorem exists_isLevel_of_values {z : Finset D.Surface} {G : Type*} {R : G → D.Generator → Prop}
    (hrefl : ∀ x : D.Generator, Joined D x x) {B : D.Generator → ℤ} (hB : D.IsLevel z B)
    (a : G → D.Generator → ℤ)
    (h : ∀ x x' y y', R x x' → R y y' → Joined D x' y' → a x x' - a y y' = B x' - B y') :
    ∃ B' : D.Generator → ℤ, D.IsLevel z B' ∧ ∀ x x', R x x' → B' x' = a x x' := by
  obtain ⟨B', hB', hval⟩ :=
    GradedHomotopy.exists_shifted_level (R₀ := R) (joined_equivalence hrefl) B a h
  exact ⟨B', fun x y φ c n hw hn => by
    rw [hB' x y ⟨φ, c, hw⟩]
    exact hB x y φ c n hw hn, hval⟩

variable {D' : PointedDiagram}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
    TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x}
  {z : Finset D.Surface} {z' : Finset D'.Surface} {G₀₃ G₁₂ G₁₃ G₂₃ : Type*}
  {d₀₃ : (G₀₃ →₀ ZMod 2) →ₗ[ZMod 2] (G₀₃ →₀ ZMod 2)}
  {f : (D.Generator →₀ ZMod 2) ⊗[ZMod 2] (G₁₂ →₀ ZMod 2) →ₗ[ZMod 2] (D'.Generator →₀ ZMod 2)}
  {θ : G₁₂} {R : D.Generator → D'.Generator → Prop}

/-- The rational levels `A`, `A'`, `a` fit the points `z`, `z'` along the pairs `R`: their
differences are those of levels along the differentials, their differences along `R` are
integers, and these integers transfer levels from one side to the other. -/
structure LevelsFit (D D' : PointedDiagram)
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x)
    (z : Finset D.Surface) (z' : Finset D'.Surface) (A : D.Generator → ℚ) (A' : D'.Generator → ℚ)
    (a : ℚ) (R : D.Generator → D'.Generator → Prop) : Prop where
  /-- Levels on the first side. -/
  diff : ∀ B : D.Generator → ℤ, D.IsLevel z B →
    ∀ x, ∀ y ∈ (D.hatDifferential J (Finsupp.single x 1)).support,
      ((B x - B y : ℤ) : ℚ) = A x - A y
  /-- Levels on the second side. -/
  diff' : ∀ B : D'.Generator → ℤ, D'.IsLevel z' B →
    ∀ x, ∀ y ∈ (D'.hatDifferential J' (Finsupp.single x 1)).support,
      ((B x - B y : ℤ) : ℚ) = A' x - A' y
  /-- The differences along the pairs are integers. -/
  integral : ∀ x x', R x x' → ∃ m : ℤ, (m : ℚ) = A x + a - A' x'
  /-- The differences along the pairs transfer levels. -/
  transfer : ∀ (B : D.Generator → ℤ) (B' : D'.Generator → ℤ), D.IsLevel z B →
      D'.IsLevel z' B' → ∀ x x' y y', R x x' → R y y' →
    (Joined D x y ∨ Joined D' x' y') →
      ((B x - B y : ℤ) : ℚ) - (A x - A y) = ((B' x' - B' y' : ℤ) : ℚ) - (A' x' - A' y')

/-- **Equivalence of the hat complexes of two diagrams of a quadruple.**  Suppose the quadruple
equations hold for no levels and, when `z` filters, for levels that fit, that degrees agree
along the pairs `R` of the triangle map, and that the opposite inequalities of dimensions hold.
Then the hat complexes are equivalent. -/
theorem areEquivalent_of_quadrupleMaps
    (hC : IsRelativelyGradedComplex (D.hatDifferential J) D.HasDegreeDifference fun _ => (0 : ℤ))
    (hC' : IsRelativelyGradedComplex (D'.hatDifferential J') D'.HasDegreeDifference
      fun _ => (0 : ℤ))
    [Finite D.Generator] [Finite D'.Generator]
    (hrefl : ∀ x : D.Generator, Joined D x x) (hrefl' : ∀ x : D'.Generator, Joined D' x x)
    (hR : ∀ x, ∀ x' ∈ (f (Finsupp.single x 1 ⊗ₜ Finsupp.single θ 1)).support, R x x')
    (hdeg : ∀ x x' y y' m, R x x' → R y y' →
      (D.HasDegreeDifference x y m ↔ D'.HasDegreeDifference x' y' m))
    (hplain : QuadrupleMaps (D.hatDifferential J) (D'.hatDifferential J') d₀₃ (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ : G₁₂ => 0) (fun _ : G₁₃ => 0) (fun _ : G₂₃ => 0) f θ)
    (hrank : Module.finrank (ZMod 2) (differentialHomology (sameLevel (fun _ => (0 : ℤ))
        (fun _ => 0) (D'.hatDifferential J'))) ≤
      Module.finrank (ZMod 2) (differentialHomology (sameLevel (fun _ => (0 : ℤ))
        (fun _ => 0) (D.hatDifferential J))))
    (hvan : D.VanishesOnPeriodic z ↔ D'.VanishesOnPeriodic z')
    (hex : D.VanishesOnPeriodic z → ∃ B : D.Generator → ℤ, D.IsLevel z B)
    (hex' : D'.VanishesOnPeriodic z' → ∃ B : D'.Generator → ℤ, D'.IsLevel z' B)
    (hfilt : D.VanishesOnPeriodic z → ∃ (A₀₁ : D.Generator → ℚ) (A₀₂ : D'.Generator → ℚ)
      (A₀₃ : G₀₃ → ℚ) (A₁₂ : G₁₂ → ℚ) (A₁₃ : G₁₃ → ℚ) (A₂₃ : G₂₃ → ℚ),
      QuadrupleMaps (D.hatDifferential J) (D'.hatDifferential J') d₀₃ A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃ f θ ∧
        LevelsFit D D' J J' z z' A₀₁ A₀₂ (A₁₂ θ) R)
    (hrankz : D.VanishesOnPeriodic z → ∀ (B : D.Generator → ℤ) (B' : D'.Generator → ℤ), D.IsLevel z B →
      D'.IsLevel z' B' →
      Module.finrank (ZMod 2) (differentialHomology (sameLevel B' B' (D'.hatDifferential J'))) ≤
        Module.finrank (ZMod 2) (differentialHomology (sameLevel B B (D.hatDifferential J)))) :
    AreHatEquivalent D J z D' J' z' := by
  classical
  have h₀ : AreFilteredHomotopyEquivalent (D.hatDifferential J) D.HasDegreeDifference
      (fun _ => (0 : ℤ)) (D'.hatDifferential J') D'.HasDegreeDifference (fun _ => (0 : ℤ)) :=
    hplain.areFilteredHomotopyEquivalent hC hC' (fun _ _ _ => by simp) (fun _ _ _ => by simp) hR
      hdeg (fun _ _ _ => by simp) hrank
  refine ⟨h₀, ?_⟩
  -- both directions come from one partner for each choice of levels
  suffices key : D.VanishesOnPeriodic z → ∀ (B : D.Generator → ℤ) (B' : D'.Generator → ℤ), D.IsLevel z B →
      D'.IsLevel z' B' →
      (∃ B'', D'.IsLevel z' B'' ∧ AreFilteredHomotopyEquivalent (D.hatDifferential J)
        D.HasDegreeDifference B (D'.hatDifferential J') D'.HasDegreeDifference B'') ∧
      ∃ B'', D.IsLevel z B'' ∧ AreFilteredHomotopyEquivalent (D.hatDifferential J)
        D.HasDegreeDifference B'' (D'.hatDifferential J') D'.HasDegreeDifference B' by
    refine ⟨fun hv => ⟨hvan.1 hv, hex hv, fun B hB => ?_⟩,
      fun hv => ⟨hvan.2 hv, hex' hv, fun B' hB' => ?_⟩⟩
    · obtain ⟨B', hB'⟩ := hex' (hvan.1 hv)
      exact (key hv B B' hB hB').1
    · obtain ⟨B, hB⟩ := hex (hvan.2 hv)
      obtain ⟨B'', h, e⟩ := (key (hvan.2 hv) B B' hB hB').2
      exact ⟨B'', h, e.symm⟩
  intro hv B B' hB hB'
  obtain ⟨A, A', A₀₃, A₁₂, A₁₃, A₂₃, hq, hfit⟩ := hfilt hv
  choose m hm using hfit.integral
  have hcomplex : ∀ {B : D.Generator → ℤ}, D.IsLevel z B →
      IsRelativelyGradedComplex (D.hatDifferential J) D.HasDegreeDifference B := fun {B} hB =>
    { d_comp_d := hC.d_comp_d
      exists_grading := hC.exists_grading
      deg_of_mem_support := hC.deg_of_mem_support
      level_le_of_mem_support := fun x y hy => by
        have h := sub_nonneg.2 (hq.level_le₀₁ x y hy)
        rw [← hfit.diff _ hB x y hy, Int.cast_nonneg_iff] at h
        omega
      exists_level_le := (Set.finite_range B).bddAbove.imp fun _ hs x => hs ⟨x, rfl⟩ }
  have hcomplex' : ∀ {B : D'.Generator → ℤ}, D'.IsLevel z' B →
      IsRelativelyGradedComplex (D'.hatDifferential J') D'.HasDegreeDifference B := fun {B} hB =>
    { d_comp_d := hC'.d_comp_d
      exists_grading := hC'.exists_grading
      deg_of_mem_support := hC'.deg_of_mem_support
      level_le_of_mem_support := fun x y hy => by
        have h := sub_nonneg.2 (hq.level_le₀₂ x y hy)
        rw [← hfit.diff' _ hB x y hy, Int.cast_nonneg_iff] at h
        omega
      exists_level_le := (Set.finite_range B).bddAbove.imp fun _ hs x => hs ⟨x, rfl⟩ }
  let t : D.Generator → D'.Generator → ℤ := fun x x' => if h : R x x' then m x x' h else 0
  have ht : ∀ {x x'}, R x x' → ((t x x' : ℤ) : ℚ) = A x + A₁₂ θ - A' x' := fun {x x'} h => by
    simp only [t, dif_pos h, hm x x' h]
  have finish : ∀ (B : D.Generator → ℤ) (B' : D'.Generator → ℤ), D.IsLevel z B →
      D'.IsLevel z' B' →
      (∀ x x', R x x' → B x - B' x' = t x x') →
      AreFilteredHomotopyEquivalent (D.hatDifferential J) D.HasDegreeDifference B
        (D'.hatDifferential J') D'.HasDegreeDifference B' := fun B B' hB hB' hval =>
    hq.areFilteredHomotopyEquivalent (hcomplex hB) (hcomplex' hB') (hfit.diff B hB)
      (hfit.diff' B' hB') hR hdeg (fun x x' h => by rw [hval x x' h, ht h]) (hrankz hv B B' hB hB')
  constructor
  · obtain ⟨B'', hB'', hval⟩ := exists_isLevel_of_values hrefl' hB'
      (fun x x' => B x - t x x') (R := R) fun x x' y y' hx hy hj => Int.cast_injective (α := ℚ) <| by
        have h := hfit.transfer B B' hB hB' x x' y y' hx hy (Or.inr hj)
        push_cast at h ⊢
        rw [ht hx, ht hy]
        linear_combination h
    exact ⟨B'', hB'', finish B B'' hB hB'' fun x x' h => by rw [hval x x' h]; ring⟩
  · obtain ⟨B'', hB'', hval⟩ := exists_isLevel_of_values hrefl hB
      (fun x' x => B' x' + t x x') (R := fun x' x => R x x')
      fun x' x y' y hx hy hj => Int.cast_injective (α := ℚ) <| by
        have h := hfit.transfer B B' hB hB' x x' y y' hx hy (Or.inl hj)
        push_cast at h ⊢
        rw [ht hx, ht hy]
        linear_combination -h
    exact ⟨B'', hB'', finish B'' B' hB'' hB' fun x x' h => by rw [hval x' x h]; ring⟩

end FloerAnalysis.HS
