/-
The entries of a chain map of hat complexes as coefficients of a map of levels.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.BlockMap
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.TriangleMaps
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelEquivalence

/-!
# Entries at multiplicity zero

On the one level of hat only the counts at multiplicity zero occur, which are the entries of the
hat differential.  So a chain map of hat complexes, with its entries as coefficients of
multiplicity zero, acts on the homology of each label.  For the triangle map with a cycle these
coefficients are the rigid triangles off the basepoint.

## Main definitions

* `FloerAnalysis.TwoHandle.entryCoeff φ`: the entries as coefficients.

## Main results

* `FloerAnalysis.TwoHandle.isLabelledMap_entryCoeff`: a chain map gives a labelled map.
* `FloerAnalysis.TwoHandle.isLabelledMap_triangle`: the map of a triple and a cycle.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open HeegaardFloer Set

namespace FloerAnalysis.TwoHandle

open FlavourLevels

variable {G G' G'' : Type*}

/-- The entries of a map of hat complexes, as coefficients of multiplicity zero. -/
def entryCoeff (φ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)) (x : G) (y : G') (n : ℤ) : ZMod 2 :=
  if n = 0 then φ (Finsupp.single x 1) y else 0

/-- The coefficient of multiplicity zero. -/
@[simp]
theorem entryCoeff_zero (φ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)) (x : G) (y : G') :
    entryCoeff φ x y 0 = φ (Finsupp.single x 1) y :=
  if_pos rfl

/-- There are no negative multiplicities. -/
theorem entryCoeff_of_neg (φ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)) (x : G) (y : G') {n : ℤ}
    (hn : n < 0) : entryCoeff φ x y n = 0 :=
  if_neg hn.ne

/-- A convolution at multiplicity zero is an entry of the composite. -/
theorem convolve_zero_eq_comp_apply [Finite G'] {a : G → G' → ℤ → ZMod 2}
    {b : G' → G'' → ℤ → ZMod 2} {A : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    {B : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G'' →₀ ZMod 2)}
    (ha : ∀ x y, A (Finsupp.single x 1) y = a x y 0) 
    (hb : ∀ y z, B (Finsupp.single y 1) z = b y z 0)
    (x : G) (z : G'') : convolve a b x z 0 = B (A (Finsupp.single x 1)) z := by
  classical
  have := Fintype.ofFinite G'
  have hA : A (Finsupp.single x 1) = ∑ y, a x y 0 • Finsupp.single y (1 : ZMod 2) := by
    refine Finsupp.ext fun y => ?_
    rw [ha, Finsupp.finsetSum_apply, Finset.sum_eq_single y]
    · simp
    · intro y' _ h
      simp [Finsupp.single_eq_of_ne h.symm]
    · simp
  rw [hA, map_sum, Finsupp.finsetSum_apply, convolve, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, Finsupp.smul_apply, hb, smul_eq_mul, Finset.sum_eq_single (0 : ℤ)] <;> simp

variable {ι ι' : Type*} {σ : G → ι} {σ' : G' → ι'}

/-- **A chain map of hat complexes** with differentials that keep labels is a labelled map. -/
theorem isLabelledMap_entryCoeff [Finite G] [Finite G'] {c : G → G → ℤ → ZMod 2}
    {c' : G' → G' → ℤ → ZMod 2} {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    {φ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hσ : ∀ x y n, c x y n ≠ 0 → σ x = σ y) (hσ' : ∀ x y n, c' x y n ≠ 0 → σ' x = σ' y)
    (hd : ∀ x y, d (Finsupp.single x 1) y = c x y 0)
    (hd' : ∀ x y, d' (Finsupp.single x 1) y = c' x y 0) (hcomm : φ ∘ₗ d = d' ∘ₗ φ) :
    IsLabelledMap c c' (entryCoeff φ) σ σ' where
  source_neg := hc
  target_neg := hc'
  map_neg x y _ := entryCoeff_of_neg φ x y
  source_label := hσ
  target_label := hσ'
  comm x y := by
    rw [convolve_zero_eq_comp_apply (fun x y => (entryCoeff_zero φ x y).symm) hd',
      convolve_zero_eq_comp_apply hd fun x y => (entryCoeff_zero φ x y).symm]
    exact congrArg (fun v => v y) (LinearMap.congr_fun hcomm (Finsupp.single x 1)).symm

variable {Q : MultiDiagram 4} [Subsingleton (Fin Q.k)]
  {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
  {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}

/-- **The map of a triple and a cycle is a labelled map**, for labels that the discs keep. -/
theorem isLabelledMap_triangle {i j l : Fin 4} (hij : i < j) (hjl : j < l)
    [Finite (Q.Generator i j)] [Finite (Q.Generator i l)] (m : Fin Q.k)
    {σ : Q.Generator i j → ι} {σ' : Q.Generator i l → ι'}
    (hσ : ∀ x y n, DiscLevels.count (Q.curve i) (Q.curve j) (Q.w m) (J i j) x y n ≠ 0 → σ x = σ y)
    (hσ' : ∀ x y n,
      DiscLevels.count (Q.curve i) (Q.curve l) (Q.w m) (J i l) x y n ≠ 0 → σ' x = σ' y)
    (hf : IsTriangleChainMap Q J K hij hjl) (θ : LinearMap.ker (pairDifferential Q J hjl)) :
    IsLabelledMap (DiscLevels.count (Q.curve i) (Q.curve j) (Q.w m) (J i j))
      (DiscLevels.count (Q.curve i) (Q.curve l) (Q.w m) (J i l))
      (entryCoeff (withCycle (HS.tri Q K i j l) θ.1)) σ σ' :=
  isLabelledMap_entryCoeff (fun x y _ => DiscLevels.count_of_neg x y)
    (fun x y _ => DiscLevels.count_of_neg x y) hσ hσ'
    (fun x y => MinusTriangle.levelCount_zero Q.w m (J i j) x y)
    (fun x y => MinusTriangle.levelCount_zero Q.w m (J i l) x y) (withCycle_comm hf θ)

/-- For a generator in the corner the coefficients are the rigid triangles off the basepoint. -/
theorem entryCoeff_withCycle_single {i j l : Fin 4} [Finite (Q.Generator i l)] (m : Fin Q.k)
    (x : Q.Generator i j) (y : Q.Generator j l) (v : Q.Generator i l) :
    entryCoeff (withCycle (HS.tri Q K i j l) (Finsupp.single y 1)) x v 0 =
      triangleLevelCount (range ∘ Q.curve i) (range ∘ Q.curve j) (range ∘ Q.curve l) (Q.w m)
        (K i j l) x.1 y.1 v.1 0 := by
  rw [entryCoeff_zero]
  exact MinusTriangle.triangleLevelCount_zero Q.w m (K i j l) x y v

end FloerAnalysis.TwoHandle

end
