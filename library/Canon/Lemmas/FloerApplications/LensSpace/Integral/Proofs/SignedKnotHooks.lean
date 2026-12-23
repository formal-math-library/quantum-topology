/-
Lemmas only: the entries of the signed knot complex on a column, a row and a point.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.SignedKnotComplex
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Transfer
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# Columns, rows and points of the signed knot complex

Let `A` be a level of one further point of a doubly pointed diagram: `A x - A y` is the
multiplicity at that point less the one at the basepoint.  So on the row `j = t` the classes that
carry the entries of the signed knot complex are those that avoid the further point, as those of
the column `i = 0` are the ones that avoid the basepoint.

## Main results

* `FarFloer.LensSpace.signedKnotEntry_column`, `FarFloer.LensSpace.signedKnotEntry_row`,
  `FarFloer.LensSpace.signedKnotEntry_point`: the entries on the column, a row and a point.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensSpace

variable {D : PointedDiagram} {zp : D.Surface}

/-- **The classes of a row.**  A class has the multiplicity `A y - A x` at the basepoint exactly
when it avoids the further point. -/
theorem forall_isClassMultiplicity_iff_sub
    (hzp : zp ∉ ⋃ k, range (D.lower k) ∪ range (D.upper k))
    (m : Fin D.k) [Subsingleton (Fin D.k)] {A : D.Generator → ℤ} (hA : D.IsLevel {zp} A)
    {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (j : ℤ) :
    (∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n ↔ n = j) ↔
      ∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) zp φ n ↔
        n = j + (A x - A y) := by
  classical
  obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves (D.w_notMem m)
  have hza : ∀ k, zp ∉ range (D.lower k) := fun k hk => hzp (mem_iUnion.2 ⟨k, Or.inl hk⟩)
  have hzb : ∀ k, zp ∉ range (D.upper k) := fun k hk => hzp (mem_iUnion.2 ⟨k, Or.inr hk⟩)
  obtain ⟨n₀, hn⟩ := CLS.exists_hasClassMultiplicity hwa hwb φ
  obtain ⟨k₀, hk⟩ := CLS.exists_hasClassMultiplicity (a := range ∘ D.lower) (b := range ∘ D.upper)
    hza hzb φ
  have hd := hA x y φ n₀ (fun _ => k₀) (fun i => Subsingleton.elim m i ▸ hn)
    fun p hp => (Finset.mem_singleton.1 hp) ▸ hk
  simp only [Finset.sum_singleton, Int.cast_id] at hd
  have hw : ∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n ↔ n = n₀ :=
    fun n => ⟨fun h => DiagramClasses.hasClassMultiplicity_unique hwa hwb h hn, fun h => h ▸ hn⟩
  have hz : ∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) zp φ n ↔ n = k₀ :=
    fun n => ⟨fun h => DiagramClasses.hasClassMultiplicity_unique hza hzb h hk, fun h => h ▸ hk⟩
  refine ⟨fun h n => ?_, fun h i n => ?_⟩
  · have := (h m n₀).1 hn
    rw [hz]
    omega
  · have := (h k₀).1 hk
    rw [Subsingleton.elim i m, hw]
    omega

section Entries

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
  (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
  {x y : D.Generator}

/-- **The column.**  Its entries are those of the signed hat count. -/
theorem signedKnotEntry_column (i : ℤ) :
    signedKnotEntry o J (x, i) (y, i) = Signs.blockedDifferential ∅ o J (single x 1) y := by
  rw [Signs.blockedDifferential_single_apply]
  exact congrArg (o.signedCount J x y) (funext fun φ => propext (by
    simp [IsMinusClass, Signs.IsBlockedClass]))

variable (hzp : zp ∉ ⋃ k, range (D.lower k) ∪ range (D.upper k)) (m : Fin D.k)
  [Subsingleton (Fin D.k)] {A : D.Generator → ℤ} (hA : D.IsLevel {zp} A)

include hzp m hA in
/-- **The row.**  Its entries are the signed counts of the classes of index one that avoid the
further point: the signed hat count of the diagram based there. -/
theorem signedKnotEntry_row (t : ℤ) :
    signedKnotEntry o J (x, t - A x) (y, t - A y) = o.signedCount J x y fun φ =>
      (∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ = 1) ∧
        ∀ (_ : Fin D.k) (n : ℤ),
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) zp φ n ↔ n = 0 := by
  refine congrArg (o.signedCount J x y) (funext fun φ => propext (and_congr_right' ?_))
  rw [forall_isClassMultiplicity_iff_sub hzp m hA φ,
    show t - A x - (t - A y) + (A x - A y) = 0 by omega]
  exact ⟨fun h _ => h, fun h => h m⟩

include hzp m hA in
/-- **A point of the complex.**  Between generators of one level its entries count the classes
that avoid the basepoint and the further point. -/
theorem signedKnotEntry_point (h : A x = A y) (i : ℤ) :
    signedKnotEntry o J (x, i) (y, i) = Signs.blockedDifferential {zp} o J (single x 1) y := by
  rw [Signs.blockedDifferential_single_apply]
  refine congrArg (o.signedCount J x y) (funext fun φ => propext (and_congr_right' ?_))
  refine ⟨fun hw => ⟨fun j n => by simpa using hw j n, fun p hp => ?_⟩, fun hw j n => ?_⟩
  · rw [Finset.mem_singleton.1 hp]
    simpa [h] using (forall_isClassMultiplicity_iff_sub hzp m hA φ _).1 hw
  · simpa using hw.1 j n

end Entries

end FarFloer.LensSpace

end
