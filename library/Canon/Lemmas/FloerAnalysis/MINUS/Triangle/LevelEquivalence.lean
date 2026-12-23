/-
Triangles of every multiplicity at the basepoint give equivalences of the counts of discs.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.HatLevel
import Canon.Lemmas.FloerAnalysis.HS.TriangleInjective
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelCounts

/-!
# The triangle map of all multiplicities

With one basepoint the counts of multiplicity zero are the entries of the hat differential and of
the triangle map of hat complexes.  So when the counts of all multiplicities obey the Leibniz rule
and a cycle `θ` of every multiplicity sits in the second corner, the counts of triangles through
`θ` commute with those of discs, and a bijection on hat homology makes them an equivalence up to
every multiplicity (Ozsváth and Szabó, Theorems 8.12 and 9.5).

## Main results

* `FloerAnalysis.MinusTriangle.levelCount_zero`, `triangleLevelCount_zero`: multiplicity zero.
* `FloerAnalysis.MinusTriangle.exists_forall_isEquivUpTo`: the equivalence, whose coefficients
  come from classes of triangles of index zero.
-/

open scoped Manifold ContDiff TensorProduct

open HeegaardFloer HeegaardFloer.CurveFamily Set FloerAnalysis.Degeneration

noncomputable section

namespace FloerAnalysis.MinusTriangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k : ℕ} [Subsingleton (Fin k)]

/-- The counts of discs of multiplicity zero are the entries of the hat differential. -/
theorem levelCount_zero {a b : Fin d → Set S} [Finite ↥(torus a ∩ torus b)] (w : Fin k → S)
    (i₀ : Fin k)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : ↥(torus a ∩ torus b)) :
    hatFloerDifferential SymmetricProductSpace.mk a b w w J (Finsupp.single x 1) y =
      levelCount SymmetricProductSpace.mk a b (w i₀) J x.1 y.1 0 := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk a ∩
      torus.model SymmetricProductSpace.mk b) := ‹_›
  rw [levelCount, if_neg (lt_irrefl 0)]
  exact (HatDifferential.single_apply x y).trans (HatDifferential.diskCount_congr fun _ _ =>
    and_congr_right fun _ => ⟨fun h => h i₀, fun h i => Subsingleton.elim i₀ i ▸ h⟩)

/-- The counts of triangles of multiplicity zero are the entries of the hat triangle map. -/
theorem triangleLevelCount_zero {a b c : Fin d → Set S} [Finite ↥(torus a ∩ torus c)]
    (w : Fin k → S) (i₀ : Fin k)
    (K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)) :
    HS.slot (triangleMap a b c w K) y (Finsupp.single x 1) v =
      triangleLevelCount a b c (w i₀) K x.1 y.1 v.1 0 := by
  have h : triangleMap a b c w K (Finsupp.single x 1 ⊗ₜ[ZMod 2] Finsupp.single y 1) v =
      ((rigidTriangles a b c w K (x : SymmetricProductSpace S d) y v).ncard : ZMod 2) := by
    simp [triangleMap, finsuppTensorFinsupp'_single_tmul_single, BrokenCount.finsum_single_apply]
  rw [HS.slot_apply, h, triangleLevelCount]
  refine congrArg (fun s => ((Set.ncard s : ℕ) : ZMod 2))
    (Set.ext fun u => exists_congr fun ψ => ?_)
  exact ⟨fun ⟨hw, hμ, hu⟩ => ⟨hμ, hw i₀, hu⟩,
    fun ⟨hμ, hw, hu⟩ => ⟨fun i => Subsingleton.elim i₀ i ▸ hw, hμ, hu⟩⟩

/-- A count of triangles that is not zero has a class of index zero and that multiplicity. -/
theorem exists_class_of_triangleLevelCount_ne_zero {a b c : Fin d → Set S} {z : S}
    {K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {x y v : SymmetricProductSpace S d} {n : ℤ} (h : triangleLevelCount a b c z K x y v n ≠ 0) :
    ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x y v,
      IsTriangleIndex a b c ψ 0 ∧ IsTriangleMultiplicity z ψ n := by
  by_contra hemp
  refine h ((congrArg (fun s => ((Set.ncard s : ℕ) : ZMod 2))
    (Set.eq_empty_iff_forall_notMem.2 fun u hu => ?_)).trans (by simp))
  obtain ⟨ψ, hμ, hn, -⟩ := hu
  exact hemp ⟨ψ, (hμ 0).2 rfl, (hn n).2 rfl⟩

variable {α β γ : Fin d → Circle → S}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **The chain map of all multiplicities** given by the triangles with a cycle in the second
corner whose part of multiplicity zero is bijective on hat homology: an equivalence up to every
multiplicity. -/
theorem exists_forall_isEquivUpTo (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hγ : IsCurveFamily γ) (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
    [Finite (Gen α β)] [Finite (Gen β γ)] [Finite (Gen α γ)] (w : Fin k → S) (i₀ : Fin k)
    (h : LevelEnds α β γ (w i₀) Jab Jbc Jac K) (θ : Gen β γ)
    (hθ : ∀ y n, DiscLevels.count β γ (w i₀) Jbc θ y n = 0)
    (hcomm : HS.slot (triangleMap (range ∘ α) (range ∘ β) (range ∘ γ) w K) θ ∘ₗ
        hatFloerDifferential SymmetricProductSpace.mk (range ∘ α) (range ∘ β) w w Jab =
      hatFloerDifferential SymmetricProductSpace.mk (range ∘ α) (range ∘ γ) w w Jac ∘ₗ
        HS.slot (triangleMap (range ∘ α) (range ∘ β) (range ∘ γ) w K) θ)
    (hbij : Function.Bijective (homologyMap _ hcomm)) :
    ∃ f : ↥(univ : Set (Gen α β)) → ↥(univ : Set (Gen α γ)) → ℤ → ZMod 2,
      (∀ x v n, f x v n ≠ 0 → ∃ ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β))
        (torus (range ∘ γ)) x.1.1 θ.1 v.1.1,
          IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 0 ∧
            IsTriangleMultiplicity (w i₀) ψ n) ∧
      ∀ N : ℕ, FlavourLevels.IsEquivUpTo N
        (fun x x' : (univ : Set (Gen α β)) => DiscLevels.count α β (w i₀) Jab x.1 x'.1)
        (fun v v' : (univ : Set (Gen α γ)) => DiscLevels.count α γ (w i₀) Jac v.1 v'.1) f := by
  classical
  let F := fun (x : (univ : Set (Gen α β))) (v : (univ : Set (Gen α γ))) =>
    triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) (w i₀) K x.1.1 θ.1 v.1.1
  refine ⟨F, fun x v n hne => exists_class_of_triangleLevelCount_ne_zero hne, fun N => ⟨fun x v n => h.triangleLevelCount_eq_zero_of_neg x.1 θ v.1 n,
    fun x v n _ => ?_, ?_⟩⟩
  · have e := congrFun (congrFun (congrFun (FlavourLevels.convolve_eq_of_cycle
      (h.convolve_levelCounts hα hβ hγ hαβ hβγ hαγ) hθ) x.1) v.1) n
    simp only [FlavourLevels.convolve] at e ⊢
    rw [← finsum_comp_equiv (Equiv.Set.univ (Gen α γ)),
      ← finsum_comp_equiv (Equiv.Set.univ (Gen α β))] at e
    exact e
  · exact FlavourLevels.isHatBijective_of_hat (fun x y n => DiscLevels.count_of_neg x.1 y.1)
      (fun x y n => DiscLevels.count_of_neg x.1 y.1)
      (fun x v n => h.triangleLevelCount_eq_zero_of_neg x.1 θ v.1 n)
      (Equiv.Set.univ _) (Equiv.Set.univ _)
      (fun x y => levelCount_zero w i₀ Jab x.1 y.1) (fun x y => levelCount_zero w i₀ Jac x.1 y.1)
      (fun x y => triangleLevelCount_zero w i₀ K x.1 θ y.1) hcomm hbij

end FloerAnalysis.MinusTriangle
