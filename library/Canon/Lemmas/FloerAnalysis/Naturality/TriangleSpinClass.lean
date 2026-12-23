/-
Spin^c-equivalence of classes of Whitney triangles as an equivalence relation.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.LevelCount
import Canon.Lemmas.FloerAnalysis.TRI.CornerClasses
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity

/-!
# `Spin^c`-equivalence of triangles

Addition of classes of Whitney disks at the three corners is an equivalence relation on the classes
of Whitney triangles: the constant disks add nothing, the inverse disks undo an addition and two
additions are one of the juxtaposed disks.

## Main results

* `FloerAnalysis.isTriangleSum_splice`: the splice of a triangle with disks at its corners is the
  sum of the classes.
* `FloerAnalysis.TriangleSpinClass.mk_eq_mk_iff`: two classes of triangles are equivalent exactly
  when one is the sum of the other and of classes of disks.
-/

open Set HeegaardFloer HeegaardFloer.WhitneyPath
open scoped Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {x y v x' y' v' x'' y'' v'' : SymmetricProductSpace S d}

/-- **Splicing disks at the corners is addition of classes.** -/
theorem isTriangleSum_splice (ψ : TriangleClass (torus a) (torus b) (torus c) x y v)
    (φ₁ : WhitneyClass (torus a) (torus b) x' x) (φ₂ : WhitneyClass (torus b) (torus c) y' y)
    (φ₃ : WhitneyClass (torus a) (torus c) v v') :
    IsTriangleSum ψ φ₁ φ₂ φ₃ (spliceThird (spliceFirst φ₁ (spliceSecond φ₂ ψ)) φ₃) := by
  intro p hp
  obtain ⟨hpa, hpb, hpc⟩ := notMem_of_notMem_iUnion hp
  obtain ⟨n, hn, -⟩ := existsUnique_isTriangleMultiplicity hpa hpb hpc ψ
  obtain ⟨n₁, h₁⟩ := CLS.exists_hasClassMultiplicity hpa hpb φ₁
  obtain ⟨n₂, h₂⟩ := CLS.exists_hasClassMultiplicity hpb hpc φ₂
  obtain ⟨n₃, h₃⟩ := CLS.exists_hasClassMultiplicity hpa hpc φ₃
  refine ⟨n, n₁, n₂, n₃, hn, h₁, h₂, h₃, ?_⟩
  have h := isTriangleMultiplicity_spliceThird hpa hpb hpc (isTriangleMultiplicity_spliceFirst hpa
    hpb hpc h₁ (isTriangleMultiplicity_spliceSecond hpa hpb hpc h₂ hn)) h₃
  rwa [show n₁ + (n₂ + n) + n₃ = n + n₁ + n₂ + n₃ by ring] at h

/-- **Addition of disks is an equivalence relation**: two classes of triangles have one
`Spin^c`-equivalence class exactly when one is the sum of the other and of classes of disks. -/
theorem TriangleSpinClass.mk_eq_mk_iff (ψ : TriangleClass (torus a) (torus b) (torus c) x y v)
    (ψ' : TriangleClass (torus a) (torus b) (torus c) x' y' v') :
    TriangleSpinClass.mk ψ = TriangleSpinClass.mk ψ' ↔ ∃ φ₁ φ₂ φ₃, IsTriangleSum ψ φ₁ φ₂ φ₃ ψ' := by
  let r (t t' : Σ x y v : SymmetricProductSpace S d,
      TriangleClass (torus a) (torus b) (torus c) x y v) : Prop :=
    ∃ φ₁ φ₂ φ₃, IsTriangleSum t.2.2.2 φ₁ φ₂ φ₃ t'.2.2.2
  have hr : Equivalence r := by
    refine ⟨fun t => ?_, fun {t t'} h => ?_, fun {t t' t''} h h' => ?_⟩
    · obtain ⟨hx, hy, hv⟩ := corners_mem t.2.2.2
      obtain ⟨φ₁, h₁⟩ := exists_class_zero hx
      obtain ⟨φ₂, h₂⟩ := exists_class_zero hy
      obtain ⟨φ₃, h₃⟩ := exists_class_zero hv
      refine ⟨φ₁, φ₂, φ₃, fun p hp => ?_⟩
      obtain ⟨hpa, hpb, hpc⟩ := notMem_of_notMem_iUnion hp
      obtain ⟨n, hn, -⟩ := existsUnique_isTriangleMultiplicity hpa hpb hpc t.2.2.2
      exact ⟨n, 0, 0, 0, hn, h₁ p hpa, h₂ p hpb, h₃ p hpa, by simpa using hn⟩
    · obtain ⟨φ₁, φ₂, φ₃, h⟩ := h
      obtain ⟨hx, hy, hv⟩ := corners_mem t.2.2.2
      obtain ⟨hx', hy', hv'⟩ := corners_mem t'.2.2.2
      obtain ⟨χ₁, h₁⟩ := exists_class_neg hx' hx φ₁
      obtain ⟨χ₂, h₂⟩ := exists_class_neg hy' hy φ₂
      obtain ⟨χ₃, h₃⟩ := exists_class_neg hv hv' φ₃
      refine ⟨χ₁, χ₂, χ₃, fun p hp => ?_⟩
      obtain ⟨hpa, hpb, hpc⟩ := notMem_of_notMem_iUnion hp
      obtain ⟨n, n₁, n₂, n₃, hn, e₁, e₂, e₃, hs⟩ := h p hp
      exact ⟨_, _, _, _, hs, h₁ p n₁ hpa hpb e₁, h₂ p n₂ hpb hpc e₂, h₃ p n₃ hpa hpc e₃,
        by rwa [show n + n₁ + n₂ + n₃ + -n₁ + -n₂ + -n₃ = n by ring]⟩
    · obtain ⟨φ₁, φ₂, φ₃, h⟩ := h
      obtain ⟨χ₁, χ₂, χ₃, h'⟩ := h'
      obtain ⟨hx, hy, hv⟩ := corners_mem t.2.2.2
      obtain ⟨hx', hy', hv'⟩ := corners_mem t'.2.2.2
      obtain ⟨hx'', hy'', hv''⟩ := corners_mem t''.2.2.2
      refine ⟨juxtapose χ₁ φ₁, juxtapose χ₂ φ₂, juxtapose φ₃ χ₃, fun p hp => ?_⟩
      obtain ⟨hpa, hpb, hpc⟩ := notMem_of_notMem_iUnion hp
      obtain ⟨n, n₁, n₂, n₃, hn, e₁, e₂, e₃, hs⟩ := h p hp
      obtain ⟨m, m₁, m₂, m₃, hm, f₁, f₂, f₃, hs'⟩ := h' p hp
      obtain rfl := (existsUnique_isTriangleMultiplicity hpa hpb hpc t'.2.2.2).unique hm hs
      have off : ∀ {f g : Fin d → Set S}, (∀ k, p ∉ f k) → (∀ k, p ∉ g k) → p ∈ offCurves f g :=
        fun hf hg => by simp [offCurves, curveUnion, hf, hg]
      refine ⟨n, m₁ + n₁, m₂ + n₂, n₃ + m₃, hn,
        isClassMultiplicity_juxtapose (off hpa hpb) hx'' hx' hx f₁ e₁,
        isClassMultiplicity_juxtapose (off hpb hpc) hy'' hy' hy f₂ e₂,
        isClassMultiplicity_juxtapose (off hpa hpc) hv hv' hv'' e₃ f₃, ?_⟩
      rwa [show n + (m₁ + n₁) + (m₂ + n₂) + (n₃ + m₃) = n + n₁ + n₂ + n₃ + m₁ + m₂ + m₃ by ring]
  exact ⟨fun h => hr.eqvGen_iff.1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

end FloerAnalysis
