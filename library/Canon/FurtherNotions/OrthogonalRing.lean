import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Canon.Topology.Category.CompactlyGenerated
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Orthogonal ring spectra

The monoids for the smash product of orthogonal spectra. In explicit form such a ring has products
`A_n × A_m → A_{n+m}`.

## Main definitions

* `FurtherNotions.OrthogonalRing`: orthogonal ring spectra.
* `FurtherNotions.OrthogonalRing.Hom`: their maps.
-/

open CategoryTheory Topology

namespace FurtherNotions

/-- An orthogonal ring spectrum `A`: an orthogonal spectrum with products `A_n × A_m → A_{n+m}` and
a unit `1 ∈ A_0`. The products are associative and equivariant, and the structure maps of the
spectrum multiply with unit maps `Sᵐ → A_m`, which are central. The ring spectra with compactly
generated weak Hausdorff levels are the same as the monoids for the smash product of orthogonal
spectra, by `OrthogonalSpectrum.SmashMonoidal.exists_equivalence_mon`.

See more: schwede-global-homotopy-theory p.363
Convention: the explicit form, for the inner product spaces `ℝⁿ`. The spaces `A_n` need not be compactly generated. A product is continuous along maps from compact Hausdorff spaces; for compactly generated `A_n` this is continuity for the compactly generated topology of `A_n × A_m`. -/
structure OrthogonalRing extends OrthogonalSpectrum.{0} where
  /-- The product `A_n × A_m → A_k`, where `k = n + m`. -/
  μ : ∀ n m k, n + m = k → X n → X m → X k
  /-- The unit. -/
  ι : X 0
  /-- The products are continuous along maps from compact Hausdorff spaces. -/
  kcont_μ : ∀ n m k h, KContinuous.{0} fun p : X n × X m => μ n m k h p.1 p.2
  μ_base : ∀ n m k h x y, μ n m k h (base n) y = base k ∧ μ n m k h x (base m) = base k
  /-- The products are equivariant for the block sums of orthogonal matrices. -/
  μ_equivariant : ∀ n m k (h : n + m = k) (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (g' : Matrix.orthogonalGroup (Fin m) ℝ) (g'' : Matrix.orthogonalGroup (Fin k) ℝ),
    (g'' : Matrix (Fin k) (Fin k) ℝ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks g.1 0 0 g'.1) → ∀ x y,
    μ n m k h (act n g x) (act m g' y) = act k g'' (μ n m k h x y)
  μ_assoc : ∀ n m p k l (h₁ : n + m = k) (h₂ : k + p = l) x y z,
    μ k p l h₂ (μ n m k h₁ x y) z = μ n (m + p) l (by omega) x (μ m p (m + p) rfl y z)
  μ_unit : ∀ n x, μ 0 n n (Nat.zero_add n) ι x = x ∧ μ n 0 n rfl x ι = x
  /-- The structure maps of the spectrum multiply with the unit maps `v ↦ σ(1, v)` of spheres. -/
  σ_eq_μ : ∀ n m k h x v, σ n m k h x v = μ n m k h x (σ 0 m m (Nat.zero_add m) ι v)
  /-- The unit map of the circle is central, up to the permutation of the coordinates. -/
  central : ∀ n (g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ),
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = (finRotate (n + 1)).permMatrix ℝ → ∀ x t,
    μ n 1 (n + 1) rfl x (σ 0 1 1 rfl ι t) =
      act (n + 1) g (μ 1 n (n + 1) (Nat.add_comm 1 n) (σ 0 1 1 rfl ι t) x)

namespace OrthogonalRing

/-- The maps of orthogonal ring spectra: the maps of spectra that preserve products and units. For
compactly generated weak Hausdorff levels they are the same as the maps of monoids for the smash
product, by `OrthogonalSpectrum.SmashMonoidal.exists_equivalence_mon`.

See more: schwede-global-homotopy-theory p.363 -/
structure Hom (A B : OrthogonalRing) extends
    MatrixGroupSpectrum.Hom A.toMatrixGroupSpectrum B.toMatrixGroupSpectrum where
  f_μ : ∀ n m k h x y, f k (A.μ n m k h x y) = B.μ n m k h (f n x) (f m y)
  f_ι : f 0 A.ι = B.ι

instance : Category OrthogonalRing where
  Hom := Hom
  id A :=
    { toHom := 𝟙 A.toMatrixGroupSpectrum
      f_μ := fun _ _ _ _ _ _ => rfl
      f_ι := rfl }
  comp {A B C} φ ψ :=
    { toHom := CategoryStruct.comp (X := A.toMatrixGroupSpectrum) (Y := B.toMatrixGroupSpectrum)
        (Z := C.toMatrixGroupSpectrum) φ.toHom ψ.toHom
      f_μ := fun n m k h x y => (congrArg (ψ.f k) (φ.f_μ n m k h x y)).trans (ψ.f_μ n m k h _ _)
      f_ι := (congrArg (ψ.f 0) φ.f_ι).trans ψ.f_ι }

variable (A : OrthogonalRing) {n m : ℕ}

/-- The product of two continuous maps from a compact Hausdorff space is continuous. -/
theorem continuous_mul {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] {k : ℕ}
    (h : n + m = k) {f : K → A.X n} {g : K → A.X m} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => A.μ n m k h (f x) (g x) :=
  A.kcont_μ n m k h (i := CompHaus.of K) ⟨fun x => (f x, g x), hf.prodMk hg⟩

/-- The product `(s, t) ↦ p(s) q(t)` of two loops. -/
def mulLoop {d e : ℕ} (p : GenLoop (Fin d) (A.X n) (A.base n))
    (q : GenLoop (Fin e) (A.X m) (A.base m)) :
    GenLoop (Fin (d + e)) (A.X (n + m)) (A.base (n + m)) :=
  ⟨⟨fun t => A.μ n m (n + m) rfl (p fun i => t (Fin.castAdd e i)) (q fun j => t (Fin.natAdd d j)),
    A.continuous_mul rfl (p.1.continuous.comp (continuous_pi fun i => continuous_apply _))
      (q.1.continuous.comp (continuous_pi fun j => continuous_apply _))⟩,
    fun t ⟨i, hi⟩ => by
      induction i using Fin.addCases with
      | left i =>
        exact (congrArg (A.μ n m _ rfl · _) (p.2 _ ⟨i, hi⟩)).trans
          (A.μ_base n m _ rfl (A.base n) _).1
      | right j =>
        exact (congrArg (A.μ n m _ rfl _ ·) (q.2 _ ⟨j, hi⟩)).trans
          (A.μ_base n m _ rfl _ (A.base m)).2⟩

end OrthogonalRing

end FurtherNotions
