/-
Associativity of triangle counts from the ends of the spaces of rectangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleDiscIndex
import Canon.Lemmas.FloerAnalysis.TRI.RectangleDomains
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMultiplicity
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePairIndex
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedCounts

/-!
# Associativity of counts

The homotopy between the two composites of triangle maps counts the rectangles of index minus one
of the classes that avoid the basepoints and whose total at the marked points of a filtration is
the difference of the levels.  The pairs of triangles of index zero splice to such classes of
index zero, and so does a disc of index one at a vertex of a counted rectangle.  So when for every
such class of index zero the ends that splice to it are evenly many, the two composites are
filtered homotopic (Ozsváth and Szabó, Theorem 8.16).

## Main definitions

* `FloerAnalysis.MultiDiagram.IsCountedRectangle`: the classes of rectangles that are counted.
* `FloerAnalysis.MultiDiagram.AssociativityEnds`, `FloerAnalysis.MultiDiagram.associativityClass`:
  the ends and their classes.

## Main results

* `FloerAnalysis.MultiDiagram.isCountedRectangle_associativityClass`: they are counted classes.
* `FloerAnalysis.MultiDiagram.associativity_of_ends`: the identity.
* `FloerAnalysis.MultiAnalyticData.finite_rectanglePoints`,
  `FloerAnalysis.MultiAnalyticData.doesNotRaiseLevel_of_rectanglePoints`,
  `FloerAnalysis.MultiAnalyticData.areFilteredHomotopic_of_ends`.
-/

noncomputable section

open scoped Manifold TensorProduct
open HeegaardFloer Set

namespace FloerAnalysis

namespace MultiDiagram

variable {n : ℕ} (D : MultiDiagram n) {i j l o : Fin n}

/-- The classes of rectangles with four given vertices. -/
abbrev RectClass (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
    (v : D.Generator i o) : Type :=
  RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x.1 y.1 z.1 v.1

variable (Z : Finset D.Surface) (A : ∀ a b, D.Generator a b → ℚ)

/-- A class of rectangles is *counted* with the index `μ` when it does not wind about the
basepoints, has index `μ` and winds about the points of `Z` in total as often as the levels of
its inputs exceed that of its output. -/
def IsCountedRectangle (μ : ℤ) {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o} (R : D.RectClass x y z v) : Prop :=
  (∀ m, HasRectangleWinding (D.w m) R 0) ∧
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ ∧
    ∃ N : D.Surface → ℤ, (∀ p ∈ Z, HasRectangleWinding p R (N p)) ∧
      A i j x + A j l y + A l o z - A i o v = ∑ p ∈ Z, (N p : ℚ)

/-- The points of the spaces `M` of the counted classes of index `μ`. -/
abbrev RectanglePoints (μ : ℤ)
    (M : ∀ x y z v, D.RectClass (i := i) (j := j) (l := l) (o := o) x y z v → Type)
    (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o) :
    Type :=
  Σ R : {R : D.RectClass x y z v // D.IsCountedRectangle Z A μ R}, M x y z v R.1

variable (Jij Jjl Jlo Jio : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
  (M₁ : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Type)
  (M₂ : ∀ x y v, D.TriClass (i := i) (j := l) (l := o) x y v → Type)
  (M₃ : ∀ x y v, D.TriClass (i := j) (j := l) (l := o) x y v → Type)
  (M₄ : ∀ x y v, D.TriClass (i := i) (j := j) (l := o) x y v → Type)
  (M : ∀ x y z v, D.RectClass (i := i) (j := j) (l := l) (o := o) x y z v → Type)

/-- The ends of the spaces of rectangles: the two kinds of pairs of triangles of index zero and
the discs of index one broken off at one of the four vertices of a rectangle of index minus
one. -/
abbrev AssociativityEnds (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
    (v : D.Generator i o) : Type :=
  (((((Σ w, D.TrianglePoints (fun _ _ _ _ => True) 0 M₁ x y w ×
            D.TrianglePoints (fun _ _ _ _ => True) 0 M₂ w z v) ⊕
      (Σ u, D.TrianglePoints (fun _ _ _ _ => True) 0 M₃ y z u ×
            D.TrianglePoints (fun _ _ _ _ => True) 0 M₄ x u v)) ⊕
      (Σ x', D.DiscPoints Jij x x' × D.RectanglePoints Z A (-1) M x' y z v)) ⊕
      (Σ y', D.DiscPoints Jjl y y' × D.RectanglePoints Z A (-1) M x y' z v)) ⊕
      (Σ z', D.DiscPoints Jlo z z' × D.RectanglePoints Z A (-1) M x y z' v)) ⊕
    (Σ v', D.RectanglePoints Z A (-1) M x y z v' × D.DiscPoints Jio v' v)

/-- The class to which an end splices. -/
def associativityClass {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o} :
    D.AssociativityEnds Z A Jij Jjl Jlo Jio M₁ M₂ M₃ M₄ M x y z v → D.RectClass x y z v
  | .inl (.inl (.inl (.inl (.inl t)))) => spliceFirstPair t.2.1.1.1 t.2.2.1.1
  | .inl (.inl (.inl (.inl (.inr t)))) => spliceSecondPair t.2.1.1.1 t.2.2.1.1
  | .inl (.inl (.inl (.inr t))) => spliceRectangleFirst t.2.1.1.1 t.2.2.1.1
  | .inl (.inl (.inr t)) => spliceRectangleSecond t.2.1.1.1 t.2.2.1.1
  | .inl (.inr t) => spliceRectangleThird t.2.1.1.1 t.2.2.1.1
  | .inr t => spliceRectangleLast t.2.1.1.1 t.2.2.1.1

variable {Z A Jij Jjl Jlo Jio M₁ M₂ M₃ M₄ M}
  (hZ : ∀ p ∈ Z, p ∉ ⋃ a, ⋃ c, range (D.curve a c)) (hA : D.IsLevelSystem Z A)
  (hij : i < j) (hjl : j < l) (hlo : l < o)

include hZ hA hij hjl hlo in
/-- The class of an end is a counted class of index zero. -/
theorem isCountedRectangle_associativityClass {x : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o}
    (t : D.AssociativityEnds Z A Jij Jjl Jlo Jio M₁ M₂ M₃ M₄ M x y z v) :
    D.IsCountedRectangle Z A 0
      (D.associativityClass Z A Jij Jjl Jlo Jio M₁ M₂ M₃ M₄ M t) := by
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have he := D.isCurveFamily_curve o
  have off : ∀ {p}, p ∈ Z → ∀ a c, p ∉ (range ∘ D.curve a) c := fun hp a c =>
    D.notMem_circle (hZ _ hp) a c
  have offw := D.w_notMem_circle'
  rcases t with
    ((((⟨w, ⟨⟨ψ, hψw, hψ, -⟩, _⟩, ⟨⟨ψ', hψ'w, hψ', -⟩, _⟩⟩ |
        ⟨u, ⟨⟨ψ, hψw, hψ, -⟩, _⟩, ⟨⟨ψ', hψ'w, hψ', -⟩, _⟩⟩) |
      ⟨x', ⟨⟨φ, hφw, hφ⟩, _⟩, ⟨⟨R, hR0, hR, N, hN, e⟩, _⟩⟩) |
      ⟨y', ⟨⟨φ, hφw, hφ⟩, _⟩, ⟨⟨R, hR0, hR, N, hN, e⟩, _⟩⟩) |
      ⟨z', ⟨⟨φ, hφw, hφ⟩, _⟩, ⟨⟨R, hR0, hR, N, hN, e⟩, _⟩⟩) |
      ⟨v', ⟨⟨R, hR0, hR, N, hN, e⟩, _⟩, ⟨⟨φ, hφw, hφ⟩, _⟩⟩
  all_goals dsimp only [associativityClass]
  · obtain ⟨N, -, hN⟩ := D.exists_triangleDomain hij.ne hjl.ne hil.ne ψ hψw
    obtain ⟨N', -, hN'⟩ := D.exists_triangleDomain hil.ne hlo.ne hio.ne ψ' hψ'w
    refine ⟨fun m => ?_, ?_, fun p => N p + N' p, fun p hp => ?_, ?_⟩
    · simpa using hasRectangleWinding_spliceFirstPair (offw m i) (offw m j) (offw m l) (offw m o)
        ((hψw m 0).2 rfl) ((hψ'w m 0).2 rfl)
    · simpa using Polygon.isRectangleClassIndex_spliceFirstPair ha hb hc he
        (D.transverse i j hij.ne) (D.transverse j l hjl.ne) (D.transverse i l hil.ne)
        (D.transverse l o hlo.ne) (D.transverse i o hio.ne) hψ hψ'
    · exact hasRectangleWinding_spliceFirstPair (off hp i) (off hp j) (off hp l) (off hp o)
        ((hN p (hZ p hp) _).2 rfl) ((hN' p (hZ p hp) _).2 rfl)
    · have e₁ := hA.2 i j l hij hjl x y w ψ hψw N fun p hp => (hN p (hZ p hp) _).2 rfl
      have e₂ := hA.2 i l o hil hlo w z v ψ' hψ'w N' fun p hp => (hN' p (hZ p hp) _).2 rfl
      push_cast
      rw [Finset.sum_add_distrib]
      linarith
  · obtain ⟨N, -, hN⟩ := D.exists_triangleDomain hjl.ne hlo.ne hjo.ne ψ hψw
    obtain ⟨N', -, hN'⟩ := D.exists_triangleDomain hij.ne hjo.ne hio.ne ψ' hψ'w
    refine ⟨fun m => ?_, ?_, fun p => N p + N' p, fun p hp => ?_, ?_⟩
    · simpa using hasRectangleWinding_spliceSecondPair (offw m i) (offw m j) (offw m l) (offw m o)
        ((hψw m 0).2 rfl) ((hψ'w m 0).2 rfl)
    · simpa using Polygon.isRectangleClassIndex_spliceSecondPair ha hb hc he
        (D.transverse i j hij.ne) (D.transverse j l hjl.ne) (D.transverse j o hjo.ne)
        (D.transverse l o hlo.ne) (D.transverse i o hio.ne) hψ hψ'
    · exact hasRectangleWinding_spliceSecondPair (off hp i) (off hp j) (off hp l) (off hp o)
        ((hN p (hZ p hp) _).2 rfl) ((hN' p (hZ p hp) _).2 rfl)
    · have e₁ := hA.2 j l o hjl hlo y z u ψ hψw N fun p hp => (hN p (hZ p hp) _).2 rfl
      have e₂ := hA.2 i j o hij hjo x u v ψ' hψ'w N' fun p hp => (hN' p (hZ p hp) _).2 rfl
      push_cast
      rw [Finset.sum_add_distrib]
      linarith
  · obtain ⟨N', -, hN'⟩ := D.exists_discDomain hij.ne φ hφw
    refine ⟨fun m => ?_, ?_, fun p => N' p + N p, fun p hp => ?_, ?_⟩
    · simpa using hasRectangleWinding_spliceRectangleFirst (offw m i) (offw m j) (offw m l)
        (offw m o) ((hφw m 0).2 rfl) (hR0 m)
    · simpa using Polygon.isRectangleClassIndex_spliceRectangleFirst ha hb
        (D.transverse i j hij.ne) hφ hR
    · exact hasRectangleWinding_spliceRectangleFirst (off hp i) (off hp j) (off hp l) (off hp o)
        ((hN' p (hZ p hp) _).2 rfl) (hN p hp)
    · have e' := hA.1 i j hij x x' φ hφw N' fun p hp => (hN' p (hZ p hp) _).2 rfl
      push_cast
      rw [Finset.sum_add_distrib]
      linarith
  · obtain ⟨N', -, hN'⟩ := D.exists_discDomain hjl.ne φ hφw
    refine ⟨fun m => ?_, ?_, fun p => N' p + N p, fun p hp => ?_, ?_⟩
    · simpa using hasRectangleWinding_spliceRectangleSecond (offw m i) (offw m j) (offw m l)
        (offw m o) ((hφw m 0).2 rfl) (hR0 m)
    · simpa using Polygon.isRectangleClassIndex_spliceRectangleSecond hb hc
        (D.transverse j l hjl.ne) hφ hR
    · exact hasRectangleWinding_spliceRectangleSecond (off hp i) (off hp j) (off hp l) (off hp o)
        ((hN' p (hZ p hp) _).2 rfl) (hN p hp)
    · have e' := hA.1 j l hjl y y' φ hφw N' fun p hp => (hN' p (hZ p hp) _).2 rfl
      push_cast
      rw [Finset.sum_add_distrib]
      linarith
  · obtain ⟨N', -, hN'⟩ := D.exists_discDomain hlo.ne φ hφw
    refine ⟨fun m => ?_, ?_, fun p => N' p + N p, fun p hp => ?_, ?_⟩
    · simpa using hasRectangleWinding_spliceRectangleThird (offw m i) (offw m j) (offw m l)
        (offw m o) ((hφw m 0).2 rfl) (hR0 m)
    · simpa using Polygon.isRectangleClassIndex_spliceRectangleThird hc he
        (D.transverse l o hlo.ne) hφ hR
    · exact hasRectangleWinding_spliceRectangleThird (off hp i) (off hp j) (off hp l) (off hp o)
        ((hN' p (hZ p hp) _).2 rfl) (hN p hp)
    · have e' := hA.1 l o hlo z z' φ hφw N' fun p hp => (hN' p (hZ p hp) _).2 rfl
      push_cast
      rw [Finset.sum_add_distrib]
      linarith
  · obtain ⟨N', -, hN'⟩ := D.exists_discDomain hio.ne φ hφw
    refine ⟨fun m => ?_, ?_, fun p => N p + N' p, fun p hp => ?_, ?_⟩
    · simpa using hasRectangleWinding_spliceRectangleLast (offw m i) (offw m j) (offw m l)
        (offw m o) (hR0 m) ((hφw m 0).2 rfl)
    · simpa using Polygon.isRectangleClassIndex_spliceRectangleLast ha he
        (D.transverse i o hio.ne) hR hφ
    · exact hasRectangleWinding_spliceRectangleLast (off hp i) (off hp j) (off hp l) (off hp o)
        (hN p hp) ((hN' p (hZ p hp) _).2 rfl)
    · have e' := hA.1 i o hio v' v φ hφw N' fun p hp => (hN' p (hZ p hp) _).2 rfl
      push_cast
      rw [Finset.sum_add_distrib]
      linarith

include hZ hA hij hjl hlo in
/-- **The associativity identity.**  When for every counted class of index zero the ends that
splice to it are evenly many, the map that counts the rectangles of index minus one is a homotopy
between the two composites of the triangle counts. -/
theorem associativity_of_ends
    [∀ x x', Finite (D.DiscPoints Jij (i := i) (j := j) x x')]
    [∀ y y', Finite (D.DiscPoints Jjl (i := j) (j := l) y y')]
    [∀ z z', Finite (D.DiscPoints Jlo (i := l) (j := o) z z')]
    [∀ v' v, Finite (D.DiscPoints Jio (i := i) (j := o) v' v)]
    [∀ x y w, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 M₁ x y w)]
    [∀ w z v, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 M₂ w z v)]
    [∀ y z u, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 M₃ y z u)]
    [∀ x u v, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 M₄ x u v)]
    [∀ x y z v, Finite (D.RectanglePoints Z A (-1) M x y z v)]
    {f₁ : (D.Generator i j →₀ ZMod 2) ⊗[ZMod 2] (D.Generator j l →₀ ZMod 2) →ₗ[ZMod 2]
      (D.Generator i l →₀ ZMod 2)}
    {f₂ : (D.Generator i l →₀ ZMod 2) ⊗[ZMod 2] (D.Generator l o →₀ ZMod 2) →ₗ[ZMod 2]
      (D.Generator i o →₀ ZMod 2)}
    {f₃ : (D.Generator j l →₀ ZMod 2) ⊗[ZMod 2] (D.Generator l o →₀ ZMod 2) →ₗ[ZMod 2]
      (D.Generator j o →₀ ZMod 2)}
    {f₄ : (D.Generator i j →₀ ZMod 2) ⊗[ZMod 2] (D.Generator j o →₀ ZMod 2) →ₗ[ZMod 2]
      (D.Generator i o →₀ ZMod 2)}
    {H : ((D.Generator i j →₀ ZMod 2) ⊗[ZMod 2] (D.Generator j l →₀ ZMod 2)) ⊗[ZMod 2]
      (D.Generator l o →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator i o →₀ ZMod 2)}
    (h₁ : ∀ x y w, f₁ (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) w =
      (Nat.card (D.TrianglePoints (fun _ _ _ _ => True) 0 M₁ x y w) : ZMod 2))
    (h₂ : ∀ w z v, f₂ (Finsupp.single w 1 ⊗ₜ Finsupp.single z 1) v =
      (Nat.card (D.TrianglePoints (fun _ _ _ _ => True) 0 M₂ w z v) : ZMod 2))
    (h₃ : ∀ y z u, f₃ (Finsupp.single y 1 ⊗ₜ Finsupp.single z 1) u =
      (Nat.card (D.TrianglePoints (fun _ _ _ _ => True) 0 M₃ y z u) : ZMod 2))
    (h₄ : ∀ x u v, f₄ (Finsupp.single x 1 ⊗ₜ Finsupp.single u 1) v =
      (Nat.card (D.TrianglePoints (fun _ _ _ _ => True) 0 M₄ x u v) : ZMod 2))
    (hH : ∀ x y z v,
      H ((Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) ⊗ₜ Finsupp.single z 1) v =
        (Nat.card (D.RectanglePoints Z A (-1) M x y z v) : ZMod 2))
    (h : ∀ x y z v (k : D.RectClass x y z v), D.IsCountedRectangle Z A 0 k →
      (Nat.card {t // D.associativityClass Z A Jij Jjl Jlo Jio M₁ M₂ M₃ M₄ M t = k} : ZMod 2) =
        0) :
    f₂ ∘ₗ f₁.rTensor _ - (f₄ ∘ₗ f₃.lTensor _) ∘ₗ
        (TensorProduct.assoc (ZMod 2) _ _ _).toLinearMap =
      (D.pair i o ((hij.trans hjl).trans hlo).ne).hatDifferential Jio ∘ₗ H +
        H ∘ₗ tensorDifferential (tensorDifferential ((D.pair i j hij.ne).hatDifferential Jij)
          ((D.pair j l hjl.ne).hatDifferential Jjl))
            ((D.pair l o hlo.ne).hatDifferential Jlo) := by
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  have : Finite (D.Generator i j) := (D.pair i j hij.ne).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl.ne).finite_generator
  have : Finite (D.Generator l o) := (D.pair l o hlo.ne).finite_generator
  have : Finite (D.Generator i o) := (D.pair i o hio.ne).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil.ne).finite_generator
  have : Finite (D.Generator j o) := (D.pair j o hjo.ne).finite_generator
  have := Fintype.ofFinite (D.Generator i j)
  have := Fintype.ofFinite (D.Generator j l)
  have := Fintype.ofFinite (D.Generator l o)
  have := Fintype.ofFinite (D.Generator i o)
  have := Fintype.ofFinite (D.Generator i l)
  have := Fintype.ofFinite (D.Generator j o)
  refine (LinearMap.ext fun a => by
    rw [LinearMap.sub_apply, LinearMap.add_apply, ZModModule.sub_eq_add] :
      f₂ ∘ₗ f₁.rTensor _ - (f₄ ∘ₗ f₃.lTensor _) ∘ₗ
          (TensorProduct.assoc (ZMod 2) _ _ _).toLinearMap =
        f₂ ∘ₗ f₁.rTensor _ + (f₄ ∘ₗ f₃.lTensor _) ∘ₗ
          (TensorProduct.assoc (ZMod 2) _ _ _).toLinearMap).trans ?_
  refine associativity_of_configurations
    (DA := D.DiscPoints Jij) (DB := D.DiscPoints Jjl) (DC := D.DiscPoints Jlo)
    (DP := D.DiscPoints Jio) (F := D.TrianglePoints (fun _ _ _ _ => True) 0 M₁)
    (G := D.TrianglePoints (fun _ _ _ _ => True) 0 M₂)
    (L := D.TrianglePoints (fun _ _ _ _ => True) 0 M₃)
    (Q := D.TrianglePoints (fun _ _ _ _ => True) 0 M₄)
    (M := D.RectanglePoints Z A (-1) M)
    (fun x x' => D.hatDifferential_single_apply hij.ne x x')
    (fun y y' => D.hatDifferential_single_apply hjl.ne y y')
    (fun z z' => D.hatDifferential_single_apply hlo.ne z z')
    (fun v v' => D.hatDifferential_single_apply hio.ne v v') h₁ h₂ h₃ h₄ hH
    (K := fun x y z v => D.RectClass x y z v)
    (fun x y z v => D.associativityClass Z A Jij Jjl Jlo Jio M₁ M₂ M₃ M₄ M) fun x y z v k => ?_
  by_cases hk : D.IsCountedRectangle Z A 0 k
  · exact h x y z v k hk
  · have : IsEmpty {t // D.associativityClass Z A Jij Jjl Jlo Jio M₁ M₂ M₃ M₄ M t = k} :=
      ⟨fun t => hk (t.2 ▸ D.isCountedRectangle_associativityClass hZ hA hij hjl hlo t.1)⟩
    simp

end MultiDiagram

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {Z : Finset D.Surface}
  {A : ∀ a b, D.Generator a b → ℚ} {i j l o : Fin n} {μ : ℤ}
  {M : ∀ x y z v, D.RectClass (i := i) (j := j) (l := l) (o := o) x y z v → Type}

/-- **The counted rectangles are finitely many** in an admissible diagram, when the classes with
points are non-negative at the marked points, finitely many of them lie under each bound, and
each has finitely many points. -/
theorem finite_rectanglePoints (hadm : D.IsAdmissible) (hij : i < j) (hjl : j < l) (hlo : l < o)
    (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o)
    (hpos : ∀ R : D.RectClass x y z v, Nonempty (M x y z v R) →
      ∀ q ∈ Δ.marked, ∀ N, HasRectangleWinding q R N → 0 ≤ N)
    (hcls : ∀ b : ℕ, {R : D.RectClass x y z v | D.IsCountedRectangle Z A μ R ∧
      Nonempty (M x y z v R) ∧
      ∀ q ∈ Δ.marked, ∀ N, HasRectangleWinding q R N → N ≤ (b : ℤ)}.Finite)
    (hfin : ∀ R : D.RectClass x y z v, D.IsCountedRectangle Z A μ R → Finite (M x y z v R)) :
    Finite (D.RectanglePoints Z A μ M x y z v) := by
  obtain ⟨b, hb⟩ := Δ.exists_winding_bound_rectangle hadm hij.ne hjl.ne hlo.ne
    ((hij.trans hjl).trans hlo).ne x y z v
  have hle : ∀ R : D.RectClass x y z v, D.IsCountedRectangle Z A μ R → Nonempty (M x y z v R) →
      ∀ q ∈ Δ.marked, ∀ N, HasRectangleWinding q R N → N ≤ (b : ℤ) := by
    intro R hR hne q hq N hN
    obtain ⟨u, hu, rfl⟩ := exists_rectangleClassAt_eq standardHeights R
    have hiff : ∀ {p}, p ∉ (⋃ a, familySet D.curve a) → ∀ k,
        HasRectangleWinding p (rectangleClassAt standardHeights u hu) k ↔
          HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) k := fun hp _ =>
      hasRectangleWinding_rectangleClassAt_iff (D.notMem_circle hp i) (D.notMem_circle hp j)
        (D.notMem_circle hp l) (D.notMem_circle hp o) standardHeights hu
    have hoff := Δ.marked_finite_and_off.2
    exact hb _ _ u standardHeights hu (fun m => (hiff (D.w_notMem_familySet m) 0).1 (hR.1 m))
      (fun p hp k hk => hpos _ hne p hp k ((hiff (hoff p hp) k).2 hk)) q hq N
      ((hiff (hoff q hq) N).1 hN)
  have := (hcls b).to_subtype
  have (R : ↥{R : D.RectClass x y z v | D.IsCountedRectangle Z A μ R ∧
      Nonempty (M x y z v R) ∧
      ∀ q ∈ Δ.marked, ∀ N, HasRectangleWinding q R N → N ≤ (b : ℤ)}) :
      Finite (M x y z v R.1) := hfin R.1 R.2.1
  refine Finite.of_injective (β := Σ R : ↥{R : D.RectClass x y z v |
      D.IsCountedRectangle Z A μ R ∧ Nonempty (M x y z v R) ∧
      ∀ q ∈ Δ.marked, ∀ N, HasRectangleWinding q R N → N ≤ (b : ℤ)}, M x y z v R.1)
    (fun t => ⟨⟨t.1.1, t.1.2, ⟨t.2⟩, hle t.1.1 t.1.2 ⟨t.2⟩⟩, t.2⟩) ?_
  rintro ⟨⟨R, hR⟩, u⟩ ⟨⟨R', hR'⟩, u'⟩ h
  cases h
  rfl

/-- A map counting points of classes that are non-negative at the marked points does not raise
the levels, whatever the index. -/
theorem doesNotRaiseLevel_of_rectanglePoints (hZ : ∀ p ∈ Z, p ∉ ⋃ a, ⋃ c, range (D.curve a c))
    (hij : i < j) (hjl : j < l) (hlo : l < o)
    {H : ((D.Generator i j →₀ ZMod 2) ⊗[ZMod 2] (D.Generator j l →₀ ZMod 2)) ⊗[ZMod 2]
      (D.Generator l o →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator i o →₀ ZMod 2)}
    (hH : ∀ x y z v,
      H ((Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) ⊗ₜ Finsupp.single z 1) v =
        (Nat.card (D.RectanglePoints Z A μ M x y z v) : ZMod 2))
    (hpos : ∀ x y z v (R : D.RectClass x y z v), Nonempty (M x y z v R) →
      ∀ q ∈ Δ.marked, ∀ N, HasRectangleWinding q R N → 0 ≤ N) :
    DoesNotRaiseLevel
      (((Finsupp.basisSingleOne :
          Module.Basis (D.Generator i j) (ZMod 2) (D.Generator i j →₀ ZMod 2)).tensorProduct
        (Finsupp.basisSingleOne :
          Module.Basis (D.Generator j l) (ZMod 2) (D.Generator j l →₀ ZMod 2))).tensorProduct
        (Finsupp.basisSingleOne :
          Module.Basis (D.Generator l o) (ZMod 2) (D.Generator l o →₀ ZMod 2)))
      (tensorLevel (tensorLevel (A i j) (A j l)) (A l o)) (A i o) H := by
  rintro ⟨⟨x, y⟩, z⟩ v hv
  rw [Finsupp.mem_support_iff, Module.Basis.tensorProduct_apply,
    Module.Basis.tensorProduct_apply, Finsupp.coe_basisSingleOne, Finsupp.coe_basisSingleOne,
    Finsupp.coe_basisSingleOne, hH] at hv
  obtain ⟨⟨⟨R, _, _, N, hN, e⟩, t⟩⟩ : Nonempty (D.RectanglePoints Z A μ M x y z v) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hv (by simp)
  have hne : Nonempty (M x y z v R) := ⟨t⟩
  clear t
  obtain ⟨u, hu, rfl⟩ := exists_rectangleClassAt_eq standardHeights R
  have hiff : ∀ {p}, p ∉ (⋃ a, familySet D.curve a) → ∀ k,
      HasRectangleWinding p (rectangleClassAt standardHeights u hu) k ↔
        HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) k := fun hp _ =>
    hasRectangleWinding_rectangleClassAt_iff (D.notMem_circle hp i) (D.notMem_circle hp j)
      (D.notMem_circle hp l) (D.notMem_circle hp o) standardHeights hu
  change A i o v ≤ A i j x + A j l y + A l o z
  rw [← sub_nonneg, e]
  exact Finset.sum_nonneg fun p hp => Int.cast_nonneg <|
    Δ.winding_nonneg_of_rectangle hij.ne hjl.ne hlo.ne ((hij.trans hjl).trans hlo).ne
      standardHeights hu (fun q hq k hk => hpos x y z v _ hne q hq k
        ((hiff (Δ.marked_finite_and_off.2 q hq) k).2 hk))
      (hZ p hp) ((hiff (hZ p hp) _).1 (hN p hp))

/-- **Associativity up to filtered homotopy** from the ends of the spaces of rectangles. -/
theorem areFilteredHomotopic_of_ends (hZ : ∀ p ∈ Z, p ∉ ⋃ a, ⋃ c, range (D.curve a c))
    (hA : D.IsLevelSystem Z A) (hij : i < j) (hjl : j < l) (hlo : l < o)
    {Jij Jjl Jlo Jio : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {M₁ : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Type}
    {M₂ : ∀ x y v, D.TriClass (i := i) (j := l) (l := o) x y v → Type}
    {M₃ : ∀ x y v, D.TriClass (i := j) (j := l) (l := o) x y v → Type}
    {M₄ : ∀ x y v, D.TriClass (i := i) (j := j) (l := o) x y v → Type}
    [∀ x x', Finite (D.DiscPoints Jij (i := i) (j := j) x x')]
    [∀ y y', Finite (D.DiscPoints Jjl (i := j) (j := l) y y')]
    [∀ z z', Finite (D.DiscPoints Jlo (i := l) (j := o) z z')]
    [∀ v' v, Finite (D.DiscPoints Jio (i := i) (j := o) v' v)]
    [∀ x y w, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 M₁ x y w)]
    [∀ w z v, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 M₂ w z v)]
    [∀ y z u, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 M₃ y z u)]
    [∀ x u v, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 M₄ x u v)]
    [∀ x y z v, Finite (D.RectanglePoints Z A (-1) M x y z v)]
    {f₁ : (D.Generator i j →₀ ZMod 2) ⊗[ZMod 2] (D.Generator j l →₀ ZMod 2) →ₗ[ZMod 2]
      (D.Generator i l →₀ ZMod 2)}
    {f₂ : (D.Generator i l →₀ ZMod 2) ⊗[ZMod 2] (D.Generator l o →₀ ZMod 2) →ₗ[ZMod 2]
      (D.Generator i o →₀ ZMod 2)}
    {f₃ : (D.Generator j l →₀ ZMod 2) ⊗[ZMod 2] (D.Generator l o →₀ ZMod 2) →ₗ[ZMod 2]
      (D.Generator j o →₀ ZMod 2)}
    {f₄ : (D.Generator i j →₀ ZMod 2) ⊗[ZMod 2] (D.Generator j o →₀ ZMod 2) →ₗ[ZMod 2]
      (D.Generator i o →₀ ZMod 2)}
    (h₁ : ∀ x y w, f₁ (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) w =
      (Nat.card (D.TrianglePoints (fun _ _ _ _ => True) 0 M₁ x y w) : ZMod 2))
    (h₂ : ∀ w z v, f₂ (Finsupp.single w 1 ⊗ₜ Finsupp.single z 1) v =
      (Nat.card (D.TrianglePoints (fun _ _ _ _ => True) 0 M₂ w z v) : ZMod 2))
    (h₃ : ∀ y z u, f₃ (Finsupp.single y 1 ⊗ₜ Finsupp.single z 1) u =
      (Nat.card (D.TrianglePoints (fun _ _ _ _ => True) 0 M₃ y z u) : ZMod 2))
    (h₄ : ∀ x u v, f₄ (Finsupp.single x 1 ⊗ₜ Finsupp.single u 1) v =
      (Nat.card (D.TrianglePoints (fun _ _ _ _ => True) 0 M₄ x u v) : ZMod 2))
    (hpos : ∀ x y z v (R : D.RectClass x y z v), Nonempty (M x y z v R) →
      ∀ q ∈ Δ.marked, ∀ N, HasRectangleWinding q R N → 0 ≤ N)
    (h : ∀ x y z v (k : D.RectClass x y z v), D.IsCountedRectangle Z A 0 k →
      (Nat.card {t // D.associativityClass Z A Jij Jjl Jlo Jio M₁ M₂ M₃ M₄ M t = k} : ZMod 2) =
        0) :
    AreFilteredHomotopic
      (((Finsupp.basisSingleOne :
          Module.Basis (D.Generator i j) (ZMod 2) (D.Generator i j →₀ ZMod 2)).tensorProduct
        (Finsupp.basisSingleOne :
          Module.Basis (D.Generator j l) (ZMod 2) (D.Generator j l →₀ ZMod 2))).tensorProduct
        (Finsupp.basisSingleOne :
          Module.Basis (D.Generator l o) (ZMod 2) (D.Generator l o →₀ ZMod 2)))
      (tensorLevel (tensorLevel (A i j) (A j l)) (A l o)) (A i o)
      (tensorDifferential (tensorDifferential ((D.pair i j hij.ne).hatDifferential Jij)
        ((D.pair j l hjl.ne).hatDifferential Jjl)) ((D.pair l o hlo.ne).hatDifferential Jlo))
      ((D.pair i o ((hij.trans hjl).trans hlo).ne).hatDifferential Jio)
      (f₂ ∘ₗ f₁.rTensor _)
      ((f₄ ∘ₗ f₃.lTensor _) ∘ₗ (TensorProduct.assoc (ZMod 2) _ _ _).toLinearMap) := by
  have : Finite (D.Generator i o) := (D.pair i o ((hij.trans hjl).trans hlo).ne).finite_generator
  obtain ⟨H, hH⟩ := exists_linearMap_three fun x y z v =>
    (Nat.card (D.RectanglePoints Z A (-1) M x y z v) : ZMod 2)
  exact ⟨H, Δ.doesNotRaiseLevel_of_rectanglePoints hZ hij hjl hlo hH hpos,
    D.associativity_of_ends hZ hA hij hjl hlo h₁ h₂ h₃ h₄ hH h⟩

end MultiAnalyticData

end FloerAnalysis
