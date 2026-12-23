/-
The theorem on triangles and associativity from the parities of the ends of the moduli spaces.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Assembly.Core
import Canon.Lemmas.FloerAnalysis.TRI.FilteredCounts
import Canon.Lemmas.FloerAnalysis.TRI.FiniteDomains
import Canon.Lemmas.FloerAnalysis.TRI.Levels
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedAssociativity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassFinite

/-!
# Triangles and associativity from parities

Levels exist by linear algebra.  The rigid triangles are finite in number when each class of
index zero has finitely many, as the diagram is admissible.  The identities hold when the ends of
three kinds of spaces are evenly many: of triangles of index one, of triangles of index zero with
a parameter between two families, and of rectangles of index zero (Ozsváth and Szabó,
Theorem 8.12, Proposition 8.13, Theorem 8.16).

## Main definitions

* `FloerAnalysis.MultiAnalyticData.HasEvenHomotopyEnds`, `HasEvenAssociativityEnds`: the second and
  the third parity.  The first is `FloerAnalysis.MultiAnalyticData.HasEvenBreakings`.

## Main results

* `FloerAnalysis.MultiAnalyticData.triangles_and_associativity_of_parities`: the theorem from
  generic sets of paths and families with these properties.
-/

noncomputable section

open scoped Manifold TensorProduct
open HeegaardFloer Set

namespace FloerAnalysis

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)

/-- There are spaces with a parameter between the families `K` and `K'` with evenly many ends in
every class of index zero. -/
def HasEvenHomotopyEnds (J : Fin n → Fin n → D.PathOn) (i j l : Fin n) (K K' : D.FamilyOn) :
    Prop :=
  ∃ M : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Type,
    (∀ x y v, Finite (D.TrianglePoints (fun _ _ _ _ => True) (-1) M x y v)) ∧
    (∀ x y v (ψ : D.TriClass x y v), Nonempty (M x y v ψ) →
      ∀ q ∈ Δ.marked, ∀ m, IsTriangleMultiplicity q ψ m → 0 ≤ m) ∧
    ∀ x y v (k : D.TriClass x y v), IsWFreeTriangle D.w k →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0 →
      (Nat.card {t // D.homotopyEndClass (J i j) (J j l) (J i l) (fun _ _ _ _ => True)
        (M₀ := D.ModuliPoints K) (M₁ := D.ModuliPoints K') (M := M) t = k} : ZMod 2) = 0

/-- There are spaces of rectangles with evenly many ends in every counted class of index zero,
for the families `K₁, K₂, K₃, K₄` of the four triples of `i, j, l, o`. -/
def HasEvenAssociativityEnds (Z : Finset D.Surface) (A : ∀ a b, D.Generator a b → ℚ)
    (J : Fin n → Fin n → D.PathOn) (i j l o : Fin n) (K₁ K₂ K₃ K₄ : D.FamilyOn) : Prop :=
  ∃ M : ∀ x y z v, D.RectClass (i := i) (j := j) (l := l) (o := o) x y z v → Type,
    (∀ x y z v, Finite (D.RectanglePoints Z A (-1) M x y z v)) ∧
    (∀ x y z v (R : D.RectClass x y z v), Nonempty (M x y z v R) →
      ∀ q ∈ Δ.marked, ∀ N, HasRectangleWinding q R N → 0 ≤ N) ∧
    ∀ x y z v (k : D.RectClass x y z v), D.IsCountedRectangle Z A 0 k →
      (Nat.card {t // D.associativityClass Z A (J i j) (J j l) (J l o) (J i o)
        (D.ModuliPoints K₁) (D.ModuliPoints K₂) (D.ModuliPoints K₃) (D.ModuliPoints K₄) M t =
          k} : ZMod 2) = 0

variable {Δ} {J : Fin n → Fin n → D.PathOn} {i j l : Fin n} {T : ℝ} {K : D.FamilyOn}

/-- The counted rigid triangles of a family are finitely many. -/
theorem finite_moduliPoints (hadm : D.IsAdmissible) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i j))
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J j l))
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J i l))
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K)
    (h : HasEvenBreakings J i j l K) (x : D.Generator i j) (y : D.Generator j l)
    (v : D.Generator i l) :
    Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 (D.ModuliPoints K) x y v) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨b, hb⟩ := Δ.exists_multiplicity_bound_triangle hadm hij hjl hil x y v
  exact Δ.finite_trianglePoints x y v ⟨b, fun ψ hψ _ h0 => hb ψ hψ h0⟩
    (fun ψ hψ => Δ.multiplicity_nonneg_of_trianglePoint hfam ψ hψ)
    (fun b => (Δ.finite_triangleClasses G hij hjl hil hab hbc hac hfam x y v b).subset
      fun ψ hψ => ⟨hψ.1, hψ.2.2.2.1, hψ.2.2.2.2⟩)
    fun ψ hw hμ _ => h.1 x y v ψ hw hμ

/-- The rigid triangles are finitely many when the counted points are, whatever the three
points: off the intersections of the tori there are none. -/
theorem finite_rigidTriangles
    [∀ x y v, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 (D.ModuliPoints K)
      (i := i) (j := j) (l := l) x y v)]
    (x y v : SymmetricProductSpace D.Surface D.d) :
    (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
      x y v).Finite := by
  rcases (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
    x y v).eq_empty_or_nonempty with h | ⟨u₀, ψ₀, -, -, ⟨hW, -, -⟩⟩
  · exact h ▸ finite_empty
  have he : ∀ c : ℂ, ‖c‖ = 1 → c ∈ Metric.closedBall (0 : ℂ) 1 := fun c hc => by
    simp [hc]
  have hI : ‖(-Complex.I : ℂ)‖ = 1 := by simp
  obtain ⟨h₁, h₂, h₃, ha, hb, hc⟩ := hW
  have hx : x ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j) :=
    h₁ ⟨_, he _ hI⟩ rfl ▸ ⟨ha ⟨_, he _ hI⟩ hI (by simp), hb ⟨_, he _ hI⟩ hI (by simp) (by simp)⟩
  have hy : y ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l) :=
    h₂ ⟨-1, he _ (by simp)⟩ rfl ▸ ⟨hb ⟨-1, he _ (by simp)⟩ (by simp) (by simp) (by simp),
      hc ⟨-1, he _ (by simp)⟩ (by simp) (by simp) (by simp)⟩
  have hv : v ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve l) :=
    h₃ ⟨Complex.I, he _ (by simp)⟩ rfl ▸ ⟨ha ⟨Complex.I, he _ (by simp)⟩ (by simp) (by simp),
      hc ⟨Complex.I, he _ (by simp)⟩ (by simp) (by simp) (by simp)⟩
  refine (finite_range fun t : D.TrianglePoints (fun _ _ _ _ => True) 0 (D.ModuliPoints K)
      (i := i) (j := j) (l := l) ⟨x, hx⟩ ⟨y, hy⟩ ⟨v, hv⟩ =>
    (t.2.1 : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))).subset ?_
  rintro u ⟨ψ, hw, hμ, hu⟩
  exact ⟨⟨⟨ψ, hw, (hμ 0).2 rfl, trivial⟩, u, hu⟩, rfl⟩

end MultiAnalyticData

/-- **Triangles and associativity from parities.**  The theorem holds once there are generic sets
of paths with finitely many counted discs and, given these, generic sets of families with the
three parities. -/
theorem MultiAnalyticData.triangles_and_associativity_of_parities {D : MultiDiagram 4}
    (Δ : MultiAnalyticData D) {z : Finset D.Surface}
    (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (D.curve i c)) (hadm : D.IsAdmissible)
    (hvanish : ∀ φ, D.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0)
    {P : Fin 4 → Fin 4 → D.PathOn → Prop}
    (hP : ∀ i j, i < j → HoldsForGenericPath (a := range ∘ D.curve i) (b := range ∘ D.curve j)
      (B := Δ.marked) (V := Δ.nearDiagonal) (g := Δ.metric)
      (Δ.exists_isNearlySymmetric.imp fun _ h => h i j) (P i j))
    {F : (Fin 4 → Fin 4 → D.PathOn) → Fin 4 → Fin 4 → Fin 4 → D.FamilyOn → Prop}
    (hF : ∀ J, (∀ i j, i < j → P i j (J i j)) → ∀ i j l, i < j → j < l →
      HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) (F J i j l))
    (hdisc : ∀ i j (P' : D.PathOn), i < j → P i j P' →
      ∀ x y : D.Generator i j, Finite (D.DiscPoints P' x y))
    (hbreak : ∀ J, (∀ i j, i < j → P i j (J i j)) → ∀ i j l, i < j → j < l → ∀ K,
      F J i j l K → HasEvenBreakings J i j l K)
    (hhom : ∀ J, (∀ i j, i < j → P i j (J i j)) → ∀ i j l, i < j → j < l → ∀ K K',
      F J i j l K → F J i j l K' → Δ.HasEvenHomotopyEnds J i j l K K')
    (hassoc : ∀ J, (∀ i j, i < j → P i j (J i j)) → ∀ A, D.IsLevelSystem z A →
      ∀ i j l o, i < j → j < l → l < o → ∀ K₁ K₂ K₃ K₄, F J i j l K₁ → F J i l o K₂ →
        F J j l o K₃ → F J i j o K₄ → Δ.HasEvenAssociativityEnds z A J i j l o K₁ K₂ K₃ K₄) :
    (∃ A, D.IsLevelSystem z A) ∧
      (∀ A A', D.IsLevelSystem z A → (D.IsLevelSystem z A' ↔ D.IsLevelShift (A' - A))) ∧
      Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun K K' =>
        ∀ A, D.IsLevelSystem z A →
        let f := fun i j l L =>
          triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w L
        let d := fun i j (h : i < j) => (D.pair i j h.ne).hatDifferential (J i j)
        let e := fun i j : Fin 4 => (Finsupp.basisSingleOne :
          Module.Basis (D.Generator i j) (ZMod 2) (D.Generator i j →₀ ZMod 2))
        (∀ i j l (hij : i < j) (hjl : j < l),
          (∀ x y v, (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j)
            (range ∘ D.curve l) D.w (K i j l) x y v).Finite) ∧
          IsFilteredChainMap ((e i j).tensorProduct (e j l)) (tensorLevel (A i j) (A j l)) (A i l)
            (tensorDifferential (d i j hij) (d j l hjl)) (d i l (hij.trans hjl))
            (f i j l (K i j l)) ∧
          AreFilteredHomotopic ((e i j).tensorProduct (e j l)) (tensorLevel (A i j) (A j l)) (A i l)
            (tensorDifferential (d i j hij) (d j l hjl)) (d i l (hij.trans hjl))
            (f i j l (K i j l)) (f i j l (K' i j l))) ∧
        ∀ i j l m (hij : i < j) (hjl : j < l) (hlm : l < m),
          AreFilteredHomotopic (((e i j).tensorProduct (e j l)).tensorProduct (e l m))
            (tensorLevel (tensorLevel (A i j) (A j l)) (A l m)) (A i m)
            (tensorDifferential (tensorDifferential (d i j hij) (d j l hjl)) (d l m hlm))
            (d i m ((hij.trans hjl).trans hlm))
            (f i l m (K i l m) ∘ₗ (f i j l (K i j l)).rTensor _)
            ((f i j m (K i j m) ∘ₗ (f j l m (K j l m)).lTensor _) ∘ₗ
              (TensorProduct.assoc (ZMod 2) _ _ _).toLinearMap) := by
  refine ⟨D.exists_isLevelSystem hz hvanish,
    fun A A' hA => D.isLevelSystem_iff_isLevelShift_sub hz hA A',
    fun i j J => P i j J ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J,
    fun i j hij => ?_, fun J hJ => ?_⟩
  · obtain ⟨G, hGδ, hd, hG⟩ := hP i j hij
    exact ⟨G, hGδ, hd, fun J hJ => ⟨hG J hJ, J.2.1⟩⟩
  have hJ' : ∀ i j, i < j → P i j (J i j) := fun i j h => (hJ i j h).1
  refine ⟨fun i j l K => F J i j l K ∧ ∃ T, IsTriangleFamily (range ∘ D.curve i)
    (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l)
    (J i l) T K, fun i j l hij hjl T hT => ?_, fun K K' hK hK' A hA => ?_⟩
  · obtain ⟨hex, G, hGδ, hd, hG⟩ := hF J hJ' i j l hij hjl T hT
    exact ⟨hex, G, hGδ, hd, fun L hL => ⟨hG L hL, T, L.2⟩⟩
  have hfin : ∀ i j l (hij : i < j) (hjl : j < l), ∀ L, F J i j l L →
      (∃ T, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T L) →
      ∀ x y v, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 (D.ModuliPoints L)
        (i := i) (j := j) (l := l) x y v) := fun i j l hij hjl L hL hfam =>
    hfam.elim fun T h => finite_moduliPoints hadm hij.ne hjl.ne (hij.trans hjl).ne
      (hJ i j hij).2 (hJ j l hjl).2 (hJ i l (hij.trans hjl)).2 h
      (hbreak J hJ' i j l hij hjl L hL)
  have hd : ∀ {i j} (h : i < j), ∀ x y, Finite (D.DiscPoints (J i j) (i := i) (j := j) x y) :=
    fun h => hdisc _ _ _ h (hJ' _ _ h)
  refine ⟨fun i j l hij hjl => ?_, fun i j l m hij hjl hlm => ?_⟩
  · obtain ⟨hK₁, T, hfam⟩ := hK i j l hij hjl
    obtain ⟨hK₂, hfam'⟩ := hK' i j l hij hjl
    have := hfin i j l hij hjl _ hK₁ ⟨T, hfam⟩
    have := hfin i j l hij hjl _ hK₂ hfam'
    have := hd hij
    have := hd hjl
    have := hd (hij.trans hjl)
    refine ⟨fun x y v => finite_rigidTriangles x y v, ?_, ?_⟩
    · exact Δ.isFilteredChainMap_of_ends hz hA hij hjl D.isSpliceInvariant_true
        (D.triangleMap_eq_natCard (K i j l) hij.ne hjl.ne (hij.trans hjl).ne)
        (fun x y v ψ h => Δ.multiplicity_nonneg_of_trianglePoint hfam ψ h)
        fun x y v k hw hμ _ => (hbreak J hJ' i j l hij hjl _ hK₁).2 x y v k hw hμ
    · obtain ⟨M, hM, hpos, heven⟩ := hhom J hJ' i j l hij hjl _ _ hK₁ hK₂
      exact Δ.areFilteredHomotopic_of_homotopyEnds hz hA hij hjl D.isSpliceInvariant_true
        (D.triangleMap_eq_natCard (K i j l) hij.ne hjl.ne (hij.trans hjl).ne)
        (D.triangleMap_eq_natCard (K' i j l) hij.ne hjl.ne (hij.trans hjl).ne)
        hpos fun x y v k hw hμ _ => heven x y v k hw hμ
  · have hil := hij.trans hjl
    have hjm := hjl.trans hlm
    obtain ⟨h₁, hf₁⟩ := hK i j l hij hjl
    obtain ⟨h₂, hf₂⟩ := hK i l m hil hlm
    obtain ⟨h₃, hf₃⟩ := hK j l m hjl hlm
    obtain ⟨h₄, hf₄⟩ := hK i j m hij hjm
    have := hfin i j l hij hjl _ h₁ hf₁
    have := hfin i l m hil hlm _ h₂ hf₂
    have := hfin j l m hjl hlm _ h₃ hf₃
    have := hfin i j m hij hjm _ h₄ hf₄
    have := hd hij
    have := hd hjl
    have := hd hlm
    have := hd (hil.trans hlm)
    obtain ⟨M, hM, hpos, heven⟩ :=
      hassoc J hJ' A hA i j l m hij hjl hlm _ _ _ _ h₁ h₂ h₃ h₄
    exact Δ.areFilteredHomotopic_of_ends hz hA hij hjl hlm
      (D.triangleMap_eq_natCard (K i j l) hij.ne hjl.ne hil.ne)
      (D.triangleMap_eq_natCard (K i l m) hil.ne hlm.ne (hil.trans hlm).ne)
      (D.triangleMap_eq_natCard (K j l m) hjl.ne hlm.ne hjm.ne)
      (D.triangleMap_eq_natCard (K i j m) hij.ne hjm.ne (hij.trans hjm).ne)
      hpos heven

end FloerAnalysis
