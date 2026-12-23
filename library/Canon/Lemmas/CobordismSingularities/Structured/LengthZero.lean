import Canon.CobordismSingularities.Structured.Bord
import Canon.Lemmas.CobordismSingularities.LengthZero

/-!
# Strata without corners and structured bordisms of length zero

A stratum without corners with a structure in a vector bundle is a tuple of disjoint bordisms
with a structure in that bundle.  So in length `0` a tuple of bordisms with structured
singularities is such a tuple, for the bundle of the shape, and nothing else.

## Main results

* `CobordismSingularities.isBundleGraph_zero_iff`: structures on parts without corners.
* `CobordismSingularities.isBundleStratum_zero_iff`: strata without corners.
* `CobordismSingularities.StructuredShape.isTuple_zero_iff`: the simplices of length `0`.
-/

open Bundle HigherBord

namespace CobordismSingularities

variable {r n j l m : ℕ} {K : Fin n → ℕ} {B : Type} [TopologicalSpace B] {E : B → Type}
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (n - j))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n - j))) E]

/-- A structure of a part without corners is a structure of a bordism in the bundle. -/
theorem isBundleGraph_zero_iff (σ : PBordSimplex r (n - j) n K l)
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)) :
    IsBundleGraph σ 0 G ↔
      ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin (n - j))) E r (n - j) n K l,
        τ.toPBordSimplex = σ ∧ τ.graphInf = G := by
  have hcb : cornerBundle σ.M 0 = verticalBundle σ.M :=
    Set.ext fun q => ⟨And.left, fun hq => ⟨hq, fun p hp => absurd hp (Nat.not_lt_zero _)⟩⟩
  constructor
  · rintro ⟨F, hF, hlin, rfl⟩
    choose a e he using fun x : σ.M => hlin x.1 x.2 fun p hp => absurd hp (Nat.not_lt_zero _)
    have hF' : ∀ q : verticalBundle σ.M, F ⟨q.1, hcb.symm ▸ q.2⟩ =
        TotalSpace.mk' (EuclideanSpace ℝ (Fin (n - j))) (a ⟨q.1.1, q.2.1⟩)
          (e ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) :=
      fun q => he ⟨q.1.1, q.2.1⟩ _ rfl
    have hm : Continuous fun q : verticalBundle σ.M =>
        (⟨q.1, hcb.symm ▸ q.2⟩ : cornerBundle σ.M 0) :=
      Continuous.subtype_mk continuous_subtype_val _
    have hc := (hF.comp hm).congr hF'
    have hbase : Continuous a :=
      ((FiberBundle.continuous_proj _ _).comp (hc.comp (Continuous.subtype_mk
        (continuous_subtype_val.prodMk continuous_const)
        fun x : σ.M => ⟨x.2, Submodule.zero_mem _⟩)))
    refine ⟨StrSimplex.ofContinuous σ a hbase e hc, rfl, ?_⟩
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨⟨q.1, hcb.symm ▸ q.2⟩, Prod.ext rfl (hF' q)⟩
    · rintro ⟨q, rfl⟩
      exact ⟨⟨q.1, q.2.1⟩, Prod.ext rfl (hF' ⟨q.1, q.2.1⟩).symm⟩
  · rintro ⟨τ, rfl, rfl⟩
    refine ⟨fun q => τ.total ⟨q.1, q.2.1⟩,
      τ.continuous_total.comp (Continuous.subtype_mk continuous_subtype_val _),
      fun x hx _ => ⟨τ.base ⟨x, hx⟩, τ.triv ⟨x, hx⟩, ?_⟩, ?_⟩
    · rintro ⟨⟨y, v⟩, hq⟩ rfl
      rfl
    · ext z
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨⟨q.1, hcb.symm ▸ q.2⟩, rfl⟩
      · rintro ⟨q, rfl⟩
        exact ⟨⟨q.1, q.2.1⟩, rfl⟩

/-- Strata without corners are the tuples of disjoint bordisms with a structure in the bundle. -/
theorem isBundleStratum_zero_iff (I : ∀ d : Fin n, IntSimplex (K d) l)
    (G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)) :
    IsBundleStratum 0 I G ↔
      (∃ r : ℕ, ∀ β : Fin m, ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin (n - j))) E r (n - j) n K l,
        τ.I = I ∧ τ.graphInf = G β) ∧
      Pairwise (Function.onFun Disjoint fun β =>
        GraphInf.support (EuclideanSpace ℝ (Fin (n - j))) E (G β)) := by
  constructor
  · rintro ⟨r, σ, hdisj, hσ⟩
    choose τ hτ hτG using fun β => (isBundleGraph_zero_iff _ _).1 (hσ β).2.2
    refine ⟨⟨r, fun β => ⟨τ β, (congrArg PBordSimplex.I (hτ β)).trans (hσ β).1, hτG β⟩⟩,
      fun β β' hne => ?_⟩
    rw [Function.onFun, GraphInf.support, GraphInf.support, ← hτG β, ← hτG β',
      StrSimplex.image_graphInf, StrSimplex.image_graphInf,
      Set.disjoint_image_iff Total.toInf_injective, hτ β, hτ β']
    exact hdisj hne
  · rintro ⟨⟨r, h⟩, hdisj⟩
    choose τ hI hG using h
    refine ⟨r, fun β => (τ β).toPBordSimplex, fun β β' hne => ?_, fun β => ⟨hI β,
      fun x _ p hp => absurd hp (Nat.not_lt_zero _),
      (isBundleGraph_zero_iff _ _).2 ⟨τ β, rfl, hG β⟩⟩⟩
    have hd := hdisj hne
    rw [Function.onFun, GraphInf.support, GraphInf.support, ← hG β, ← hG β',
      StrSimplex.image_graphInf, StrSimplex.image_graphInf,
      Set.disjoint_image_iff Total.toInf_injective] at hd
    exact hd

namespace StructuredShape

/-- In length `0` the conditions on tuples that do not ask anything of the links say that the
strata have no corners. -/
theorem isStratified_zero_iff (X : StructuredShape n 0) (I : ∀ d : Fin n, IntSimplex (K d) l)
    (G : ∀ i : Fin 1, Fin m → Set (X.Graph i l))
    (W : ∀ (i : Fin 0) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)) :
    X.IsStratified I G W ↔ IsBundleStratum 0 I (G 0) :=
  ⟨fun h => h.1 0, fun h =>
    ⟨fun i => by
      obtain rfl : i = 0 := Fin.eq_zero i
      exact h,
    fun i _ _ _ p hp => absurd
      (Or.inr ⟨Nat.zero_le p, by rw [Fin.eq_zero i]; exact one_dvd _⟩) hp,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩

/-- In length `0` the simplices of the bordisms are the strata without corners. -/
theorem isTuple_zero_iff (X : StructuredShape n 0) (I : ∀ d : Fin n, IntSimplex (K d) l)
    (G : ∀ i : Fin 1, Fin m → Set (X.Graph i l))
    (W : ∀ (i : Fin 0) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)) :
    X.IsTuple I G W ↔ IsBundleStratum 0 I (G 0) :=
  ⟨fun h => (X.isStratified_zero_iff I G W).1 h.isStratified,
    fun h => ((X.isStratified_zero_iff I G W).2 h).isTuple
      ⟨Nat.zero_le n, fun i => i.elim0, fun i => i.elim0⟩⟩

end StructuredShape

end CobordismSingularities
