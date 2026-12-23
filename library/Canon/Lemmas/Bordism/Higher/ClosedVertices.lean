import Canon.Bordism.Higher.ClosedFramedManifold
import Canon.Lemmas.Bordism.Higher.ClosedFamilySimplex
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The closed framed manifolds in the framed bordisms form one component

Every closed framed manifold embeds between fixed intervals, so it is a vertex of the level
`(1, …, 1)` of the framed bordisms. Two vertices that are the same closed framed manifold lie in
one path component: each is joined to a vertex with a fixed embedding, by moving the embedding
linearly to one with values in further coordinates and moving the intervals linearly.

## Main results

* `HigherBord.exists_isClosedFramedManifold`
* `HigherBord.π₀_mk_eq_of_isClosedFramedManifold`
-/

open Bundle Set Function CategoryTheory Opposite Simplicial
open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

variable {n : ℕ}

/-- The inclusion of `ℝ^q` as the last coordinates of `ℝ^(R+q)`. -/
def lastBlock (R q : ℕ) : (Fin q → ℝ) →L[ℝ] (Fin (R + q) → ℝ) :=
  ContinuousLinearMap.pi (Fin.addCases (fun _ => 0) fun i => ContinuousLinearMap.proj i)

/-- The point of the last coordinates in `ℝ^(R+q) × ℝ^n`, at height zero. -/
def lastBlockProd (R q n : ℕ) : (Fin q → ℝ) →L[ℝ] (Fin (R + q) → ℝ) × (Fin n → ℝ) :=
  (lastBlock R q).prod 0

/-- The last coordinates of a mixture of a vector of the first and one of the last are those of
the latter. -/
theorem mix_natAdd {r R q : ℕ} (h : r ≤ R) (a b : ℝ) (v : (Fin r → ℝ) × (Fin n → ℝ))
    (w : Fin q → ℝ) (i : Fin q) :
    (a • padProd r (R + q) n v + b • lastBlockProd R q n w).1 (Fin.natAdd R i) = b * w i := by
  have hv : (padProd r (R + q) n v).1 (Fin.natAdd R i) = 0 := by
    have hi : ¬ ((Fin.natAdd R i : Fin (R + q)) : ℕ) < r := by simp only [Fin.val_natAdd]; omega
    change (if h : ((Fin.natAdd R i : Fin (R + q)) : ℕ) < r then
      ContinuousLinearMap.proj ⟨_, h⟩ else 0 : (Fin r → ℝ) →L[ℝ] ℝ) v.1 = 0
    rw [dif_neg hi]
    rfl
  simp [hv, lastBlockProd, lastBlock]

/-- A mixture, by a smooth transition in the time, of two tuples of intervals. -/
def mixIntervals {k : ℕ} (I I' : IntSimplex k 0) : IntSimplex k 1 where
  a j s := (1 - Real.smoothTransition (s.1 1)) * I.a j (ExtSimplex.vertex 0) +
    Real.smoothTransition (s.1 1) * I'.a j (ExtSimplex.vertex 0)
  b j s := (1 - Real.smoothTransition (s.1 1)) * I.b j (ExtSimplex.vertex 0) +
    Real.smoothTransition (s.1 1) * I'.b j (ExtSimplex.vertex 0)
  smooth_a j := ⟨fun x => (1 - Real.smoothTransition (x 1)) * I.a j (ExtSimplex.vertex 0) +
      Real.smoothTransition (x 1) * I'.a j (ExtSimplex.vertex 0), by
    have := Real.smoothTransition.contDiff (n := ⊤)
    fun_prop, fun _ => rfl⟩
  smooth_b j := ⟨fun x => (1 - Real.smoothTransition (x 1)) * I.b j (ExtSimplex.vertex 0) +
      Real.smoothTransition (x 1) * I'.b j (ExtSimplex.vertex 0), by
    have := Real.smoothTransition.contDiff (n := ⊤)
    fun_prop, fun _ => rfl⟩
  lt j s := by
    have h0 := Real.smoothTransition.nonneg (s.1 1)
    have h1 := Real.smoothTransition.le_one (s.1 1)
    have := I.lt j (ExtSimplex.vertex 0)
    have := I'.lt j (ExtSimplex.vertex 0)
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith
  a_mono i j h s := add_le_add
    (mul_le_mul_of_nonneg_left (I.a_mono i j h _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)))
    (mul_le_mul_of_nonneg_left (I'.a_mono i j h _) (Real.smoothTransition.nonneg _))
  b_mono i j h s := add_le_add
    (mul_le_mul_of_nonneg_left (I.b_mono i j h _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)))
    (mul_le_mul_of_nonneg_left (I'.b_mono i j h _) (Real.smoothTransition.nonneg _))

/-- The fixed pair of intervals around zero. -/
def aroundZero (_ : Fin n) : IntSimplex 1 0 :=
  IntSimplex.constPair 0 (-2) (-1) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

section Manifold

variable [NeZero n] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- The graph of a family does not change when the ambient space is enlarged. -/
theorem familyGraph_padProd {r R l : ℕ} (h : r ≤ R)
    (J : (Fin l → ℝ) → M → (Fin r → ℝ) × (Fin n → ℝ))
    (hJ : ∀ t, ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ (J t))
    (F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x) :
    familyGraph R (fun t x => padProd r R n (J t x)) F = familyGraph r J F := by
  refine congrArg range (funext fun q => ?_)
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · exact Prod.ext (extendZero_padCLM h _) rfl
  · refine Eq.trans ?_ (extendZeroProd_padProd h n _)
    exact congrArg (extendZeroProd R n)
      (mfderiv_padProd_comp R ((hJ q.1.1).mdifferentiableAt (by simp)) (F q.1.2 q.2))

variable [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}

/-- The data of a closed framed manifold determine its graph. -/
theorem PBordFrGamma.IsClosedFramedManifold.exists_familyGraph
    {p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op fun _ : Fin n => ⦋1⦌)) _⦋0⦌}
    (h : PBordFrGamma.IsClosedFramedManifold p M F) :
    ∃ (r : ℕ) (j : M → (Fin r → ℝ) × (Fin n → ℝ)),
      ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j ∧ Injective j ∧
      (∀ x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x)) ∧
      (∀ x i, (p.1.1 i).b 0 (ExtSimplex.vertex 0) < (j x).2 i ∧
        (j x).2 i < (p.1.1 i).a (Fin.last 1) (ExtSimplex.vertex 0)) ∧
      p.1.2 0 = familyGraph r (fun _ : Fin 0 → ℝ => j) F := by
  obtain ⟨-, -, r, j, hj, hinj, hd, hsupp, hbtw, hfr⟩ := h
  refine ⟨r, j, hj, hinj, hd, hbtw, ?_⟩
  have hpt : ∀ x, (familyPoint (fun _ : Fin 0 → ℝ => j) ((0 : Fin 0 → ℝ), x)).toInf =
      Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0) := fun x => by
    rw [familyPoint, ExtSimplex.eq_vertex_zero (timePoint (l := 0) 0)]
  have hmem : ∀ x v, (((familyPoint (fun _ : Fin 0 → ℝ => j) ((0 : Fin 0 → ℝ), x)).toInf,
      extendZeroProd r n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x (F x v))),
      (⟨PUnit.unit, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))) ∈ p.1.2 0 := fun x v => by
    rw [hpt]
    exact hfr x v
  ext ⟨⟨y, u⟩, ⟨ξ, v⟩⟩
  constructor
  · intro hz
    have hy : y ∈ GraphInf.support (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (p.1.2 0) := ⟨_, hz, rfl⟩
    obtain ⟨x, hx⟩ := hsupp.subset hy
    have hyx : (familyPoint (fun _ : Fin 0 → ℝ => j) ((0 : Fin 0 → ℝ), x)).toInf = y :=
      (hpt x).trans hx
    obtain ⟨ξ', V, T, hG⟩ := StableStrTuple.exists_linearEquiv_graph p 0 hy
    cases ξ
    cases ξ'
    obtain ⟨hu, huT⟩ := (hG u _).1 hz
    have hv := hmem x v
    rw [hyx] at hv
    obtain ⟨hu', huT'⟩ := (hG _ _).1 hv
    refine ⟨(((0 : Fin 0 → ℝ), x), v), Prod.ext (Prod.ext hyx ?_) rfl⟩
    exact (congrArg Subtype.val (T.injective
      (TotalSpace.mk_inj.1 (huT.symm.trans huT')))).symm
  · rintro ⟨⟨⟨t, x⟩, v'⟩, hq⟩
    obtain rfl : t = 0 := Subsingleton.elim _ _
    rw [← hq]
    exact hmem x v'

/-- A vertex whose graph is that of an embedding between its intervals is the closed framed
manifold. -/
theorem isClosedFramedManifold_of_familyGraph
    (hF : Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
      (⟨q.1, F q.1 q.2⟩ : TangentBundle (𝓡∂ n) M))
    {p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op fun _ : Fin n => ⦋1⦌)) _⦋0⦌} {r : ℕ}
    {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j) (hinj : Injective j)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x))
    (hbtw : ∀ x i, (p.1.1 i).b 0 (ExtSimplex.vertex 0) < (j x).2 i ∧
      (j x).2 i < (p.1.1 i).a (Fin.last 1) (ExtSimplex.vertex 0))
    (hp : p.1.2 0 = familyGraph r (fun _ : Fin 0 → ℝ => j) F) :
    PBordFrGamma.IsClosedFramedManifold p M F := by
  refine ⟨fun _ => rfl, hF, r, j, hj, hinj, hd, ?_, hbtw, fun x v => ?_⟩
  · rw [hp, support_familyGraph]
    ext y
    constructor
    · rintro ⟨⟨t, x⟩, rfl⟩
      exact ⟨x, congrArg (fun s => Total.toInf ((j x).1, (j x).2, s))
        (ExtSimplex.eq_vertex_zero (timePoint t)).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(0, x), congrArg (fun s => Total.toInf ((j x).1, (j x).2, s))
        (ExtSimplex.eq_vertex_zero (timePoint _))⟩
  · rw [hp]
    refine ⟨((0, x), v), ?_⟩
    show (((familyPoint (fun _ : Fin 0 → ℝ => j) (0, x)).toInf, _), _) = _
    rw [familyPoint, ExtSimplex.eq_vertex_zero (timePoint _)]
    rfl

variable (hF : Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
  (⟨q.1, F q.1 q.2⟩ : TangentBundle (𝓡∂ n) M))

omit [T2Space M] [SecondCountableTopology M] in
include hF in
/-- A family of embeddings of a framed manifold between intervals is a simplex of tuples with
one entry. -/
theorem exists_tuple_familyGraph {r l : ℕ} (I : ∀ _ : Fin n, IntSimplex 1 l)
    (J : (Fin l → ℝ) → M → (Fin r → ℝ) × (Fin n → ℝ))
    (hJ : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞
      (fun q : (Fin l → ℝ) × M => J q.1 q.2))
    (hinj : ∀ t, Injective (J t))
    (hd : ∀ t x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (J t) x))
    (hbdd : Bornology.IsBounded (range fun q : (Fin l → ℝ) × M => (J q.1 q.2).1))
    (hbtw : ∀ t x i, (I i).b 0 (timePoint t) < (J t x).2 i ∧
      (J t x).2 i < (I i).a (Fin.last 1) (timePoint t)) :
    ∃ γ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op fun _ : Fin n => ⦋1⦌)) _⦋l⦌,
      γ.1.1 = I ∧ γ.1.2 0 = familyGraph r J F := by
  obtain ⟨σ, hI, hG⟩ := exists_strSimplex_familyGraph I J hJ hinj hd hbdd hbtw F hF
  exact ⟨⟨(I, fun _ => familyGraph r J F), ⟨r, fun _ => ⟨σ, hI, hG⟩⟩,
    fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩, rfl, rfl⟩

include hF in
/-- A closed framed manifold given by an embedding in the last coordinates, at height zero. -/
theorem exists_vertex_lastBlock {R q : ℕ} {B : M → (Fin q → ℝ)}
    (hB : ContMDiff (𝓡∂ n) 𝓘(ℝ, Fin q → ℝ) ∞ B) (hinjB : Injective B)
    (hdB : ∀ x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, Fin q → ℝ) B x)) :
    ∃ p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op fun _ : Fin n => ⦋1⦌)) _⦋0⦌,
      p.1.1 = aroundZero ∧
      p.1.2 0 = familyGraph (R + q) (fun (_ : Fin 0 → ℝ) x => lastBlockProd R q n (B x)) F ∧
      PBordFrGamma.IsClosedFramedManifold p M F := by
  have hΛ : Injective (lastBlockProd R q n) := fun a b h => funext fun i => by
    simpa [lastBlockProd, lastBlock] using
      congrArg (fun v : (Fin (R + q) → ℝ) × (Fin n → ℝ) => v.1 (Fin.natAdd R i)) h
  let j : M → (Fin (R + q) → ℝ) × (Fin n → ℝ) := fun x => lastBlockProd R q n (B x)
  have hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin (R + q) → ℝ) × (Fin n → ℝ)) ∞ j :=
    (lastBlockProd R q n).contMDiff.comp hB
  have hd : ∀ x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin (R + q) → ℝ) × (Fin n → ℝ)) j x) :=
    fun x => by
    change Injective (mfderiv (𝓡∂ n) _ ((lastBlockProd R q n) ∘ B) x)
    rw [mfderiv_comp x ((lastBlockProd R q n).contMDiffAt (n := ∞) |>.mdifferentiableAt (by simp))
      (hB.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    exact hΛ.comp (hdB x)
  have hbtw : ∀ (_ : Fin 0 → ℝ) (x : M) (i : Fin n) (s : ExtSimplex 0),
      (aroundZero i).b 0 s < (j x).2 i ∧ (j x).2 i < (aroundZero i).a (Fin.last 1) s := by
    intro _ x i s
    simp [j, aroundZero, lastBlockProd, IntSimplex.constPair]
  obtain ⟨p, hI, hG⟩ := exists_tuple_familyGraph hF aroundZero (fun _ : Fin 0 → ℝ => j)
    (hj.comp contMDiff_snd) (fun _ => hΛ.comp hinjB) (fun _ => hd)
    (((isCompact_range (continuous_fst.comp hj.continuous)).isBounded).subset (by
      rintro _ ⟨q', rfl⟩
      exact ⟨q'.2, rfl⟩))
    fun t x i => hbtw t x i _
  refine ⟨p, hI, hG, isClosedFramedManifold_of_familyGraph hF hj (hΛ.comp hinjB) hd ?_ hG⟩
  rw [hI]
  exact fun x i => hbtw (0 : Fin 0 → ℝ) x i _

include hF in
/-- Every closed framed manifold is a vertex of the framed bordisms. -/
theorem exists_isClosedFramedManifold :
    ∃ p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op fun _ : Fin n => ⦋1⦌)) _⦋0⦌,
      PBordFrGamma.IsClosedFramedManifold p M F := by
  obtain ⟨q, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ n) (M := M)
  let L := EuclideanSpace.equiv (Fin q) ℝ
  obtain ⟨p, -, -, hp⟩ := exists_vertex_lastBlock hF (R := 0) (B := L ∘ e)
    (L.toContinuousLinearMap.contMDiff.comp he) (L.injective.comp hemb.injective) fun x => by
      rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt (he.mdifferentiableAt (by simp)),
        mfderiv_eq_fderiv, L.fderiv]
      exact L.injective.comp (hde x)
  exact ⟨p, hp⟩

/-- A vertex is joined to the one with the fixed embedding in further coordinates. -/
theorem PBordFrGamma.IsClosedFramedManifold.π₀_mk_eq_lastBlock
    {p₀ p₁ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op fun _ : Fin n => ⦋1⦌)) _⦋0⦌} {r R q : ℕ}
    (h : r ≤ R) {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j) (hinj : Injective j)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x))
    (hbtw : ∀ x i, (p₀.1.1 i).b 0 (ExtSimplex.vertex 0) < (j x).2 i ∧
      (j x).2 i < (p₀.1.1 i).a (Fin.last 1) (ExtSimplex.vertex 0))
    (hp₀ : p₀.1.2 0 = familyGraph r (fun _ : Fin 0 → ℝ => j) F) {B : M → (Fin q → ℝ)}
    (hB : ContMDiff (𝓡∂ n) 𝓘(ℝ, Fin q → ℝ) ∞ B) (hinjB : Injective B)
    (hdB : ∀ x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, Fin q → ℝ) B x))
    (hp₁I : p₁.1.1 = aroundZero)
    (hp₁ : p₁.1.2 0 = familyGraph (R + q) (fun (_ : Fin 0 → ℝ) x => lastBlockProd R q n (B x)) F)
    (hclosed : PBordFrGamma.IsClosedFramedManifold p₀ M F) :
    SSet.π₀.mk p₀ = SSet.π₀.mk p₁ := by
  let V := (Fin (R + q) → ℝ) × (Fin n → ℝ)
  let σ : ℝ → ℝ := Real.smoothTransition
  let Λ : ℝ → ((Fin r → ℝ) × (Fin n → ℝ)) × (Fin q → ℝ) →L[ℝ] V := fun a =>
    (1 - a) • ((padProd r (R + q) n).comp (ContinuousLinearMap.fst ℝ _ _)) +
      a • ((lastBlockProd R q n).comp (ContinuousLinearMap.snd ℝ _ _))
  let J : (Fin 1 → ℝ) → M → V := fun t x => Λ (σ (t 0)) (j x, B x)
  have hJx : ∀ t x, J t x =
      (1 - σ (t 0)) • padProd r (R + q) n (j x) + σ (t 0) • lastBlockProd R q n (B x) :=
    fun _ _ => rfl
  have hJ : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, V) ∞
      (fun z : (Fin 1 → ℝ) × M => J z.1 z.2) := by
    have hσ : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡∂ n)) 𝓘(ℝ, ℝ) ∞
        (fun z : (Fin 1 → ℝ) × M => σ (z.1 0)) :=
      (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin 1))).contMDiff.comp
        contMDiff_fst
    exact (contMDiff_const.sub hσ |>.smul
      ((padProd r (R + q) n).contMDiff.comp (hj.comp contMDiff_snd))).add
        (hσ.smul ((lastBlockProd R q n).contMDiff.comp (hB.comp contMDiff_snd)))
  -- injectivity, in both degrees
  have hkey : ∀ (a : ℝ) (u u' : ((Fin r → ℝ) × (Fin n → ℝ)) × (Fin q → ℝ)),
      Λ a u = Λ a u' → (a = 0 ∧ u.1 = u'.1) ∨ u.2 = u'.2 := by
    intro a u u' e
    by_cases ha : a = 0
    · subst ha
      refine Or.inl ⟨rfl, padProd_injective (h.trans (Nat.le_add_right R q)) n ?_⟩
      simpa [Λ] using e
    · refine Or.inr (funext fun i => mul_left_cancel₀ ha ?_)
      rw [← mix_natAdd h (1 - a) a u.1 u.2 i, ← mix_natAdd h (1 - a) a u'.1 u'.2 i]
      exact congrArg (fun v : V => v.1 (Fin.natAdd R i)) e
  have hinjJ : ∀ t, Injective (J t) := fun t x x' e => by
    rcases hkey _ (j x, B x) (j x', B x') e with ⟨-, h1⟩ | h1
    · exact hinj h1
    · exact hinjB h1
  have hdJ : ∀ t x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, V) (J t) x) := by
    intro t x
    have hjB : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ((Fin r → ℝ) × (Fin n → ℝ)) × (Fin q → ℝ))
        (fun y => (j y, B y)) x := (hj.prodMk_space hB).mdifferentiableAt (by simp)
    have hc : mfderiv (𝓡∂ n) 𝓘(ℝ, V) (J t) x = (Λ (σ (t 0))).comp
        (mfderiv (𝓡∂ n) 𝓘(ℝ, ((Fin r → ℝ) × (Fin n → ℝ)) × (Fin q → ℝ))
          (fun y => (j y, B y)) x) := by
      change mfderiv (𝓡∂ n) 𝓘(ℝ, V) ((Λ (σ (t 0))) ∘ fun y => (j y, B y)) x = _
      rw [mfderiv_comp x (Λ (σ (t 0))).differentiableAt.mdifferentiableAt hjB,
        mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      rfl
    rw [hc]
    intro v v' e
    have hf : ∀ w, (mfderiv (𝓡∂ n) 𝓘(ℝ, ((Fin r → ℝ) × (Fin n → ℝ)) × (Fin q → ℝ))
        (fun y => (j y, B y)) x w).1 = mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x w :=
      fun w => by
      have h2 := mfderiv_comp x ((ContinuousLinearMap.fst ℝ ((Fin r → ℝ) × (Fin n → ℝ))
        (Fin q → ℝ)).differentiableAt.mdifferentiableAt (x := (j x, B x))) hjB
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h2
      exact (congrArg (fun L => L w) h2).symm
    have hs : ∀ w, (mfderiv (𝓡∂ n) 𝓘(ℝ, ((Fin r → ℝ) × (Fin n → ℝ)) × (Fin q → ℝ))
        (fun y => (j y, B y)) x w).2 = mfderiv (𝓡∂ n) 𝓘(ℝ, Fin q → ℝ) B x w :=
      fun w => by
      have h2 := mfderiv_comp x ((ContinuousLinearMap.snd ℝ ((Fin r → ℝ) × (Fin n → ℝ))
        (Fin q → ℝ)).differentiableAt.mdifferentiableAt (x := (j x, B x))) hjB
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h2
      exact (congrArg (fun L => L w) h2).symm
    rcases hkey _ _ _ e with ⟨-, h1⟩ | h1
    · exact hd x ((hf v).symm.trans (h1.trans (hf v')))
    · exact hdB x ((hs v).symm.trans (h1.trans (hs v')))
  have hbdd : Bornology.IsBounded (range fun z : (Fin 1 → ℝ) × M => (J z.1 z.2).1) := by
    have hc : Continuous fun z : ℝ × M => ((1 - z.1) • padProd r (R + q) n (j z.2) +
        z.1 • lastBlockProd R q n (B z.2)).1 :=
      continuous_fst.comp (((continuous_const.sub continuous_fst).smul
        ((padProd r (R + q) n).continuous.comp (hj.continuous.comp continuous_snd))).add
          (continuous_fst.smul
            ((lastBlockProd R q n).continuous.comp (hB.continuous.comp continuous_snd))))
    refine (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_univ).image hc).isBounded.subset
      ?_
    rintro _ ⟨⟨t, x⟩, rfl⟩
    exact ⟨(σ (t 0), x), ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      trivial⟩, rfl⟩
  have hbtwJ : ∀ t x i,
      (mixIntervals (p₀.1.1 i) (aroundZero i)).b 0 (timePoint t) < (J t x).2 i ∧
      (J t x).2 i < (mixIntervals (p₀.1.1 i) (aroundZero i)).a (Fin.last 1) (timePoint t) := by
    intro t x i
    obtain ⟨h1, h2⟩ := hbtw x i
    have e : (timePoint t).1 1 = t 0 := rfl
    have eJ : (J t x).2 i = (1 - σ (t 0)) * (j x).2 i := by
      simp [hJx, lastBlockProd, padProd]
    have h0 := Real.smoothTransition.nonneg (t 0)
    have h3 := Real.smoothTransition.le_one (t 0)
    rw [eJ]
    constructor
    · simp only [mixIntervals, aroundZero, IntSimplex.constPair_b, e, Matrix.cons_val_zero, σ]
      rcases h0.eq_or_lt with h4 | h4
      · rw [← h4]
        linarith
      · nlinarith
    · simp only [mixIntervals, aroundZero, IntSimplex.constPair_a, e, σ]
      rcases h0.eq_or_lt with h4 | h4
      · rw [← h4]
        linarith
      · simp at h2 ⊢
        nlinarith
  obtain ⟨γ, hγI, hγG⟩ := exists_tuple_familyGraph hclosed.2.1
    (fun i => mixIntervals (p₀.1.1 i) (aroundZero i)) J hJ hinjJ hdJ hbdd hbtwJ
  have hface : ∀ (b : Fin 2) (j₀ : M → V) (I₀ : Fin n → IntSimplex 1 0) (c : ℝ),
      (ExtSimplex.vertex (l := 1) b).1 1 = c → (fun x => J (fun _ => c) x) = j₀ →
      (∀ i, (mixIntervals (p₀.1.1 i) (aroundZero i)).spatial (fun _ => b) = I₀ i) →
      (((γ.spatial fun _ : Fin (0 + 1) => b) :
        StableStrTuple (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n 1 (fun _ => 1) 0).1) =
        (I₀, fun _ => familyGraph (R + q) (fun _ : Fin 0 → ℝ => j₀) F) := by
    intro b j₀ I₀ c hb hj₀ hI₀
    refine Prod.ext (funext fun i => ?_) (funext fun β => ?_)
    · show (γ.1.1 i).spatial _ = _
      rw [hγI]
      exact hI₀ i
    · obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
      show GraphInf.map _ ⁻¹' γ.1.2 0 = _
      rw [hγG]
      ext ⟨⟨⟨u, w, s⟩, a⟩, z⟩
      have hmap : ExtSimplex.map (fun _ : Fin (0 + 1) => b) s = ExtSimplex.vertex b := by
        rw [ExtSimplex.eq_vertex_zero s, ExtSimplex.map_vertex]
      have hs : ∀ t' : Fin 0 → ℝ, timePoint t' = s := fun t' => by
        rw [ExtSimplex.eq_vertex_zero (timePoint t'), ExtSimplex.eq_vertex_zero s]
      have hb' : timePoint (fun _ : Fin 1 => c) = ExtSimplex.vertex b := by
        rw [← timePoint_tail (ExtSimplex.vertex b)]
        refine congrArg timePoint (funext fun k => ?_)
        obtain rfl : k = 0 := Subsingleton.elim _ _
        exact hb.symm
      subst hj₀
      constructor
      · rintro ⟨⟨⟨t, x⟩, v⟩, hq⟩
        have ht : t = fun _ => c := by
          have h1 : timePoint t = ExtSimplex.vertex b :=
            (congrArg (fun z' => z'.1.1.2.2) hq).trans hmap
          funext k
          obtain rfl : k = 0 := Subsingleton.elim _ _
          rw [← hb, ← h1]
          rfl
        subst ht
        refine ⟨((0, x), v), ?_⟩
        refine Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext ?_ (hs _))) ?_) ?_
        · exact (congrArg (fun z' => z'.1.1.1) hq :)
        · exact (congrArg (fun z' => z'.1.1.2.1) hq :)
        · exact (congrArg (fun z' => z'.1.2) hq :)
        · exact (congrArg (fun z' => z'.2) hq :)
      · rintro ⟨⟨⟨t', x⟩, v⟩, hq⟩
        refine ⟨((fun _ => c, x), v), ?_⟩
        refine Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext ?_ (hb'.trans hmap.symm))) ?_) ?_
        · exact (congrArg (fun z' => z'.1.1.1) hq :)
        · exact (congrArg (fun z' => z'.1.1.2.1) hq :)
        · exact (congrArg (fun z' => z'.1.2) hq :)
        · exact (congrArg (fun z' => z'.2) hq :)
  have hI : ∀ (b : Fin 2) (I₀ : Fin n → IntSimplex 1 0) (c : ℝ),
      (ExtSimplex.vertex (l := 1) b).1 1 = c →
      (∀ i (u v : ℝ), (1 - σ c) * u + σ c * v = u ∧ I₀ i = p₀.1.1 i ∨
        (1 - σ c) * u + σ c * v = v ∧ I₀ i = aroundZero i) →
      ∀ i, (mixIntervals (p₀.1.1 i) (aroundZero i)).spatial (fun _ : Fin (0 + 1) => b) = I₀ i := by
    intro b I₀ c hb hu i
    refine IntSimplex.ext (funext fun k => funext fun s => ?_)
      (funext fun k => funext fun s => ?_) <;>
    · obtain rfl := ExtSimplex.eq_vertex_zero s
      show _ + _ = _
      rw [show ExtSimplex.map (fun _ : Fin (0 + 1) => b) (ExtSimplex.vertex 0) =
        ExtSimplex.vertex b from ExtSimplex.map_vertex _ _, hb]
      rcases hu i _ _ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2] <;> exact e1
  have v0 : (ExtSimplex.vertex (l := 1) 0).1 1 = (0 : ℝ) := by simp [ExtSimplex.vertex]
  have v1 : (ExtSimplex.vertex (l := 1) 1).1 1 = (1 : ℝ) := by simp [ExtSimplex.vertex]
  have s0 : σ 0 = 0 := Real.smoothTransition.zero
  have s1 : σ 1 = 1 := Real.smoothTransition.one
  have e0 := hface 0 (fun x => padProd r (R + q) n (j x)) p₀.1.1 0 v0
    (funext fun x => by simp [hJx, s0])
    (hI 0 _ 0 v0 fun i u v => Or.inl ⟨by rw [s0]; ring, rfl⟩)
  have e1 := hface 1 (fun x => lastBlockProd R q n (B x)) aroundZero 1 v1
    (funext fun x => by simp [hJx, s1])
    (hI 1 _ 1 v1 fun i u v => Or.inr ⟨by rw [s1]; ring, rfl⟩)
  have hp₀' : p₀.1 = (p₀.1.1, fun _ => familyGraph (R + q)
      (fun _ : Fin 0 → ℝ => fun x => padProd r (R + q) n (j x)) F) :=
    Prod.ext rfl (funext fun β => by
      obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [hp₀]
      exact (familyGraph_padProd (h.trans (Nat.le_add_right R q)) _ (fun _ => hj) F).symm)
  have hp₁' : p₁.1 = (aroundZero, fun _ => familyGraph (R + q)
      (fun _ : Fin 0 → ℝ => fun x => lastBlockProd R q n (B x)) F) :=
    Prod.ext hp₁I (funext fun β => by
      obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact hp₁)
  have hδ : ∀ b : Fin 2, ∀ a : Fin (0 + 1),
      (SimplexCategory.δ b).toOrderHom a = b.succAbove 0 := fun b a => by
    rw [Fin.fin_one_eq_zero a]
    rfl
  refine SSet.π₀.sound (.mk γ ?_ ?_)
  · refine Subtype.ext ?_
    show (StableStrTuple.spatial _ γ).1 = _
    refine Eq.trans ?_ (e0.trans hp₀'.symm)
    exact congrArg (fun f => (StableStrTuple.spatial (m' := 0) f γ).1)
      (funext fun a => hδ 1 a)
  · refine Subtype.ext ?_
    show (StableStrTuple.spatial _ γ).1 = _
    refine Eq.trans ?_ (e1.trans hp₁'.symm)
    exact congrArg (fun f => (StableStrTuple.spatial (m' := 0) f γ).1)
      (funext fun a => hδ 0 a)

/-- Two vertices that are the same closed framed manifold lie in one component. -/
theorem π₀_mk_eq_of_isClosedFramedManifold
    {p p' : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op fun _ : Fin n => ⦋1⦌)) _⦋0⦌}
    (hp : PBordFrGamma.IsClosedFramedManifold p M F)
    (hp' : PBordFrGamma.IsClosedFramedManifold p' M F) :
    SSet.π₀.mk p = SSet.π₀.mk p' := by
  obtain ⟨r, j, hj, hinj, hd, hbtw, hG⟩ := hp.exists_familyGraph
  obtain ⟨r', j', hj', hinj', hd', hbtw', hG'⟩ := hp'.exists_familyGraph
  obtain ⟨q, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ n) (M := M)
  let L := EuclideanSpace.equiv (Fin q) ℝ
  have hB : ContMDiff (𝓡∂ n) 𝓘(ℝ, Fin q → ℝ) ∞ (L ∘ e) :=
    L.toContinuousLinearMap.contMDiff.comp he
  have hdB : ∀ x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, Fin q → ℝ) (L ∘ e) x) := fun x => by
    rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt (he.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, L.fderiv]
    exact L.injective.comp (hde x)
  have hiB := L.injective.comp hemb.injective
  obtain ⟨p₁, hI₁, hG₁, -⟩ := exists_vertex_lastBlock hp.2.1 (R := max r r') hB hiB hdB
  exact (PBordFrGamma.IsClosedFramedManifold.π₀_mk_eq_lastBlock (le_max_left r r') hj hinj hd
      hbtw hG hB hiB hdB hI₁ hG₁ hp).trans
    (PBordFrGamma.IsClosedFramedManifold.π₀_mk_eq_lastBlock (le_max_right r r') hj' hinj' hd'
      hbtw' hG' hB hiB hdB hI₁ hG₁ hp').symm

end Manifold

end HigherBord
