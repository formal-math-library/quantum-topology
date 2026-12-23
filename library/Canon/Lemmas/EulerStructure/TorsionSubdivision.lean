/-
The torsion of an Euler structure under cellular subdivision.
-/
import Canon.Lemmas.CWComplex.CellCarrier
import Canon.Lemmas.CWComplex.ElementarySubdivision
import Canon.Lemmas.CWComplex.FilteredQuasiIso
import Canon.Lemmas.CWComplex.SubdivisionDimension
import Canon.Lemmas.EulerStructure.ElementaryStep
import Canon.Lemmas.EulerStructure.SubdivisionFamily
import Canon.Lemmas.EulerStructure.TorsionUnique

/-!
# The torsion of an Euler structure under cellular subdivision

Let `cw'` be a cellular subdivision of a finite CW structure `cw` of a space `X`.  The torsion
of an Euler structure of `cw` and a homology orientation of `X` is the torsion of the image of
the Euler structure among the Euler structures of `cw'`, with the same homology orientation.

The subdivision is reached from `cw` by elementary subdivisions, each of which subdivides cells
of one dimension only (`Topology.CWComplex.induction_elementary`).  Along an elementary
subdivision, a fundamental family of cells of the maximal abelian covering is refined by lifting
the new cells into the cells of the family that contain them, and the product of the torsion of
the twisted complex with the sign of the real one does not change
(`Topology.CWComplex.FundamentalFamily.IsTorsion.exists_of_elementary`).  The Euler structure of
a refined family is the image of the Euler structure of the family
(`Topology.CWComplex.IsEulerTorsion.IsFamilyOf.of_refines`).

## Main definitions

* `Topology.CWComplex.IsEulerTorsion.OfFamily p hp φ f ω t`: `t` is a value of the torsion
  computed with the fundamental family `f`.

## Main results

* `Topology.CWComplex.IsEulerTorsion.OfFamily.exists_of_isElementarySubdivision`,
  `Topology.CWComplex.IsEulerTorsion.OfFamily.exists_of_isSubdivision`: a value of the torsion
  computed with a fundamental family is a value computed with a refining family of a
  subdivision.
* `Topology.CWComplex.IsEulerTorsion.of_isSubdivisionImage`,
  `Topology.CWComplex.IsEulerTorsion.iff_of_isSubdivisionImage`: the torsion of an Euler
  structure is the torsion of its image in a subdivision.
-/

universe u v

open CategoryTheory AlgebraicTopology Set Metric

namespace Topology.CWComplex

section Ball

/-- The open unit ball is dense in the closed unit ball. -/
theorem dense_ball_closedBall (n : ℕ) :
    Dense {v : closedBall (0 : Fin n → ℝ) 1 | (v : Fin n → ℝ) ∈ ball 0 1} := by
  intro v
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  have h : (Subtype.val '' {v : closedBall (0 : Fin n → ℝ) 1 | (v : Fin n → ℝ) ∈ ball 0 1}) =
      ball (0 : Fin n → ℝ) 1 := by
    ext w
    exact ⟨fun ⟨v, hv, hvw⟩ => hvw ▸ hv, fun hw => ⟨⟨w, ball_subset_closedBall hw⟩, hw, rfl⟩⟩
  rw [h, closure_ball 0 one_ne_zero]
  exact v.2

/-- If a map of the closed ball into a Hausdorff space carries the open ball into the image of
a second closed ball, then it carries the closed ball into it. -/
theorem range_subset_range_of_image_ball_subset {E : Type*} [TopologicalSpace E] [T2Space E]
    {n k : ℕ} (g : C(closedBall (0 : Fin n → ℝ) 1, E)) (c : C(closedBall (0 : Fin k → ℝ) 1, E))
    (h : g '' {v | (v : Fin n → ℝ) ∈ ball 0 1} ⊆ c '' {v | (v : Fin k → ℝ) ∈ ball 0 1}) :
    range g ⊆ range c :=
  (g.continuous.range_subset_closure_image_dense (dense_ball_closedBall n)).trans
    (closure_minimal (h.trans (image_subset_range _ _)) (isCompact_range c.continuous).isClosed)

end Ball

section Glue

variable {X : Type u} [TopologicalSpace X] [T2Space X] {E : Type u} [TopologicalSpace E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {F : Type v} [Field F]

/-- The element `t` of the field `F` is a value of the torsion of the homology orientation `ω`
of the CW complex `X` computed with the fundamental family `f` of cells of the quotient covering
`p : E → X` of an action of `H₁(X)`: the condition of `IsEulerTorsion.OfCovering` for the given
family, without its Euler structure. -/
def IsEulerTorsion.OfFamily [cw : CWComplex (univ : Set X)] (p : C(E, X))
    (hp : IsAddQuotientCoveringMap p (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    (f : FundamentalFamily p) (ω : HomologyOrientation X) (t : F) : Prop :=
  ∃ (N : ℕ → ℕ) (ord : ∀ n, Fin (N n) ≃ cell (univ : Set X) n)
    (ε : ∀ n, cell (univ : Set X) n → ℤˣ)
    (cR : ∀ n, Module.Basis (Fin (N n)) ℝ
      ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (univ : Set X)).X n))
    (k : ℕ → ℕ)
    (hR : ∀ n, Module.Basis (Fin (k n)) ℝ
      ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) (univ : Set X)).homology n))
    (hS : ∀ n, Module.Basis (Fin (k n)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)))
    (m : ℕ) (t₀ : F),
    f.IsTorsion hp.toMultiplicative φ ε ord t₀ ∧
    (∀ n j, cR n j = (((ε n (ord n j) : ℤˣ) : ℤ) : ℝ) •
      RelCWComplex.cellClass ℝ (id : X → X) (univ : Set X) n (p.comp (f.lift n (ord n j)))) ∧
    (∀ n j, RelCWComplex.IsCellularRepresentative ℝ (id : X → X) n (hR n j) (hS n j)) ∧
    ω.IsPositive hS ∧
    (∀ n, N n ≠ 0 → n ∈ Finset.Iic m) ∧
    t = (SignType.sign (Torsion.signRefinedTorsion m _ cR hR) : F) * t₀

/-- A value of the torsion computed in a covering is a value computed with a fundamental family
of cells whose Euler structure is the given one. -/
theorem IsEulerTorsion.ofCovering_iff_exists_ofFamily [cw : CWComplex (univ : Set X)]
    [fin : Finite (univ : Set X)] (p : C(E, X))
    (hp : IsAddQuotientCoveringMap p (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    (e : EulerStructure X) (ω : HomologyOrientation X) (t : F) :
    IsEulerTorsion.OfCovering p hp φ e ω t ↔
      ∃ f : FundamentalFamily p, IsEulerTorsion.IsFamilyOf f e ∧
        IsEulerTorsion.OfFamily p hp φ f ω t :=
  ⟨fun ⟨f, N, ord, ε, cR, k, hR, hS, m, t₀, hfam, h⟩ =>
      ⟨f, hfam, N, ord, ε, cR, k, hR, hS, m, t₀, h⟩,
    fun ⟨f, hfam, N, ord, ε, cR, k, hR, hS, m, t₀, h⟩ =>
      ⟨f, N, ord, ε, cR, k, hR, hS, m, t₀, hfam, h⟩⟩

/-- **The torsion along an elementary subdivision.** Let `Z'` be an elementary subdivision of
the finite CW structure `Z` of `X`, and let `t` be a value of the torsion computed with a
fundamental family `f` of cells of `Z` in a covering of `X`. Then `Z'` has a fundamental family
of cells in the covering, each inside a cell of `f`, with which `t` is a value of the
torsion. -/
theorem IsEulerTorsion.OfFamily.exists_of_isElementarySubdivision
    {Z' Z : CWComplex (univ : Set X)}
    (finZ' : @RelCWComplex.Finite X _ univ ∅ (@instRelCWComplex X _ univ Z'))
    (finZ : @RelCWComplex.Finite X _ univ ∅ (@instRelCWComplex X _ univ Z)) {k : ℕ}
    (hZ : IsElementarySubdivision k Z' Z) {p : C(E, X)}
    (hp : IsAddQuotientCoveringMap p (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    (ω : HomologyOrientation X) {t : F} (f : FundamentalFamily (cw := Z) p)
    (h : IsEulerTorsion.OfFamily (cw := Z) p hp φ f ω t) :
    ∃ f' : FundamentalFamily (cw := Z') p,
      (∀ (n' : ℕ) (i' : Z'.cell n'), ∃ (n : ℕ) (i : Z.cell n),
        FundamentalFamily.lift (cw := Z') f' n' i' '' {v | (v : Fin n' → ℝ) ∈ ball 0 1} ⊆
          FundamentalFamily.lift (cw := Z) f n i '' {v | (v : Fin n → ℝ) ∈ ball 0 1}) ∧
      IsEulerTorsion.OfFamily (cw := Z') p hp φ f' ω t := by
  have hcov : IsCoveringMap p := FundamentalFamily.isCoveringMap (cw := Z) f
  have hE : T2Space E := t2Space_of_isCoveringMap hcov
  have hsk := hZ.skeletonLT_subset
  obtain ⟨u, hu, hmap, hcases⟩ := hZ
  -- the family of the subdivision: the old lifts, and lifts of the new cells inside the old
  have key : ∀ (n' : ℕ) (j : Z'.cell n'), ∃ g : C(closedBall (0 : Fin n' → ℝ) 1, E),
      (∀ v, p (g v) = Z'.map n' j v) ∧
      (∀ (hn : n' ≠ k) (i : Z.cell n'), j = u n' hn i →
        g = FundamentalFamily.lift (cw := Z) f n' i) ∧
      ((∃ (hn : n' ≠ k) (i : Z.cell n'), j = u n' hn i) ∨
        (n' ≤ k ∧ ∃ i : Z.cell k,
          range g ⊆ range (FundamentalFamily.lift (cw := Z) f k i) ∧
          g '' {v | (v : Fin n' → ℝ) ∈ ball 0 1} ⊆
            FundamentalFamily.lift (cw := Z) f k i '' {v | (v : Fin k → ℝ) ∈ ball 0 1})) := by
    intro n' j
    by_cases hj : ∃ (hn : n' ≠ k) (i : Z.cell n'), j = u n' hn i
    · obtain ⟨hn, i, rfl⟩ := hj
      refine ⟨FundamentalFamily.lift (cw := Z) f n' i, fun v => ?_, fun hn' i' hi' => ?_,
        Or.inl ⟨hn, i, rfl⟩⟩
      · rw [FundamentalFamily.apply_lift (cw := Z) f, hmap]
        rfl
      · rw [hu n' hn hi']
    · rcases hcases n' j with h1 | ⟨hle, i, hi⟩
      · exact absurd h1 hj
      · obtain ⟨g, hg, hgi⟩ := FundamentalFamily.exists_lift_subset (cw := Z) f hi
        exact ⟨g, hg, fun hn i' hi' => absurd ⟨hn, i', hi'⟩ hj, Or.inr ⟨hle, i,
          range_subset_range_of_image_ball_subset g _ hgi, hgi⟩⟩
  choose g hg hg1 hg2 using key
  let f' : FundamentalFamily (cw := Z') p := FundamentalFamily.mk (cw := Z') hcov g hg
  have hf' : ∀ n' j, FundamentalFamily.lift (cw := Z') f' n' j = g n' j := fun n' j => rfl
  have href : ∀ (n' : ℕ) (i' : Z'.cell n'), ∃ (n : ℕ) (i : Z.cell n),
      FundamentalFamily.lift (cw := Z') f' n' i' '' {v | (v : Fin n' → ℝ) ∈ ball 0 1} ⊆
        FundamentalFamily.lift (cw := Z) f n i '' {v | (v : Fin n → ℝ) ∈ ball 0 1} := by
    intro n' j
    rcases hg2 n' j with ⟨hn, i, hi⟩ | ⟨-, i, -, hi⟩
    · exact ⟨n', i, by rw [hf', hg1 n' j hn i hi]⟩
    · exact ⟨k, i, hi⟩
  refine ⟨f', href, ?_⟩
  obtain ⟨N, ord, ε, cR, K, hR, hS, m, t₀, htor, hcR, hrep, hω, hm, rfl⟩ := h
  have hset : ∀ n : ℕ, {v : closedBall (0 : Fin n → ℝ) 1 | (v : Fin n → ℝ) ∈ ball 0 1} =
      {v : closedBall (0 : Fin n → ℝ) 1 | ‖(v : Fin n → ℝ)‖ < 1} := fun n =>
    Set.ext fun v => mem_ball_zero_iff
  have hq : ∀ n : ℕ, MapsTo (ContinuousMap.id X)
      (@RelCWComplex.skeletonLT X _ _ univ ∅ (@instRelCWComplex X _ univ Z) n)
      (@RelCWComplex.skeletonLT X _ _ univ ∅ (@instRelCWComplex X _ univ Z') n) :=
    fun n x hx => hsk n hx
  have hqH : ∀ n, Function.Bijective
      (HomologicalComplex.homologyMap (singularChainMap ℤ (ContinuousMap.id X)) n).hom := by
    intro n
    rw [singularChainMap_id, HomologicalComplex.homologyMap_id]
    exact Function.bijective_id
  obtain ⟨N', ord', ε', cR', hR', t₀', htor', hcR', hhR', hm', hsign⟩ :=
    @FundamentalFamily.IsTorsion.exists_of_elementary E X X _ _ _ _ _ Z Z' finZ finZ'
      _ _ _ p p F _ hp.toMultiplicative hp.toMultiplicative φ (ContinuousMap.id X)
      (fun _ => rfl) hq hqH f f' k u hu (fun n hn i => hg1 n (u n hn i) hn i rfl)
      (fun n j => by
        rcases hg2 n j with h1 | ⟨hle, i, hr, hi⟩
        · exact Or.inl h1
        · exact Or.inr ⟨hle, i, hr, by rw [← hset, ← hset]; exact hi⟩)
      N ord ε cR hcR K hR m hm t₀ htor
  refine ⟨N', ord', ε', cR', K, hR', hS, m, t₀', htor', hcR', fun n j => ?_, hω, hm',
    hsign.symm⟩
  rw [hhR']
  exact @RelCWComplex.IsCellularRepresentative.homologyMap_filtered_id ℝ _ X X X _ _ _ _ _ Z Z'
    id id hq n _ _ (hrep n j)

/-- **The torsion along a subdivision.** Let `cw'` be a cellular subdivision of the finite CW
structure `cw` of `X`, and let `t` be a value of the torsion computed with a fundamental family
`f` of cells of `cw` in a covering of `X`. Then `cw'` has a fundamental family of cells in the
covering, each inside a cell of `f`, with which `t` is a value of the torsion. -/
theorem IsEulerTorsion.OfFamily.exists_of_isSubdivision {cw' cw : CWComplex (univ : Set X)}
    (fin' : @RelCWComplex.Finite X _ univ ∅ (@instRelCWComplex X _ univ cw'))
    (fin : @RelCWComplex.Finite X _ univ ∅ (@instRelCWComplex X _ univ cw))
    (hsub : IsSubdivision cw' cw) {p : C(E, X)}
    (hp : IsAddQuotientCoveringMap p (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    (ω : HomologyOrientation X) {t : F} (f : FundamentalFamily (cw := cw) p)
    (h : IsEulerTorsion.OfFamily (cw := cw) p hp φ f ω t) :
    ∃ f' : FundamentalFamily (cw := cw') p,
      (∀ (n' : ℕ) (i' : cw'.cell n'), ∃ (n : ℕ) (i : cw.cell n),
        FundamentalFamily.lift (cw := cw') f' n' i' '' {v | (v : Fin n' → ℝ) ∈ ball 0 1} ⊆
          FundamentalFamily.lift (cw := cw) f n i '' {v | (v : Fin n → ℝ) ∈ ball 0 1}) ∧
      IsEulerTorsion.OfFamily (cw := cw') p hp φ f' ω t := by
  refine induction_elementary fin' fin hsub (fun n' i' n i h => hsub.dim_le fin' h)
    (fun Z _ => ∃ fZ : FundamentalFamily (cw := Z) p,
      (∀ (n' : ℕ) (i' : Z.cell n'), ∃ (n : ℕ) (i : cw.cell n),
        FundamentalFamily.lift (cw := Z) fZ n' i' '' {v | (v : Fin n' → ℝ) ∈ ball 0 1} ⊆
          FundamentalFamily.lift (cw := cw) f n i '' {v | (v : Fin n → ℝ) ∈ ball 0 1}) ∧
      IsEulerTorsion.OfFamily (cw := Z) p hp φ fZ ω t)
    ⟨f, fun n i => ⟨n, i, subset_rfl⟩, h⟩ ?_
  rintro Z Z' finZ finZ' k hZ ⟨fZ, href, hfZ⟩
  obtain ⟨fZ', href', hfZ'⟩ :=
    IsEulerTorsion.OfFamily.exists_of_isElementarySubdivision finZ' finZ hZ hp φ ω fZ hfZ
  refine ⟨fZ', fun n' i' => ?_, hfZ'⟩
  obtain ⟨n₁, i₁, h₁⟩ := href' n' i'
  obtain ⟨n, i, h₂⟩ := href n₁ i₁
  exact ⟨n, i, h₁.trans h₂⟩

end Glue

section Subdivision

variable {X : Type u} [TopologicalSpace X] [T2Space X] {F : Type v} [Field F]
  {cw' cw : CWComplex (univ : Set X)}
  {fin' : @RelCWComplex.Finite X _ univ ∅ (@instRelCWComplex X _ univ cw')}
  {fin : @RelCWComplex.Finite X _ univ ∅ (@instRelCWComplex X _ univ cw)}
  {φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F}
  {e : EulerStructure X (cw := cw) (fin := fin)} {e' : EulerStructure X (cw := cw') (fin := fin')}
  {ω : HomologyOrientation X}

/-- **The torsion of the image of an Euler structure in a subdivision.** Let `cw'` be a cellular
subdivision of the finite CW structure `cw` of `X`, and let the Euler structure `e'` of `cw'` be
the image of the Euler structure `e` of `cw`. Then every value of the torsion of `e` and the
homology orientation `ω`, computed in `cw`, is a value of the torsion of `e'` and `ω`, computed
in `cw'`. -/
theorem IsEulerTorsion.of_isSubdivisionImage {t : F}
    (he : EulerStructure.IsSubdivisionImage e e')
    (h : IsEulerTorsion (cw := cw) (fin := fin) φ e ω t) :
    IsEulerTorsion (cw := cw') (fin := fin') φ e' ω t := by
  obtain ⟨E, _, _, p, hp, hc⟩ := h
  obtain ⟨f, hfam, hf⟩ :=
    (IsEulerTorsion.ofCovering_iff_exists_ofFamily (cw := cw) (fin := fin) p hp.1 φ e ω t).1 hc
  obtain ⟨f', href, hf'⟩ :=
    IsEulerTorsion.OfFamily.exists_of_isSubdivision fin' fin he.1 hp.1 φ ω f hf
  exact ⟨E, _, _, p, hp,
    (IsEulerTorsion.ofCovering_iff_exists_ofFamily (cw := cw') (fin := fin') p hp.1 φ e' ω t).2
      ⟨f', IsEulerTorsion.IsFamilyOf.of_refines hp href hfam he, hf'⟩⟩

/-- **Invariance of the torsion under subdivision.** Let `cw'` be a cellular subdivision of the
finite CW structure `cw` of the connected space `X`, and let the Euler structure `e'` of `cw'`
be the image of the Euler structure `e` of `cw`. Then the torsions of `e'` and of `e`, with the
same homology orientation, computed in `cw'` and in `cw`, have the same values. -/
theorem IsEulerTorsion.iff_of_isSubdivisionImage [ConnectedSpace X]
    (he : EulerStructure.IsSubdivisionImage e e') (t : F) :
    IsEulerTorsion (cw := cw') (fin := fin') φ e' ω t ↔
      IsEulerTorsion (cw := cw) (fin := fin) φ e ω t := by
  refine ⟨fun h' => ?_, IsEulerTorsion.of_isSubdivisionImage he⟩
  obtain ⟨t₁, ht₁, -⟩ := IsEulerTorsion.existsUnique (cw := cw) (fin := fin) φ e ω
  rwa [IsEulerTorsion.unique (cw := cw') (fin := fin') h'
    (IsEulerTorsion.of_isSubdivisionImage he ht₁)]

end Subdivision

end Topology.CWComplex
