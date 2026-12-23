/-
Tests for the alternating sums of surgeries, the three filtrations and the finite type
invariants of integral homology 3-spheres.
-/
import Canon.HomologySphere.FiniteType
import Canon.Manifold3.FiniteType.Sanity
import Canon.Lemmas.Clasper.YHomology
import Canon.Lemmas.Manifold3.AlgebraicallySplitFiltration

/-!
# Tests for alternating sums of surgeries and finite type invariants

* Alternating sums: the link without components gives the class of the manifold, a knot gives
  the class of the manifold minus the class of the surgered one; the sum is unique and exists
  only in a homology sphere; for the great circle of the 3-sphere with framing `±1` it is `0`,
  with framing `0` there is none, and a framed knot of the 3-sphere has one exactly when it is
  unit-framed; for the trefoil with framing `1` it is the class of the 3-sphere minus another
  class; the augmentation kills the alternating sums of non-empty links; the splitting
  recursion `[M, L] = [M, L - K] - [M_K, L - K]` holds, `K` being the last component.
* Alternating sums of links with several components: an algebraically split link of the
  3-sphere has one exactly when it is unit-framed, and a framed link of the 3-sphere that has
  one is unit-framed; the Borromean rings with framings `±1` have one, a member of the term of
  index `3` of the algebraically split filtration; the Hopf link with equal framings `±1` has
  none, although each of its components has one.
* The three filtrations: each contains the alternating sums named on its page; each starts
  with the whole module and lies in the kernel of the augmentation from index `1` on, so the
  class of a homology sphere lies in no term of positive index; the class of the 3-sphere minus
  the class of a surgery on the trefoil is a non-zero element of the terms of index `1` of the
  algebraically split and of the boundary link filtration; the boundary link filtration lies in
  the algebraically split one, which is decreasing; the Y-graph filtration is decreasing and
  its term of index `1`
  contains the alternating sum of the Y-clasper of the 3-sphere; surgery on any Y-graph in a
  homology sphere exists and gives a homology sphere, so every Y-graph gives a generator of
  this term, which is spanned by the differences of a homology sphere and its surgeries on
  Y-graphs; for `d` disjoint Y-graphs the signed sum of the surgeries on the subfamilies lies in
  the term of index `d` as soon as these surgeries exist, their results being homology spheres
  by themselves; the alternating sums of `d` Y-graphs lie in the term of index `d` of the
  clasper filtration of Habiro as well.
* Finite type invariants: the degree is tested on the alternating sums with `d + 1` members; the
  augmentation has every degree; an invariant of degree `0` does not change under surgery on a
  unit-framed knot, and the coefficient of the class of the 3-sphere is not of degree `0`; sums,
  multiples, the quotient by the term of index `d + 1`; no linear form has a degree for a family
  that is none of the three filtrations.
-/

namespace HomologySphere.FiniteTypeSanity

open scoped Manifold ContDiff

open Manifold3 hiding isIntegralHomologySphere_sphere

open Manifold3.FiniteTypeSanity

/-! ### Alternating sums -/

section AlternatingSum

variable (R : Type*) [CommRing R] {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
  {L : Knot.Link (𝓡 3) M.carrier d}

/-- The alternating sum is the alternating sum of `Canon.Manifold3.FiniteType`. -/
theorem isAlternatingSum_iff_isLinkBracket (T : Knot.Tube L) (x : HomologySphereClass →₀ R) :
    IsAlternatingSum R T x ↔ IsLinkBracket R T x :=
  Iff.rfl

/-- The alternating sum of a framed link is unique. -/
theorem isAlternatingSum_unique (T : Knot.Tube L) {x y : HomologySphereClass →₀ R}
    (hx : IsAlternatingSum R T x) (hy : IsAlternatingSum R T y) : x = y :=
  isLinkBracket_unique R T hx hy

/-- A framed link has an alternating sum only in a homology sphere: the term of the sublink
without components is the class of the ambient manifold. -/
theorem isIntegralHomologySphere_of_isAlternatingSum (T : Knot.Tube L)
    {x : HomologySphereClass →₀ R} (hx : IsAlternatingSum R T x) :
    IsIntegralHomologySphere (𝓡 3) M.carrier :=
  isIntegralHomologySphere_of_isLinkBracket R T hx

/-- Value. The alternating sum of the link without components in a homology sphere `M` is the
class of `M`. -/
theorem isAlternatingSum_zero_iff (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    {L : Knot.Link (𝓡 3) M.carrier 0} (T : Knot.Tube L) (x : HomologySphereClass →₀ R) :
    IsAlternatingSum R T x ↔ x = Finsupp.single (HomologySphereClass.mk M hM) 1 :=
  isLinkBracket_zero_iff R hM T x

/-- Value. The alternating sum of a framed knot `K` in a homology sphere `M` is the class of `M`
minus the class of the homology sphere obtained from `M` by surgery along `K`: the surgery with
coefficient `0 / 1` with respect to the meridian and the parallel of the tube. -/
theorem isAlternatingSum_one_iff (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    {L : Knot.Link (𝓡 3) M.carrier 1} (T : Knot.Tube L) (x : HomologySphereClass →₀ R) :
    IsAlternatingSum R T x ↔ ∃ (W : BordismB.ClosedOrientedManifold 3)
      (hW : IsIntegralHomologySphere (𝓡 3) W.carrier),
      IsOrientedDehnSurgery M.orientation T (fun _ => 0) (fun _ => 1) W.orientation ∧
      x = Finsupp.single (HomologySphereClass.mk M hM) 1 -
        Finsupp.single (HomologySphereClass.mk W hW) 1 :=
  isLinkBracket_one_iff R hM T x

/-- The augmentation, the linear form with the value `1` on every homology sphere, kills the
alternating sum of a link with at least one component: the signs cancel. -/
theorem augmentation_eq_zero_of_isAlternatingSum (T : Knot.Tube L) (hd : 0 < d)
    {x : HomologySphereClass →₀ R} (hx : IsAlternatingSum R T x) : augmentation R x = 0 :=
  augmentation_eq_zero_of_isLinkBracket R T hd hx

end AlternatingSum

/-- Value. Over the integers, the alternating sum of the link without components in the 3-sphere
is the class of the 3-sphere, with coefficient `1`. -/
theorem isAlternatingSum_int_emptyLink_sphere :
    IsAlternatingSum ℤ (M := sphere) (Clasper.TubeSurgery.emptyTube sphere.carrier)
      (Finsupp.single (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere) 1) :=
  (isLinkBracket_zero_iff ℤ isIntegralHomologySphere_sphere _ _).2 rfl

/-- Value. The alternating sum of the great circle of the 3-sphere with framing `1` or `-1` is
zero: surgery along it gives the 3-sphere back. -/
theorem isAlternatingSum_greatCircle_iff (R : Type*) [CommRing R] (k : ℤ) (hk : k = 1 ∨ k = -1)
    (x : HomologySphereClass →₀ R) :
    IsAlternatingSum R (M := sphere) (Knot.SphereTube.tube k) x ↔ x = 0 :=
  isLinkBracket_tube_iff R k hk x

/-- Non-example. The great circle of the 3-sphere with framing `0` has no alternating sum:
surgery along it does not give an integral homology sphere. -/
theorem not_isAlternatingSum_greatCircle_zero (R : Type*) [CommRing R]
    (x : HomologySphereClass →₀ R) :
    ¬ IsAlternatingSum R (M := sphere) (Knot.SphereTube.tube 0) x :=
  not_isLinkBracket_tube_zero R x

/-- The domain of the source. A framed knot of the 3-sphere, in a tube that preserves the
orientation, has an alternating sum exactly when it is unit-framed. -/
theorem exists_isAlternatingSum_sphere_iff (R : Type*) [CommRing R]
    {K : Knot.Link (𝓡 3) sphere.carrier 1} (T : Knot.Tube K)
    (hT : T.PreservesOrientation sphere.orientation) :
    (∃ x : HomologySphereClass →₀ R, IsAlternatingSum R (M := sphere) T x) ↔ T.HasUnitFraming :=
  exists_isLinkBracket_sphere_iff R T hT

/-- Example. The trefoil `T(2, 3)` of the 3-sphere has a tube with framing `1`; surgery along it
gives an integral homology sphere `W` whose class is not the class of the 3-sphere, and the
alternating sum of the framed trefoil is the class of the 3-sphere minus the class of `W`. -/
theorem exists_isAlternatingSum_trefoil (R : Type*) [CommRing R] :
    ∃ (T : Knot.Tube (Knot.torusKnot 2 3 (by decide))) (W : BordismB.ClosedOrientedManifold 3)
      (hW : IsIntegralHomologySphere (𝓡 3) W.carrier),
      T.HasUnitFraming ∧
      HomologySphereClass.mk W hW ≠
        HomologySphereClass.mk sphere isIntegralHomologySphere_sphere ∧
      IsOrientedDehnSurgery sphere.orientation T (fun _ => 0) (fun _ => 1) W.orientation ∧
      IsAlternatingSum R (M := sphere) T
        (Finsupp.single (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere) 1 -
          Finsupp.single (HomologySphereClass.mk W hW) 1) := by
  obtain ⟨T, W, hW, -, hT, hne, hs, hx⟩ := exists_isLinkBracket_trefoil R
  exact ⟨T, W, hW, hT, hne, hs, hx⟩

/-- The domain of the source, several components.  An algebraically split link of the 3-sphere,
in a tube that preserves the orientation, has an alternating sum exactly when it is unit-framed:
then the surgery along every sublink exists and gives an integral homology sphere. -/
theorem exists_isAlternatingSum_sphere_iff_of_isAlgebraicallySplit (R : Type*) [CommRing R]
    {d : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) d}
    (T : Knot.Tube L) (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hL : IsAlgebraicallySplit L) :
    (∃ x : HomologySphereClass →₀ R, IsAlternatingSum R (M := sphere) T x) ↔ T.HasUnitFraming :=
  exists_isLinkBracket_sphere_iff_of_isAlgebraicallySplit R T hT hL

/-- A framed link of the 3-sphere that has an alternating sum is unit-framed, whatever the
number of its components: surgery along each single component gives an integral homology
sphere. -/
theorem hasUnitFraming_of_isAlternatingSum_sphere (R : Type*) [CommRing R] {d : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) d} (T : Knot.Tube L)
    {x : HomologySphereClass →₀ R} (hx : IsAlternatingSum R (M := sphere) T x) :
    T.HasUnitFraming :=
  hasUnitFraming_of_isLinkBracket_sphere R T hx

/-- Example with three components.  For any signs `ε a` the Borromean rings have a tube with the
framings `ε a` that preserves the orientation of the 3-sphere; the link so framed has an
alternating sum, a sum of eight terms, which lies in the term of index `3` of the algebraically
split filtration. -/
theorem exists_isAlternatingSum_borromeanRings (R : Type*) [CommRing R] (ε : Fin 3 → ℤˣ) :
    ∃ (T : Knot.Tube Knot.borromeanRings) (x : HomologySphereClass →₀ R),
      (∀ a, T.HasFraming a (ε a)) ∧ IsAlternatingSum R (M := sphere) T x ∧
        x ∈ algebraicallySplitFiltration R 3 :=
  exists_isLinkBracket_borromeanRings R ε

/-- Non-example with two components.  Let the Hopf link, the great circle of the 3-sphere with
the parallel of its tube with one twist, be framed with the same sign `ε` on both components by
a tube that preserves the orientation; such tubes exist.  The framed link is unit-framed, and
each of its components, framed by its own solid torus, has an alternating sum; but the link has
none: its components are linked, and the surgery along both is not an integral homology
sphere. -/
theorem not_isAlternatingSum_hopf (R : Type*) [CommRing R] (ε : ℤˣ) :
    (∃ T : Knot.Tube (twistedPair 1), T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ i, T.HasFraming i ε) ∧
    ∀ T : Knot.Tube (twistedPair 1), T.PreservesOrientation (Manifold.sphereOrientation 3) →
      (∀ i, T.HasFraming i ε) → T.HasUnitFraming ∧
        (∀ i : Fin 2, ∃ y : HomologySphereClass →₀ R, IsAlternatingSum R (M := sphere)
          (T.sublink ⟨fun _ : Fin 1 => i, fun _ _ _ => Subsingleton.elim _ _⟩) y) ∧
        ∀ x : HomologySphereClass →₀ R, ¬ IsAlternatingSum R (M := sphere) T x :=
  ⟨exists_tube_hopf_hasFraming ε, fun T hT hf => not_isLinkBracket_hopf R T hT ε hf⟩

/-- The generators are tested for linking. The great circle with the parallel of its tube with
`k` twists, whose linking number is `k`, is an algebraically split link exactly when `k = 0`; in
particular the Hopf link, with linking number `1`, gives no generator. -/
theorem isAlgebraicallySplit_twistedPair_iff (k : ℤ) :
    (IsAlgebraicallySplit (twistedPair k) ↔ (twistedPair k).sphereLinkingNumber 0 1 = 0) ∧
      (IsAlgebraicallySplit (twistedPair k) ↔ k = 0) ∧
      ¬ IsAlgebraicallySplit (twistedPair 1) :=
  ⟨Manifold3.FiniteTypeSanity.isAlgebraicallySplit_twistedPair_iff_sphereLinkingNumber k,
    Manifold3.FiniteTypeSanity.isAlgebraicallySplit_twistedPair_iff k,
    Manifold3.FiniteTypeSanity.not_isAlgebraicallySplit_hopf⟩

/-- The splitting recursion `[M, L] = [M, L - K] - [M_K, L - K]`.  The alternating sum of a
framed link `L` with `d + 1` components in `M` is the alternating sum in `M` of the sublink
`L - K` of its first `d` components, minus an alternating sum of a framed link with `d`
components in the manifold `M_K` obtained from `M` by surgery along the last component `K`,
which is an integral homology sphere; the solid tori of that link are the images of the solid
tori of `L - K` under a map `j : M → M_K`. -/
theorem exists_sub_of_isAlternatingSum_succ {R : Type*} [CommRing R]
    {M : BordismB.ClosedOrientedManifold 3} {d : ℕ} {L : Knot.Link (𝓡 3) M.carrier (d + 1)}
    {T : Knot.Tube L} {x : HomologySphereClass →₀ R} (h : IsAlternatingSum R T x) :
    ∃ (x₁ x₂ : HomologySphereClass →₀ R) (M' : BordismB.ClosedOrientedManifold 3)
      (L' : Knot.Link (𝓡 3) M'.carrier d) (T' : Knot.Tube L') (j : M.carrier → M'.carrier),
      IsIntegralHomologySphere (𝓡 3) M'.carrier ∧
      Clasper.IsTubeSurgery M.orientation (fun _ : Unit => T (Fin.last d)) M'.orientation ∧
      (∀ k, T' k = j ∘ T k.castSucc) ∧
      IsAlternatingSum R (T.sublink Fin.castSuccEmb) x₁ ∧
      IsAlternatingSum R T' x₂ ∧ x = x₁ - x₂ := by
  classical
  obtain ⟨W, hW, hT, hx⟩ := h
  have h₁ := hT {Fin.last d}
  obtain ⟨j, hjs, hjinj, hstage⟩ := h₁.exists_stage
  have hV : ∀ (k : Fin d) (p : ℝ × ℂ), T (Fin.castSuccEmb k) p ∈
      (Clasper.GraphClasper.tubeCores
        (fun i : (({Fin.last d} : Finset (Fin (d + 1))) : Type) => T i))ᶜ := by
    intro k p hcore
    obtain ⟨⟨i, hi⟩, t, ht⟩ := Set.mem_iUnion.1 hcore
    have h1 := (T.injective ht).1
    rw [Finset.mem_singleton] at hi
    exact Fin.castSucc_ne_last k (h1.symm.trans hi)
  obtain ⟨L', T', hT'⟩ := Clasper.exists_tube_comp T Fin.castSuccEmb hV
    (fun x hx => (hjs x hx).1) hjinj
    (fun x hx => (Manifold.Orientation.PreservesAt.bijective_mfderiv (hjs x hx).2).1)
  refine ⟨∑ s : Finset (Fin d), (-1 : R) ^ s.card •
      Finsupp.single (HomologySphereClass.mk (W (s.map Fin.castSuccEmb)) (hW _)) 1,
    ∑ s : Finset (Fin d), (-1 : R) ^ s.card • Finsupp.single (HomologySphereClass.mk
      (W (insert (Fin.last d) (s.map Fin.castSuccEmb))) (hW _)) 1,
    W {Fin.last d}, L', T', j, hW _, ?_, hT',
    ⟨fun s => W (s.map Fin.castSuccEmb), fun s => hW _, fun s => ?_, rfl⟩,
    ⟨fun s => W (insert (Fin.last d) (s.map Fin.castSuccEmb)), fun s => hW _, fun s => ?_, rfl⟩,
    ?_⟩
  · exact (Clasper.isTubeSurgery_reindex_iff
      (κ := fun i : (({Fin.last d} : Finset (Fin (d + 1))) : Type) => T i)
      (⟨fun _ => ⟨Fin.last d, Finset.mem_singleton_self _⟩, fun _ => (),
        fun _ => rfl, fun i => Subtype.ext (Finset.mem_singleton.1 i.2).symm⟩ :
        Unit ≃ (({Fin.last d} : Finset (Fin (d + 1))) : Type))).2 h₁
  · exact (Clasper.isTubeSurgery_reindex_iff
      (κ := fun i : ((s.map Fin.castSuccEmb : Finset (Fin (d + 1))) : Type) => T i)
      (Equiv.ofBijective
        (fun i : (s : Type) => (⟨Fin.castSuccEmb i.1, Finset.mem_map_of_mem _ i.2⟩ :
          ((s.map Fin.castSuccEmb : Finset (Fin (d + 1))) : Type)))
        ⟨fun a b hab => Subtype.ext (Fin.castSuccEmb.injective (congrArg Subtype.val hab)),
          fun ⟨k, hk⟩ => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hk
            exact ⟨⟨i, hi⟩, rfl⟩⟩)).2 (hT _)
  · have hfun : (fun i : (s : Type) => (T' i : ℝ × ℂ → (W {Fin.last d}).carrier)) =
        fun i => j ∘ (fun i : (s : Type) => (T i.1.castSucc : ℝ × ℂ → M.carrier)) i :=
      funext fun i => hT' i
    rw [hfun]
    refine hstage _ ?_
    have hbij : Function.Bijective (Sum.elim
        (fun i : (({Fin.last d} : Finset (Fin (d + 1))) : Type) =>
          (⟨i.1, Finset.mem_insert.2 (Or.inl (Finset.mem_singleton.1 i.2))⟩ :
            ((insert (Fin.last d) (s.map Fin.castSuccEmb) : Finset (Fin (d + 1))) : Type)))
        (fun i : (s : Type) => ⟨Fin.castSuccEmb i.1,
          Finset.mem_insert.2 (Or.inr (Finset.mem_map_of_mem _ i.2))⟩)) := by
      constructor
      · rintro (a | a) (b | b) hab <;>
          simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at hab
        · exact congrArg Sum.inl (Subtype.ext hab)
        · exact absurd ((Finset.mem_singleton.1 a.2).symm.trans hab)
            (Fin.castSucc_ne_last _).symm
        · exact absurd (hab.trans (Finset.mem_singleton.1 b.2)) (Fin.castSucc_ne_last _)
        · exact congrArg Sum.inr (Subtype.ext (Fin.castSuccEmb.injective hab))
      · rintro ⟨k, hk⟩
        rcases Finset.mem_insert.1 hk with rfl | hk'
        · exact ⟨Sum.inl ⟨Fin.last d, Finset.mem_singleton_self _⟩, rfl⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hk'
          exact ⟨Sum.inr ⟨i, hi⟩, rfl⟩
    have h2 := (Clasper.isTubeSurgery_reindex_iff
      (κ := fun i : ((insert (Fin.last d) (s.map Fin.castSuccEmb) :
        Finset (Fin (d + 1))) : Type) => T i) (Equiv.ofBijective _ hbij)).2 (hT _)
    have h3 : (fun q => (fun i : ((insert (Fin.last d) (s.map Fin.castSuccEmb) :
        Finset (Fin (d + 1))) : Type) => (T i : ℝ × ℂ → M.carrier))
          (Equiv.ofBijective _ hbij q)) =
        Sum.elim (fun i : (({Fin.last d} : Finset (Fin (d + 1))) : Type) => T i)
          (fun i : (s : Type) => T i.1.castSucc) := by
      funext q
      rcases q with q | q <;> rfl
    rw [h3] at h2
    exact h2
  · rw [hx, Finset.sum_finset_fin_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_map]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map,
        pow_succ, mul_neg_one, neg_smul]

/-! ### The three filtrations -/

section Filtrations

variable (R : Type*) [CommRing R]

/-- The algebraically split filtration is that of `Canon.Manifold3.FiniteType`. -/
theorem algebraicallySplitFiltration_eq_asFiltration (d : ℕ) :
    algebraicallySplitFiltration R d = asFiltration R d :=
  rfl

/-- The boundary link filtration is that of `Canon.Manifold3.FiniteType`. -/
theorem boundaryLinkFiltration_eq_boundaryFiltration (d : ℕ) :
    boundaryLinkFiltration R d = boundaryFiltration R d :=
  rfl

/-- The Y-graph filtration is that of `Canon.Manifold3.FiniteType`. -/
theorem yGraphFiltration_eq_yFiltration (d : ℕ) : yGraphFiltration R d = yFiltration R d :=
  rfl

/-- The alternating sum of an algebraically split unit-framed link with `d` components in a
homology sphere lies in the term of index `d` of the algebraically split filtration. -/
theorem mem_algebraicallySplitFiltration {d : ℕ} {M : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier) {L : Knot.Link (𝓡 3) M.carrier d}
    (hL : IsAlgebraicallySplit L) {T : Knot.Tube L} (hT : T.HasUnitFraming)
    {x : HomologySphereClass →₀ R} (hx : IsAlternatingSum R T x) :
    x ∈ algebraicallySplitFiltration R d :=
  Submodule.subset_span ⟨M, L, T, hM, hL, hT, hx⟩

/-- The alternating sum of a unit-framed boundary link with `d` components in a homology sphere
lies in the term of index `d` of the boundary link filtration. -/
theorem mem_boundaryLinkFiltration {d : ℕ} {M : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier) {L : Knot.Link (𝓡 3) M.carrier d}
    (hL : L.IsBoundaryLink) {T : Knot.Tube L} (hT : T.HasUnitFraming)
    {x : HomologySphereClass →₀ R} (hx : IsAlternatingSum R T x) :
    x ∈ boundaryLinkFiltration R d :=
  Submodule.subset_span ⟨M, L, T, hM, hL, hT, hx⟩

/-- The term of index `d` of the Y-graph filtration is spanned by the alternating sums, in the
sense of `Manifold3.IsYBracket`, of the families of `d` disjoint Y-graphs in homology spheres,
with any solid tori around their framed links. -/
theorem yGraphFiltration_eq_span (d : ℕ) :
    yGraphFiltration R d =
      Submodule.span R {x | ∃ (M : BordismB.ClosedOrientedManifold 3)
        (S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
        (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier),
        IsIntegralHomologySphere (𝓡 3) M.carrier ∧ IsYBracket R S κ x} :=
  rfl

/-- Value. The algebraically split filtration starts with the whole module: the link without
components in a homology sphere gives the class of that homology sphere. -/
theorem algebraicallySplitFiltration_zero : algebraicallySplitFiltration R 0 = ⊤ :=
  asFiltration_zero R

/-- Value. The boundary link filtration starts with the whole module. -/
theorem boundaryLinkFiltration_zero : boundaryLinkFiltration R 0 = ⊤ :=
  boundaryFiltration_zero R

/-- Value. The Y-graph filtration starts with the whole module: the empty family of Y-graphs in
a homology sphere gives the class of that homology sphere. -/
theorem yGraphFiltration_zero : yGraphFiltration R 0 = ⊤ :=
  yFiltration_zero R

/-- From index `1` on, the algebraically split filtration lies in the kernel of the
augmentation. -/
theorem algebraicallySplitFiltration_le_ker_augmentation {d : ℕ} (hd : 0 < d) :
    algebraicallySplitFiltration R d ≤ LinearMap.ker (augmentation R) :=
  FiniteTypeSanity.asFiltration_le_ker_augmentation R hd

/-- From index `1` on, the boundary link filtration lies in the kernel of the augmentation. -/
theorem boundaryLinkFiltration_le_ker_augmentation {d : ℕ} (hd : 0 < d) :
    boundaryLinkFiltration R d ≤ LinearMap.ker (augmentation R) :=
  FiniteTypeSanity.boundaryFiltration_le_ker_augmentation R hd

/-- From index `1` on, the Y-graph filtration lies in the kernel of the augmentation. -/
theorem yGraphFiltration_le_ker_augmentation {d : ℕ} (hd : 0 < d) :
    yGraphFiltration R d ≤ LinearMap.ker (augmentation R) :=
  FiniteTypeSanity.yFiltration_le_ker_augmentation R hd

/-- Non-example. Over a non-trivial ring the class of a homology sphere lies in no term of
positive index of the three filtrations, so these terms are proper submodules. -/
theorem single_notMem_filtrations [Nontrivial R] {d : ℕ} (hd : 0 < d) (c : HomologySphereClass) :
    Finsupp.single c (1 : R) ∉ algebraicallySplitFiltration R d ∧
      Finsupp.single c (1 : R) ∉ boundaryLinkFiltration R d ∧
      Finsupp.single c (1 : R) ∉ yGraphFiltration R d :=
  Manifold3.FiniteTypeSanity.single_notMem_filtrations R hd c

/-- The class of a homology sphere minus the class of the homology sphere obtained from it by
surgery along a knot with framing `1` or `-1` lies in the term of index `1` of the algebraically
split filtration, and in that of the boundary link filtration when the knot has a Seifert
surface. -/
theorem sub_mem_filtration_one {M W : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hW : IsIntegralHomologySphere (𝓡 3) W.carrier) {K : Knot.Link (𝓡 3) M.carrier 1}
    (T : Knot.Tube K) (hT : T.HasUnitFraming)
    (hS : IsOrientedDehnSurgery M.orientation T (fun _ => 0) (fun _ => 1) W.orientation) :
    Finsupp.single (HomologySphereClass.mk M hM) (1 : R) -
        Finsupp.single (HomologySphereClass.mk W hW) 1 ∈ algebraicallySplitFiltration R 1 ∧
      (K.IsBoundaryLink → Finsupp.single (HomologySphereClass.mk M hM) (1 : R) -
        Finsupp.single (HomologySphereClass.mk W hW) 1 ∈ boundaryLinkFiltration R 1) :=
  sub_mem_asFiltration_one R hM hW T hT hS

/-- Example. Over a non-trivial ring the terms of index `1` of the algebraically split and of
the boundary link filtration are not zero: they contain the class of the 3-sphere minus the
class of a homology sphere `W`, obtained by surgery on the trefoil with framing `1`, and this
difference is not zero because `W` is not the 3-sphere. -/
theorem exists_ne_zero_mem_filtration_one [Nontrivial R] :
    ∃ x : HomologySphereClass →₀ R, x ≠ 0 ∧ x ∈ algebraicallySplitFiltration R 1 ∧
      x ∈ boundaryLinkFiltration R 1 := by
  obtain ⟨T, W, hW, -, hT, hne, hs, -⟩ := exists_isLinkBracket_trefoil R
  have h := sub_mem_asFiltration_one R isIntegralHomologySphere_sphere hW T hT hs
  refine ⟨_, fun h0 => ?_, h.1, h.2 isBoundaryLink_trefoil⟩
  have h1 := congrArg (fun f : HomologySphereClass →₀ R =>
    f (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere)) h0
  simp [hne] at h1

/-- The boundary link filtration lies in the algebraically split filtration, term by term: a
boundary link is algebraically split. -/
theorem boundaryLinkFiltration_le_algebraicallySplitFiltration (d : ℕ) :
    boundaryLinkFiltration R d ≤ algebraicallySplitFiltration R d :=
  boundaryFiltration_le_asFiltration d

/-- The algebraically split filtration is a decreasing family of submodules: the alternating
sum of `d + 1` components is a difference of two of `d` components, the last component being
surgered in the second. -/
theorem antitone_algebraicallySplitFiltration : Antitone (algebraicallySplitFiltration R) :=
  Manifold3.antitone_asFiltration R

/-- The Y-graph filtration is a decreasing family of submodules. -/
theorem antitone_yGraphFiltration : Antitone (yGraphFiltration R) :=
  antitone_yFiltration R

/-- The class of a homology sphere minus the class of a homology sphere obtained from it by
surgery on a Y-graph lies in the term of index `1` of the Y-graph filtration. -/
theorem sub_mem_yGraphFiltration_one {M W : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hW : IsIntegralHomologySphere (𝓡 3) W.carrier)
    {G : Clasper.GraphClasper M.orientation (∅ : Set M.carrier)} (hG : G.IsYGraph)
    (hS : G.IsSurgeryResult W.orientation) :
    Finsupp.single (HomologySphereClass.mk M hM) (1 : R) -
      Finsupp.single (HomologySphereClass.mk W hW) 1 ∈ yGraphFiltration R 1 :=
  sub_mem_yFiltration_one R hM hW hG hS

/-- Example. The Y-clasper of the 3-sphere has an alternating sum, for suitable solid tori
around its framed link, and this sum lies in the term of index `1` of the Y-graph filtration. -/
theorem exists_mem_yGraphFiltration_one_sphereY :
    ∃ (κ : Fin 1 → Fin Clasper.sphereY.numEdges × Bool → ℝ × ℂ → sphere.carrier)
      (x : HomologySphereClass →₀ R),
      IsYBracket R (M := sphere) (fun _ : Fin 1 => Clasper.sphereY) κ x ∧
        x ∈ yGraphFiltration R 1 :=
  exists_isYBracket_sphereY R

/-- Surgery on a Y-graph in an integral homology sphere gives an integral homology sphere, so
the condition on the surgered manifolds in a generator of the term of index `1` holds for every
Y-graph and every choice of the solid tori around its framed link. -/
theorem isIntegralHomologySphere_of_isSurgeryResult {M W : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    {G : Clasper.GraphClasper M.orientation (∅ : Set M.carrier)} (hG : G.IsYGraph)
    (hS : G.IsSurgeryResult W.orientation) : IsIntegralHomologySphere (𝓡 3) W.carrier :=
  (hS.isIntegralHomologySphere_iff hG.2.2.2 (isAllowable_of_isYGraph hG)).1 hM

/-- Every Y-graph `G` in an integral homology sphere `M` gives a generator of the term of index
`1` of the Y-graph filtration: surgery on `G` exists, its result `W` is an integral homology
sphere, and the class of `M` minus the class of `W` lies in that term. -/
theorem exists_sub_mem_yGraphFiltration_one {M : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (G : Clasper.GraphClasper M.orientation (∅ : Set M.carrier)) (hG : G.IsYGraph) :
    ∃ (W : BordismB.ClosedOrientedManifold 3) (hW : IsIntegralHomologySphere (𝓡 3) W.carrier),
      G.IsSurgeryResult W.orientation ∧
        Finsupp.single (HomologySphereClass.mk M hM) (1 : R) -
          Finsupp.single (HomologySphereClass.mk W hW) 1 ∈ yGraphFiltration R 1 := by
  obtain ⟨W, hS⟩ := G.exists_isSurgeryResult M
  have hW := isIntegralHomologySphere_of_isSurgeryResult hM hG hS
  exact ⟨W, hW, hS, sub_mem_yGraphFiltration_one R hM hW hG hS⟩

/-- The term of index `1` of the Y-graph filtration, in the words of the source: it is spanned
by the differences of the class of a homology sphere `M` and the class of a homology sphere
obtained from `M` by surgery on a Y-graph in `M`. -/
theorem yGraphFiltration_one_eq_span :
    yGraphFiltration R 1 = Submodule.span R {x | ∃ (M W : BordismB.ClosedOrientedManifold 3)
      (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
      (hW : IsIntegralHomologySphere (𝓡 3) W.carrier)
      (G : Clasper.GraphClasper M.orientation (∅ : Set M.carrier)),
      G.IsYGraph ∧ G.IsSurgeryResult W.orientation ∧
        x = Finsupp.single (HomologySphereClass.mk M hM) 1 -
          Finsupp.single (HomologySphereClass.mk W hW) 1} := by
  apply le_antisymm
  · rw [yGraphFiltration_eq_span]
    refine Submodule.span_le.2 ?_
    rintro x ⟨M, S, κ, hM, hB⟩
    obtain ⟨hG, ⟨U, hκ⟩, W, hW, hT, rfl⟩ := (isYBracket_one_iff R hM S κ x).1 hB
    exact Submodule.subset_span ⟨M, W, hM, hW, S 0, hG, ⟨U, κ 0, hκ, hT⟩, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro x ⟨M, W, hM, hW, G, hG, hS, rfl⟩
    exact sub_mem_yGraphFiltration_one R hM hW hG hS

end Filtrations

/-- A generator of the term of index `d`, in the words of the source: for a family of `d`
disjoint Y-graphs in an integral homology sphere `M`, given with solid tori around their framed
links, the signed sum of the classes of the manifolds obtained by surgery on the subfamilies
lies in the term of index `d` of the Y-graph filtration as soon as these surgeries exist; that
the surgered manifolds are integral homology spheres need not be asked, it holds by itself. -/
theorem exists_sum_mem_yGraphFiltration (R : Type*) [CommRing R]
    {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
    {U : Fin d → Set M.carrier} {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier}
    {W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3}
    (hS : ∀ i, (S i).IsYGraph ∧ (S i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hT : ∀ s : Finset (Fin d), Clasper.IsTubeSurgery M.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) (W s).orientation) :
    ∃ hW : ∀ s, IsIntegralHomologySphere (𝓡 3) (W s).carrier,
      (∑ s : Finset (Fin d), (-1 : R) ^ s.card •
        Finsupp.single (HomologySphereClass.mk (W s) (hW s)) 1) ∈ yGraphFiltration R d := by
  obtain ⟨hW, -⟩ := exists_isYBracket_of_forall_isTubeSurgery R hM hS hU hT
  exact ⟨hW, Submodule.subset_span ⟨M, S, κ, hM, U, W, hW, hS, hU, hT, rfl⟩⟩

/-- Link with the clasper filtration of Habiro.  The alternating sum of a family of `d` disjoint
Y-graphs in an integral homology sphere `M` lies in the term of index `d` of the Y-graph
filtration; its terms are classes of manifolds `Y_1`-equivalent to `M`, and the same sum,
written in the free abelian group on the classes of the manifolds `Y_1`-equivalent to `M`, lies
in the subgroup of index `d` of the clasper filtration `Clasper.yFiltration M` of `M`. -/
theorem mem_yGraphFiltration_and_mem_clasper_yFiltration
    {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
    {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
    {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {x : HomologySphereClass →₀ ℤ}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier) (h : IsYBracket ℤ S κ x) :
    x ∈ yGraphFiltration ℤ d ∧
      ∃ (W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3)
        (hW : ∀ s, IsIntegralHomologySphere (𝓡 3) (W s).carrier)
        (hY : ∀ s, Clasper.YEquivalent 1 M (W s)),
        x = ∑ s : Finset (Fin d),
          (-1 : ℤ) ^ s.card • Finsupp.single (HomologySphereClass.mk (W s) (hW s)) 1 ∧
        (∑ s : Finset (Fin d), (-1 : ℤ) ^ s.card •
          FreeAbelianGroup.of (Clasper.YClass.mk M (W s) (hY s))) ∈ Clasper.yFiltration M d :=
  mem_yFiltration_and_mem_clasper_yFiltration hM h

/-- Value. Over the integers the term of index `0` of the algebraically split filtration is the
whole module. -/
theorem algebraicallySplitFiltration_int_zero : algebraicallySplitFiltration ℤ 0 = ⊤ :=
  asFiltration_zero ℤ

/-- Value. Over the integers the term of index `0` of the boundary link filtration is the whole
module. -/
theorem boundaryLinkFiltration_int_zero : boundaryLinkFiltration ℤ 0 = ⊤ :=
  boundaryFiltration_zero ℤ

/-- Value. Over the integers the term of index `0` of the Y-graph filtration is the whole
module. -/
theorem yGraphFiltration_int_zero : yGraphFiltration ℤ 0 = ⊤ :=
  yFiltration_zero ℤ

/-! ### Finite type invariants -/

section FiniteType

variable {R : Type*} [CommRing R]

/-- A finite type invariant of degree `d` is one in the sense of `Canon.Manifold3.FiniteType`,
for the same filtration. -/
theorem isFiniteTypeInvariant_iff_isFiniteTypeOfDegree
    (F : ℕ → Submodule R (HomologySphereClass →₀ R)) (d : ℕ)
    (v : (HomologySphereClass →₀ R) →ₗ[R] R) :
    IsFiniteTypeInvariant F d v ↔ IsFiniteTypeOfDegree F d v :=
  Iff.rfl

/-- An invariant has `F^as`-degree `d` exactly when it vanishes at the alternating sum of every
algebraically split unit-framed link with `d + 1` components in a homology sphere. -/
theorem isFiniteTypeInvariant_algebraicallySplitFiltration_iff (d : ℕ)
    (v : (HomologySphereClass →₀ R) →ₗ[R] R) :
    IsFiniteTypeInvariant (algebraicallySplitFiltration R) d v ↔
      ∀ (M : BordismB.ClosedOrientedManifold 3)
      (L : Knot.Link (𝓡 3) M.carrier (d + 1)) (T : Knot.Tube L) (x : HomologySphereClass →₀ R),
      IsIntegralHomologySphere (𝓡 3) M.carrier → IsAlgebraicallySplit L → T.HasUnitFraming →
      IsAlternatingSum R T x → v x = 0 :=
  isFiniteTypeOfDegree_asFiltration_iff d v

/-- An invariant has `F^b`-degree `d` exactly when it vanishes at the alternating sum of every
unit-framed boundary link with `d + 1` components in a homology sphere. -/
theorem isFiniteTypeInvariant_boundaryLinkFiltration_iff (d : ℕ)
    (v : (HomologySphereClass →₀ R) →ₗ[R] R) :
    IsFiniteTypeInvariant (boundaryLinkFiltration R) d v ↔
      ∀ (M : BordismB.ClosedOrientedManifold 3)
      (L : Knot.Link (𝓡 3) M.carrier (d + 1)) (T : Knot.Tube L) (x : HomologySphereClass →₀ R),
      IsIntegralHomologySphere (𝓡 3) M.carrier → L.IsBoundaryLink → T.HasUnitFraming →
      IsAlternatingSum R T x → v x = 0 :=
  isFiniteTypeOfDegree_boundaryFiltration_iff d v

/-- An invariant has `F^Y`-degree `d` exactly when it vanishes at the alternating sum of every
family of `d + 1` disjoint Y-graphs in a homology sphere. -/
theorem isFiniteTypeInvariant_yGraphFiltration_iff (d : ℕ)
    (v : (HomologySphereClass →₀ R) →ₗ[R] R) :
    IsFiniteTypeInvariant (yGraphFiltration R) d v ↔
      ∀ (M : BordismB.ClosedOrientedManifold 3)
      (S : Fin (d + 1) → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
      (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier)
      (x : HomologySphereClass →₀ R),
      IsIntegralHomologySphere (𝓡 3) M.carrier → IsYBracket R S κ x → v x = 0 :=
  isFiniteTypeOfDegree_yFiltration_iff d v

/-- Example. The augmentation is a finite type invariant of every degree, for each of the three
filtrations. -/
theorem isFiniteTypeInvariant_augmentation (d : ℕ) :
    IsFiniteTypeInvariant (algebraicallySplitFiltration R) d (augmentation R) ∧
      IsFiniteTypeInvariant (boundaryLinkFiltration R) d (augmentation R) ∧
      IsFiniteTypeInvariant (yGraphFiltration R) d (augmentation R) :=
  isFiniteTypeOfDegree_augmentation d

/-- The zero form is a finite type invariant of every degree, for each of the three
filtrations. -/
theorem isFiniteTypeInvariant_zero (d : ℕ) :
    IsFiniteTypeInvariant (algebraicallySplitFiltration R) d
        (0 : (HomologySphereClass →₀ R) →ₗ[R] R) ∧
      IsFiniteTypeInvariant (boundaryLinkFiltration R) d
        (0 : (HomologySphereClass →₀ R) →ₗ[R] R) ∧
      IsFiniteTypeInvariant (yGraphFiltration R) d (0 : (HomologySphereClass →₀ R) →ₗ[R] R) :=
  isFiniteTypeOfDegree_zero d

/-- Non-example. Over a non-trivial ring the family of zero submodules is none of the three
filtrations, so no linear form is a finite type invariant of any degree with respect to it. -/
theorem not_isFiniteTypeInvariant_bot [Nontrivial R] (d : ℕ)
    (v : (HomologySphereClass →₀ R) →ₗ[R] R) :
    ¬ IsFiniteTypeInvariant (fun _ => (⊥ : Submodule R (HomologySphereClass →₀ R))) d v :=
  not_isFiniteTypeOfDegree_bot d v

/-- An invariant of `F^as`-degree `0` does not change under surgery along a knot with framing `1`
or `-1`; the same holds for an invariant of `F^b`-degree `0` when the knot has a Seifert
surface. -/
theorem eq_of_isFiniteTypeInvariant_zero {v : (HomologySphereClass →₀ R) →ₗ[R] R}
    {M W : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hW : IsIntegralHomologySphere (𝓡 3) W.carrier) {K : Knot.Link (𝓡 3) M.carrier 1}
    (T : Knot.Tube K) (hT : T.HasUnitFraming)
    (hS : IsOrientedDehnSurgery M.orientation T (fun _ => 0) (fun _ => 1) W.orientation) :
    (IsFiniteTypeInvariant (algebraicallySplitFiltration R) 0 v →
        v (Finsupp.single (HomologySphereClass.mk M hM) 1) =
          v (Finsupp.single (HomologySphereClass.mk W hW) 1)) ∧
      (IsFiniteTypeInvariant (boundaryLinkFiltration R) 0 v → K.IsBoundaryLink →
        v (Finsupp.single (HomologySphereClass.mk M hM) 1) =
          v (Finsupp.single (HomologySphereClass.mk W hW) 1)) :=
  eq_of_isFiniteTypeOfDegree_zero hM hW T hT hS

/-- Non-example. Over a non-trivial ring the coefficient of the class of the 3-sphere is a
linear form which is neither of `F^as`-degree `0` nor of `F^b`-degree `0`: it takes the value `1`
at the alternating sum of the trefoil with framing `1`. -/
theorem not_isFiniteTypeInvariant_zero_lapply [Nontrivial R] :
    ¬ IsFiniteTypeInvariant (algebraicallySplitFiltration R) 0 (Finsupp.lapply (R := R)
        (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere)) ∧
      ¬ IsFiniteTypeInvariant (boundaryLinkFiltration R) 0 (Finsupp.lapply (R := R)
        (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere)) :=
  not_isFiniteTypeOfDegree_zero_lapply

/-- An invariant of `F^Y`-degree `0` does not change under surgery on a Y-graph. -/
theorem eq_of_isFiniteTypeInvariant_yGraphFiltration_zero
    {v : (HomologySphereClass →₀ R) →ₗ[R] R}
    (hv : IsFiniteTypeInvariant (yGraphFiltration R) 0 v)
    {M W : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hW : IsIntegralHomologySphere (𝓡 3) W.carrier)
    {G : Clasper.GraphClasper M.orientation (∅ : Set M.carrier)} (hG : G.IsYGraph)
    (hS : G.IsSurgeryResult W.orientation) :
    v (Finsupp.single (HomologySphereClass.mk M hM) 1) =
      v (Finsupp.single (HomologySphereClass.mk W hW) 1) :=
  eq_of_isFiniteTypeOfDegree_yFiltration_zero hv hM hW hG hS

/-- Sums and multiples of finite type invariants of degree `d` for one filtration are finite
type invariants of degree `d` for it. -/
theorem isFiniteTypeInvariant_add_smul (F : ℕ → Submodule R (HomologySphereClass →₀ R)) (d : ℕ)
    (v w : (HomologySphereClass →₀ R) →ₗ[R] R) (r : R) (hv : IsFiniteTypeInvariant F d v)
    (hw : IsFiniteTypeInvariant F d w) : IsFiniteTypeInvariant F d (v + r • w) :=
  isFiniteTypeOfDegree_add_smul F d v w r hv hw

/-- A finite type invariant of `F`-degree `d` factors through the quotient of the free module by
the term `F (d + 1)`, and for each of the three filtrations every linear form that factors so is
one. -/
theorem isFiniteTypeInvariant_iff_exists_comp_mkQ
    (F : ℕ → Submodule R (HomologySphereClass →₀ R)) (d : ℕ)
    (v : (HomologySphereClass →₀ R) →ₗ[R] R) :
    IsFiniteTypeInvariant F d v ↔
      (F = algebraicallySplitFiltration R ∨ F = boundaryLinkFiltration R ∨
          F = yGraphFiltration R) ∧
        ∃ w : ((HomologySphereClass →₀ R) ⧸ F (d + 1)) →ₗ[R] R, v = w ∘ₗ (F (d + 1)).mkQ :=
  isFiniteTypeOfDegree_iff_exists_comp_mkQ F d v

/-- A finite type invariant of `F^as`-degree `d` is a finite type invariant of `F^b`-degree
`d`. -/
theorem isFiniteTypeInvariant_boundaryLinkFiltration_of_algebraicallySplitFiltration {d : ℕ}
    {v : (HomologySphereClass →₀ R) →ₗ[R] R}
    (h : IsFiniteTypeInvariant (algebraicallySplitFiltration R) d v) :
    IsFiniteTypeInvariant (boundaryLinkFiltration R) d v :=
  isFiniteTypeOfDegree_boundaryFiltration_of_asFiltration h

/-- A finite type invariant of `F^Y`-degree `d` is of `F^Y`-degree `e` for every `e ≥ d`. -/
theorem isFiniteTypeInvariant_yGraphFiltration_of_le {d e : ℕ} (hde : d ≤ e)
    {v : (HomologySphereClass →₀ R) →ₗ[R] R}
    (h : IsFiniteTypeInvariant (yGraphFiltration R) d v) :
    IsFiniteTypeInvariant (yGraphFiltration R) e v :=
  isFiniteTypeOfDegree_yFiltration_of_le hde h

end FiniteType

/-- Example. Over the integers the linear form with the value `1` on every homology sphere, the
augmentation, is a finite type invariant of degree `0` for the algebraically split filtration:
it vanishes on the term of index `1`, though not on the whole module. -/
theorem isFiniteTypeInvariant_int_linearCombination_one :
    IsFiniteTypeInvariant (algebraicallySplitFiltration ℤ) 0
      (Finsupp.linearCombination ℤ fun _ : HomologySphereClass => (1 : ℤ)) :=
  (isFiniteTypeOfDegree_augmentation (R := ℤ) 0).1

/-- Example. Over the integers the zero form is a finite type invariant of degree `0` for the
algebraically split filtration. -/
theorem isFiniteTypeInvariant_int_zero :
    IsFiniteTypeInvariant (algebraicallySplitFiltration ℤ) 0
      (0 : (HomologySphereClass →₀ ℤ) →ₗ[ℤ] ℤ) :=
  (isFiniteTypeOfDegree_zero (R := ℤ) 0).1

/-- Non-example. Over the integers the zero form is not a finite type invariant of degree `0`
with respect to the family of zero submodules, which is none of the three filtrations. -/
theorem not_isFiniteTypeInvariant_int_bot :
    ¬ IsFiniteTypeInvariant (fun _ => (⊥ : Submodule ℤ (HomologySphereClass →₀ ℤ))) 0
      (0 : (HomologySphereClass →₀ ℤ) →ₗ[ℤ] ℤ) :=
  not_isFiniteTypeOfDegree_bot 0 0

end HomologySphere.FiniteTypeSanity
