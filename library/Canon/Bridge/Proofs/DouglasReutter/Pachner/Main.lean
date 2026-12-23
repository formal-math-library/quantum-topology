import Canon.Bridge.Proofs.DouglasReutter.Pachner.CommonCycle
import Canon.Bridge.Proofs.DouglasReutter.Pachner.GoodFacets
import Canon.Lemmas.DouglasReutter.BistellarOriented

/-!
# Piecewise linearly homeomorphic oriented complexes are bistellar equivalent

Good oriented complexes with an orientation-preserving piecewise linear homeomorphism have a
common subdivision with one cycle.  Each is joined to a presentation of it by reversible oriented
bistellar steps, and the two presentations differ by a renaming.

## Main results

* `DouglasReutter.SingularPachner.reflTransGen_of_isOrientationPreservingPL`: the chain of steps.
* `DouglasReutter.SingularPachner.isOrientedBistellarEquivalent_of_isOrientedPLHomeomorphic`:
  orientation-preservingly piecewise linearly homeomorphic oriented singular combinatorial
  4-manifolds are bistellar equivalent.
* `DouglasReutter.SingularPachner.isOrientedBistellarEquivalent_iff_isOrientedPLHomeomorphic`: the
  two relations agree.
-/

open Function Set Canon.Stellar AbstractSimplicialComplex Geometry.SimplicialComplex

namespace DouglasReutter.SingularPachner

variable {n m : ℕ}

/-- Chains of reversible steps are reversible. -/
theorem reflTransGen_twoWayStep_symm {x y : OrientedComplex}
    (h : Relation.ReflTransGen TwoWayStep x y) : Relation.ReflTransGen TwoWayStep y x := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.head ⟨hs.2, hs.1⟩

/-- A good oriented complex reaches, over its chain, a presentation of each complex linked to
it. -/
theorem exists_presents_of_linked {K : AbstractSimplicialComplex (Fin n)}
    (o : K.stdTriangulation.Orientation 4) (hdim : ∀ M ∈ baseFaces K, M.card ≤ 4 + 1)
    (hgood : IsGoodComplex (baseFaces K)) {A : Set (Finset (Label (Fin n)))}
    (hA : Linked carrier (baseFaces K) (labelledFaces K) A)
    {φ : Label (Fin n) → Fin n} (hφ : ∀ x, φ x ∈ carrier x)
    {c : (Fin 5 → Label (Fin n)) →₀ ℤ} (hc : IsCycle A c) (hcφ : push φ c = topChain o) :
    ∃ y, Presents y A c ∧ Relation.ReflTransGen TwoWayStep ⟨n, K, o⟩ y := by
  classical
  let _ := Encodable.ofCountable (Label (Fin n))
  let _ : LinearOrder (Label (Fin n)) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  have hid : push φ (push baseLabel (topChain o)) = topChain o := by
    rw [push_push, show φ ∘ baseLabel = id from funext fun v =>
      Finset.mem_singleton.1 (carrier_baseLabel v ▸ hφ (baseLabel v)), push_id]
  have hx := (presents_self ⟨n, K, o⟩).image (e := baseLabel) baseLabel_injective.injOn
  have hgood' := hgood.image (e := (baseLabel : Fin n → Label (Fin n))) baseLabel_injective.injOn
  have hstart : Reaches φ (topChain o) ⟨n, K, o⟩ (labelledFaces K) := by
    refine ⟨?_, _, _, ?_, hid, .refl⟩
    · convert hgood'
      rw [labelledFaces]
      congr!
    · convert hx
      rw [labelledFaces]
  obtain ⟨hgoodA, y, d, hy, hd, hxy⟩ :=
    (reaches_iff_of_linked hdim hφ (by convert hA)).1 hstart
  have hdc : d = c := (hA.bijOn_push hdim hφ).injOn
    (Set.mem_ofPred.2 (by convert hgoodA.isCycle hy)) (Set.mem_ofPred.2 hc) (hd.trans hcφ.symm)
  subst hdc
  exact ⟨y, by convert hy, hxy⟩

/-- **An orientation-preserving piecewise linear homeomorphism of good oriented complexes gives a
chain of oriented bistellar steps.** -/
theorem reflTransGen_of_isOrientationPreservingPL {K : AbstractSimplicialComplex (Fin n)}
    {L : AbstractSimplicialComplex (Fin m)} (hK : ∀ M ∈ K.faces, M.card ≤ 5)
    (hL : ∀ M ∈ L.faces, M.card ≤ 5) (hgK : IsGoodComplex (baseFaces K))
    (hgL : IsGoodComplex (baseFaces L)) {o : K.stdTriangulation.Orientation 4}
    {o' : L.stdTriangulation.Orientation 4}
    {e : PLEquiv K.toPreAbstractSimplicialComplex.realization
      L.toPreAbstractSimplicialComplex.realization}
    (he : IsOrientationPreservingPL e o o') :
    Relation.ReflTransGen IsOrientedBistellarStep ⟨n, K, o⟩ ⟨m, L, o'⟩ := by
  classical
  obtain ⟨A, r, c, hA, hr, hB, hc, hφ, hψ⟩ := exists_common_cycle hK hL he
  have hdim : ∀ {k : ℕ} {N : AbstractSimplicialComplex (Fin k)}, (∀ M ∈ N.faces, M.card ≤ 5) →
      ∀ M ∈ baseFaces N, M.card ≤ 4 + 1 := by
    rintro k N h M (rfl | hM)
    exacts [by simp, h M hM]
  let φ₀ : Label (Fin n) → Fin n := fun x => (carrier_nonempty x).choose
  have hφ₀ : ∀ x, φ₀ x ∈ carrier x := fun x => (carrier_nonempty x).choose_spec
  let ψ₀ : Label (Fin m) → Fin m := fun x => (carrier_nonempty x).choose
  have hψ₀ : ∀ x, ψ₀ x ∈ carrier x := fun x => (carrier_nonempty x).choose_spec
  obtain ⟨y, hy, hxy⟩ := exists_presents_of_linked o (hdim hK) hgK hA hφ₀ hc (hφ φ₀ hφ₀)
  obtain ⟨y', hy', hxy'⟩ := exists_presents_of_linked o' (hdim hL) hgL hB hψ₀
    (hc.push r fun s hs => mem_image_of_mem _ hs) (hψ ψ₀ hψ₀)
  have h := (hy.image hr).twoWayStep hy' (Or.inl rfl) fun _ _ _ => rfl
  exact Relation.ReflTransGen.mono (fun _ _ hs => hs.1) _ _
    ((hxy.tail h).trans (reflTransGen_twoWayStep_symm hxy'))

/-- **Oriented singular combinatorial 4-manifolds with an orientation-preserving piecewise linear
homeomorphism are bistellar equivalent.** -/
theorem isOrientedBistellarEquivalent_of_isOrientedPLHomeomorphic {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {T : TriangulationB X} {T' : TriangulationB Y}
    (hT : T.complex.toPreAbstractSimplicialComplex.IsSingularCombinatorialManifold 4)
    (hT' : T'.complex.toPreAbstractSimplicialComplex.IsSingularCombinatorialManifold 4)
    {o : T.Orientation 4} {o' : T'.Orientation 4}
    (h : TriangulationB.IsOrientedPLHomeomorphic o o') :
    TriangulationB.IsOrientedBistellarEquivalent o o' := by
  obtain ⟨e, he⟩ := h
  have hg := isGoodComplex_baseFaces o.onComplex hT
  have hg' := isGoodComplex_baseFaces o'.onComplex hT'
  exact reflTransGen_of_isOrientationPreservingPL (fun M hM => hg.card_le (Or.inr hM))
    (fun M hM => hg'.card_le (Or.inr hM)) hg hg' he

/-- **Pachner's theorem for singular 4-manifolds.** Two oriented singular combinatorial 4-manifolds
are bistellar equivalent if and only if there is an orientation-preserving piecewise linear
homeomorphism between them. -/
theorem isOrientedBistellarEquivalent_iff_isOrientedPLHomeomorphic {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {T : TriangulationB X} {T' : TriangulationB Y}
    (hT : T.complex.toPreAbstractSimplicialComplex.IsSingularCombinatorialManifold 4)
    (hT' : T'.complex.toPreAbstractSimplicialComplex.IsSingularCombinatorialManifold 4)
    {o : T.Orientation 4} {o' : T'.Orientation 4} :
    TriangulationB.IsOrientedBistellarEquivalent o o' ↔
      TriangulationB.IsOrientedPLHomeomorphic o o' :=
  ⟨fun h => h.isOrientedPLHomeomorphic fun _ hs =>
    (isGoodComplex_baseFaces o.onComplex hT).card_le (Or.inr hs),
    isOrientedBistellarEquivalent_of_isOrientedPLHomeomorphic hT hT'⟩

end DouglasReutter.SingularPachner
