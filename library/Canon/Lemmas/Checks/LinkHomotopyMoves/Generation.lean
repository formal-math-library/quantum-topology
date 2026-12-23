/-
Every link homotopy is a chain of moves: isotopies of space and crossings of one component.
-/
import Canon.Lemmas.Checks.Knot.TameLinkInSpace
import Canon.Lemmas.Checks.LinkHomotopyMoves.TameLinks
import Canon.Lemmas.Knot.LinkAmbient

/-!
# Link homotopy by isotopies and self-crossing changes

The literature defines link homotopy by two moves, the ambient isotopy and the change of a crossing
at which a component passes itself: finitely many of them lead from one link to the other.
`Knot.LinkHomotopic` asks for a continuous deformation in which different components stay disjoint.
For tame links of Euclidean 3-space both are the same.

## Main result

* `Checks.LinkHomotopyMoves.linkHomotopic_iff_eqvGen`
-/

open Set Real Knot

namespace Checks.LinkHomotopyMoves

/-- Ambient isotopic links are link-homotopic: the isotopy carries the components along, then their
parameters are changed. -/
theorem linkHomotopic_of_isotopic {M : Type*} [TopologicalSpace M] {m : ℕ} {γ γ' : Fin m → ℝ → M}
    (h : OrderedLinkAmbientIsotopic γ γ') (hc : ∀ i, Continuous (γ i))
    (hp : ∀ i, Function.Periodic (γ i) (2 * π)) (hd : ∀ i j, i ≠ j → ∀ s t, γ i s ≠ γ j t)
    (hc' : ∀ i, Continuous (γ' i)) (hp' : ∀ i, Function.Periodic (γ' i) (2 * π)) :
    LinkHomotopic γ γ' := by
  obtain ⟨g, θ, hg, hθ, he⟩ := h
  obtain ⟨F, hF0, hF1, hF⟩ := Homeomorph.isotopic_iff.1 hg
  have h1 : LinkHomotopic γ fun i t => g (γ i t) := by
    refine ⟨fun i p => F (projIcc 0 1 zero_le_one p.1, γ i p.2), fun i => ?_,
      fun i u t => by simp only [hp i t], fun i t => ?_, fun i t => ?_,
      fun u _ i j hij s t h => hd i j hij s t ((hF _).injective h)⟩
    · have := hc i
      fun_prop
    · dsimp only
      rw [projIcc_left]
      exact hF0 _
    · dsimp only
      rw [projIcc_right]
      exact hF1 _
  refine h1.trans ⟨fun i p => γ' i ((1 - p.1) * θ i p.2 + p.1 * p.2), fun i => ?_,
    fun i u t => ?_, fun i t => by simp [he], fun i t => by simp, fun u _ i j hij s t h => ?_⟩
  · have := hc' i
    have := (θ i).continuous
    fun_prop
  · dsimp only
    rw [hθ, ← hp' i ((1 - u) * θ i t + u * t)]
    congr 1
    ring
  · have hinv : ∀ k r, γ' k r = g (γ k ((θ k).symm r)) := fun k r => by
      rw [he, OrderIso.apply_symm_apply]
    simp only [hinv] at h
    exact hd i j hij _ _ (g.injective h)

/-- Linear coordinate changes carry related links to related links. -/
theorem AreRelated.map {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {γ γ' : ι → ℝ → E} (h : AreRelated γ γ')
    (A : E ≃L[ℝ] F) : AreRelated (fun i t => A (γ i t)) fun i t => A (γ' i t) := by
  have hcar : ∀ {γ γ' : ι → ℝ → E}, IsCarried γ γ' →
      IsCarried (fun i t => A (γ i t)) fun i t => A (γ' i t) := by
    rintro γ γ' ⟨k, hk, hkγ⟩
    have h1 := ((Homeomorph.IsotopicB.refl A.toHomeomorph.symm).trans_homeomorph
      hk).trans_homeomorph (Homeomorph.IsotopicB.refl A.toHomeomorph)
    have e : (A.toHomeomorph.symm.trans (Homeomorph.refl E)).trans A.toHomeomorph =
        Homeomorph.refl F := by
      ext x
      simp
    rw [e] at h1
    exact ⟨_, h1, fun i t => by simp [hkγ]⟩
  have htame : ∀ {γ : ι → ℝ → E}, IsTameFamily γ → IsTameFamily fun i t => A (γ i t) := by
    rintro γ ⟨N, hN, w, hw, hγ⟩
    have e : polygonLink (fun z => A (w z)) = fun i t => A (polygonLink w i t) := by
      funext i t
      exact polygonLink_map (A : E →ₗ[ℝ] F) w i t
    refine ⟨N, hN, fun z => A (w z), ?_, e ▸ hcar hγ⟩
    rw [e]
    exact fun i j s t h => hw i j s t (A.injective h)
  induction h with
  | rel γ γ' h =>
    refine Relation.EqvGen.rel _ _ ⟨htame h.1, htame h.2.1, h.2.2.imp hcar ?_⟩
    rintro ⟨c, i, s, t, δ, hδ, h1, h2, h3⟩
    refine ⟨A.toHomeomorph.symm.trans c, i, s, t, δ, hδ, ?_, ?_, fun j θ hne => h3 j θ fun h => ?_⟩
    · simpa using h1
    · simpa using h2
    · exact hne (congrArg A h)
  | refl γ => exact Relation.EqvGen.refl _
  | symm γ γ' _ ih => exact ih.symm
  | trans γ γ' γ'' _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Curves that an ambient isotopy carries to disjoint closed polygons form a tame link. -/
theorem IsTameFamily.isTameLink {m : ℕ} {γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsTameFamily γ) : IsTameLink fun i t => stereoInv (γ i t) := by
  obtain ⟨N, hN, w, hw, hγ⟩ := h
  obtain ⟨k, hk, hkγ⟩ := hγ.symm
  have hpoly := arePolygons_polygonLink w
  refine isTameLink_stereoInv_iff.2 ⟨fun i => ?_, fun i t => ?_, fun i j s t e => ?_, _,
    isPolygonalLink_polygonLink hw, ?_⟩
  · exact (k.continuous.comp (hpoly.continuous i)).congr (hkγ i)
  · rw [← hkγ, ← hkγ, hpoly.periodic i t]
  · rw [← hkγ, ← hkγ] at e
    exact hw i j s t (k.injective e)
  · obtain ⟨g, hg, hgγ⟩ := hγ
    exact OrientedLinkAmbientIsotopic.ambientIsotopic
      ⟨g, Equiv.refl _, fun _ => OrderIso.refl ℝ, hg, fun _ _ => rfl, hgγ⟩

/-- The tame links of Euclidean 3-space with `m` numbered and oriented components, each run through
by a curve of period `2π`. -/
abbrev TameLink (m : ℕ) : Type :=
  {γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3) // IsTameLink fun i t => stereoInv (γ i t)}

/-- **Link homotopy is generated by isotopies and self-crossing changes.**  Two tame links of
Euclidean 3-space are link-homotopic exactly if a sequence of ambient isotopies and self-crossing
changes of tame links leads from one to the other. -/
theorem linkHomotopic_iff_eqvGen {m : ℕ} (γ γ' : TameLink m) :
    LinkHomotopic γ.1 γ'.1 ↔ Relation.EqvGen (fun δ δ' : TameLink m =>
      OrderedLinkAmbientIsotopic δ.1 δ'.1 ∨ IsSelfCrossingChange δ.1 δ'.1) γ γ' := by
  have hd : ∀ {γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)},
      (∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * π)) →
      ∀ i j, i ≠ j → ∀ s t, γ i s ≠ γ j t := fun h i j hij s t e => hij (h i j s t e).1
  constructor
  · intro h
    classical
    -- every tame link is isotopic to polygons
    have hpoly : ∀ γ : TameLink m, ∃ (N : ℕ) (_ : NeZero N)
        (w : Fin m × ZMod N → EuclideanSpace ℝ (Fin 3)), AreDisjointCircles (polygonLink w) ∧
          OrderedLinkAmbientIsotopic γ.1 (polygonLink w) ∧ LinkHomotopic γ.1 (polygonLink w) := by
      rintro ⟨γ, hγ⟩
      obtain ⟨hc, hp, hi, P, hP, hPγ⟩ := isTameLink_stereoInv_iff.1 hγ
      obtain ⟨N, hN, w, hw, hwγ⟩ := exists_orderedLinkAmbientIsotopic_polygonLink hc hp hi hP hPγ
      have hpoly := arePolygons_polygonLink w
      exact ⟨N, hN, w, hw, hwγ,
        linkHomotopic_of_isotopic hwγ hc hp (hd hi) hpoly.continuous hpoly.periodic⟩
    obtain ⟨N, hN, w, hw, hγ, hγw⟩ := hpoly γ
    obtain ⟨N', hN', w', hw', hγ', hγw'⟩ := hpoly γ'
    -- the polygons are related, as one sees in the coordinates `ℂ × ℝ`
    have hrel : AreRelated (polygonLink w) (polygonLink w') := by
      let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ := ContinuousLinearEquiv.ofFinrankEq
        (by simp [Module.finrank_prod, Complex.finrank_real_complex])
      have hA : ∀ {N : ℕ} [NeZero N] (w : Fin m × ZMod N → EuclideanSpace ℝ (Fin 3)),
          polygonLink (fun z => A (w z)) = fun i t => A (polygonLink w i t) := fun {N} _ w => by
        funext i t
        exact polygonLink_map (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ × ℝ) w i t
      have hdis : ∀ {N : ℕ} [NeZero N] {w : Fin m × ZMod N → EuclideanSpace ℝ (Fin 3)},
          AreDisjointCircles (polygonLink w) →
            AreDisjointCircles (polygonLink fun z => A (w z)) := fun {N} _ {w} hw => by
        rw [hA]
        exact fun i j s t e => hw i j s t (A.injective e)
      have h1 := areRelated_of_linkHomotopic (hdis hw) (hdis hw') (by
        rw [hA, hA]
        exact ((hγw.symm.trans h).trans hγw').map A.continuous A.injective)
      rw [hA, hA] at h1
      simpa using h1.map A.symm
    -- the same chain in the set of tame links
    let f : (Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) → TameLink m :=
      fun δ => if h : IsTameLink fun i t => stereoInv (δ i t) then ⟨δ, h⟩ else γ
    have hf : ∀ δ, (IsTameLink fun i t => stereoInv (δ i t)) → (f δ).1 = δ := fun δ h => by
      simp only [f, dif_pos h]
    have hself : ∀ {N : ℕ} [NeZero N] {w : Fin m × ZMod N → EuclideanSpace ℝ (Fin 3)},
        AreDisjointCircles (polygonLink w) → (f (polygonLink w)).1 = polygonLink w :=
      fun {N} _ {w} hw => hf _ (IsTameFamily.isTameLink
        ⟨N, inferInstance, w, hw, Homeomorph.refl _, Homeomorph.IsotopicB.refl _, fun _ _ => rfl⟩)
    have hchain : ∀ {δ δ' : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}, AreRelated δ δ' →
        Relation.EqvGen (fun δ δ' : TameLink m =>
          OrderedLinkAmbientIsotopic δ.1 δ'.1 ∨ IsSelfCrossingChange δ.1 δ'.1) (f δ) (f δ') := by
      intro δ δ' h
      induction h with
      | rel δ δ' h =>
        refine Relation.EqvGen.rel _ _ ?_
        rw [hf δ h.1.isTameLink, hf δ' h.2.1.isTameLink]
        exact h.2.2.imp_left IsCarried.orderedLinkAmbientIsotopic
      | refl δ => exact Relation.EqvGen.refl _
      | symm δ δ' _ ih => exact ih.symm
      | trans δ δ' δ'' _ _ ih ih' => exact ih.trans _ _ _ ih'
    rw [← hself hw] at hγ
    rw [← hself hw'] at hγ'
    exact .trans _ _ _ (.rel _ _ (Or.inl hγ)) (.trans _ _ _ (hchain hrel)
      (.symm _ _ (.rel _ _ (Or.inl hγ'))))
  · intro h
    induction h with
    | rel δ δ' h =>
      obtain ⟨hc, hp, hi, -⟩ := isTameLink_stereoInv_iff.1 δ.2
      obtain ⟨hc', hp', -⟩ := isTameLink_stereoInv_iff.1 δ'.2
      exact h.elim (fun h => linkHomotopic_of_isotopic h hc hp (hd hi) hc' hp') fun h =>
        h.linkHomotopic hc hc' hp hp' (hd hi)
    | refl δ =>
      obtain ⟨hc, hp, hi, -⟩ := isTameLink_stereoInv_iff.1 δ.2
      exact LinkHomotopic.refl hc hp (hd hi)
    | symm δ δ' _ ih => exact ih.symm
    | trans δ δ' δ'' _ _ ih ih' => exact ih.trans ih'

end Checks.LinkHomotopyMoves
