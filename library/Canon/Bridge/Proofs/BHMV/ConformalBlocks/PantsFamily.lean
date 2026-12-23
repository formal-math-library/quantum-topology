import Canon.Bridge.Proofs.BHMV.ConformalBlocks.CoboundIsotopy
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.CurveBound
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.VerticalCurve
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.Primitive
import Canon.Other.Proofs.Lemmas.Skein.Derivation.CrossingBracket
import Canon.Other.Proofs.TQFT.BHMV.ConformalBlocks
import Canon.Surface.PantsDecomposition

/-!
# A pants decomposition as a simple diagram

The curves of a topological pants decomposition whose vertical bands are framed links are smooth
simple closed curves, none bounding a disc and no two cobounding an annulus.  In genus `g` there
are at most `3 g - 3` of them (one on the torus), and that many form a maximal primitive diagram.

## Main results

* `Canon.exists_smoothCurves_of_pantsDecomposition`
* `Canon.SimpleDiagram.finite_of_pairwise`
* `Canon.SimpleDiagram.IsPrimitive.isPantsDecomposition_of_le`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon

variable {G : Type} [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) G]
  [CompactSpace G] [T2Space G] [IsManifold (𝓡 2) ∞ G]

omit [CompactSpace G] in
/-- The curves of a topological pants decomposition with smooth vertical bands, pulled back along a
diffeomorphism, are disjoint smooth curves that bound no disc and pairwise cobound no annulus. -/
theorem exists_smoothCurves_of_pantsDecomposition {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [T2Space F] {E : Type*}
    {γ : E → Set F} (hγ : Injective γ) (hP : _root_.Surface.IsPantsDecomposition (range γ))
    (hγL : ∀ e, ∃ L : _root_.Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = γ e ×ˢ Icc (-1) 1)
    (φ : G ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (o : ManifoldOrientation (𝓡 2) G) :
    ∃ c : E → SimpleClosedCurve (𝓡 2) G, (∀ e, φ '' (c e).range = γ e) ∧
      (∀ e, ¬ (c e).BoundsDisc) ∧ (Pairwise fun e e' => Disjoint (c e).range (c e').range) ∧
      Pairwise fun e e' => ¬ (c e).CoboundAnnulus (c e') := by
  classical
  obtain ⟨hmem, hpair⟩ := hP.2.prop
  have hsmooth : ∀ e, ∃ c : SimpleClosedCurve (𝓡 2) F, c.range = γ e := fun e =>
    (hγL e).elim fun L hL => L.exists_simpleClosedCurve_range_eq (hmem _ ⟨e, rfl⟩).1 hL
  choose d hd using hsmooth
  let c : E → SimpleClosedCurve (𝓡 2) G := fun e =>
    (d e).image φ.symm.contMDiff φ.symm.injective fun x =>
      (φ.symm.mfderivToContinuousLinearEquiv (by simp) x).injective
  have hc : ∀ e, φ '' (c e).range = γ e := fun e => by
    rw [← hd e, show (c e).range = φ.symm '' (d e).range from range_comp φ.symm
        (d e).toFun, image_image]
    simp
  have hne : ∀ e, ¬ (c e).BoundsDisc := fun e h => by
    have hb : _root_.Surface.BoundsDisk (φ '' (c e).range) :=
      (_root_.Surface.boundsDisk_image_homeomorph φ.toHomeomorph _).2 h
    rw [hc] at hb
    exact (hmem _ ⟨e, rfl⟩).2 hb.isContractibleCurve
  have hdis : Pairwise fun e e' => Disjoint (c e).range (c e').range := fun e e' h => by
    refine (Set.disjoint_image_iff (f := ⇑φ) φ.injective).1 ?_
    rw [hc, hc]
    exact (hpair ⟨e, rfl⟩ ⟨e', rfl⟩ fun he => h (hγ he)).1
  refine ⟨c, hc, hne, hdis, fun e e' hee' h => ?_⟩
  let P : SimpleDiagram (𝓡 2) G :=
    { numComponents := 2
      component := ![c e, c e']
      disjoint := fun i j hij => by
        fin_cases i <;> fin_cases j <;> first
          | exact absurd rfl hij
          | exact hdis hee'
          | exact hdis hee'.symm
      not_boundsDisc := fun i => by fin_cases i <;> exact hne _ }
  have := (P.ambientIsotopic_of_coboundAnnulus o (i := (0 : Fin 2)) (j := (1 : Fin 2))
    (by simp [P]) h).image φ.toHomeomorph
  simp only [P, Diffeomorph.coe_toHomeomorph] at this
  exact (hpair ⟨e, rfl⟩ ⟨e', rfl⟩ fun he => hee' (hγ he)).2 (by simpa [hc] using this)

variable [ConnectedSpace G]

/-- Disjoint curves bounding no disc and pairwise cobounding no annulus are finite in number: no
more than `3 g - 3`, or one, in genus `g`. -/
theorem SimpleDiagram.finite_of_pairwise (o : ManifoldOrientation (𝓡 2) G) {g : ℕ}
    (hχ : HasEulerChar G (2 - 2 * (g : ℤ))) {E : Type*} (c : E → SimpleClosedCurve (𝓡 2) G)
    (hc : ∀ e, ¬ (c e).BoundsDisc)
    (hd : Pairwise fun e e' => Disjoint (c e).range (c e').range)
    (ha : Pairwise fun e e' => ¬ (c e).CoboundAnnulus (c e')) :
    Finite E ∧ Nat.card E ≤ max 1 (3 * g - 3) := by
  have key : ∀ n (ι : Fin n ↪ E), n ≤ max 1 (3 * g - 3) := fun n ι => by
    by_contra hn
    rw [not_le, max_lt_iff] at hn
    let P : SimpleDiagram (𝓡 2) G :=
      { numComponents := n
        component := c ∘ ι
        disjoint := fun i j hij => hd (ι.injective.ne hij)
        not_boundsDisc := fun i => hc _ }
    have := SimpleDiagram.IsPrimitive.two_mul_numComponents_le (P := P)
      (fun i j hij => ha (ι.injective.ne hij)) o hn.1 hχ
    simp only [P] at this
    omega
  have : Finite E := Finite.of_not_infinite fun h =>
    (key (max 1 (3 * g - 3) + 1) (Fin.valEmbedding.trans (Infinite.natEmbedding E))).not_gt
      (Nat.lt_succ_self _)
  exact ⟨this, key _ (Finite.equivFin E).symm.toEmbedding⟩

/-- A primitive diagram with `3 g - 3` curves, or one on the torus, is maximal. -/
theorem SimpleDiagram.IsPrimitive.isPantsDecomposition_of_le {P : SimpleDiagram (𝓡 2) G}
    (hprim : P.IsPrimitive) (o : ManifoldOrientation (𝓡 2) G) {g : ℕ}
    (hχ : HasEulerChar G (2 - 2 * (g : ℤ))) (h1 : 1 ≤ P.numComponents)
    (hle : 3 * g ≤ P.numComponents + 3) : P.IsPantsDecomposition := by
  refine ⟨finrank_euclideanSpace_fin, hprim, fun γ hdis => ?_⟩
  by_contra hno
  rw [not_or, not_exists] at hno
  have hj : ∀ i, Disjoint γ.range (P.component i).range := fun i =>
    hdis.mono_right (subset_iUnion (fun j => (P.component j).range) i)
  let c : Option (Fin P.numComponents) → SimpleClosedCurve (𝓡 2) G :=
    fun i => i.elim γ P.component
  have hc : ∀ i, ¬ (c i).BoundsDisc := by
    rintro (_ | i)
    exacts [hno.1, P.not_boundsDisc i]
  have hd : Pairwise fun i j => Disjoint (c i).range (c j).range := by
    rintro (_ | i) (_ | j) hij
    exacts [absurd rfl hij, hj j, (hj i).symm, P.disjoint fun h => hij (congrArg some h)]
  have ha : Pairwise fun i j => ¬ (c i).CoboundAnnulus (c j) := by
    rintro (_ | i) (_ | j) hij
    exacts [absurd rfl hij, hno.2 j, fun h => hno.2 i (_root_.Surface.CoboundAnnulus.symm h),
      hprim fun h => hij (congrArg some h)]
  have := (SimpleDiagram.finite_of_pairwise o hχ c hc hd ha).2
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at this
  omega

end Canon

end
