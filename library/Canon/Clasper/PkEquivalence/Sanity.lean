/-
Tests of `P_k`-equivalence of oriented links.
-/
import Canon.Clasper.PkEquivalence
import Canon.Clasper.PureBraidEquivalence.Sanity
import Canon.Lemmas.Clasper.BraidCirclesDirection
import Canon.Lemmas.Clasper.PEquivalenceLinking
import Canon.Lemmas.Clasper.BraidWinding

namespace Clasper.PkEquivalenceSanity

open scoped Manifold ContDiff
open Link Braid

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {a c : ℕ} {P : Fin a × Bool → M}

/-- Property. `P_k`-equivalence is an equivalence relation on the links of a pattern. -/
theorem pkEquivalent_equivalence (k : ℕ) :
    Equivalence (PkEquivalent (I := I) (M := M) (P := P) (c := c) k) :=
  Relation.EqvGen.is_equivalence _

/-- Property. It is a relation between links up to ambient isotopy. -/
theorem pkEquivalent_of_equivalent (k : ℕ) {γ γ' : Link I M P c} (h : γ.Equivalent γ') :
    γ.PkEquivalent k γ' :=
  .rel _ _ (Or.inl h)

/-- Property. A higher term of the lower central series gives a finer relation. -/
theorem pkEquivalent_mono {k k' : ℕ} (hk : k ≤ k') {γ γ' : Link I M P c}
    (h : γ.PkEquivalent k' γ') : γ.PkEquivalent k γ' :=
  Relation.EqvGen.mono (fun _ _ hm => hm.imp_right fun ⟨n, b, hb, hr⟩ =>
    ⟨n, b, (PureBraidGroup n).lowerCentralSeries_antitone (Nat.sub_le_sub_right hk 1) hb, hr⟩)
    _ _ h

/-- Comparison. In a 3-manifold each oriented move is a `P'_k`-equivalence: forget the
directions. -/
theorem pEquivalentUpToIsotopy_of_isRelatedInOrientedSense (hE : Module.finrank ℝ E = 3) {k n : ℕ}
    {b : PureBraidGroup n} {γ γ' : Link I M P c}
    (hb : (b : BraidGroup n) ∈ (PureBraidGroup n).lowerCentralSeries (k - 1))
    (h : γ.IsRelatedInOrientedSense γ' b) : γ.PEquivalentUpToIsotopy k γ' := by
  obtain ⟨β, i, hβ, hrep, -, -⟩ := h
  exact ⟨hE, n, b, hb, γ, γ', β, i, Equivalent.refl γ, Equivalent.refl γ', hβ, hrep⟩

/-- Property. A map to the circle winds equally often on corresponding closed components of
`P_k`-equivalent links. -/
theorem pkEquivalent_sameWinding [T2Space M] {k : ℕ} {γ γ' : Link I M P c}
    (h : γ.PkEquivalent k γ') {w : M → Circle} (hw : Continuous w) (j : Fin c) :
    SameWinding w (γ.toFun j) (γ'.toFun j) := by
  induction h with
  | rel x y hm =>
    rcases hm with he | ⟨n, b, -, β, i, -, ⟨hi, -, hinj, -, -, -, hcirc⟩, -, -⟩
    · exact he.sameWinding hw j
    · obtain ⟨φ, hφ2, hφ⟩ := hcirc j
      exact sameWinding_of_eq_off_braidBox hi.continuous hinj hφ2 hφ hw
  | refl x => exact SameWinding.refl _ _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

end General

variable {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}

/-- The concentric circles and the circles of a word, as links without arcs. -/
noncomputable def circles {n : ℕ} (w : List (Fin (n - 1) × Bool)) (hw : strandPerm w = 1) :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P n :=
  Link.ofLink (braidCircles w hw)

/-- Example. In the bent box the circles of a pure braid word replace the concentric circles as
oriented string links: both run in the direction of the strands. -/
theorem isOrientedCylinderReplacement_circles {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (hw : strandPerm w = 1) :
    (circles (P := P) ([] : List (Fin (n - 1) × Bool)) strandPerm_nil).IsOrientedCylinderReplacement
      (circles w hw) n (geometricBraid w) sectorMap := by
  have hdir : ∀ (u : List (Fin (n - 1) × Bool)) (hu : strandPerm u = 1) (j : Fin n),
      RunsAlongStrands n sectorMap ((circles (P := P) u hu).toFun j) :=
    fun u hu j s t hst hin p hp q hq hps hqt =>
      braidCircles_height_antitone u hu j hst (fun x h1 h2 => hin x ⟨h1, h2⟩) hp hq hps hqt
  refine ⟨⟨contDiff_sectorMap.contMDiff, fun x => bijective_mfderiv_of_preserves
    preserves_sectorMap x, injOn_sectorMap n, ?_, ?_, fun j => j.elim0, fun j => ?_⟩,
    fun j => j.elim0, fun j => ⟨hdir _ _ j, hdir _ _ j⟩⟩
  · rw [carrier_eq_toLink_carrier]
    exact braidCircles_carrier_inter [] strandPerm_nil
  · rw [carrier_eq_toLink_carrier]
    exact braidCircles_carrier_inter w hw
  · exact ⟨Diffeomorph.refl _ _ _, fun _ => rfl,
      fun s hs => (braidCircles_eq_of_notMem w hw j s hs).symm⟩

/-- Example. The concentric circles are `P_k`-equivalent to the circles of a word of the `k`-th
term. -/
theorem pkEquivalent_circles {n k : ℕ} (w : List (Fin (n - 1) × Bool)) (hw : strandPerm w = 1)
    (hk : BraidGroup.mk n (FreeGroup.mk w) ∈ (PureBraidGroup n).lowerCentralSeries (k - 1)) :
    (circles (P := P) ([] : List (Fin (n - 1) × Bool)) strandPerm_nil).PkEquivalent k
      (circles w hw) :=
  .rel _ _ (Or.inr ⟨n, ⟨_, mk_mem_pureBraidGroup hw⟩, hk, _, _,
    isGeometricBraidOf_geometricBraid w, isOrientedCylinderReplacement_circles w hw⟩)

/-- Value (`k = 1`: the first term is the whole pure braid group). Two concentric circles and the
two circles with a full twist are `P_1`-equivalent. -/
theorem pkEquivalent_one_fullTwist :
    (circles (P := P) ([] : List (Fin (2 - 1) × Bool)) strandPerm_nil).PkEquivalent 1
      (circles [(0, true), (0, true)] (strandPerm_pair 0 true true)) :=
  pkEquivalent_circles _ _ (mk_mem_pureBraidGroup (strandPerm_pair 0 true true))

/-- Value (`k = 2`). Three concentric circles are `P_2`-equivalent to the circles of a commutator
of two full twists. -/
theorem pkEquivalent_two_commutator :
    (circles (P := P) ([] : List (Fin (3 - 1) × Bool)) strandPerm_nil).PkEquivalent 2
      (circles ([(0, true), (0, true)] ++ [(1, true), (1, true)] ++
          FreeGroup.invRev [(0, true), (0, true)] ++ FreeGroup.invRev [(1, true), (1, true)])
        (strandPerm_commutatorWord (strandPerm_pair 0 true true) (strandPerm_pair 1 true true))) :=
  pkEquivalent_circles _ _
    (mk_commutatorWord_mem (strandPerm_pair 0 true true) (strandPerm_pair 1 true true))

/-- Property (`k ≥ 2`). `P_k`-equivalence keeps linking integrals. -/
theorem pkEquivalent_linkingIntegral_eq {a c k : ℕ} {P : Fin a × Bool → EuclideanSpace ℝ (Fin 3)}
    {γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c} (hk : 2 ≤ k)
    (h : γ.PkEquivalent k γ') {j l : Fin c} (hjl : j ≠ l) :
    Knot.linkingIntegral (γ'.toFun j) (γ'.toFun l) =
      Knot.linkingIntegral (γ.toFun j) (γ.toFun l) := by
  induction h with
  | rel x y hm =>
    rcases hm with he | ⟨n, b, hb, hr⟩
    · exact (Knot.Link.IsotopicB.linkingIntegral_eq he.isotopic_toLink hjl).symm
    · exact (pEquivalentUpToIsotopy_of_isRelatedInOrientedSense finrank_euclideanSpace_fin hb
        hr).linkingIntegral_eq hk hjl
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih'.trans ih

/-- Non-example (`k = 2` is finer than `k = 1`). The full twist is `P_k`-trivial for no
`k ≥ 2`. -/
theorem not_pkEquivalent_fullTwist {k : ℕ} (hk : 2 ≤ k) :
    ¬ (circles (P := P) ([] : List (Fin (2 - 1) × Bool)) strandPerm_nil).PkEquivalent k
      (circles [(0, true), (0, true)] (strandPerm_pair 0 true true)) := fun h => by
  have e : Knot.linkingIntegral
      (braidCircles ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
        (strandPerm_pair 0 true true) 0)
      (braidCircles ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
        (strandPerm_pair 0 true true) 1) =
      Knot.linkingIntegral (braidCircles ([] : List (Fin (2 - 1) × Bool)) strandPerm_nil 0)
        (braidCircles ([] : List (Fin (2 - 1) × Bool)) strandPerm_nil 1) :=
    pkEquivalent_linkingIntegral_eq hk h (j := 0) (l := 1) (by decide)
  rw [linkingIntegral_braidCircles_nil] at e
  exact absurd e linkingIntegral_braidCircles_fullTwist_pos.ne'

/-- Non-example (every `k`). In space without an axis, the circle around the axis and the circle
beside it are `P_k`-equivalent for no `k`. -/
theorem not_pkEquivalent_roundCircle_sideCircle (k : ℕ) :
    ¬ roundCircle.PkEquivalent k sideCircle := fun h =>
  not_sameWinding_roundCircle_sideCircle (pkEquivalent_sameWinding h continuous_axisAngle 0)

/-- Non-example (the directions count). The reversed circles fill the bent box with the same
sets, so they are a replacement for `P'_k`, but they run against the strands and are not an
oriented one. -/
theorem not_isOrientedCylinderReplacement_reverse {n : ℕ} [NeZero n]
    (w : List (Fin (n - 1) × Bool)) (hw : strandPerm w = 1) :
    let γ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P n :=
      Link.ofLink (braidCircles ([] : List (Fin (n - 1) × Bool)) strandPerm_nil).reverse
    let γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P n :=
      Link.ofLink (braidCircles w hw).reverse
    γ.IsCylinderReplacement γ' n (geometricBraid w) sectorMap ∧
      ¬ γ.IsOrientedCylinderReplacement γ' n (geometricBraid w) sectorMap := by
  intro γ γ'
  refine ⟨⟨contDiff_sectorMap.contMDiff, fun x => bijective_mfderiv_of_preserves
    preserves_sectorMap x, injOn_sectorMap n, ?_, ?_, fun j => j.elim0, fun j => ?_⟩, fun h => ?_⟩
  · rw [carrier_eq_toLink_carrier, toLink_ofLink, Knot.Link.carrier_reverse]
    exact braidCircles_carrier_inter [] strandPerm_nil
  · rw [carrier_eq_toLink_carrier, toLink_ofLink, Knot.Link.carrier_reverse]
    exact braidCircles_carrier_inter w hw
  · exact ⟨Diffeomorph.refl _ _ _, fun _ => rfl,
      fun s hs => (braidCircles_eq_of_notMem w hw j (-s) hs).symm⟩
  · obtain ⟨hin, p, hp, q, hq, ep, eq, hlt⟩ := reverse_braidCircles_height_lt
      ([] : List (Fin (n - 1) × Bool)) strandPerm_nil (0 : Fin n)
    have hpi := Real.pi_pos
    exact hlt.not_ge ((h.2.2 0).1 (by linarith) (fun x hx => hin x hx.1 hx.2) hp hq ep eq)

end Clasper.PkEquivalenceSanity
