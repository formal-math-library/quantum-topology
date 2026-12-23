/-
Tests for the simplicial volume of a link in the 3-sphere.
-/
import Canon.Knot.LinkSimplicialVolume
import Canon.Knot.JSJDecomposition.Sanity
import Canon.Knot.Hyperbolic.Sanity
import Canon.Hyperbolic.IdealTetrahedron.Sanity
import Canon.Manifold3.GeometricVolume.Sanity
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Kirby.HopfNoFiniteVolume
import Canon.Lemmas.Knot.BorromeanSplitUnion
import Canon.Lemmas.Knot.HyperbolicLinkPieces
import Canon.Lemmas.Knot.TorusKnotNoFiniteVolume

/-!
# Tests for `Knot.Link.simplicialVolume`

Hyperbolic links. A link whose complement carries a complete hyperbolic structure of finite
volume is non-split, the torus decomposition of its complement has no torus and one piece, and
its simplicial volume is the hyperbolic volume of the complement divided by `v₃`. For the
Borromean rings this gives `16 Λ(π/4) / v₃ = 7.22…`; for the figure-eight knot it gives the
value `2` of the sources from the volume `6 Λ(π/3) = 2 v₃` of its complement, a hypothesis here.

Links without hyperbolic pieces. The unknot, the torus knots, the Hopf link, the unlink of two
components and the link without components have simplicial volume `0`: the complements of their
split components are Seifert fibred and carry no complete hyperbolic structure of finite volume.

Split links. The simplicial volume of a split link of two knots is the sum of the simplicial
volumes of the two knots. The Borromean rings together with a distant unknot form a split link
of four components whose split components are the three rings and the unknot; its simplicial
volume is that of the Borromean rings.

Choices. The infimum over the families of Jaco-Shalen-Johannson tori does not matter when the
family is unique up to a homeomorphism. The sum over the hyperbolic pieces agrees with the sum
over the pieces that are not Seifert fibred when no piece is both Seifert fibred and hyperbolic
of finite volume.

Properties. The simplicial volume is not negative, it is unchanged by the homeomorphisms of the
3-sphere, and it is an isotopy invariant of knots.
-/

namespace Knot

namespace Link

open Set Metric
open scoped Manifold Real

section General

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The complement of the sublink of one component is the complement of that knot. -/
theorem jsjVolume_compl_biUnion_singleton (i : Fin n) :
    Manifold3.jsjVolume ↥(⋃ j ∈ ({i} : Set (Fin n)), range (L j))ᶜ =
      Manifold3.jsjVolume ↥(L.component i).complement := by
  have hset : ((⋃ j ∈ ({i} : Set (Fin n)), range (L j))ᶜ :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = ((L.component i).complement : Set _) := by
    change _ = (L.component i).carrierᶜ
    rw [biUnion_singleton, carrier_component]
  exact (Manifold3.jsjVolume_congr (Homeomorph.setCongr hset)).symm

/-- The notion of the source for a non-split link: its simplicial volume is the sum of the
hyperbolic volumes of the hyperbolic pieces of the torus decomposition of its complement,
divided by `v₃`. -/
theorem simplicialVolume_eq_of_not_isSplitOn_univ (h : ¬ L.IsSplitOn univ) :
    L.simplicialVolume =
      (Manifold3.jsjVolume ↥L.complement).toReal / Hyperbolic.v3 := by
  have hc : Manifold3.jsjVolume ↥(⋃ i ∈ (univ : Set (Fin n)), range (L i))ᶜ =
      Manifold3.jsjVolume ↥L.complement :=
    (Manifold3.jsjVolume_congr (Homeomorph.setCongr L.compl_biUnion_univ_eq)).symm
  unfold simplicialVolume
  rw [L.finsum_isSplitComponent_eq_of_not_isSplitOn_univ h, hc]

/-- The simplicial volume of a knot is the sum of the hyperbolic volumes of the hyperbolic
pieces of the torus decomposition of its complement, divided by `v₃`. -/
theorem simplicialVolume_knot (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    K.simplicialVolume =
      (Manifold3.jsjVolume ↥K.complement).toReal / Hyperbolic.v3 :=
  simplicialVolume_eq_of_not_isSplitOn_univ (not_isSplitOn_of_le_one le_rfl univ)

/-- The simplicial volume is not negative. -/
theorem simplicialVolume_nonneg : 0 ≤ L.simplicialVolume :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => ENNReal.toReal_nonneg)
    Hyperbolic.v3_pos.le

/-- The notion of the source for a split link, here of two knots: the simplicial volume of a
split link with two components is the sum of the simplicial volumes of the two knots. -/
theorem simplicialVolume_eq_add_of_isSplitOn_univ
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2} (h : L.IsSplitOn univ) :
    L.simplicialVolume = (L.component 0).simplicialVolume + (L.component 1).simplicialVolume := by
  have hne : ({0} : Set (Fin 2)) ≠ {1} := fun h => by
    have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h ▸ rfl
    simp at this
  have h1 : (∑ᶠ (s : Set (Fin 2)) (_ : s = {0} ∨ s = {1}),
      (Manifold3.jsjVolume ↥(⋃ i ∈ s, range (L i))ᶜ).toReal) =
      (Manifold3.jsjVolume ↥(⋃ i ∈ ({0} : Set (Fin 2)), range (L i))ᶜ).toReal +
        (Manifold3.jsjVolume ↥(⋃ i ∈ ({1} : Set (Fin 2)), range (L i))ᶜ).toReal :=
    finsum_mem_pair (f := fun s : Set (Fin 2) =>
      (Manifold3.jsjVolume ↥(⋃ i ∈ s, range (L i))ᶜ).toReal) hne
  rw [simplicialVolume_knot, simplicialVolume_knot]
  unfold simplicialVolume
  simp only [isSplitComponent_iff_of_isSplitOn_univ h]
  rw [h1, jsjVolume_compl_biUnion_singleton,
    jsjVolume_compl_biUnion_singleton, add_div]

/-- **Hyperbolic links.** If the complement of a link carries a complete hyperbolic structure of
finite volume, then the simplicial volume of the link is the hyperbolic volume of its complement
divided by `v₃`: the link is non-split, and the complement is the only piece of its torus
decomposition. -/
theorem simplicialVolume_eq_volume_div_of_completeStructure
    (S : Hyperbolic.CompleteStructure ↥L.complement) (hS : S.volume < ⊤) :
    L.simplicialVolume = (Hyperbolic.volume ↥L.complement).toReal / Hyperbolic.v3 := by
  rw [simplicialVolume_eq_of_not_isSplitOn_univ (L.not_isSplitOn_univ_of_completeStructure S),
    Manifold3.jsjVolume_eq_volume_of_completeStructure S hS]

/-- The simplicial volume of a hyperbolic link is the hyperbolic volume of its complement
divided by `v₃`. -/
theorem simplicialVolume_eq_volume_div_of_isHyperbolic (h : L.IsHyperbolic) :
    L.simplicialVolume = (Hyperbolic.volume ↥L.complement).toReal / Hyperbolic.v3 := by
  obtain ⟨S, -, hS⟩ := h
  exact simplicialVolume_eq_volume_div_of_completeStructure S hS

/-- **No hyperbolic piece.** A non-split link whose complement is connected and Seifert fibred,
and carries no complete hyperbolic structure of finite volume, has simplicial volume `0`. -/
theorem simplicialVolume_eq_zero_of_seifertFibration (hL : ¬ L.IsSplitOn univ)
    [ConnectedSpace ↥L.complement]
    (h : Nonempty (Manifold3.SeifertFibration ↥L.complement))
    (hS : ∀ S : Hyperbolic.CompleteStructure ↥L.complement, S.volume = ⊤) :
    L.simplicialVolume = 0 := by
  have := locallyConnectedSpace_opens_sphere L.complement
  rw [simplicialVolume_eq_of_not_isSplitOn_univ hL,
    Manifold3.jsjVolume_eq_zero_of_seifertFibration h
      (Manifold3.boundary_complement_sphere_eq_empty L) hS]
  simp

/-- **Invariance.** The simplicial volume is unchanged when a link is carried along a
homeomorphism of the 3-sphere: the split components correspond, and the complements of
corresponding sublinks are homeomorphic. -/
theorem simplicialVolume_eq_of_homeomorph
    {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : ∀ i t, L' i t = φ (L i t)) : L'.simplicialVolume = L.simplicialVolume := by
  have hsplit : ∀ s : Set (Fin n), L'.IsSplitOn s ↔ L.IsSplitOn s := fun s => by
    constructor
    · rintro ⟨g, v, c, a, h1, h2, h3, h4⟩
      exact ⟨φ.trans g, v, c, a, h1, h2, fun i hi t => by simpa [h] using h3 i hi t,
        fun i hi t => by simpa [h] using h4 i hi t⟩
    · rintro ⟨g, v, c, a, h1, h2, h3, h4⟩
      exact ⟨φ.symm.trans g, v, c, a, h1, h2, fun i hi t => by simpa [h] using h3 i hi t,
        fun i hi t => by simpa [h] using h4 i hi t⟩
  have hcomp : ∀ s : Set (Fin n), L'.IsSplitComponent s ↔ L.IsSplitComponent s := fun s => by
    simp only [IsSplitComponent, hsplit]
  have hvol : ∀ s : Set (Fin n),
      Manifold3.jsjVolume ↥(⋃ i ∈ s, range (L' i))ᶜ =
        Manifold3.jsjVolume ↥(⋃ i ∈ s, range (L i))ᶜ := fun s => by
    have hset : φ '' (⋃ i ∈ s, range (L i))ᶜ = (⋃ i ∈ s, range (L' i))ᶜ := by
      rw [Set.image_compl_eq φ.bijective, Set.image_iUnion₂]
      congr 1
      refine iUnion₂_congr fun i _ => ?_
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun t => (h i t).symm)
    exact Manifold3.jsjVolume_congr ((φ.image _).trans (Homeomorph.setCongr hset))
  unfold simplicialVolume
  simp only [hcomp, hvol]

/-- The infimum in the definition does not matter when the family of Jaco-Shalen-Johannson tori
is unique up to a homeomorphism, as the decomposition theorem says it is up to isotopy: if every
minimal geometric decomposition of the complement of the non-split link `L` is the image of the
minimal geometric decomposition `𝒯` under a homeomorphism of the complement, then the simplicial
volume of `L` is the sum of the hyperbolic volumes of the pieces of `𝒯` that carry a complete
hyperbolic structure of finite volume, divided by `v₃`. -/
theorem simplicialVolume_eq_tsum_of_forall_exists_homeomorph (hL : ¬ L.IsSplitOn univ)
    {𝒯 : Set (Set ↥L.complement)} (h𝒯 : Minimal Manifold3.IsGeometricDecomposition 𝒯)
    (huniq : ∀ 𝒮 : Set (Set ↥L.complement), Minimal Manifold3.IsGeometricDecomposition 𝒮 →
      ∃ e : ↥L.complement ≃ₜ ↥L.complement, 𝒮 = (fun T => e '' T) '' 𝒯) :
    L.simplicialVolume =
      (∑' P : {P : Set ↥L.complement // (∃ x ∉ ⋃₀ 𝒯, P = connectedComponentIn (⋃₀ 𝒯)ᶜ x) ∧
          ∃ S : Hyperbolic.CompleteStructure ↥P, S.volume < ⊤},
        Hyperbolic.volume ↥P.1).toReal / Hyperbolic.v3 := by
  rw [simplicialVolume_eq_of_not_isSplitOn_univ hL,
    Manifold3.jsjVolume_complement_eq_tsum L h𝒯 huniq]

/-- A second reading of the hyperbolic pieces, as the pieces that are not Seifert fibred: for a
non-split link the simplicial volume is the infimum, over the families of Jaco-Shalen-Johannson
tori of the complement, of the sums of the hyperbolic volumes of the pieces that admit no
Seifert fibration, divided by `v₃`, when, as the theory says, a Seifert fibred piece of a torus
decomposition of the complement carries no complete hyperbolic structure of finite volume. -/
theorem simplicialVolume_eq_iInf_tsum_isEmpty_seifertFibration_div (hL : ¬ L.IsSplitOn univ)
    (h : ∀ 𝒯 : Set (Set ↥L.complement), Minimal Manifold3.IsGeometricDecomposition 𝒯 →
      ∀ x ∉ ⋃₀ 𝒯, Nonempty (Manifold3.SeifertFibration ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x)) →
        ∀ S : Hyperbolic.CompleteStructure ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x), S.volume = ⊤) :
    L.simplicialVolume =
      (⨅ (𝒯 : Set (Set ↥L.complement)) (_ : Minimal Manifold3.IsGeometricDecomposition 𝒯),
        ∑' P : {P : Set ↥L.complement // (∃ x ∉ ⋃₀ 𝒯, P = connectedComponentIn (⋃₀ 𝒯)ᶜ x) ∧
            IsEmpty (Manifold3.SeifertFibration P)},
          Hyperbolic.volume ↥(P.1 \ TopManifold.boundary 3 ↥L.complement)).toReal /
        Hyperbolic.v3 := by
  have hb := Manifold3.boundary_complement_sphere_eq_empty L
  rw [simplicialVolume_eq_of_not_isSplitOn_univ hL,
    Manifold3.jsjVolume_eq_iInf_tsum_isEmpty_seifertFibration hb]
  intro 𝒯 h𝒯 x hx hn S
  have e : ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x) ≃ₜ
      ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x \ TopManifold.boundary 3 ↥L.complement) := by
    rw [hb]
    exact (Homeomorph.setCongr (Set.sdiff_empty (s := connectedComponentIn (⋃₀ 𝒯)ᶜ x))).symm
  exact h 𝒯 h𝒯 x hx hn (S.transport e)

end General

section Values

open SphereTube

/-- Property of the source: the simplicial volume is an isotopy invariant of knots. -/
theorem simplicialVolume_eq_of_isotopicB
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.IsotopicB K') :
    K.simplicialVolume = K'.simplicialVolume := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨φ, hφ⟩ := h.coarseEquivalent_carrier_sphere
  have hset : φ '' (K.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      (K'.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    change φ '' K.carrierᶜ = K'.carrierᶜ
    rw [Set.image_compl_eq φ.bijective, hφ]
  have hc : Manifold3.jsjVolume ↥K'.complement =
      Manifold3.jsjVolume ↥K.complement :=
    Manifold3.jsjVolume_congr ((φ.image _).trans (Homeomorph.setCongr hset))
  rw [simplicialVolume_knot, simplicialVolume_knot, hc]

/-- Value of the source: the simplicial volume of the unknot is `0`; its complement is Seifert
fibred, and every complete hyperbolic structure on it has infinite volume. -/
theorem simplicialVolume_unknot : Knot.unknot.toSphere.simplicialVolume = 0 :=
  have := pathConnectedSpace_complement_knot Knot.unknot.toSphere
  simplicialVolume_eq_zero_of_seifertFibration (not_isSplitOn_of_le_one le_rfl univ)
    nonempty_seifertFibration_complement_unknot volume_eq_top_toSphere_unknot

/-- The great circle of the 3-sphere, an unknot, has simplicial volume `0`. -/
theorem simplicialVolume_greatCircle : greatCircle.simplicialVolume = 0 := by
  rw [greatCircle_eq_unknot_toSphere]
  exact simplicialVolume_unknot

/-- Value of the source: the simplicial volume of every torus knot is `0`. For `p` and `q`
non-zero the complement is Seifert fibred and carries no complete hyperbolic structure of
finite volume, and otherwise the knot is an unknot. -/
theorem simplicialVolume_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) :
    (Knot.torusKnot p q h).simplicialVolume = 0 := by
  by_cases hd : p ∣ q ∨ q ∣ p
  · exact (simplicialVolume_eq_of_isotopicB
      (Knot.torusKnot_isotopic_unknot_of_dvd p q h hd)).trans simplicialVolume_unknot
  · have hp : p ≠ 0 := fun hp => hd (Or.inr (hp ▸ dvd_zero q))
    have hq : q ≠ 0 := fun hq => hd (Or.inl (hq ▸ dvd_zero p))
    have := pathConnectedSpace_complement_knot (Knot.torusKnot p q h)
    exact simplicialVolume_eq_zero_of_seifertFibration (not_isSplitOn_of_le_one le_rfl univ)
      (Knot.nonempty_seifertFibration_complement_torusKnot p q h hp hq)
      (volume_eq_top_of_completeStructure_complement_torusKnot p q h)

/-- **Value: the Borromean rings.** The complement of the Borromean rings is hyperbolic of volume
`16 Λ(π/4)`, so their simplicial volume is `16 Λ(π/4) / v₃`. -/
theorem simplicialVolume_borromeanRings :
    Knot.borromeanRings.simplicialVolume =
      16 * Hyperbolic.lobachevsky (π / 4) / Hyperbolic.v3 := by
  obtain ⟨S, -, hS, h1, -⟩ := exists_completeStructure_complement_borromeanRings_volume_eq
  rw [simplicialVolume_eq_volume_div_of_completeStructure S (hS ▸ ENNReal.ofReal_lt_top),
    volume_complement_borromeanRings, ENNReal.toReal_ofReal (by linarith)]

/-- Numerically, the simplicial volume of the Borromean rings is `7.22…`; in particular it is
not zero. -/
theorem simplicialVolume_borromeanRings_bounds :
    7.218 < Knot.borromeanRings.simplicialVolume ∧
      Knot.borromeanRings.simplicialVolume < 7.225 := by
  obtain ⟨-, -, -, h1, h2⟩ := exists_completeStructure_complement_borromeanRings_volume_eq
  obtain ⟨h3, h4⟩ := Hyperbolic.v3_bounds
  have hpos : 0 < Hyperbolic.v3 := Hyperbolic.v3_pos
  rw [simplicialVolume_borromeanRings, lt_div_iff₀ hpos, div_lt_iff₀ hpos]
  constructor <;> nlinarith

/-- Value of the source for the figure-eight knot, `2`, from the theorem that it rests on, a
hypothesis here: if the hyperbolic volume of the complement of the figure-eight knot is
`6 Λ(π/3)`, twice the volume `v₃ = 3 Λ(π/3)` of the regular ideal tetrahedron, then the
simplicial volume of the knot is `2`. -/
theorem simplicialVolume_figureEight
    (hvol : Hyperbolic.volume ↥Knot.figureEight.toSphere.complement =
      ENNReal.ofReal (6 * Hyperbolic.lobachevsky (π / 3))) :
    Knot.figureEight.toSphere.simplicialVolume = 2 := by
  have hb := Hyperbolic.six_mul_lobachevsky_pi_div_three_bounds.1
  have hpos : 0 < Hyperbolic.lobachevsky (π / 3) := by linarith
  obtain ⟨S, hS⟩ := Hyperbolic.volume_lt_top_iff.mp (hvol ▸ ENNReal.ofReal_lt_top)
  rw [simplicialVolume_eq_volume_div_of_completeStructure S hS, hvol,
    ENNReal.toReal_ofReal (by positivity), Hyperbolic.v3_eq_three_mul_lobachevsky]
  field_simp
  norm_num

/-- Value: a split link. The unlink of two components has simplicial volume `0`, the sum of the
simplicial volumes of two unknots. -/
theorem simplicialVolume_unlink_two : (Knot.unlink 2).toSphere.simplicialVolume = 0 := by
  rw [simplicialVolume_eq_add_of_isSplitOn_univ isSplitOn_univ_unlink_two,
    simplicialVolume_eq_of_isotopicB (component_unlink_two_isotopicB 0),
    simplicialVolume_eq_of_isotopicB (component_unlink_two_isotopicB 1),
    simplicialVolume_greatCircle, add_zero]

/-- Value: a non-split link with two components. The Hopf link has simplicial volume `0`: its
one split component is the whole link, whose complement, a torus times an open interval, is
Seifert fibred and carries no complete hyperbolic structure of finite volume. -/
theorem simplicialVolume_complexHopf : Kirby.complexHopf.simplicialVolume = 0 :=
  simplicialVolume_eq_zero_of_seifertFibration not_isSplitOn_univ_complexHopf
    Kirby.nonempty_seifertFibration_complement_complexHopf
    Kirby.volume_eq_top_of_completeStructure_complement_complexHopf

/-- **Value: a split link with a hyperbolic split component.** The Borromean rings together
with a distant unknot form a split link of four components. Its split components are the three
rings, whose complement is hyperbolic of volume `16 Λ(π/4)`, and the unknot, which contributes
nothing; so its simplicial volume is `16 Λ(π/4) / v₃`, that of the Borromean rings. -/
theorem simplicialVolume_borromeanUnknot :
    Knot.borromeanUnknot.simplicialVolume =
      16 * Hyperbolic.lobachevsky (π / 4) / Hyperbolic.v3 := by
  have hne : (range (Fin.castAdd 1 : Fin 3 → Fin (3 + 1)) : Set (Fin (3 + 1))) ≠
      {Fin.natAdd 3 (0 : Fin 1)} := fun h => by
    have h0 : Fin.castAdd 1 (0 : Fin 3) ∈ ({Fin.natAdd 3 (0 : Fin 1)} : Set (Fin (3 + 1))) := by
      rw [← h]
      exact ⟨0, rfl⟩
    exact Knot.castAdd_ne_natAdd_zero 0 (mem_singleton_iff.1 h0)
  have h1 : (∑ᶠ (s : Set (Fin (3 + 1)))
      (_ : s = range (Fin.castAdd 1 : Fin 3 → Fin (3 + 1)) ∨ s = {Fin.natAdd 3 (0 : Fin 1)}),
      (Manifold3.jsjVolume ↥(⋃ i ∈ s, range (Knot.borromeanUnknot i))ᶜ).toReal) =
      (Manifold3.jsjVolume
          ↥(⋃ i ∈ range (Fin.castAdd 1 : Fin 3 → Fin (3 + 1)),
            range (Knot.borromeanUnknot i))ᶜ).toReal +
        (Manifold3.jsjVolume
          ↥(⋃ i ∈ ({Fin.natAdd 3 (0 : Fin 1)} : Set (Fin (3 + 1))),
            range (Knot.borromeanUnknot i))ᶜ).toReal :=
    finsum_mem_pair (f := fun s : Set (Fin (3 + 1)) =>
      (Manifold3.jsjVolume ↥(⋃ i ∈ s, range (Knot.borromeanUnknot i))ᶜ).toReal) hne
  have hset : ((⋃ i ∈ range (Fin.castAdd 1 : Fin 3 → Fin (3 + 1)),
      range (Knot.borromeanUnknot i))ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      (Knot.borromeanRings.complement : Set _) := by
    change _ = Knot.borromeanRings.carrierᶜ
    rw [Knot.biUnion_range_castAdd_borromeanUnknot]
  obtain ⟨S, -, hS, hpos, -⟩ := exists_completeStructure_complement_borromeanRings_volume_eq
  have hv1 : Manifold3.jsjVolume
      ↥(⋃ i ∈ range (Fin.castAdd 1 : Fin 3 → Fin (3 + 1)), range (Knot.borromeanUnknot i))ᶜ =
      ENNReal.ofReal (16 * Hyperbolic.lobachevsky (π / 4)) := by
    rw [Manifold3.jsjVolume_congr (Homeomorph.setCongr hset).symm]
    change Manifold3.jsjVolume ↥Knot.borromeanRings.complement = _
    rw [Manifold3.jsjVolume_eq_volume_of_completeStructure S
      (hS ▸ ENNReal.ofReal_lt_top), volume_complement_borromeanRings]
  have hfar : Knot.farCircle.simplicialVolume = 0 :=
    (simplicialVolume_eq_of_isotopicB (component_unlink_two_isotopicB 1)).trans
      simplicialVolume_greatCircle
  have hv2 : (Manifold3.jsjVolume
      ↥(⋃ i ∈ ({Fin.natAdd 3 (0 : Fin 1)} : Set (Fin (3 + 1))),
        range (Knot.borromeanUnknot i))ᶜ).toReal = 0 := by
    rw [jsjVolume_compl_biUnion_singleton, Knot.component_borromeanUnknot_natAdd]
    rw [simplicialVolume_knot, div_eq_zero_iff] at hfar
    exact hfar.resolve_right Hyperbolic.v3_pos.ne'
  unfold simplicialVolume
  simp only [Knot.isSplitComponent_borromeanUnknot_iff]
  rw [h1, hv1, hv2, add_zero, ENNReal.toReal_ofReal (by linarith)]

/-- Degenerate case: the link without components has simplicial volume `0`; its complement is
the 3-sphere, which is Seifert fibred and, being compact and simply connected, carries no
complete hyperbolic structure. -/
theorem simplicialVolume_fin_zero
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) : L.simplicialVolume = 0 := by
  have hset : (L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = univ := by
    change L.carrierᶜ = univ
    simp [carrier]
  have e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ ↥L.complement :=
    ((Homeomorph.setCongr hset).trans (Homeomorph.Set.univ _)).symm
  have hv : Manifold3.jsjVolume ↥L.complement = 0 :=
    Manifold3.iInf_minimal_tsum_eq_zero_of_homeomorph_sphere e
      fun P => Hyperbolic.volume ↥(P \ TopManifold.boundary 3 ↥L.complement)
  rw [simplicialVolume_eq_of_not_isSplitOn_univ (not_isSplitOn_of_le_one (by norm_num) univ), hv]
  simp

end Values

end Link

end Knot
