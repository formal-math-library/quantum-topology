/-
Tests of the Seifert genus of knots in the 3-sphere.
-/
import Canon.Knot.SeifertGenus
import Canon.Knot.ConnectedSum
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Knot.Torus
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.Knot.GenusSum
import Canon.Lemmas.Knot.OpenBookSeifert
import Canon.Lemmas.Knot.OpenBookUnknot
import Canon.Lemmas.Knot.PrimeGenus
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.SeifertDisc
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SeifertSphere
import Canon.Lemmas.Knot.TrefoilFibration

/-!
# Tests of the Seifert genus

* Values: the unknot of the 3-sphere, the great circle `x₂ = x₃ = 0`, has Seifert genus zero; the
  trefoil, as the torus knot `T(3, 2)` and as the image of either trefoil of `ℝ³`, has Seifert
  genus one; every natural number is the Seifert genus of some knot.
* The minimum matters: the unknot bounds a torus with one hole, which does not realise its Seifert
  genus; the trefoil bounds no disc, and so it is not isotopic to the unknot.
* Properties: the Seifert genus is attained by a Seifert surface of every knot and is a lower
  bound for the genera of all of them; it depends only on the image of the knot, and it is
  unchanged by isotopies, by reversal of the knot and by diffeomorphisms of the sphere; the knots
  of Seifert genus zero are those that bound a disc, and a homeomorphism of the sphere carries
  each of them onto the unknot; the Seifert genus of a connected sum is the sum of the Seifert
  genera.
* Other settings: the Seifert genus is the value of `Knot.genus` on knots of the 3-sphere, and
  a knot of `ℝ³` has the same genus in `ℝ³` as its image under the inverse stereographic
  projection has Seifert genus.
-/

namespace Knot

namespace SeifertGenusSanity

open scoped Manifold ContDiff

/-! ### Other settings -/

/-- On knots of the 3-sphere the Seifert genus is the genus `Knot.genus`, which is stated for
knots in any 3-manifold. -/
theorem seifertGenus_eq_genus (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    seifertGenus K = genus K :=
  rfl

/-- The image in the 3-sphere of a knot of `ℝ³`, under the inverse stereographic projection, has
Seifert genus the genus of the knot in `ℝ³`. -/
theorem seifertGenus_toSphere (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    seifertGenus K.toSphere = genus K :=
  Knot.genus_toSphere K

/-! ### Values -/

/-- The unknot of the 3-sphere, the great circle `x₂ = x₃ = 0`, has Seifert genus zero. -/
theorem seifertGenus_unknot : seifertGenus Knot.unknot.toSphere = 0 :=
  Knot.OpenBook.genus_unknot_toSphere

/-- The trefoil has Seifert genus one: the torus knot `T(3, 2)` of the 3-sphere, the curve
`t ↦ (e^{2it}, e^{3it}) / √2`, bounds a torus with one hole and no disc. -/
theorem seifertGenus_trefoil : seifertGenus (Knot.torusKnot 3 2 (by decide)) = 1 :=
  Knot.TrefoilFibre.genus_torusKnot_three_two (by decide)

/-- The right-handed trefoil of `ℝ³`, seen in the 3-sphere, has Seifert genus one. -/
theorem seifertGenus_rightTrefoil : seifertGenus Knot.rightTrefoil.toSphere = 1 :=
  (Knot.genus_eq_of_isotopic_sphere
    (Knot.TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide))).trans
    (Knot.TrefoilFibre.genus_torusKnot_three_two (by decide))

/-- The left-handed trefoil of `ℝ³`, seen in the 3-sphere, has Seifert genus one as well: the
Seifert genus does not tell a knot from its mirror image. -/
theorem seifertGenus_leftTrefoil : seifertGenus Knot.leftTrefoil.toSphere = 1 := by
  have h := Knot.genus_mirror_toSphere Knot.leftTrefoil
  change seifertGenus Knot.rightTrefoil.toSphere = seifertGenus Knot.leftTrefoil.toSphere at h
  rw [← h, seifertGenus_rightTrefoil]

/-- Every natural number is the Seifert genus of a knot of the 3-sphere: a connected sum of `n`
trefoils has Seifert genus `n`. -/
theorem exists_seifertGenus_eq (n : ℕ) :
    ∃ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, seifertGenus K = n := by
  obtain ⟨K, hK⟩ := Knot.exists_isIteratedConnectedSum (List.replicate n Knot.rightTrefoil)
  refine ⟨K.toSphere, ?_⟩
  have h1 : genus Knot.rightTrefoil = 1 := by
    rw [← Knot.genus_toSphere]
    exact seifertGenus_rightTrefoil
  rw [seifertGenus_toSphere, hK.genus_eq_sum, List.map_replicate, List.sum_replicate, h1]
  simp

/-! ### The minimum matters -/

/-- Not every Seifert surface realises the Seifert genus: the unknot of the 3-sphere, of Seifert
genus zero, also bounds a torus with one hole. -/
theorem exists_isSeifertSurface_unknot_seifertGenus_lt :
    ∃ (F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (g : ℕ),
      IsSeifertSurface Knot.unknot.toSphere F ∧ Surface.IsOfType F g 1 0 ∧
        seifertGenus Knot.unknot.toSphere < g :=
  ⟨_, 1, Knot.isSeifertSurface_unknot_toSphere_handleSurface,
    Knot.isOfType_stereoInv_image_handleSurface, by rw [seifertGenus_unknot]; exact Nat.one_pos⟩

/-- The trefoil bounds no disc: no Seifert surface of the torus knot `T(3, 2)` has genus zero. -/
theorem not_isOfType_zero_of_isSeifertSurface_trefoil
    {F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsSeifertSurface (Knot.torusKnot 3 2 (by decide)) F) : ¬ Surface.IsOfType F 0 1 0 :=
  fun h0 => Knot.not_isSeifertSurface_torusKnot_three_two_disc (by decide) ⟨F, h, h0⟩

/-- The Seifert genus tells the trefoil from the unknot: the torus knot `T(3, 2)` is not isotopic
to the unknot of the 3-sphere. -/
theorem not_isotopic_trefoil_unknot :
    ¬ (Knot.torusKnot 3 2 (by decide)).IsotopicB Knot.unknot.toSphere := fun h => by
  have h1 := Knot.genus_eq_of_isotopic_sphere h
  change seifertGenus (Knot.torusKnot 3 2 (by decide)) = seifertGenus Knot.unknot.toSphere at h1
  rw [seifertGenus_trefoil, seifertGenus_unknot] at h1
  exact one_ne_zero h1

/-! ### Properties -/

/-- The Seifert genus of a knot is at most the genus of each of its Seifert surfaces. -/
theorem seifertGenus_le {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {g : ℕ}
    (h : IsSeifertSurface K F) (hg : Surface.IsOfType F g 1 0) : seifertGenus K ≤ g :=
  Knot.genus_le h hg

/-- The Seifert genus is attained: every knot of the 3-sphere has a Seifert surface whose genus
is the Seifert genus of the knot.  In particular every knot has a Seifert surface, so the value
of a knot without Seifert surfaces is never used. -/
theorem exists_isSeifertSurface_isOfType_seifertGenus
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSeifertSurface K F ∧ Surface.IsOfType F (seifertGenus K) 1 0 := by
  obtain ⟨F, hF⟩ := Knot.exists_isSeifertSurface_sphere K
  exact Knot.exists_isSeifertSurface_genus hF

/-- The Seifert genus of a knot is `g₀` exactly when the knot has a Seifert surface of genus `g₀`
and none of smaller genus. -/
theorem seifertGenus_eq_iff (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (g₀ : ℕ) :
    seifertGenus K = g₀ ↔
      (∃ F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsSeifertSurface K F ∧ Surface.IsOfType F g₀ 1 0) ∧
      ∀ (F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (g : ℕ),
        IsSeifertSurface K F → Surface.IsOfType F g 1 0 → g₀ ≤ g := by
  obtain ⟨F, hF⟩ := Knot.exists_isSeifertSurface_sphere K
  exact Knot.genus_eq_iff hF

/-- The knots of Seifert genus zero are the knots that bound a disc. -/
theorem seifertGenus_eq_zero_iff
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    seifertGenus K = 0 ↔
      ∃ F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsSeifertSurface K F ∧ Surface.IsOfType F 0 1 0 := by
  obtain ⟨F, hF⟩ := Knot.exists_isSeifertSurface_sphere K
  refine Knot.genus_eq_zero_iff.trans ⟨fun h => h.elim id fun h' => absurd hF (h' F), Or.inl⟩

/-- A knot of Seifert genus zero is unknotted: a homeomorphism of the 3-sphere carries it onto
the great circle `x₂ = x₃ = 0`, the unknot. -/
theorem exists_homeomorph_image_carrier_eq_of_seifertGenus_eq_zero
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : seifertGenus K = 0) :
    ∃ ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ψ '' K.carrier = {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} := by
  obtain ⟨F, hF⟩ := Knot.exists_isSeifertSurface_sphere K
  obtain ⟨ψ, hψ⟩ := Knot.coarseEquivalent_unknot_toSphere_of_genus_eq_zero hF h
  refine ⟨ψ, hψ.trans ?_⟩
  rw [Knot.OpenBook.carrier_unknot_toSphere]
  exact Set.ext fun x => Knot.OpenBook.mem_axis_iff

/-- The Seifert genus depends only on the image of the knot, not on its parametrization. -/
theorem seifertGenus_congr {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.carrier = K'.carrier) : seifertGenus K = seifertGenus K' :=
  Knot.genus_congr h

/-- Reversing the direction of a knot does not change its Seifert genus. -/
theorem seifertGenus_reverse (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    seifertGenus K.reverse = seifertGenus K :=
  Knot.genus_reverse K

/-- The Seifert genus is an invariant of knots: isotopic knots of the 3-sphere have the same
Seifert genus. -/
theorem seifertGenus_eq_of_isotopic
    {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.IsotopicB K') :
    seifertGenus K = seifertGenus K' :=
  Knot.genus_eq_of_isotopic_sphere h

/-- A diffeomorphism of the 3-sphere, whether or not it preserves the orientation, carries a knot
to a knot of the same Seifert genus. -/
theorem seifertGenus_mapDiffeo (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    seifertGenus (K.mapDiffeo Φ) = seifertGenus K :=
  Knot.genus_mapDiffeo K Φ

/-- The Seifert genus is additive: if the knot `K` of `ℝ³` is a connected sum of the knots `K₁`
and `K₂`, then in the 3-sphere the Seifert genus of `K` is the sum of those of `K₁` and `K₂`. -/
theorem seifertGenus_toSphere_eq_add {K₁ K₂ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Knot.IsConnectedSum K₁ K₂ K) :
    seifertGenus K.toSphere = seifertGenus K₁.toSphere + seifertGenus K₂.toSphere := by
  rw [seifertGenus_toSphere, seifertGenus_toSphere, seifertGenus_toSphere]
  exact Knot.genus_eq_add_of_isConnectedSum h

end SeifertGenusSanity

end Knot
