/-
Tests for the genus of an oriented link.
-/
import Canon.Knot.LinkGenus
import Canon.Knot.SeifertMatrix.Sanity
import Canon.Knot.SeifertGenus.Sanity
import Canon.Knot.Signature.Sanity
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.Knot.TorusLinkGenus
import Canon.Lemmas.Surface.FirstHomology

/-!
# Tests for the genus of an oriented link

* Values: the unknot, the two circles around a flat annulus and the Hopf link have genus zero,
  the two trefoils have genus one.
* The minimum matters: the unknot also bounds an oriented surface of genus one.
* The directions matter: the closed braid `σ₁ ^ 4` has positive genus, and with one of its two
  components turned round it has genus zero.
* For knots the genus is `Knot.genus`, the least genus of unoriented Seifert surfaces.
* The genus is attained, it is the least `g` for which some Seifert matrix of a link with `n`
  components has size `2 g + n - 1`, it bounds the signature, and isotopic links have the same
  genus.
-/

namespace Knot

open scoped Manifold ContDiff Topology

namespace LinkGenusSanity

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

theorem genus_le (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) {g : ℕ} (hg : Surface.IsOfType F g n 0) :
    L.genus ≤ g :=
  Nat.sInf_le ⟨F, ν, h, hg⟩

/-- The unknot has genus zero: it bounds the flat disc. -/
theorem genus_unknot : unknot.genus = 0 :=
  Nat.le_zero.1 (genus_le _ isOrientedSeifertSurface_unknot_planeDisc planeDisc_isOfType)

/-- The two circles bounding a flat annulus, directed as its oriented boundary, have genus
zero. -/
theorem genus_annulusLink : annulusLink.genus = 0 :=
  Nat.le_zero.1 (genus_le _ isOrientedSeifertSurface_annulusLink_planeAnnulus
    (Surface.isOfType_cylinder.of_homeomorph annulusHomeomorph.symm))

/-- The Hopf link, the boundary of the band with one full twist, has genus zero. -/
theorem genus_bandLink : bandLink.genus = 0 :=
  Nat.le_zero.1 (genus_le _ isOrientedSeifertSurface_bandLink_twistedBand
    (Surface.isOfType_cylinder.of_homeomorph bandHomeomorph.symm))

/-- The minimum matters: the unknot bounds an oriented surface of genus one. -/
theorem exists_isOrientedSurface_genus_lt :
    ∃ (F : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertMatrix.IsOrientedSurface unknot F ν ∧ Surface.IsOfType F 1 1 0 ∧
        unknot.genus < 1 :=
  ⟨_, _, isOrientedSeifertSurface_unknot_handleSurface, isOfType_handleSurface,
    by rw [genus_unknot]; exact Nat.one_pos⟩

/-- For a knot the orientation puts no condition on the surfaces: the genus is `Knot.genus`. -/
theorem genus_eq_knotGenus (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.genus = Knot.genus K := by
  unfold Link.genus Knot.genus
  congr 1
  ext g
  constructor
  · rintro ⟨F, ν, h, hg⟩
    exact ⟨F, ((isOrientedSeifertSurface_iff_isSeifertSurface K F ν).1 h).1, hg⟩
  · rintro ⟨F, h, hg⟩
    obtain ⟨ν, -, hν, -⟩ := h.exists_isSeifertMatrixOn hg
    exact ⟨F, ν, hν, hg⟩

/-- The right-handed trefoil has genus one. -/
theorem genus_rightTrefoil : rightTrefoil.genus = 1 := by
  rw [genus_eq_knotGenus, ← Knot.genus_toSphere]
  exact SeifertGenusSanity.seifertGenus_rightTrefoil

/-- The left-handed trefoil has genus one. -/
theorem genus_leftTrefoil : leftTrefoil.genus = 1 := by
  have h := genus_rightTrefoil
  rw [genus_eq_knotGenus, rightTrefoil, Knot.genus_mirror] at h
  rwa [genus_eq_knotGenus]

/-- The genus of a link with at least one component is attained. -/
theorem exists_isOfType_genus (hn : 0 < n) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (F : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertMatrix.IsOrientedSurface L F ν ∧ Surface.IsOfType F L.genus n 0 := by
  obtain ⟨r, A, F, ν, hF, -⟩ := DeterminantSanity.exists_isSeifertMatrix_link hn L
  obtain ⟨g, hg⟩ := hF.1
  exact Nat.sInf_mem (s := {g | ∃ F ν, IsSeifertMatrix.IsOrientedSurface L F ν ∧
    Surface.IsOfType F g n 0}) ⟨g, F, ν, hF, hg⟩

/-- The size of every Seifert matrix is at least `2 g(L) + n - 1`. -/
theorem two_mul_genus_add_le (hn : 0 < n) {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsSeifertMatrix L A) : 2 * L.genus + n ≤ r + 1 := by
  obtain ⟨F, ν, hF, hS⟩ := hA
  obtain ⟨x₀, hx⟩ := hS.exists_finrank_eq
  obtain ⟨g, hg⟩ := hF.1
  obtain ⟨r', ⟨e⟩, hr', -⟩ := hg.exists_addEquiv_abelianization x₀
  have h3 := e.toIntLinearEquiv.finrank_eq
  rw [Module.finrank_fin_fun, hx] at h3
  have := hr' hn
  have := genus_le L hF hg
  omega

/-- Some Seifert matrix of a link has size `2 g(L) + n - 1`. -/
theorem exists_isSeifertMatrix_genus {m : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)) :
    ∃ A : Matrix (Fin (2 * L.genus + m)) (Fin (2 * L.genus + m)) ℤ, IsSeifertMatrix L A := by
  obtain ⟨F, ν, hF, hg⟩ := exists_isOfType_genus m.succ_pos L
  obtain ⟨r, x₀, a, b, hsm, hb⟩ := hF.exists_basis_smooth_loops
  obtain ⟨S, hS, -⟩ := hF.exists_isSeifertMatrix a b hsm hb
  obtain ⟨r', ⟨e⟩, hr', -⟩ := hg.exists_addEquiv_abelianization x₀
  have h3 := e.toIntLinearEquiv.finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_eq_card_basis b, Fintype.card_fin] at h3
  have := hr' m.succ_pos
  obtain rfl : r = 2 * L.genus + m := by omega
  exact ⟨S, hS⟩

/-- The signature bounds the genus: `|σ(L)| ≤ 2 g(L) + n - 1`. -/
theorem abs_signature_le {m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)} {s : ℤ}
    (hs : IsSignature L s) : |s| ≤ 2 * L.genus + m := by
  obtain ⟨A, hA⟩ := exists_isSeifertMatrix_genus L
  exact_mod_cast SignatureSanity.IsSignature.abs_le hs hA

/-- Isotopic links have the same genus. -/
theorem genus_eq_of_isotopic (hn : 0 < n) {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') : L.genus = L'.genus := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  obtain ⟨A, hA⟩ := exists_isSeifertMatrix_genus L
  obtain ⟨A', hA'⟩ := exists_isSeifertMatrix_genus L'
  have h1 := two_mul_genus_add_le hn (hA.of_isotopic h)
  have h2 := two_mul_genus_add_le hn (hA'.of_isotopic h.symm)
  omega

/-- The directions of the components matter: the torus link of type `(2, 4)` with parallel
strands has positive genus, and with one component turned round genus zero. -/
theorem genus_torusLink :
    1 ≤ TorusLink.parallel.genus ∧
      (TorusLink.parallel.reorient ![true, false]).genus = 0 := by
  obtain ⟨F, ν, hF, hg⟩ := exists_isOfType_genus Nat.two_pos TorusLink.parallel
  obtain ⟨F', ν', hF', hg'⟩ := TorusLink.exists_annulus
  exact ⟨TorusLink.one_le_of_isOrientedSurface hF hg, Nat.le_zero.1 (genus_le _ hF' hg')⟩

end LinkGenusSanity

end Knot
