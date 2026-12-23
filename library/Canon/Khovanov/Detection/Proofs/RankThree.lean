/-
Hat grid homology and the second coefficient of the Conway polynomial.
-/
import Canon.Grid.EulerCharacteristic.Proofs
import Canon.Lemmas.GridConcordance.Mirror.SignedHatMirror
import Canon.Lemmas.Homology.SyntheticSpectralSequence
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.LinkPoly.ConwayParity
import Canon.Lemmas.MelvinMorton.AlexanderConway

/-!
# Hat grid homology and the second Conway coefficient

The Euler characteristic of the hat grid homology of a knot over a field is its symmetric Alexander
polynomial.  So the signed dimensions of the homology are symmetric in the Alexander grading, their
sum is a sign, and their sum weighted by the squared gradings is the coefficient of `z ^ 2` of the
Conway polynomial, up to the factor two and that sign.

## Main results

* `KnotFloer.exists_classes`: what the Euler characteristic says of the classes.
* `KnotFloer.exists_classes_of_genus`: the same with classes in the gradings of the genus.
-/

open scoped Manifold DirectSum
open Metric LaurentPolynomial

namespace KnotFloer

/-- The coefficient of `h ^ 2` of the symmetrised Alexander polynomial of a knot at `t = e ^ h` is
that of `z ^ 2` of the Conway polynomial. -/
theorem coeff_two_expExpansion_symmetrizedAlexander {D : Diagram.PD} (o : D.Orientation)
    (h : D.numComponentsB = 1) :
    PowerSeries.coeff 2 (expExpansion (1 / 2) (LinkPoly.symmetrizedAlexander D o)) =
      ((LinkPoly.conway D o).coeff 2 : ℚ) := by
  set Q := LinkPoly.conway D o
  have h0 := LinkPoly.coeff_zero_conway_of_numComponents_eq_one D o h
  have h1 := LinkPoly.coeff_conway_of_odd D o h odd_one
  obtain ⟨R, hR⟩ : (Polynomial.X : Polynomial ℤ) ^ 3 ∣
      Q - (1 + Polynomial.C (Q.coeff 2) * Polynomial.X ^ 2) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    interval_cases d <;> simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, h0, h1, Q]
  set z := expExpansion (1 / 2) (T 1 - T (-1))
  have hz : PowerSeries.constantCoeff z = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [z, map_sub, expExpansion_T_eq_expUnit, PowerSeries.coeff_coe_expUnit]
    simp
  obtain ⟨w, hw⟩ := PowerSeries.X_dvd_iff.2 hz
  have hw0 : PowerSeries.constantCoeff w = 1 := by
    have := congrArg (PowerSeries.coeff 1) hw
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    rw [← this]
    simp [z, expExpansion_T_eq_expUnit, PowerSeries.coeff_coe_expUnit]
    norm_num
  have he : expExpansion (1 / 2) (LinkPoly.symmetrizedAlexander D o) =
      1 + PowerSeries.C (Q.coeff 2 : ℚ) * z ^ 2 +
        z ^ 3 * expExpansion (1 / 2) (Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) R) := by
    rw [LinkPoly.symmetrizedAlexander, ← sub_add_cancel (LinkPoly.conway D o)
      (1 + Polynomial.C (Q.coeff 2) * Polynomial.X ^ 2), hR]
    simp [z, eq_intCast]
    ring
  rw [he, hw, mul_pow, mul_pow, map_add, map_add, mul_left_comm, mul_assoc (PowerSeries.X ^ 3)]
  simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one, hw0]

/-- A knot and its mirror image in the sphere have the same genus. -/
theorem genus_sphereMirror (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Knot.genus K.sphereMirror = Knot.genus K := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine Knot.genus_eq_of_diffeomorph (Manifold.sphereDiffeomorph (n := 3) Knot.sphereMirrorMap)
    le_top ?_
  simp only [Knot.Link.sphereMirror, Knot.Link.rotate, Knot.Link.carrier_map]
  rfl

/-- **The classes of hat grid homology seen by the Conway polynomial.**  The signed dimensions of
the hat grid homology of a knot over a field are symmetric in the Alexander grading, their sum is a
sign, and the sum of the squared gradings is given by the `z ^ 2` Conway coefficient. -/
theorem exists_classes {k : Type} [Field k]
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {D : Diagram.PD}
    {o : D.Orientation} (hD : D.IsDiagramOfSphere o K) {n : ℕ} {G : Grid.Diagram n}
    (hG : G.Presents K) (S : Grid.SignAssignment n) (c : Fin n) {r : ℤ × ℤ → ℕ}
    (hr : ∀ b, r b = Module.finrank k (G.gridHomology k S.sign {c} b.1 fun _ => (b.2 : ℚ))) :
    ∃ (t : Finset (ℤ × ℤ)) (ε : ℤˣ), (∀ b, r b ≠ 0 → b ∈ t) ∧
      ∑ b ∈ t, r b = Module.finrank k
        (⨁ MA : ℤ × ℤ, G.gridHomology k S.sign {c} MA.1 fun _ => (MA.2 : ℚ)) ∧
      (∀ A : ℤ, ∑ b ∈ t, (if b.2 = -A then (b.1.negOnePow : ℤ) * r b else 0) =
        ∑ b ∈ t, if b.2 = A then (b.1.negOnePow : ℤ) * r b else 0) ∧
      ∑ b ∈ t, (b.1.negOnePow : ℤ) * r b = ε ∧
      ∑ b ∈ t, (b.1.negOnePow : ℤ) * r b * b.2 ^ 2 = 2 * (LinkPoly.conway D o).coeff 2 * ε := by
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  have hfin : ∀ b : ℤ × ℤ,
      Module.Finite k (G.gridHomology k S.sign {c} b.1 fun _ => (b.2 : ℚ)) :=
    fun b => G.finite_gridHomology k S.sign {c} _ _
  have : Module.Finite k
      (⨁ MA : ℤ × ℤ, G.gridHomology k S.sign {c} MA.1 fun _ => (MA.2 : ℚ)) := by
    refine Grid.finite_directSum_of_finite_nontrivial (R := k) _
      ((Set.finite_range fun x : Equiv.Perm (Fin (m + 2)) =>
        ((G.maslov x, ⌊G.alexander x (G.comp c)⌋) : ℤ × ℤ)).subset fun MA hMA => ?_)
    have : Nontrivial (G.gridHomology k S.sign {c} MA.1 fun _ => (MA.2 : ℚ)) := hMA
    have := hfin MA
    obtain ⟨x, hM, hA⟩ := GridConcordance.exists_maslov_eq_of_finrank_singleton_ne_zero k G
      hG.comp_eq (S.isSignFunction k) c MA.1 MA.2 (Module.finrank_pos).ne'
    exact ⟨x, Prod.ext hM (by simp [hA])⟩
  obtain ⟨t, ht⟩ := SyntheticSpectralSequence.exists_finset_subsingleton k
    fun b : ℤ × ℤ => (G.gridHomology k S.sign {c} b.1 fun _ => (b.2 : ℚ) : Type)
  have hmem : ∀ b, r b ≠ 0 → b ∈ t := fun b hb => by
    by_contra hbt
    exact hb ((hr b).trans (haveI := ht b hbt; Module.finrank_zero_of_subsingleton))
  -- the Euler characteristic
  obtain ⟨ε, hε⟩ := G.exists_mapDomain_gradedEulerChar_eq_symmetrizedAlexander K hG c D o hD k
    (S.isSignFunction k)
  have hχ : (Module.gradedEulerChar k fun d s : ℤ => G.gridHomology k S.sign {c} d
      fun _ => (s : ℚ)) =
      ∑ b ∈ t, (AddMonoidAlgebra.single b.2 ((b.1.negOnePow : ℤ) * r b) : ℤ[T;T⁻¹]) := by
    simp only [hr]
    refine finsum_eq_sum_of_support_subset _ fun b hb => ?_
    refine hmem b fun h0 => hb ?_
    rw [hr] at h0
    simp [h0]
  have hmap : AddMonoidAlgebra.mapDomain (fun s : ℤ => 2 * s)
      (∑ b ∈ t, (AddMonoidAlgebra.single b.2 ((b.1.negOnePow : ℤ) * r b) : ℤ[T;T⁻¹])) =
      ∑ b ∈ t, C ((b.1.negOnePow : ℤ) * r b) * T (2 * b.2) := by
    refine (map_sum (AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))) _ t).trans
      (Finset.sum_congr rfl fun b _ => ?_)
    exact AddMonoidAlgebra.mapDomain_single.trans (LaurentPolynomial.single_eq_C_mul_T _ _)
  rw [hχ, hmap] at hε
  have hinv : invert (∑ b ∈ t, C ((b.1.negOnePow : ℤ) * r b) * T (2 * b.2)) =
      ∑ b ∈ t, C ((b.1.negOnePow : ℤ) * r b) * T (2 * b.2) := by
    rw [hε, map_zsmul,
      LinkPoly.invert_symmetrizedAlexander_of_numComponents_eq_one D o hD.numComponents_eq]
  refine ⟨t, ε, hmem, ?_, fun A => ?_, ?_, ?_⟩
  · simp only [hr]
    exact (Module.finrank_directSum_of_subsingleton (R := k) _ t ht).symm
  · have e : ∀ (x k : ℤ), invert (C x * T k : ℤ[T;T⁻¹]) =
        AddMonoidAlgebra.single (-k) x := fun x k => by
      rw [map_mul, invert_C, invert_T]
      exact (LaurentPolynomial.single_eq_C_mul_T x (-k)).symm
    have h := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff (2 * A)) hinv
    rw [map_sum] at h
    simp only [e] at h
    simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (h.trans (Finset.sum_congr rfl
      fun b _ => ?_))
    · exact if_congr (by omega) rfl rfl
    · exact if_congr (by omega) rfl rfl
  · have h := congrArg (eval₂ (RingHom.id ℤ) 1) hε
    rw [map_zsmul,
      LinkPoly.eval₂_one_symmetrizedAlexander_of_numComponents_eq_one D o hD.numComponents_eq,
      map_sum, smul_eq_mul, mul_one] at h
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h
    rw [eval₂_C_mul_T, RingHom.id_apply, one_zpow, Units.val_one, mul_one]
  · have e : ∀ (x k : ℤ), PowerSeries.coeff 2 (expExpansion (1 / 2) (C x * T (2 * k))) =
        ((x * k ^ 2 : ℤ) : ℚ) / 2 := fun x k => by
      rw [show (C x : ℤ[T;T⁻¹]) * T (2 * k) = x • T (2 * k) by rw [zsmul_eq_mul, eq_intCast C],
        map_zsmul, map_zsmul, expExpansion_T_eq_expUnit, PowerSeries.coeff_coe_expUnit,
        zsmul_eq_mul]
      norm_num [Nat.factorial]
      ring
    have h := congrArg (fun f : ℤ[T;T⁻¹] => PowerSeries.coeff 2 (expExpansion (1 / 2) f)) hε
    simp only [map_sum, e, ← Finset.sum_div] at h
    rw [map_zsmul, map_zsmul, coeff_two_expExpansion_symmetrizedAlexander o hD.numComponents_eq,
      zsmul_eq_mul] at h
    rw [div_eq_iff two_ne_zero, ← Int.cast_sum] at h
    have h' : ((∑ b ∈ t, (b.1.negOnePow : ℤ) * r b * b.2 ^ 2 : ℤ) : ℚ) =
        ((2 * (LinkPoly.conway D o).coeff 2 * ε : ℤ) : ℚ) := by
      push_cast at h ⊢; linarith
    exact_mod_cast h'

/-- **The classes in the gradings of the genus.**  Granted the homology in the grading of the genus
`g` of a knot and of its mirror image, the classes of `exists_classes` have some in the gradings
`g` and `-g`. -/
theorem exists_classes_of_genus {k : Type} [Field k]
    (hgenus : ∀ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ)
      (G : Grid.Diagram n), G.Presents K' → ∀ (S : Grid.SignAssignment n) (c : Fin n),
        Nontrivial (⨁ d : ℤ, G.gridHomology k S.sign {c} d fun _ => ((Knot.genus K' : ℕ) : ℚ)))
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {D : Diagram.PD}
    {o : D.Orientation} (hD : D.IsDiagramOfSphere o K) {n : ℕ} {G : Grid.Diagram n}
    (hG : G.Presents K) (S : Grid.SignAssignment n) (c : Fin n) :
    ∃ (t : Finset (ℤ × ℤ)) (r : ℤ × ℤ → ℕ) (ε : ℤˣ) (p q : ℤ × ℤ),
      p ∈ t ∧ q ∈ t ∧ r p ≠ 0 ∧ r q ≠ 0 ∧ p.2 = (Knot.genus K : ℤ) ∧
      q.2 = -(Knot.genus K : ℤ) ∧
      ∑ b ∈ t, r b = Module.finrank k
        (⨁ MA : ℤ × ℤ, G.gridHomology k S.sign {c} MA.1 fun _ => (MA.2 : ℚ)) ∧
      (∀ A : ℤ, ∑ b ∈ t, (if b.2 = -A then (b.1.negOnePow : ℤ) * r b else 0) =
        ∑ b ∈ t, if b.2 = A then (b.1.negOnePow : ℤ) * r b else 0) ∧
      ∑ b ∈ t, (b.1.negOnePow : ℤ) * r b = ε ∧
      ∑ b ∈ t, (b.1.negOnePow : ℤ) * r b * b.2 ^ 2 = 2 * (LinkPoly.conway D o).coeff 2 * ε ∧
      ∑ b ∈ t.filter (fun b => b.2 = (Knot.genus K : ℤ)), r b = Module.finrank k
        (⨁ d : ℤ, G.gridHomology k S.sign {c} d fun _ => ((Knot.genus K : ℕ) : ℚ)) := by
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  set r : ℤ × ℤ → ℕ := fun b =>
    Module.finrank k (G.gridHomology k S.sign {c} b.1 fun _ => (b.2 : ℚ)) with hr
  set g : ℤ := (Knot.genus K : ℤ) with hgdef
  obtain ⟨t, ε, hmem, hsum, hsym, h1, h2⟩ := exists_classes hD hG S c (r := r) fun _ => rfl
  have hfin : ∀ b : ℤ × ℤ,
      Module.Finite k (G.gridHomology k S.sign {c} b.1 fun _ => (b.2 : ℚ)) :=
    fun b => G.finite_gridHomology k S.sign {c} _ _
  -- classes in the gradings of the genus
  have htop : ∃ d, r (d, g) ≠ 0 := by
    have hn := hgenus K _ G hG S c
    by_contra! h
    refine not_subsingleton (⨁ d : ℤ, G.gridHomology k S.sign {c} d fun _ =>
      ((Knot.genus K : ℕ) : ℚ)) ?_
    have : ∀ d : ℤ, Subsingleton
        (G.gridHomology k S.sign {c} d fun _ => ((Knot.genus K : ℕ) : ℚ)) := fun d => by
      have := hfin (d, g)
      have h0 := (Module.finrank_zero_iff (R := k)).1 (h d)
      simpa [hgdef] using h0
    exact ⟨fun x y => DFinsupp.ext fun d => Subsingleton.elim _ _⟩
  have hbot : ∃ d, r (d, -g) ≠ 0 := by
    set S' := GridConcordance.reflectSignAssignment S
    have hn := hgenus K.sphereMirror _ _ (GridConcordance.presents_reflectCols hG) S' c
    by_contra! h
    refine not_subsingleton (⨁ d : ℤ, (GridConcordance.reflectCols G).gridHomology k S'.sign {c} d
      fun _ => ((Knot.genus K.sphereMirror : ℕ) : ℚ)) ?_
    have : ∀ d : ℤ, Subsingleton ((GridConcordance.reflectCols G).gridHomology k S'.sign {c} d
        fun _ => ((Knot.genus K.sphereMirror : ℕ) : ℚ)) := fun d => by
      have := (GridConcordance.reflectCols G).finite_gridHomology k S'.sign {c} d
        fun _ => ((Knot.genus K.sphereMirror : ℕ) : ℚ)
      refine (Module.finrank_zero_iff (R := k)).1 ?_
      rw [GridConcordance.finrank_gridHomology_singleton_reflectCols k G hG.comp_eq S S' c c,
        genus_sphereMirror]
      refine (GridConcordance.finrank_gridHomology_congr _ _ _ rfl ?_).trans (h (-d))
      simp [hgdef]
    exact ⟨fun x y => DFinsupp.ext fun d => Subsingleton.elim _ _⟩
  obtain ⟨dp, hp⟩ := htop
  obtain ⟨dq, hq⟩ := hbot
  refine ⟨t, r, ε, (dp, g), (dq, -g), hmem _ hp, hmem _ hq, hp, hq, rfl, rfl, hsum, hsym, h1, h2,
    ?_⟩
  classical
  have : ∀ d : ℤ, Module.Finite k
      (G.gridHomology k S.sign {c} d fun _ => ((Knot.genus K : ℕ) : ℚ)) :=
    fun d => G.finite_gridHomology k S.sign {c} _ _
  symm
  rw [Module.finrank_directSum_of_subsingleton (R := k) _
    ((t.filter fun b => b.2 = g).image Prod.fst) fun d hd => ?_, Finset.sum_image]
  · refine Finset.sum_congr rfl fun b hb => ?_
    refine GridConcordance.finrank_gridHomology_congr _ _ _ rfl ?_
    rw [(Finset.mem_filter.1 hb).2]
    simp [hgdef]
  · intro a ha b hb hab
    exact Prod.ext hab ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
  · refine (Module.finrank_zero_iff (R := k)).1 ?_
    by_contra h0
    refine hd (Finset.mem_image.2 ⟨(d, g), Finset.mem_filter.2 ⟨hmem _ ?_, rfl⟩, rfl⟩)
    exact fun h => h0 ((GridConcordance.finrank_gridHomology_congr (k := k) G S.sign {c}
      (d := d) rfl (by simp [hgdef])).trans h)

end KnotFloer
