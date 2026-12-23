/-
Tests for dualisable sectors, identity sectors and adjunctions of defects.
-/
import Canon.ConformalNet.Adjunction
import Canon.Lemmas.VonNeumann.AdjunctionTriangle
import Canon.Lemmas.ConformalNet.Collapse
import Canon.Lemmas.ConformalNet.IdentitySectorUnique
import Canon.Lemmas.VonNeumann.ConnesFusion.Coherence
import Canon.Lemmas.VonNeumann.ConnesFusion.Functoriality
import Canon.Lemmas.VonNeumann.SmallAlgebras
import Canon.Lemmas.ConformalNet.ZeroDefect
import Canon.Lemmas.FurtherNotions.ConformalNets.BoundedFibres
import Canon.Lemmas.FurtherNotions.ConformalNets.DualizableSectors
import Canon.Lemmas.FurtherNotions.ConformalNets.IdentitySectors
import Canon.Lemmas.FurtherNotions.ConformalNets.PointAdjoint
import Canon.Lemmas.FurtherNotions.ConformalNets.PointAdjunction
import Canon.Lemmas.FurtherNotions.ConformalNets.TriangleCorrespondence
import Canon.Models.ConformalNet.ConstantFusion
import Canon.Models.FurtherNotions.ConformalNets.MatrixSectors
import Canon.Models.FurtherNotions.ConformalNets.SubsetIdentity
import Canon.VonNeumann.BimoduleAdjunction.Sanity

/-!
# Tests for adjunctions of defects

* Over the trivial net a sector is dualisable exactly when it is finite-dimensional: `ℂⁿ` is and
  `ℓ²` is not. The plane is dualisable over the algebra of all operators on it, acting from above or
  from below, and infinitely many copies of the plane are not. Between defects of bounded functions
  on sets, the functions on a third set over both are dualisable exactly when the fibres of this set
  are bounded.
* Vacuum sectors are dualisable and vertical fusion keeps dualisable sectors. Over an irreducible
  net that is not scalar the adjoint of a sector is its conjugate. A dualisable sector need not be
  invertible.
* A left collapse sends the gap to the white side and closes it at the defect point; it exists,
  and the identity is none.
* A defect between conformal nets has fusions with the identity defects, every such fusion has an
  identity sector, and the inverse of an identity sector is its reflection.
* On the net of functions on the subsets of an interval, an identity sector moves the points of the
  upper half by a collapse, and it is the only way to move them that gives one.
* The line is a left and a right identity sector of the identity defect of the trivial net, and
  `ℂ²` is neither.
* The vacuum sector of `ℂ²` is an identity sector on both sides, and with the coordinates
  exchanged below it is none.
* For a defect between nets satisfying the axioms, identity sectors made with different collapses
  are unitarily equivalent on the two halves.
* The identity defect of the trivial net is adjoint to itself, and so is the zero defect, with a
  unit that is no equivalence. The bounded functions on a set over two others are adjoint to the
  same functions read in the other direction, and over conformal nets to no other defect of
  functions. The zero defect is adjoint to the identity defect on neither side, although on each
  side one of the two triangle identities holds. Both identities depend on how the two defects map
  into their composite.
-/

noncomputable section

namespace ConformalNet.AdjunctionTests

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule
open scoped InnerProductSpace ContDiff

open Constant ZeroDefect

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B : Net}

/-- The space `ℂⁿ` is a dualisable sector of the trivial net. -/
theorem isDualizable_euclidean (n : ℕ) :
    (lineSector (EuclideanSpace ℂ (Fin n))).IsDualizable :=
  ⟨lineSector (EuclideanSpace ℂ (Fin n)), standard, standard,
    Bimodule.AdjunctionTests.exists_adjunction_euclidean n⟩

/-- A dualisable sector of the trivial net is finite-dimensional. -/
theorem finiteDimensional_of_isDualizable (H : Sector lineDefect lineDefect)
    (h : H.IsDualizable) : FiniteDimensional ℂ H.space := by
  obtain ⟨K, S, T, hA⟩ := h
  have : Nontrivial (lineDefect.alg BiInterval.standard).space := inferInstanceAs (Nontrivial ℂ)
  exact Bimodule.AdjunctionTests.finiteDimensional_of_isDualizable isScalar isScalar
    (X := H.toBimodule) ⟨K.toBimodule, S, T, hA⟩

/-- The space `ℓ²` is no dualisable sector. -/
theorem not_isDualizable_l2 : ¬ (lineSector (lp (fun _ : ℕ => ℂ) 2)).IsDualizable := fun h => by
  have : FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) := finiteDimensional_of_isDualizable _ h
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) _
    (default : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2)).orthonormal.linearIndependent

/-- The zero sector is dualisable and `ℓ²` is not. -/
theorem exists_isDualizable_and_not :
    (∃ H : Sector lineDefect lineDefect, H.IsDualizable) ∧
      ∃ H : Sector lineDefect lineDefect, ¬ H.IsDualizable :=
  ⟨⟨_, isDualizable_euclidean 0⟩, _, not_isDualizable_l2⟩

/-- Not every sector is dualisable: the sequence space `ℓ²` is not. -/
theorem exists_not_isDualizable :
    ∃ (D E : BicolouredNet Net.trivial Net.trivial) (_ : StandardForm
        (D.alg BiInterval.standard).alg)
      (_ : StandardForm (E.alg BiInterval.standard).alg) (H : Sector D E), ¬ H.IsDualizable :=
  ⟨lineDefect, lineDefect, standard, standard, lineSector (lp (fun _ : ℕ => ℂ) 2),
    not_isDualizable_l2⟩

/-- An adjoint of a dualisable sector is dualisable, with that sector as adjoint. -/
theorem isDualizable_of_adjunction {D E : BicolouredNet A B} {H : Sector D E} {K : Sector E D}
    {S : StandardForm (D.alg BiInterval.standard).alg}
    {T : StandardForm (E.alg BiInterval.standard).alg}
    (a : Bimodule.Adjunction S T H.toBimodule K.toBimodule) : K.IsDualizable := by
  refine ⟨H, T, S, ⟨.ofTriangle a.fusion' a.fusion (Bimodule.Hom.adjoint a.counit)
    (Bimodule.Hom.adjoint a.unit) a.triangle' ?_⟩⟩
  have h : ∀ {P Q : Bimodule (D.alg BiInterval.standard).alg (D.alg BiInterval.standard).alg}
      (f : P ⟶ Q), Bimodule.Hom.adjoint (Bimodule.Hom.adjoint f) = f :=
    fun f => Bimodule.Hom.ext (ContinuousLinearMap.adjoint_adjoint _)
  have h' : ∀ {P Q : Bimodule (E.alg BiInterval.standard).alg (E.alg BiInterval.standard).alg}
      (f : P ⟶ Q), Bimodule.Hom.adjoint (Bimodule.Hom.adjoint f) = f :=
    fun f => Bimodule.Hom.ext (ContinuousLinearMap.adjoint_adjoint _)
  rw [h, h']
  exact a.triangle

/-- A vacuum sector is dualisable. -/
theorem isDualizable_of_isVacuum {D : BicolouredNet A B} {H : Sector D D} (h : H.IsVacuum) :
    H.IsDualizable :=
  FurtherNotions.isDualizable_of_isVacuum h

/-- A vertical fusion of dualisable sectors between defects of conformal nets is dualisable. -/
theorem isDualizable_of_isVerticalFusion (hA : A.IsConformal) (hB : B.IsConformal)
    {D E F : BicolouredNet A B} (hD : D.IsDefect) (hE : E.IsDefect) (hF : F.IsDefect)
    {H : Sector D E} {K : Sector E F} {L : Sector D F} (hH : H.IsDualizable)
    (hK : K.IsDualizable) (h : Sector.IsVerticalFusion H K L) : L.IsDualizable :=
  FurtherNotions.isDualizable_of_isVerticalFusion hA hB hD hE hF hH hK h

/-- Over an irreducible conformal net that is not scalar a dualisable sector on a separable space
has its conjugate as adjoint: the conjugate space with the two halves exchanged by the
reflection. -/
theorem exists_adjunction_turned (hA : A.IsConformal) (hirr : A.IsIrreducible)
    (hns : ∃ (I : Interval) (x : (A.alg I).Elements), ∀ c : ℂ, x ≠ c • 1)
    {D E : BicolouredNet A B} {H : Sector D E} [TopologicalSpace.SeparableSpace H.space]
    [TopologicalSpace.SeparableSpace (D.alg BiInterval.standard).space] (h : H.IsDualizable)
    {j : H.space ≃ₗᵢ⋆[ℂ] H.space} (hj : ∀ v, j (j v) = v) :
    ∃ (S : StandardForm (D.alg BiInterval.standard).alg)
      (T : StandardForm (E.alg BiInterval.standard).alg),
      Nonempty (Bimodule.Adjunction S T H.toBimodule (H.turned hj).toBimodule) := by
  obtain ⟨K, S, T, ⟨a⟩⟩ := h
  exact ⟨S, T, FurtherNotions.nonempty_adjunction_turned hA hirr hns a hj⟩

/-- The plane is dualisable over the algebra of all operators on it, acting from above. -/
theorem isDualizable_plane : FurtherNotions.planeSector.IsDualizable :=
  FurtherNotions.isDualizable_planeSector

/-- It is dualisable over this algebra acting from below. -/
theorem isDualizable_turned_plane {j : FurtherNotions.planeSector.space ≃ₗᵢ⋆[ℂ] _}
    (hj : ∀ v, j (j v) = v) : (FurtherNotions.planeSector.turned hj).IsDualizable :=
  isDualizable_plane.turned hj

/-- Infinitely many copies of the plane are not dualisable over this algebra. -/
theorem not_isDualizable_planes : ¬ FurtherNotions.planesSector.IsDualizable :=
  FurtherNotions.not_isDualizable_planesSector

/-- The bounded functions on two sets `S` and `T` are two defects, and both act on the
square-summable functions on a set `W` over `S` and `T`. This sector is dualisable exactly when the
fibres of `W` over both sets are bounded. -/
theorem isDualizable_functions_iff {D E : BicolouredNet A B} {S T W : Type}
    {s : S → FurtherNotions.ConformalNets.DefectPoint D}
    (hs : FurtherNotions.ConformalNets.IsPointDefect s)
    {t : T → FurtherNotions.ConformalNets.DefectPoint E}
    (ht : FurtherNotions.ConformalNets.IsPointDefect t) {j : W → S} {k : W → T}
    (hw : ∀ w, (s (j w)).white = (t (k w)).white) (hb : ∀ w, (s (j w)).black = (t (k w)).black) :
    (FurtherNotions.ConformalNets.pointSector (fun w => s (j w)) (fun w => t (k w)) hw
        hb).IsDualizable ↔
      ∃ n : ℕ, (∀ x, (j ⁻¹' {x}).encard ≤ n) ∧ ∀ x, (k ⁻¹' {x}).encard ≤ n :=
  FurtherNotions.ConformalNets.isDualizable_pointSector_iff hs ht hw hb

/-- A left collapse closes the gap at the defect point. -/
theorem collapse_apply {Φ : ℝ → ℝ} (h : Sector.IsLeftCollapse Φ) :
    Φ (-(2 / 3)) = -(1 / 3) ∧ Φ (1 / 3) = 0 := by
  obtain ⟨-, -, ε, hε, hlo, hhi⟩ := h
  exact ⟨by rw [hlo _ (by linarith)]; norm_num, by rw [hhi _ (by linarith)]; norm_num⟩

/-- A left collapse is increasing. -/
theorem collapse_strictMono {Φ : ℝ → ℝ} (h : Sector.IsLeftCollapse Φ) : StrictMono Φ :=
  strictMono_of_deriv_pos h.2.1

/-- A left collapse moves the gap to the white side. -/
theorem collapse_neg {Φ : ℝ → ℝ} (h : Sector.IsLeftCollapse Φ) {s : ℝ} (hs : s < 1 / 3) :
    Φ s < 0 :=
  (collapse_strictMono h hs).trans_eq (collapse_apply h).2

/-- Two left collapses differ only on a part of the gap that keeps away from its ends: near both
defect points the choice of the diffeomorphism does not matter. -/
theorem collapse_eq_near_ends {Φ Ψ : ℝ → ℝ} (h : Sector.IsLeftCollapse Φ)
    (h' : Sector.IsLeftCollapse Ψ) :
    ∃ a > (-(2 / 3) : ℝ), ∃ b < (1 / 3 : ℝ), ∀ s, s < a ∨ b < s → Φ s = Ψ s := by
  obtain ⟨-, -, ε, hε, hlo, hhi⟩ := h
  obtain ⟨-, -, ε', hε', hlo', hhi'⟩ := h'
  have h1 := min_le_left ε ε'
  have h2 := min_le_right ε ε'
  have h3 := lt_min hε hε'
  refine ⟨-(2 / 3) + min ε ε', by linarith, 1 / 3 - min ε ε', by linarith, ?_⟩
  rintro s (hs | hs)
  · rw [hlo s (by linarith), hlo' s (by linarith)]
  · rw [hhi s (by linarith), hhi' s (by linarith)]

/-- A right collapse closes the gap at the defect point, moving it to the black side. -/
theorem rightCollapse_apply {Φ : ℝ → ℝ} (h : Sector.IsRightCollapse Φ) :
    Φ (-(1 / 3)) = 0 ∧ ∀ s > -(1 / 3), 0 < Φ s := by
  refine ⟨by simpa using (collapse_apply h).2, fun s hs => ?_⟩
  have := collapse_neg h (show -s < 1 / 3 by linarith)
  simpa using this

/-- The identity is no collapse. -/
theorem not_isLeftCollapse_id : ¬ Sector.IsLeftCollapse id := fun h => by
  have := (collapse_apply h).2
  norm_num at this

/-- Left and right collapses exist. -/
theorem exists_collapse :
    (∃ Φ, Sector.IsLeftCollapse Φ) ∧ ∃ Φ, Sector.IsRightCollapse Φ :=
  ⟨Sector.exists_isLeftCollapse, Sector.exists_isRightCollapse⟩

/-- A left collapse gives the two embeddings of the parts of the upper half. -/
theorem exists_leftCollapse_embs {Φ : ℝ → ℝ} (h : Sector.IsLeftCollapse Φ) :
    ∃ (l : BiInterval.WhiteEmb BiInterval.standard.leftPart.oriented BiInterval.standard)
      (r : BiInterval.Emb BiInterval.standard.rightPart BiInterval.standard),
      (∀ u, (l.toFun u : ℝ) = Φ ((u : ℝ) - 1 / 3)) ∧
        ∀ u, (r.toFun u : ℝ) = Φ ((u : ℝ) + 1 / 3) := by
  obtain ⟨hc, hd, ε, hε, hlo, hhi⟩ := id h
  have hm := collapse_strictMono h
  have e1 : Φ (-(4 / 3)) = -1 := by rw [hlo _ (by linarith)]; norm_num
  have e2 : Φ (4 / 3) = 1 := by rw [hhi _ (by linarith)]; norm_num
  have bound : ∀ s, -(4 / 3) ≤ s → s ≤ 4 / 3 → -1 ≤ Φ s ∧ Φ s ≤ 1 := fun s h₁ h₂ =>
    ⟨e1.symm.le.trans (hm.monotone h₁), (hm.monotone h₂).trans e2.le⟩
  have hsub : ∀ c t : ℝ, deriv (fun u => Φ (u + c)) t ≠ 0 := fun c t => by
    rw [deriv_comp_add_const]
    exact (hd _).ne'
  have hmem : ∀ u : BiInterval.standard.leftPart.oriented.carrier,
      -1 ≤ (u : ℝ) ∧ (u : ℝ) ≤ 1 / 3 := fun u => by
    have := u.2
    simpa [BiInterval.oriented, BiInterval.leftPart, BiInterval.standard, Interval.carrier]
      using this
  refine ⟨⟨Interval.Emb.ofFun (fun u => Φ (u + -(1 / 3))) (hc.comp (contDiff_id.add contDiff_const))
      (fun x _ => hsub _ x) fun x hx => ?_, fun u => ?_⟩,
    ⟨Interval.Emb.ofFun (fun u => Φ (u + 1 / 3)) (hc.comp (contDiff_id.add contDiff_const))
      (fun x _ => hsub _ x) fun x hx => ?_, ε, hε, fun u hu => ?_⟩,
    fun u => ?_, fun u => rfl⟩
  · obtain ⟨h1, h2⟩ := hmem ⟨x, hx⟩
    exact bound _ (by linarith) (by linarith)
  · obtain ⟨h1, h2⟩ := hmem u
    show Φ ((u : ℝ) + -(1 / 3)) < 0
    exact collapse_neg h (by linarith)
  · obtain ⟨h1, h2⟩ : -(1 / 3) ≤ x ∧ x ≤ 1 := by
      simpa [BiInterval.rightPart, BiInterval.standard, Interval.carrier] using hx
    exact bound _ (by linarith) (by linarith)
  · show Φ ((u : ℝ) + 1 / 3) = u
    rw [hhi _ (by linarith [(abs_lt.1 hu).1])]
    ring
  · show Φ ((u : ℝ) + -(1 / 3)) = Φ ((u : ℝ) - 1 / 3)
    rw [← sub_eq_add_neg]

/-- A right collapse gives the two embeddings of the parts of the upper half. -/
theorem exists_rightCollapse_embs {Φ : ℝ → ℝ} (h : Sector.IsRightCollapse Φ) :
    ∃ (l : BiInterval.Emb BiInterval.standard.leftPart BiInterval.standard)
      (r : BiInterval.BlackEmb BiInterval.standard.rightPart.oriented BiInterval.standard),
      (∀ u, (l.toFun u : ℝ) = Φ ((u : ℝ) - 1 / 3)) ∧
        ∀ u, (r.toFun u : ℝ) = Φ ((u : ℝ) + 1 / 3) := by
  obtain ⟨hc, hd, ε, hε, hlo, hhi⟩ := id h
  have hm := collapse_strictMono h
  have hΨ : ContDiff ℝ ∞ Φ := by
    have h' := (hc.comp contDiff_neg).neg
    simpa [Function.comp_def] using h'
  have hdΦ : ∀ t, 0 < deriv Φ t := fun t => by
    have h1 := hd (-t)
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg, neg_neg] at h1
    exact h1
  have hmΦ : StrictMono Φ := strictMono_of_deriv_pos hdΦ
  have e1 : Φ (4 / 3) = 1 := by
    have := hlo (-(4 / 3)) (by linarith)
    norm_num at this ⊢
    linarith
  have e2 : Φ (-(4 / 3)) = -1 := by
    have := hhi (4 / 3) (by linarith)
    norm_num at this ⊢
    linarith
  have bound : ∀ s, -(4 / 3) ≤ s → s ≤ 4 / 3 → -1 ≤ Φ s ∧ Φ s ≤ 1 := fun s h₁ h₂ =>
    ⟨e2.symm.le.trans (hmΦ.monotone h₁), (hmΦ.monotone h₂).trans e1.le⟩
  have hsub : ∀ c t : ℝ, deriv (fun u => Φ (u + c)) t ≠ 0 := fun c t => by
    rw [deriv_comp_add_const]
    exact (hdΦ _).ne'
  have hmem : ∀ u : BiInterval.standard.rightPart.oriented.carrier,
      -(1 / 3) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 1 := fun u => by
    have := u.2
    simpa [BiInterval.oriented, BiInterval.rightPart, BiInterval.standard, Interval.carrier]
      using this
  refine ⟨⟨Interval.Emb.ofFun (fun u => Φ (u + -(1 / 3)))
      (hΨ.comp (contDiff_id.add contDiff_const)) (fun x _ => hsub _ x) fun x hx => ?_,
      ε, hε, fun u hu => ?_⟩,
    ⟨Interval.Emb.ofFun (fun u => Φ (u + 1 / 3)) (hΨ.comp (contDiff_id.add contDiff_const))
      (fun x _ => hsub _ x) fun x hx => ?_, fun u => ?_⟩,
    fun u => ?_, fun u => rfl⟩
  · obtain ⟨h1, h2⟩ : -1 ≤ x ∧ x ≤ 1 / 3 := by
      simpa [BiInterval.leftPart, BiInterval.standard, Interval.carrier] using hx
    exact bound _ (by linarith) (by linarith)
  · show Φ ((u : ℝ) + -(1 / 3)) = u
    have := hhi (1 / 3 - u) (by linarith [(abs_lt.1 hu).2])
    simp only [neg_sub] at this
    rw [← sub_eq_add_neg]
    linarith
  · obtain ⟨h1, h2⟩ := hmem ⟨x, hx⟩
    exact bound _ (by linarith) (by linarith)
  · obtain ⟨h1, h2⟩ := hmem u
    show 0 < Φ ((u : ℝ) + 1 / 3)
    exact (rightCollapse_apply h).2 _ (by linarith)
  · show Φ ((u : ℝ) + -(1 / 3)) = Φ ((u : ℝ) - 1 / 3)
    rw [← sub_eq_add_neg]

/-- A scalar algebra acts in only one way on a space. -/
theorem rep_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : scalarAlgebra.Elements →⋆ₐ[ℂ] (E →L[ℂ] E)) (x : scalarAlgebra.Elements) :
    π x = act E x := by
  have h : x = coeff x • 1 := eq_smul_one (show scalar.toStarSubalgebra from x)
  conv_lhs => rw [h]
  rw [map_smul, map_one]
  rfl

/-- The line is a left identity sector of the identity defect of the trivial net. -/
theorem isLeftIdentity_line : Sector.IsLeftIdentity lineFusion (lineSector ℂ) := by
  obtain ⟨Φ, hΦ⟩ := Sector.exists_isLeftCollapse
  obtain ⟨l, r, hl, hr⟩ := exists_leftCollapse_embs hΦ
  exact ⟨Φ, hΦ, lineSector ℂ, LinearIsometryEquiv.refl ℂ _, l, r, isVacuum_lineSector, hl, hr,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The line is a right identity sector of the identity defect of the trivial net. -/
theorem isRightIdentity_line : Sector.IsRightIdentity lineFusion (lineSector ℂ) := by
  obtain ⟨Φ, hΦ⟩ := Sector.exists_isRightCollapse
  obtain ⟨l, r, hl, hr⟩ := exists_rightCollapse_embs hΦ
  exact ⟨Φ, hΦ, lineSector ℂ, LinearIsometryEquiv.refl ℂ _, l, r, isVacuum_lineSector, hl, hr,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Identity sectors exist on both sides. -/
theorem exists_identity_sectors :
    (∃ (D F : BicolouredNet Net.trivial Net.trivial)
      (φ : BicolouredNet.Fusion (BicolouredNet.identity Net.trivial) D F) (L : Sector F D),
        L.IsLeftIdentity φ) ∧
      ∃ (D F : BicolouredNet Net.trivial Net.trivial)
        (φ : BicolouredNet.Fusion D (BicolouredNet.identity Net.trivial) F) (L : Sector F D),
          L.IsRightIdentity φ :=
  ⟨⟨_, _, _, _, isLeftIdentity_line⟩, _, _, _, _, isRightIdentity_line⟩

/-- **Identity sectors close the gap at the defect point**: every left collapse moves the two ends
of the gap to `-1/3` and to `0`, and by such a one the trivial net has a left identity sector. -/
theorem exists_isLeftIdentity_closes_gap :
    (∀ Φ : ℝ → ℝ, Sector.IsLeftCollapse Φ → Φ (-(2 / 3)) = -(1 / 3) ∧ Φ (1 / 3) = 0) ∧
      ∃ (D F : BicolouredNet Net.trivial Net.trivial)
        (φ : BicolouredNet.Fusion (BicolouredNet.identity Net.trivial) D F) (L : Sector F D),
          L.IsLeftIdentity φ :=
  ⟨fun _ => collapse_apply, exists_identity_sectors.1⟩

/-- A vacuum sector of the identity defect of the trivial net is a line. -/
theorem eq_smul_of_isVacuum {H : Sector lineDefect lineDefect} (hH : H.IsVacuum) :
    ∃ v : H.space, ‖v‖ = 1 ∧ ∀ w : H.space, ∃ c : ℂ, w = c • v := by
  obtain ⟨S, U, -, -⟩ := hH
  have : Nontrivial (lineDefect.alg BiInterval.standard).space := inferInstanceAs (Nontrivial ℂ)
  obtain ⟨v, hv⟩ := IsScalar.exists_norm_eq_one S
  refine ⟨U v, (U.norm_map v).trans hv, fun w => ⟨⟪v, U.symm w⟫_ℂ, ?_⟩⟩
  refine ((U.apply_symm_apply w).symm.trans ?_).trans (U.map_smul _ v)
  exact congrArg U (isScalar.eq_inner_smul S hv (U.symm w))

/-- The plane is no identity sector. -/
theorem not_isIdentity_plane :
    ¬ Sector.IsLeftIdentity lineFusion (lineSector (EuclideanSpace ℂ (Fin 2))) ∧
      ¬ Sector.IsRightIdentity lineFusion (lineSector (EuclideanSpace ℂ (Fin 2))) := by
  have key : ∀ {H : Sector lineDefect lineDefect}, H.IsVacuum →
      (H.space ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) → False := fun {H} hH U => by
    obtain ⟨v, hv, hw⟩ := eq_smul_of_isVacuum hH
    have h := finrank_le_one (U v) fun w => by
      obtain ⟨c, hc⟩ := hw (U.symm w)
      exact ⟨c, by rw [← map_smul, ← hc, U.apply_symm_apply]⟩
    rw [finrank_euclideanSpace_fin] at h
    omega
  exact ⟨fun ⟨_, _, H, U, _, _, hH, _⟩ => key hH U, fun ⟨_, _, H, U, _, _, hH, _⟩ => key hH U⟩

/-- On a vacuum sector of a commutative constant defect the two halves act alike. -/
theorem upper_eq_lower {H : Sector diag diag} (hH : H.IsVacuum)
    (x : diagAlgebra.Elements) (v : H.space) :
    H.upper _ BiInterval.isUpper_standard x v =
      H.lower _ BiInterval.isLower_standard_reverse x v := by
  obtain ⟨S, U, hl, hr⟩ := hH
  obtain ⟨w, rfl⟩ := U.surjective v
  have hc : (S.right x).unop = S.rep x :=
    S.right_of_mem_center x (mem_commutant_iff.2 fun g hg =>
      congrArg Subtype.val (isCommutative_diag ⟨g, hg⟩ x))
  refine (hl x w).symm.trans ((congrArg U ?_).trans (hr x w))
  show S.rep x w = (S.right x).unop w
  rw [hc]

/-- The vacuum sector of `ℂ²` with exchanged coordinates below. -/
def twistedSector : Sector diag diag := diagSector.congrLower swapIso.over

/-- The vacuum sector of `ℂ²` is a right identity sector of `ℂ²`. -/
theorem isRightIdentity_diag : diagSector.IsRightIdentity diagFusion := by
  obtain ⟨Φ, hΦ⟩ := Sector.exists_isRightCollapse
  obtain ⟨l, r, hl, hr⟩ := exists_rightCollapse_embs hΦ
  exact ⟨Φ, hΦ, diagSector, LinearIsometryEquiv.refl ℂ _, l, r,
    isVacuum_diagSector, hl, hr, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- With the coordinates exchanged below it is none. -/
theorem not_isRightIdentity_twisted : ¬ twistedSector.IsRightIdentity diagFusion := by
  rintro ⟨Φ, -, H, U, l, r, hH, -, -, hl, -, hlow⟩
  refine swap_firstProjection_ne (Subtype.ext (ContinuousLinearMap.ext
    fun (v : StandardForm.C2) => ?_))
  obtain ⟨w, rfl⟩ := U.surjective v
  refine ((hlow firstProjection w).symm.trans ?_).trans (hl firstProjection w)
  exact congrArg U (upper_eq_lower hH firstProjection w).symm

/-- A right identity sector fixes the action of the lower half: composed there with an
automorphism of the defect it need not be one. -/
theorem exists_not_isRightIdentity_congrLower :
    ∃ (D : BicolouredNet Net.trivial Net.trivial) (φ : BicolouredNet.Fusion D
        (BicolouredNet.identity Net.trivial) D)
      (L : Sector D D) (α : DefectIso D D),
      L.IsRightIdentity φ ∧ ¬ (L.congrLower α).IsRightIdentity φ :=
  ⟨diag, diagFusion, diagSector, swapIso.over, isRightIdentity_diag, not_isRightIdentity_twisted⟩

/-- The identity defect fused with `ℂ²` is `ℂ²`. -/
theorem exists_leftFusion :
    ∃ φ : BicolouredNet.Fusion lineDefect diag diag,
      ∀ y, φ.right BiInterval.standard y = y ∧
        ∀ x, φ.left BiInterval.standard x = unitMap diagAlgebra x := by
  obtain ⟨F⟩ := standard.nonempty_relativeTensorProduct (ofSpace ℂ) diagSector.secondBimodule
  obtain ⟨i, hi, hval⟩ := RelativeTensorProduct.exists_leftUnitor
    (S := standard) (X := diagSector.secondBimodule) F
  let e : F.toBimodule.space →L[ℂ] StandardForm.C2 := i.hom.toCLM
  let e' : StandardForm.C2 →L[ℂ] F.toBimodule.space := i.inv.toCLM
  have he : ∀ v, e' (e v) = v := fun v =>
    congrArg (fun f : F.toBimodule ⟶ F.toBimodule => f.toCLM v) i.hom_inv_id
  have he' : ∀ v, e (e' v) = v := fun v =>
    congrArg (fun f : diagSector.secondBimodule ⟶ diagSector.secondBimodule => f.toCLM v)
      i.inv_hom_id
  let U : StandardForm.C2 ≃ₗᵢ[ℂ] F.toBimodule.space :=
    LinearIsometryEquiv.symm
      { toLinearEquiv :=
          { e.toLinearMap with invFun := e', left_inv := he, right_inv := he' }
        norm_map' := hi }
  let π : diagAlgebra.Elements →⋆ₐ[ℂ] (F.toBimodule.space →L[ℂ] F.toBimodule.space) :=
    U.conjStarAlgEquiv.toStarAlgHom.comp diagRep
  refine ⟨{
    left := fun _ => unitHom diagAlgebra
    right := fun _ => NormalStarAlgHom.id _
    left_natural := fun _ _ _ _ => rfl
    right_natural := fun _ _ _ _ => rfl
    left_white := fun _ _ _ _ => rfl
    right_black := fun _ _ _ _ => rfl
    generate := fun _ => ?_
    realised := ⟨lineSector ℂ, diagSector, isVacuum_lineSector, isVacuum_diagSector,
      ⟨standard, F⟩, π, ?_, ?_, ?_, ?_⟩ }, fun y => ⟨rfl, fun _ => rfl⟩⟩
  · refine ⟨?_, fun Q hQ z hz => hQ (Or.inr ⟨⟨z, hz⟩, rfl⟩)⟩
    rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact ((unitHom diagAlgebra).toStarAlgHom x).2
    · exact x.2
  · intro x y h
    exact Subtype.val_injective (U.conjStarAlgEquiv.injective h)
  · exact isNormalMap_of_finiteDimensional (H := StandardForm.C2) (K := F.toBimodule.space)
      π.toAlgHom.toLinearMap fun x => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
        fun v => (U.norm_map _).le.trans (((diagRep x).le_opNorm _).trans_eq
          (congrArg (‖diagRep x‖ * ·) (U.symm.norm_map v)))
  · intro x ξ ξ' η h
    have hx : π ((unitHom diagAlgebra).toStarAlgHom x) = coeff x • 1 :=
      rep_unitMap π x
    show π ((unitHom diagAlgebra).toStarAlgHom x) (F.tmul ξ η) = F.tmul ξ' η
    rw [hx]
    have hξ : ξ' = coeff x • ξ := Subtype.ext (h.trans (ContinuousLinearMap.ext fun _ => rfl))
    rw [hξ, smul_apply, one_apply_eq_self]
    exact (congrArg (fun f => f η) (map_smul F.tmulₗ (coeff x) ξ)).symm
  · intro y ξ η
    obtain ⟨a, ha⟩ : ∃ a, standard.rep a = ξ.1 :=
      standard.mem_range_rep ξ.1 (Set.mem_centralizer_iff.2 fun z hz => by
        obtain ⟨c, rfl⟩ := (standard.mem_commutant z).1 hz
        exact (StandardForm.mem_boundedVectors.1 ξ.2 c).symm)
    show U (diagRep y (U.symm (F.tmul ξ η))) = F.tmul ξ (diagRep y η)
    refine U.symm.injective ((U.symm_apply_apply _).trans ?_)
    show diagRep y (e (F.tmul ξ η)) = e (F.tmul ξ (diagRep y η))
    refine (congrArg _ (hval ξ a η ha)).trans ((hval ξ a _ ha).trans ?_).symm
    exact (congrArg (fun T : StandardForm.C2 →L[ℂ] StandardForm.C2 => T η)
      (act_mul_comm (E := StandardForm.C2) a (diagRep y)))

/-- The vacuum sector of `ℂ²` is a left identity sector of `ℂ²`, and with the coordinates
exchanged below it is none. -/
theorem exists_not_isLeftIdentity_congrLower :
    ∃ (D : BicolouredNet Net.trivial Net.trivial) (φ : BicolouredNet.Fusion
        (BicolouredNet.identity Net.trivial) D D)
      (L : Sector D D) (α : DefectIso D D),
      L.IsLeftIdentity φ ∧ ¬ (L.congrLower α).IsLeftIdentity φ := by
  obtain ⟨φ, hφ⟩ := exists_leftFusion
  obtain ⟨Φ, hΦ⟩ := Sector.exists_isLeftCollapse
  obtain ⟨l, r, hl, hr⟩ := exists_leftCollapse_embs hΦ
  refine ⟨diag, φ, diagSector, swapIso.over, ⟨Φ, hΦ, diagSector, LinearIsometryEquiv.refl ℂ _,
    l, r, isVacuum_diagSector, hl, hr, fun x v => ?_,
    fun y v => ?_, fun _ _ => rfl⟩, ?_⟩
  · exact (congrArg (fun z => diagRep z v) ((hφ 1).2 x)).symm
  · exact (congrArg (fun z => diagRep z v) (hφ y).1).symm
  · rintro ⟨Φ, -, H, U, l, r, hH, -, -, -, hr, hlow⟩
    refine swap_firstProjection_ne (Subtype.ext (ContinuousLinearMap.ext
      fun (v : StandardForm.C2) => ?_))
    obtain ⟨w, rfl⟩ := U.surjective v
    refine ((hlow firstProjection w).symm.trans ?_).trans ((hr firstProjection w).trans
      (congrArg (fun z => diagRep z (U w)) (hφ firstProjection).1))
    exact congrArg U (upper_eq_lower hH firstProjection w).symm

/-- The identity automorphism reassociates three copies of the identity defect. -/
theorem isAssociator_line :
    BicolouredNet.IsAssociator lineFusion lineFusion lineFusion lineFusion (.id lineDefect) :=
  fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The line fused horizontally with itself is the line. -/
theorem isHorizontalFusion_line :
    Sector.IsHorizontalFusion lineFusion lineFusion (lineSector ℂ) (lineSector ℂ)
      (lineSector ℂ) :=
  ⟨⟨standard, lineRight _⟩, LinearIsometryEquiv.refl ℂ _,
    fun _ _ x ξ ξ' η h => (lineRight _).left_tmul x ξ ξ' η h,
    fun _ _ y ξ η => (lineRight _).tmul_right y ξ η,
    fun _ _ x ξ ξ' η h => (lineRight _).left_tmul x ξ ξ' η h,
    fun _ _ y ξ η => (lineRight _).tmul_right y ξ η,
    fun _ _ x ξ ξ' η h => (lineRight _).left_tmul x ξ ξ' η h,
    fun _ _ y ξ η => (lineRight _).tmul_right y ξ η⟩

/-- The line fused vertically with itself is the line. -/
theorem isVerticalFusion_line :
    Sector.IsVerticalFusion (lineSector ℂ) (lineSector ℂ) (lineSector ℂ) :=
  ⟨standard, lineRight (ofSpace ℂ), LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The identity defect of the trivial net is adjoint to itself. -/
def lineAdjunction : BicolouredNet.Adjunction lineDefect lineDefect where
  compFG := lineDefect
  compGF := lineDefect
  fusionFG := lineFusion
  fusionGF := lineFusion
  unit := lineSector ℂ
  counit := lineSector ℂ
  triangle := ⟨lineDefect, lineDefect, lineDefect, lineDefect, lineFusion, lineFusion, lineFusion,
    lineFusion, .id lineDefect, lineSector ℂ, lineSector ℂ, lineSector ℂ, lineSector ℂ,
    lineSector ℂ, lineSector ℂ, isAssociator_line, isVacuum_lineSector, isHorizontalFusion_line,
    isHorizontalFusion_line, isVerticalFusion_line, isLeftIdentity_line, isRightIdentity_line,
    isVerticalFusion_line⟩
  triangle' := ⟨lineDefect, lineDefect, lineDefect, lineDefect, lineFusion, lineFusion, lineFusion,
    lineFusion, .id lineDefect, lineSector ℂ, lineSector ℂ, lineSector ℂ, lineSector ℂ,
    lineSector ℂ, lineSector ℂ, isAssociator_line, isVacuum_lineSector, isHorizontalFusion_line,
    isHorizontalFusion_line, isVerticalFusion_line, isLeftIdentity_line, isRightIdentity_line,
    isVerticalFusion_line⟩

/-- Its unit and counit are dualisable. -/
theorem isDualizable_lineAdjunction :
    lineAdjunction.unit.IsDualizable ∧ lineAdjunction.counit.IsDualizable := by
  have h : (lineSector ℂ).IsDualizable :=
    ⟨lineSector ℂ, standard, standard,
      Bimodule.AdjunctionTests.nonempty_adjunction_toBimodule standard⟩
  exact ⟨h, h⟩

/-- The bounded functions on a set `S` over the points of two nets of functions are a defect. It is
adjoint to the same functions read in the other direction. -/
theorem nonempty_adjunction_functions {X Y S : Type} [DecidableEq S]
    {a : X → FurtherNotions.ConformalNets.NetPoint A} (ha : FurtherNotions.ConformalNets.IsPointNet a)
    {b : Y → FurtherNotions.ConformalNets.NetPoint B} (hb : FurtherNotions.ConformalNets.IsPointNet b)
    (w : S → X) (k : S → Y) :
    Nonempty (BicolouredNet.Adjunction (FurtherNotions.ConformalNets.spanDefect a b w k)
      (FurtherNotions.ConformalNets.spanDefect b a k w)) :=
  ⟨FurtherNotions.ConformalNets.spanAdjunction ha hb w k⟩

/-- Over conformal nets of functions, the functions on `S` and the functions on `T` read in the
other direction are adjoint exactly when `S` and `T` are isomorphic over the points of the two nets.
-/
theorem nonempty_adjunction_functions_iff {X Y S T : Type} [DecidableEq S] [DecidableEq T]
    (hA : A.IsConformal) (hB : B.IsConformal) {a : X → FurtherNotions.ConformalNets.NetPoint A}
    (ha : FurtherNotions.ConformalNets.IsPointNet a) {b : Y → FurtherNotions.ConformalNets.NetPoint B}
    (hb : FurtherNotions.ConformalNets.IsPointNet b) (w : S → X) (k : S → Y) (w' : T → X)
    (k' : T → Y) :
    Nonempty (BicolouredNet.Adjunction (FurtherNotions.ConformalNets.spanDefect a b w k)
        (FurtherNotions.ConformalNets.spanDefect b a k' w')) ↔
      ∃ e : S ≃ T, (∀ i, w' (e i) = w i) ∧ ∀ i, k' (e i) = k i :=
  ⟨fun ⟨adj⟩ => FurtherNotions.ConformalNets.exists_equiv_of_adjunction ha hb hA hB
      (FurtherNotions.ConformalNets.isDefect_functionDefect _ _)
      (FurtherNotions.ConformalNets.isDefect_functionDefect _ _)
      (FurtherNotions.ConformalNets.isPointDefect_functionPoint _ _)
      (FurtherNotions.ConformalNets.isPointDefect_functionPoint _ _) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) adj,
    fun ⟨e, hw, hk⟩ => FurtherNotions.ConformalNets.nonempty_adjunction_of_equiv ha hb
      (FurtherNotions.ConformalNets.isPointDefect_functionPoint _ _)
      (FurtherNotions.ConformalNets.isPointDefect_functionPoint _ _) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) e hw hk⟩

/-- A sector to a defect with zero algebras is zero. -/
theorem subsingleton_space {D E : BicolouredNet A B} (H : Sector D E)
    (h : Subsingleton (E.alg BiInterval.standard.reverse).Elements) : Subsingleton H.space := by
  have h1 := congrArg (H.lower BiInterval.standard.reverse BiInterval.isLower_standard_reverse)
    (h.elim (1 : (E.alg BiInterval.standard.reverse).Elements) 0)
  rw [map_one, map_zero] at h1
  exact ⟨fun a b => (congrArg (fun T : H.space →L[ℂ] H.space => T a) h1).trans
    (congrArg (fun T : H.space →L[ℂ] H.space => T b) h1).symm⟩

/-- The target of a unital map out of a zero algebra is zero. -/
theorem subsingleton_target {M N : VonNeumannAlgCat.{0}} (π : NormalStarAlgHom M.alg N.alg)
    (h : Subsingleton M.Elements) : Subsingleton N.Elements := by
  have h1 := congrArg π.toStarAlgHom (h.elim (1 : M.Elements) 0)
  rw [map_one, map_zero] at h1
  exact subsingleton_of_zero_eq_one h1.symm

/-- A fusion with a zero space on either side is zero. -/
theorem subsingleton_product {H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L] {M : VonNeumannAlgebra H}
    {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L} {S : StandardForm N} {X : Bimodule M N}
    {Y : Bimodule N P} (F : RelativeTensorProduct S X Y)
    (h : Subsingleton X.space ∨ Subsingleton Y.space) : Subsingleton F.toBimodule.space := by
  have h1 : ContinuousLinearMap.id ℂ F.toBimodule.space = 0 := F.ext_tmul fun ξ η => by
    have h0 := F.inner_tmul ξ ξ η η
    show F.tmul ξ η = 0
    rcases h with hX | hY
    · obtain rfl : ξ = 0 := Subtype.ext (ContinuousLinearMap.ext fun _ => hX.elim _ _)
      have h' := F.add_tmul 0 0 η
      rw [add_zero, left_eq_add] at h'
      exact h'
    · obtain rfl : η = 0 := hY.elim _ _
      rw [inner_zero_left] at h0
      exact inner_self_eq_zero.1 h0
  exact ⟨fun a b => (congrArg (fun T : F.toBimodule.space →L[ℂ] F.toBimodule.space => T a) h1).trans
    (congrArg (fun T : F.toBimodule.space →L[ℂ] F.toBimodule.space => T b) h1).symm⟩

/-- A defect with zero algebras has no adjoint on the right but zero ones. -/
theorem isEmpty_adjunction_of_subsingleton_left {F : BicolouredNet A B} {G : BicolouredNet B A}
    (hF : ∀ I, Subsingleton (F.alg I).Elements)
    (hG : Nontrivial (G.alg BiInterval.standard).space) :
    IsEmpty (BicolouredNet.Adjunction F G) := by
  refine ⟨fun a => ?_⟩
  obtain ⟨X, P, Q, Y, f, g, c, d, α, H, U₁, U₂, V, l, r, -, -, h1, -, h3, hl, -, h4⟩ := a.triangle'
  have hη : Subsingleton a.unit.space := subsingleton_space _
    (subsingleton_target (a.fusionGF.right _) (hF _))
  obtain ⟨Gl, U, -⟩ := h1
  have hU₁ : Subsingleton U₁.space := by
    have := subsingleton_product Gl.product (Or.inl hη)
    exact U.symm.toLinearEquiv.toEquiv.subsingleton
  obtain ⟨S, R, W, -⟩ := h3
  have hV : Subsingleton V.space := by
    have : Subsingleton U₁.toBimodule.space := hU₁
    have := subsingleton_product R (Or.inl ‹_›)
    exact W.symm.toLinearEquiv.toEquiv.subsingleton
  obtain ⟨S', R', W', -⟩ := h4
  have hl' : Subsingleton l.space := by
    have : Subsingleton V.toBimodule.space := hV
    have := subsingleton_product R' (Or.inl ‹_›)
    exact W'.symm.toLinearEquiv.toEquiv.subsingleton
  obtain ⟨Φ, -, K, U', -, -, hK, -⟩ := hl
  obtain ⟨T, U'', -⟩ := hK
  obtain ⟨v, hv⟩ := IsScalar.exists_norm_eq_one T
  have hv0 : U' (U'' v) = U' (U'' 0) := hl'.elim _ _
  have hv' : v = (0 : T.space) := U''.injective (U'.injective hv0)
  rw [hv', norm_zero] at hv
  exact zero_ne_one hv

/-- The unit of an adjunction is not zero when the algebras of the left adjoint are not. -/
theorem unit_not_subsingleton {F : BicolouredNet A B} {G : BicolouredNet B A}
    (a : BicolouredNet.Adjunction F G) (hF : Nontrivial (F.alg BiInterval.standard).space) :
    ¬ Subsingleton a.unit.space := fun hη => by
  obtain ⟨X, P, Q, Y, f, g, c, d, α, H, U₁, U₂, V, l, r, -, -, h1, -, h3, -, hr, h4⟩ := a.triangle
  obtain ⟨Gl, U, -⟩ := h1
  have hU₁ : Subsingleton U₁.space := by
    have := subsingleton_product Gl.product (Or.inr hη)
    exact U.symm.toLinearEquiv.toEquiv.subsingleton
  obtain ⟨S, R, W, -⟩ := h3
  have hV : Subsingleton V.space := by
    have : Subsingleton (U₁.congrLower α).toBimodule.space := hU₁
    have := subsingleton_product R (Or.inl ‹_›)
    exact W.symm.toLinearEquiv.toEquiv.subsingleton
  obtain ⟨S', R', W', -⟩ := h4
  have hr' : Subsingleton r.space := by
    have : Subsingleton V.toBimodule.space := hV
    have := subsingleton_product R' (Or.inl ‹_›)
    exact W'.symm.toLinearEquiv.toEquiv.subsingleton
  obtain ⟨Φ, -, K, U', -, -, hK, -⟩ := hr
  obtain ⟨T, U'', -⟩ := hK
  obtain ⟨v, hv⟩ := IsScalar.exists_norm_eq_one T
  have hv0 : U' (U'' v) = U' (U'' 0) := hr'.elim _ _
  have hv' : v = (0 : T.space) := U''.injective (U'.injective hv0)
  rw [hv', norm_zero] at hv
  exact zero_ne_one hv

/-- A defect with zero algebras has no adjoint on the left but zero ones. -/
theorem isEmpty_adjunction_of_subsingleton_right {F : BicolouredNet A B} {G : BicolouredNet B A}
    (hG : ∀ I, Subsingleton (G.alg I).Elements)
    (hF : Nontrivial (F.alg BiInterval.standard).space) :
    IsEmpty (BicolouredNet.Adjunction F G) :=
  ⟨fun a => unit_not_subsingleton a hF
    (subsingleton_space _ (subsingleton_target (a.fusionGF.left _) (hG _)))⟩

/-- The zero sector from a defect between trivial nets to another. -/
abbrev zero (D E : BicolouredNet Net.trivial Net.trivial) : Sector D E := zeroSector D E

/-- The zero sector is the vacuum sector of the zero defect. -/
theorem isVacuum_zero : (zero zeroDefect zeroDefect).IsVacuum :=
  ⟨zeroStandard, LinearIsometryEquiv.refl ℂ Z0, fun _ _ => Subsingleton.elim (α := Z0) _ _,
    fun _ _ => Subsingleton.elim (α := Z0) _ _⟩

/-- Over scalars two sectors one of which is zero glue to zero. -/
def zeroGluing {D E D' E' : BicolouredNet Net.trivial Net.trivial} (H : Sector D E)
    (K : Sector D' E')
    (h : Subsingleton H.space ∨ Subsingleton K.space) : Sector.Gluing H K :=
  ⟨standard, zeroProduct standard H.firstBimodule K.secondBimodule
    (zeroBimodule (D.alg BiInterval.standard.leftPart) (E'.alg BiInterval.standard.rightPart))
    (inferInstance : Subsingleton Z0) h⟩

/-- The zero defect absorbs under fusion. -/
theorem nonempty_fusion_zero {D E : BicolouredNet Net.trivial Net.trivial} {H : Sector D D}
    {K : Sector E E} (hH : H.IsVacuum) (hK : K.IsVacuum)
    (h : Subsingleton H.space ∨ Subsingleton K.space) :
    Nonempty (BicolouredNet.Fusion D E zeroDefect) := by
  let t : ∀ M : VonNeumannAlgCat.{0}, NormalStarAlgHom M.alg zeroAlgebra.alg := fun M =>
    ⟨(zeroRep M).codRestrict _ fun _ => StarSubalgebra.mem_top, isNormalMap_zeroRep M⟩
  exact ⟨{
    left := fun I => t _
    right := fun I => t _
    left_natural := fun _ _ _ _ => subsingleton_zeroAlgebra.elim _ _
    right_natural := fun _ _ _ _ => subsingleton_zeroAlgebra.elim _ _
    left_white := fun _ _ _ _ => subsingleton_zeroAlgebra.elim _ _
    right_black := fun _ _ _ _ => subsingleton_zeroAlgebra.elim _ _
    generate := fun _ => isGeneratedBy_zero ⟨0, Or.inl ⟨0, rfl⟩⟩
    realised := ⟨H, K, hH, hK, zeroGluing H K h, zeroRep zeroAlgebra,
      fun _ _ _ => subsingleton_zeroAlgebra.elim _ _, isNormalMap_zeroRep zeroAlgebra,
      fun _ _ _ _ _ => Subsingleton.elim (α := Z0) _ _,
      fun _ _ _ => Subsingleton.elim (α := Z0) _ _⟩ }⟩

/-- Between zero defects the zero sector is a horizontal fusion. -/
theorem isHorizontalFusion_zero {D E D' E' : BicolouredNet Net.trivial Net.trivial}
    {φ : BicolouredNet.Fusion D D' zeroDefect} {ψ : BicolouredNet.Fusion E E' zeroDefect}
        (H : Sector D E)
    (K : Sector D' E') (h : Subsingleton H.space ∨ Subsingleton K.space) :
    Sector.IsHorizontalFusion φ ψ H K (zero zeroDefect zeroDefect) :=
  have h₁ (a b) : (zeroGluing H K h).ActsOnFirst a b :=
    fun _ _ _ _ => Subsingleton.elim (α := Z0) _ _
  have h₂ (a b) : (zeroGluing H K h).ActsOnSecond a b := fun _ _ => Subsingleton.elim (α := Z0) _ _
  ⟨zeroGluing H K h, LinearIsometryEquiv.refl ℂ Z0, fun _ _ _ => h₁ _ _, fun _ _ _ => h₂ _ _,
    fun _ _ _ => h₁ _ _, fun _ _ _ => h₂ _ _, fun _ _ _ => h₁ _ _, fun _ _ _ => h₂ _ _⟩

/-- The zero sector is an identity sector of the zero defect on both sides. -/
theorem isIdentity_zero (d : BicolouredNet.Fusion lineDefect zeroDefect zeroDefect)
    (a : BicolouredNet.Fusion zeroDefect lineDefect zeroDefect) :
    Sector.IsLeftIdentity d (zero zeroDefect zeroDefect) ∧
      Sector.IsRightIdentity a (zero zeroDefect zeroDefect) := by
  obtain ⟨Φ, hΦ⟩ := Sector.exists_isLeftCollapse
  obtain ⟨l, r, hl, hr⟩ := exists_leftCollapse_embs hΦ
  obtain ⟨Ψ, hΨ⟩ := Sector.exists_isRightCollapse
  obtain ⟨l', r', hl', hr'⟩ := exists_rightCollapse_embs hΨ
  have h : ∀ v w : (zero zeroDefect zeroDefect).space, v = w :=
    fun v w => Subsingleton.elim (α := Z0) v w
  exact ⟨⟨Φ, hΦ, zero zeroDefect zeroDefect, LinearIsometryEquiv.refl ℂ _, l, r, isVacuum_zero,
      hl, hr, fun _ _ => h _ _, fun _ _ => h _ _, fun _ _ => h _ _⟩,
    ⟨Ψ, hΨ, zero zeroDefect zeroDefect, LinearIsometryEquiv.refl ℂ _, l', r', isVacuum_zero,
      hl', hr', fun _ _ => h _ _, fun _ _ => h _ _, fun _ _ => h _ _⟩⟩

/-- One triangle identity does not make an adjunction: the zero defect and the identity defect
satisfy the first and are not adjoint. -/
theorem exists_triangle_not_adjunction :
    ∃ (F G FG GF : BicolouredNet Net.trivial Net.trivial) (φ : BicolouredNet.Fusion F G FG)
      (ψ : BicolouredNet.Fusion G F GF) (η : Sector (BicolouredNet.identity Net.trivial) GF)
      (ε : Sector FG (BicolouredNet.identity Net.trivial)),
      BicolouredNet.SatisfiesTriangle φ ψ η ε ∧ IsEmpty (BicolouredNet.Adjunction F G) := by
  have hz : Subsingleton (zero zeroDefect zeroDefect).space := inferInstanceAs (Subsingleton Z0)
  have hv := isVerticalFusion_zero (zero zeroDefect zeroDefect) (zero zeroDefect zeroDefect)
    zeroStandard (Or.inl hz)
  obtain ⟨φ⟩ := nonempty_fusion_zero isVacuum_zero
    isVacuum_lineSector (Or.inl hz)
  obtain ⟨ψ⟩ := nonempty_fusion_zero isVacuum_lineSector
    isVacuum_zero (Or.inr hz)
  obtain ⟨χ⟩ := nonempty_fusion_zero isVacuum_zero
    isVacuum_zero (Or.inl hz)
  refine ⟨zeroDefect, lineDefect, zeroDefect, zeroDefect, φ, ψ, zero _ _, zero _ _, ?_, ?_⟩
  · exact ⟨zeroDefect, zeroDefect, zeroDefect, zeroDefect, φ, χ, χ, ψ, .id zeroDefect,
      zero _ _, zero _ _, zero _ _, zero _ _, zero _ _, zero _ _,
      fun _ => ⟨fun _ => subsingleton_zeroAlgebra.elim _ _,
        fun _ => subsingleton_zeroAlgebra.elim _ _, fun _ => subsingleton_zeroAlgebra.elim _ _⟩,
      isVacuum_zero, isHorizontalFusion_zero _ _ (Or.inl hz),
      isHorizontalFusion_zero _ _ (Or.inr hz), hv,
      (isIdentity_zero ψ φ).1, (isIdentity_zero ψ φ).2, hv⟩
  · exact isEmpty_adjunction_of_subsingleton_left (fun _ => subsingleton_zeroAlgebra)
      (inferInstanceAs (Nontrivial ℂ))

/-- The second triangle identity alone does not make an adjunction either. -/
theorem exists_triangle'_not_adjunction :
    ∃ (F G FG GF : BicolouredNet Net.trivial Net.trivial) (φ : BicolouredNet.Fusion F G FG)
      (ψ : BicolouredNet.Fusion G F GF) (η : Sector (BicolouredNet.identity Net.trivial) GF)
      (ε : Sector FG (BicolouredNet.identity Net.trivial)),
      BicolouredNet.SatisfiesTriangle' φ ψ η ε ∧ IsEmpty (BicolouredNet.Adjunction F G) := by
  have hz : Subsingleton (zero zeroDefect zeroDefect).space := inferInstanceAs (Subsingleton Z0)
  have hv := isVerticalFusion_zero (zero zeroDefect zeroDefect) (zero zeroDefect zeroDefect)
    zeroStandard (Or.inl hz)
  obtain ⟨φ⟩ := nonempty_fusion_zero isVacuum_lineSector
    isVacuum_zero (Or.inr hz)
  obtain ⟨ψ⟩ := nonempty_fusion_zero isVacuum_zero
    isVacuum_lineSector (Or.inl hz)
  obtain ⟨χ⟩ := nonempty_fusion_zero isVacuum_zero
    isVacuum_zero (Or.inl hz)
  refine ⟨lineDefect, zeroDefect, zeroDefect, zeroDefect, φ, ψ, zero _ _, zero _ _, ?_, ?_⟩
  · exact ⟨zeroDefect, zeroDefect, zeroDefect, zeroDefect, φ, χ, χ, ψ, .id zeroDefect,
      zero _ _, zero _ _, zero _ _, zero _ _, zero _ _, zero _ _,
      fun _ => ⟨fun _ => subsingleton_zeroAlgebra.elim _ _,
        fun _ => subsingleton_zeroAlgebra.elim _ _, fun _ => subsingleton_zeroAlgebra.elim _ _⟩,
      isVacuum_zero, isHorizontalFusion_zero _ _ (Or.inr hz),
      isHorizontalFusion_zero _ _ (Or.inl hz), hv,
      (isIdentity_zero φ ψ).1, (isIdentity_zero φ ψ).2, hv⟩
  · exact isEmpty_adjunction_of_subsingleton_right (fun _ => subsingleton_zeroAlgebra)
      (inferInstanceAs (Nontrivial ℂ))

/-- The unit of an adjunction need not be an equivalence: the zero defect is adjoint to itself,
and no vertical fusion of the unit with a sector back is a vacuum sector of the identity defect. -/
theorem exists_adjunction_unit_not_invertible :
    ∃ (F G : BicolouredNet Net.trivial Net.trivial) (a : BicolouredNet.Adjunction F G),
      ∀ (K : Sector a.compGF (BicolouredNet.identity Net.trivial))
        (V : Sector (BicolouredNet.identity Net.trivial) (BicolouredNet.identity Net.trivial)),
        Sector.IsVerticalFusion a.unit K V → ¬ V.IsVacuum := by
  have hz : Subsingleton (zero zeroDefect zeroDefect).space := inferInstanceAs (Subsingleton Z0)
  have hv := isVerticalFusion_zero (zero zeroDefect zeroDefect) (zero zeroDefect zeroDefect)
    zeroStandard (Or.inl hz)
  obtain ⟨φ⟩ := nonempty_fusion_zero isVacuum_zero isVacuum_zero (Or.inl hz)
  obtain ⟨d⟩ := nonempty_fusion_zero isVacuum_lineSector isVacuum_zero (Or.inr hz)
  obtain ⟨b⟩ := nonempty_fusion_zero isVacuum_zero isVacuum_lineSector (Or.inl hz)
  have hass : BicolouredNet.IsAssociator φ φ φ φ (.id zeroDefect) :=
    fun _ => ⟨fun _ => subsingleton_zeroAlgebra.elim _ _,
      fun _ => subsingleton_zeroAlgebra.elim _ _, fun _ => subsingleton_zeroAlgebra.elim _ _⟩
  refine ⟨zeroDefect, zeroDefect, ⟨zeroDefect, zeroDefect, φ, φ, zero _ _, zero _ _,
    ⟨zeroDefect, zeroDefect, zeroDefect, zeroDefect, b, φ, φ, d, .id zeroDefect,
      zero _ _, zero _ _, zero _ _, zero _ _, zero _ _, zero _ _, hass, isVacuum_zero,
      isHorizontalFusion_zero _ _ (Or.inl hz), isHorizontalFusion_zero _ _ (Or.inr hz), hv,
      (isIdentity_zero d b).1, (isIdentity_zero d b).2, hv⟩,
    ⟨zeroDefect, zeroDefect, zeroDefect, zeroDefect, d, φ, φ, b, .id zeroDefect,
      zero _ _, zero _ _, zero _ _, zero _ _, zero _ _, zero _ _, hass, isVacuum_zero,
      isHorizontalFusion_zero _ _ (Or.inr hz), isHorizontalFusion_zero _ _ (Or.inl hz), hv,
      (isIdentity_zero d b).1, (isIdentity_zero d b).2, hv⟩⟩, fun K V hV hvac => ?_⟩
  obtain ⟨S, R, W, -⟩ := hV
  have : Subsingleton (zero lineDefect zeroDefect).toBimodule.space :=
    inferInstanceAs (Subsingleton Z0)
  have := subsingleton_product R (Or.inl this)
  have hV0 : Subsingleton V.space := W.symm.toLinearEquiv.toEquiv.subsingleton
  obtain ⟨v, hv1, -⟩ := eq_smul_of_isVacuum hvac
  rw [hV0.elim v 0, norm_zero] at hv1
  exact zero_ne_one hv1

/-- A dualisable sector need not be invertible: no vertical fusion of the plane over the trivial net
with a sector back is a vacuum sector. -/
theorem exists_isDualizable_not_invertible :
    ∃ (D E : BicolouredNet Net.trivial Net.trivial) (H : Sector D E), H.IsDualizable ∧
      ∀ (K : Sector E D) (V : Sector D D), Sector.IsVerticalFusion H K V → ¬ V.IsVacuum := by
  refine ⟨lineDefect, lineDefect, lineSector (EuclideanSpace ℂ (Fin 2)), isDualizable_euclidean 2,
    fun K V ⟨S, R, W, _⟩ hV => ?_⟩
  obtain ⟨u, hu, hw⟩ := eq_smul_of_isVacuum hV
  have : Nontrivial (lineDefect.alg BiInterval.standard).space := inferInstanceAs (Nontrivial ℂ)
  obtain ⟨v, hv⟩ := IsScalar.exists_norm_eq_one S
  obtain ⟨e, -⟩ := isScalar.exists_fusionEquiv R hv
  have hK : Nontrivial K.toBimodule.space := by
    by_contra h
    have := subsingleton_product R (Or.inr (not_nontrivial_iff_subsingleton.1 h))
    have hV0 : Subsingleton V.space := W.symm.toLinearEquiv.toEquiv.subsingleton
    rw [hV0.elim u 0, norm_zero] at hu
    exact zero_ne_one hu
  obtain ⟨k, hk⟩ := exists_ne (0 : K.toBimodule.space)
  let t : Fin 2 → V.space := fun i =>
    W (e.symm (tensorVector (EuclideanSpace.single i 1 : EuclideanSpace ℂ (Fin 2)) k))
  have hs : ∀ i j, ⟪(EuclideanSpace.single i 1 : EuclideanSpace ℂ (Fin 2)),
      EuclideanSpace.single j 1⟫_ℂ = if i = j then 1 else 0 := fun i j => by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]
  have ht : ∀ i j, ⟪t i, t j⟫_ℂ = (if i = j then 1 else 0) * ⟪k, k⟫_ℂ := fun i j =>
    (W.inner_map_map _ _).trans ((e.symm.inner_map_map _ _).trans
      ((HilbertTensor.inner_tensorVector _ _ _ _).trans (congrArg (· * _) (hs i j))))
  obtain ⟨c, hc⟩ := hw (t 0)
  obtain ⟨d, hd⟩ := hw (t 1)
  have h01 := ht 0 1
  rw [hc, hd, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hu] at h01
  have h : c = 0 ∨ d = 0 := by simpa using h01
  have hn : ∀ i, t i ≠ 0 := fun i h0 => by
    have h1 := ht i i
    rw [h0, inner_zero_left, if_pos rfl, one_mul, eq_comm, inner_self_eq_zero] at h1
    exact hk h1
  rcases h with rfl | rfl
  · exact hn 0 (by rw [hc, zero_smul])
  · exact hn 1 (by rw [hd, zero_smul])

/-- A defect between conformal nets has a fusion with the identity defect on the left, and every
such fusion has a left identity sector. -/
theorem exists_isLeftIdentity (hA : A.IsConformal) (hB : B.IsConformal) {D : BicolouredNet A B}
    (hD : D.IsDefect) :
    (∃ F, Nonempty (BicolouredNet.Fusion (BicolouredNet.identity A) D F)) ∧
      ∀ (F : BicolouredNet A B) (φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F),
        ∃ L : Sector F D, L.IsLeftIdentity φ :=
  ⟨⟨_, ⟨BicolouredNet.leftUnitFusion hA hD
    (FurtherNotions.ConformalNets.exists_isVacuum hA hB hD)⟩⟩,
    fun _ φ => FurtherNotions.exists_leftIdentity hA hB hD φ⟩

/-- A defect between conformal nets has a fusion with the identity defect on the right, and every
such fusion has a right identity sector. -/
theorem exists_isRightIdentity (hA : A.IsConformal) (hB : B.IsConformal) {D : BicolouredNet A B}
    (hD : D.IsDefect) :
    (∃ F, Nonempty (BicolouredNet.Fusion D (BicolouredNet.identity B) F)) ∧
      ∀ (F : BicolouredNet A B) (φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F),
        ∃ L : Sector F D, L.IsRightIdentity φ :=
  ⟨⟨_, ⟨BicolouredNet.rightUnitFusion hB hD
    (FurtherNotions.ConformalNets.exists_isVacuum hA hB hD)⟩⟩,
    fun _ φ => FurtherNotions.exists_rightIdentity hA hB hD φ⟩

/-- Over a conformal net the reflection of a left identity sector is its inverse under vertical
fusion. -/
theorem isVerticalFusion_turned_of_isLeftIdentity (hA : A.IsConformal) {D F : BicolouredNet A B}
    (hD : D.IsDefect) {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F} {L : Sector F D}
    (h : L.IsLeftIdentity φ) {j : L.space ≃ₗᵢ⋆[ℂ] L.space} (hj : ∀ v, j (j v) = v) :
    ∃ (V : Sector F F) (W : Sector D D), V.IsVacuum ∧ W.IsVacuum ∧
      Sector.IsVerticalFusion L (L.turned hj) V ∧ Sector.IsVerticalFusion (L.turned hj) L W :=
  FurtherNotions.ConformalNets.turned_isInverse_of_isLeftIdentity hA hD h hj

/-- Over a conformal net the reflection of a right identity sector is its inverse under vertical
fusion. -/
theorem isVerticalFusion_turned_of_isRightIdentity (hB : B.IsConformal) {D F : BicolouredNet A B}
    (hD : D.IsDefect) {φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F} {L : Sector F D}
    (h : L.IsRightIdentity φ) {j : L.space ≃ₗᵢ⋆[ℂ] L.space} (hj : ∀ v, j (j v) = v) :
    ∃ (V : Sector F F) (W : Sector D D), V.IsVacuum ∧ W.IsVacuum ∧
      Sector.IsVerticalFusion L (L.turned hj) V ∧ Sector.IsVerticalFusion (L.turned hj) L W :=
  FurtherNotions.ConformalNets.turned_isInverse_of_isRightIdentity hB hD h hj

/-- The functions on the subsets of an interval form a net. When the points of the left part of the
upper half circle act on its vacuum sector at their images under `a`, and those of the right part at
their images under `b`, this is a left identity sector exactly if `a` and `b` are a left collapse on
the two parts, moved apart by `1/3`. -/
theorem isLeftIdentity_moved_iff {a b : ℝ → ℝ} :
    (FurtherNotions.Subsets.moved a b).IsLeftIdentity FurtherNotions.Subsets.fusion ↔
      ∃ Φ, Sector.IsLeftCollapse Φ ∧ (∀ x, -1 < x → x < 1 / 3 → a x = Φ (x - 1 / 3)) ∧
        ∀ x, -(1 / 3) < x → x < 1 → b x = Φ (x + 1 / 3) := by
  refine ⟨FurtherNotions.Subsets.eq_of_isLeftIdentity, fun ⟨Φ, hΦ, ha, hb⟩ => ?_⟩
  obtain ⟨l, r, hl, hr⟩ := exists_leftCollapse_embs hΦ
  exact FurtherNotions.Subsets.isLeftIdentity_moved hΦ l r hl hr ha hb

/-- The same for right identity sectors and right collapses. -/
theorem isRightIdentity_moved_iff {a b : ℝ → ℝ} :
    (FurtherNotions.Subsets.moved a b).IsRightIdentity FurtherNotions.Subsets.fusion ↔
      ∃ Φ, Sector.IsRightCollapse Φ ∧ (∀ x, -1 < x → x < 1 / 3 → a x = Φ (x - 1 / 3)) ∧
        ∀ x, -(1 / 3) < x → x < 1 → b x = Φ (x + 1 / 3) := by
  refine ⟨FurtherNotions.Subsets.eq_of_isRightIdentity, fun ⟨Φ, hΦ, ha, hb⟩ => ?_⟩
  obtain ⟨l, r, hl, hr⟩ := exists_rightCollapse_embs hΦ
  exact FurtherNotions.Subsets.isRightIdentity_moved hΦ l r hl hr ha hb

/-- When the points of both parts act at their own places, the result is an identity sector on
neither side. -/
theorem not_isIdentity_moved_id :
    ¬ (FurtherNotions.Subsets.moved id id).IsLeftIdentity FurtherNotions.Subsets.fusion ∧
      ¬ (FurtherNotions.Subsets.moved id id).IsRightIdentity FurtherNotions.Subsets.fusion := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨Φ, hΦ, ha, hb⟩ := isLeftIdentity_moved_iff.1 h
    have h₁ := ha 0 (by norm_num) (by norm_num)
    have h₂ := hb 0 (by norm_num) (by norm_num)
    have := collapse_strictMono hΦ (show (0 : ℝ) - 1 / 3 < 0 + 1 / 3 by norm_num)
    simp only [id] at h₁ h₂
    linarith
  · obtain ⟨Φ, hΦ, ha, hb⟩ := isRightIdentity_moved_iff.1 h
    have h₁ := ha 0 (by norm_num) (by norm_num)
    have h₂ := hb 0 (by norm_num) (by norm_num)
    have := collapse_strictMono hΦ (show -((0 : ℝ) + 1 / 3) < -(0 - 1 / 3) by norm_num)
    simp only [id, neg_neg] at h₁ h₂ this
    linarith

/-- The choice of the collapse is harmless for left identity sectors. -/
theorem isUnitarilyEquivalent_of_isLeftIdentity {D F : BicolouredNet A B} (hA : A.IsConformal)
    (hD : D.IsDefect) {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F} {L L' : Sector F D}
    (h : L.IsLeftIdentity φ) (h' : L'.IsLeftIdentity φ) :
    L.toBimodule.IsUnitarilyEquivalent L'.toBimodule :=
  h.isUnitarilyEquivalent hA.toSatisfiesAxioms hD h'

/-- The choice of the collapse is harmless for right identity sectors. -/
theorem isUnitarilyEquivalent_of_isRightIdentity {D F : BicolouredNet A B} (hB : B.IsConformal)
    (hD : D.IsDefect) {φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F} {L L' : Sector F D}
    (h : L.IsRightIdentity φ) (h' : L'.IsRightIdentity φ) :
    L.toBimodule.IsUnitarilyEquivalent L'.toBimodule :=
  h.isUnitarilyEquivalent hB.toSatisfiesAxioms hD h'

/-- The functions on a set `S` over the points of two nets of functions and the same functions read
in the other direction have a unit and a counit on the diagonals. When one of their maps into the
composite is changed by a permutation `τ` of `S` over both sets of points, these satisfy one of the
triangle identities only if `τ` is the identity. -/
theorem eq_one_of_satisfiesTriangle {X Y S : Type} [DecidableEq S]
    {a : X → FurtherNotions.ConformalNets.NetPoint A} (ha : FurtherNotions.ConformalNets.IsPointNet a)
    {b : Y → FurtherNotions.ConformalNets.NetPoint B} (hb : FurtherNotions.ConformalNets.IsPointNet b)
    (w : S → X) (k : S → Y) {τ : Equiv.Perm S} (hw : ∀ s, w (τ s) = w s) (hk : ∀ s, k (τ s) = k s)
    (h : BicolouredNet.SatisfiesTriangle (FurtherNotions.ConformalNets.fusionPairs hb w k)
        (FurtherNotions.ConformalNets.permutedPairs ha w k hw hk)
        (FurtherNotions.ConformalNets.diagonalUnit b w k)
        (FurtherNotions.ConformalNets.diagonalCounit a w k) ∨
      BicolouredNet.SatisfiesTriangle' (FurtherNotions.ConformalNets.fusionPairs hb w k)
        (FurtherNotions.ConformalNets.permutedPairs ha w k hw hk)
        (FurtherNotions.ConformalNets.diagonalUnit b w k)
        (FurtherNotions.ConformalNets.diagonalCounit a w k)) : τ = 1 :=
  FurtherNotions.ConformalNets.eq_one_of_satisfiesTriangle ha hb w k hw hk h

/-- The triangle identities see how the two defects map into their composite: for an adjunction and
other maps into the composite, the same unit and counit satisfy neither of them. -/
theorem exists_fusion_not_satisfiesTriangle :
    ∃ (F G : BicolouredNet Net.trivial Net.trivial) (a : BicolouredNet.Adjunction F G)
      (ψ : BicolouredNet.Fusion G F a.compGF),
      ¬ BicolouredNet.SatisfiesTriangle a.fusionFG ψ a.unit a.counit ∧
        ¬ BicolouredNet.SatisfiesTriangle' a.fusionFG ψ a.unit a.counit :=
  FurtherNotions.ConformalNets.exists_fusion_not_satisfiesTriangle

end ConformalNet.AdjunctionTests

end
