/-
Tests for the completed framed skein of series.
-/
import Canon.Geometry.SkeinCount.Series
import Canon.Lemmas.Geometry.SkeinCount.CoreBands
import Canon.Lemmas.Geometry.SkeinCount.SeriesCoeff
import Canon.Lemmas.Homfly.FramedSkein.Linking
import Canon.Lemmas.Homfly.FramedSkein.Union
import Canon.Lemmas.Skein.FramedSkein.UnlinkLinking
import Canon.Lemmas.Skein.OrientedBall
import Canon.Lemmas.Skein.StackIsotopy
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.SkeinCount.LinkedRings
import Canon.Lemmas.SkeinCount.SpaceSkein
import Canon.Lemmas.SkeinCount.TorusLinks
import Canon.Lemmas.SkeinCount.TorusPlane
import Canon.Lemmas.SkeinCount.Union.TensorSkein

/-!
# Tests for the completed framed skein

* In the skein of three-space the Hopf link's crossing, a twisted circle and a split circle give
  the three relations, and a linked circle does not count as split; a series of infinitely many
  relations is zero.
* Each link in three-space is the empty link times exactly one series, its framed HOMFLYPT
  polynomial.
* The empty link is nonzero in each degree, in every manifold, and the framing variables of two
  components are different.
* For a connected manifold the framed skein over `ℤ[a^±]((z))`, with one variable `a`, is dense in
  the completed skein; for a disjoint union of two the tensor product of their skeins is.
* In the solid torus a link lies in the part of its winding number and in no other: the parallels of
  the core wind as often as there are of them, the reversed core once backwards.  The parts are
  independent, and each is the completion of the span of the links of its winding number.
* Over the planar annulus the completed skein of the solid torus and its parts give those of
  `SkeinCount`.
-/

namespace SkeinsOnBranes.SeriesTest

noncomputable section

open scoped Manifold ContDiff TensorProduct
open Set Skein Homfly Skein.HopfTriple
open GaussLinking KauffmanSphere KauffmanSphere.Unlink
open Manifold.Orientation (euclidean)
open Skein.SolidTorus

section General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The power `a_j ^ k` of the framing variable of the component of `m`. -/
def a (m : M) (k : ℤ) : FramingRing M :=
  AddMonoidAlgebra.single (Finsupp.single (m : ConnectedComponents M) k) 1

/-- The values of the coefficients when each framing variable is replaced by a sign. -/
def evalSigns (ε : ConnectedComponents M → ℤˣ) : FramingRing M →+* ℤ :=
  ((AddMonoidAlgebra.lift ℤ ℤ (ConnectedComponents M →₀ ℤ))
    { toFun := fun v => ((v.toAdd.prod fun j k => ε j ^ k : ℤˣ) : ℤ)
      map_one' := by simp
      map_mul' := fun v w => by
        rw [toAdd_mul, Finsupp.prod_add_index' (by simp) (by simp [zpow_add]),
          Units.val_mul] }).toRingHom

theorem evalSigns_a (ε : ConnectedComponents M → ℤˣ) (m : M) (k : ℤ) :
    evalSigns ε (a m k) = ((ε m ^ k : ℤˣ) : ℤ) := by
  refine (AddMonoidAlgebra.lift_single ..).trans ((one_smul _ _).trans ?_)
  exact congrArg Units.val (Finsupp.prod_single_index (h := fun j k => ε j ^ k) (zpow_zero _))

variable (IM M) in
/-- The class of the empty link. -/
def emptyLink : OrientedLinkClass IM M :=
  OrientedLinkClass.mk (Fin.elim0 : Fin 0 → ℝ × ℝ → M) (IsBandFamily.of_fin_zero _)

/-- The series `z ^ m` times one link. -/
def single (m : ℤ) (c : OrientedLinkClass IM M) : SeriesSpace IM M :=
  show seriesSubgroup IM M from
    ⟨fun n => if n = m then Finsupp.single c 1 else 0, m, fun _ hn => if_neg (ne_of_lt hn)⟩

/-- The number of components of an isotopy class. -/
def components : OrientedLinkClass IM M → ℕ :=
  Quotient.lift (fun L : OrientedFramedLink IM M => L.1) fun L L' h => by
    induction h with
    | rel L L' h =>
      obtain ⟨-, σ, -⟩ := h
      simpa using Fintype.card_congr σ
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A link with components is not the empty link. -/
theorem mk_ne_emptyLink {n : ℕ} (hn : n ≠ 0) {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily IM b) : OrientedLinkClass.mk b hb ≠ emptyLink IM M :=
  fun h => hn (congrArg components h)

variable [IsManifold IM ∞ M]

/-- The coefficient of the empty link at signs vanishes on the relations. -/
theorem evalSigns_relators (o : Manifold.Orientation IM M) (ε : ConnectedComponents M → ℤˣ)
    (x : SeriesSpace IM M) (hx : x ∈ relators o) (n : ℤ) :
    evalSigns ε (x.coeff n (emptyLink IM M)) = 0 := by
  have h0 {k : ℕ} {b : Fin k → ℝ × ℝ → M} (hk : k ≠ 0) (hb : IsBandFamily IM b) :
      (SeriesSpace.link (.mk b hb)).coeff n (emptyLink IM M) = 0 := by
    rw [SeriesSpace.coeff_link]
    split_ifs
    · exact Finsupp.single_eq_of_ne' (mk_ne_emptyLink hk hb)
    · rfl
  have h1 {k : ℕ} {b : Fin k → ℝ × ℝ → M} (hk : k ≠ 0) (hb : IsBandFamily IM b) (j : ℤ)
      (r : FramingRing M) : ((HahnSeries.single j r : LaurentSeries (FramingRing M)) •
        SeriesSpace.link (.mk b hb)).coeff n (emptyLink IM M) = 0 := by
    rw [SeriesSpace.coeff_single_smul_link]
    split_ifs
    · exact Finsupp.single_eq_of_ne' (mk_ne_emptyLink hk hb)
    · rfl
  rcases hx with (⟨n', k, bp, bm, bz, hp, hm, hz, ht, rfl⟩ | ⟨n', b, k, t, hb, hb', -, rfl⟩) |
    ⟨n', b, φ, hb, hb', -, -, rfl⟩
  · obtain ⟨φ, -, -, -, -, ⟨i, -⟩, -, -, -, hz0, -⟩ := ht
    have hk : k ≠ 0 := by
      rintro rfl
      have hs : smoothAbs 3 = 3 := by
        rw [smoothAbs, Real.smoothTransition.zero_of_nonpos (by norm_num), add_zero,
          Real.sqrt_mul_self (by norm_num)]
      have hp0 : φ !₂[0, 3, 0] ∈ φ '' (zeroSmoothing ∩ standardBall) := by
        refine Set.mem_image_of_mem φ ⟨⟨by simp, ?_⟩, fun j => ?_⟩
        · simp [hs]
        · fin_cases j <;> simp
      rw [← hz0] at hp0
      obtain ⟨j, -⟩ := hp0.1
      exact j.elim0
    rw [SeriesSpace.coeff_sub, SeriesSpace.coeff_sub, Finsupp.sub_apply, Finsupp.sub_apply,
      h0 (Fin.pos i).ne', h0 (Fin.pos i).ne', h1 hk]
    simp
  · rw [SeriesSpace.coeff_sub, Finsupp.sub_apply, h0 (Fin.pos k).ne', framingPower,
      h1 (Fin.pos k).ne']
    simp
  · rw [SeriesSpace.coeff_sub, Finsupp.sub_apply, h1 (Nat.succ_ne_zero n'), sub_smul,
      SeriesSpace.coeff_sub, framingPower, framingPower, SeriesSpace.coeff_single_smul_link,
      SeriesSpace.coeff_single_smul_link]
    split_ifs
    · have h2 : ε (φ 0) ^ (1 : ℤ) = ε (φ 0) ^ (-1 : ℤ) := by
        rw [zpow_neg, zpow_one, Int.units_inv_eq_self]
      rw [Finsupp.sub_apply, map_sub, map_sub, map_zero, zero_sub, neg_eq_zero, sub_eq_zero]
      by_cases hc : OrientedLinkClass.mk b hb = emptyLink IM M
      · rw [hc, Finsupp.single_eq_same, Finsupp.single_eq_same]
        exact (evalSigns_a ε (φ 0) 1).trans ((congrArg _ h2).trans (evalSigns_a ε (φ 0) (-1)).symm)
      · rw [Finsupp.single_eq_of_ne' hc, Finsupp.single_eq_of_ne' hc]
    · simp

/-- The empty link, times any coefficient which is nonzero when the framing variables are replaced
by suitable signs, is nonzero in each degree. -/
theorem mk_emptyLink_ne_zero (o : Manifold.Orientation IM M) (m : ℤ) (c : FramingRing M)
    (ε : ConnectedComponents M → ℤˣ) (hc : evalSigns ε c ≠ 0) (f : SeriesSpace IM M)
    (hf : ∀ n, f.coeff n = if n = m then Finsupp.single (emptyLink IM M) c else 0) :
    CompletedSkein.mk o f ≠ 0 := by
  intro h
  have h1 := SeriesSpace.value_eq_zero (ev := evalSigns ε) (φ := (evalSigns ε).toAddMonoidHom.comp
    (Finsupp.applyAddHom (emptyLink IM M))) (fun p y => map_mul (evalSigns ε) p _)
    (evalSigns_relators o ε) h m
  rw [hf, if_pos rfl] at h1
  exact hc ((congrArg _ Finsupp.single_eq_same.symm).trans h1)

/-- The framing variables of two components are different: the empty link times their difference is
not zero. -/
theorem mk_framing_sub_ne_zero (o : Manifold.Orientation IM M) {p q : M}
    (h : (p : ConnectedComponents M) ≠ q) (f : SeriesSpace IM M)
    (hf : ∀ n, f.coeff n = if n = 0 then Finsupp.single (emptyLink IM M) (a p 1 - a q 1) else 0) :
    CompletedSkein.mk o f ≠ 0 := by
  classical
  refine mk_emptyLink_ne_zero o 0 _ (Function.update 1 q (-1)) ?_ f hf
  rw [map_sub, evalSigns_a, evalSigns_a, Function.update_of_ne h, Function.update_self]
  norm_num

/-- The framed skein over Laurent series in `z`, with the framing variable `a_j` of the component of
`m` and the value `(a_j - a_j⁻¹) / z` of the unknot. -/
abbrev LaurentSkein {N : Type*} [TopologicalSpace N] (o : Manifold.Orientation IM M) (m : N) :
    Type _ :=
  FramedSkein o (HahnSeries.single 0 (a m 1)) (HahnSeries.single 1 1)
    (HahnSeries.single (-1) (a m 1) - HahnSeries.single (-1) (a m (-1)))

/-- A link in this skein. -/
abbrev LaurentSkein.mk {N : Type*} [TopologicalSpace N] (o : Manifold.Orientation IM M) (m : N)
    {k : ℕ} (b : Fin k → ℝ × ℝ → M) (hb : IsBandFamily IM b) : LaurentSkein o m :=
  FramedSkein.mk o _ _ _ b hb

/-- For a connected manifold the framed skein over `ℤ[a^±]((z))`, with one variable `a` and the
value `(a - a⁻¹) / z` of the unknot, maps to the completed skein, and each element of this is the
image of an element of the skein up to a series of high degree. -/
theorem exists_skeinMap [ConnectedSpace M] (o : Manifold.Orientation IM M) (p : M) :
    ∃ Φ : LaurentSkein o p →ₗ[LaurentSeries (FramingRing M)] CompletedSkein o,
      (∀ (k : ℕ) (b : Fin k → ℝ × ℝ → M) (hb : IsBandFamily IM b),
        Φ (.mk o p b hb) = CompletedSkein.mk o (single 0 (.mk b hb))) ∧
      ∀ (f : SeriesSpace IM M) (N : ℤ), ∃ y, ∃ g : SeriesSpace IM M,
        (∀ n < N, g.coeff n = 0) ∧ CompletedSkein.mk o f = Φ y + CompletedSkein.mk o g := by
  have hδ : HahnSeries.single 1 1 *
      (HahnSeries.single (-1) (a p 1) - HahnSeries.single (-1) (a p (-1))) =
      framingPower p 1 - framingPower p (-1) := by
    simp [mul_sub, framingPower, a]
  obtain ⟨Φ, hΦ, h⟩ := SkeinsOnBranes.exists_skeinMap o p hδ
  exact ⟨Φ, fun k b hb => (hΦ k b hb).trans (congrArg (CompletedSkein.mk o)
    (SeriesSpace.ext fun n => SeriesSpace.coeff_link _ n)), h⟩

/-- A link in one manifold and one in another, as a link in their disjoint union. -/
abbrev sumBands {M' : Type*} {k l : ℕ} (b : Fin k → ℝ × ℝ → M) (c : Fin l → ℝ × ℝ → M') :
    Fin (k + l) → ℝ × ℝ → M ⊕ M' :=
  Fin.append (fun i x => .inl (b i x)) fun i x => .inr (c i x)

/-- For a disjoint union of two connected manifolds the tensor product of their framed skeins over
`ℤ[a^±, a'^±]((z))`, each with the framing variable of its component, maps to the completed skein by
the union of links, and each element of this is the image of an element of the tensor product up to
a series of high degree. -/
theorem exists_tensorMap [ConnectedSpace M] [T2Space M] {M' : Type*} [TopologicalSpace M']
    [ChartedSpace HM M'] [IsManifold IM ∞ M'] [ConnectedSpace M'] [T2Space M']
    (o₁ : Manifold.Orientation IM M) (o₂ : Manifold.Orientation IM M') (p : M) (q : M') :
    ∃ Φ : LaurentSkein o₁ (.inl p : M ⊕ M') ⊗[LaurentSeries (FramingRing (M ⊕ M'))]
        LaurentSkein o₂ (.inr q : M ⊕ M') →ₗ[LaurentSeries (FramingRing (M ⊕ M'))]
          CompletedSkein (o₁.sum o₂),
      (∀ (k l : ℕ) (b : Fin k → ℝ × ℝ → M) (c : Fin l → ℝ × ℝ → M') (hb : IsBandFamily IM b)
        (hc : IsBandFamily IM c) (hbc : IsBandFamily IM (sumBands b c)),
        Φ (.mk o₁ _ b hb ⊗ₜ .mk o₂ _ c hc) =
          CompletedSkein.mk (o₁.sum o₂) (single 0 (.mk _ hbc))) ∧
      ∀ (f : SeriesSpace IM (M ⊕ M')) (N : ℤ), ∃ y, ∃ g : SeriesSpace IM (M ⊕ M'),
        (∀ n < N, g.coeff n = 0) ∧
          CompletedSkein.mk (o₁.sum o₂) f = Φ y + CompletedSkein.mk (o₁.sum o₂) g := by
  have hz (m : M ⊕ M') : HahnSeries.single 1 1 *
      (HahnSeries.single (-1) (a m 1) - HahnSeries.single (-1) (a m (-1))) =
      framingPower m 1 - framingPower m (-1) := by
    simp [mul_sub, framingPower, a]
  obtain ⟨Φ, h, h'⟩ := SkeinsOnBranes.exists_tensorMap (o := o₁) o₂ p q (hz _) (hz _)
  exact ⟨Φ, fun k l b c hb hc hbc => (h k l b c hb hc hbc).trans (congrArg (CompletedSkein.mk _)
    (SeriesSpace.ext fun n => SeriesSpace.coeff_link _ n)), h'⟩

end General

section Space

/-- The oriented three-space in which the relations are tested. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Three-space has one framing variable. -/
theorem a_eq (p q : E3) (k : ℤ) : a p k = a q k :=
  congrArg (fun j => (.single (.single j k) 1 : FramingRing E3)) (Subsingleton.elim _ _)

/-- The relation of the unlink with one band turned once. -/
theorem twist_mem_relators (k : ℕ) (i : Fin k) :
    .link (.mk _ (isBandFamily_update_flatBands k i)) -
        (HahnSeries.single 0 (a 0 1) : LaurentSeries (FramingRing E3)) •
          .link (.mk _ (isBandFamily_flatBands k)) ∈ relators (euclidean 3) :=
  Or.inl (Or.inr ⟨k, _, i, _, isBandFamily_flatBands k,
    isBandFamily_update_flatBands k i, ⟨isBandFamily_flatBands k,
      isBandFamily_update_flatBands k i, ⟨id, strictMono_id, fun s => turnedBand_zero k i s⟩,
      ⟨_, k, _, isBandFamily_flatBands k, rfl⟩,
      ⟨_, k, _, isBandFamily_update_flatBands k i, rfl⟩, rfl, rfl,
      isFramingTwist_update_flatBands k i rfl rfl⟩, by rw [a_eq 0 (flatBands k i 0)]; rfl⟩)

/-- The coefficients of the relation of the unlink with one band turned once. -/
theorem coeff_twist (k : ℕ) (i : Fin k) (n : ℤ) :
    SeriesSpace.coeff (.link (.mk _ (isBandFamily_update_flatBands k i)) -
        (HahnSeries.single 0 (a 0 1) : LaurentSeries (FramingRing E3)) •
          .link (.mk _ (isBandFamily_flatBands k))) n = if n = 0 then
      Finsupp.single (OrientedLinkClass.mk (Function.update (flatBands k) i (turnedBand i))
          (isBandFamily_update_flatBands k i)) 1 -
        Finsupp.single (OrientedLinkClass.mk (flatBands k) (isBandFamily_flatBands k)) (a 0 1)
      else 0 := by
  rw [SeriesSpace.coeff_sub, SeriesSpace.coeff_link, SeriesSpace.coeff_single_smul_link]
  split_ifs
  · rfl
  · rw [sub_zero]

/-- The unlink with one band turned once is `a` times the unlink. -/
theorem mk_twisted_unlink (k : ℕ) (i : Fin k) (f : SeriesSpace 𝓘(ℝ, E3) E3)
    (hf : ∀ n : ℤ, f.coeff n = if n = 0 then
      Finsupp.single (OrientedLinkClass.mk (Function.update (flatBands k) i (turnedBand i))
          (isBandFamily_update_flatBands k i)) 1 -
        Finsupp.single (OrientedLinkClass.mk (flatBands k) (isBandFamily_flatBands k)) (a 0 1)
      else 0) :
    CompletedSkein.mk (euclidean 3) f = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 fun _ => ⟨_, Submodule.subset_span (twist_mem_relators k i),
    fun n _ => (coeff_twist k i n).trans (hf n).symm⟩

/-- The Hopf link, its changed crossing and its smoothing give `L₊ - L₋ = z L₀`. -/
theorem mk_hopf (f : SeriesSpace 𝓘(ℝ, E3) E3)
    (hf : ∀ n : ℤ, f.coeff n =
      (if n = 0 then Finsupp.single (OrientedLinkClass.mk plusBands isBandFamily_plusBands) 1 -
        Finsupp.single (OrientedLinkClass.mk ![minusBands 1, minusBands 0]
          isBandFamily_minusBands_swap) 1 else 0) -
      if n = 1 then Finsupp.single (OrientedLinkClass.mk zeroBands isBandFamily_zeroBands) 1
        else 0) :
    CompletedSkein.mk (euclidean 3) f = 0 := by
  have h : f ∈ relators (euclidean 3) := Or.inl (Or.inl ⟨2, 1, _, _, _, isBandFamily_plusBands,
    isBandFamily_minusBands_swap, isBandFamily_zeroBands, isFramedSkeinTriple_hopf,
    SeriesSpace.ext fun n => ?_⟩)
  · exact (Submodule.Quotient.mk_eq_zero _).2 fun N => ⟨f, Submodule.subset_span h, fun _ _ => rfl⟩
  rw [hf n, SeriesSpace.coeff_sub, SeriesSpace.coeff_sub, SeriesSpace.coeff_link,
    SeriesSpace.coeff_link, SeriesSpace.coeff_single_smul_link]
  by_cases hn : n = 0 <;> simp [hn]

/-- The flat circle of the plane is a family of bands. -/
theorem isBandFamily_flatCircle : IsBandFamily 𝓘(ℝ, E3)
    (Fin.append (Fin.elim0 : Fin 0 → ℝ × ℝ → E3) (circleBand (id : E3 → E3))) := by
  have e : circleBand (id : E3 → E3) = fun _ p => tiltedBand 0 p := by
    funext i p
    simp [circleBand, tiltedBand, flatRing]
  exact (IsBandFamily.of_fin_zero _).append (e ▸ isBandFamily_tiltedBand 0)
    (by simp [bandSet])

/-- The flat circle is `(a - a⁻¹) / z` times the empty link. -/
theorem mk_flat_circle (f : SeriesSpace 𝓘(ℝ, E3) E3)
    (hf : ∀ n : ℤ, f.coeff n =
      (if n = 0 then Finsupp.single (OrientedLinkClass.mk _ isBandFamily_flatCircle) 1 else 0) -
      if n = -1 then Finsupp.single (emptyLink 𝓘(ℝ, E3) E3) (a 0 1 - a 0 (-1)) else 0) :
    CompletedSkein.mk (euclidean 3) f = 0 := by
  have h : (HahnSeries.single 1 1 : LaurentSeries (FramingRing E3)) • f ∈
      relators (euclidean 3) := Or.inr ⟨0, Fin.elim0, id, IsBandFamily.of_fin_zero _,
    isBandFamily_flatCircle, isOrientedBall_id, by simp [bandSet], SeriesSpace.ext fun n => ?_⟩
  · have h1 : f = (HahnSeries.single (-1) 1 : LaurentSeries (FramingRing E3)) •
        (HahnSeries.single 1 1 : LaurentSeries (FramingRing E3)) • f := by
      rw [smul_smul, HahnSeries.single_mul_single, neg_add_cancel, one_mul]
      exact (one_smul _ _).symm
    exact (Submodule.Quotient.mk_eq_zero _).2 fun N =>
      ⟨f, h1 ▸ Submodule.smul_mem _ _ (Submodule.subset_span h), fun _ _ => rfl⟩
  rw [SeriesSpace.coeff_single_smul, hf, SeriesSpace.coeff_sub, SeriesSpace.coeff_single_smul_link,
    sub_smul, SeriesSpace.coeff_sub, framingPower, framingPower, SeriesSpace.coeff_single_smul_link,
    SeriesSpace.coeff_single_smul_link, one_smul]
  by_cases hn : n = 0
  · simp [hn, Finsupp.single_sub, a, emptyLink]
  · simp [hn, sub_eq_zero]

/-- **The framed HOMFLYPT polynomial.** Each link in three-space is a multiple of the empty link, by
exactly one series in `z` over `ℤ[a^±]`. -/
theorem existsUnique_smul_emptyLink {k : ℕ} {b : Fin k → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) (f e : SeriesSpace 𝓘(ℝ, E3) E3)
    (hf : ∀ n : ℤ, f.coeff n = if n = 0 then Finsupp.single (OrientedLinkClass.mk b hb) 1 else 0)
    (he : ∀ n : ℤ, e.coeff n = if n = 0 then Finsupp.single (emptyLink 𝓘(ℝ, E3) E3) 1 else 0) :
    ∃! r : LaurentSeries (FramingRing E3),
      CompletedSkein.mk (euclidean 3) f = r • CompletedSkein.mk (euclidean 3) e := by
  obtain rfl : .link (.mk b hb) = f :=
    SeriesSpace.ext fun n => (SeriesSpace.coeff_link _ n).trans (hf n).symm
  obtain rfl : .link (emptyLink 𝓘(ℝ, E3) E3) = e :=
    SeriesSpace.ext fun n => (SeriesSpace.coeff_link _ n).trans (he n).symm
  exact existsUnique_smul_mk_empty hb

/-- **Linking is seen.** The flat circle `O` and a circle `L` which stands in it form a Hopf link,
and `z (L ⊔ O)` is not `(a - a⁻¹) L`. -/
theorem mk_linkedRings_ne_zero (f : SeriesSpace 𝓘(ℝ, E3) E3)
    (hf : ∀ n : ℤ, f.coeff n =
      (if n = 1 then Finsupp.single (OrientedLinkClass.mk _ isBandFamily_linkedRings) 1 else 0) -
      if n = 0 then Finsupp.single (OrientedLinkClass.mk _ isBandFamily_standingRing)
        (a 0 1 - a 0 (-1)) else 0) :
    CompletedSkein.mk (euclidean 3) f ≠ 0 := by
  obtain ⟨g, hg, hk⟩ := FurtherNotions.SkeinCountTests.exists_genusSub_dvd (o := euclidean 3)
    contMDiff_id Function.injective_id (Manifold.Orientation.Preserves.id _)
  obtain ⟨k, h⟩ := isBandFamily_standingRing.exists_int_totalLinkingIntegral
  refine FurtherNotions.SkeinCountTests.mk_ne_zero_of_neg hg ?_ _ hf
  rw [hk _ _ isBandFamily_linkedRings (k - 2) ?_, hk _ _ isBandFamily_standingRing k h]
  · rw [zpow_sub, show FurtherNotions.SkeinCountTests.gaussianI ^ (2 : ℤ) = -1 from
      Units.ext (by ext <;> simp [FurtherNotions.SkeinCountTests.gaussianI, zpow_ofNat, sq]),
      inv_neg_one, mul_neg_one]
  · refine totalLinkingIntegral_linkedRings.trans ?_
    rw [h]
    push_cast
    ring

/-- A series with one framing relation in each degree, on unlinks of growing size, is zero. -/
theorem mk_infinite_sum_of_twists (f : SeriesSpace 𝓘(ℝ, E3) E3)
    (hf : ∀ n : ℤ, f.coeff n = if 0 ≤ n then
      Finsupp.single (OrientedLinkClass.mk
          (Function.update (flatBands (n.toNat + 1)) 0 (turnedBand (0 : Fin (n.toNat + 1))))
          (isBandFamily_update_flatBands (n.toNat + 1) 0)) 1 -
        Finsupp.single (OrientedLinkClass.mk (flatBands (n.toNat + 1))
          (isBandFamily_flatBands (n.toNat + 1))) (a 0 1)
      else 0) :
    CompletedSkein.mk (euclidean 3) f = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 fun N => ⟨∑ d ∈ Finset.range N.toNat,
    (HahnSeries.single (d : ℤ) 1 : LaurentSeries (FramingRing E3)) • _, Submodule.sum_mem _
      fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span (twist_mem_relators (d + 1) 0)),
    fun n hn => ?_⟩
  rw [hf n]
  refine (map_sum (SeriesSpace.coeffHom n) _ _).trans ?_
  simp only [show ∀ g : SeriesSpace 𝓘(ℝ, E3) E3, SeriesSpace.coeffHom n g = g.coeff n from
    fun _ => rfl, SeriesSpace.coeff_single_smul, one_smul, coeff_twist]
  by_cases h0 : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [Finset.sum_eq_single m]
    · simp
    · intro d _ hd
      exact if_neg (by omega)
    · intro hm
      rw [Finset.mem_range] at hm
      omega
  · rw [if_neg h0]
    exact Finset.sum_eq_zero fun d _ => if_neg (by omega)

end Space

section SolidTorus

/-- The model of the solid torus. -/
abbrev IT : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)
    (ModelProd (EuclideanSpace ℝ (Fin 1)) ℂ) :=
  (𝓡 1).prod 𝓘(ℝ, ℂ)

variable (o : Manifold.Orientation IT (Circle × ℂ))

/-- A link of the solid torus, in any degree, lies in the part of its winding number and in no
other. -/
theorem mk_single_mem_windingPart_iff {n : ℕ} {b : Fin n → ℝ × ℝ → Circle × ℂ}
    (hb : IsBandFamily IT b) {g : Fin n → ℝ → ℝ}
    (hg : ∀ i, Continuous (g i) ∧ ∀ θ, Circle.exp (g i θ) = (b i (θ, 0)).1) {j : ℤ}
    (hj : ∑ i, (g i 1 - g i 0) = 2 * Real.pi * j) (m k : ℤ) :
    CompletedSkein.mk o (single m (OrientedLinkClass.mk b hb)) ∈ CompletedSkein.windingPart o k ↔
      k = j := by
  refine mk_mem_windingPart_iff o (fun n' c hc => ?_) (fun _ => rfl) k
  rw [SeriesSpace.coeff_link] at hc
  split_ifs at hc
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hc)]
    exact ⟨n, b, hb, g, rfl, hg, hj⟩
  · exact absurd hc (Finset.notMem_empty _)

/-- Parallel copies of the core wind as often as there are of them, in their direction. -/
theorem mk_coreBands_mem_windingPart_iff {e : ℤ} (he : |(e : ℝ)| = 1) (n : ℕ) (m k : ℤ) :
    CompletedSkein.mk o (single m (OrientedLinkClass.mk _ (isBandFamily_coreBands he n))) ∈
      CompletedSkein.windingPart o k ↔ k = e * n := by
  refine mk_single_mem_windingPart_iff o _ (g := fun _ θ => e * (2 * Real.pi * θ))
    (fun i => ⟨by fun_prop, fun θ => rfl⟩) ?_ m k
  simp only [mul_one, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- The absolute value of the direction of the core. -/
theorem abs_forward : |((1 : ℤ) : ℝ)| = 1 := by norm_num

/-- The absolute value of the reversed direction. -/
theorem abs_backward : |((-1 : ℤ) : ℝ)| = 1 := by norm_num

/-- The core winds once, and neither backwards nor zero times. -/
theorem core_mem_windingPart :
    CompletedSkein.mk o (single 0 (.mk _ (isBandFamily_coreBands abs_forward 1))) ∈
        CompletedSkein.windingPart o 1 ∧
      CompletedSkein.mk o (single 0 (.mk _ (isBandFamily_coreBands abs_forward 1))) ∉
        CompletedSkein.windingPart o 0 ∧
      CompletedSkein.mk o (single 0 (.mk _ (isBandFamily_coreBands abs_forward 1))) ∉
        CompletedSkein.windingPart o (-1) := by
  simp only [mk_coreBands_mem_windingPart_iff o abs_forward]
  norm_num

/-- The core run backwards winds minus once. -/
theorem reversed_core_mem_windingPart :
    CompletedSkein.mk o (single 2 (.mk _ (isBandFamily_coreBands abs_backward 1))) ∈
      CompletedSkein.windingPart o (-1) := by
  rw [mk_coreBands_mem_windingPart_iff o abs_backward]
  norm_num

/-- Two parallel cores wind twice, not once: the turns of the components are added. -/
theorem parallels_mem_windingPart :
    CompletedSkein.mk o (single 0 (.mk _ (isBandFamily_coreBands abs_forward 2))) ∈
        CompletedSkein.windingPart o 2 ∧
      CompletedSkein.mk o (single 0 (.mk _ (isBandFamily_coreBands abs_forward 2))) ∉
        CompletedSkein.windingPart o 1 := by
  simp only [mk_coreBands_mem_windingPart_iff o abs_forward]
  norm_num

/-- The empty link winds zero times only. -/
theorem emptyLink_mem_windingPart_iff (m k : ℤ) :
    CompletedSkein.mk o (single m (emptyLink IT (Circle × ℂ))) ∈ CompletedSkein.windingPart o k ↔
      k = 0 :=
  mk_single_mem_windingPart_iff o _ (g := Fin.elim0) (fun i => i.elim0) (by simp) m k

/-- **The sum of the parts is direct.** -/
theorem windingPart_independent : iSupIndep (CompletedSkein.windingPart o) :=
  iSupIndep_windingPart o

/-- The part of the framed skein which the links of winding number `k` span. -/
abbrev linksOfWinding (p : Circle × ℂ) (k : ℤ) :
    Submodule (LaurentSeries (FramingRing (Circle × ℂ))) (LaurentSkein o p) :=
  FramedSkein.degreePiece o Prod.fst _ _ _ k

/-- The part of winding number `k` is the completion of the part of the framed skein which the links
of that winding number span: this part maps into it, and each of its elements is the image of such a
combination of links up to a series of high degree. -/
theorem exists_windingMap (p : Circle × ℂ) :
    ∃ Φ : LaurentSkein o p →ₗ[LaurentSeries (FramingRing (Circle × ℂ))] CompletedSkein o,
      (∀ (k : ℕ) (b : Fin k → ℝ × ℝ → Circle × ℂ) (hb : IsBandFamily IT b),
        Φ (.mk o p b hb) = CompletedSkein.mk o (single 0 (.mk b hb))) ∧
      ∀ k, (∀ y ∈ linksOfWinding o p k, Φ y ∈ CompletedSkein.windingPart o k) ∧
        ∀ x ∈ CompletedSkein.windingPart o k, ∀ N : ℤ,
          ∃ y ∈ linksOfWinding o p k, ∃ g : SeriesSpace IT (Circle × ℂ),
            (∀ n < N, g.coeff n = 0) ∧ x = Φ y + CompletedSkein.mk o g := by
  have hδ : HahnSeries.single 1 1 *
      (HahnSeries.single (-1) (a p 1) - HahnSeries.single (-1) (a p (-1))) =
      framingPower p 1 - framingPower p (-1) := by
    simp [mul_sub, framingPower, a]
  obtain ⟨Φ, hΦ, h⟩ := SkeinsOnBranes.exists_windingMap (o := o) hδ
  exact ⟨Φ, fun k b hb => (hΦ k b hb).trans (congrArg (CompletedSkein.mk o)
    (SeriesSpace.ext fun n => SeriesSpace.coeff_link _ n)), h⟩

/-- **The completed skein of `SkeinCount`.**  The solid torus lies over the planar annulus.  Its
completed skein maps to the one which `SkeinCount` gives this annulus: each link, with a coefficient
`z^m a^k`, goes to the same link with the same coefficient, and the part of each winding number goes
into the part of this winding number. -/
theorem exists_map_annulus :
    ∃ (j : Circle × ℂ → E3) (Ψ : CompletedSkein o →+ SkeinCount.CompletedSkein Annulus.region),
      (ContMDiff IT (𝓡 3) ∞ j ∧ Function.Injective j ∧ o.Preserves (euclidean 3) j) ∧
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → Circle × ℂ) (hb : IsBandFamily IT b),
        ∃ L : ClosedLink Annulus.region,
          L.1 = ⟨0, n, fun i => i.elim0, fun i => (fun s => j (b i (s, 0)),
            fun s => fderiv ℝ (fun x => j (b i x)) (s, 0) (0, 1))⟩ ∧
          ∀ (m k : ℤ) (p : Circle × ℂ) (f : SeriesSpace IT (Circle × ℂ)),
            (∀ l, f.coeff l = if l = m then Finsupp.single (.mk b hb) (a p k) else 0) →
              Ψ (CompletedSkein.mk o f) = SkeinCount.CompletedSkein.of
                ((HahnSeries.single m (LaurentPolynomial.T k) : SkeinCount.Scalars) •
                  SkeinCount.linkClass L)) ∧
      ∀ k, ∀ x ∈ CompletedSkein.windingPart o k, Ψ x ∈ SkeinCount.windingPart k := by
  obtain ⟨j, hj, hs⟩ := exists_isPlacement_annulus o
  obtain ⟨Ψ, hΨ, hw⟩ := exists_annulusMap hj hs
  refine ⟨j, Ψ, ⟨hj.smooth, hj.injective, hj.preserves⟩, fun n b hb => ⟨⟨_,
    ((hj.isBandsIn hb).isCurvesIn_level SkeinStructure.BandBridge.abs_zero_le_one).isSurfaceTangle⟩,
    rfl, fun m k p f hf => ?_⟩, hw⟩
  have h : f = SeriesSpace.monomial m (.single p k) (.mk b hb) := SeriesSpace.ext fun l => by
    rw [SeriesSpace.monomial_eq_term, SeriesSpace.coeff_term, hf]
    rfl
  rw [h, hΨ, planeScalar, Finsupp.sum_single_index rfl]
  rfl

end SolidTorus

end

end SkeinsOnBranes.SeriesTest
