/-
Tests for cables and the cobordisms between them.
-/
import Canon.Kirby.TwoHandlebody.Sanity
import Canon.Lasagna.Cable
import Canon.Lasagna.CabledKhR
import Canon.Lemmas.Checks.CoreFillingDegree
import Canon.Lemmas.Export.CGP.SphereGluing.TubeIsotopy
import Canon.Lemmas.Lasagna.CableBraid.Model.Transfer
import Canon.Lemmas.Lasagna.CabledHomology.AnnulusEuler
import Canon.Lemmas.Lasagna.DottedAnnulus
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.FlatDisc
import Canon.Lemmas.Lasagna.GreatCircleCore
import Canon.Lemmas.Kirby.PushOffLinking
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Lasagna.HandleBall
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.FurtherNotions.SplitCableBraid
import Canon.Lemmas.StatementNotions.Lasagna.BraidClasses
import Canon.Models.FurtherNotions.BoundaryCylinder
import Canon.Models.FurtherNotions.TurnedCylinder
import Canon.Models.StatementNotions.Shapes.DottedAnnuli
import Canon.Models.StraightBraid

/-!
# Tests for cables

* The cable without copies is the empty link; a cable with a copy is not.
* The points of a cable are parallels off the core, inside the solid tori and all different; one
  copy directed like the component runs forwards, one directed against it backwards, and
  exchanging the two numbers changes the cable.
* The framing is the image of the vector `I`, and adding a pair keeps the old strands.
* The cables depend on the framed link alone: tubes with the same framing numbers have isotopic
  cables, and one copy of every component is a link isotopic to the given one.
* The round unknot is the great circle framed by `e₂`, the boundary of the flat disc.
* Handle maps are those of 2-handlebodies, and they see the orientation: the standard maps of
  `S² × D²` are handle maps of the great circle for one orientation only.
* Two copies in a cable have linking number the framing if directed alike and minus it if not;
  the framing of a copy of the untwisted great circle is a constant vector of `ℝ⁴`.
* Braids avoid collisions; every permutation has a braid and every braid a cobordism, whose surface
  with orientation and framing it determines and which determines it, so a full twist and the
  trivial braid have different cobordisms.
* In the cobordism the radius is the time of the braid: the positive half twist turns anticlockwise
  from the inner sphere to the outer one.
* Up to homotopy the braids of the parallels of a component are the elements of the braid group on
  as many strands that keep the directions, with its product; the permutation is the same for
  homotopic braids, and that of a product is the product.
* The braids whose strands of opposite directions keep to different halves of the disc are, up to
  homotopy, the elements of `Br_p × Br_n` for `p` copies of one direction and `n` of the other; a
  full twist of two opposite strands is a braid but none of these.
* Every cable has dotted annuli along all components; the ends of one are the new pair with opposite
  directions, its dot is off the old strands, it stays off the lower half disc, and a diagram
  with a smaller inner ball is none.
* Its ball is the place of the dots: a label of it is multiplied to a new strand of the undotted
  annulus, and the label of the flat disc is no dot.  With the dots the annulus keeps the bidegree
  of the cabled homology.
* Handle maps glue the handles along the tube, exist for every framed link, must be smooth and
  see the framing.
* Parallel cores are disjoint discs, one for every strand, so their degree is the shift of the
  2-handle formula; any two fillings by cores are isotopic, balls of any radii too; the cable
  without copies and the one-copy cable of the great circle in `S² × D²` have such fillings, and a
  filling with its ball off the centre is none.
* Relative to a link in the boundary of the handlebody the fillings by cores are those of the cable
  with the cylinder over the link added: it joins the input link to the link in the boundary.
  They exist for every framed link off the attaching region, and in the 4-ball for the unknot, where
  a framing that turns around along the cylinder gives none.
-/

noncomputable section

namespace Lasagna

open scoped Manifold ContDiff
open Metric StatementNotions

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ))

/-- A strand lies inside the open solid torus and off the core. -/
theorem norm_strand_point :
    ∀ {n : ℕ} (l : (Fin n → ℕ) × (Fin n → ℕ)) (a : Strand l), 0 < ‖a.point‖ ∧ ‖a.point‖ < 1 := by
  have key : ∀ j : ℕ, 0 < ‖(copyRadius j : ℂ)‖ ∧ ‖(copyRadius j : ℂ)‖ < 1 := fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Strand.copyRadius_pos j)]
    exact ⟨Strand.copyRadius_pos j, (div_lt_one (by positivity)).2 (by linarith)⟩
  rintro n l ⟨i, j | j⟩ <;> simp only [Strand.point, Sum.elim_inl, Sum.elim_inr, norm_neg] <;>
    exact key j

/-- The number of strands. -/
theorem card_strand : ∀ {n : ℕ} (l : (Fin n → ℕ) × (Fin n → ℕ)),
    Fintype.card (Strand l) = ∑ i, (l.1 i + l.2 i) := fun l => by
  simp [Fintype.card_sigma]

/-- The points of a cable. -/
theorem carrier_cable :
    (cable T k).carrier = {x | ∃ (a : Strand k) (t : ℝ), x = T a.1 (t, a.point)} := by
  ext x
  constructor
  · rintro ⟨v, ⟨a, t, c, -, rfl⟩, rfl⟩
    exact ⟨a, a.direction * t, rfl⟩
  · rintro ⟨a, t, rfl⟩
    refine ⟨⟨strandCurve T a (a.direction * t), (1 : ℝ) •
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T a) (a.direction * t) (1 : ℝ)⟩,
      ⟨a, _, 1, one_pos, rfl⟩, ?_⟩
    rcases a.direction_eq with h | h <;> simp [strandCurve, h]

/-- The cable misses the core link. -/
theorem carrier_cable_disjoint : ∀ i t, L i t ∉ (cable T k).carrier := fun i t h => by
  rw [carrier_cable] at h
  obtain ⟨a, s, hs⟩ := h
  rw [← T.core i t] at hs
  exact (norm_strand_point k a).1.ne' (by simp [(T.injective hs).2.1.symm])

/-- **Non-example.**  The cable without copies is the empty link. -/
theorem cable_zero :
    (cable T (0, 0)).tangents = ∅ ∧ (cable T (0, 0)).framing = ∅ := by
  have : IsEmpty (Strand ((0, 0) : (Fin m → ℕ) × (Fin m → ℕ))) :=
    ⟨fun a => a.2.elim (fun j : Fin 0 => j.elim0) fun j : Fin 0 => j.elim0⟩
  exact ⟨Set.eq_empty_iff_forall_notMem.2 fun _ h => isEmptyElim h.choose,
    Set.eq_empty_iff_forall_notMem.2 fun _ h => isEmptyElim h.choose⟩

/-- A cable with a copy has points. -/
theorem carrier_cable_nonempty (a : Strand k) : (cable T k).carrier.Nonempty :=
  ⟨T a.1 (0, a.point), by rw [carrier_cable]; exact ⟨a, 0, rfl⟩⟩

/-- **Example.**  Every parallel at the disc coordinate of the first copy is in the cable of one
copy directed like the component, and runs forwards there. -/
theorem parallel_forward (i : Fin m) (t : ℝ) :
    (⟨T i (t, ((1 / 2 : ℝ) : ℂ)), mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i)
        (t, ((1 / 2 : ℝ) : ℂ)) ((1 : ℝ), (0 : ℂ))⟩ : TangentBundle (𝓡 3) _) ∈
      (cable T (Pi.single i 1, 0)).tangents := by
  let a : Strand ((Pi.single i 1, 0) : (Fin m → ℕ) × (Fin m → ℕ)) :=
    ⟨i, .inl ⟨0, by simp⟩⟩
  refine ⟨a, t, 1, one_pos, ?_⟩
  have hp : a.point = ((1 / 2 : ℝ) : ℂ) := by simp [a, Strand.point, copyRadius]
  have hc : strandCurve T a = fun s => T i ((1 : ℝ) * s, ((1 / 2 : ℝ) : ℂ)) := by
    funext s
    simp only [strandCurve, hp]
    simp [a, Strand.direction]
  rw [hc, one_smul, T.mfderiv_parallel_apply _ i 1 t, one_mul]
  exact Bundle.TotalSpace.ext (by simp) HEq.rfl

/-- **Example.**  The copy directed against the component runs backwards. -/
theorem parallel_backward (i : Fin m) (t : ℝ) :
    (⟨T i (t, ((-(1 / 2) : ℝ) : ℂ)), mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i)
        (t, ((-(1 / 2) : ℝ) : ℂ)) ((-1 : ℝ), (0 : ℂ))⟩ : TangentBundle (𝓡 3) _) ∈
      (cable T (0, Pi.single i 1)).tangents := by
  let a : Strand ((0, Pi.single i 1) : (Fin m → ℕ) × (Fin m → ℕ)) :=
    ⟨i, .inr ⟨0, by simp⟩⟩
  refine ⟨a, -t, 1, one_pos, ?_⟩
  have hp : a.point = ((-(1 / 2) : ℝ) : ℂ) := by simp [a, Strand.point, copyRadius]
  have hc : strandCurve T a = fun s => T i ((-1 : ℝ) * s, ((-(1 / 2) : ℝ) : ℂ)) := by
    funext s
    simp only [strandCurve, hp]
    simp [a, Strand.direction]
  rw [hc, one_smul, T.mfderiv_parallel_apply _ i (-1) (-t), neg_mul_neg, one_mul]
  exact Bundle.TotalSpace.ext (by simp) HEq.rfl

/-- The two one-copy cables differ. -/
theorem cable_single_ne (i : Fin m) :
    cable T (Pi.single i 1, 0) ≠ cable T (0, Pi.single i 1) := fun h => by
  have h1 : T i (0, ((1 / 2 : ℝ) : ℂ)) ∈ (cable T (Pi.single i 1, 0)).carrier :=
    ⟨_, parallel_forward T i 0, rfl⟩
  rw [h, carrier_cable] at h1
  obtain ⟨⟨j, x | x⟩, t, ht⟩ := h1
  · exact (show Fin 0 from x).elim0
  · obtain ⟨-, hw, -⟩ := T.injective ht
    have := congrArg Complex.re hw
    simp [Strand.point] at this
    linarith [Strand.copyRadius_pos (x : ℕ)]

/-- The framing at a point of a strand is the image of `I`. -/
theorem framing_cable (a : Strand k) (t : ℝ) :
    T.parallelField a.point Complex.I a.1 t ∈ (cable T k).framing :=
  ⟨a, t, rfl⟩

/-- The old strands stay when a pair is added. -/
theorem carrier_cable_subset_addPair (i : Fin m) :
    (cable T k).carrier ⊆ (cable T (addPair k i)).carrier := by
  rw [carrier_cable, carrier_cable]
  rintro x ⟨⟨j, b⟩, t, rfl⟩
  refine ⟨⟨j, b.map (Fin.castLE (by simp [addPair])) (Fin.castLE (by simp [addPair]))⟩, t, ?_⟩
  cases b <;> rfl

/-- The round unknot is the great circle, framed by `e₂` in `ℝ⁴`. -/
theorem roundUnknot_eq :
    roundUnknot.carrier = Knot.SphereTube.greatCircle.carrier ∧
      ∀ v ∈ roundUnknot.framing,
        (tangentMap (𝓡 3) (𝓡 4)
          (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : EuclideanSpace ℝ (Fin 4))) v).2 =
          EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by
  refine ⟨?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨v, ⟨t, c, -, rfl⟩, rfl⟩
      exact Set.mem_iUnion.2 ⟨0, t, rfl⟩
    · intro hx
      obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨⟨_, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle 0) t (1 : ℝ)⟩,
        ⟨t, 1, one_pos, rfl⟩, rfl⟩
  · rintro v ⟨t, rfl⟩
    rw [FlatDisc.tangentMap_coe_coreField t]
    rfl

/-- Its points lie in the plane `x₂ = x₃ = 0`, on the boundary of the flat disc. -/
theorem roundUnknot_subset_flatDisc :
    ∀ x ∈ roundUnknot.carrier, (x : EuclideanSpace ℝ (Fin 4)) ∈ flatDisc ∧
      ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := fun x hx => by
  rw [roundUnknot_eq.1] at hx
  obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hn : ‖(Knot.SphereTube.greatCircle 0 t : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (Knot.SphereTube.greatCircle 0 t).2
  refine ⟨⟨hn.le, ?_, ?_⟩, hn⟩ <;>
    simp [FlatDisc.coe_greatCircle_eq_plane, FlatDisc.plane_apply]

/-- The round unknot is not empty, and `1` is one of its points. -/
theorem roundUnknot_nonempty : roundUnknot.carrier.Nonempty := by
  rw [roundUnknot_eq.1]
  exact ⟨Knot.SphereTube.greatCircle 0 0, Set.mem_iUnion.2 ⟨0, 0, rfl⟩⟩

section handleMaps

/-- Handle maps exhibit 2-handlebodies. -/
theorem isTwoHandlebody_iff_exists_isHandleMaps {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type}
    [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [IsManifold I 1 W]
    (o : Manifold.Orientation I W) {n : ℕ}
    (M : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Kirby.IsTwoHandlebody M W o ↔
      ∃ T : Knot.Tube M.toLink, (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = M.framing i) ∧
        ∃ g η, IsHandleMaps o T g η :=
  ⟨fun ⟨_, T, hT, φ, g, η, h⟩ => ⟨T, hT, g, η, φ, h⟩,
    fun ⟨T, hT, g, η, φ, h⟩ => ⟨inferInstance, T, hT, φ, g, η, h⟩⟩

end handleMaps

/-- The permutation of strands keeps the component and the direction. -/
theorem onStrands_preserves : ∀ {n : ℕ} {l : (Fin n → ℕ) × (Fin n → ℕ)} (σ : CablePerm l)
    (a : Strand l), (σ.onStrands a).1 = a.1 ∧ (σ.onStrands a).direction = a.direction := by
  rintro n l σ ⟨i, j | j⟩ <;> exact ⟨rfl, rfl⟩

/-- A braid cobordism starts at the cable and ends at its images: its surface contains the cable
scaled to radius `1/2`, and on the unit sphere the strand permuted by the braid. -/
theorem isBraid_contains (b : CableBraid k)
    (E : Diagram (fun _ : Unit => cable T k) (cable T k)) (h : E.IsBraid T b) (a : Strand k)
    (t : ℝ) :
    (1 / 2 : ℝ) • (T a.1 (t, a.point) : EuclideanSpace ℝ (Fin 4)) ∈ E.surface.carrier ∧
      (T a.1 (t, (b.perm.onStrands a).point) : EuclideanSpace ℝ (Fin 4)) ∈ E.surface.carrier := by
  obtain ⟨-, hcar, -⟩ := h
  rw [hcar]
  refine ⟨⟨a, t, 1 / 2, ⟨le_rfl, by norm_num⟩, by rw [(b.isBraidPath.2.1 a).1]⟩,
    ⟨a, t, 1, ⟨by norm_num, le_rfl⟩, by rw [(b.isBraidPath.2.1 a).2, one_smul]⟩⟩

/-- The annulus ends in the new pair: at its two ends the arc is at the new coordinates, on the
outer sphere. -/
theorem bornArc_bornRadius_ends : ∀ {n : ℕ} (l : (Fin n → ℕ) × (Fin n → ℕ)) (i : Fin n),
    bornArc l i 0 = copyRadius (l.1 i) ∧ bornArc l i 1 = -(copyRadius (l.2 i) : ℂ) ∧
      bornRadius 0 = 1 ∧ bornRadius 1 = 1 ∧ bornRadius (1 / 2) = 3 / 4 := by
  intro n l i
  refine ⟨by simp [bornArc], ?_, by simp [bornRadius], by simp [bornRadius], ?_⟩
  · simp [bornArc, Complex.exp_pi_mul_I]
  · rw [bornRadius, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num

/-- Inside, the arc runs in the upper half plane, so it meets no old strand. -/
theorem bornArc_im_pos : ∀ {n : ℕ} (l : (Fin n → ℕ) × (Fin n → ℕ)) (i : Fin n),
    ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < (bornArc l i s).im := by
  intro n l i s hs
  have h : (bornArc l i s).im =
      ((1 - s) * copyRadius (l.1 i) + s * copyRadius (l.2 i)) * Real.sin (Real.pi * s) := by
    rw [bornArc, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [h]
  have h1 := Strand.copyRadius_pos (l.1 i)
  have h2 := Strand.copyRadius_pos (l.2 i)
  have h3 : 0 < 1 - s := by linarith [hs.2]
  exact mul_pos (by nlinarith [hs.1]) (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hs.1) (by nlinarith [Real.pi_pos, hs.2]))

/-- **Example.**  Two copies directed like a knot and one directed against it are the parallels at
the disc coordinates `1/2`, `2/3` and `-1/2`. -/
theorem carrier_cable_two_one
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube L) :
    (cable T (fun _ => 2, fun _ => 1)).carrier =
      {x | ∃ t : ℝ, x = T 0 (t, 1 / 2) ∨ x = T 0 (t, 2 / 3) ∨ x = T 0 (t, -(1 / 2))} := by
  rw [carrier_cable]
  ext x
  constructor
  · rintro ⟨⟨i, j⟩, t, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨t, ?_⟩
    match j with
    | .inl ⟨0, _⟩ => exact Or.inl (by norm_num [Strand.point, copyRadius])
    | .inl ⟨1, _⟩ => exact Or.inr (Or.inl (by norm_num [Strand.point, copyRadius]))
    | .inr ⟨0, _⟩ => exact Or.inr (Or.inr (by norm_num [Strand.point, copyRadius]))
  · rintro ⟨t, rfl | rfl | rfl⟩
    · exact ⟨⟨0, .inl ⟨0, two_pos⟩⟩, t, by norm_num [Strand.point, copyRadius]⟩
    · exact ⟨⟨0, .inl ⟨1, one_lt_two⟩⟩, t, by norm_num [Strand.point, copyRadius]⟩
    · exact ⟨⟨0, .inr ⟨0, one_pos⟩⟩, t, by norm_num [Strand.point, copyRadius]⟩

/-- The flat disc is the disc that the round unknot bounds: its points are the multiples `r • u` of
the points `u` of the unknot with `0 ≤ r ≤ 1`. -/
theorem mem_flatDisc_iff (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ flatDisc ↔ ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ u ∈ roundUnknot.carrier,
      x = r • (u : EuclideanSpace ℝ (Fin 4)) := by
  constructor
  · rintro ⟨hn, h2, h3⟩
    let z : ℂ := ⟨x 0, x 1⟩
    have hz : ‖z‖ = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
      simp [Fin.sum_univ_four, h2, h3, z]
    refine ⟨‖x‖, ⟨norm_nonneg x, hn⟩, Knot.SphereTube.greatCircle 0 z.arg, ?_, ?_⟩
    · rw [roundUnknot_eq.1]
      exact Set.mem_iUnion.2 ⟨0, _, rfl⟩
    · rw [FlatDisc.coe_greatCircle_eq_plane, FlatDisc.plane_apply, ← hz]
      have e := Complex.norm_mul_cos_arg z
      have e' := Complex.norm_mul_sin_arg z
      ext j
      fin_cases j <;> simp [h2, h3, e, e', z]
  · rintro ⟨r, hr, u, hu, rfl⟩
    obtain ⟨⟨-, h2, h3⟩, hn⟩ := roundUnknot_subset_flatDisc u hu
    refine ⟨?_, by simp [h2], by simp [h3]⟩
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr.1]
    exact hr.2

/-- The surface of a braid cobordism stays in the shell between the spheres of radii `1/2` and
`1`. -/
theorem norm_of_isBraid (b : CableBraid k)
    (E : Diagram (fun _ : Unit => cable T k) (cable T k)) (h : E.IsBraid T b) :
    ∀ x ∈ E.surface.carrier, 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 := by
  intro x hx
  rw [h.2.1] at hx
  obtain ⟨a, t, ρ, hρ, rfl⟩ := hx
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (le_trans (by norm_num) hρ.1)]
  exact hρ

/-- A cobordism with a dotted annulus keeps the old strands: off the open dot ball their
cylinders are in the surface, and its inner ball is the closed ball of radius `1/2`. -/
theorem isDottedAnnulus_strandCylinders (i : Fin m)
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i))) (h : E.IsDottedAnnulus T i) :
    strandCylinders T (fun (a : Strand k) _ => a.point) \ (E.ball none).toFun '' Metric.ball 0 1 ⊆
      E.surface.carrier ∧
      (E.ball (some ())).image = closedBall 0 (1 / 2) := by
  obtain ⟨hb, -, -, hcar, -⟩ := h
  refine ⟨fun x hx => hcar ▸ ⟨Or.inl hx.1, hx.2⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [hb q hq, mem_closedBall_zero_iff, norm_smul]
    have := mem_closedBall_zero_iff.1 hq
    norm_num
    linarith
  · intro hx
    refine ⟨(2 : ℝ) • x, mem_closedBall_zero_iff.2 ?_, ?_⟩
    · have := mem_closedBall_zero_iff.1 hx
      rw [norm_smul]
      norm_num
      linarith
    · rw [hb _ (mem_closedBall_zero_iff.2 ?_), smul_smul]
      · norm_num
      · have := mem_closedBall_zero_iff.1 hx
        rw [norm_smul]
        norm_num
        linarith

/-- In a filling by cores the surface of a strand reaches the rim of the handle at the coordinate
of the strand. -/
theorem isCoreFilling_rim {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} {W : Type} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}
    (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin m → ℂ × ℂ → W)
    (F : Filling o (OrientedFramedLink.empty I W) fun _ : Fin 1 => cable T k)
    (h : IsCoreFilling g η T F) (a : Strand k) (t : ℝ) :
    g (T a.1 (t, a.point) : EuclideanSpace ℝ (Fin 4)) ∈ F.surface.carrier ∧
      η a.1 (1, a.point) ∈ F.surface.carrier := by
  obtain ⟨-, r, hr, -, z, ⟨-, -, -, hz, -⟩, hcar⟩ := isCoreFilling_iff_of_empty.1 h
  rw [hcar]
  refine ⟨Or.inl ⟨a, t, 1, ⟨hr.2.le, le_rfl⟩, by rw [one_smul]⟩, Or.inr ⟨a, 1, ?_, ?_⟩⟩
  · simp
  · rw [hz a 1 (by simp)]

/-- Constant paths are a braid with trivial permutation. -/
theorem isBraidPath_const : ∀ {n : ℕ} (l : (Fin n → ℕ) × (Fin n → ℕ)),
    IsBraidPath (1 : CablePerm l) (fun a _ => a.point) := by
  intro n l
  refine ⟨fun a => contDiff_const, fun a => ⟨rfl, ?_⟩, fun a _ _ => (norm_strand_point l a).2,
    fun a b _ _ h e => Strand.point_injective h e⟩
  obtain ⟨i, j | j⟩ := a <;> rfl

/-- The round unknot runs anticlockwise in the plane of `x₀` and `x₁`. -/
theorem roundUnknot_anticlockwise : ∀ v ∈ roundUnknot.tangents,
    0 < (v.proj : EuclideanSpace ℝ (Fin 4)) 0 *
        (show EuclideanSpace ℝ (Fin 4) from (tangentMap (𝓡 3) (𝓡 4)
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) v).2) 1 -
      (v.proj : EuclideanSpace ℝ (Fin 4)) 1 *
        (show EuclideanSpace ℝ (Fin 4) from (tangentMap (𝓡 3) (𝓡 4)
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) v).2) 0 := by
  rintro v ⟨t, c, hc, rfl⟩
  have e : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      x = Knot.SphereTube.greatCircle 0 t → (x : EuclideanSpace ℝ (Fin 4)) =
        FlatDisc.plane !₂[Real.cos t, Real.sin t] := fun x hx => by
    rw [hx, FlatDisc.coe_greatCircle_eq_plane]
  have hd : (show EuclideanSpace ℝ (Fin 4) from (tangentMap (𝓡 3) (𝓡 4)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      ⟨Knot.SphereTube.greatCircle 0 t,
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle 0) t (1 : ℝ)⟩).2) =
      FlatDisc.plane (c • !₂[-Real.sin t, Real.cos t]) := FlatDisc.mfderiv_coe_greatCircle t c
  rw [hd, e _ rfl]
  simp [FlatDisc.plane_apply]
  nlinarith [Real.cos_sq_add_sin_sq t]

/-- Two copies directed alike cannot be exchanged by a braid that moves along the real axis: the
two paths would meet. -/
theorem cableBraid_perm_ne_of_real
    (b : CableBraid ((fun _ => 2, fun _ => 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ)))
    (hre : ∀ a ρ, (b.path a ρ).im = 0) : b.perm ≠ fun _ => (Equiv.swap 0 1, 1) := by
  intro hp
  obtain ⟨hc, he, -, hne⟩ := b.isBraidPath
  rw [hp] at he
  let a₀ : Strand ((fun _ => 2, fun _ => 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ)) := ⟨0, .inl ⟨0, two_pos⟩⟩
  let a₁ : Strand ((fun _ => 2, fun _ => 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ)) :=
    ⟨0, .inl ⟨1, one_lt_two⟩⟩
  let f : ℝ → ℝ := fun ρ => (b.path a₀ ρ).re - (b.path a₁ ρ).re
  have hf : Continuous f :=
    (Complex.continuous_re.comp (hc a₀).continuous).sub
      (Complex.continuous_re.comp (hc a₁).continuous)
  have h0 : f (1 / 2) = -(1 / 6) := by
    simp only [f, (he a₀).1, (he a₁).1]
    norm_num [a₀, a₁, Strand.point, copyRadius]
  have h1 : f 1 = 1 / 6 := by
    have e₀ : CablePerm.onStrands
        (k := ((fun _ => 2, fun _ => 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ)))
        (fun _ => (Equiv.swap 0 1, 1)) a₀ = a₁ := rfl
    have e₁ : CablePerm.onStrands
        (k := ((fun _ => 2, fun _ => 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ)))
        (fun _ => (Equiv.swap 0 1, 1)) a₁ = a₀ := rfl
    simp only [f, (he a₀).2, (he a₁).2, e₀, e₁]
    norm_num [a₀, a₁, Strand.point, copyRadius]
  obtain ⟨ρ, hρ, hz⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f (1 / 2)) (f 1) by rw [h0, h1]; norm_num)
  have hab := hne a₀ a₁ ρ hρ rfl (Complex.ext (sub_eq_zero.1 hz) (by rw [hre, hre]))
  simp [a₀, a₁] at hab

/-- Parallel cores of one component are disjoint in their handle. -/
theorem isCoreProfile_disjoint (z : Strand k → ℂ → ℂ) (h : IsCoreProfile k z) :
    ∀ a b : Strand k, a.1 = b.1 → a ≠ b → ∀ w ∈ closedBall (0 : ℂ) 1, z a w ≠ z b w := by
  obtain ⟨δ, ⟨-, -, hsep⟩, -, -, hd⟩ := h
  intro a b hi hab w hw e
  have h1 := hd a w hw
  have h2 := hd b w hw
  rw [e, norm_sub_rev] at h1
  linarith [hsep a b hi hab, norm_sub_le_norm_sub_add_norm_sub a.point (z b w) b.point]

section handleExamples

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [IsManifold I 1 W] {o : Manifold.Orientation I W}

/-- The map of the 0-handle carries the standard orientation to that of the handlebody. -/
theorem isHandleMaps_preservesAt (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin m → ℂ × ℂ → W)
    (h : IsHandleMaps o T g η) :
    (Manifold.Orientation.euclidean 4).PreservesAt o g 0 :=
  let ⟨_, _, _, _, _, h5⟩ := h
  h5 0 (mem_ball_self one_pos)

omit [IsManifold I ∞ W] in
/-- One map carries the standard orientation of `ℝ⁴` to at most one orientation at a point. -/
theorem not_preservesAt_neg {g : EuclideanSpace ℝ (Fin 4) → W} {p : EuclideanSpace ℝ (Fin 4)}
    (h : (Manifold.Orientation.euclidean 4).PreservesAt o g p) :
    ¬ (Manifold.Orientation.euclidean 4).PreservesAt (-o) g p := by
  rintro ⟨B, hB, hb⟩
  obtain ⟨A, hA, ha⟩ := h
  have e : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  subst e
  exact Module.Ray.ne_neg_self _ (ha.symm.trans hb)

/-- **Example.**  The cable without copies has a filling by cores: the shrunk 0-handle alone. -/
theorem exists_isCoreFilling_zero [T2Space W] (g : EuclideanSpace ℝ (Fin 4) → W)
    (η : Fin m → ℂ × ℂ → W)
    (h : IsHandleMaps o T g η) :
    ∃ F : Filling o (OrientedFramedLink.empty I W) (fun _ : Fin 1 => cable T (0, 0)),
      IsCoreFilling g η T F := by
  obtain ⟨b, hb⟩ := exists_ball_smul h (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hempty : IsEmpty (Strand ((0, 0) : (Fin m → ℕ) × (Fin m → ℕ))) :=
    ⟨fun a => a.2.elim (fun j : Fin 0 => j.elim0) fun j : Fin 0 => j.elim0⟩
  have hcar : (cable T (0, 0)).carrier = ∅ := by
    simp [OrientedFramedLink.carrier, (cable_zero T).1]
  refine ⟨{ ball := fun _ => b
            surface := Surface.empty
            disjoint' := fun i j hij => absurd (Subsingleton.elim i j) hij
            inter_image' := fun i => by simp [Surface.empty, hcar]
            crosses' := fun i => ⟨by simp [Surface.empty, hcar],
              fun v hv => by simp [(cable_zero T).1] at hv, by simp [(cable_zero T).2]⟩
            inter_boundary' := by simp [Surface.empty]
            crosses_boundary' := fun v hv => hv.elim
            framing_boundary' := Set.empty_subset _
            boundary_eq' := by simp [Surface.empty, hcar] },
    isCoreFilling_iff_of_empty.2 ⟨h, 1 / 2, ⟨by norm_num, by norm_num⟩, fun p _ => hb p,
      fun a => isEmptyElim a, ⟨1, ⟨one_pos, fun a => isEmptyElim a, fun a => isEmptyElim a⟩,
        fun a => isEmptyElim a, fun a => isEmptyElim a, fun a => isEmptyElim a⟩, ?_⟩⟩
  simp [Surface.empty]

end handleExamples

/-- **Example.**  The standard maps of `S² × D²` are handle maps of the great circle with its
untwisted tube for one orientation and not for the other. -/
theorem isHandleMaps_greatCircle :
    ∃ o : Manifold.Orientation ((𝓡 2).prod (𝓡∂ 2)) Kirby.UnknotZeroTrace.Space,
      IsHandleMaps o (Knot.SphereTube.tube 0) Kirby.UnknotZeroTrace.ballMap
          (fun _ => Kirby.UnknotZeroTrace.handleMap) ∧
        ¬ IsHandleMaps (-o) (Knot.SphereTube.tube 0) Kirby.UnknotZeroTrace.ballMap
          (fun _ => Kirby.UnknotZeroTrace.handleMap) := by
  obtain ⟨o, h, -⟩ := Kirby.isTwoHandlebodyData_greatCircle
  refine ⟨o, ⟨_, h⟩, fun h' => ?_⟩
  exact not_preservesAt_neg (isHandleMaps_preservesAt _ _ _ ⟨_, h⟩)
    (isHandleMaps_preservesAt _ _ _ h')

/-- Handle maps of the great circle carry the standard orientation of the ball to that of
`S² × D²`. -/
theorem isHandleMaps_greatCircle_preservesAt :
    ∀ (o : Manifold.Orientation ((𝓡 2).prod (𝓡∂ 2)) Kirby.UnknotZeroTrace.Space)
      (g : EuclideanSpace ℝ (Fin 4) → Kirby.UnknotZeroTrace.Space)
      (η : Fin 1 → ℂ × ℂ → Kirby.UnknotZeroTrace.Space),
      IsHandleMaps o (Knot.SphereTube.tube 0) g η →
      (Manifold.Orientation.euclidean 4).PreservesAt o g 0 :=
  fun _ g η h => isHandleMaps_preservesAt _ g η h

/-- **Example.**  In `S² × D²`, the 2-handlebody of the great circle with its untwisted tube, the
cable with one copy has a filling by cores, with a surface that is not empty. -/
theorem exists_isCoreFilling_greatCircle :
    ∃ (o : Manifold.Orientation ((𝓡 2).prod (𝓡∂ 2)) Kirby.UnknotZeroTrace.Space)
      (F : Filling o (OrientedFramedLink.empty ((𝓡 2).prod (𝓡∂ 2)) Kirby.UnknotZeroTrace.Space)
        fun _ : Fin 1 => cable (Knot.SphereTube.tube 0) ((fun _ => 1), (fun _ => 0))),
      IsHandleMaps o (Knot.SphereTube.tube 0) Kirby.UnknotZeroTrace.ballMap
          (fun _ => Kirby.UnknotZeroTrace.handleMap) ∧
        IsCoreFilling Kirby.UnknotZeroTrace.ballMap (fun _ => Kirby.UnknotZeroTrace.handleMap)
            (Knot.SphereTube.tube 0) F ∧
          F.surface.carrier.Nonempty := by
  obtain ⟨o, h, -⟩ := isHandleMaps_greatCircle
  obtain ⟨F, hF⟩ := GreatCircleCore.exists_isCoreFilling o h
  exact ⟨o, F, h, hF⟩

/-- **Example.**  There is an annulus born along the great circle with a dot ball on it, from no
copies to one pair. -/
theorem exists_isDottedAnnulus_greatCircle :
    ∃ E : Diagram
        (fun b : Option Unit => b.elim roundUnknot fun _ =>
          cable (Knot.SphereTube.tube 0) ((fun _ : Fin 1 => 0), (fun _ => 0)))
        (cable (Knot.SphereTube.tube 0) (addPair ((fun _ : Fin 1 => 0), (fun _ => 0)) 0)),
      E.IsDottedAnnulus (Knot.SphereTube.tube 0) 0 ∧ E.surface.carrier.Nonempty :=
  DottedAnnulus.exists_isDottedAnnulus

/-- **Example.**  Every cable has a cobordism with a dotted annulus born along any component. -/
theorem exists_isDottedAnnulus_cable (i : Fin m) :
    ∃ E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i)), E.IsDottedAnnulus T i :=
  Diagram.exists_isDottedAnnulus T k i

/-- **Example.**  Every permutation of the copies is that of a braid, and every braid has its
cobordism. -/
theorem exists_isBraid :
    (∀ σ : CablePerm k, ∃ b : CableBraid k, b.perm = σ) ∧
      ∀ b : CableBraid k, ∃ E : Diagram (fun _ : Unit => cable T k) (cable T k), E.IsBraid T b :=
  ⟨exists_cableBraid_perm, exists_diagram_isBraid T⟩

/-- Constant paths are a braid, whose cobordism is the product of the cable with the shell; the
inner ball takes `e₀` to `e₀ / 2`. -/
theorem exists_isBraid_product :
    ∃ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k)),
      b.perm = 1 ∧ (∀ a ρ, b.path a ρ = a.point) ∧ E.IsBraid T b ∧
        (E.ball ()).toFun (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 (1 / 2) := by
  let b : CableBraid k := ⟨1, fun a _ => a.point, isBraidPath_const k⟩
  obtain ⟨E, hE⟩ := exists_diagram_isBraid T b
  refine ⟨b, E, rfl, fun _ _ => rfl, hE, ?_⟩
  rw [hE.1 _ (by simp [PiLp.norm_single])]
  ext j
  fin_cases j <;> simp

/-- **A braid determines its cobordism**: it has one, and the surface, with its orientation and
framing, is the same for any other. -/
theorem exists_isBraid_surface_eq (b : CableBraid k) :
    ∃ E : Diagram (fun _ : Unit => cable T k) (cable T k), E.IsBraid T b ∧
      ∀ E' : Diagram (fun _ : Unit => cable T k) (cable T k), E'.IsBraid T b →
        E'.surface = E.surface := by
  obtain ⟨E, hE⟩ := exists_diagram_isBraid T b
  refine ⟨E, hE, fun E' hE' => Surface.ext (hE'.2.1.trans hE.2.1.symm) ?_
    (hE'.isBraidDiagram.2.2.1.trans hE.isBraidDiagram.2.2.1.symm) (hE'.2.2.trans hE.2.2.symm)⟩
  have h : (E'.ball ()).sphereMap = (E.ball ()).sphereMap := funext fun p =>
    (hE'.1 _ (sphere_subset_closedBall p.2)).trans (hE.1 _ (sphere_subset_closedBall p.2)).symm
  simp only [E'.boundary_eq', E.boundary_eq', h]

/-- The paths of a braid determine its permutation. -/
theorem cableBraid_perm_eq : ∀ {n : ℕ} {l : (Fin n → ℕ) × (Fin n → ℕ)} (b b' : CableBraid l),
    b.path = b'.path → ∀ a : Strand l, b.perm.onStrands a = b'.perm.onStrands a := by
  intro n l b b' h a
  exact Strand.point_injective ((onStrands_preserves _ a).1.trans (onStrands_preserves _ a).1.symm)
    (by rw [← (b.isBraidPath.2.1 a).2, ← (b'.isBraidPath.2.1 a).2, h])

/-- **The strands of a braid stay in the open solid tori** of the tube, where the cable lies. -/
theorem cableBraid_mem_openTube (b : CableBraid k) (a : Strand k) (t : ℝ) :
    ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 1, T a.1 (t, b.path a ρ) ∈ T.openTube := fun ρ hρ =>
  Set.mem_iUnion.2 ⟨a.1, _, ⟨Set.mem_univ _,
    mem_ball_zero_iff.2 (b.isBraidPath.2.2.1 a ρ hρ)⟩, rfl⟩

/-- A diagram is the cobordism of one braid only: it determines the place of every strand at
every time. -/
theorem isBraid_path_eq (b b' : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k))
    (h : E.IsBraid T b) (h' : E.IsBraid T b') (a : Strand k) :
    Set.EqOn (b.path a) (b'.path a) (Set.Icc (1 / 2) 1) := by
  have hmem : ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 1, ∃ c, c.1 = a.1 ∧ b'.path c ρ = b.path a ρ := by
    intro ρ hρ
    have hx : ρ • (T a.1 (0, b.path a ρ) : EuclideanSpace ℝ (Fin 4)) ∈ E.surface.carrier := by
      rw [h.2.1]
      exact ⟨a, 0, ρ, hρ, rfl⟩
    rw [h'.2.1] at hx
    obtain ⟨c, t, ρ', hρ', e⟩ := hx
    have e' := congrArg norm e
    rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
      Real.norm_of_nonneg (by linarith [hρ.1]), Real.norm_of_nonneg (by linarith [hρ'.1])] at e'
    subst e'
    obtain ⟨hi, hp, -⟩ := T.injective (Subtype.ext
      (smul_right_injective (EuclideanSpace ℝ (Fin 4)) (by linarith [hρ.1] : ρ ≠ 0) e))
    exact ⟨c, hi.symm, hp.symm⟩
  let S : Set (Set.Icc (1 / 2 : ℝ) 1) := {ρ | b.path a ρ = b'.path a ρ}
  have hc : ∀ (d : CableBraid k) (c : Strand k),
      Continuous fun ρ : Set.Icc (1 / 2 : ℝ) 1 => d.path c ρ := fun d c =>
    (d.isBraidPath.1 c).continuous.comp continuous_subtype_val
  have hopen : IsOpen S := by
    have e : S = ⋂ c : Strand k, ⋂ (_ : c ≠ a ∧ c.1 = a.1),
        {ρ : Set.Icc (1 / 2 : ℝ) 1 | b'.path c ρ ≠ b.path a ρ} := by
      ext ρ
      simp only [S, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun e c hc' e' => hc'.1 (b'.isBraidPath.2.2.2 c a ρ ρ.2 hc'.2 (e'.trans e)),
        fun hne => ?_⟩
      obtain ⟨c, hi, hp⟩ := hmem ρ ρ.2
      rcases eq_or_ne c a with rfl | hca
      · exact hp.symm
      · exact absurd hp (hne c ⟨hca, hi⟩)
    rw [e]
    exact isOpen_iInter_of_finite fun c => isOpen_iInter_of_finite fun _ =>
      isOpen_ne_fun (hc b' c) (hc b a)
  have hclosed : IsClosed S := isClosed_eq (hc b a) (hc b' a)
  have : PreconnectedSpace (Set.Icc (1 / 2 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hu := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨1 / 2, le_rfl, by norm_num⟩, by
    show b.path a (1 / 2) = b'.path a (1 / 2)
    rw [(b.isBraidPath.2.1 a).1, (b'.isBraidPath.2.1 a).1]⟩
  exact fun ρ hρ => Set.eq_univ_iff_forall.1 hu ⟨ρ, hρ⟩

/-- **A braid is more than its permutation**: the full twist of two copies has the permutation of
the constant braid, both have cobordisms, and no diagram is the cobordism of both. -/
theorem exists_isBraid_ne :
    ∃ b b' : CableBraid ((fun _ => 2, fun _ => 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ)),
      b.perm = b'.perm ∧
      (∃ E : Diagram _ _, E.IsBraid (Knot.SphereTube.tube 0) b) ∧
      (∃ E : Diagram _ _, E.IsBraid (Knot.SphereTube.tube 0) b') ∧
      ∀ E : Diagram _ _, ¬ (E.IsBraid (Knot.SphereTube.tube 0) b ∧
        E.IsBraid (Knot.SphereTube.tube 0) b') := by
  let l : (Fin 1 → ℕ) × (Fin 1 → ℕ) := (fun _ => 2, fun _ => 0)
  let γ : Strand l → ℝ → ℂ := fun a ρ =>
    (7 / 12 : ℂ) + (a.point - 7 / 12) * Complex.exp ((4 * Real.pi * (ρ - 1 / 2) : ℝ) * Complex.I)
  have hd : ∀ a : Strand l, ‖a.point - 7 / 12‖ = 1 / 12 := by
    rintro ⟨i, x | x⟩
    · have hx : (x : ℕ) = 0 ∨ (x : ℕ) = 1 := by
        have := x.2
        dsimp only [l] at this
        omega
      rw [Strand.point, Sum.elim_inl, show (7 / 12 : ℂ) = ((7 / 12 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_sub, Complex.norm_real]
      rcases hx with e | e <;> simp only [copyRadius, e] <;> norm_num
    · exact (show Fin 0 from x).elim0
  have hγ : IsBraidPath (1 : CablePerm l) γ := by
    refine ⟨fun a => ?_, fun a => ⟨by simp [γ], ?_⟩, fun a ρ _ => ?_, fun a c ρ _ hi e => ?_⟩
    · exact contDiff_const.add (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul contDiff_const).cexp)
    · have e1 : Complex.exp ((4 * Real.pi * (1 - 1 / 2) : ℝ) * Complex.I) = 1 := by
        rw [show (4 * Real.pi * (1 - 1 / 2) : ℝ) = 2 * Real.pi by ring]
        push_cast
        exact Complex.exp_two_pi_mul_I
      show (7 / 12 : ℂ) + _ * _ = _
      rw [e1, mul_one, add_sub_cancel]
      obtain ⟨i, j | j⟩ := a <;> rfl
    · calc ‖γ a ρ‖ ≤ ‖(7 / 12 : ℂ)‖ + 1 / 12 := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hd]
        _ < 1 := by norm_num
    · refine Strand.point_injective hi (sub_left_injective
        (mul_right_cancel₀ (Complex.exp_ne_zero _) (add_left_cancel e)))
  refine ⟨⟨1, fun a _ => a.point, isBraidPath_const l⟩, ⟨1, γ, hγ⟩, rfl,
    exists_diagram_isBraid _ _, exists_diagram_isBraid _ _, fun E h => ?_⟩
  have e := congrArg Complex.im
    (isBraid_path_eq _ l _ _ E h.1 h.2 ⟨0, .inl ⟨0, two_pos⟩⟩
      (show (5 / 8 : ℝ) ∈ Set.Icc (1 / 2) 1 by norm_num))
  have e2 : Complex.exp ((4 * Real.pi * (5 / 8 - 1 / 2) : ℝ) * Complex.I) = Complex.I := by
    rw [show (4 * Real.pi * (5 / 8 - 1 / 2) : ℝ) = Real.pi / 2 by ring]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  simp only [γ, e2] at e
  norm_num [Strand.point, copyRadius] at e

/-- **The radius is the time of the braid**, the inner sphere coming first: at the radius `ρ` the
cobordism consists of the parallels at the places of the strands at the time `ρ`. -/
theorem isBraid_inter_sphere (b : CableBraid k)
    (E : Diagram (fun _ : Unit => cable T k) (cable T k)) (h : E.IsBraid T b) :
    ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 1, E.surface.carrier ∩ sphere 0 ρ = {x | ∃ (a : Strand k) (t : ℝ),
      x = ρ • (T a.1 (t, b.path a ρ) : EuclideanSpace ℝ (Fin 4))} := by
  intro ρ hρ
  rw [h.2.1]
  ext x
  refine ⟨fun ⟨⟨a, t, r, hr, hx⟩, hn⟩ => ⟨a, t, ?_⟩, fun ⟨a, t, hx⟩ => ⟨⟨a, t, ρ, hρ, hx⟩, ?_⟩⟩
  · rw [mem_sphere_zero_iff_norm, hx, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (by linarith [hr.1])] at hn
    rw [hx, hn]
  · rw [mem_sphere_zero_iff_norm, hx, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (by linarith [hρ.1])]

/-- **Example.**  The positive half twist: two copies of the great circle exchange their places
anticlockwise.  After a quarter of the time, at the radius `5/8`, each has turned by `π/4` about
the point `7/12` between them. -/
theorem exists_isBraid_halfTwist :
    ∃ (b : CableBraid ((fun _ => 2, fun _ => 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ))) (E : Diagram _ _),
      b.perm = (fun _ => (Equiv.swap 0 1, 1)) ∧ (∀ a ρ, b.path a ρ = 7 / 12 + (a.point - 7 / 12) *
        Complex.exp ((2 * Real.pi * (ρ - 1 / 2) : ℝ) * Complex.I)) ∧
      E.IsBraid (Knot.SphereTube.tube 0) b ∧
      ∀ (a : Strand ((fun _ => 2, fun _ => 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ))) (t : ℝ),
        (5 / 8 : ℝ) • (Knot.SphereTube.tube 0 a.1 (t, 7 / 12 + (a.point - 7 / 12) *
          Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)) : EuclideanSpace ℝ (Fin 4)) ∈
            E.surface.carrier := by
  let l : (Fin 1 → ℕ) × (Fin 1 → ℕ) := (fun _ => 2, fun _ => 0)
  let γ : Strand l → ℝ → ℂ := fun a ρ =>
    (7 / 12 : ℂ) + (a.point - 7 / 12) * Complex.exp ((2 * Real.pi * (ρ - 1 / 2) : ℝ) * Complex.I)
  have hx : ∀ x : Fin (l.1 0), (x : ℕ) = 0 ∨ (x : ℕ) = 1 := fun x => by
    have := x.2
    dsimp only [l] at this
    omega
  have hp : ∀ a : Strand l, a.point = 1 / 2 ∨ a.point = 2 / 3 := by
    rintro ⟨i, x | x⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rcases hx x with e | e <;> simp only [Strand.point, Sum.elim_inl, copyRadius, e] <;> norm_num
    · exact (show Fin 0 from x).elim0
  have hγ : IsBraidPath (k := l) (fun _ => (Equiv.swap 0 1, 1)) γ := by
    refine ⟨fun a => ?_, fun a => ⟨by simp [γ], ?_⟩, fun a ρ _ => ?_, fun a c ρ _ hi e => ?_⟩
    · exact contDiff_const.add (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul contDiff_const).cexp)
    · have e1 : Complex.exp ((2 * Real.pi * (1 - 1 / 2) : ℝ) * Complex.I) = -1 := by
        rw [show (2 * Real.pi * (1 - 1 / 2) : ℝ) = Real.pi by ring]
        exact Complex.exp_pi_mul_I
      show (7 / 12 : ℂ) + _ * _ = _
      rw [e1]
      obtain ⟨i, x | x⟩ := a
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        match x with
        | ⟨0, _⟩ =>
          show (7 / 12 : ℂ) + ((copyRadius 0 : ℂ) - 7 / 12) * -1 = (copyRadius 1 : ℂ)
          norm_num [copyRadius]
        | ⟨1, _⟩ =>
          show (7 / 12 : ℂ) + ((copyRadius 1 : ℂ) - 7 / 12) * -1 = (copyRadius 0 : ℂ)
          norm_num [copyRadius]
      · exact (show Fin 0 from x).elim0
    · calc ‖γ a ρ‖ ≤ ‖(7 / 12 : ℂ)‖ + ‖a.point - 7 / 12‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        _ < 1 := by rcases hp a with e | e <;> rw [e] <;> norm_num
    · refine Strand.point_injective hi (sub_left_injective
        (mul_right_cancel₀ (Complex.exp_ne_zero _) (add_left_cancel e)))
  obtain ⟨E, hE⟩ := exists_diagram_isBraid (Knot.SphereTube.tube 0) (⟨_, γ, hγ⟩ : CableBraid l)
  refine ⟨⟨_, γ, hγ⟩, E, rfl, fun _ _ => rfl, hE, fun a t => ?_⟩
  rw [hE.2.1]
  refine ⟨a, t, 5 / 8, by norm_num, ?_⟩
  show _ = (5 / 8 : ℝ) • (Knot.SphereTube.tube 0 a.1 (t, γ a (5 / 8)) : EuclideanSpace ℝ (Fin 4))
  simp only [γ]
  norm_num
  ring_nf

variable {k} in
/-- A continuous family of braids of the cable with the same ends joins `b` to `b'`. -/
def AreJoined (b b' : CableBraid k) : Prop :=
  ∃ H : ℝ × ℝ → Strand k → ℂ, Continuous H ∧
    (∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ a, H (0, ρ) a = b.path a ρ ∧ H (1, ρ) a = b'.path a ρ) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, (∀ a, H (s, 1 / 2) a = a.point ∧ H (s, 1) a = b.path a 1) ∧
      ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 1, (∀ a, ‖H (s, ρ) a‖ < 1) ∧
        ∀ a c, a.1 = c.1 → H (s, ρ) a = H (s, ρ) c → a = c

variable {k} in
/-- The braid `c` runs through `b` and then through `b'`. -/
def RunsThrough (c b b' : CableBraid k) : Prop :=
  ∃ θ : ℝ → ℝ, Continuous θ ∧ θ (1 / 2) = 1 / 2 ∧ θ 1 = 3 / 2 ∧
    ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 1, θ ρ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ ∀ a, c.path a ρ =
      if θ ρ ≤ 1 then b.path a (θ ρ) else b'.path (b.perm.onStrands a) (θ ρ - 1 / 2)

/-- **The braid groups.**  Up to homotopy the geometric braids of a cable are the elements of the
braid groups of its components that keep the directions.  A braid `b` has for every component an
element `Φ b i` of the braid group on its `k⁻ i + k⁺ i` strands, numbered along the diameter:
* two braids have the same elements exactly when a continuous family of braids with the same ends
  joins them;
* a braid that runs through `b` and then through `b'` has the products;
* the elements are all those whose permutations keep the directions; for `k⁻ = 0` there is no
  condition, and every braid group on `k⁺ i` strands occurs. -/
theorem exists_braidGroup_elements :
    ∃ Φ : CableBraid k → ∀ i, Braid.BraidGroup (k.2 i + k.1 i),
      (∀ b b', Φ b = Φ b' ↔ AreJoined b b') ∧
      (∀ b b' c, RunsThrough c b b' → Φ c = Φ b * Φ b') ∧
      ∀ β, (∃ b, Φ b = β) ↔ ∀ i (j : Fin (k.2 i + k.1 i)), (j : ℕ) < k.2 i →
        (Braid.BraidGroup.toPerm _ (β i) j : ℕ) < k.2 i := by
  refine ⟨fun b i => BraidClasses.classValue i (BraidClasses.braidClass b), fun b b' =>
    funext_iff.trans (BraidClasses.classValue_eq_iff b b'), fun b b' c ⟨θ, hθ, h0, h1, h⟩ =>
      funext (BraidClasses.classValue_of_runPath hθ h0 h1 (fun ρ hρ => (h ρ hρ).1)
        fun a ρ hρ => (h ρ hρ).2 a), fun β => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨b, rfl⟩ i j hj
    exact BraidClasses.toPerm_classValue_lt _ hj
  · obtain ⟨σ, q, hq⟩ := BraidClasses.exists_class β h
    obtain ⟨γ, hγ, rfl⟩ := exists_isBraidPath_mk_eq q
    exact ⟨⟨σ, γ, hγ⟩, funext hq⟩

/-- **Products of braids.**  Any two braids can be run one after the other, by a braid with the
product of the permutations. -/
theorem exists_cableBraid_run (b b' : CableBraid k) :
    ∃ c : CableBraid k, c.perm = b'.perm * b.perm ∧ RunsThrough c b b' := by
  obtain ⟨c, θ, hθ, h0, h1, hm, h⟩ := BraidClasses.exists_runPath b b'
  exact ⟨c, BraidClasses.perm_of_runPath h1 fun a => h a 1 ⟨by norm_num, le_rfl⟩, θ, hθ, h0, h1,
    fun ρ hρ => ⟨hm ρ hρ, fun a => h a ρ hρ⟩⟩

/-- **Homotopic braids have the same permutation**: in a family of braids whose ends move
continuously the permutation does not change. -/
theorem cableBraid_perm_eq_of_continuous (b : unitInterval → CableBraid k)
    (h : ∀ a, Continuous fun s => (b s).path a 1) : (b 0).perm = (b 1).perm := by
  refine BraidClasses.onStrands_injective fun a => ?_
  rw [← ((b 0).isBraidPath.2.1 a).2, ← ((b 1).isBraidPath.2.1 a).2]
  have hf : (Set.range fun s => (b s).path a 1).Finite :=
    (Set.finite_range (Strand.point (k := k))).subset (Set.range_subset_iff.2 fun s =>
      ⟨(b s).perm.onStrands a, ((b s).isBraidPath.2.1 a).2.symm⟩)
  by_contra hne
  exact (isPreconnected_range (h a)).infinite_of_nontrivial ⟨_, ⟨0, rfl⟩, _, ⟨1, rfl⟩, hne⟩ hf

/-- **Linking numbers in a cable.**  Two parallels of one component form a link whose linking
number is the framing of the component if they are directed alike and minus it if not. -/
theorem strand_linking (a c : Strand k) (hi : a.1 = c.1) (hac : a ≠ c) :
    ∃ P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (⇑P 0 : ℝ → _) = strandCurve T a ∧ (⇑P 1 : ℝ → _) = strandCurve T c ∧
      P.sphereLinkingNumber 0 1 = (if a.direction = c.direction then 1 else -1) *
        (T.corePair a.1).sphereLinkingNumber 0 1 := by
  have hp : a.point ≠ c.point := fun e => hac (Strand.point_injective hi e)
  let ε : Fin 2 → Bool := ![decide (a.direction = -1), decide (c.direction = -1)]
  have hflip : ∀ (d : Strand k) (t : ℝ),
      Knot.Link.flip (decide (d.direction = -1)) t = d.direction * t := fun d t => by
    rcases d.direction_eq with h | h <;> norm_num [h, Knot.Link.flip]
  refine ⟨(T.curvePair a.1 a.1 a.point c.point (Or.inr hp)).reorient ε, funext fun t => ?_,
    funext fun t => ?_, ?_⟩
  · show T a.1 (Knot.Link.flip (decide (a.direction = -1)) t, a.point) = _
    rw [hflip]
    rfl
  · show T a.1 (Knot.Link.flip (decide (c.direction = -1)) t, c.point) = _
    rw [hflip, hi]
    rfl
  · rw [Knot.Link.sphereLinkingNumber_reorient, T.sphereLinkingNumber_curvePair_self a.1 hp]
    rcases a.direction_eq with h | h <;> rcases c.direction_eq with h' | h' <;>
      norm_num [ε, h, h']

/-- The tangent vectors of a cable of two strands are those of the two parallels. -/
theorem cable_tangents_of_two (a c : Strand k) (hall : ∀ d, d = a ∨ d = c)
    (P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : (⇑P 0 : ℝ → _) = strandCurve T a) (h1 : (⇑P 1 : ℝ → _) = strandCurve T c) :
    (cable T k).tangents = {v | ∃ (j : Fin 2) (t l : ℝ), 0 < l ∧
      v = ⟨P j t, l • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P j) t (1 : ℝ)⟩} := by
  ext v
  constructor
  · rintro ⟨d, t, l, hl, rfl⟩
    rcases hall d with rfl | rfl
    · exact ⟨0, t, l, hl, by rw [h0]⟩
    · exact ⟨1, t, l, hl, by rw [h1]⟩
  · rintro ⟨j, t, l, hl, rfl⟩
    fin_cases j
    · exact ⟨a, t, l, hl, by rw [← h0]; rfl⟩
    · exact ⟨c, t, l, hl, by rw [← h1]; rfl⟩

/-- **Example.**  The great circle with framing `f`: its cable `L(2, 0)` is a link with linking
number `f`, for `f = 1` the Hopf link, and `L(1, 1)` one with linking number `-f`. -/
theorem cable_greatCircle_linking (f : ℤ) :
    (∃ P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      P.sphereLinkingNumber 0 1 = f ∧
      (cable (Knot.SphereTube.tube f) ((fun _ => 2, fun _ => 0) :
          (Fin 1 → ℕ) × (Fin 1 → ℕ))).tangents =
        {v | ∃ (j : Fin 2) (t l : ℝ), 0 < l ∧
          v = ⟨P j t, l • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P j) t (1 : ℝ)⟩}) ∧
    ∃ P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      P.sphereLinkingNumber 0 1 = -f ∧
      (cable (Knot.SphereTube.tube f) ((fun _ => 1, fun _ => 1) :
          (Fin 1 → ℕ) × (Fin 1 → ℕ))).tangents =
        {v | ∃ (j : Fin 2) (t l : ℝ), 0 < l ∧
          v = ⟨P j t, l • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P j) t (1 : ℝ)⟩} := by
  constructor
  · let a : Strand ((fun _ => 2, fun _ => 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ)) :=
      ⟨0, .inl ⟨0, two_pos⟩⟩
    let c : Strand ((fun _ => 2, fun _ => 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ)) :=
      ⟨0, .inl ⟨1, one_lt_two⟩⟩
    obtain ⟨P, h0, h1, hlk⟩ :=
      strand_linking (Knot.SphereTube.tube f) _ a c rfl (fun e => by simp [a, c] at e)
    refine ⟨P, ?_, cable_tangents_of_two _ _ a c ?_ P h0 h1⟩
    · rw [hlk, Knot.SphereTube.sphereLinkingNumber_corePair_tube]
      simp [a, c, Strand.direction]
    · rintro ⟨i, x | x⟩
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        match x with
        | ⟨0, _⟩ => exact Or.inl rfl
        | ⟨1, _⟩ => exact Or.inr rfl
      · exact (show Fin 0 from x).elim0
  · let a : Strand ((fun _ => 1, fun _ => 1) : (Fin 1 → ℕ) × (Fin 1 → ℕ)) :=
      ⟨0, .inl ⟨0, one_pos⟩⟩
    let c : Strand ((fun _ => 1, fun _ => 1) : (Fin 1 → ℕ) × (Fin 1 → ℕ)) :=
      ⟨0, .inr ⟨0, one_pos⟩⟩
    obtain ⟨P, h0, h1, hlk⟩ :=
      strand_linking (Knot.SphereTube.tube f) _ a c rfl (fun e => by simp [a, c] at e)
    refine ⟨P, ?_, cable_tangents_of_two _ _ a c ?_ P h0 h1⟩
    · rw [hlk, Knot.SphereTube.sphereLinkingNumber_corePair_tube]
      norm_num [a, c, Strand.direction]
    · rintro ⟨i, x | x⟩ <;> obtain rfl : i = 0 := Subsingleton.elim _ _
      · obtain rfl : x = ⟨0, one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
        exact Or.inl rfl
      · obtain rfl : x = ⟨0, one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
        exact Or.inr rfl

/-- **The framing of a cable does not wind**: on one copy of the great circle with its untwisted
tube it is the constant vector `(0, 0, 0, 2/√5)` of `ℝ⁴`. -/
theorem framing_cable_greatCircle :
    ∀ v ∈ (cable (Knot.SphereTube.tube 0)
        ((fun _ => 1, fun _ => 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ))).framing,
      (show EuclideanSpace ℝ (Fin 4) from (tangentMap (𝓡 3) (𝓡 4)
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) v).2) =
        EuclideanSpace.single 3 (2 / √5) := by
  rintro v ⟨a, t, rfl⟩
  have ha : a.point = (1 / 2 : ℂ) := by
    obtain ⟨i, x | x⟩ := a
    · obtain rfl : x = ⟨0, one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
      norm_num [Strand.point, copyRadius]
    · exact (show Fin 0 from x).elim0
  refine (BraidShell.fderiv_chart (Knot.SphereTube.tube 0) a.1 (t, a.point) (0, Complex.I)).symm
    |>.trans ?_
  have hd := ((BraidShell.contDiff_chart (Knot.SphereTube.tube 0) a.1).differentiable (by simp)
    (t, a.point)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), Complex.I)).const_add (t, a.point))
    (by simp)
  have hc : HasDerivAt (fun s : ℝ => (√(5 / 4 + s ^ 2))⁻¹ •
      !₂[Real.cos t, Real.sin t, 1 / 2, s]) (EuclideanSpace.single 3 (2 / √5)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (√(5 / 4 + s ^ 2))⁻¹) 0 0 := by
      have := (((hasDerivAt_pow 2 (0 : ℝ)).const_add (5 / 4)).sqrt (by norm_num)).inv
        (by positivity)
      simpa [Pi.inv_def] using this
    have h2 : HasDerivAt (fun s : ℝ => (!₂[Real.cos t, Real.sin t, 1 / 2, s] :
        EuclideanSpace ℝ (Fin 4))) (EuclideanSpace.single 3 1) 0 := by
      have e : (fun s : ℝ => (!₂[Real.cos t, Real.sin t, 1 / 2, s] : EuclideanSpace ℝ (Fin 4))) =
          fun s => !₂[Real.cos t, Real.sin t, 1 / 2, 0] + s • EuclideanSpace.single 3 1 := by
        funext s
        ext j
        fin_cases j <;> simp
      rw [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))).const_add
          (!₂[Real.cos t, Real.sin t, 1 / 2, 0] : EuclideanSpace ℝ (Fin 4))
    refine (h1.smul h2).congr_deriv ?_
    have h5 : (√(5 / 4 + (0 : ℝ) ^ 2))⁻¹ = 2 / √5 := by
      rw [show (5 / 4 + (0 : ℝ) ^ 2) = (√5 / 2) ^ 2 by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num, Real.sqrt_sq (by positivity), inv_div]
    rw [h5]
    ext j
    fin_cases j <;> simp
  have hfun : (BraidShell.chart (Knot.SphereTube.tube 0) a.1 ∘
      fun s : ℝ => (t, a.point) + id s • ((0 : ℝ), Complex.I)) =
      fun s : ℝ => (√(5 / 4 + s ^ 2))⁻¹ • !₂[Real.cos t, Real.sin t, 1 / 2, s] := by
    funext s
    show Knot.SphereTube.tubeFun 0 ((t, a.point) + s • ((0 : ℝ), Complex.I)) = _
    rw [ha]
    simp [Knot.SphereTube.tubeFun, Knot.SphereTube.rho, Knot.SphereTube.twist,
      Complex.sq_norm, Complex.normSq_apply]
    ring_nf
  rw [hfun, one_smul] at hd
  exact hd.unique hc

/-- **The tube is no choice.**  For two tubes of a link with the same framing numbers, one isotopy
of the sphere carries every cable of the one to that of the other, with orientations and
framings. -/
theorem exists_isotopy_cable (T' : Knot.Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3))
    (h : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = (T'.corePair i).sphereLinkingNumber 0 1) :
    ∃ Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Manifold.IsSmoothlyIsotopicRefl Ξ ∧ ∀ k, (cable T k).IsMappedTo Ξ (cable T' k) :=
  let ⟨Ξ, hi, hΞ⟩ := Export.SphereGluing.exists_isotopicRefl_tube T T' hT hT' h
  ⟨Ξ, hi, isMappedTo_cable hΞ⟩

/-- **One copy is the link itself**: the cable with one copy of every component, directed like it,
consists of the tangent vectors of a link isotopic to the given one. -/
theorem exists_isotopicB_cable_one :
    ∃ P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m, L.IsotopicB P ∧
      (cable T (fun _ => 1, fun _ => 0)).tangents = {v | ∃ (i : Fin m) (t c : ℝ), 0 < c ∧
        v = ⟨P i t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P i) t (1 : ℝ)⟩} := by
  let F (u : ℝ) : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m :=
    { isManifold := L.isManifold
      t2Space := L.t2Space
      toFun i t := T i (t, (u : ℂ))
      contMDiff' i := Knot.Tube.contMDiff_comp_curve (T.contMDiff i) contDiff_id contDiff_const
      periodic' i t := T.periodic i t u
      mfderiv_ne_zero' i t := Knot.Tube.mfderiv_comp_ne_zero (T.contMDiff i) (hasDerivAt_id t)
        (hasDerivAt_const t _) (Or.inl one_ne_zero) (T.mfderiv_injective _ _)
      injective' i j s t h := by
        obtain ⟨h1, -, n, hn⟩ := T.injective h
        exact ⟨h1, n, hn⟩ }
  have hF : Knot.Link.IsSmoothFamily F := fun i => (T.contMDiff i).comp
    ((Knot.Link.contMDiff_prod_iff_contDiff.2 contDiff_snd).prodMk
      (Knot.Link.contMDiff_prod_iff_contDiff.2 (Complex.ofRealCLM.contDiff.comp contDiff_fst)))
  have h0 : F 0 = L := Knot.Link.ext fun i t => by
    show T i (t, ((0 : ℝ) : ℂ)) = L i t
    rw [Complex.ofReal_zero, T.core]
  refine ⟨F (1 / 2), h0 ▸ Knot.Link.isotopic_of_isSmoothFamily hF 0 (1 / 2), ?_⟩
  have hc (i : Fin m) : strandCurve T (k := (fun _ => 1, fun _ => 0)) ⟨i, Sum.inl 0⟩ =
      (F (1 / 2) i : ℝ → _) := funext fun t => by
    show T i (1 * t, (copyRadius ((0 : Fin 1) : ℕ) : ℂ)) = T i (t, ((1 / 2 : ℝ) : ℂ))
    simp [copyRadius]
  ext v
  constructor
  · rintro ⟨⟨i, a | a⟩, t, c, h, rfl⟩
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      exact ⟨i, t, c, h, by rw [hc]⟩
    · exact a.elim0
  · rintro ⟨i, t, c, h, rfl⟩
    exact ⟨⟨i, Sum.inl 0⟩, t, c, h, by rw [hc]⟩

/-- **The annulus runs through the upper half disc**, where no old strand is: the arc has positive
imaginary part between its ends, and no point at radius `3/4` over the lower half of the imaginary
axis is in a cobordism with a dotted annulus. -/
theorem lower_notMem_isDottedAnnulus (i : Fin m) :
    (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < (bornArc k i s).im) ∧
      ∀ E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
        (cable T (addPair k i)), E.IsDottedAnnulus T i → ∀ t r : ℝ, 0 < r →
          (3 / 4 : ℝ) • (T i (t, -(r : ℂ) * Complex.I) : EuclideanSpace ℝ (Fin 4)) ∉
            E.surface.carrier := by
  refine ⟨bornArc_im_pos k i, fun E h t r hr hx => ?_⟩
  rw [h.2.2.2.1] at hx
  have key : ∀ {ρ : ℝ} {j : Fin m} {u : ℝ} {p : ℂ}, 0 < ρ →
      (3 / 4 : ℝ) • (T i (t, -(r : ℂ) * Complex.I) : EuclideanSpace ℝ (Fin 4)) =
        ρ • (T j (u, p) : EuclideanSpace ℝ (Fin 4)) → p = -(r : ℂ) * Complex.I := by
    intro ρ j u p hρ e
    have e' := congrArg norm e
    rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
      Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg hρ.le] at e'
    subst e'
    exact (T.injective (Subtype.ext (smul_right_injective (EuclideanSpace ℝ (Fin 4))
      (by norm_num : (3 / 4 : ℝ) ≠ 0) e))).2.1.symm
  rcases hx.1 with ⟨a, u, ρ, hρ, e⟩ | ⟨u, s, hs, e⟩
  · have h1 := congrArg Complex.im (key (by linarith [hρ.1]) e)
    obtain ⟨j, y | y⟩ := a <;> simp [Strand.point] at h1 <;> linarith
  · have hb : 0 < bornRadius s := by
      have := Real.sin_le_one (Real.pi * s)
      simp only [bornRadius]
      linarith
    have h1 := congrArg Complex.im (key hb e)
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · simp [bornArc] at h1
      linarith
    rcases eq_or_lt_of_le hs.2 with rfl | h1'
    · simp [bornArc, Complex.exp_pi_mul_I] at h1
      linarith
    · have := bornArc_im_pos k i s ⟨h0, h1'⟩
      rw [h1] at this
      simp at this
      linarith

/-- **The ends of the annulus are the new pair, with opposite directions**: on the unit sphere
the surface contains the parallel at the new positive coordinate, which the new cable runs
forwards, and that at the negative one, which it runs backwards, and they are its oriented
boundary there. -/
theorem isDottedAnnulus_ends (i : Fin m)
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i))) (h : E.IsDottedAnnulus T i) (t : ℝ)
    (d : ℝ) (p : ℂ)
    (hdp : d = 1 ∧ p = copyRadius (k.1 i) ∨ d = -1 ∧ p = -(copyRadius (k.2 i) : ℂ)) :
    (T i (t, p) : EuclideanSpace ℝ (Fin 4)) ∈ E.surface.carrier ∧
      (⟨T i (t, p), mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, p) (d, (0 : ℂ))⟩ :
        TangentBundle (𝓡 3) _) ∈ (cable T (addPair k i)).tangents ∧
      ∃ u : EuclideanSpace ℝ (Fin 4), 0 < inner ℝ u (T i (t, p) : EuclideanSpace ℝ (Fin 4)) ∧
        ((⟨(T i (t, p) : EuclideanSpace ℝ (Fin 4)), u⟩ :
            TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
          tangentMap (𝓡 3) (𝓡 4)
            (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : EuclideanSpace ℝ (Fin 4)))
            ⟨T i (t, p), mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, p) (d, (0 : ℂ))⟩) ∈
          E.surface.frames := by
  have hout : (T i (t, p) : EuclideanSpace ℝ (Fin 4)) ∉ (E.ball none).toFun '' Metric.ball 0 1 := by
    rintro ⟨q, hq, e⟩
    have := mem_ball_zero_iff.1 (E.image_subset' none ⟨q, ball_subset_closedBall hq, e⟩)
    rw [norm_eq_of_mem_sphere] at this
    exact lt_irrefl _ this
  have hcar : (T i (t, p) : EuclideanSpace ℝ (Fin 4)) ∈ E.surface.carrier := by
    rw [h.2.2.2.1]
    obtain ⟨h0, h1, h0', h1', -⟩ := bornArc_bornRadius_ends k i
    rcases hdp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨Or.inr ⟨t, 0, by norm_num, by rw [h0, h0', one_smul]⟩, hout⟩
    · exact ⟨Or.inr ⟨t, 1, by norm_num, by rw [h1, h1', one_smul]⟩, hout⟩
  obtain ⟨e, he, hd, hpt⟩ : ∃ e : Strand (addPair k i),
      e.1 = i ∧ e.direction = d ∧ e.point = p := by
    rcases hdp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨i, .inl ⟨k.1 i, by simp [addPair]⟩⟩, rfl, rfl, rfl⟩
    · exact ⟨⟨i, .inr ⟨k.2 i, by simp [addPair]⟩⟩, rfl, rfl, rfl⟩
  subst hd hpt
  have hv : (⟨T e.1 (t, e.point), mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T e.1) (t, e.point)
      (e.direction, (0 : ℂ))⟩ : TangentBundle (𝓡 3) _) ∈ (cable T (addPair k i)).tangents := by
    refine ⟨e, e.direction * t, 1, one_pos, ?_⟩
    have hdd : e.direction * (e.direction * t) = t := by
      rcases e.direction_eq with h | h <;> simp [h]
    rw [show strandCurve T e = fun s => T e.1 (e.direction * s, e.point) from rfl, one_smul,
      T.mfderiv_parallel_apply, hdd]
    exact Bundle.TotalSpace.ext (by simp only [hdd]) HEq.rfl
  rw [he] at hv
  obtain ⟨u, hu, hfr⟩ := E.crosses_standard'.2.1 _ hv
  refine ⟨hcar, hv, u, hu, ?_⟩
  convert hfr using 2 <;> simp [Ball.standard, mfderiv_id] <;> rfl

/-- **The annulus leaves the shell in the new pair only**: off the old strands the surface of a
cobordism with a dotted annulus meets the unit sphere in the two new parallels. -/
theorem isDottedAnnulus_inter_sphere (i : Fin m)
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i))) (h : E.IsDottedAnnulus T i) (x : EuclideanSpace ℝ (Fin 4))
    (hx : x ∈ E.surface.carrier) (hn : ‖x‖ = 1)
    (hold : x ∉ strandCylinders T fun (a : Strand k) _ => a.point) :
    ∃ t, x = T i (t, (copyRadius (k.1 i) : ℂ)) ∨ x = T i (t, -(copyRadius (k.2 i) : ℂ)) := by
  rw [h.2.2.2.1] at hx
  obtain ⟨t, s, hs, rfl⟩ := hx.1.resolve_left hold
  have hsin : Real.sin (Real.pi * s) = 0 := by
    have h1 := Real.sin_le_one (Real.pi * s)
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, bornRadius,
      Real.norm_of_nonneg (by linarith)] at hn
    linarith
  obtain ⟨h0, h1, h0', h1', -⟩ := bornArc_bornRadius_ends k i
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · exact ⟨t, Or.inl (by rw [h0, h0', one_smul])⟩
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · exact ⟨t, Or.inr (by rw [h1, h1', one_smul])⟩
  · have := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0) (by nlinarith [Real.pi_pos])
    linarith

/-- **The dot is on the new annulus**: its disc is in the surface of the annulus, off every old
strand and inside the shell, so it puts the dot on none of the old components. -/
theorem isDottedAnnulus_dot (i : Fin m)
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i))) (h : E.IsDottedAnnulus T i) :
    ∀ x ∈ (E.ball none).toFun '' flatDisc,
      ‖x‖ < 1 ∧ x ∉ strandCylinders T fun (a : Strand k) _ => a.point := by
  intro x hx
  obtain ⟨t, s, hs, rfl⟩ := h.2.2.1 hx
  obtain ⟨q, hq, e⟩ := hx
  have hlt : ‖bornRadius s • (T i (t, bornArc k i s) : EuclideanSpace ℝ (Fin 4))‖ < 1 :=
    mem_ball_zero_iff.1 (E.image_subset' none ⟨q, mem_closedBall_zero_iff.2 hq.1, e⟩)
  refine ⟨hlt, fun ⟨a, u, ρ, hρ, e'⟩ => ?_⟩
  have hb : 0 < bornRadius s := by
    have := Real.sin_le_one (Real.pi * s)
    simp only [bornRadius]
    linarith
  have hn := congrArg norm e'
  rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
    Real.norm_of_nonneg hb.le, Real.norm_of_nonneg (by linarith [hρ.1])] at hn
  subst hn
  obtain ⟨-, hp, -⟩ := T.injective (Subtype.ext
    (smul_right_injective (EuclideanSpace ℝ (Fin 4)) hb.ne' e'))
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hb.le] at hlt
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · simp [bornRadius] at hlt
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · simp [bornRadius] at hlt
  · have him := bornArc_im_pos k i s ⟨hs0, hs1⟩
    rw [hp] at him
    obtain ⟨j, y | y⟩ := a <;> simp [Strand.point] at him

/-- **Non-example.**  Shrinking the inner ball to radius `1/3` gives a diagram that is no dotted
annulus. -/
theorem exists_not_isDottedAnnulus :
    ∃ E : Diagram
        (fun b : Option Unit => b.elim roundUnknot fun _ =>
          cable (Knot.SphereTube.tube 0) ((fun _ : Fin 1 => 0), (fun _ => 0)))
        (cable (Knot.SphereTube.tube 0) (addPair ((fun _ : Fin 1 => 0), (fun _ => 0)) 0)),
      ¬ E.IsDottedAnnulus (Knot.SphereTube.tube 0) 0 := by
  obtain ⟨E, h, -⟩ := DottedAnnulus.exists_isDottedAnnulus
  have hzero : (cable (Knot.SphereTube.tube 0) ((fun _ : Fin 1 => 0), (fun _ => 0))).tangents = ∅ ∧
      (cable (Knot.SphereTube.tube 0) ((fun _ : Fin 1 => 0), (fun _ => 0))).framing = ∅ :=
    cable_zero _
  have hemp : (cable (Knot.SphereTube.tube 0) ((fun _ : Fin 1 => 0), (fun _ => 0))).carrier = ∅ :=
    by rw [OrientedFramedLink.carrier, hzero.1, Set.image_empty]
  let small : Ball (Manifold.Orientation.euclidean 4) := Ball.affine 0 (1 / 3) (by norm_num)
  have hsmall : small.image ⊆ (E.ball (some ())).image := by
    rintro x ⟨q, hq, rfl⟩
    refine ⟨(2 / 3 : ℝ) • q, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff] at hq ⊢
      rw [norm_smul]
      norm_num
      linarith [norm_nonneg q]
    · rw [h.1 _ (by rw [mem_closedBall_zero_iff] at hq ⊢; rw [norm_smul]; norm_num
                    linarith [norm_nonneg q])]
      simp [small, Ball.affine, smul_smul]
      norm_num
  have hdis : E.surface.carrier ∩ small.image = ∅ :=
    Set.subset_empty_iff.1 ((Set.inter_subset_inter_right _ hsmall).trans
      (by rw [E.inter_image' (some ())]; exact (by simp [hemp])))
  refine ⟨{
    ball := fun b => b.elim (E.ball none) fun _ => small
    surface := E.surface
    disjoint' := ?_
    inter_image' := ?_
    crosses' := ?_
    image_subset' := ?_
    carrier_subset' := E.carrier_subset'
    crosses_standard' := E.crosses_standard'
    boundary_eq' := ?_ }, fun hE => ?_⟩
  · rintro (_ | ⟨⟨⟩⟩) (_ | ⟨⟨⟩⟩) hne
    · exact absurd rfl hne
    · exact (E.disjoint' (i := none) (j := some ()) (by simp)).mono_right hsmall
    · exact (E.disjoint' (i := some ()) (j := none) (by simp)).mono_left hsmall
    · exact absurd rfl hne
  · rintro (_ | ⟨⟨⟩⟩)
    · exact E.inter_image' none
    · show E.surface.carrier ∩ small.image = small.sphereMap '' (cable _ _).carrier
      rw [hdis, hemp, Set.image_empty]
  · rintro (_ | ⟨⟨⟩⟩)
    · exact E.crosses' none
    · refine ⟨?_, fun v hv => ?_, ?_⟩
      · show E.surface.carrier ∩ Set.range small.sphereMap = small.sphereMap '' (cable _ _).carrier
        rw [hemp, Set.image_empty, ← Set.subset_empty_iff, ← hdis]
        exact Set.inter_subset_inter_right _
          fun x ⟨q, hq⟩ => ⟨q, sphere_subset_closedBall q.2, hq⟩
      · exact absurd (hzero.1 ▸ (show v ∈ (cable _ _).tangents from hv)) (Set.notMem_empty v)
      · exact fun v ⟨w, hw, _⟩ =>
          absurd (hzero.2 ▸ (show w ∈ (cable _ _).framing from hw)) (Set.notMem_empty w)
  · rintro (_ | ⟨⟨⟩⟩)
    · exact E.image_subset' none
    · exact hsmall.trans (E.image_subset' (some ()))
  · rw [E.boundary_eq']
    refine congrArg (_ ∪ ·) (Set.iUnion_congr ?_)
    rintro (_ | ⟨⟨⟩⟩)
    · rfl
    · show _ '' (cable _ _).carrier = _ '' (cable _ _).carrier
      rw [hemp, Set.image_empty, Set.image_empty]
  · have := hE.1 (EuclideanSpace.single 0 1) (by simp [PiLp.norm_single])
    simp [small, Ball.affine] at this


section handleTests

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

omit [T2Space W] in
/-- **The handles are glued along the tube**: the point `(e^{it}, w)` of the `i`-th handle is the
point `T i (t, w)` of the boundary of the 0-handle. -/
theorem isHandleMaps_glue (h : IsHandleMaps o T g η) (i : Fin m) (t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    η i (Complex.exp (t * Complex.I), w) = g (T i (t, w) : EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨φ, hg, hη, -⟩ := h
  let b : closedBall (0 : ℂ) 1 := ⟨w, mem_closedBall_zero_iff.2 hw⟩
  have h1 := hη i (⟨Circle.exp t, mem_closedBall_zero_iff.2 (Circle.exp t).norm_coe.le⟩, b)
  have h2 := hg ⟨Kirby.attachingMap T i (Circle.exp t, b),
    sphere_subset_closedBall (Kirby.attachingMap T i (Circle.exp t, b)).2⟩
  rw [Kirby.Trace.ball_tube, ← h1] at h2
  have e : Kirby.attachingMap T i (Circle.exp t, b) = T i (t, w) := T.apply_arg_exp i t w
  rw [← e]
  exact h2.symm

omit [T2Space W] in
/-- The handles are embedded and disjoint: their maps are continuous and jointly injective. -/
theorem isHandleMaps_handles (h : IsHandleMaps o T g η) :
    (∀ i, ContinuousOn (η i) (closedBall 0 1 ×ˢ closedBall 0 1)) ∧
      ∀ i j, ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
        ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, η i p = η j q → i = j ∧ p = q := by
  obtain ⟨φ, -, hη, -⟩ := h
  refine ⟨fun i => ?_, fun i j p hp q hq e => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1).domRestrict (η i) = fun x =>
        φ (Kirby.Trace.handle (Kirby.attachingMap T) i (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)) :=
      funext fun x => hη i (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
    rw [e]
    exact φ.continuous.comp ((Kirby.Trace.continuous_handle _ i).comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))
  · have e' := φ.injective ((hη i (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)).symm.trans
      (e.trans (hη j (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩))))
    rcases (Kirby.Trace.handle_eq_handle_iff _).1 e' with ⟨rfl, h⟩ | ⟨hp1, hq1, h⟩
    · exact ⟨rfl, Prod.ext (congrArg (fun x => (x.1 : ℂ)) h) (congrArg (fun x => (x.2 : ℂ)) h)⟩
    · rw [Kirby.Trace.attach_of_norm_eq_one _ hp1, Kirby.Trace.attach_of_norm_eq_one _ hq1] at h
      obtain ⟨h1, h2⟩ := Kirby.Trace.tube_arg_injective T i j
        (⟨p.1, mem_sphere_zero_iff_norm.2 hp1⟩, ⟨p.2, hp.2⟩)
        (⟨q.1, mem_sphere_zero_iff_norm.2 hq1⟩, ⟨q.2, hq.2⟩)
        (Subtype.ext (congrArg (fun x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (x : EuclideanSpace ℝ (Fin 4))) h))
      exact ⟨h1, Prod.ext (congrArg (fun x : Circle × closedBall (0 : ℂ) 1 => (x.1 : ℂ)) h2)
        (congrArg (fun x : Circle × closedBall (0 : ℂ) 1 => (x.2 : ℂ)) h2)⟩

/-- **Without a link in the boundary** a filling by cores of a cable is made of parallel cores
alone: of an annulus over every strand, between the ball and the boundary of the 0-handle, and of a
disc in the handle. -/
theorem isCoreFilling_iff_cores
    {F : Filling o (OrientedFramedLink.empty I W) fun _ : Fin 1 => cable T k} :
    IsCoreFilling g η T F ↔ IsHandleMaps o T g η ∧ ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F.ball 0).toFun p = g (r • p)) ∧
      ∃ z : Strand k → ℂ → ℂ, IsCoreProfile k z ∧ F.surface.carrier =
        {x | ∃ (a : Strand k) (t : ℝ), ∃ ρ ∈ Set.Icc r 1,
            x = g (ρ • (T a.1 (t, a.point) : EuclideanSpace ℝ (Fin 4)))} ∪
          {x | ∃ a : Strand k, ∃ w ∈ closedBall (0 : ℂ) 1, x = η a.1 (w, z a w)} :=
  isCoreFilling_iff_of_empty

/-- A filling by cores of the cable without copies has no surface. -/
theorem isCoreFilling_zero_carrier
    (F : Filling o (OrientedFramedLink.empty I W) fun _ : Fin 1 => cable T (0, 0))
    (hF : IsCoreFilling g η T F) : F.surface.carrier = ∅ := by
  obtain ⟨-, r, -, -, z, -, hcar⟩ := isCoreFilling_iff_of_empty.1 hF
  rw [hcar]
  have : IsEmpty (Strand ((0, 0) : (Fin m → ℕ) × (Fin m → ℕ))) :=
    ⟨fun a => a.2.elim (fun j : Fin 0 => j.elim0) fun j : Fin 0 => j.elim0⟩
  exact Set.eq_empty_iff_forall_notMem.2 fun x hx =>
    hx.elim (fun h => isEmptyElim h.choose) fun h => isEmptyElim h.choose

/-- Some distance separates the strands of every cable. -/
theorem exists_isSeparating : ∀ {n : ℕ} (l : (Fin n → ℕ) × (Fin n → ℕ)),
    ∃ δ : ℝ, 0 < δ ∧ IsSeparating l δ := by
  intro n l
  have h1 : ∀ a : Strand l, ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖a.point‖ + δ ≤ 1 := fun a =>
    ((eventually_lt_nhds (sub_pos.2 (norm_strand_point l a).2)).filter_mono
      nhdsWithin_le_nhds).mono fun δ h => by linarith
  have h2 : ∀ a b : Strand l, ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      a.1 = b.1 → a ≠ b → 2 * δ ≤ ‖a.point - b.point‖ := fun a b => by
    by_cases hab : a.1 = b.1 ∧ a ≠ b
    · have hp : 0 < ‖a.point - b.point‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 fun e => hab.2 (Strand.point_injective hab.1 e))
      exact ((eventually_lt_nhds (half_pos hp)).filter_mono nhdsWithin_le_nhds).mono
        fun δ h _ _ => by linarith
    · exact .of_forall fun δ h h' => absurd ⟨h, h'⟩ hab
  obtain ⟨δ, ha, hb, hδ⟩ := ((Filter.eventually_all.2 h1).and
    ((Filter.eventually_all.2 fun a => Filter.eventually_all.2 (h2 a)).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)))).exists
  exact ⟨δ, hδ, hδ, ha, hb⟩

/-- **The discs of a filling by cores pass through disjoint tubes** about the coordinates of the
strands, of a radius that separates these: for two copies directed alike the largest such radius is
`1/12`, and for one copy none is above `1/2`. -/
theorem isCoreFilling_tubes :
    (IsSeparating ((fun _ => 2, fun _ => 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ)) (1 / 12) ∧
      (∀ δ, IsSeparating ((fun _ => 2, fun _ => 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ)) δ → δ ≤ 1 / 12) ∧
      ∀ δ, IsSeparating ((fun _ => 1, fun _ => 0) : (Fin 1 → ℕ) × (Fin 1 → ℕ)) δ → δ ≤ 1 / 2) ∧
    ∀ F : Filling o (OrientedFramedLink.empty I W) fun _ : Fin 1 => cable T k,
      IsCoreFilling g η T F → ∃ δ, IsSeparating k δ ∧ ∀ a : Strand k, ∀ w ∈ closedBall (0 : ℂ) 1,
        ∃ p ∈ ball a.point δ, η a.1 (w, p) ∈ F.surface.carrier := by
  refine ⟨⟨⟨by norm_num, fun a => ?_, fun a b _ hab => ?_⟩, fun δ h => ?_, fun δ h => ?_⟩,
    fun F hF =>
      let ⟨_, r, _, _, z, ⟨δ, hδ, _, _, hz⟩, hcar⟩ := isCoreFilling_iff_of_empty.1 hF
      ⟨δ, hδ, fun a w hw =>
        ⟨z a w, mem_ball_iff_norm.2 (hz a w hw), hcar ▸ Or.inr ⟨a, w, hw, rfl⟩⟩⟩⟩
  · obtain ⟨i, x | x⟩ := a
    · have hx : (x : ℕ) = 0 ∨ (x : ℕ) = 1 := by
        have := x.2
        dsimp only at this
        omega
      rcases hx with e | e <;> simp [Strand.point, copyRadius, e] <;> norm_num
    · exact (show Fin 0 from x).elim0
  · obtain ⟨i, x | x⟩ := a
    · obtain ⟨j, y | y⟩ := b
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        obtain rfl : j = 0 := Subsingleton.elim _ _
        have hne : (x : ℕ) ≠ y := fun e => hab (by rw [Fin.ext e])
        have hx : (x : ℕ) = 0 ∧ (y : ℕ) = 1 ∨ (x : ℕ) = 1 ∧ (y : ℕ) = 0 := by
          have := x.2
          have := y.2
          dsimp only at *
          omega
        rcases hx with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
          simp only [Strand.point, Sum.elim_inl, copyRadius, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs, e, e'] <;>
          norm_num
      · exact (show Fin 0 from y).elim0
    · exact (show Fin 0 from x).elim0
  · have h2 := h.2.2 ⟨0, .inl ⟨0, two_pos⟩⟩ ⟨0, .inl ⟨1, one_lt_two⟩⟩ rfl (fun e => by simp at e)
    simp only [Strand.point, Sum.elim_inl, copyRadius, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h2
    norm_num [abs_of_neg] at h2
    linarith
  · have h1 := h.2.1 ⟨0, .inl ⟨0, one_pos⟩⟩
    simp only [Strand.point, Sum.elim_inl, copyRadius, Complex.norm_real, Real.norm_eq_abs] at h1
    norm_num at h1
    linarith

/-- **The discs of a filling by cores are core profiles.**  The constant discs are such; a disc with
a corner at the centre is none, though it is continuous, starts at the rim in the coordinate of its
strand and may be as close to the constant one as wanted. -/
theorem isCoreFilling_profile :
    (IsCoreProfile k fun a _ => a.point) ∧
    (Nonempty (Strand k) → ∀ ε : ℝ, 0 < ε →
      ¬ IsCoreProfile k fun a w => a.point + ((ε * (1 - ‖w‖) : ℝ) : ℂ)) ∧
    ∀ F : Filling o (OrientedFramedLink.empty I W) fun _ : Fin 1 => cable T k,
      IsCoreFilling g η T F → ∃ z, IsCoreProfile k z ∧ ∀ a : Strand k, ∀ w ∈ closedBall (0 : ℂ) 1,
        η a.1 (w, z a w) ∈ F.surface.carrier := by
  refine ⟨?_, ?_, fun F hF =>
    let ⟨_, r, _, _, z, hz, hcar⟩ := isCoreFilling_iff_of_empty.1 hF
    ⟨z, hz, fun a w hw => hcar ▸ Or.inr ⟨a, w, hw, rfl⟩⟩⟩
  · obtain ⟨δ, hδ, h⟩ := exists_isSeparating k
    exact ⟨δ, h, fun a => ⟨continuousOn_const, contDiffOn_const⟩, fun a w _ => rfl,
      fun a w _ => by simpa using hδ⟩
  · rintro ⟨a⟩ ε hε ⟨δ, -, hz, -⟩
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hd := ((hz a).2.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds h0)
    have hr : DifferentiableAt ℝ (fun w : ℂ => Complex.reCLM
        (a.point + ((ε * (1 - ‖w‖) : ℝ) : ℂ))) 0 := Complex.reCLM.differentiableAt.comp _ hd
    simp only [Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re] at hr
    refine not_differentiableAt_norm_zero ℂ ?_
    have h := ((hr.sub_const (a.point.re + ε)).const_mul (-1 / ε))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    field_simp
    ring

/-- **Any two fillings by cores are isotopic in the handles**: their discs are joined by a
continuous family of discs that keep the rims on the attaching circles and stay embedded and
disjoint. -/
theorem isCoreFilling_isotopic (h : IsHandleMaps o T g η)
    (F F' : Filling o (OrientedFramedLink.empty I W) fun _ : Fin 1 => cable T k)
    (hF : IsCoreFilling g η T F) (hF' : IsCoreFilling g η T F') :
    ∃ Z : Strand k → ℝ × ℂ → W,
      (∀ a, ContinuousOn (Z a) (Set.Icc 0 1 ×ˢ closedBall 0 1)) ∧
      (∀ a (t : ℝ), ∀ s ∈ Set.Icc (0 : ℝ) 1, Z a (s, Complex.exp (t * Complex.I)) =
        g (T a.1 (t, a.point) : EuclideanSpace ℝ (Fin 4))) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a c, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ v ∈ closedBall (0 : ℂ) 1,
        Z a (s, w) = Z c (s, v) → a = c ∧ w = v) ∧
      ∀ a, ∀ w ∈ closedBall (0 : ℂ) 1,
        Z a (0, w) ∈ F.surface.carrier ∧ Z a (1, w) ∈ F'.surface.carrier := by
  obtain ⟨-, r, -, -, z, ⟨δ, ⟨hδ0, hδ1, hδ2⟩, hzc, hzr, hzd⟩, hcar⟩ :=
    isCoreFilling_iff_of_empty.1 hF
  obtain ⟨-, r', -, -, z', ⟨δ', ⟨hδ0', hδ1', hδ2'⟩, hzc', hzr', hzd'⟩, hcar'⟩ :=
    isCoreFilling_iff_of_empty.1 hF'
  let u : Strand k → ℝ × ℂ → ℂ := fun a q => (1 - q.1 : ℂ) * z a q.2 + (q.1 : ℂ) * z' a q.2
  have hu : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a, ∀ w ∈ closedBall (0 : ℂ) 1,
      ‖u a (s, w) - a.point‖ < max δ δ' := by
    intro s hs a w hw
    have h1 : ‖u a (s, w) - a.point‖ ≤
        (1 - s) * ‖z a w - a.point‖ + s * ‖z' a w - a.point‖ := by
      rw [show u a (s, w) - a.point = ((1 - s : ℝ) : ℂ) * (z a w - a.point) +
        (s : ℂ) * (z' a w - a.point) by simp only [u]; push_cast; ring]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hs.2]), Real.norm_of_nonneg hs.1]
    have h2 := (hzd a w hw).trans_le (le_max_left δ δ')
    have h3 := (hzd' a w hw).trans_le (le_max_right δ δ')
    rcases eq_or_lt_of_le hs.1 with e | hs0
    · rw [← e] at h1 ⊢
      linarith
    · have h4 := mul_lt_mul_of_pos_left h3 hs0
      have h5 := mul_le_mul_of_nonneg_left h2.le (show 0 ≤ 1 - s by linarith [hs.2])
      linarith
  have hin : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a, ∀ w ∈ closedBall (0 : ℂ) 1,
      u a (s, w) ∈ closedBall (0 : ℂ) 1 := by
    intro s hs a w hw
    have h1 := hu s hs a w hw
    have h2 : ‖a.point‖ + max δ δ' ≤ 1 := by
      rcases max_choice δ δ' with e | e <;> rw [e]
      exacts [hδ1 a, hδ1' a]
    rw [mem_closedBall_zero_iff]
    linarith [norm_sub_norm_le (u a (s, w)) a.point]
  have hcont : ∀ a, ContinuousOn (u a) (Set.Icc 0 1 ×ˢ closedBall 0 1) := fun a => by
    have hs : ContinuousOn (fun q : ℝ × ℂ => (q.1 : ℂ)) (Set.Icc 0 1 ×ˢ closedBall 0 1) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn
    exact ((continuousOn_const.sub hs).mul
      ((hzc a).1.comp continuousOn_snd fun q hq => hq.2)).add
      (hs.mul ((hzc' a).1.comp continuousOn_snd fun q hq => hq.2))
  obtain ⟨hηc, hηi⟩ := isHandleMaps_handles T h
  refine ⟨fun a q => η a.1 (q.2, u a q),
    fun a => (hηc a.1).comp (continuousOn_snd.prodMk (hcont a))
      fun q hq => ⟨hq.2, hin q.1 hq.1 a q.2 hq.2⟩,
    fun a t s hs => ?_, fun s hs a c w hw v hv e => ?_, fun a w hw => ⟨?_, ?_⟩⟩
  · have he : Complex.exp (t * Complex.I) ∈ sphere (0 : ℂ) 1 := by simp
    show η a.1 (Complex.exp (t * Complex.I), u a (s, Complex.exp (t * Complex.I))) = _
    rw [show u a (s, Complex.exp (t * Complex.I)) = a.point by
      simp only [u, hzr a _ he, hzr' a _ he]; ring]
    exact isHandleMaps_glue T h a.1 t a.point (norm_strand_point k a).2.le
  · obtain ⟨hi, hp⟩ := hηi _ _ _ ⟨hw, hin s hs a w hw⟩ _ ⟨hv, hin s hs c v hv⟩ e
    obtain ⟨rfl, hp2⟩ := Prod.mk.inj hp
    refine ⟨by_contra fun hac => ?_, rfl⟩
    have h1 := hu s hs a w hw
    have h2 := hu s hs c w hw
    rw [← hp2] at h2
    have h3 : 2 * max δ δ' ≤ ‖a.point - c.point‖ := by
      rcases max_choice δ δ' with e | e <;> rw [e]
      exacts [hδ2 a c hi hac, hδ2' a c hi hac]
    have h4 := norm_sub_le_norm_sub_add_norm_sub a.point (u a (s, w)) c.point
    rw [norm_sub_rev a.point (u a (s, w))] at h4
    linarith
  · rw [hcar]
    exact Or.inr ⟨a, w, hw, by simp [u]⟩
  · rw [hcar']
    exact Or.inr ⟨a, w, hw, by simp [u]⟩

/-- **The radius of the ball does not matter**: the balls of any two fillings by cores are the
ends of a straight family of balls that are all shrunk 0-handles, the radii never leaving
`(0, 1)`. -/
theorem isCoreFilling_ball_isotopic (h : IsHandleMaps o T g η)
    (F F' : Filling o (OrientedFramedLink.empty I W) fun _ : Fin 1 => cable T k)
    (hF : IsCoreFilling g η T F) (hF' : IsCoreFilling g η T F') :
    ∃ r r' : ℝ, (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (F.ball 0).toFun p = g (r • p) ∧ (F'.ball 0).toFun p = g (r' • p)) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) * r + s * r' ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∃ b : Ball o, ∀ p, b.toFun p = g (((1 - s) * r + s * r') • p) := by
  obtain ⟨-, r, hr, hb, -⟩ := hF
  obtain ⟨-, r', hr', hb', -⟩ := hF'
  refine ⟨r, r', fun p hp => ⟨hb p hp, hb' p hp⟩, fun s hs => ?_⟩
  have hm : (1 - s) * r + s * r' ∈ Set.Ioo (0 : ℝ) 1 :=
    convex_Ioo 0 1 hr hr' (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  exact ⟨hm, exists_ball_smul h hm.1 hm.2⟩

/-- **Non-example.**  A filling whose ball is moved off the centre of the 0-handle is not made
of cores. -/
theorem exists_not_isCoreFilling (h : IsHandleMaps o T g η) :
    ∃ F : Filling o (OrientedFramedLink.empty I W) fun _ : Fin 1 => cable T (0, 0),
      ¬ IsCoreFilling g η T F := by
  obtain ⟨b, hb⟩ := exists_ball_offcentre h (EuclideanSpace.single 0 (1 / 4))
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num [PiLp.norm_single])
  have hz := cable_zero T
  have hcar : (cable T (0, 0)).carrier = ∅ := by
    rw [OrientedFramedLink.carrier, hz.1, Set.image_empty]
  refine ⟨{ ball := fun _ => b
            surface := Surface.empty
            disjoint' := fun i j hij => absurd (Subsingleton.elim i j) hij
            inter_image' := fun i => by simp [Surface.empty, hcar]
            crosses' := fun i => ⟨by simp [Surface.empty, hcar],
              fun v hv => by simp [hz.1] at hv, by simp [hz.2]⟩
            inter_boundary' := by simp [Surface.empty]
            crosses_boundary' := fun v hv => hv.elim
            framing_boundary' := Set.empty_subset _
            boundary_eq' := by simp [Surface.empty, hcar] }, ?_⟩
  rintro ⟨-, r, hr, hball, -⟩
  have h0 := hball 0 (mem_closedBall_self zero_le_one)
  change b.toFun 0 = _ at h0
  rw [hb, smul_zero, smul_zero, add_zero] at h0
  obtain ⟨φ, hg, -⟩ := h
  have e1 : EuclideanSpace.single (0 : Fin 4) (1 / 4 : ℝ) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by norm_num [PiLp.norm_single]
  have e2 := φ.injective ((hg ⟨_, e1⟩).symm.trans
    (h0.trans (hg ⟨0, mem_closedBall_self zero_le_one⟩)))
  simpa using congrArg Subtype.val (Kirby.Trace.ball_injective _ e2)

end handleTests

/-- The standard maps followed by a twist of the handle that is not smooth are no handle maps. -/
theorem not_isHandleMaps_twist
    (o : Manifold.Orientation ((𝓡 2).prod (𝓡∂ 2)) Kirby.UnknotZeroTrace.Space) :
    ¬ IsHandleMaps o (Knot.SphereTube.tube 0) Kirby.UnknotZeroTrace.ballMap
      (fun _ => Kirby.UnknotZeroTrace.twist ∘ Kirby.UnknotZeroTrace.handleMap) := by
  rintro ⟨φ, -, -, -, hη, -⟩
  refine Kirby.UnknotZeroTrace.not_contMDiffWithinAt_twist_handleMap
    (hη 0 (0, 1 / 2) ⟨⟨?_, ?_⟩, ?_⟩).1
  · simp
  · simp only [mem_closedBall_zero_iff]; norm_num
  · rintro ⟨h, -⟩
    simp at h

/-- **The framing counts**: `S² × D²` has no handle maps for the tube of the great circle that
winds once. -/
theorem not_isHandleMaps_tube_one
    (o : Manifold.Orientation ((𝓡 2).prod (𝓡∂ 2)) Kirby.UnknotZeroTrace.Space)
    (g : EuclideanSpace ℝ (Fin 4) → Kirby.UnknotZeroTrace.Space)
    (η : Fin 1 → ℂ × ℂ → Kirby.UnknotZeroTrace.Space) :
    ¬ IsHandleMaps o (Knot.SphereTube.tube 1) g η := by
  rintro ⟨φ, -⟩
  have h := Knot.SphereTube.sphereLinkingNumber_corePair_tube 1
  rw [Kirby.UnknotZeroTrace.sphereLinkingNumber_eq_zero (Knot.SphereTube.tube 1) φ] at h
  exact zero_ne_one h

/-- **Example.**  Every framed link has handle maps, for a tube whose parallels have its
framings. -/
theorem exists_tube_isHandleMaps {n : ℕ}
    (M : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W) (T : Knot.Tube M.toLink)
      (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin n → ℂ × ℂ → W),
      (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = M.framing i) ∧ IsHandleMaps o T g η := by
  obtain ⟨W, i₁, i₂, i₃, o, hW, T, hT, φ, g, η, h⟩ := Kirby.exists_isTwoHandlebody M
  exact ⟨W, i₁, i₂, hW, o, T, g, η, hT, φ, h⟩

section splitBraids

open FurtherNotions.SplitCableBraid

variable {k}

/-- The copies directed like their component stay in the right half of the disc and those directed
against it in the left half. -/
def KeepsDirectionsApart (b : CableBraid k) : Prop :=
  ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ a, 0 < a.direction * (b.path a ρ).re

/-- **The group `Br_p × Br_n`.**  A braid of a cable that keeps copies of different directions apart
gives for every component an element of `Br_p × Br_n`, where `p = k⁺ i` and `n = k⁻ i`: every family
of elements occurs, two of these braids have the same elements exactly when a continuous family of
braids of the cable joins them, and a braid that runs through `b` and then through `b'` has the
products. -/
theorem exists_prod_braidGroup_elements :
    ∃ Ψ : {b : CableBraid k // KeepsDirectionsApart b} →
        ∀ i, Braid.BraidGroup (k.1 i) × Braid.BraidGroup (k.2 i),
      Function.Surjective Ψ ∧ (∀ b b', Ψ b = Ψ b' ↔ AreJoined b.1 b'.1) ∧
        ∀ b b' c, RunsThrough c.1 b.1 b'.1 → Ψ c = Ψ b * Ψ b' := by
  refine ⟨fun b => elements b.1, fun β => ?_, fun b b' => ⟨fun h => ?_, fun ⟨H, h⟩ =>
    elements_eq_of_isHomotopy h⟩, fun b b' c ⟨θ, hθ, h0, h1, h⟩ =>
      elements_of_runPath hθ h0 h1 (fun ρ hρ => (h ρ hρ).1) fun a ρ hρ => (h ρ hρ).2 a⟩
  · obtain ⟨b, hb, rfl⟩ := exists_isSplit_elements_eq β
    exact ⟨⟨b, hb⟩, rfl⟩
  · obtain ⟨H, h, -⟩ := exists_isHomotopy_of_elements_eq b.2 b'.2 h
    exact ⟨H, h⟩

/-- **Strands of opposite directions may wind**: when a component has copies of both directions,
the full turn of the disc is a braid of the cable that no continuous family of braids joins to one
that keeps them apart. -/
theorem exists_cableBraid_winding (a c : Strand k) (hi : a.1 = c.1) (ha : a.direction = 1)
    (hc : c.direction = -1) :
    ∃ b : CableBraid k, b.perm = 1 ∧
      (∀ e ρ, b.path e ρ = e.point * Complex.exp ((4 * Real.pi * (ρ - 1 / 2) : ℝ) * Complex.I)) ∧
      ∀ b' : CableBraid k, KeepsDirectionsApart b' → ¬ AreJoined b b' :=
  ⟨fullTwist k, rfl, fun _ _ => rfl, fun _ hb' ⟨H, h⟩ =>
    not_isHomotopy_fullTwist hi ha hc hb' H h⟩

end splitBraids


section boundaryLink

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {C J : SphereLink}
  {K : OrientedFramedLink (𝓡∂ 4) W}

/-- **Every cable has a filling by cores**, with a ball of any radius below one. -/
theorem exists_isCoreFilling_cable (h : IsHandleMaps o T g η) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k,
      IsCoreFilling g η T F ∧
        ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F.ball 0).toFun p = g (r • p) :=
  let ⟨_, F, hF, hF'⟩ := h.exists_isCoreFilling k hr
  ⟨F, hF', hF.2.1⟩

/-- **One disc for every strand.**  The Euler characteristic of a filling by cores is the number of
strands of the cable. -/
theorem isCoreFilling_eulerCharacteristic
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hF : IsCoreFilling g η T F) :
    AlgebraicTopology.eulerCharacteristic F.surface.carrier = ∑ i, ((k.1 i : ℤ) + k.2 i) :=
  Checks.CoreFilling.eulerCharacteristic_eq hF

/-- **The shift of the 2-handle formula.**  For the cable of a class `α` with `r i` further pairs of
opposite copies, the cores shift quantum degrees of the gl₂ theory by `-|α| - 2 |r|`. -/
theorem isCoreFilling_degree {α : Fin m → ℤ} {r : Fin m → ℕ}
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 =>
      cable T (fun i => (α i)⁺.toNat + r i, fun i => (α i)⁻.toNat + r i)}
    (hF : IsCoreFilling g η T F) (d : ℤ × ℤ) :
    F.surface.degree 2 (fun _ : Fin 1 => d) = d + (0, -∑ i, |α i| - 2 * ∑ i, (r i : ℤ)) :=
  Checks.CoreFilling.degree_eq hF d

/-- **Fillings relative to a link in the boundary** are parallel cores with the cylinder over this
link: `J` is a cable of `T` together with a framed link `C` off the attaching region, `K` is the
image of `C`, and the surface is that of a filling by parallel cores of the cable with the cylinder
between the two links, which has the product framing. -/
theorem isCoreFilling_iff_cylinder {F : Filling o K fun _ : Fin 1 => J} :
    IsCoreFilling g η T F ↔ ∃ (k : (Fin m → ℕ) × (Fin m → ℕ)) (C : SphereLink)
      (F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k),
      FurtherNotions.IsAddedLink g T k C J K ∧ IsCoreFilling g η T F' ∧ F'.ball = F.ball ∧
        ∃ r ∈ Set.Ioo (0 : ℝ) 1,
          (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F'.ball 0).toFun p = g (r • p)) ∧
          F.surface.carrier = F'.surface.carrier ∪ FurtherNotions.linkCylinder g C r ∧
          FurtherNotions.linkCylinderField g C r ⊆ F.surface.normal :=
  FurtherNotions.isCoreFilling_iff_cylinder

/-- **Example.**  Every framed link `C` off the attaching region has an image `K` in the boundary
and with every cable a union `J`, and for these there is a filling by cores with a ball of any
radius. -/
theorem exists_isCoreFilling_boundaryLink (h : IsHandleMaps o T g η)
    (hC : Disjoint C.carrier T.closedTube) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ K J, K.carrier ⊆ (𝓡∂ 4).boundary W ∧ FurtherNotions.IsAddedLink g T k C J K ∧
      ∃ F : Filling o K fun _ : Fin 1 => J, IsCoreFilling g η T F ∧
        ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F.ball 0).toFun p = g (r • p) :=
  let ⟨K, J, hK, hJ⟩ := FurtherNotions.exists_isAddedLink h k hC
  ⟨K, J, hK, hJ, FurtherNotions.exists_isCoreFilling_of_isAddedLink h hJ hr⟩

/-- Parallels of the components outside the solid tori are links off the attaching region. -/
theorem disjoint_cable_scale (l : (Fin m → ℕ) × (Fin m → ℕ)) :
    Disjoint (cable (T.scale 4 four_ne_zero) l).carrier T.closedTube := by
  refine Set.disjoint_left.2 fun p hp hpT => ?_
  obtain ⟨a, t, rfl⟩ := mem_carrier_cable.1 hp
  rw [Knot.Tube.scale_apply, Knot.Tube.apply_mem_closedTube_iff, norm_mul] at hpT
  have h : ∀ j : ℕ, 1 / 2 ≤ ‖(copyRadius j : ℂ)‖ := fun j => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Strand.copyRadius_pos j).le, copyRadius,
      div_le_div_iff₀ two_pos (by positivity)]
    linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have ha : 1 / 2 ≤ ‖a.point‖ := by
    obtain ⟨i, x | x⟩ := a
    exacts [h x, (norm_neg (copyRadius x : ℂ)).symm ▸ h x]
  norm_num at hpT
  linarith

/-- **Example.**  For any two cables there is a filling by cores of the first together with the
parallels of the components outside the solid tori that belong to the second, whose images are the
link in the boundary. -/
theorem exists_isCoreFilling_parallels (h : IsHandleMaps o T g η)
    (l : (Fin m → ℕ) × (Fin m → ℕ)) :
    ∃ (K : OrientedFramedLink (𝓡∂ 4) W) (J : SphereLink) (F : Filling o K fun _ : Fin 1 => J),
      IsCoreFilling g η T F ∧
        J.carrier = (cable T k).carrier ∪ (cable (T.scale 4 four_ne_zero) l).carrier ∧
        K.carrier = (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => g p) ''
          (cable (T.scale 4 four_ne_zero) l).carrier := by
  obtain ⟨K, J, -, hJ, F, hF, -⟩ := exists_isCoreFilling_boundaryLink T k h
    (disjoint_cable_scale T l) (r := 1 / 2) ⟨by norm_num, by norm_num⟩
  refine ⟨K, J, F, hF, ?_, OrientedFramedLink.carrier_eq_image hJ.isMappedTo⟩
  rw [OrientedFramedLink.carrier, hJ.tangents_eq, Set.image_union]
  rfl

omit [T2Space W] in
/-- **The numbers of copies and the link `C` are no choice**: the input link determines them, and so
the link in the boundary. -/
theorem isAddedLink_unique {k' : (Fin m → ℕ) × (Fin m → ℕ)} {C' : SphereLink}
    {K' : OrientedFramedLink (𝓡∂ 4) W} (hK : FurtherNotions.IsAddedLink g T k C J K)
    (hK' : FurtherNotions.IsAddedLink g T k' C' J K') : k = k' ∧ C = C' ∧ K = K' :=
  hK.unique hK'

/-- **The cylinder joins the two links**: every point of the link in the boundary is the end of a
ray in the surface that starts on the ball of the filling, at a point of the input link. -/
theorem isCoreFilling_joins {F : Filling o K fun _ : Fin 1 => J} (hF : IsCoreFilling g η T F) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ K.carrier, ∃ p ∈ J.carrier,
      (F.ball 0).sphereMap p = g (r • (p : EuclideanSpace ℝ (Fin 4))) ∧ g p = x ∧
        ∀ ρ ∈ Set.Icc r 1, g (ρ • (p : EuclideanSpace ℝ (Fin 4))) ∈ F.surface.carrier := by
  obtain ⟨-, r, hr, hb, k, C, z, ⟨hJ, -, -, hK, -⟩, -, hcar⟩ := hF
  refine ⟨r, hr, fun x hx => ?_⟩
  rw [OrientedFramedLink.carrier_eq_image hK] at hx
  obtain ⟨p, ⟨v, hv, rfl⟩, rfl⟩ := hx
  have hp : v.proj ∈ J.carrier := ⟨v, hJ ▸ Or.inr hv, rfl⟩
  exact ⟨_, hp, hb _ (sphere_subset_closedBall v.proj.2), rfl,
    fun ρ hρ => hcar ▸ Or.inl ⟨_, hp, ρ, hρ, rfl⟩⟩

end boundaryLink

/-- The closed 4-ball is the 2-handlebody without 2-handles, the map of its 0-handle being the
identity. -/
theorem isHandleMaps_closedBall {L₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0}
    (T₀ : Knot.Tube L₀) :
    IsHandleMaps (Manifold.ClosedBall.orientation 4) T₀ Manifold.ClosedBall.ofEuclidean
      fun i => i.elim0 :=
  ⟨Kirby.Trace.emptyHomeomorph (Kirby.attachingMap T₀), fun p =>
    (Manifold.ClosedBall.ext (y := p) (Manifold.ClosedBall.val_ofEuclidean
      (mem_closedBall_zero_iff.1 p.2))).trans
        (Kirby.Trace.emptyHomeomorph_ball (Kirby.attachingMap T₀) p).symm,
    fun i => i.elim0,
    fun _ hp => Manifold.ClosedBall.isLocalDiffeomorphWithinAt_ofEuclidean
      (mem_closedBall_zero_iff.1 hp.1),
    fun i => i.elim0,
    fun _ hp => Manifold.ClosedBall.preservesAt_ofEuclidean (mem_ball_zero_iff.1 hp)⟩

/-- **Example.**  In a handlebody without 2-handles, a 4-ball, the cylinder from the round unknot on
the ball to a knot in the boundary is a filling by cores. -/
theorem exists_isCoreFilling_roundUnknot :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (_ : T2Space W) (o : Manifold.Orientation (𝓡∂ 4) W)
      (L₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (T₀ : Knot.Tube L₀)
      (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin 0 → ℂ × ℂ → W)
      (K : OrientedFramedLink (𝓡∂ 4) W) (F : Filling o K fun _ : Fin 1 => roundUnknot),
      K.carrier.Nonempty ∧ IsCoreFilling g η T₀ F := by
  let T₀ : Knot.Tube (Knot.SphereTube.greatCircle.sublink .ofIsEmpty) := ⟨fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hT : T₀.closedTube = ∅ := Set.iUnion_of_empty _
  obtain ⟨K, J, -, hJ, F, hF, -⟩ := exists_isCoreFilling_boundaryLink T₀ (0, 0)
    (isHandleMaps_closedBall T₀) (C := roundUnknot) (hT ▸ Set.disjoint_empty _) (r := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  obtain rfl : J = roundUnknot := OrientedFramedLink.ext
    (by rw [hJ.tangents_eq, (cable_zero T₀).1, Set.empty_union])
    (by rw [hJ.framing_eq, (cable_zero T₀).2, Set.empty_union])
  refine ⟨_, _, _, inferInstance, inferInstance, _, _, T₀, _, _, K, F, ?_, hF⟩
  rw [OrientedFramedLink.carrier_eq_image hJ.isMappedTo]
  exact roundUnknot_nonempty.image _

/-- **The framing counts along the cylinder.**  In a handlebody without 2-handles, a 4-ball, two
fillings with the round unknot as input link have the same link in the boundary, the same ball and
the same oriented surface, and only one is by cores: the framing of the other turns once around
between the two ends. -/
theorem exists_turned_not_isCoreFilling
    {L₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} (T₀ : Knot.Tube L₀) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (_ : T2Space W) (o : Manifold.Orientation (𝓡∂ 4) W)
      (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin 0 → ℂ × ℂ → W)
      (K : OrientedFramedLink (𝓡∂ 4) W) (F F' : Filling o K fun _ : Fin 1 => roundUnknot),
      IsHandleMaps o T₀ g η ∧ (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (F'.ball 0).toFun p = (F.ball 0).toFun p) ∧ F'.surface.carrier = F.surface.carrier ∧
      F'.surface.frames = F.surface.frames ∧ IsCoreFilling g η T₀ F ∧ ¬ IsCoreFilling g η T₀ F' := by
  obtain ⟨K, F, F', h⟩ := FurtherNotions.exists_turned_not_isCoreFilling (isHandleMaps_closedBall T₀)
  exact ⟨_, _, _, inferInstance, inferInstance, _, _, _, K, F, F', isHandleMaps_closedBall T₀, h⟩

section dottedAnnulus

variable {i : Fin m} {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
  (cable T (addPair k i))}

/-- With its label the diagram is the dotted annulus of `FurtherTheory`: the class of the dots is
put into the ball. -/
theorem isDottedAnnulusCobordism_iff {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    (x : A.space roundUnknot (0, (N : ℤ) - 1)) :
    FurtherTheory.IsDottedAnnulusCobordism A T i E x ↔ A.IsDot x ∧ E.IsDottedAnnulus T i :=
  Iff.rfl

/-- **The dotted annulus keeps the bidegree** of the cabled homology.  In this a label of a cable
counts with the quantum shift `1 - N` for each strand; the annulus has two strands more, and the
dots, of quantum degree `N - 1`, make up for them with the surface, which is an annulus less a
disc. -/
theorem isDottedAnnulus_degree (hE : E.IsDottedAnnulus T i) (N : ℕ) (d : ℤ × ℤ) :
    (E.surface.degree N fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d) +
        (0, (1 - (N : ℤ)) * Fintype.card (Strand (addPair k i))) =
      d + (0, (1 - (N : ℤ)) * Fintype.card (Strand k)) := by
  have h : Fintype.card (Strand (addPair k i)) = Fintype.card (Strand k) + 2 := by
    rw [card_strand, card_strand]
    simp only [addPair, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
      Finset.mem_univ, if_true]
    ring
  rw [h]
  simp only [Surface.degree, hE.eulerCharacteristic_eq, Fintype.sum_option, Finset.univ_unique,
    Finset.sum_singleton, Option.elim]
  ext <;> simp
  ring

/-- **The ball is the place of the dots.**  A dotted annulus is a diagram `D` of the undotted one
with one further ball, and every label of this ball of even homological degree acts as decoration of
the surface: the map is that of `D` followed by the label on the new strand. -/
theorem isDottedAnnulus_isDottedOn (hE : E.IsDottedAnnulus T i) :
    ∃ D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k i)),
      IsHalfBall (D.ball ()) ∧
      D.surface.carrier = strandCylinders T (fun (a : Strand k) _ => a.point) ∪
        {x | ∃ t : ℝ, ∃ s ∈ Set.Icc (0 : ℝ) 1,
          x = bornRadius s • (T i (t, bornArc k i s) : EuclideanSpace ℝ (Fin 4))} ∧
      D.IsDottedOn E ∧
      ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N) {p : ℤ × ℤ}, Even p.1 →
        ∀ x : A.space roundUnknot p,
          A.dotMap E x = A.strandDot T (Strand.newPos k i) x ∘ₗ A.totalMap D := by
  obtain ⟨D, hb, hS⟩ := Shape.exists_roundLayer T k i
  refine ⟨D, hb, hS.carrier_eq.trans (Shape.carrier_roundShape T k i), (hE.isDottedOn hb hS).1, ?_⟩
  intro R _ N A p hp x
  rw [A.totalMap_eq_bareMap_of_roundShape D hb hS, A.dotMap_eq_strandDot_comp_bareMap hE hp]

/-- The label of the flat disc is no dot: with it the diagram has the map of the undotted
annulus. -/
theorem isDottedAnnulus_disc {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    {D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k i))} (h : D.IsDottedOn E) :
    ∃ U : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot,
      U.surface.carrier = flatDisc ∧
      A.dotMap E (A.evaluate U (fun e : Empty => e.elim) fun e => e.elim) = A.totalMap D := by
  obtain ⟨U, hU, hUf, hUn⟩ := exists_flatDiscDiagram
  exact ⟨U, hU, A.dotMap_disc_eq_totalMap h hU hUf hUn⟩

end dottedAnnulus

end Lasagna

end
