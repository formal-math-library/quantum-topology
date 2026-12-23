/-
A birth between parallels carried to the strands of a cable is a bare born annulus.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Storeys
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Unique.Shells
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.CupBirths
import Canon.Lasagna.SphereProduct.Proofs.Shapes.BareMap
import Canon.Lasagna.SphereProduct.Proofs.Shapes.BornPictureGlue
import Canon.Lasagna.SphereProduct.Proofs.Shapes.MotionBraids

/-!
# Cups among the strands

Let the parallels of an alternating cable go to the strands of a cable with directions sorted along
the paths of a cup, and the two new parallels along the ends of its arc.  A shell over an annulus
born between parallels, followed by this motion, has the map of the motion of the old parallels
followed by the bare annulus born along the component.

## Main definitions and results

* `FoamCat.KirbyColour.pairEquiv`: the parallels after a birth, old ones or one of the pair.
* `FoamCat.KirbyColour.pairTarget`: the strands they go to.
* `FoamCat.KirbyColour.totalMap_birth_eq_bareMap`: the birth is the bare annulus; with
  `totalMap_birth_eq_bareMap_of_unique` where only births are known to have one map.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set
open Lasagna (copyRadius Strand bornArc)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {m : Fin n → ℕ} {i : Fin n} {j : ℕ} {k : (Fin n → ℕ) × (Fin n → ℕ)} {H : ℝ}

/-- The parallel of the pair directed like the component, for `true`, or against it. -/
def signedParallel (hj : j ≤ m i) (b : Bool) : Parallel (addPair m i) :=
  ⟨i, ⟨if b then posNumber j else negNumber j, by
    simp only [addPair, Pi.add_apply, Pi.single_eq_same]
    rcases posNumber_cases j with ⟨e, e'⟩ | ⟨e, e'⟩ <;> split_ifs <;> omega⟩⟩

/-- **The parallels after a birth**: the old ones and the pair, `true` directed like the
component. -/
def pairEquiv (hj : j ≤ m i) : Parallel m ⊕ Bool ≃ Parallel (addPair m i) :=
  Equiv.ofBijective (Sum.elim (newParallel i j) (signedParallel hj))
    ⟨Function.Injective.sumElim injective_newParallel (fun a b e => by
      have h : (if a then posNumber j else negNumber j) = if b then posNumber j else negNumber j :=
        congrArg (fun q : Parallel (addPair m i) => (q.2 : ℕ)) e
      rcases posNumber_cases j with ⟨p, q⟩ | ⟨p, q⟩ <;> cases a <;> cases b <;>
        first | rfl | (simp only [p, q, Bool.false_eq_true, if_false, if_true] at h; omega))
      fun a b e => by
        have h1 : a.1 = i := congrArg (fun q : Parallel (addPair m i) => q.1) e
        have h2 : newNumber i j a = if b then posNumber j else negNumber j :=
          congrArg (fun q : Parallel (addPair m i) => (q.2 : ℕ)) e
        rcases newNumber_ne j h1 with h | h <;>
          rcases posNumber_cases j with ⟨p, q⟩ | ⟨p, q⟩ <;> cases b <;>
            simp only [p, q, Bool.false_eq_true, if_false, if_true] at h2 <;> omega,
      fun c => by
        rcases exists_old_or_pair hj c with ⟨a, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨.inl a, rfl⟩
        · have : ∃ b : Bool, (if b then posNumber j else negNumber j) = if t then j + 1 else j := by
            rcases posNumber_cases j with ⟨e, e'⟩ | ⟨e, e'⟩ <;> cases t
            · exact ⟨true, by simp [e]⟩
            · exact ⟨false, by simp [e']⟩
            · exact ⟨false, by simp [e']⟩
            · exact ⟨true, by simp [e]⟩
          obtain ⟨b, hb⟩ := this
          exact ⟨.inr b, parallel_ext rfl hb⟩⟩

/-- The strands of a cable with a further pair: the old ones and the pair. -/
def strandPairEquiv (k : (Fin n → ℕ) × (Fin n → ℕ)) (i : Fin n) :
    Strand k ⊕ Bool ≃ Strand (Lasagna.addPair k i) :=
  Equiv.ofBijective (Sum.elim (Strand.old i) (Strand.born k i))
    ⟨Function.Injective.sumElim Strand.old_injective (fun a b h => by
      have := congrArg Strand.direction h
      simp only [Strand.direction_born] at this
      cases a <;> cases b <;> first | rfl | norm_num at this) Strand.old_ne_born,
    fun a => by
      rcases Strand.old_or_born a with ⟨b, rfl⟩ | ⟨b, rfl⟩
      exacts [⟨.inl b, rfl⟩, ⟨.inr b, rfl⟩]⟩

/-- The strands to which the parallels after a birth go. -/
def pairTarget (f : Parallel m ≃ Strand k) (i : Fin n) :
    Parallel m ⊕ Bool ≃ Strand (Lasagna.addPair k i) :=
  (Equiv.sumCongr f (Equiv.refl Bool)).trans (strandPairEquiv k i)

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)
  {f : Parallel m ≃ Strand k}

/-- The parallels after a birth stand where the arc of the cup starts. -/
theorem isPlaced_cupMiddle (hj : j ≤ m i) :
    Lasagna.Shape.IsPlaced T.toSphere (framedCable T (addPair m i))
      (Lasagna.Shape.pairComp (fun a : Parallel m => a.1) i)
      (fun a => Lasagna.Shape.pairPath (cupPath i j H f) (cupArcAt k i j H) a (1 / 2))
      (Lasagna.Shape.pairDir fun a => parallelSign a.2) :=
  (isPlaced_framedCable T (addPair m i)).reindex (pairEquiv hj)
    (by rintro (a | b) <;> rfl)
    (by
      rintro (a | b)
      · exact (cupPath_ends a).2.1
      · simp only [Lasagna.Shape.pairPath, Sum.elim_inr, (cupArcAt_ends _).1]
        cases b <;> simp [cupSegment] <;> rfl)
    (by
      rintro (a | b)
      · exact (parallelSign_newNumber i j a).symm
      · cases b
        · exact (parallelSign_posNumber j).2.symm
        · exact (parallelSign_posNumber j).1.symm)

/-- At the last time they stand at the strands. -/
theorem isPlaced_cupEnd (hf : ∀ a, (f a).1 = a.1 ∧ (f a).direction = parallelSign a.2) :
    Lasagna.Shape.IsPlaced T.toSphere (Lasagna.cable T.toSphere (Lasagna.addPair k i))
      (Lasagna.Shape.pairComp (fun a : Parallel m => a.1) i)
      (fun a => Lasagna.Shape.pairPath (cupPath i j H f) (cupArcAt k i j H) a 1)
      (Lasagna.Shape.pairDir fun a => parallelSign a.2) :=
  (Lasagna.Shape.isPlaced_cable T.toSphere (Lasagna.addPair k i)).reindex (pairTarget f i)
    (by
      rintro (a | b)
      · exact (hf a).1.symm
      · exact (Strand.fst_born b).symm)
    (by
      rintro (a | b)
      · exact (cupPath_ends a).2.2.trans (Strand.point_old _).symm
      · simp only [Lasagna.Shape.pairPath, Sum.elim_inr, (cupArcAt_ends _).2]
        exact (Strand.point_born b).symm)
    (by
      rintro (a | b)
      · exact ((Strand.direction_old _).trans (hf a).2).symm
      · exact (Strand.direction_born b).symm)

/-- At the last time the old parallels stand at the strands of the smaller cable. -/
theorem isPlaced_cupOld (hf : ∀ a, (f a).1 = a.1 ∧ (f a).direction = parallelSign a.2) :
    Lasagna.Shape.IsPlaced T.toSphere (Lasagna.cable T.toSphere k) (fun a : Parallel m => a.1)
      (fun a => cupPath i j H f a 1) fun a => parallelSign a.2 :=
  (Lasagna.Shape.isPlaced_cable T.toSphere k).reindex f (fun a => (hf a).1.symm)
    (fun a => (cupPath_ends a).2.2) fun a => (hf a).2.symm

variable {T} {R : Type} [Field R] {A : Lasagna.Theory.{0} R 2}

/-- A diagram with the map of all shells over births of a pair, followed by the motion to the
strands, has the map of the motion of the old parallels followed by the bare annulus. -/
theorem totalMap_birth_eq_bareMap_of_unique (hF : A.IgnoresSweptFields T.toSphere) (hH : 0 < H)
    (hf : ∀ a, (f a).1 = a.1 ∧ (f a).direction = parallelSign a.2)
    {S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T (addPair m i))}
    {E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T (addPair m i))}
    (hS : IsPairBirth T m i j S)
    (hu : ∀ S' E', IsPairBirth T m i j S' → E'.IsShellOver S' → A.totalMap E = A.totalMap E')
    {e₁ : (⨁ d, A.space (framedCable T m) d) →ₗ[R]
      ⨁ d, A.space (Lasagna.cable T.toSphere k) d}
    (he₁ : A.IsMotionMap (fun a : Parallel m => a.1) (fun a => parallelSign a.2)
      (cupPath i j H f) T.toSphere 0 1 e₁)
    {e : (⨁ d, A.space (framedCable T (addPair m i)) d) →ₗ[R]
      ⨁ d, A.space (Lasagna.cable T.toSphere (Lasagna.addPair k i)) d}
    (he : A.IsMotionMap (Lasagna.Shape.pairComp (fun a : Parallel m => a.1) i)
      (Lasagna.Shape.pairDir fun a => parallelSign a.2)
      (fun a s => Lasagna.Shape.pairPath (cupPath i j H f) (cupArcAt k i j H) a
        (1 / 2 + (1 - 1 / 2) * s)) T.toSphere 0 1 e) :
    e ∘ₗ A.totalMap E = A.bareMap T.toSphere k i ∘ₗ e₁ := by
  obtain ⟨hw0, hw⟩ := Lasagna.Shape.half_endWidth_mem T.toSphere k i
  set ε := Lasagna.Shape.endWidth T.toSphere k i / 2
  have hε' : ε < 1 / 4 := hw.trans_le (Lasagna.Shape.endWidth_spec T.toSphere k i).2
  have hb := isBornMotion_cup (i := i) (j := j) (k := k) hH hf
  have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  set θ : ℝ → ℝ := fun ρ => 1 / 2 * Real.smoothTransition (8 * ρ - 9 / 2) with hθdef
  have hle : ∀ ρ, θ ρ ≤ 1 / 2 := fun ρ =>
    mul_le_of_le_one_right (by norm_num) (Real.smoothTransition.le_one _)
  have hlate : ∀ ρ, 3 / 4 ≤ ρ → θ ρ = 1 / 2 := fun ρ hρ => by
    simp only [θ, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 8 * ρ - 9 / 2),
      mul_one]
  have hθ : Lasagna.Shape.IsSchedule (1 / 2) θ 0 (1 / 2) := by
    refine ⟨contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)), fun ρ =>
        ⟨mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _), (hle ρ).trans (by norm_num)⟩,
      1 / 16, by norm_num, fun ρ hρ => ?_, fun ρ hρ => hlate ρ (by linarith)⟩
    simp only [θ, Real.smoothTransition.zero_of_nonpos (by linarith : 8 * ρ - 9 / 2 ≤ (0 : ℝ)),
      mul_zero]
  have hK : Lasagna.Shape.IsPlaced T.toSphere (framedCable T m) (fun a : Parallel m => a.1)
      (fun a => cupPath i j H f a 0) fun a => parallelSign a.2 := by
    simpa only [(cupPath_ends _).1] using isPlaced_framedCable T m
  have hKm := isPlaced_cupMiddle (H := H) (f := f) T hS.1
  have hre₀ : (deriv (cupArcAt k i j H (1 / 2)) (1 / 2)).re ≠ 0 := by
    rw [show cupArcAt k i j H (1 / 2) = fun t => (cupSegment j t : ℂ) from
      funext fun t => (cupArcAt_ends t).1]
    have hd : HasDerivAt (cupSegment j) (copyRadius (negNumber j) - copyRadius (posNumber j))
        (1 / 2) :=
      ((((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1).mul_const (copyRadius (posNumber j))).add
        ((hasDerivAt_id (1 / 2 : ℝ)).mul_const (copyRadius (negNumber j)))).congr_deriv (by ring)
    rw [hd.ofReal_comp.deriv, Complex.ofReal_re, sub_ne_zero]
    intro e
    have := Lasagna.Strand.copyRadius_injective e
    rcases posNumber_cases j with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  have hre₁ : (deriv (cupArcAt k i j H 1) (1 / 2)).re ≠ 0 := by
    rw [show cupArcAt k i j H 1 = bornArc k i from funext fun t => (cupArcAt_ends t).2]
    exact (Lasagna.deriv_bornArc_half_re k i).ne
  obtain ⟨B, hbB, hB⟩ := Lasagna.Shape.exists_bornDiagram hb (r := 1 / 2) (c := 1) (ε := ε)
    (by norm_num) (by norm_num) le_rfl hw0 hε' hθ (fun ρ hρ => (hlate ρ (by linarith)).ge)
    (by rwa [hlate _ (by norm_num)]) hK hKm
  obtain ⟨B', hbB', hB'⟩ := Lasagna.Shape.exists_bornDiagram hb (r := 1 / 2) (c := 1) (ε := ε)
    (by norm_num) (by norm_num) le_rfl hw0 hε'
    (Lasagna.Shape.isSchedule_const (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1))
    (fun _ _ => by norm_num) hre₁ (isPlaced_cupOld T hf) (isPlaced_cupEnd T hf)
  obtain ⟨S₀, hS₀, hBS₀⟩ := exists_pairBirth_of_bornPicture T hS.1 hw0 hε' hθ hle hlate B hbB hB
  rw [hu S₀ B hS₀ hBS₀,
    A.totalMap_birth_comm hF hb h2 (hb.isMotion_pairPath h2) hre₀ hre₁ hw0 hε' hK
      (isPlaced_cupOld T hf) hKm (isPlaced_cupEnd T hf) hθ hlate B hbB hB B' hbB' hB' he he₁]
  congr 1
  refine A.totalMap_eq_bareMap ⟨hw0, hw⟩ B' hbB' ?_
  rw [Lasagna.Shape.bornPicture_const hb f
    (fun a => ⟨(hf a).1, (hf a).2, (cupPath_ends a).2.2⟩)
    (funext fun t => (cupArcAt_ends t).2) (by norm_num)] at hB'
  exact hB'

/-- **A birth among the parallels is a bare annulus among the strands**: followed by the motion
to the strands, the map of every shell over it is that of the motion of the old parallels followed
by the bare annulus. -/
theorem totalMap_birth_eq_bareMap (hF : A.IgnoresSweptFields T.toSphere)
    (hU : HasUniqueGeneratorShells A T) (hH : 0 < H)
    (hf : ∀ a, (f a).1 = a.1 ∧ (f a).direction = parallelSign a.2)
    {S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T (addPair m i))}
    {E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T (addPair m i))}
    (hS : IsPairBirth T m i j S) (hE : E.IsShellOver S)
    {e₁ : (⨁ d, A.space (framedCable T m) d) →ₗ[R]
      ⨁ d, A.space (Lasagna.cable T.toSphere k) d}
    (he₁ : A.IsMotionMap (fun a : Parallel m => a.1) (fun a => parallelSign a.2)
      (cupPath i j H f) T.toSphere 0 1 e₁)
    {e : (⨁ d, A.space (framedCable T (addPair m i)) d) →ₗ[R]
      ⨁ d, A.space (Lasagna.cable T.toSphere (Lasagna.addPair k i)) d}
    (he : A.IsMotionMap (Lasagna.Shape.pairComp (fun a : Parallel m => a.1) i)
      (Lasagna.Shape.pairDir fun a => parallelSign a.2)
      (fun a s => Lasagna.Shape.pairPath (cupPath i j H f) (cupArcAt k i j H) a
        (1 / 2 + (1 - 1 / 2) * s)) T.toSphere 0 1 e) :
    e ∘ₗ A.totalMap E = A.bareMap T.toSphere k i ∘ₗ e₁ :=
  totalMap_birth_eq_bareMap_of_unique hF hH hf hS (fun S' E' hS' hE' =>
    hU.birth m i j S S' E E' hS hE hS' hE') he₁ he

end FoamCat.KirbyColour

end
