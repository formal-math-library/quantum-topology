/-
Parallels at given places with given directions, and diagrams in the cone over a tube.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Motions

/-!
# Parallels with independent directions

Parallels of a tube at given places make a link for every choice of their directions.  Links at
the same places that differ in the directions only are flipped into each other.  The diagrams of
motions of parallels lie in the cone over the tube and are radial near both spheres, and so does
every diagram with the same points.

## Main definitions and results

* `Lasagna.Shape.exists_isPlaced`: parallels at given places make a link.
* `Lasagna.IsFlippedPair T K K'`: parallels at the same places with independent directions.
* `Lasagna.Diagram.IsTubularShell T E`: collared diagrams in the cone over the tube.
* `Lasagna.Diagram.isTubularShell_of_motion`: diagrams of motions are collared in the cone.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {σ : Type} {cmp : σ → Fin m}
  {dir : σ → ℝ}

/-- **Parallels at given places make a link**, for all directions. -/
theorem Shape.exists_isPlaced [Fintype σ] (T : Knot.Tube L) (cmp : σ → Fin m) (place : σ → ℂ)
    (dir : σ → ℝ) (hd : ∀ a, dir a * dir a = 1)
    (hp : ∀ a b, cmp a = cmp b → place a = place b → a = b) :
    ∃ K : SphereLink, IsPlaced T K cmp place dir := by
  have hne : ∀ a, dir a ≠ 0 := fun a h => by simpa [h] using hd a
  set f := Fintype.equivFin σ
  let Λ : Knot.Link (𝓡 3) S3 (Fintype.card σ) :=
    { isManifold := L.isManifold
      t2Space := L.t2Space
      toFun := fun j t => T (cmp (f.symm j)) (dir (f.symm j) * t, place (f.symm j))
      contMDiff' := fun j => Knot.Tube.contMDiff_comp_curve (c₁ := fun t => dir (f.symm j) * t)
        (T.contMDiff _) (contDiff_const.mul contDiff_id) contDiff_const
      periodic' := fun j t => by
        have h : Function.Periodic (fun u : ℝ => T (cmp (f.symm j)) (u, place (f.symm j)))
            (2 * Real.pi) := fun u => T.periodic _ u _
        rcases mul_self_eq_one_iff.1 (hd (f.symm j)) with e | e <;> simp only [e]
        · simpa using h t
        · simpa [sub_eq_add_neg, add_comm] using h.sub_eq (-t)
      mfderiv_ne_zero' := fun j t =>
        Knot.Tube.mfderiv_comp_ne_zero (T.contMDiff _) ((hasDerivAt_id t).const_mul _)
          (hasDerivAt_const t _) (Or.inl (by simpa using hne (f.symm j))) (T.mfderiv_injective _ _)
      injective' := fun i j s t h => by
        obtain ⟨h1, h2, n, hn⟩ := T.injective h
        have e := hp _ _ h1 h2
        refine ⟨f.symm.injective e, ?_⟩
        rw [e] at hn
        rcases mul_self_eq_one_iff.1 (hd (f.symm j)) with e' | e' <;> rw [e'] at hn
        · exact ⟨n, by linarith⟩
        · exact ⟨-n, by push_cast; linarith⟩ }
  refine ⟨{
    tangents := {v | ∃ a, ∃ t c : ℝ, 0 < c ∧ v = ⟨T (cmp a) (dir a * t, place a),
      c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => T (cmp a) (dir a * s, place a)) t (1 : ℝ)⟩}
    framing := {v | ∃ a t, v = T.parallelField (place a) Complex.I (cmp a) t}
    exists_parametrization' := ⟨_, Λ, fun j t =>
      T.parallelField (place (f.symm j)) Complex.I (cmp (f.symm j)) (dir (f.symm j) * t),
      fun j => (T.contMDiff_parallelField _ _ _).comp
        (contMDiff_iff_contDiff.2 (contDiff_const.mul contDiff_id)),
      fun j t => ?_, fun _ _ => rfl,
      fun j t c => T.parallelField_ne Complex.I_ne_zero _ _ _ t c, ?_, ?_⟩ },
    hd, hp, rfl, rfl⟩
  · have h := T.periodic_parallelField (place (f.symm j)) Complex.I (cmp (f.symm j))
    rcases mul_self_eq_one_iff.1 (hd (f.symm j)) with e | e <;> simp only [e]
    · rw [one_mul, one_mul]; exact h t
    · rw [neg_one_mul, neg_one_mul, neg_add, ← sub_eq_add_neg]; exact h.sub_eq _
  · ext v
    constructor
    · rintro ⟨a, t, c, hc, rfl⟩
      obtain ⟨j, rfl⟩ := f.symm.surjective a
      exact ⟨j, t, c, hc, rfl⟩
    · rintro ⟨j, t, c, hc, rfl⟩
      exact ⟨_, t, c, hc, rfl⟩
  · ext v
    constructor
    · rintro ⟨a, t, rfl⟩
      obtain ⟨j, rfl⟩ := f.symm.surjective a
      exact ⟨j, dir (f.symm j) * t, by simp only [← mul_assoc, hd, one_mul]⟩
    · rintro ⟨j, t, rfl⟩
      exact ⟨_, _, rfl⟩

/-- Two links are made of the parallels of the tube at the same real places of the open disc,
with independent directions. -/
def IsFlippedPair (T : Knot.Tube L) (K K' : SphereLink) : Prop :=
  ∃ (τ : Type) (_ : Fintype τ) (cmp : τ → Fin m) (place : τ → ℂ) (dir dir' : τ → ℝ),
    (∀ a, (place a).im = 0) ∧ (∀ a, ‖place a‖ < 1) ∧
      Shape.IsPlaced T K cmp place dir ∧ Shape.IsPlaced T K' cmp place dir'

/-- Links at the same places have the same points. -/
theorem IsFlippedPair.carrier_eq {T : Knot.Tube L} {K K' : SphereLink}
    (h : IsFlippedPair T K K') : K'.carrier = K.carrier := by
  obtain ⟨τ, _, cmp, place, dir, dir', -, -, hK, hK'⟩ := h
  rw [hK.carrier_eq, hK'.carrier_eq]

/-- A diagram with a centred ball of radius `1/2` in the cone over the closed solid tori of the
tube, equal to the cone over its two links near both spheres. -/
structure Diagram.IsTubularShell {K M : SphereLink} (T : Knot.Tube L)
    (E : Diagram (fun _ : Unit => K) M) : Prop where
  /-- The ball is centred, of radius `1/2`. -/
  ball_eq : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = (1 / 2 : ℝ) • p
  /-- The surface is radial near the inner sphere. -/
  collar_in : ∃ δ > 0, ∀ p : S3, ∀ r ∈ Icc (1 / 2 : ℝ) (1 / 2 + δ),
    r • (p : E4) ∈ E.surface.carrier ↔ p ∈ K.carrier
  /-- The surface is radial near the outer sphere. -/
  collar_out : ∃ δ > 0, ∀ p : S3, ∀ r ∈ Icc (1 - δ) (1 : ℝ),
    r • (p : E4) ∈ E.surface.carrier ↔ p ∈ M.carrier
  /-- The surface keeps in the cone over the closed solid tori. -/
  mem_tube : ∀ y ∈ E.surface.carrier, ∃ (i : Fin m) (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 ∧
    y = ‖y‖ • (T i (t, z) : E4)

/-- Diagrams with the points of a collared one, between links with the same points, are
collared. -/
theorem Diagram.IsTubularShell.of_carrier_eq {T : Knot.Tube L} {K M K' M' : SphereLink}
    {E : Diagram (fun _ : Unit => K) M} (hE : E.IsTubularShell T) (hK : K'.carrier = K.carrier)
    (hM : M'.carrier = M.carrier) (E' : Diagram (fun _ : Unit => K') M')
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E'.ball ()).toFun p = (1 / 2 : ℝ) • p)
    (hc : E'.surface.carrier = E.surface.carrier) : E'.IsTubularShell T := by
  refine ⟨hb, ?_, ?_, fun y hy => hE.mem_tube y (hc ▸ hy)⟩
  · obtain ⟨δ, hδ, h⟩ := hE.collar_in
    exact ⟨δ, hδ, fun p r hr => by rw [hc, h p r hr, hK]⟩
  · obtain ⟨δ, hδ, h⟩ := hE.collar_out
    exact ⟨δ, hδ, fun p r hr => by rw [hc, h p r hr, hM]⟩

/-- The points of the annuli of a motion. -/
theorem Shape.mem_carrier_motionShape {T : Knot.Tube L} {P : σ → ℝ → ℂ} (h : IsMotion cmp dir P)
    {r : ℝ} (hr : r < 1) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {y : E4} :
    y ∈ carrier T (motionShape cmp dir P r φ) ↔
      ∃ a, ∃ ρ ∈ Icc r 1, ∃ t : ℝ, y = ρ • (T (cmp a) (t, P a (φ ρ)) : E4) := by
  rw [motionShape_eq h hr hφ]
  constructor
  · rintro ⟨i, p, v, hp, t, rfl⟩
    simp only [mem_iUnion] at hp
    obtain ⟨a, ρ, hρ, s, -, e⟩ := hp
    cases e
    exact ⟨a, ρ, hρ, t, rfl⟩
  · rintro ⟨a, ρ, hρ, t, rfl⟩
    exact ⟨_, _, _, mem_iUnion.2 ⟨a, ρ, hρ, 1, one_pos, rfl⟩, t, rfl⟩

/-- **The diagrams of motions** in the closed disc are collared in the cone over the tube. -/
theorem Diagram.isTubularShell_of_motion {T : Knot.Tube L} {P : σ → ℝ → ℂ}
    (h : Shape.IsMotion cmp dir P) (hP : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ‖P a s‖ ≤ 1) {φ : ℝ → ℝ}
    {x y : ℝ} (hφ : Shape.IsSchedule (1 / 2) φ x y) {K K' : SphereLink}
    (hK : Shape.IsPlaced T K cmp (fun a => P a x) dir)
    (hK' : Shape.IsPlaced T K' cmp (fun a => P a y) dir)
    {E : Diagram (fun _ : Unit => K) K'} (hb : ∀ q, (E.ball ()).toFun q = (1 / 2 : ℝ) • q)
    (hE : E.surface.HasShape T (Shape.motionShape cmp dir P (1 / 2) φ)) :
    E.IsTubularShell T := by
  have hmem := fun z => Shape.mem_carrier_motionShape (T := T) (y := z) h
    (show (1 / 2 : ℝ) < 1 by norm_num) hφ.contDiff
  have key : ∀ (u : ℝ) (p : S3), u ∈ Icc (1 / 2 : ℝ) 1 →
      (u • (p : E4) ∈ E.surface.carrier ↔ ∃ a, ∃ t : ℝ, p = T (cmp a) (t, P a (φ u))) :=
    fun u p hu => by
    rw [hE.carrier_eq, hmem]
    constructor
    · rintro ⟨a, ρ, hρ, t, e⟩
      have e' := congrArg norm e
      rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
        Real.norm_of_nonneg (by linarith [hu.1]), Real.norm_of_nonneg (by linarith [hρ.1])] at e'
      subst e'
      exact ⟨a, t, Subtype.ext (smul_right_injective E4 (show u ≠ 0 by linarith [hu.1]) e)⟩
    · rintro ⟨a, t, rfl⟩
      exact ⟨a, u, hu, t, rfl⟩
  obtain ⟨δ, hδ, h0, h1⟩ := hφ.exists_margin
  have hmin : 0 < min δ (1 / 4) := lt_min hδ (by norm_num)
  refine ⟨fun p _ => hb p, ⟨min δ (1 / 4), hmin, fun p r hr => ?_⟩,
    ⟨min δ (1 / 4), hmin, fun p r hr => ?_⟩, fun z hz => ?_⟩
  · have := min_le_right δ (1 / 4)
    rw [key r p ⟨hr.1, by linarith [hr.2]⟩, hK.carrier_eq,
      h0 r (by linarith [hr.2, min_le_left δ (1 / 4)])]
    rfl
  · have := min_le_right δ (1 / 4)
    rw [key r p ⟨by linarith [hr.1], hr.2⟩, hK'.carrier_eq,
      h1 r (by linarith [hr.1, min_le_left δ (1 / 4)])]
    rfl
  · rw [hE.carrier_eq, hmem] at hz
    obtain ⟨a, ρ, hρ, t, rfl⟩ := hz
    refine ⟨cmp a, t, _, hP a _ (hφ.mem ρ), ?_⟩
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [hρ.1])]

end Lasagna

end
