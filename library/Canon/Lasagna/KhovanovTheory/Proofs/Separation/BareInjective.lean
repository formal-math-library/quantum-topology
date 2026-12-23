/-
Bare annuli born in alternating cables are injective.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Zigzag
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Unique.Generators
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.CupNaturality
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.Targets
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.ReversedTube
import Canon.Lasagna.SphereProduct.Proofs.Shapes.SweptFields
import Canon.Lasagna.SphereProduct.Proofs.Shapes.TubeTransport
import Canon.Lemmas.Lasagna.CableBraid.Model.EveryTube

/-!
# Bare annuli are injective

The strands of a cable with as many copies against the component as along it, or one fewer, are
the targets of the parallels of an alternating cable.  A bare annulus among them is a birth between
parallels, which a death beside it undoes, as shells over the births between two given parallels
have one map in an algebra that ignores framings.  Every tube of the sphere is carried to one of a
tube in space, and the tube run backwards exchanges the two kinds of copies.

## Main results

* `Lasagna.injective_bareMap_of_target`: the bare annulus is injective at a target.
* `Lasagna.exists_target`: sorted balanced cables are targets.
* `Lasagna.injective_bareMap_toSphere`: the bare annulus of such a cable is injective.
* `Lasagna.injective_bareMap`: the same for all tubes of the sphere and both orientations.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

open FoamCat.KirbyColour

variable {n : ℕ} {m : Fin n → ℕ} {i : Fin n} {k : (Fin n → ℕ) × (Fin n → ℕ)}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L} {F : Type} [Field F]
  {A : Theory.{0} F 2}

/-- **A bare annulus among the targets of parallels is injective.** -/
theorem injective_bareMap_of_target (hF : A.IgnoresSweptFields T.toSphere)
    (hI : ∀ K, A.IgnoresFraming K) {f : Parallel m ≃ Strand k} (hf : IsTarget f)
    (hm : 1 ≤ m i) : Function.Injective (A.bareMap T.toSphere k i) := by
  have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hj : (0 : ℕ) ≤ m i := Nat.zero_le _
  have hb := isBornMotion_cup (i := i) (j := 0) (k := k) (f := f) one_pos hf
  have hK : Shape.IsPlaced T.toSphere (framedCable T m) (fun q : Parallel m => q.1)
      (fun q => cupPath i 0 1 f q 0) fun q => parallelSign q.2 := by
    simpa only [(cupPath_ends _).1] using isPlaced_framedCable T m
  obtain ⟨e₁, he₁, -⟩ := A.exists_motionEquiv hb.motion hK (isPlaced_cupOld T hf)
  obtain ⟨e, he, -⟩ := A.exists_motionEquiv (hb.isMotion_pairPath h2)
    (K := framedCable T (FoamCat.KirbyColour.addPair m i))
    (K' := cable T.toSphere (addPair k i)) (T := T.toSphere)
    (by simpa only [mul_zero, add_zero] using isPlaced_cupMiddle (H := 1) (f := f) T hj)
    (by norm_num; exact isPlaced_cupEnd T hf)
  obtain ⟨p, l, z, hl, S, E₀, hS, hE₀, hmap⟩ := exists_birth_shell (A := A) (T := T) hj
  have h := totalMap_birth_eq_bareMap_of_unique (E := E₀) hF one_pos hf hS (fun S' E' hS' hE' =>
    A.totalMap_eq_of_isotopicB hI hE₀ hE' (hS.isotopicB hS') hS.hasAngles) he₁ he
  have hzig := deathMap_comp_birthMap_succ A T hj hm
    (rfl : FoamCat.KirbyColour.addPair m i = FoamCat.KirbyColour.addPair m i)
  rw [hmap, hl.map_eq_birthMap A T rfl] at h
  have hbirth : Function.Injective (birthMap A T hj
      (rfl : FoamCat.KirbyColour.addPair m i = FoamCat.KirbyColour.addPair m i)) :=
    fun v w e => by rw [← LinearMap.id_apply (R := F) v, ← hzig, LinearMap.comp_apply, e,
      ← LinearMap.comp_apply, hzig, LinearMap.id_apply]
  intro v w hvw
  obtain ⟨v, rfl⟩ := e₁.surjective v
  obtain ⟨w, rfl⟩ := e₁.surjective w
  have := (LinearMap.congr_fun h v).trans (hvw.trans (LinearMap.congr_fun h w).symm)
  exact congrArg e₁ (hbirth (e.injective this))

/-- **Sorted balanced cables are targets** of alternating cables. -/
theorem exists_target (hk : ∀ i, k.1 i = (m i + 1) / 2 ∧ k.2 i = m i / 2) :
    ∃ f : Parallel m ≃ Strand k, IsTarget f := by
  let g : Strand k → Parallel m := fun a => match a with
    | ⟨i, .inl x⟩ => ⟨i, ⟨2 * x.1, by have := x.2; have := (hk i).1; omega⟩⟩
    | ⟨i, .inr x⟩ => ⟨i, ⟨2 * x.1 + 1, by have := x.2; have := (hk i).2; omega⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨i, x | x⟩ ⟨j, y | y⟩ h <;>
        obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h <;>
        have h' := congrArg Fin.val (eq_of_heq h) <;> simp only at h'
      · exact congrArg (Sigma.mk i) (congrArg Sum.inl (Fin.ext (by omega)))
      · omega
      · omega
      · exact congrArg (Sigma.mk i) (congrArg Sum.inr (Fin.ext (by omega)))
    · rintro ⟨i, q⟩
      rcases Nat.even_or_odd' q.1 with ⟨s, hs | hs⟩
      · refine ⟨⟨i, .inl ⟨s, by have := q.2; have := (hk i).1; omega⟩⟩, ?_⟩
        exact parallel_ext rfl hs.symm
      · refine ⟨⟨i, .inr ⟨s, by have := q.2; have := (hk i).2; omega⟩⟩, ?_⟩
        exact parallel_ext rfl hs.symm
  refine ⟨(Equiv.ofBijective g hg).symm, fun a => ?_⟩
  obtain ⟨b, rfl⟩ := hg.2 a
  rw [Equiv.ofBijective_symm_apply_apply]
  obtain ⟨i, x | x⟩ := b <;>
    simp [g, parallelSign, Strand.direction, pow_succ, pow_mul]

/-- **The bare annulus of a balanced cable of a space tube is injective.** -/
theorem injective_bareMap_toSphere (hF : A.IgnoresSweptFields T.toSphere)
    (hI : ∀ K, A.IgnoresFraming K) (hk : ∀ l, k.1 l = k.2 l ∨ k.1 l = k.2 l + 1)
    (hi : 1 ≤ k.1 i + k.2 i) : Function.Injective (A.bareMap T.toSphere k i) := by
  obtain ⟨f, hf⟩ := exists_target (k := k) (m := fun l => k.1 l + k.2 l) fun l => by
    rcases hk l with h | h <;> omega
  exact injective_bareMap_of_target hF hI hf hi

/-- Injective bare annuli pass along carried tubes. -/
theorem injective_bareMap_of_carried {m : ℕ} {i : Fin m} {k : (Fin m → ℕ) × (Fin m → ℕ)}
    {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
    {T' : Knot.Tube L'} {Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hi : Manifold.IsSmoothlyIsotopicRefl Ξ)
    (hT : ∀ j (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T j (t, w)) = T' j (t, w))
    (h : Function.Injective (A.bareMap T k i)) : Function.Injective (A.bareMap T' k i) := by
  intro v w e
  obtain ⟨v, rfl⟩ := (A.cableTransport hi hT k).surjective v
  obtain ⟨w, rfl⟩ := (A.cableTransport hi hT k).surjective w
  have hc : ∀ u, A.bareMap T' k i (A.cableTransport hi hT k u) =
      A.cableTransport hi hT (addPair k i) (A.bareMap T k i u) := fun u =>
    LinearMap.congr_fun (A.bareMap_comp_transportSum hi hT i) u
  rw [hc, hc] at e
  exact congrArg _ (h ((A.cableTransport hi hT (addPair k i)).injective e))

/-- **The bare annulus of a balanced cable is injective**, on every tube of the sphere, whichever
copies are one more. -/
theorem injective_bareMap (hI : ∀ K, A.IgnoresFraming K)
    {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
    (hk : (∀ l, k.1 l = k.2 l ∨ k.1 l = k.2 l + 1) ∨ ∀ l, k.2 l = k.1 l ∨ k.2 l = k.1 l + 1)
    (hi : 1 ≤ k.1 i + k.2 i) : Function.Injective (A.bareMap T k i) := by
  have key : ∀ {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
      (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)),
      (∀ l, k.1 l = k.2 l ∨ k.1 l = k.2 l + 1) → 1 ≤ k.1 i + k.2 i →
      Function.Injective (A.bareMap T k i) := by
    intro L T k hk hi
    obtain ⟨W, hW, hgen, hev⟩ := CableBraid.exists_isModelTube_carried T
    obtain ⟨ε, ⟨L', T', Ξ, hΞ, hmod, hT⟩, T₀, hT₀⟩ :=
      (hev.and (CableBraid.Winding.eventually_exists_spaceTube hgen hW)).exists
    refine injective_bareMap_of_carried hΞ.symm (T := T₀.toSphere) (fun j t w hw => ?_)
      (injective_bareMap_toSphere (Theory.ignoresSweptFields_of_ignoresFraming hI _) hI hk hi)
    have e : T₀.toSphere j (t, w) = Ξ (T j (t, w)) := by
      rw [hT j t w hw, hmod.2]
      exact congrArg Knot.stereoInv (hT₀ j (t, w))
    rw [e, Ξ.symm_apply_apply]
  rcases hk with hk | hk
  · exact key T k hk hi
  · obtain ⟨L', T', hR⟩ := Reversal.exists_reversed T
    exact Reversal.injective_bareMap hR (key T' k.swap hk (le_of_le_of_eq hi (add_comm _ _)))

end Lasagna

end
