/-
The cobordism that caps a pair of parallels off and bears it anew commutes with braids.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.SaddleLocal.SubMotion
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.CupNaturality
import Canon.Lasagna.SphereProduct.Proofs.CapCup.Fold
import Canon.Lasagna.SphereProduct.Proofs.Shapes.BornBraid
import Canon.Lemmas.Lasagna.CableBraid.Model.AnnulusTransfer

/-!
# Cup after cap and braids

The cobordism `⌣ ∘ ⌢` of the last pair of parallels of a component commutes with the braids that
keep the pair.

## Main results

* `StatementNotions.IsCapCup.exists_braid_comm`: every permutation of the other parallels is that of a
  braid which commutes with the cobordism.
* `StatementNotions.IsCapCup.totalMap_comm`: every braid that keeps the pair does.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set
open Lasagna Lasagna.Shape
open FoamCat.KirbyColour (strandPairEquiv)

noncomputable section

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}

/-- Parallels that move below the axis make a motion with the standing arc of a further pair. -/
theorem Lasagna.Shape.isBornMotion_of_lower {W : Strand k → ℝ → ℂ}
    (hW : IsMotion (fun a : Strand k => a.1) Strand.direction W)
    (him : ∀ a s, (W a s).im < 0 ∨ ∃ a' : Strand k, a'.1 = a.1 ∧ W a s = a'.point) :
    IsBornMotion (fun a : Strand k => a.1) Strand.direction W i (fun _ => bornArc k i) 0 := by
  refine ⟨hW, (contDiff_bornArc k i).comp contDiff_snd, fun a ha s _ t ht =>
    bornArc_ne_of_lower ((him a s).imp_right fun ⟨a', h, h'⟩ => ⟨a', h.trans ha, h'⟩) ht,
    fun s _ t ht e => ?_, fun s _ e => ?_⟩
  · have h₀ := (bornArc_re k i ⟨ht.1, by linarith [ht.2]⟩).1 ht.2
    have h₁ := (bornArc_re k i (s := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2
      (by linarith [ht.2])
    rw [e] at h₀
    exact h₀.not_gt h₁
  · exact (deriv_bornArc_half_re k i).ne (by rw [e, Complex.zero_re])

namespace StatementNotions.IsCapCup

variable {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N}
  {E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}

/-- **Every permutation of the other parallels is that of a braid which commutes** with the
cobordism `⌣ ∘ ⌢` of the last pair. -/
theorem exists_braid_comm (hI : ∀ K : SphereLink, A.IgnoresFraming K) (hE : IsCapCup T i E)
    (σ : CablePerm k) :
    ∃ (b : CableBraid (addPair k i))
      (D : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))),
      D.IsBraid T b ∧ (∀ a, b.perm.onStrands (Strand.old i a) = Strand.old i (σ.onStrands a)) ∧
      (∀ c, b.perm.onStrands (Strand.born k i c) = Strand.born k i c) ∧
      A.totalMap D ∘ₗ A.totalMap E = A.totalMap E ∘ₗ A.totalMap D := by
  obtain ⟨b, rfl, hlow, hhigh, him, hinj, hball⟩ := exists_narrowBraid σ
  let W : Strand k → ℝ → ℂ := fun a s => b.path a (1 / 2 + s / 2)
  have hdir : ∀ a : Strand k, a.direction * a.direction = 1 := direction_mul_self
  have hm : IsMotion (fun a : Strand k => a.1) Strand.direction W :=
    ⟨fun a => (b.isBraidPath.1 a).comp (contDiff_const.add (contDiff_id.div_const 2)), hdir,
      fun a c s _ hc e => hinj a c _ hc e⟩
  have hW := isBornMotion_of_lower (i := i) hm fun a s => him a _
  have h0 : ∀ a, W a 0 = a.point := fun a => hlow a _ (by norm_num)
  have h1 : ∀ a, W a 1 = (b.perm.onStrands a).point := fun a => hhigh a _ (by norm_num)
  -- the motion of all parallels
  have hpair := hW.isMotion_pairPath ⟨le_rfl, zero_le_one⟩
  simp only [zero_add, sub_zero, one_mul] at hpair
  have hK : ∀ (τ : CablePerm k) (s : ℝ), (∀ a, W a s = (τ.onStrands a).point) →
      IsPlaced T (cable T (addPair k i)) (pairComp (fun a : Strand k => a.1) i)
        (fun a => pairPath W (fun _ => bornArc k i) a s) (pairDir Strand.direction) := by
    intro τ s hs
    refine (isPlaced_cable T (addPair k i)).reindex
      ((Equiv.sumCongr τ.onStrands (Equiv.refl Bool)).trans (strandPairEquiv k i)) ?_ ?_ ?_
    · rintro (a | c)
      · exact (BraidShell.onStrands_fst τ a).1.symm
      · exact (Strand.fst_born c).symm
    · rintro (a | c)
      · exact (hs a).trans (Strand.point_old _).symm
      · exact (Strand.point_born c).symm
    · rintro (a | c)
      · exact ((Strand.direction_old _).trans (CablePerm.direction_onStrands τ a)).symm
      · exact (Strand.direction_born c).symm
  have hK₀ := hK 1 0 fun a => (h0 a).trans (by rw [CablePerm.onStrands_one])
  have hK₁ := hK b.perm 1 h1
  obtain ⟨e, he⟩ := A.exists_isMotionMap hpair (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) hK₀ hK₁
  obtain ⟨hstill, hid⟩ := A.isMotionMap_still hpair.dir_sq
    (fun a c => hpair.injective a c 0 (by simp)) hK₀
  have hends : ∀ c : Bool, (if c then (0 : ℝ) else 1) ∈ Icc (0 : ℝ) 1 := by
    rintro (_ | _) <;> simp
  have hnorm : ∀ a s, ‖pairPath W (fun _ => bornArc k i) a s‖ < 1 := by
    rintro (a | c) s
    · exact hball a _
    · exact norm_bornArc_lt_one k i (hends c)
  obtain ⟨b', D, hD, hb', hmap⟩ := A.exists_braid_motionMap hpair hstill (fun _ => rfl)
    (fun a s _ => ⟨hnorm a s, hnorm a 0⟩) hK₀
    ((Equiv.sumCongr b.perm.onStrands (Equiv.refl Bool)).trans (strandPairEquiv k i))
    (strandPairEquiv k i) (by
      rintro (a | c)
      · exact ⟨⟨(Strand.fst_old _).trans (BraidShell.onStrands_fst b.perm a).1,
          (Strand.direction_old _).trans (CablePerm.direction_onStrands b.perm a),
          (h1 a).trans (Strand.point_old _).symm⟩, Strand.fst_old a, Strand.direction_old a,
          (h0 a).trans (Strand.point_old a).symm⟩
      · exact ⟨⟨Strand.fst_born c, Strand.direction_born c, (Strand.point_born c).symm⟩,
          Strand.fst_born c, Strand.direction_born c, (Strand.point_born c).symm⟩) he hid
  rw [LinearMap.comp_id] at hmap
  have hre : (deriv (bornArc k i) (1 / 2)).re ≠ 0 := (deriv_bornArc_half_re k i).ne
  have hb : ∀ x ∈ closedBall (0 : E4) 1, (E.ball ()).toFun x = (1 / 2 : ℝ) • x := hE.1
  refine ⟨b', D, hD, fun a => hb' (.inl a), fun c => hb' (.inr c), ?_⟩
  rw [hmap]
  exact Theory.totalMap_fold_comm hI hW hre hre hK₀ hK₁ he E E hb hb
    (hE.carrier_eq_fold hdir (Equiv.refl _) (fun _ => rfl) h0 rfl)
    (hE.carrier_eq_fold hdir b.perm.onStrands (fun a => (BraidShell.onStrands_fst b.perm a).1) h1
      rfl)

/-- **The braids that keep the last pair commute** with its cobordism `⌣ ∘ ⌢`, if the braids act
through permutations. -/
theorem totalMap_comm (hI : ∀ K : SphereLink, A.IgnoresFraming K)
    (hfac : A.FactorsThroughSymmetricGroups T (addPair k i)) (hE : IsCapCup T i E)
    {b : CableBraid (addPair k i)}
    {D : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}
    (hD : D.IsBraid T b)
    (hb : ∀ c, b.perm.onStrands (Strand.born k i c) = Strand.born k i c) :
    A.totalMap D ∘ₗ A.totalMap E = A.totalMap E ∘ₗ A.totalMap D := by
  -- the other parallels are permuted among themselves
  have hold : ∀ a, ∃ a', Strand.old i a' = b.perm.onStrands (Strand.old i a) := fun a => by
    rcases Strand.old_or_born (b.perm.onStrands (Strand.old i a)) with ⟨a', h⟩ | ⟨c, h⟩
    · exact ⟨a', h.symm⟩
    · rw [← hb c] at h
      exact absurd (b.perm.onStrands.injective h) (Strand.old_ne_born a c)
  choose f hf using hold
  have hinj : Function.Injective f := fun a a' h => Strand.old_injective
    (b.perm.onStrands.injective ((hf a).symm.trans ((congrArg _ h).trans (hf a'))))
  obtain ⟨σ, hσ⟩ := Strand.exists_cablePerm (Equiv.ofBijective f hinj.bijective_of_finite)
    fun a => ⟨by
      rw [Equiv.ofBijective_apply, ← Strand.fst_old (i := i) (f a), hf,
        (BraidShell.onStrands_fst b.perm _).1, Strand.fst_old], by
      rw [Equiv.ofBijective_apply, ← Strand.direction_old (i := i) (f a), hf,
        CablePerm.direction_onStrands b.perm _, Strand.direction_old]⟩
  obtain ⟨b', D', hD', hb', hb'', h⟩ := hE.exists_braid_comm hI σ
  rwa [Theory.totalMap_eq_of_perm hfac hD hD' (CablePerm.ext_onStrands fun a => ?_)]
  rcases Strand.old_or_born a with ⟨a, rfl⟩ | ⟨c, rfl⟩
  · rw [hb', hσ, ← hf]
    rfl
  · rw [hb, hb'']

end StatementNotions.IsCapCup

end
