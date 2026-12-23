import Canon.Braid.Homological.Cover
import Canon.Lemmas.Braid.Homological.Connected
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Lemmas.Topology.ContinuousLog
import Canon.Lemmas.Topology.PuncturedPlaneLoop
import Mathlib.Topology.CompactOpen

/-!
# Lifting homeomorphisms of the punctured disc to the Lawrence–Krammer cover

A homeomorphism `h` of the disc that fixes the boundary and permutes the marked points acts on
the configuration space `C` of unordered pairs.  This file proves that the action lifts to the
covering space `LKCover P`:

* `Braid.LKCover.exists_lift`: there is a continuous self-map of the cover above the action of
  `h` that commutes with the covering transformations and fixes the base point;
* `Braid.LKCover.eq_of_proj_eq`: such a map is unique;
* `Braid.LKCover.exists_homotopy_of_isotopicThrough`: an isotopy from the identity to `h`
  through homeomorphisms of the same kind lifts to a homotopy from the identity of the cover to
  the lift of `h`.

The points of the cover carry logarithms of the two functions `∏ (x - p) (y - p)` and
`(x - y) ^ 2` of the configuration `{x, y}`.  Along a continuous family of injective maps of the
disc, starting at the identity, these logarithms can be continued
(`Braid.exists_logs_of_family`); for the existence of the lift the family is the one of the
Alexander trick, which joins the identity to `h` through homeomorphisms that move the marked
points.
-/

open Set Metric

namespace Braid

namespace LKCover

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The first logarithm is a continuous function on the cover. -/
theorem continuous_logProd : Continuous fun x : LKCover P => x.1.2.1 :=
  continuous_fst.comp (continuous_snd.comp continuous_subtype_val)

/-- The second logarithm is a continuous function on the cover. -/
theorem continuous_logSep : Continuous fun x : LKCover P => x.1.2.2 :=
  continuous_snd.comp (continuous_snd.comp continuous_subtype_val)

/-- The covering transformations preserve the fibres of the projection. -/
@[simp]
theorem proj_deck (g : Multiplicative (ℤ × ℤ)) (x : LKCover P) :
    proj P (deck P g x) = proj P x :=
  rfl

/-- A covering transformation shifts the first logarithm by a multiple of `2 π i`. -/
theorem deck_logProd (g : Multiplicative (ℤ × ℤ)) (x : LKCover P) :
    (deck P g x).1.2.1 = x.1.2.1 + ((Multiplicative.toAdd g).1 : ℂ) * (2 * Real.pi * Complex.I) :=
  rfl

/-- A covering transformation shifts the second logarithm by a multiple of `2 π i`. -/
theorem deck_logSep (g : Multiplicative (ℤ × ℤ)) (x : LKCover P) :
    (deck P g x).1.2.2 = x.1.2.2 + ((Multiplicative.toAdd g).2 : ℂ) * (2 * Real.pi * Complex.I) :=
  rfl

/-- Two points of the cover above the same configuration differ by a covering
transformation. -/
theorem exists_deck_eq (x y : LKCover P) (h : proj P x = proj P y) : ∃ g, deck P g x = y := by
  have h1 : Complex.exp y.1.2.1 = Complex.exp x.1.2.1 := by
    rw [y.2.1, x.2.1]
    exact congrArg (PairConfig.punctureProd P) h.symm
  have h2 : Complex.exp y.1.2.2 = Complex.exp x.1.2.2 := by
    rw [y.2.2, x.2.2]
    exact congrArg (PairConfig.sepSq P) h.symm
  obtain ⟨a, ha⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  obtain ⟨b, hb⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  refine ⟨Multiplicative.ofAdd (a, b), ?_⟩
  apply Subtype.ext
  refine Prod.ext h (Prod.ext ?_ ?_)
  · rw [deck_logProd, ha]
    rfl
  · rw [deck_logSep, hb]
    rfl

/-- Paths of the configuration space lift to the cover, from any point above their origin. -/
theorem exists_path_lift (γ : C(unitInterval, PairConfig P)) (x : LKCover P)
    (hx : proj P x = γ 0) :
    ∃ Γ : C(unitInterval, LKCover P), Γ 0 = x ∧ ∀ s, proj P (Γ s) = γ s := by
  obtain ⟨U, hU, hUexp, hU0⟩ := Complex.exists_continuous_log_path
    (g := fun s => PairConfig.punctureProd P (γ s))
    ((PairConfig.continuous_punctureProd P).comp γ.continuous)
    (fun s => PairConfig.punctureProd_ne_zero P _) (u := x.1.2.1)
    (by rw [x.2.1]; exact congrArg _ hx)
  obtain ⟨V, hV, hVexp, hV0⟩ := Complex.exists_continuous_log_path
    (g := fun s => PairConfig.sepSq P (γ s))
    ((PairConfig.continuous_sepSq P).comp γ.continuous)
    (fun s => PairConfig.sepSq_ne_zero P _) (u := x.1.2.2)
    (by rw [x.2.2]; exact congrArg _ hx)
  refine ⟨⟨fun s => ⟨(γ s, U s, V s), hUexp s, hVexp s⟩, ?_⟩, ?_, fun s => rfl⟩
  · exact Continuous.subtype_mk (γ.continuous.prodMk (hU.prodMk hV)) _
  · apply Subtype.ext
    exact Prod.ext hx.symm (Prod.ext hU0 hV0)

/-- A continuous function on the cover with values in the integer multiples of `2 π i` that is
invariant under the covering transformations is constant. -/
theorem eq_of_deck_invariant {g : LKCover P → ℂ} (hg : Continuous g)
    (hint : ∀ x, ∃ n : ℤ, g x = n * (2 * Real.pi * Complex.I))
    (hdeck : ∀ a x, g (deck P a x) = g x) (x : LKCover P) : g x = g (base P) := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined (proj P x) (PairConfig.base P)
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_path_lift P γ x (by simp)
  obtain ⟨a, ha⟩ := exists_deck_eq P (Γ 1) (base P) (by rw [hΓ]; simp; rfl)
  have h := Complex.eq_of_continuous_of_forall_exists_int_mul (hg.comp Γ.continuous)
    (fun t => hint (Γ t)) 0 1
  simp only [Function.comp_apply] at h
  rw [← hΓ0, h, ← hdeck a, ha]

/-- Two continuous self-maps of the cover that commute with the covering transformations, lie
above the same self-map of the configuration space and agree at the base point are equal. -/
theorem eq_of_proj_eq {F F' : LKCover P → LKCover P} (hF : Continuous F) (hF' : Continuous F')
    (hproj : ∀ x, proj P (F x) = proj P (F' x))
    (hdeck : ∀ a x, F (deck P a x) = deck P a (F x))
    (hdeck' : ∀ a x, F' (deck P a x) = deck P a (F' x))
    (hbase : F (base P) = F' (base P)) : F = F' := by
  funext x
  apply Subtype.ext
  refine Prod.ext (hproj x) (Prod.ext ?_ ?_)
  · have h := eq_of_deck_invariant P (g := fun x => (F x).1.2.1 - (F' x).1.2.1)
      (((continuous_logProd P).comp hF).sub ((continuous_logProd P).comp hF'))
      (fun x => by
        have h1 : Complex.exp (F x).1.2.1 = Complex.exp (F' x).1.2.1 := by
          rw [(F x).2.1, (F' x).2.1]
          exact congrArg (PairConfig.punctureProd P) (hproj x)
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
        exact ⟨n, by rw [hn]; ring⟩)
      (fun a x => by
        show (F (deck P a x)).1.2.1 - (F' (deck P a x)).1.2.1 = _
        rw [hdeck, hdeck', deck_logProd, deck_logProd]
        ring) x
    simp only [hbase, sub_self] at h
    exact sub_eq_zero.1 h
  · have h := eq_of_deck_invariant P (g := fun x => (F x).1.2.2 - (F' x).1.2.2)
      (((continuous_logSep P).comp hF).sub ((continuous_logSep P).comp hF'))
      (fun x => by
        have h1 : Complex.exp (F x).1.2.2 = Complex.exp (F' x).1.2.2 := by
          rw [(F x).2.2, (F' x).2.2]
          exact congrArg (PairConfig.sepSq P) (hproj x)
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
        exact ⟨n, by rw [hn]; ring⟩)
      (fun a x => by
        show (F (deck P a x)).1.2.2 - (F' (deck P a x)).1.2.2 = _
        rw [hdeck, hdeck', deck_logSep, deck_logSep]
        ring) x
    simp only [hbase, sub_self] at h
    exact sub_eq_zero.1 h

end LKCover


variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- A marked point, as a point of the closed disc. -/
def punctureIncl (p : Metric.ball (0 : ℂ) 1) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨p, Metric.ball_subset_closedBall p.2⟩

/-- Distinct marked points are distinct points of the closed disc. -/
theorem punctureIncl_injective : Function.Injective punctureIncl := fun p p' h =>
  Subtype.ext (show (p : ℂ) = p' from
    congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ)) h)

/-- A point of the closed disc is marked exactly when it is the image of a member of `P`. -/
theorem exists_punctureIncl_eq_iff (z : Metric.closedBall (0 : ℂ) 1) :
    (∃ p ∈ P, punctureIncl p = z) ↔ (z : ℂ) ∈ punctures P := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨p, hp, Subtype.ext h⟩

/-- A member of `discHomeoGroup P` permutes the marked points, so a product over the marked
points may be reindexed along it. -/
theorem prod_apply_punctureIncl (h : discHomeoGroup P) (g : Metric.closedBall (0 : ℂ) 1 → ℂ) :
    ∏ p ∈ P, g (h.1 (punctureIncl p)) = ∏ p ∈ P, g (punctureIncl p) := by
  have hQ : (P.map ⟨punctureIncl, punctureIncl_injective⟩).map h.1.toEquiv.toEmbedding =
      P.map ⟨punctureIncl, punctureIncl_injective⟩ := by
    ext z
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Homeomorph.coe_toEquiv,
      exists_exists_and_eq_and]
    rw [exists_punctureIncl_eq_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (h.2.2 _).2 ⟨p, hp, rfl⟩
    · intro hz
      have hz' : ((h.1.symm z : Metric.closedBall (0 : ℂ) 1) : ℂ) ∈ punctures P := by
        rw [← h.2.2, Homeomorph.apply_symm_apply]
        exact hz
      obtain ⟨p, hp, hpz⟩ := (exists_punctureIncl_eq_iff P _).2 hz'
      exact ⟨p, hp, by rw [hpz, Homeomorph.apply_symm_apply]⟩
  calc ∏ p ∈ P, g (h.1 (punctureIncl p))
      = ∏ z ∈ (P.map ⟨punctureIncl, punctureIncl_injective⟩).map h.1.toEquiv.toEmbedding,
          g z := by
        rw [Finset.prod_map, Finset.prod_map]
        rfl
    _ = ∏ p ∈ P, g (punctureIncl p) := by
        rw [hQ, Finset.prod_map]
        rfl

/-- The product of the differences of the two points of a configuration with the marked points,
after all of them have been moved by the stage `s` of a family `J` of maps of the disc into the
plane. -/
noncomputable def movedProd (J : unitInterval × Metric.closedBall (0 : ℂ) 1 → ℂ)
    (q : unitInterval × PairConfig P) : ℂ :=
  Quotient.lift (fun w : orderedConfig P => ∏ p ∈ P,
      ((J (q.1, w.1.1) - J (q.1, punctureIncl p)) * (J (q.1, w.1.2) - J (q.1, punctureIncl p))))
    (by
      rintro a b (hab | hab)
      · simp only [hab]
      · simp only [hab, Prod.fst_swap, Prod.snd_swap, mul_comm]) q.2

/-- The square of the difference of the two points of a configuration after they have been
moved by the stage `s` of a family `J` of maps of the disc into the plane. -/
noncomputable def movedSep (J : unitInterval × Metric.closedBall (0 : ℂ) 1 → ℂ)
    (q : unitInterval × PairConfig P) : ℂ :=
  Quotient.lift (fun w : orderedConfig P => (J (q.1, w.1.1) - J (q.1, w.1.2)) ^ 2)
    (by
      rintro a b (hab | hab)
      · simp only [hab]
      · simp only [hab, Prod.fst_swap, Prod.snd_swap]
        ring) q.2

variable {P} {J : unitInterval × Metric.closedBall (0 : ℂ) 1 → ℂ}

/-- The moved product of a continuous family is jointly continuous in the time and the
configuration. -/
theorem continuous_movedProd (hJ : Continuous J) : Continuous (movedProd P J) := by
  refine (isQuotientMap_quotient_mk' (s := swapSetoid P)).continuous_lift_prod_right ?_
  show Continuous fun q : unitInterval × orderedConfig P => ∏ p ∈ P,
      ((J (q.1, q.2.1.1) - J (q.1, punctureIncl p)) * (J (q.1, q.2.1.2) - J (q.1, punctureIncl p)))
  refine continuous_finsetProd _ fun p _ => ?_
  have h1 : Continuous fun q : unitInterval × orderedConfig P => J (q.1, q.2.1.1) :=
    hJ.comp (continuous_fst.prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
  have h2 : Continuous fun q : unitInterval × orderedConfig P => J (q.1, q.2.1.2) :=
    hJ.comp (continuous_fst.prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
  have h3 : Continuous fun q : unitInterval × orderedConfig P => J (q.1, punctureIncl p) :=
    hJ.comp (continuous_fst.prodMk continuous_const)
  exact (h1.sub h3).mul (h2.sub h3)

/-- The moved squared difference of a continuous family is jointly continuous. -/
theorem continuous_movedSep (hJ : Continuous J) : Continuous (movedSep P J) := by
  refine (isQuotientMap_quotient_mk' (s := swapSetoid P)).continuous_lift_prod_right ?_
  show Continuous fun q : unitInterval × orderedConfig P =>
    (J (q.1, q.2.1.1) - J (q.1, q.2.1.2)) ^ 2
  have h1 : Continuous fun q : unitInterval × orderedConfig P => J (q.1, q.2.1.1) :=
    hJ.comp (continuous_fst.prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
  have h2 : Continuous fun q : unitInterval × orderedConfig P => J (q.1, q.2.1.2) :=
    hJ.comp (continuous_fst.prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
  exact (h1.sub h2).pow 2

/-- The moved product of a family of injective maps does not vanish. -/
theorem movedProd_ne_zero (hinj : ∀ s, Function.Injective fun z => J (s, z))
    (q : unitInterval × PairConfig P) : movedProd P J q ≠ 0 := by
  obtain ⟨s, c⟩ := q
  induction c using Quotient.inductionOn with
  | _ w =>
    show (∏ p ∈ P, ((J (s, w.1.1) - J (s, punctureIncl p)) *
      (J (s, w.1.2) - J (s, punctureIncl p)))) ≠ 0
    refine Finset.prod_ne_zero_iff.2 fun p hp => mul_ne_zero ?_ ?_
    · exact sub_ne_zero.2 fun h => w.2.1 ⟨p, hp, (congrArg Subtype.val (hinj s h)).symm⟩
    · exact sub_ne_zero.2 fun h => w.2.2.1 ⟨p, hp, (congrArg Subtype.val (hinj s h)).symm⟩

/-- The moved squared difference of a family of injective maps does not vanish. -/
theorem movedSep_ne_zero (hinj : ∀ s, Function.Injective fun z => J (s, z))
    (q : unitInterval × PairConfig P) : movedSep P J q ≠ 0 := by
  obtain ⟨s, c⟩ := q
  induction c using Quotient.inductionOn with
  | _ w =>
    show (J (s, w.1.1) - J (s, w.1.2)) ^ 2 ≠ 0
    exact pow_ne_zero 2 (sub_ne_zero.2 fun h => w.2.2.2 (hinj s h))

/-- At a stage of the family that is a member of `discHomeoGroup P`, the moved product is the
product function of the configuration space at the image configuration. -/
theorem movedProd_eq_of_mem (s : unitInterval) (k : discHomeoGroup P)
    (hk : ∀ z, J (s, z) = k.1 z) (c : PairConfig P) :
    movedProd P J (s, c) = PairConfig.punctureProd P (PairConfig.mapFun P k c) := by
  induction c using Quotient.inductionOn with
  | _ w =>
    show (∏ p ∈ P, ((J (s, w.1.1) - J (s, punctureIncl p)) *
      (J (s, w.1.2) - J (s, punctureIncl p)))) =
      ∏ p ∈ P, ((((k.1 w.1.1 : Metric.closedBall (0 : ℂ) 1) : ℂ) - (p : ℂ)) *
        (((k.1 w.1.2 : Metric.closedBall (0 : ℂ) 1) : ℂ) - (p : ℂ)))
    simp only [hk]
    exact prod_apply_punctureIncl P k fun z =>
      (((k.1 w.1.1 : Metric.closedBall (0 : ℂ) 1) : ℂ) - (z : ℂ)) *
        (((k.1 w.1.2 : Metric.closedBall (0 : ℂ) 1) : ℂ) - (z : ℂ))

/-- At a stage of the family that is a member of `discHomeoGroup P`, the moved squared difference
is the squared difference at the image configuration. -/
theorem movedSep_eq_of_mem (s : unitInterval) (k : discHomeoGroup P)
    (hk : ∀ z, J (s, z) = k.1 z) (c : PairConfig P) :
    movedSep P J (s, c) = PairConfig.sepSq P (PairConfig.mapFun P k c) := by
  induction c using Quotient.inductionOn with
  | _ w =>
    show (J (s, w.1.1) - J (s, w.1.2)) ^ 2 =
      (((k.1 w.1.1 : Metric.closedBall (0 : ℂ) 1) : ℂ) -
        ((k.1 w.1.2 : Metric.closedBall (0 : ℂ) 1) : ℂ)) ^ 2
    simp only [hk]



/-- At a stage that is the inclusion of the disc, the moved product is the product function. -/
theorem movedProd_zero (h0 : ∀ z : Metric.closedBall (0 : ℂ) 1, J (0, z) = z)
    (c : PairConfig P) :
    movedProd P J (0, c) = PairConfig.punctureProd P c := by
  induction c using Quotient.inductionOn with
  | _ w =>
    show (∏ p ∈ P, ((J (0, w.1.1) - J (0, punctureIncl p)) *
      (J (0, w.1.2) - J (0, punctureIncl p)))) =
      ∏ p ∈ P, (((w.1.1 : ℂ) - (p : ℂ)) * ((w.1.2 : ℂ) - (p : ℂ)))
    simp only [h0]
    rfl

/-- At a stage that is the inclusion of the disc, the moved squared difference is the squared
difference. -/
theorem movedSep_zero (h0 : ∀ z : Metric.closedBall (0 : ℂ) 1, J (0, z) = z)
    (c : PairConfig P) :
    movedSep P J (0, c) = PairConfig.sepSq P c := by
  induction c using Quotient.inductionOn with
  | _ w =>
    show (J (0, w.1.1) - J (0, w.1.2)) ^ 2 = ((w.1.1 : ℂ) - (w.1.2 : ℂ)) ^ 2
    simp only [h0]

/-- Let `J` be a continuous family of injective maps of the disc into the plane, starting at the
inclusion.  The two logarithms carried by the points of the cover extend continuously along the
family, to logarithms of the moved product and of the moved squared difference, and the
extensions are shifted by the covering transformations in the same way as the logarithms
themselves. -/
theorem exists_logs_of_family (hJ : Continuous J)
    (hinj : ∀ s, Function.Injective fun z => J (s, z))
    (h0 : ∀ z : Metric.closedBall (0 : ℂ) 1, J (0, z) = z) :
    ∃ U V : unitInterval × LKCover P → ℂ, Continuous U ∧ Continuous V ∧
      (∀ s x, Complex.exp (U (s, x)) = movedProd P J (s, LKCover.proj P x)) ∧
      (∀ s x, Complex.exp (V (s, x)) = movedSep P J (s, LKCover.proj P x)) ∧
      (∀ x, U (0, x) = x.1.2.1) ∧ (∀ x, V (0, x) = x.1.2.2) ∧
      (∀ s a x, U (s, LKCover.deck P a x) =
        U (s, x) + ((Multiplicative.toAdd a).1 : ℂ) * (2 * Real.pi * Complex.I)) ∧
      ∀ s a x, V (s, LKCover.deck P a x) =
        V (s, x) + ((Multiplicative.toAdd a).2 : ℂ) * (2 * Real.pi * Complex.I) := by
  have hc : Continuous fun p : unitInterval × LKCover P => (p.1, LKCover.proj P p.2) :=
    continuous_fst.prodMk ((LKCover.continuous_proj P).comp continuous_snd)
  obtain ⟨U, hU, hUexp, hU0⟩ := Complex.exists_continuous_log_homotopy
    (G := fun p : unitInterval × LKCover P => movedProd P J (p.1, LKCover.proj P p.2))
    ((continuous_movedProd hJ).comp hc) (fun p => movedProd_ne_zero hinj _)
    (u := fun x : LKCover P => x.1.2.1) (LKCover.continuous_logProd P)
    (fun x => by rw [movedProd_zero h0]; exact x.2.1)
  obtain ⟨V, hV, hVexp, hV0⟩ := Complex.exists_continuous_log_homotopy
    (G := fun p : unitInterval × LKCover P => movedSep P J (p.1, LKCover.proj P p.2))
    ((continuous_movedSep hJ).comp hc) (fun p => movedSep_ne_zero hinj _)
    (u := fun x : LKCover P => x.1.2.2) (LKCover.continuous_logSep P)
    (fun x => by rw [movedSep_zero h0]; exact x.2.2)
  refine ⟨U, V, hU, hV, fun s x => hUexp (s, x), fun s x => hVexp (s, x), hU0, hV0, ?_, ?_⟩
  · intro s a x
    have hg : Continuous fun r : unitInterval => U (r, LKCover.deck P a x) - U (r, x) -
        ((Multiplicative.toAdd a).1 : ℂ) * (2 * Real.pi * Complex.I) :=
      ((hU.comp (continuous_id.prodMk continuous_const)).sub
        (hU.comp (continuous_id.prodMk continuous_const))).sub continuous_const
    have hint : ∀ r : unitInterval, ∃ n : ℤ, U (r, LKCover.deck P a x) - U (r, x) -
        ((Multiplicative.toAdd a).1 : ℂ) * (2 * Real.pi * Complex.I) =
          n * (2 * Real.pi * Complex.I) := by
      intro r
      have h1 : Complex.exp (U (r, LKCover.deck P a x)) = Complex.exp (U (r, x)) := by
        rw [hUexp (r, _), hUexp (r, _)]
        rfl
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      exact ⟨n - (Multiplicative.toAdd a).1, by rw [hn]; push_cast; ring⟩
    have h := Complex.eq_of_continuous_of_forall_exists_int_mul hg hint s 0
    simp only [hU0] at h
    linear_combination h + LKCover.deck_logProd P a x
  · intro s a x
    have hg : Continuous fun r : unitInterval => V (r, LKCover.deck P a x) - V (r, x) -
        ((Multiplicative.toAdd a).2 : ℂ) * (2 * Real.pi * Complex.I) :=
      ((hV.comp (continuous_id.prodMk continuous_const)).sub
        (hV.comp (continuous_id.prodMk continuous_const))).sub continuous_const
    have hint : ∀ r : unitInterval, ∃ n : ℤ, V (r, LKCover.deck P a x) - V (r, x) -
        ((Multiplicative.toAdd a).2 : ℂ) * (2 * Real.pi * Complex.I) =
          n * (2 * Real.pi * Complex.I) := by
      intro r
      have h1 : Complex.exp (V (r, LKCover.deck P a x)) = Complex.exp (V (r, x)) := by
        rw [hVexp (r, _), hVexp (r, _)]
        rfl
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      exact ⟨n - (Multiplicative.toAdd a).2, by rw [hn]; push_cast; ring⟩
    have h := Complex.eq_of_continuous_of_forall_exists_int_mul hg hint s 0
    simp only [hV0] at h
    linear_combination h + LKCover.deck_logSep P a x


variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The members of `discHomeoGroup P` fix the base point of the configuration space. -/
theorem PairConfig.map_base (h : discHomeoGroup P) :
    PairConfig.map P h (PairConfig.base P) = PairConfig.base P := by
  refine Quotient.sound (Or.inl ?_)
  exact Prod.ext (h.2.1 _ norm_baseWest) (h.2.1 _ norm_baseEast)

namespace LKCover

/-- **Existence of the lift.**  The action on the configuration space of a member `h` of
`discHomeoGroup P` is covered by a continuous self-map of the cover that commutes with the
covering transformations and fixes the base point.  The proof deforms `h` to the identity by
the Alexander trick (through homeomorphisms that move the marked points) and continues the two
logarithms along the deformation. -/
theorem exists_lift (h : discHomeoGroup P) :
    ∃ F : LKCover P → LKCover P, Continuous F ∧
      (∀ x, proj P (F x) = PairConfig.map P h (proj P x)) ∧
      (∀ a x, F (deck P a x) = deck P a (F x)) ∧ F (base P) = base P := by
  obtain ⟨A, hA0, hA1, hAhomeo, -⟩ :=
    Homeomorph.exists_isotopy_of_forall_norm_eq_one h.1 h.2.1
  let J : unitInterval × Metric.closedBall (0 : ℂ) 1 → ℂ := fun q => (A q : ℂ)
  have hJ : Continuous J := continuous_subtype_val.comp A.continuous
  have hinj : ∀ s, Function.Injective fun z => J (s, z) := fun s z z' hzz' =>
    (hAhomeo s).injective (Subtype.ext hzz')
  have h0 : ∀ z : Metric.closedBall (0 : ℂ) 1, J (0, z) = z := fun z =>
    congrArg Subtype.val (hA0 z)
  have h1 : ∀ z, J (1, z) = h.1 z := fun z => congrArg Subtype.val (hA1 z)
  obtain ⟨U, V, hU, hV, hUexp, hVexp, -, -, hUdeck, hVdeck⟩ := exists_logs_of_family hJ hinj h0
  have hUexp' : ∀ x, Complex.exp (U (1, x)) =
      PairConfig.punctureProd P (PairConfig.map P h (proj P x)) := fun x => by
    rw [hUexp, movedProd_eq_of_mem 1 h h1]
    rfl
  have hVexp' : ∀ x, Complex.exp (V (1, x)) =
      PairConfig.sepSq P (PairConfig.map P h (proj P x)) := fun x => by
    rw [hVexp, movedSep_eq_of_mem 1 h h1]
    rfl
  have hκa : Complex.exp (U (1, base P) - (base P).1.2.1) = 1 := by
    rw [Complex.exp_sub, hUexp', (base P).2.1]
    show PairConfig.punctureProd P (PairConfig.map P h (PairConfig.base P)) /
      PairConfig.punctureProd P (PairConfig.base P) = 1
    rw [PairConfig.map_base, div_self (PairConfig.punctureProd_ne_zero P _)]
  have hκb : Complex.exp (V (1, base P) - (base P).1.2.2) = 1 := by
    rw [Complex.exp_sub, hVexp', (base P).2.2]
    show PairConfig.sepSq P (PairConfig.map P h (PairConfig.base P)) /
      PairConfig.sepSq P (PairConfig.base P) = 1
    rw [PairConfig.map_base, div_self (PairConfig.sepSq_ne_zero P _)]
  refine ⟨fun x => ⟨(PairConfig.map P h (proj P x), U (1, x) - (U (1, base P) - (base P).1.2.1),
      V (1, x) - (V (1, base P) - (base P).1.2.2)), ?_, ?_⟩, ?_, fun x => rfl, ?_, ?_⟩
  · show Complex.exp (U (1, x) - (U (1, base P) - (base P).1.2.1)) = _
    rw [Complex.exp_sub, hκa, div_one, hUexp']
  · show Complex.exp (V (1, x) - (V (1, base P) - (base P).1.2.2)) = _
    rw [Complex.exp_sub, hκb, div_one, hVexp']
  · refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun x : LKCover P => ((1 : unitInterval), x) :=
      continuous_const.prodMk continuous_id
    exact (((PairConfig.map P h).continuous.comp (continuous_proj P)).prodMk
      (((hU.comp hc).sub continuous_const).prodMk ((hV.comp hc).sub continuous_const)))
  · intro a x
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show U (1, deck P a x) - (U (1, base P) - (base P).1.2.1) =
        U (1, x) - (U (1, base P) - (base P).1.2.1) +
          ((Multiplicative.toAdd a).1 : ℂ) * (2 * Real.pi * Complex.I)
      rw [hUdeck]
      ring
    · show V (1, deck P a x) - (V (1, base P) - (base P).1.2.2) =
        V (1, x) - (V (1, base P) - (base P).1.2.2) +
          ((Multiplicative.toAdd a).2 : ℂ) * (2 * Real.pi * Complex.I)
      rw [hVdeck]
      ring
  · apply Subtype.ext
    refine Prod.ext (PairConfig.map_base P h) (Prod.ext ?_ ?_)
    · show U (1, base P) - (U (1, base P) - (base P).1.2.1) = (base P).1.2.1
      ring
    · show V (1, base P) - (V (1, base P) - (base P).1.2.2) = (base P).1.2.2
      ring

/-- **Isotopies lift to homotopies.**  If the member `h` of `discHomeoGroup P` is joined to the
identity by an isotopy through the group, there is a homotopy of self-maps of the cover from the
identity to a self-map that covers the action of `h`, commutes with the covering
transformations and fixes the base point. -/
theorem exists_homotopy_of_isotopicThrough (h : discHomeoGroup P)
    (hiso : Homeomorph.IsotopicThrough (discHomeoGroup P) 1 h.1) :
    ∃ Φ : unitInterval × LKCover P → LKCover P, Continuous Φ ∧ (∀ x, Φ (0, x) = x) ∧
      (∀ x, proj P (Φ (1, x)) = PairConfig.map P h (proj P x)) ∧
      (∀ a x, Φ (1, deck P a x) = deck P a (Φ (1, x))) ∧ Φ (1, base P) = base P := by
  obtain ⟨F, hF0, hF1, hFmem⟩ := Homeomorph.isotopicThrough_iff.1 hiso
  choose k hk hkF using hFmem
  let K : unitInterval → discHomeoGroup P := fun s => ⟨k s, hk s⟩
  have hK0 : K 0 = 1 := Subtype.ext (Homeomorph.ext fun z => (hkF 0 z).trans (hF0 z))
  have hK1 : K 1 = h := Subtype.ext (Homeomorph.ext fun z => (hkF 1 z).trans (hF1 z))
  let J : unitInterval × Metric.closedBall (0 : ℂ) 1 → ℂ := fun q => (F q : ℂ)
  have hJ : Continuous J := continuous_subtype_val.comp F.continuous
  have hJK : ∀ s z, J (s, z) = (K s).1 z := fun s z => congrArg Subtype.val (hkF s z).symm
  have hinj : ∀ s, Function.Injective fun z => J (s, z) := fun s z z' hzz' => by
    have h' : (K s).1 z = (K s).1 z' := Subtype.ext (by rw [← hJK, ← hJK]; exact hzz')
    exact (K s).1.injective h'
  have h0 : ∀ z : Metric.closedBall (0 : ℂ) 1, J (0, z) = z := fun z =>
    congrArg Subtype.val (hF0 z)
  obtain ⟨U, V, hU, hV, hUexp, hVexp, hU0, hV0, hUdeck, hVdeck⟩ :=
    exists_logs_of_family hJ hinj h0
  have hUexp' : ∀ s x, Complex.exp (U (s, x)) =
      PairConfig.punctureProd P (PairConfig.mapFun P (K s) (proj P x)) := fun s x => by
    rw [hUexp, movedProd_eq_of_mem s (K s) (hJK s)]
  have hVexp' : ∀ s x, Complex.exp (V (s, x)) =
      PairConfig.sepSq P (PairConfig.mapFun P (K s) (proj P x)) := fun s x => by
    rw [hVexp, movedSep_eq_of_mem s (K s) (hJK s)]
  -- the action of the stages on the configuration space is jointly continuous
  have hG : Continuous fun r : unitInterval × PairConfig P => PairConfig.mapFun P (K r.1) r.2 := by
    refine (isQuotientMap_quotient_mk' (s := swapSetoid P)).continuous_lift_prod_right ?_
    show Continuous fun r : unitInterval × orderedConfig P =>
      Quotient.mk (swapSetoid P) (orderedConfigMap P (K r.1) r.2)
    refine continuous_quotient_mk'.comp ?_
    unfold orderedConfigMap
    refine Continuous.subtype_mk ?_ _
    have h1 : (fun r : unitInterval × orderedConfig P => ((K r.1).1 r.2.1.1, (K r.1).1 r.2.1.2)) =
        fun r => (F (r.1, r.2.1.1), F (r.1, r.2.1.2)) := by
      funext r
      exact Prod.ext (hkF r.1 _) (hkF r.1 _)
    rw [h1]
    have hc1 : Continuous fun r : unitInterval × orderedConfig P => (r.1, r.2.1.1) :=
      continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    have hc2 : Continuous fun r : unitInterval × orderedConfig P => (r.1, r.2.1.2) :=
      continuous_fst.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    exact (F.continuous.comp hc1).prodMk (F.continuous.comp hc2)
  -- along the isotopy the logarithms above the base point do not move
  have hUbase : U (1, base P) = (base P).1.2.1 := by
    have hg : Continuous fun r : unitInterval => U (r, base P) - (base P).1.2.1 :=
      (hU.comp (continuous_id.prodMk continuous_const)).sub continuous_const
    have hint : ∀ r : unitInterval, ∃ n : ℤ, U (r, base P) - (base P).1.2.1 =
        n * (2 * Real.pi * Complex.I) := by
      intro r
      have h1 : Complex.exp (U (r, base P)) = Complex.exp (base P).1.2.1 := by
        rw [hUexp', (base P).2.1]
        exact congrArg (PairConfig.punctureProd P) (PairConfig.map_base P (K r))
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      exact ⟨n, by rw [hn]; ring⟩
    have h := Complex.eq_of_continuous_of_forall_exists_int_mul hg hint 1 0
    simp only [hU0, sub_self] at h
    exact sub_eq_zero.1 h
  have hVbase : V (1, base P) = (base P).1.2.2 := by
    have hg : Continuous fun r : unitInterval => V (r, base P) - (base P).1.2.2 :=
      (hV.comp (continuous_id.prodMk continuous_const)).sub continuous_const
    have hint : ∀ r : unitInterval, ∃ n : ℤ, V (r, base P) - (base P).1.2.2 =
        n * (2 * Real.pi * Complex.I) := by
      intro r
      have h1 : Complex.exp (V (r, base P)) = Complex.exp (base P).1.2.2 := by
        rw [hVexp', (base P).2.2]
        exact congrArg (PairConfig.sepSq P) (PairConfig.map_base P (K r))
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      exact ⟨n, by rw [hn]; ring⟩
    have h := Complex.eq_of_continuous_of_forall_exists_int_mul hg hint 1 0
    simp only [hV0, sub_self] at h
    exact sub_eq_zero.1 h
  refine ⟨fun q => ⟨(PairConfig.mapFun P (K q.1) (proj P q.2), U q, V q), hUexp' q.1 q.2,
    hVexp' q.1 q.2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun q : unitInterval × LKCover P => (q.1, proj P q.2) :=
      continuous_fst.prodMk ((continuous_proj P).comp continuous_snd)
    exact (hG.comp hc).prodMk (hU.prodMk hV)
  · intro x
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext (hU0 x) (hV0 x))
    show PairConfig.mapFun P (K 0) (proj P x) = proj P x
    rw [hK0, PairConfig.mapFun_one]
  · intro x
    show PairConfig.mapFun P (K 1) (proj P x) = _
    rw [hK1]
    rfl
  · intro a x
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext (hUdeck 1 a x) (hVdeck 1 a x))
  · apply Subtype.ext
    exact Prod.ext (PairConfig.map_base P (K 1)) (Prod.ext hUbase hVbase)

end LKCover

end Braid
