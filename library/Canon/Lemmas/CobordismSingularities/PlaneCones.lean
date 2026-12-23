import Canon.Lemmas.CobordismSingularities.Coordinates
import Canon.Lemmas.CobordismSingularities.PlaneChange

/-!
# The cones of a bordism moved in a plane

A bordism with singularities that is moved in the plane of a radial coordinate and a time
(`PlaneChange.lean`) is a product with cones near its strata of higher codimension, as before.

## Main results

* `CobordismSingularities.SingularityShape.Tuple.hasCones_planeGraph`
-/

open Function HigherBord
open scoped ContDiff Topology

namespace CobordismSingularities

variable {n k l m : ℕ} {K : Fin n → ℕ} {e : Fin n} {g : ℝ × ℝ × (Fin (l + 1) → ℝ) → ℝ × ℝ} {t₀ : ℝ}
  {I J : ∀ d, IntSimplex (K d) l}

/-- Near radial coordinate zero a change of the plane keeps the radial coordinate of a point and of
a vector, and the time changes as it does at zero. -/
theorem IsPlaneChange.exists_near_zero (h : IsPlaneChange e g t₀ I J) :
    ∃ ε > 0, ∀ (x t : ℝ) (s : Fin (l + 1) → ℝ), |x| < ε → g (x, t, s) = (x, (g (0, t, s)).2) ∧
      ∀ v w : ℝ, fderiv ℝ g (x, t, s) (v, w, 0) = (v, (fderiv ℝ g (0, t, s) (0, w, 0)).2) := by
  obtain ⟨ε, hε, hnear⟩ := h.near_zero
  refine ⟨ε, hε, fun x t s hx => ⟨hnear x t s hx, fun v w => ?_⟩⟩
  have heq : g =ᶠ[𝓝 (x, t, s)] fun q => (q.1, (g (0, q.2)).2) := by
    filter_upwards [(isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds
      (show |(x, t, s).1| < ε from hx)] with q hq
    exact hnear q.1 q.2.1 q.2.2 hq
  have hd : HasFDerivAt g (fderiv ℝ g (0, t, s)) (0, t, s) :=
    (h.smooth.differentiable (by simp) _).hasFDerivAt
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × (Fin (l + 1) → ℝ) => ((0 : ℝ), q.2))
      ((0 : ℝ × ℝ × (Fin (l + 1) → ℝ) →L[ℝ] ℝ).prod (.snd ℝ ℝ _)) (x, t, s) :=
    (hasFDerivAt_const 0 _).prodMk hasFDerivAt_snd
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × (Fin (l + 1) → ℝ) => (g (0, q.2)).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((fderiv ℝ g (0, t, s)).comp
        ((0 : ℝ × ℝ × (Fin (l + 1) → ℝ) →L[ℝ] ℝ).prod (.snd ℝ ℝ _)))) (x, t, s) :=
    hasFDerivAt_snd.comp (x, t, s) (hd.comp (x, t, s) h1)
  rw [heq.fderiv_eq, (hasFDerivAt_fst.prodMk h2).fderiv]
  simp

/-- Only radial coordinate zero has the old value zero. -/
theorem IsPlaneChange.eq_zero (h : IsPlaneChange e g t₀ I J) {x t : ℝ} {s : ExtSimplex l}
    (h₀ : (J e).a 0 s < t) (h₁ : t < (J e).b (Fin.last _) s) (ht : t₀ ≤ (g (x, t, s.1)).2)
    (hx : (g (x, t, s.1)).1 = 0) : x = 0 := by
  have hs := h.symm x t s.1
  refine le_antisymm ?_ (h.nonneg x t s h₀ h₁ ht hx.ge)
  have := h.nonneg (-x) t s h₀ h₁ (by rw [hs]; exact ht) (by rw [hs, hx]; simp)
  linarith

/-- A link of codimension `a + 1` leaves the radial coordinates of the codimensions from `a + 1` on
free. -/
theorem linkEmb_radialCoord {a i : Fin k} (h : a ≤ i) (v : ℕ → ℝ) :
    linkEmb k a v (radialCoord k i) = 0 := by
  have hi := i.isLt
  have ha : (a : ℕ) ≤ i := h
  refine linkEmb_eq_zero (fun q => ?_) v
  unfold linkCoord radialCoord
  split <;> omega

/-- A triple whose point and whose vector have in the plane the values of `g` and of its derivative at
given numbers is the moved one of the triple with these numbers. -/
theorem planeGraph_eq {F B : Type} {E : B → Type} {c : ℕ} {z : GraphInf F E n l}
    {t : (Fin n → ℝ) × ExtSimplex l} {w : Fin n → ℝ} {x v : ℝ} (hs : t.2 = z.1.1.2.2)
    (ht : ∀ d ≠ e, t.1 d = z.1.1.2.1 d) (hw : ∀ d ≠ e, w d = z.1.2.2 d)
    (hx : g (x, t.1 e, t.2.1) = (z.1.1.1 c, z.1.1.2.1 e))
    (hv : fderiv ℝ g (x, t.1 e, t.2.1) (v, w e, 0) = (z.1.2.1 c, z.1.2.2 e)) :
    planeGraph c e g (((update z.1.1.1 c x, t), (update z.1.2.1 c v, w)), z.2) = z := by
  have hp : planePoint c e ((update z.1.1.1 c x, t) : TotalInf n l) = (x, t.1 e, t.2.1) := by
    simp [planePoint]
  simp only [planeGraph, hp, hx, update_self, hv, update_idem, update_eq_self]
  refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext ?_ hs)) (Prod.ext rfl ?_)) rfl
  · exact funext fun d => by
      by_cases hd : d = e
      · subst hd
        simp
      · simp [update_of_ne hd, ht d hd]
  · exact funext fun d => by
      by_cases hd : d = e
      · subst hd
        simp
      · simp [update_of_ne hd, hw d hd]

variable {X : SingularityShape n k}

/-- A bordism moved in the plane of a radial coordinate and a time is a product with the cones on
the links near its strata of higher codimension. -/
theorem SingularityShape.Tuple.hasCones_planeGraph (p : X.Tuple m K l) {i : Fin k}
    (hg : IsPlaneChange e g t₀ p.1.1 J) (ht₀ : ∀ j β, ∀ z ∈ p.1.2 j β, t₀ ≤ z.1.1.2.1 e)
    (htop : ∀ j, i.succ < j → ∀ β, p.1.2 j β = ∅)
    (hcones : ∀ (a : Fin k) (j : Fin ((a : ℕ) + 1)), ∃ ε > 0, ∀ β,
      ∀ z : X.Graph (j.castLE (Nat.succ_le_succ a.isLt.le)) l, z.1.1.1 (radialCoord k a) < ε →
        (z ∈ p.1.2 (j.castLE (Nat.succ_le_succ a.isLt.le)) β ↔
          z ∈ X.coneGraph a j (p.1.2 a.succ β))) :
    X.HasCones J fun j β =>
      {z | z.1.1.2 ∈ boxFamily J ∧ planeGraph (radialCoord k i) e g z ∈ p.1.2 j β} := by
  have hinj : ∀ a : Fin k, radialCoord k a = radialCoord k i → a = i := fun a h => by
    have := a.isLt
    have := i.isLt
    unfold radialCoord at h
    exact Fin.ext (by omega)
  obtain ⟨δ, hδ, hnear⟩ := hg.exists_near_zero
  -- the coordinates of the strata
  have hzero : ∀ (j : Fin (k + 1)) (β : Fin m) (z : X.Graph j l), z.1.1.2 ∈ boxFamily J →
      planeGraph (radialCoord k i) e g z ∈ p.1.2 j β →
      ∀ q ∉ stratumCoords k (j : ℕ), z.1.1.1 q = 0 ∧ z.1.2.1 q = 0 := by
    intro j β z hbox hz q hq
    have h := p.2.2.1 j β _ hz q hq
    by_cases hqc : q = radialCoord k i
    · subst hqc
      simp only [planeGraph, update_self] at h
      have hx : z.1.1.1 (radialCoord k i) = 0 :=
        hg.eq_zero (hbox e).1 (hbox e).2 (by
          have h' := ht₀ j β _ hz
          simp only [planeGraph, update_self, planePoint] at h'
          exact h') h.1
      refine ⟨hx, ?_⟩
      have h2 := h.2
      rw [planePoint, (hnear _ _ _ (by rw [hx, abs_zero]; exact hδ)).2] at h2
      exact h2
    · simpa only [planeGraph, update_of_ne hqc] using h
  refine ⟨fun j β z hz => hzero j β z hz.1 hz.2, fun a j β => ?_⟩
  obtain ⟨ε, hε, hcone⟩ := hcones a j
  refine ⟨fun _ => min ε δ, continuousOn_const, fun _ _ => lt_min hε hδ, fun z hz => ?_⟩
  rcases lt_trichotomy a i with ha | rfl | ha
  · have hne : radialCoord k a ≠ radialCoord k i := fun h => ha.ne (hinj a h)
    rw [Set.mem_ofPred_eq, hcone β _ (by
      simpa only [planeGraph, update_of_ne hne] using hz.trans_le (min_le_left _ _))]
    have hemb := linkEmb_radialCoord ha.le
    constructor
    · rintro ⟨hbox, zS, hS, zE, hE, α, b, hα, h1, h2, h3, h4⟩
      have h1t := congrArg Prod.snd h1
      have h2t := congrArg Prod.snd h2
      have h1x := fun q => congrFun (congrArg Prod.fst h1) q
      have h2x := fun q => congrFun (congrArg Prod.fst h2) q
      have h1c := h1x (radialCoord k i)
      have h2c := h2x (radialCoord k i)
      simp only [planeGraph, update_self, Pi.add_apply, Pi.single_eq_of_ne hne.symm, hemb,
        zero_add] at h1c h2c
      refine ⟨(((update zS.1.1.1 (radialCoord k i) (z.1.1.1 (radialCoord k i)), z.1.1.2),
        (update zS.1.2.1 (radialCoord k i) (z.1.2.1 (radialCoord k i)), z.1.2.2)), zS.2),
        ⟨hbox, ?_⟩, zE, hE, α, b, hα, Prod.ext (funext fun q => ?_) rfl,
        Prod.ext (funext fun q => ?_) rfl, h3, h4⟩
      · refine Set.mem_of_eq_of_mem (planeGraph_eq ?_ (fun d hd => ?_) (fun d hd => ?_)
          (Prod.ext h1c ?_) (Prod.ext h2c ?_)) hS
        · exact (congrArg Prod.snd h1t :)
        · simpa [planeGraph, hd] using congrFun (congrArg Prod.fst h1t) d
        · simpa [planeGraph, hd] using congrFun h2t d
        · simpa [planeGraph, planePoint] using congrFun (congrArg Prod.fst h1t) e
        · simpa [planeGraph, planePoint] using congrFun h2t e
      · by_cases hq : q = radialCoord k i
        · subst hq
          simp [Pi.single_eq_of_ne hne.symm, hemb]
        · simpa [planeGraph, hq] using h1x q
      · by_cases hq : q = radialCoord k i
        · subst hq
          simp [Pi.single_eq_of_ne hne.symm, hemb]
        · simpa [planeGraph, hq] using h2x q
    · rintro ⟨zS, ⟨hbox, hS⟩, zE, hE, α, b, hα, h1, h2, h3, h4⟩
      have h1t : z.1.1.2 = zS.1.1.2 := by simpa using congrArg Prod.snd h1
      have h2t : z.1.2.2 = zS.1.2.2 := by simpa using congrArg Prod.snd h2
      have h1x := fun q => congrFun (congrArg Prod.fst h1) q
      have h2x := fun q => congrFun (congrArg Prod.fst h2) q
      have h1c : z.1.1.1 (radialCoord k i) = zS.1.1.1 (radialCoord k i) := by
        simpa [Pi.single_eq_of_ne hne.symm, hemb] using h1x (radialCoord k i)
      have h2c : z.1.2.1 (radialCoord k i) = zS.1.2.1 (radialCoord k i) := by
        simpa [Pi.single_eq_of_ne hne.symm, hemb] using h2x (radialCoord k i)
      have hg₀ : (g (0, z.1.1.2.1 e, z.1.1.2.2.1)).1 = 0 :=
        congrArg Prod.fst (hnear 0 _ _ (by rw [abs_zero]; exact hδ)).1
      have hd₀ : (fderiv ℝ g (0, z.1.1.2.1 e, z.1.1.2.2.1) (0, z.1.2.2 e, 0)).1 = 0 :=
        congrArg Prod.fst ((hnear 0 _ _ (by rw [abs_zero]; exact hδ)).2 0 _)
      refine ⟨h1t ▸ hbox, _, hS, zE, hE, α, b, hα, Prod.ext (funext fun q => ?_) ?_,
        Prod.ext (funext fun q => ?_) ?_, h3, h4⟩
      · by_cases hq : q = radialCoord k i
        · subst hq
          simp [planeGraph, planePoint, Pi.single_eq_of_ne hne.symm, hemb, h1c, h1t]
        · simpa [planeGraph, hq] using h1x q
      · simp [planeGraph, planePoint, h1c, h1t]
      · by_cases hq : q = radialCoord k i
        · subst hq
          simp [planeGraph, planePoint, Pi.single_eq_of_ne hne.symm, hemb, h1c, h1t, h2c, h2t]
        · simpa [planeGraph, hq] using h2x q
      · simp [planeGraph, planePoint, h1c, h1t, h2c, h2t]
  · have hemb := linkEmb_radialCoord (le_refl a)
    have haS : radialCoord k a ∉ stratumCoords k (a.succ : ℕ) := by
      have := a.isLt
      simp only [stratumCoords, radialCoord, Fin.val_succ]
      rintro (h | h)
      · exact absurd h (lt_irrefl _)
      · exact absurd h.1 (by omega)
    constructor
    · rintro ⟨hbox, hz'⟩
      have hx₀ : 0 ≤ (g (planePoint (radialCoord k a) e z.1.1)).1 := by
        by_contra! h
        obtain ⟨zS, hS, zE, -, α, b, hα, h1, -⟩ := (hcone β _ (by
          simpa [planeGraph] using h.trans hε)).1 hz'
        have h1c := congrFun (congrArg Prod.fst h1) (radialCoord k a)
        simp only [planeGraph, update_self, Pi.add_apply, Pi.single_eq_same, hemb, add_zero,
          (p.2.2.1 a.succ β zS hS _ haS).1] at h1c
        exact absurd (h1c ▸ hα) (not_le.2 h)
      have ht := ht₀ _ β _ hz'
      simp only [planeGraph, update_self] at ht
      have hx : 0 ≤ z.1.1.1 (radialCoord k a) := hg.nonneg _ _ _ (hbox e).1 (hbox e).2 ht hx₀
      obtain ⟨hg₁, hd₁⟩ := hnear _ (z.1.1.2.1 e) z.1.1.2.2.1
        ((abs_of_nonneg hx).trans_lt (hz.trans_le (min_le_right _ _)))
      obtain ⟨zS, hS, zE, hE, α, b, hα, h1, h2, h3, h4⟩ := (hcone β _ (by
        simpa [planeGraph, planePoint, hg₁] using hz.trans_le (min_le_left _ _))).1 hz'
      obtain ⟨hS₁, hS₂⟩ := p.2.2.1 a.succ β zS hS _ haS
      have hu₁ : update zS.1.1.1 (radialCoord k a) 0 = zS.1.1.1 := update_eq_self_iff.2 hS₁.symm
      have hu₂ : update zS.1.2.1 (radialCoord k a) 0 = zS.1.2.1 := update_eq_self_iff.2 hS₂.symm
      have h1t := congrArg Prod.snd h1
      have h2t := congrArg Prod.snd h2
      have h1x := fun q => congrFun (congrArg Prod.fst h1) q
      have h2x := fun q => congrFun (congrArg Prod.fst h2) q
      have hg₀ := (hnear 0 (z.1.1.2.1 e) z.1.1.2.2.1 (by rw [abs_zero]; exact hδ)).1
      have hd₀ := (hnear 0 (z.1.1.2.1 e) z.1.1.2.2.1 (by rw [abs_zero]; exact hδ)).2
      refine ⟨(((update zS.1.1.1 (radialCoord k a) 0, z.1.1.2),
        (update zS.1.2.1 (radialCoord k a) 0, z.1.2.2)), zS.2), ⟨hbox, ?_⟩, zE, hE, α, b, hα,
        Prod.ext (funext fun q => ?_) rfl, Prod.ext (funext fun q => ?_) rfl, h3, h4⟩
      · refine Set.mem_of_eq_of_mem (planeGraph_eq ?_ (fun d hd => ?_) (fun d hd => ?_)
          (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) hS
        · exact (congrArg Prod.snd h1t :)
        · simpa [planeGraph, hd] using congrFun (congrArg Prod.fst h1t) d
        · simpa [planeGraph, hd] using congrFun h2t d
        · rw [hg₀, hS₁]
        · simpa [planeGraph, planePoint, hg₁] using congrFun (congrArg Prod.fst h1t) e
        · rw [hd₀, hS₂]
        · simpa [planeGraph, planePoint, hd₁] using congrFun h2t e
      · simpa [planeGraph, planePoint, hg₁, hu₁] using h1x q
      · simpa [planeGraph, planePoint, hd₁, hu₂] using h2x q
    · rintro ⟨zS, ⟨hbox, hS⟩, zE, hE, α, b, hα, h1, h2, h3, h4⟩
      obtain ⟨hS₁, hS₂⟩ := hzero a.succ β zS hbox hS _ haS
      have hu₁ : update zS.1.1.1 (radialCoord k a) 0 = zS.1.1.1 := update_eq_self_iff.2 hS₁.symm
      have hu₂ : update zS.1.2.1 (radialCoord k a) 0 = zS.1.2.1 := update_eq_self_iff.2 hS₂.symm
      have h1t : z.1.1.2 = zS.1.1.2 := by simpa using congrArg Prod.snd h1
      have h2t : z.1.2.2 = zS.1.2.2 := by simpa using congrArg Prod.snd h2
      have h1x := fun q => congrFun (congrArg Prod.fst h1) q
      have h2x := fun q => congrFun (congrArg Prod.fst h2) q
      have h1c : z.1.1.1 (radialCoord k a) = α := by simpa [hemb, hS₁] using h1x (radialCoord k a)
      have h2c : z.1.2.1 (radialCoord k a) = b := by simpa [hemb, hS₂] using h2x (radialCoord k a)
      obtain ⟨hg₁, hd₁⟩ := hnear _ (z.1.1.2.1 e) z.1.1.2.2.1
        ((abs_of_nonneg (h1c.symm ▸ hα)).trans_lt (hz.trans_le (min_le_right _ _)))
      have hg₀ := (hnear 0 (z.1.1.2.1 e) z.1.1.2.2.1 (by rw [abs_zero]; exact hδ)).1
      have hd₀ := (hnear 0 (z.1.1.2.1 e) z.1.1.2.2.1 (by rw [abs_zero]; exact hδ)).2
      have hg₀ : (g (0, z.1.1.2.1 e, z.1.1.2.2.1)).1 = 0 :=
        congrArg Prod.fst (hnear 0 _ _ (by rw [abs_zero]; exact hδ)).1
      have hd₀ : (fderiv ℝ g (0, z.1.1.2.1 e, z.1.1.2.2.1) (0, z.1.2.2 e, 0)).1 = 0 :=
        congrArg Prod.fst ((hnear 0 _ _ (by rw [abs_zero]; exact hδ)).2 0 _)
      refine ⟨h1t ▸ hbox, (hcone β _ (by
        simpa [planeGraph, planePoint, hg₁] using hz.trans_le (min_le_left _ _))).2
          ⟨_, hS, zE, hE, α, b, hα, Prod.ext (funext fun q => ?_) ?_,
            Prod.ext (funext fun q => ?_) ?_, h3, h4⟩⟩
      · simpa [planeGraph, planePoint, hg₁, hS₁, ← h1t, hg₀, hu₁] using h1x q
      · simp [planeGraph, planePoint, hg₁, hS₁, ← h1t]
      · simpa [planeGraph, planePoint, hd₁, hS₁, hS₂, ← h1t, ← h2t, hd₀, hu₂] using h2x q
      · simp [planeGraph, planePoint, hd₁, hS₁, hS₂, ← h1t, ← h2t]
  · have hempty : p.1.2 a.succ β = ∅ := htop _ (Fin.succ_lt_succ_iff.2 ha) β
    have hne : radialCoord k a ≠ radialCoord k i := fun h => ha.ne' (hinj a h)
    constructor
    · rintro ⟨-, hz'⟩
      obtain ⟨zS, hS, -⟩ := (hcone β _ (by
        simpa only [planeGraph, update_of_ne hne] using hz.trans_le (min_le_left _ _))).1 hz'
      exact absurd (hempty ▸ hS) (Set.notMem_empty _)
    · rintro ⟨zS, ⟨-, hS⟩, -⟩
      exact absurd (hempty ▸ hS) (Set.notMem_empty _)

end CobordismSingularities
