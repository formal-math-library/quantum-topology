import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Signs
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.StarCover
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Straightened
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.TiltHomotopy
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.SweepChain

/-!
# Star families deform to those of the class before the pair

Let moving intervals squeeze the families with a chart to straight cuts, and let the data of the
cuts deform, naturally in the simplices, to pair data with the same intervals and critical values.
After the squeeze and the move to standard positions, these deformations and the tilt end at
families without critical points and keep such families.  For both signs there is a deformation of
the data.  In the presence of a chart the class before the pair consists of the families without
critical points, so its part among the families with a chart includes by a weak equivalence.

## Main results

* `CobordismLow.Sites.starPart_inf_minimumSub`, `starPart_inf_birthSub`: with a chart the class
  before the pair has no critical points.
* `CobordismLow.Sites.IsSqueezing.isWeakEquivalence_homOfLE_noCritical`: the inclusion, given a
  deformation of the data.
* `CobordismLow.Sites.IsSqueezing.isWeakEquivalence_homOfLE_minimum`: for sign one, by the
  contraction of the frames onto the rotated ones.
* `CobordismLow.Sites.IsSqueezing.isWeakEquivalence_homOfLE_birth`: for sign minus one, by the
  move onto the four frames.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed
open CobordismLow.DimensionTwo.Generation (noCriticalSub minimumSub birthSub)
open CobordismLow.Opens (fieldBord)
open scoped unitInterval

noncomputable section

namespace CobordismLow.Sites

variable {d : Local.Index 2}

/-- A part of the families with a chart in whose classes the fold has no critical point consists
of those without critical points. -/
theorem starPart_inf_criticalSub {ε : ℝ} {Q : CriticalData → Prop} (hQ : IsKernelDetermined Q)
    (hbirth : ∀ κ M t J, IsFoldData ε 0 κ M t J → ¬ Q J)
    (hpair : ∀ c κ M t J, c < 0 → IsFoldData ε c κ M t J → ¬ Q J) :
    starPart ε d ⊓ (criticalSub Q).set d = starPart ε d ⊓ noCriticalSub.set d := by
  refine Subfunctor.ext (funext fun L ↦ Set.ext fun z ↦
    and_congr_right fun ⟨C⟩ ↦
      ⟨fun h ↦ C.hasCriticalPointsIn_of_forall_deriv_ne_zero (fun s x hx ↦ ?_) fun _ ↦ False,
        fun h ↦ C.hasCriticalPointsIn_of_forall_deriv_ne_zero (fun s x hx ↦ ?_) Q⟩)
  · exact C.forall_deriv_ne_zero_of_earlier hQ (fun κ M t J _ _ ↦ hbirth κ M t J)
      (fun c κ M t J _ ↦ hpair c κ M t J) h s hx
  · exact C.forall_deriv_ne_zero_of_noCritical h s hx

/-- With a chart of sign one, only minima means no critical points. -/
theorem starPart_inf_minimumSub :
    starPart 1 d ⊓ minimumSub.set d = starPart 1 d ⊓ noCriticalSub.set d :=
  starPart_inf_criticalSub isKernelDetermined_isMinimum
    (fun _ _ _ _ hJ h ↦ hJ.not_minimum_saddle (Or.inl h))
    fun _ _ _ _ _ hc hJ ↦ hJ.not_minimum hc

/-- With a chart of sign minus one, the data before the maxima mean no critical points. -/
theorem starPart_inf_birthSub :
    starPart (-1) d ⊓ birthSub.set d = starPart (-1) d ⊓ noCriticalSub.set d :=
  starPart_inf_criticalSub isOpenCondition_birthZeroOne.isKernelDetermined
    (fun _ _ _ _ hJ h ↦ hJ.not_maximumData (h.imp_right fun h' ↦ h'.imp_right Or.inl))
    fun _ _ _ _ _ hc hJ ↦ hJ.not_birthData hc

namespace IsSqueezing

section Data

variable {ε : ℝ}
  {C : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart ε d : SSet.{0}).obj L),
    BirthChart ε (familyOf (starPart ε d).ι x)}
  {G : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart ε d : SSet.{0}).obj L →
    MovingGrid (Canon.TopologicalSimplex L.unop.len × I) fun i ↦ (d.2.unop i).len}
  {p q : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart ε d : SSet.{0}).obj L →
    C(Canon.TopologicalSimplex L.unop.len, ℝ)}
  (h : IsSqueezing (starPart ε d).ι C G p q)
  (hp : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (starPart ε d : SSet.{0}).obj L) s,
    p ((starPart ε d : SSet.{0}).map f x) s = p x (Canon.TopologicalSimplex.map f.unop s))
  (hq : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (starPart ε d : SSet.{0}).obj L) s,
    q ((starPart ε d : SSet.{0}).map f x) s = q x (Canon.TopologicalSimplex.map f.unop s))
  {R : Type} [TopologicalSpace R] (A₀ : PairData R ε)
  {b₀ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart ε d : SSet.{0}).obj L →
    C(Canon.TopologicalSimplex L.unop.len, R)}
  (hb : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (starPart ε d : SSet.{0}).obj L) s,
    b₀ ((starPart ε d : SSet.{0}).map f x) s = b₀ x (Canon.TopologicalSimplex.map f.unop s))
  {Y : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart ε d : SSet.{0}).obj L →
    BirthData (Canon.TopologicalSimplex L.unop.len × I) (fun i ↦ (d.2.unop i).len)
      (Bridge.toCanonGamma.obj d.1).card ε}
  (hYgrid : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart ε d : SSet.{0}).obj L),
    (Y x).grid = (h.data x).grid.comap ⟨Prod.fst, continuous_fst⟩)
  (hYprofile : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart ε d : SSet.{0}).obj L) y s,
    (Y x).profile (y, s) = (C x).extendedProfile (y, s.1))
  (hY₀ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart ε d : SSet.{0}).obj L), (h.data x).Agrees
    ((Y x).comap ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0))))
  (hY₁ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart ε d : SSet.{0}).obj L),
    (BirthData.ofPair A₀ (C x).sign (h.cut x).straight (h.cut x).colour (b₀ x)).Agrees
      ((Y x).comap ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))))
  (hY : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (starPart ε d : SSet.{0}).obj L),
    (Y ((starPart ε d : SSet.{0}).map f x)).Agrees
      ((Y x).comap ((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id I))))

include h in
/-- Without critical points the data rise between the two times. -/
theorem deriv_pos_of_noCritical {L : SimplexCategoryᵒᵖ} (x : (starPart ε d : SSet.{0}).obj L)
    (hx : noCriticalSub.Mem x.1) (s : Canon.TopologicalSimplex L.unop.len) :
    ∀ y ∈ Icc (p x s) (q x s), 0 < deriv (fun z ↦ (C x).extendedProfile (z, s)) y :=
  fun y hy ↦ (h.cut x).straight.deriv_pos_of_ne_zero (fun z hz ↦ by
    rw [((h.cut x).profile s z (hz 0)).deriv_eq]
    exact (C x).forall_deriv_ne_zero_of_noCritical hx s ((h.cut x).subset s (hz 0))) hy

include h hp hq hb in
/-- The tilts of the data agree on faces. -/
theorem agrees_tiltData {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (x : (starPart ε d : SSet.{0}).obj L) :
    ((h.cut ((starPart ε d : SSet.{0}).map f x)).straight.tiltData A₀
      (C ((starPart ε d : SSet.{0}).map f x)).sign
      (h.cut ((starPart ε d : SSet.{0}).map f x)).colour
      (b₀ ((starPart ε d : SSet.{0}).map f x))).Agrees
      (((h.cut x).straight.tiltData A₀ (C x).sign (h.cut x).colour (b₀ x)).comap
        ((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id I))) := by
  have hcol : (h.cut ((starPart ε d : SSet.{0}).map f x)).colour = (h.cut x).colour :=
    ((h.agrees_data f x).colour :).symm
  rw [hcol]
  exact (h.cut x).straight.tiltData_comap A₀ (C x).sign (h.cut x).colour (b₀ x)
    (h.cut ((starPart ε d : SSet.{0}).map f x)).straight _ _ (by rw [h.natural f x]; rfl)
    (fun X s ↦ (C x).extendedProfile_eq_reindex f.unop
      (NatTrans.naturality_apply (starPart ε d).ι f x) (C _) s X)
    (hp f x) (hq f x) (hb f x)

include h hp hq hb hYgrid hYprofile hY₀ hY₁ hY in
/-- **Star families deform to those without critical points.** -/
theorem isWeakEquivalence_homOfLE_noCritical :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (inf_le_left : starPart ε d ⊓ noCriticalSub.set d ≤ starPart ε d)) := by
  let H₃ : Sweep (starPart ε d : SSet.{0}) ((fieldBord labelType).obj d) := Sweep.ofBirthData Y
    fun _ _ f x b w ↦ BirthData.Agrees.family_comap_eq _ (hY f x) (a := ⦋b⦌) w
  let T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart ε d : SSet.{0}).obj L →
      BirthData (Canon.TopologicalSimplex L.unop.len × I) (fun i ↦ (d.2.unop i).len)
        (Bridge.toCanonGamma.obj d.1).card ε := fun L x ↦
    (h.cut x).straight.tiltData A₀ (C x).sign (h.cut x).colour (b₀ x)
  let H₄ : Sweep (starPart ε d : SSet.{0}) ((fieldBord labelType).obj d) :=
    Sweep.ofBirthData T fun _ _ f x b w ↦
      BirthData.Agrees.family_comap_eq _ (h.agrees_tiltData hp hq A₀ hb f x) (a := ⦋b⦌) w
  -- without critical points the fold has none
  have hno : ∀ (L : SimplexCategoryᵒᵖ) (x : (starPart ε d : SSet.{0}).obj L),
      noCriticalSub.Mem x.1 → ∀ s, ∀ y ∈ (C x).foldSet s,
        deriv (fun z ↦ (C x).profile (z, s)) y ≠ 0 :=
    fun L x hx s y hy ↦ (C x).forall_deriv_ne_zero_of_noCritical hx s hy
  refine Sweep.isWeakEquivalence_homOfLE_of_sweeps inf_le_left (n := 3)
    ![h.squeezeSweep, h.straightenSweep, H₃, H₄] ?_ ?_ (fun L x ↦ h.squeezeSweep_zero x) ?_ ?_
  · intro i L x b w
    match i with
    | 0 => exact (h.exists_isFoldPart_squeeze x b w).nonempty
    | 1 => exact (h.exists_isFoldPart_straighten x b w).nonempty
    | 2 => exact ⟨(Y x).chart (a := ⦋b⦌) w⟩
    | 3 => exact ⟨(T x).chart (a := ⦋b⦌) w⟩
  · intro i L x hx b w
    match i with
    | 0 =>
      obtain ⟨C', hC'⟩ := h.exists_isFoldPart_squeeze x b w
      exact ⟨⟨C'⟩, C'.hasCriticalPointsIn_of_forall_deriv_ne_zero
        (fun s _ hy ↦ hC'.deriv_ne_zero (hno L x hx.2) s hy) fun _ ↦ False⟩
    | 1 =>
      obtain ⟨C', hC'⟩ := h.exists_isFoldPart_straighten x b w
      exact ⟨⟨C'⟩, C'.hasCriticalPointsIn_of_forall_deriv_ne_zero
        (fun s _ hy ↦ hC'.deriv_ne_zero (hno L x hx.2) s hy) fun _ ↦ False⟩
    | 2 =>
      refine ⟨⟨(Y x).chart (a := ⦋b⦌) w⟩, ?_⟩
      have hs : IsStraightFold (Y x).grid (Y x).profile
          ((p x).comp ⟨Prod.fst, continuous_fst⟩) ((q x).comp ⟨Prod.fst, continuous_fst⟩) := by
        rw [hYgrid x, show (Y x).profile = fun z ↦ (C x).extendedProfile (z.1, z.2.1) from
          funext fun z ↦ hYprofile x z.1 z.2]
        exact (h.cut x).straight.comap ⟨Prod.fst, continuous_fst⟩
      refine (Y x).hasCriticalPointsIn_false hs (a := ⦋b⦌) w fun s y hy ↦ ?_
      simp only [hYprofile]
      exact h.deriv_pos_of_noCritical x hx.2 _ y hy
    | 3 =>
      exact ⟨⟨(T x).chart (a := ⦋b⦌) w⟩, (h.cut x).straight.tiltData_mem_noCriticalSub A₀
        (C x).sign (b₀ x) (h.cut x).colour w fun s ↦ Or.inr (h.deriv_pos_of_noCritical x hx.2 _)⟩
  · intro i L x
    match i with
    | 0 => exact h.straightenSweep_zero x
    | 1 =>
      refine Eq.trans ?_ (h.straightenSweep_one x).symm
      exact (BirthData.Agrees.family_comap_eq _ (hY₀ x) (a := L.unop) (ContinuousMap.id _)).symm
    | 2 =>
      refine (BirthData.Agrees.family_comap_eq _
        ((h.cut x).straight.tiltData_zero A₀ (C x).sign (h.cut x).colour (b₀ x))
        (a := L.unop) (ContinuousMap.id _)).symm.trans ?_
      exact BirthData.Agrees.family_comap_eq _ (hY₁ x) (a := L.unop) (ContinuousMap.id _)
  · intro L x
    exact ⟨⟨(T x).chart (a := L.unop) _⟩, (h.cut x).straight.tiltData_mem_noCriticalSub A₀
      (C x).sign (b₀ x) (h.cut x).colour _ fun s ↦ Or.inl rfl⟩

end Data

section One

variable {C : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart 1 d : SSet.{0}).obj L),
    BirthChart 1 (familyOf (starPart 1 d).ι x)}
  {G : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart 1 d : SSet.{0}).obj L →
    MovingGrid (Canon.TopologicalSimplex L.unop.len × I) fun i ↦ (d.2.unop i).len}
  {p q : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart 1 d : SSet.{0}).obj L →
    C(Canon.TopologicalSimplex L.unop.len, ℝ)}
  (h : IsSqueezing (starPart 1 d).ι C G p q)
  (hp : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (starPart 1 d : SSet.{0}).obj L) s,
    p ((starPart 1 d : SSet.{0}).map f x) s = p x (Canon.TopologicalSimplex.map f.unop s))
  (hq : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (starPart 1 d : SSet.{0}).obj L) s,
    q ((starPart 1 d : SSet.{0}).map f x) s = q x (Canon.TopologicalSimplex.map f.unop s))

include h hp hq in
/-- **Star families of sign one deform to those with only minima.** -/
theorem isWeakEquivalence_homOfLE_minimum :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (inf_le_left : starPart 1 d ⊓ minimumSub.set d ≤ starPart 1 d)) := by
  have hpos : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart 1 d : SSet.{0}).obj L) u,
      foldTimes 1 (h.data x).profile u ∈ (h.data x).grid.span u.2 →
        0 < frameDet ((h.data x).frame u) := fun L x u hu ↦ by
    simpa [orientation] using h.orientation_pos x hu
  have key : ∀ (A : ((fieldBord labelType).obj d).Subcomplex) (hA : A ≤ starPart 1 d),
      A = starPart 1 d ⊓ noCriticalSub.set d →
        Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE hA) := by
    rintro A hA rfl
    refine h.isWeakEquivalence_homOfLE_noCritical hp hq rotatedFrames
      (b₀ := fun L x ↦ (h.data x).centreDirection (h.centre x) (h.centre_mem x) (hpos x)) ?_
      (Y := fun L x ↦
        (h.data x).contracted (h.cut x).straight (h.centre x) (h.centre_mem x) (hpos x))
      (fun L x ↦ rfl) (fun L x y s ↦ rfl)
      (fun L x ↦
        (h.data x).contracted_zero (h.cut x).straight (h.centre x) (h.centre_mem x) (hpos x))
      (fun L x ↦
        (h.data x).contracted_one (h.cut x).straight (h.centre x) (h.centre_mem x) (hpos x))
      fun L L' f x ↦ ?_
    · exact fun L L' f x s ↦ (h.data x).centreDirection_comap (h.centre x) (h.centre_mem x)
        (hpos x) (h.agrees_data f x) (h.centre_mem _) (hpos _) (h.centre_map f x) s
    · exact (h.data x).contracted_comap (h.cut x).straight (h.centre x) (h.centre_mem x) (hpos x)
        (h.agrees_data f x) (h.cut _).straight (h.centre_mem _) (hpos _) (h.centre_map f x)
  exact key _ _ starPart_inf_minimumSub

end One

section NegOne

variable {C : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart (-1) d : SSet.{0}).obj L),
    BirthChart (-1) (familyOf (starPart (-1) d).ι x)}
  {G : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart (-1) d : SSet.{0}).obj L →
    MovingGrid (Canon.TopologicalSimplex L.unop.len × I) fun i ↦ (d.2.unop i).len}
  {p q : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart (-1) d : SSet.{0}).obj L →
    C(Canon.TopologicalSimplex L.unop.len, ℝ)}
  (h : IsSqueezing (starPart (-1) d).ι C G p q)
  (hp : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (starPart (-1) d : SSet.{0}).obj L) s,
    p ((starPart (-1) d : SSet.{0}).map f x) s = p x (Canon.TopologicalSimplex.map f.unop s))
  (hq : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (starPart (-1) d : SSet.{0}).obj L) s,
    q ((starPart (-1) d : SSet.{0}).map f x) s = q x (Canon.TopologicalSimplex.map f.unop s))

include h hp hq in
/-- **Star families of sign minus one deform to those of the data before the maxima.** -/
theorem isWeakEquivalence_homOfLE_birth :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (inf_le_left : starPart (-1) d ⊓ birthSub.set d ≤ starPart (-1) d)) := by
  have hpos : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart (-1) d : SSet.{0}).obj L) u,
      foldTimes (-1) (h.data x).profile u ∈ (h.data x).grid.span u.2 →
        0 < (h.data x).frame u 1 1 := fun L x u hu ↦ by
    simpa [orientation] using h.orientation_pos x hu
  have key : ∀ (A : ((fieldBord labelType).obj d).Subcomplex) (hA : A ≤ starPart (-1) d),
      A = starPart (-1) d ⊓ noCriticalSub.set d →
        Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE hA) := by
    rintro A hA rfl
    refine h.isWeakEquivalence_homOfLE_noCritical hp hq signFrames
      (b₀ := fun L x ↦ (h.data x).centreSigns (h.centre x) (h.centre_mem x)) ?_
      (Y := fun L x ↦ (h.data x).signed (h.cut x).straight (hpos x))
      (fun L x ↦ rfl) (fun L x y s ↦ rfl)
      (fun L x ↦ (h.data x).signed_zero (h.cut x).straight (hpos x))
      (fun L x ↦ (h.data x).signed_one (h.cut x).straight (h.centre x) (h.centre_mem x) (hpos x))
      fun L L' f x ↦ (h.data x).signed_comap (h.cut x).straight (hpos x)
        (h.agrees_data f x) (h.cut _).straight (hpos _)
    exact fun L L' f x s ↦ (h.data x).centreSigns_comap (h.centre x) (h.centre_mem x)
      (h.agrees_data f x) (h.centre_mem _) (h.centre_map f x) s
  exact key _ _ starPart_inf_birthSub

end NegOne

end IsSqueezing

end CobordismLow.Sites
