import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.OpenBand
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.SpherePunctures

/-!
# The complement of a cut system in a surface with ends as a punctured plane

A surface with finitely many ends is given with a capping: an open embedding in a closed surface
with discs about the missing points. When `g` disjoint bands leave it connected and the capped
surface has genus `g`, the complement of their cores is the plane without the punctures
`0, …, n - 1`, the two sides of each band and the ends of the surface being polar coordinates
about the punctures and about infinity, at the places one chooses. A diffeomorphism supported in
the complement is then a diffeomorphism of the plane supported off the punctures.

## Main definitions

* `CobordismLow.EndCapping`: a closed surface containing the given one off finitely many centres;
* `CobordismLow.CutChart`: the chart of the complement.

## Main results

* `CobordismLow.exists_cutChart`: the chart exists, keeping a given orientation;
* `CobordismLow.CutChart.exists_diffeomorph`: supported diffeomorphisms read in the chart.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace CobordismLow

open Canon Canon.AxisPunctures

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {ι : Type} {g n : ℕ}

/-- A closed oriented surface containing a surface as the complement of the centres of disjoint
discs, one for each end. -/
structure EndCapping (F : Type) [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    (ι : Type) where
  /-- The capped surface. -/
  surface : ClosedOrientedManifold 2
  /-- The inclusion of the surface. -/
  incl : F → surface.carrier
  /-- The discs at the ends. -/
  disc : ι → EuclideanSpace ℝ (Fin 2) → surface.carrier
  isLocalDiffeomorph_incl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ incl
  injective_incl : Injective incl
  isLocalDiffeomorph_disc : ∀ l, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (disc l)
  injective_disc : ∀ l, Injective (disc l)
  disjoint_disc : Pairwise (Disjoint on fun l => range (disc l))
  range_incl : range incl = (range fun l => disc l 0)ᶜ

namespace EndCapping

variable (C : EndCapping F ι)

/-- A point of a disc other than its centre is a point of the surface. -/
theorem disc_mem_range (l : ι) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    C.disc l v ∈ range C.incl := by
  rw [C.range_incl]
  rintro ⟨l', h⟩
  obtain rfl : l' = l := by_contra fun hne =>
    disjoint_left.1 (C.disjoint_disc hne) ⟨0, rfl⟩ ⟨v, h.symm⟩
  exact hv (C.injective_disc l' h).symm

/-- No centre is a point of the surface. -/
theorem incl_ne_disc_zero (x : F) (l : ι) : C.incl x ≠ C.disc l 0 := fun h => by
  have := mem_range_self (f := C.incl) x
  rw [C.range_incl, h] at this
  exact this ⟨l, rfl⟩

/-- A band of the surface is a band of the capped surface. -/
theorem isAnnularBand_comp {b : ℝ × ℝ → F}
    (hb : IsAnnularBand (𝓡 2) b) : IsAnnularBand (𝓡 2) (C.incl ∘ b) :=
  hb.comp_of_injective C.isLocalDiffeomorph_incl.contMDiff C.injective_incl fun x => by
    have h := ((C.isLocalDiffeomorph_incl x).mfderivToContinuousLinearEquiv (by simp)).bijective
    rwa [← ContinuousLinearEquiv.coe_coe, IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe]
      at h

/-- The complement of the cores in the capped surface consists of that in the surface and the
centres. -/
theorem coreCompl_comp (e : Fin g → ℝ × ℝ → F) :
    coreCompl (fun i => C.incl ∘ e i) = C.incl '' coreCompl e ∪ range fun l => C.disc l 0 := by
  refine Subset.antisymm (fun y hy => ?_) (union_subset ?_ ?_)
  · by_cases h : y ∈ range fun l => C.disc l 0
    · exact Or.inr h
    · rw [← mem_compl_iff, ← C.range_incl] at h
      obtain ⟨x, rfl⟩ := h
      exact Or.inl ⟨x, fun i t hx => hy i t (congrArg C.incl hx), rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ i t h
    exact hx i t (C.injective_incl h)
  · rintro _ ⟨l, rfl⟩ i t h
    exact C.incl_ne_disc_zero _ l h

/-- The complement of the cores in the capped surface is connected if that in the surface is. -/
theorem isConnected_coreCompl_comp
    {e : Fin g → ℝ × ℝ → F} (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hc : IsConnected (coreCompl e)) : IsConnected (coreCompl fun i => C.incl ∘ e i) := by
  refine
      (hc.image C.incl C.isLocalDiffeomorph_incl.contMDiff.continuous.continuousOn).subset_closure
    (C.coreCompl_comp e ▸ subset_union_left) fun y hy => ?_
  rcases (C.coreCompl_comp e).le hy with h | ⟨l, rfl⟩
  · exact subset_closure h
  refine mem_closure_iff_nhds.2 fun O hO => ?_
  have hcont : ContinuousAt (C.disc l) 0 :=
    (C.isLocalDiffeomorph_disc l 0).contMDiffAt.continuousAt
  have hev : ∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)),
      C.disc l v ∈ O ∧ C.disc l v ∈ coreCompl fun i => C.incl ∘ e i :=
    ((hcont.eventually_mem hO).and (hcont.eventually_mem
      ((isOpen_coreCompl fun i => C.isAnnularBand_comp (he i)).mem_nhds hy))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨v, ⟨hvO, hvC⟩, hv0⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨x, hx⟩ := C.disc_mem_range l hv0
  exact ⟨_, hvO, x, fun i t h => hvC i t ((congrArg C.incl h).trans hx), hx⟩

end EndCapping

/-- A chart of the complement of the cores of bands on a surface with ends by the plane without
punctures, in which the sides of the bands and the ends of the surface are polar coordinates
about the punctures and infinity. -/
structure CutChart (C : EndCapping F ι) (e : Fin g → ℝ × ℝ → F) (n : ℕ) where
  /-- The place of each side of a band and of each end of the surface. -/
  endEquiv : (Fin g × Bool) ⊕ ι ≃ Option (Fin n)
  /-- The chart. -/
  toFun : ℂ → F
  /-- Its inverse. -/
  invFun : F → ℂ
  /-- The sense in which each end runs round its place. -/
  sign : (Fin g × Bool) ⊕ ι → ℤˣ
  /-- The width of the ends seen in the chart. -/
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius * (n + 4) ≤ 1
  contMDiffOn_toFun : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ toFun (complement n)
  contMDiffOn_invFun : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ invFun (coreCompl e)
  mapsTo_toFun : MapsTo toFun (complement n) (coreCompl e)
  mapsTo_invFun : MapsTo invFun (coreCompl e) (complement n)
  leftInvOn : LeftInvOn invFun toFun (complement n)
  rightInvOn : RightInvOn invFun toFun (coreCompl e)
  toFun_endPoint : ∀ i b r t, 0 < r → r < radius →
    toFun (endPoint (endEquiv (.inl (i, b))) r ((sign (.inl (i, b)) : ℤ) * t)) =
      e i (t, coreSide b * r)
  incl_toFun_endPoint : ∀ l r t, 0 < r → r < radius →
    C.incl (toFun (endPoint (endEquiv (.inr l)) r ((sign (.inr l) : ℤ) * t))) =
      C.disc l (turnPolar (t, r))

/-- A connected closed oriented surface of Euler characteristic two is the sphere. -/
theorem isSurfaceOfType_zero_of_hasEulerChar (Y : ClosedOrientedManifold 2)
    [ConnectedSpace Y.carrier] (hY : HasEulerChar Y.carrier 2) :
    IsSurfaceOfType 0 0 Y.carrier := by
  obtain ⟨m, D, -⟩ := StandardSurface.exists_diffeomorph_standardSurface Y
  obtain rfl : m = 0 := by
    have := hY.unique ((StandardSurface.hasEulerChar_surface m).of_homeomorph
      D.toHomeomorph.symm)
    omega
  exact (StandardSurface.isSurfaceOfType 0).of_homeomorph D.toHomeomorph.symm

/-- The inverse of a capping keeps orientations. -/
theorem preservesOrientationAt_capping_invFun {S : ClosedOrientedManifold 2}
    {e : Fin g → ℝ × ℝ → S.carrier} (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (B : BandCapping S e)
    {y : B.surface.carrier} (hy : y ∈ (range fun k => B.disc k 0)ᶜ) :
    PreservesOrientationAt B.surface.orientation S.orientation B.invFun y := by
  have : IsManifold (𝓡 2) 1 B.surface.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 2) 1 S.carrier := IsManifold.of_le (n := ∞) (by simp)
  have h : PreservesOrientationAt B.surface.orientation S.orientation B.invFun
      (B.toFun (B.invFun y)) := by
    refine PreservesOrientationAt.of_comp_right (B.preservesOrientationAt _ (B.mapsTo_invFun hy))
      ?_ ?_ ((B.isLocalDiffeomorphAt_toFun he (B.mapsTo_invFun hy)).mdifferentiableAt (by simp))
    · exact (preservesOrientationAt_id _).congr (eventually_of_mem
        ((isOpen_coreCompl he).mem_nhds (B.mapsTo_invFun hy)) fun w hw => B.leftInvOn hw)
    · rw [B.rightInvOn hy]
      exact (B.contMDiffOn_invFun.contMDiffAt
        ((finite_range _).isClosed.isOpen_compl.mem_nhds hy)).mdifferentiableAt (by simp)
  rwa [B.rightInvOn hy] at h

namespace EndCapping

variable (C : EndCapping F ι) {e : Fin g → ℝ × ℝ → F}
  (B : BandCapping C.surface fun i => C.incl ∘ e i)

/-- The discs at all ends in the capped and cut surface: those at the sides of the bands and the
images of those at the ends of the surface. -/
def capDisc : (Fin g × Bool) ⊕ ι → EuclideanSpace ℝ (Fin 2) → B.surface.carrier :=
  Sum.elim B.disc fun l => B.toFun ∘ C.disc l

/-- The centre of a disc of the surface avoids the cores. -/
theorem disc_zero_mem_coreCompl (l : ι) : C.disc l 0 ∈ coreCompl fun i => C.incl ∘ e i :=
  (C.coreCompl_comp e).ge (Or.inr ⟨l, rfl⟩)

/-- The centres of the discs at all ends are distinct. -/
theorem injective_capDisc_zero : Injective fun k => C.capDisc B k 0 := by
  rintro (k | l) (k' | l') h
  · exact congrArg Sum.inl (by_contra fun hne =>
      disjoint_left.1 (B.disjoint_disc hne) ⟨0, rfl⟩ ⟨0, h.symm⟩)
  · exact absurd ⟨k, h⟩ (B.mapsTo_toFun (C.disc_zero_mem_coreCompl l'))
  · exact absurd ⟨k', h.symm⟩ (B.mapsTo_toFun (C.disc_zero_mem_coreCompl l))
  · exact congrArg Sum.inr (by_contra fun hne => disjoint_left.1 (C.disjoint_disc hne) ⟨0, rfl⟩
      ⟨0, (B.leftInvOn.injOn (C.disc_zero_mem_coreCompl l) (C.disc_zero_mem_coreCompl l') h).symm⟩)

/-- The discs at all ends are local diffeomorphisms at their centres. -/
theorem isLocalDiffeomorphAt_capDisc (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (k : (Fin g × Bool) ⊕ ι) : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (C.capDisc B k) 0 := by
  rcases k with k | l
  · exact B.isLocalDiffeomorph_disc k 0
  · exact (C.isLocalDiffeomorph_disc l 0).comp (g := B.toFun)
      (hg := B.isLocalDiffeomorphAt_toFun (fun i => C.isAnnularBand_comp (he i))
        (C.disc_zero_mem_coreCompl l))

/-- A point other than the centres of the discs at all ends is no centre at the side of a band and
comes from a point of the surface off the cores. -/
theorem exists_incl_eq_invFun {y : B.surface.carrier}
    (hy : y ∈ (range fun k => C.capDisc B k 0)ᶜ) :
    y ∈ (range fun k => B.disc k 0)ᶜ ∧ ∃ x ∈ coreCompl e, C.incl x = B.invFun y := by
  have h2 : y ∈ (range fun k => B.disc k 0)ᶜ := fun ⟨k, hk⟩ => hy ⟨.inl k, hk⟩
  refine ⟨h2, ?_⟩
  rcases (C.coreCompl_comp e).le (B.mapsTo_invFun h2) with h | ⟨l, hl⟩
  · exact h
  · exact absurd ⟨.inr l, by simp [capDisc, show C.disc l 0 = _ from hl, B.rightInvOn h2]⟩ hy

/-- A point of the surface off the cores is no centre of the discs at all ends. -/
theorem toFun_incl_notMem_range_capDisc {x : F} (hx : x ∈ coreCompl e) :
    B.toFun (C.incl x) ∈ (range fun k => C.capDisc B k 0)ᶜ := by
  have hx' : C.incl x ∈ coreCompl fun i => C.incl ∘ e i :=
    (C.coreCompl_comp e).ge (Or.inl ⟨x, hx, rfl⟩)
  rintro ⟨k | l, ho⟩
  · exact B.mapsTo_toFun hx' ⟨k, ho⟩
  · exact C.incl_ne_disc_zero x l
      (B.leftInvOn.injOn hx' (C.disc_zero_mem_coreCompl l) ho.symm)

/-- A chart of the capped and cut surface by the punctured plane is read back to the surface
smoothly on the complement of the punctures. -/
theorem contMDiffAt_back {back : C.surface.carrier → F}
    (hback : ∀ x, ContMDiffAt (𝓡 2) (𝓡 2) ∞ back (C.incl x)) {φ : ℂ → B.surface.carrier} {z : ℂ}
    (hφ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ z) (hz : φ z ∈ (range fun k => C.capDisc B k 0)ᶜ) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => back (B.invFun (φ z))) z := by
  obtain ⟨h2, x, -, hxe⟩ := C.exists_incl_eq_invFun B hz
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => B.invFun (φ z)) z :=
    (B.contMDiffOn_invFun.contMDiffAt
      ((finite_range _).isClosed.isOpen_compl.mem_nhds h2)).comp z hφ
  exact (hxe ▸ hback x : ContMDiffAt (𝓡 2) (𝓡 2) ∞ back _).comp z h1

end EndCapping


/-- The complement of the cores of `g` disjoint bands, if connected, on a surface whose capped
surface has genus `g` is the punctured plane, with its ends at any given places, by a chart which
keeps the orientation of the capped surface. -/
theorem exists_cutChart (C : EndCapping F ι)
    {e : Fin g → ℝ × ℝ → F} (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hd : Pairwise (Disjoint on fun i => range (e i))) (hc : IsConnected (coreCompl e))
    (hχ : HasEulerChar C.surface.carrier (2 - 2 * (g : ℤ)))
    (p : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    (E : (Fin g × Bool) ⊕ ι ≃ Option (Fin n)) :
    ∃ M : CutChart C e n, M.endEquiv = E ∧ ∀ z ∈ complement n,
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) C.surface.orientation
        (C.incl ∘ M.toFun ∘ planeIso.symm) (planeIso z) := by
  classical
  have : Nonempty F := ⟨hc.nonempty.some⟩
  set ee : Fin g → ℝ × ℝ → C.surface.carrier := fun i => C.incl ∘ e i with hee
  have hee' : ∀ i, IsAnnularBand (𝓡 2) (ee i) := fun i => C.isAnnularBand_comp (he i)
  have hed : Pairwise (Disjoint on fun i => range (ee i)) := fun i j hij => by
    simp only [onFun, hee, range_comp]
    exact (hd hij).image C.injective_incl.injOn (subset_univ _) (subset_univ _)
  obtain ⟨B⟩ := nonempty_bandCapping ee hee' hed
  have := B.connectedSpace (C.isConnected_coreCompl_comp he hc)
  set Y := B.surface
  have hY : IsSurfaceOfType 0 0 Y.carrier :=
    isSurfaceOfType_zero_of_hasEulerChar Y (by simpa using B.hasEulerChar _ hχ)
  obtain ⟨φ, σ, ρ, hφ, hφi, hφimage, hφo, hρ, hρn, hend⟩ :=
    exists_puncturesChart hY p (c' := fun o => C.capDisc B (E.symm o))
      (fun o => C.isLocalDiffeomorphAt_capDisc B he _)
      ((C.injective_capDisc_zero B).comp E.symm.injective)
  have hrange : φ '' complement n = (range fun k => C.capDisc B k 0)ᶜ := by
    rw [hφimage, ← E.symm.surjective.range_comp fun k => C.capDisc B k 0]
    rfl
  have hmem : ∀ z ∈ complement n, φ z ∈ (range fun k => C.capDisc B k 0)ᶜ := fun z hz =>
    hrange ▸ mem_image_of_mem φ hz
  have himg : ∀ x ∈ coreCompl e, C.incl x ∈ coreCompl ee ∧
      ∃ z ∈ complement n, φ z = B.toFun (C.incl x) := fun x hx =>
    ⟨(C.coreCompl_comp e).ge (Or.inl ⟨x, hx, rfl⟩),
      (hrange.symm ▸ C.toFun_incl_notMem_range_capDisc B hx :
        B.toFun (C.incl x) ∈ φ '' complement n)⟩
  have : Finite ι := Finite.of_injective (fun l => E (.inr l)) fun l l' h => by simpa using h
  obtain ⟨ε, hε, hsmall⟩ : ∃ ε > 0, ∀ l v, ‖v‖ < ε → C.disc l v ∈ coreCompl ee := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 fun l =>
      ((C.isLocalDiffeomorph_disc l 0).contMDiffAt.continuousAt.eventually_mem
        ((isOpen_coreCompl hee').mem_nhds (C.disc_zero_mem_coreCompl l))))
    exact ⟨ε, hε, fun l v hv => h v (mem_ball_zero_iff.2 hv) l⟩
  set back := invFunOn C.incl univ
  have hback : ∀ x, back (C.incl x) = x := fun x =>
    C.injective_incl.injOn.leftInvOn_invFunOn (mem_univ x)
  have hbackd : ∀ x, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ back (C.incl x) := fun x => by
    exact TQFT.isLocalDiffeomorphAt_invFunOn isOpen_univ C.injective_incl.injOn (mem_univ x)
      (C.isLocalDiffeomorph_incl x)
  let f : ℂ → F := fun z => back (B.invFun (φ z))
  let fi : F → ℂ := fun x => invFunOn φ univ (B.toFun (C.incl x))
  have hφl : ∀ z, invFunOn φ univ (φ z) = z := fun z =>
    hφi.injOn.leftInvOn_invFunOn (mem_univ z)
  have hf : ∀ z ∈ complement n, f z ∈ coreCompl e ∧ C.incl (f z) = B.invFun (φ z) := fun z hz => by
    obtain ⟨x, hx, hxe⟩ := (C.exists_incl_eq_invFun B (hmem z hz)).2
    simp only [f, ← hxe, hback]
    exact ⟨hx, trivial⟩
  have hnot : ∀ z ∈ complement n, φ z ∈ (range fun k => B.disc k 0)ᶜ := fun z hz =>
    (C.exists_incl_eq_invFun B (hmem z hz)).1
  have hfsm : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ f (complement n) := fun z hz =>
    (C.contMDiffAt_back B (fun x => (hbackd x).contMDiffAt) (hφ z).contMDiffAt
      (hmem z hz)).contMDiffWithinAt
  have hor : ∀ z ∈ complement n,
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) C.surface.orientation
        (C.incl ∘ f ∘ planeIso.symm) (planeIso z) := fun z hz => by
    have hbi : ContMDiffAt (𝓡 2) (𝓡 2) ∞ B.invFun (φ z) :=
      B.contMDiffOn_invFun.contMDiffAt ((finite_range _).isClosed.isOpen_compl.mem_nhds (hnot z hz))
    have hbo := preservesOrientationAt_capping_invFun hee' B (hnot z hz)
    have hzL : planeIso.symm (planeIso z) = z := planeIso.symm_apply_apply z
    have hφL : MDifferentiableAt (𝓡 2) (𝓡 2) (φ ∘ planeIso.symm) (planeIso z) :=
      ((planeIso.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _).comp (g := φ)
        (hg := hφ _)).mdifferentiableAt (by simp)
    have hcomp : PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) C.surface.orientation
        (B.invFun ∘ φ ∘ planeIso.symm) (planeIso z) := by
      refine PreservesOrientationAt.comp (g := B.invFun) ?_ (hφo _) ?_ hφL
      · simpa only [comp_apply, hzL] using hbo
      · simpa only [comp_apply, hzL] using hbi.mdifferentiableAt (by simp)
    refine hcomp.congr ?_
    filter_upwards [(planeIso.symm.continuous.tendsto (planeIso z)).eventually
      (isOpen_complement.mem_nhds (hzL.symm ▸ hz))] with w hw
    exact (hf _ hw).2
  refine ⟨{
    endEquiv := E
    toFun := f
    invFun := fi
    sign := fun k => σ (E k)
    radius := min ρ ε
    radius_pos := lt_min hρ hε
    radius_le := (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hρn
    contMDiffOn_toFun := hfsm
    contMDiffOn_invFun := fun x hx => ?_
    mapsTo_toFun := fun z hz => (hf z hz).1
    mapsTo_invFun := fun x hx => ?_
    leftInvOn := fun z hz => ?_
    rightInvOn := fun x hx => ?_
    toFun_endPoint := fun i b r t hr hrρ => ?_
    incl_toFun_endPoint := fun l r t hr hrρ => ?_ }, rfl, hor⟩
  · obtain ⟨hx', z, hz, hze⟩ := himg x hx
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h := TQFT.isLocalDiffeomorphAt_invFunOn isOpen_univ hφi.injOn (mem_univ z) (hφ z)
    rw [hze] at h
    exact h.contMDiffAt.comp x ((B.isLocalDiffeomorphAt_toFun hee' hx').contMDiffAt.comp x
      (C.isLocalDiffeomorph_incl x).contMDiffAt)
  · obtain ⟨-, z, hz, hze⟩ := himg x hx
    change invFunOn φ univ _ ∈ complement n
    rwa [← hze, hφl]
  · change invFunOn φ univ (B.toFun (C.incl (f z))) = z
    rw [(hf z hz).2, B.rightInvOn (hnot z hz), hφl]
  · obtain ⟨hx', z, hz, hze⟩ := himg x hx
    change back (B.invFun (φ (invFunOn φ univ (B.toFun (C.incl x))))) = x
    rw [← hze, hφl, hze, B.leftInvOn hx', hback]
  · change back (B.invFun (φ (endPoint (E (.inl (i, b))) r _))) = _
    rw [hend _ r t hr (hrρ.trans_le (min_le_left _ _)), E.symm_apply_apply]
    have hq : (0 : ℝ) < coreSide b * (coreSide b * r) := by
      rwa [← mul_assoc, coreSide_mul_self, one_mul]
    have h3 := B.toFun_band i b (t, coreSide b * r) hq
    simp only [← mul_assoc, coreSide_mul_self, one_mul] at h3
    change back (B.invFun (B.disc (i, b) _)) = _
    rw [← h3, B.leftInvOn (apply_mem_coreCompl hee' hed i
      (mul_ne_zero (coreSide_ne_zero b) hr.ne'))]
    exact hback _
  · have hz := endPoint_mem_complement (E (.inr l)) hr
      ((mul_le_mul_of_nonneg_right (hrρ.trans_le (min_le_left _ _)).le (by positivity)).trans hρn)
      ((σ (E (.inr l)) : ℤ) * t)
    have h1 := hend (E (.inr l)) r t hr (hrρ.trans_le (min_le_left _ _))
    rw [E.symm_apply_apply] at h1
    obtain ⟨-, he'⟩ := hf _ hz
    rw [he', h1]
    exact B.leftInvOn (hsmall l _ (by
      rw [norm_turnPolar, abs_of_pos hr]; exact hrρ.trans_le (min_le_right _ _)))

/-- A diffeomorphism of the surface supported in the complement of the cores is, in the chart, a
diffeomorphism of the plane supported off the punctures. -/
theorem CutChart.exists_diffeomorph [T2Space F] {C : EndCapping F ι} {e : Fin g → ℝ × ℝ → F}
    [IsManifold (𝓡 2) ∞ F] (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (M : CutChart C e n)
    (f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) {K : Set F} (hK : IsCompact K) (hKU : K ⊆ coreCompl e)
    (hfK : ∀ x ∉ K, f x = x) :
    ∃ (G : ℂ ≃ₘ[ℝ] ℂ) (L : Set ℂ), IsCompact L ∧ L ⊆ complement n ∧ (∀ z ∉ L, G z = z) ∧
      ∀ z ∈ complement n, f (M.toFun z) = M.toFun (G z) := by
  classical
  have hU := isOpen_coreCompl he
  set L := M.invFun '' K
  have hLc : IsCompact L := hK.image_of_continuousOn (M.contMDiffOn_invFun.continuousOn.mono hKU)
  have hLn : L ⊆ complement n := image_subset_iff.2 fun x hx => M.mapsTo_invFun (hKU hx)
  have key : ∀ h : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, (∀ x ∉ K, h x = x) →
      ∃ G : ℂ → ℂ, ContDiff ℝ ∞ G ∧ (∀ z ∉ L, G z = z) ∧ MapsTo G (complement n) (complement n) ∧
        ∀ z ∈ complement n, h (M.toFun z) = M.toFun (G z) := by
    intro h hh
    have hmap : MapsTo h (coreCompl e) (coreCompl e) := fun x hx => by
      by_cases hxK : h x ∈ K
      · exact hKU hxK
      · have he' : h x = x := h.injective (hh _ hxK)
        rwa [he']
    let G : ℂ → ℂ := fun z => if z ∈ complement n then M.invFun (h (M.toFun z)) else z
    have hG : ∀ z ∉ L, G z = z := fun z hz => by
      by_cases hzn : z ∈ complement n
      · simp only [G, hzn, if_true]
        rw [hh _ fun hK' => hz ⟨_, hK', M.leftInvOn hzn⟩, M.leftInvOn hzn]
      · simp [G, hzn]
    refine ⟨G, contDiff_iff_contDiffAt.2 fun z => ?_, hG, fun z hz => ?_, fun z hz => ?_⟩
    · by_cases hzn : z ∈ complement n
      · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => M.invFun (h (M.toFun z))) z :=
          (M.contMDiffOn_invFun.contMDiffAt
            (hU.mem_nhds (hmap (M.mapsTo_toFun hzn)))).comp z (h.contMDiff.contMDiffAt.comp z
              (M.contMDiffOn_toFun.contMDiffAt (isOpen_complement.mem_nhds hzn)))
        refine (contMDiffAt_iff_contDiffAt.1 h1).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_complement.mem_nhds hzn] with w hw
        simp [G, hw]
      · refine contDiffAt_id.congr_of_eventuallyEq ?_
        filter_upwards [hLc.isClosed.isOpen_compl.mem_nhds fun h' => hzn (hLn h')] with w hw
        exact hG w hw
    · simp only [G, hz, if_true]
      exact M.mapsTo_invFun (hmap (M.mapsTo_toFun hz))
    · simp only [G, hz, if_true]
      exact (M.rightInvOn (hmap (M.mapsTo_toFun hz))).symm
  have hfK' : ∀ x ∉ K, f.symm x = x := fun x hx => by
    conv_lhs => rw [← hfK x hx]
    exact f.symm_apply_apply x
  obtain ⟨G, hG, hGL, hGm, hGf⟩ := key f hfK
  obtain ⟨Gi, hGi, hGiL, hGim, hGif⟩ := key f.symm hfK'
  have hinv : ∀ {A B : ℂ → ℂ} {a b : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F}, (∀ z ∉ L, A z = z) → (∀ z ∉ L, B z = z) →
      MapsTo A (complement n) (complement n) → MapsTo B (complement n) (complement n) →
      (∀ z ∈ complement n, a (M.toFun z) = M.toFun (A z)) →
      (∀ z ∈ complement n, b (M.toFun z) = M.toFun (B z)) →
      (∀ x, b (a x) = x) → ∀ z, B (A z) = z := by
    intro A B a b hA hB hAm hBm hAa hBb hba z
    by_cases hz : z ∈ complement n
    · refine M.leftInvOn.injOn (hBm (hAm hz)) hz ?_
      rw [← hBb _ (hAm hz), ← hAa z hz, hba]
    · have hzL : z ∉ L := fun h => hz (hLn h)
      rw [hA z hzL, hB z hzL]
  exact ⟨{ toEquiv := ⟨G, Gi, hinv hGL hGiL hGm hGim hGf hGif f.symm_apply_apply,
      hinv hGiL hGL hGim hGm hGif hGf f.apply_symm_apply⟩
           contMDiff_toFun := hG.contMDiff
           contMDiff_invFun := hGi.contMDiff }, L, hLc, hLn, hGL, hGf⟩

end CobordismLow

end
