/-
Lemmas only: the two sides of a finger are joined by triangles, from signed triangle maps.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.BirthAngles
import Canon.Lemmas.FloerApplications.Signs.Finger.Potential
import Canon.Lemmas.FloerApplications.Signs.Finger.Proofs.BigonUnit
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.JoinedByTriangles

/-!
# The two sides of a finger

Let the upper circles `c` differ from the translates of `b` by the birth of two crossings, with
windows.  The entries of the blocked differentials are non-negative domains that vanish at the
marked points, and so are those of signed triangle maps.  So when the differentials square to zero
on generic paths and, near the complex structure, the pairs of new crossings carry units and the
triangle map has units on the translates, that map is bijective in homology (Ozsváth and Szabó, the
proof of Theorem 7.3).

## Main results

* `FarFloer.Signs.HasFingerWindows`: the crossings and windows of a finger.
* `FarFloer.Signs.HasSignedTriangleMaps`: signed triangle maps with units near the complex
  structure.
* `FarFloer.Signs.areJoinedByTriangles_of_birth`: the two sides.
-/

open Set Function Filter Topology Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.BP
open FloerAnalysis.HS FloerAnalysis.Isotopy FurtherNotions.SignedKnotFloer
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- The diagram's blocked differential squares to zero on generic paths, for every system. -/
def HasBlockedSquareZero (D : PointedDiagram) (z : Finset D.Surface) : Prop :=
  ∀ A : AnalyticData D, A.HoldsForGenericPath fun J =>
    ∀ o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
      blockedDifferential z o J ∘ₗ blockedDifferential z o J = 0

/-- A non-zero entry of the blocked differential has a non-negative domain which vanishes at both
kinds of points. -/
theorem exists_domain_of_blockedDifferential_ne_zero {D : PointedDiagram} {z : Finset D.Surface}
    (hR : IsRigid D z) (A : AnalyticData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J)
    (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {x y : D.Generator} (h : blockedDifferential z o J (single x 1) y ≠ 0) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) (f : D.Surface → ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
        (∀ v ∈ range D.w ∪ (z : Set D.Surface), f v = 0) ∧
        ∀ v ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f v := by
  classical
  rw [blockedDifferential_single_apply] at h
  unfold CoherentOrientation.signedCount at h
  obtain ⟨φ, hφ⟩ := not_forall.1 fun h0 => h (finsum_eq_zero_of_forall_eq_zero h0)
  split_ifs at hφ with hP
  · obtain ⟨O, hO, -⟩ : ∃ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y φ,
        o.diskSign J φ O ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hφ (finsum_mem_eq_zero_of_forall_eq_zero hno)
    obtain ⟨u, hu, rfl⟩ := hO
    obtain ⟨f, hf⟩ := exists_isDomain φ
    refine ⟨φ, f, hf, ?_, fun v hv =>
      GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu hv ((hf v hv _).2 rfl)⟩
    rintro v (⟨i, rfl⟩ | hv)
    · exact ((hf _ (D.w_notMem i) 0).1 ((hP.2.1 i 0).2 rfl)).symm
    · exact ((hf _ (hR.vanishes.mem_offCurves hv) 0).1 ((hP.2.2 v hv 0).2 rfl)).symm
  · exact absurd rfl hφ

variable {D : PointedDiagram}

/-- The crossings of `c` are translates `T` of those of `b` and the pair `p`, `p'`, with windows
and far points about them, and across the finger the functions constant off the three families
change by the jumps at the ends of its window. -/
def HasFingerWindows (D : PointedDiagram) (z : Finset D.Surface)
    (a b c : Fin D.d → Circle → D.Surface) (T : D.Surface → D.Surface) (p p' : D.Surface) : Prop :=
  ∃ (k₀ i₀ : Fin D.d) (Q K : Set D.Surface) (circ : D.Surface → Fin D.d) (lo hi : D.Surface → ℝ)
    (ch : D.Surface → OpenPartialHomeomorph (univ : Set D.Surface) ℂ)
    (qq : D.Surface → ZMod 4 → D.Surface) (lo₀ hi₀ : ℝ) (side : D.Surface → ℤ),
    IsBirthCrossing (range ∘ a) (range ∘ b) (range ∘ c) k₀ i₀ T p p' ∧
    IsWindowData a b Q K circ lo hi ch qq ∧ range D.w ∪ (z : Set D.Surface) ⊆ Q ∧
    Disjoint (circleSet c) K ∧
    (a k₀ (Circle.exp lo₀) ∈ K ∧ a k₀ (Circle.exp hi₀) ∈ K) ∧
    (∀ f : D.Surface → ℤ, (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c,
        ∀ u' ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) u,
          f u' = f u) →
      ∀ m n : ℤ, HasJump f (a k₀) hi₀ m → HasJump f (a k₀) lo₀ n →
      ∀ u ∈ Q, ∀ v ∈ Q, v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) u →
        f v - f u = (side v - side u) * (m - n)) ∧
    IsBirthWindows a b circ lo hi T p p' k₀ lo₀ hi₀

/-- The two new points of a finger may be exchanged. -/
theorem HasFingerWindows.symm {z : Finset D.Surface} {a b c : Fin D.d → Circle → D.Surface}
    {T : D.Surface → D.Surface} {p p' : D.Surface} (h : HasFingerWindows D z a b c T p p') :
    HasFingerWindows D z a b c T p' p := by
  obtain ⟨k₀, i₀, Q, K, circ, lo, hi, ch, qq, lo₀, hi₀, side, hc, hfar, hwQ, hcK, hK₀, hside, hW⟩ :=
    h
  exact ⟨k₀, i₀, Q, K, circ, lo, hi, ch, qq, lo₀, hi₀, side,
    ⟨hc.disjoint_lower, hc.disjoint_new, pair_comm p p' ▸ hc.bijOn, hc.index, hc.mem_right,
      hc.mem_left, hc.ne.symm⟩, hfar, hwQ, hcK, hK₀, hside,
    ⟨hW.translate, hW.short, hW.right, hW.left, hW.apart⟩⟩

variable {z : Finset D.Surface} {a b c : Fin D.d → Circle → D.Surface}

/-- **Signed triangle maps near the complex structure.**  For some data of the two diagrams, every
two generic sets and every property of the paths near the complex structure are shared by a pair of
paths over which each system of `(a, b)` has one of `(a, c)` and a chain map of the blocked
differentials, with entries on non-negative triangles of index zero through `θ` that vanish at the
marked points and units on the pairs of `R`. -/
def HasSignedTriangleMaps (z : Finset D.Surface) (ha : IsDiagramFamily D a)
    (hb : IsDiagramFamily D b) (hc : IsDiagramFamily D c) (hab : CurveFamily.Crosses a b)
    (hac : CurveFamily.Crosses a c) (θ : SymmetricProductSpace D.Surface D.d)
    (R : SymmetricProductSpace D.Surface D.d → SymmetricProductSpace D.Surface D.d → Prop) :
    Prop :=
  ∃ (A : AnalyticData (withCircles ha hc hac)) (A' : AnalyticData (withCircles ha hb hab)),
    ∀ Good Good', A.HoldsForGenericPath Good → A'.HoldsForGenericPath Good' →
    ∀ Near Near' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop,
      (∀ᶠ K in 𝓝[{K | A.IsPath K}]
        complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d), Near K) →
      (∀ᶠ K in 𝓝[{K | A'.IsPath K}]
        complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d), Near' K) →
    ∃ J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      A.IsPath J ∧ A'.IsPath J' ∧ Good J ∧ Good' J' ∧ Near J ∧ Near' J' ∧
      ∀ o' : CoherentOrientation {K | A'.IsPath K} (torus (range ∘ a)) (torus (range ∘ b)),
        ∃ (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ a)) (torus (range ∘ c)))
          (F : ((withCircles ha hb hab).Generator →₀ ℤ) →ₗ[ℤ]
            ((withCircles ha hc hac).Generator →₀ ℤ)),
          (∀ x x', F (single x 1) x' ≠ 0 →
            ∃ (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
              x.1 θ x'.1) (f : D.Surface → ℤ),
              IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ 0 ∧
              IsTriangleMultiplicities a b c ψ f ∧ IsTriangleDomain a b c x.1 θ x'.1 f ∧
              (∀ v ∈ range D.w ∪ (z : Set D.Surface), f v = 0) ∧
              ∀ v ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f v) ∧
          F ∘ₗ blockedDifferential (D := withCircles ha hb hab) z o' J' =
            blockedDifferential (D := withCircles ha hc hac) z o J ∘ₗ F ∧
          ∀ x x', R x.1 x'.1 → IsUnit (F (single x 1) x')

/-- Units of the blocked differential on the pairs at `p`, `p'` near the complex structure. -/
def HasPairUnits (D : PointedDiagram) (z : Finset D.Surface) (p p' : D.Surface) : Prop :=
  ∀ A : AnalyticData D,
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      HasDiskSigns A K → ∀ o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)),
        ∀ (x y : D.Generator) (R : Multiset D.Surface),
          SymmetricProductSpace.points x.1 = p ::ₘ R →
          SymmetricProductSpace.points y.1 = p' ::ₘ R →
          IsUnit (blockedDifferential z o K (single x 1) y)

variable {ha : IsDiagramFamily D a} {hb : IsDiagramFamily D b} {hc : IsDiagramFamily D c}
  {hab : CurveFamily.Crosses a b} {hac : CurveFamily.Crosses a c} {hbc : CurveFamily.Crosses b c}
  {θ : SymmetricProductSpace D.Surface D.d} {T : D.Surface → D.Surface} {p p' : D.Surface}

/-- On a rigid diagram the marked points witness admissibility. -/
theorem isAdmissibleDiagram_of_isRigid {E : PointedDiagram} {w : Finset E.Surface}
    (h : IsRigid E w) :
    IsAdmissibleDiagram univ E.lower E.upper (range E.w ∪ (w : Set E.Surface)) :=
  fun φ hφ _ y hy => h.eq_zero φ
    ⟨hφ.1, fun q hq => hφ.2.1 q (Or.inl hq), hφ.2.2⟩ (fun q hq => hφ.2.1 q (Or.inr hq)) y hy.2

/-- Signs, squares and a given property are shared by generic paths. -/
theorem holdsForGenericPath_signs_square {E : PointedDiagram} {w : Finset E.Surface}
    (hsq : HasBlockedSquareZero E w) (A : AnalyticData E)
    {P : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d) → Prop}
    (hP : A.HoldsForGenericPath P) :
    A.HoldsForGenericPath fun J => P J ∧ HasDiskSigns A J ∧
      ∀ o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ E.lower))
          (torus (range ∘ E.upper)),
        blockedDifferential w o J ∘ₗ blockedDifferential w o J = 0 := by
  obtain ⟨U, hU, hd, h⟩ := A.toNearlySymmetricData.holdsForGenericPath_forall (ι := Fin 3)
    (P := ![P, HasDiskSigns A, fun J => ∀ o : CoherentOrientation {K | A.IsPath K}
      (torus (range ∘ E.lower)) (torus (range ∘ E.upper)),
        blockedDifferential w o J ∘ₗ blockedDifferential w o J = 0])
    (fun i => by
      fin_cases i
      exacts [hP, holdsForGenericPath_diskSign_eq_one_or A, hsq A])
  exact ⟨U, hU, hd, fun J hJ => ⟨h J hJ 0, h J hJ 1, h J hJ 2⟩⟩

/-- **A birth.**  The diagram with the two new crossings is joined to the other one, given signed
triangle maps with units on the translates. -/
theorem areJoinedByTriangles_of_birth (hQ : IsRigid (withCircles ha hb hab) z)
    (hP : IsRigid (withCircles ha hc hac) z)
    (hbc : CurveFamily.Crosses b c) (hθb : θ ∈ torus (range ∘ b)) (hθc : θ ∈ torus (range ∘ c))
    (hθ : HasFreeJumps D z b c θ) (hwin : HasFingerWindows D z a b c T p p')
    (hpair : HasPairUnits (withCircles ha hc hac) z p p')
    (hsq : HasBlockedSquareZero (withCircles ha hc hac) z)
    (hsq' : HasBlockedSquareZero (withCircles ha hb hab) z)
    (hmaps : HasSignedTriangleMaps z ha hb hc hab hac θ (IsTranslateBy a T)) :
    AreJoinedByTriangles ⟨withCircles ha hc hac, z⟩ ⟨withCircles ha hb hab, z⟩ := by
  classical
  obtain ⟨k₀, i₀, Q, K, circ, lo, hi, ch, qq, lo₀, hi₀, side, hcr, hfar, hwQ, hcK, hK₀, hside,
    hW⟩ := hwin
  obtain ⟨E, par, par', e, hx, hx', hxT, hm, hm', hpts, hwc, hwc₀, hinj⟩ :=
    exists_birthAngles hcr hfar hW
  have := (withCircles ha hb hab).finite_generator
  have hfinY := (withCircles ha hc hac).finite_generator
  have : Finite E := Finite.of_injective (fun m => e (.inr (.inl m)))
    fun m m' h => Sum.inl_injective (Sum.inr_injective (e.injective h))
  obtain ⟨A, A', hmap⟩ := hmaps
  have haf := (withCircles ha hb hab).isCurveFamily_lower
  have hbf := (withCircles ha hb hab).isCurveFamily_upper
  have hcf := (withCircles ha hc hac).isCurveFamily_upper
  have : Nonempty D.Surface := ⟨p⟩
  refine .triangles ha hb hc hab hbc hac hQ hP hθb hθc hθ A A' fun Good Good' hG hG' => ?_
  obtain ⟨J, J', hJ, hJ', ⟨hgJ, hsJ, hdJ⟩, ⟨hgJ', -, hdJ'⟩, hnJ, -, hF⟩ := hmap _ _
    (holdsForGenericPath_signs_square hsq A hG) (holdsForGenericPath_signs_square hsq' A' hG')
    _ (fun _ => True) (hpair A) (Eventually.of_forall fun _ => trivial)
  obtain ⟨o'⟩ := nonempty_pointedOrientation A'
  obtain ⟨o, F, hFsupp, hcomm, hunit⟩ := hF o'
  refine ⟨J, J', hgJ, hgJ', o, o', F, fun x x' h => ?_, hcomm, ?_⟩
  · obtain ⟨ψ, f, hμ, hψ, -, hfw, -⟩ := hFsupp x x' h
    exact ⟨ψ, f, hμ, hψ, hfw⟩
  · refine bijective_homology_of_finger haf hbf hcf hfar hwQ hcK
      (isAdmissibleDiagram_of_isRigid hQ) hK₀ hside e (pX := fun x => x.1) (pY := fun y => y.1)
      (par := par) (par' := par') ?_ ?_ hwc hwc₀ hinj (hdJ' o') (hdJ o) hcomm (fun x => ?_)
      (fun m => ?_) (fun x y h => ?_) fun y y' h => ?_
    · rintro (x | m)
      exacts [hx x, hm m]
    · rintro (x | m)
      exacts [hx' x, hm' m]
    · exact hunit x _ ⟨_, fun k => ⟨_, rfl⟩, hx x, hxT x⟩
    · obtain ⟨R, h₁, h₂⟩ := hpts m
      exact hnJ hsJ o _ _ R h₁ h₂
    · obtain ⟨ψ, f, -, -, hdom, hfw, hnn⟩ := hFsupp x y h
      exact ⟨θ, f, hdom, hfw, hnn⟩
    · obtain ⟨φ, f, hf, hfw, hnn⟩ := exists_domain_of_blockedDifferential_ne_zero hP A hJ o h
      refine ⟨φ, f, hf, hfw, fun v hv => hnn v ?_⟩
      exact fun hv' => hv'.elim (fun h' => hv.1.2 (Or.inl h')) hv.2

end FarFloer.Signs

end
