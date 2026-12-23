/-
Lemmas only: the two sides of a finger on a based diagram have the same hat groups, from signed
triangles.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Pairs
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Based.TR.PathSpace.Taming
import Canon.Lemmas.FloerApplications.Signs.Finger.BirthAngles
import Canon.Lemmas.FloerApplications.Signs.Finger.Potential
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction

/-!
# The two sides of a finger on a based diagram

Let the upper circles `c` differ from translates of `b` by the birth of two crossings, with
windows and far points.  The entries of the signed hat count have non-negative domains that vanish
at the basepoints, and so do those of the signed triangle map.  When the counts square to zero on
generic paths, the pairs at the new crossings carry units near the complex structure and the
triangle maps have units on the translates, a birth and a death are bijective in homology, so the
systems of either diagram have partners on the other (Juhász, Holomorphic discs and sutured
manifolds, Theorem 7.2).

## Main definitions

* `FarFloer.Based.HasHatPairUnits`, `FarFloer.Based.HasHatSquareZero`,
  `FarFloer.Based.HasNearHatMaps`, `FarFloer.Based.HasHatTriangleMaps`: what is needed near the
  complex structure.

## Main results

* `FarFloer.Based.hasHatPartners_of_birth`, `FarFloer.Based.hasHatPartners_of_death`.
-/

open Set Function Filter Topology Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.HS
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open FarFloer.Signs (IsBirthCrossing IsBirthWindows IsWindowData IsTranslateBy exists_birthAngles
  bijective_homology_of_finger bijective_homology_of_finger_death)
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based

/-- The signed hat count squares to zero on generic paths, for every system. -/
def HasHatSquareZero (D : BasedDiagram) : Prop :=
  ∀ A : AnalyticData D, A.HoldsForGenericPath fun J =>
    ∀ o : Systems A, hatSigned o J ∘ₗ hatSigned o J = 0

/-- The orbits of index one of the path `J` have signs for every system of orientations. -/
def HasOrbitSigns {D : BasedDiagram} (A : AnalyticData D)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop :=
  ∀ (o : Systems A) (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
    ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y φ,
      o.diskSign J φ O = 1 ∨ o.diskSign J φ O = -1

/-- Units of the signed hat count on the pairs at `p`, `p'` near the complex structure. -/
def HasHatPairUnits (D : BasedDiagram) (p p' : D.Surface) : Prop :=
  ∀ A : AnalyticData D,
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      HasOrbitSigns A K → ∀ (o : Systems A) (x y : ↥(univ : Set D.Generator))
        (R : Multiset D.Surface), SymmetricProductSpace.points x.1.1 = p ::ₘ R →
        SymmetricProductSpace.points y.1.1 = p' ::ₘ R →
        IsUnit (hatSigned o K (single x 1) y)

variable {D : BasedDiagram} {a b c : Fin D.d → Circle → D.Surface}

/-- **Signed chain maps near the complex structure.**  Every two generic sets and every property
of the paths near the complex structure are shared by a pair of paths with a chain map of the
signed counts for the two systems, with entries on non-negative triangles through `θ` that vanish
at the basepoints and units on the pairs of `R`. -/
def HasNearHatMaps {ha : IsDiagramFamily D a} {hb : IsDiagramFamily D b}
    {hc : IsDiagramFamily D c} {hab : CurveFamily.Crosses a b} {hac : CurveFamily.Crosses a c}
    {A : AnalyticData (withCircles ha hc hac)} {A' : AnalyticData (withCircles ha hb hab)}
    (o : Systems A) (o' : Systems A') (θ : SymmetricProductSpace D.Surface D.d)
    (R : SymmetricProductSpace D.Surface D.d → SymmetricProductSpace D.Surface D.d → Prop) :
    Prop :=
  ∀ Good Good', A.HoldsForGenericPath Good → A'.HoldsForGenericPath Good' →
    ∀ Near Near' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop,
      (∀ᶠ K in 𝓝[{K | A.IsPath K}]
        complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d), Near K) →
      (∀ᶠ K in 𝓝[{K | A'.IsPath K}]
        complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d), Near' K) →
    ∃ J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      A.IsPath J ∧ A'.IsPath J' ∧ Good J ∧ Good' J' ∧ Near J ∧ Near' J' ∧
      ∃ F : (↥(univ : Set (withCircles ha hb hab).Generator) →₀ ℤ) →ₗ[ℤ]
          (↥(univ : Set (withCircles ha hc hac).Generator) →₀ ℤ),
        (∀ x x', F (single x 1) x' ≠ 0 → ∃ f : D.Surface → ℤ,
          IsTriangleDomain a b c x.1.1 θ x'.1.1 f ∧ (∀ v ∈ range D.w, f v = 0) ∧
          ∀ v ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f v) ∧
        F ∘ₗ hatSigned o' J' = hatSigned o J ∘ₗ F ∧
        ∀ x x', R x.1.1 x'.1.1 → IsUnit (F (single x 1) x')

/-- **Signed triangle maps near the complex structure.**  For some data of the two diagrams each
system of `(a, b)` has one of `(a, c)` with signed chain maps near the complex structure. -/
def HasHatTriangleMaps (ha : IsDiagramFamily D a) (hb : IsDiagramFamily D b)
    (hc : IsDiagramFamily D c) (hab : CurveFamily.Crosses a b) (hac : CurveFamily.Crosses a c)
    (θ : SymmetricProductSpace D.Surface D.d)
    (R : SymmetricProductSpace D.Surface D.d → SymmetricProductSpace D.Surface D.d → Prop) :
    Prop :=
  ∃ (A : AnalyticData (withCircles ha hc hac)) (A' : AnalyticData (withCircles ha hb hab)),
    ∀ o' : Systems A', ∃ o : Systems A, HasNearHatMaps o o' θ R

/-- The entries of the signed hat differential. -/
theorem hatSigned_single_apply {E : BasedDiagram} {A : AnalyticData E} (o : Systems A)
    (J : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d))
    (x y : ↥(univ : Set E.Generator)) :
    hatSigned o J (single x 1) y = o.signedCount J x.1 y.1 (IsHatClass E x.1 y.1) := by
  classical
  have := E.finite_generator
  have := Fintype.ofFinite ↥(univ : Set E.Generator)
  simp [hatSigned, CoherentOrientation.signedDifferential, finsum_eq_sum_of_fintype,
    Finsupp.finsetSum_apply, single_apply]

/-- A non-zero entry of the signed hat count has a non-negative domain which vanishes at the
basepoints. -/
theorem exists_domain_of_hatSigned_ne_zero {E : BasedDiagram} (A : AnalyticData E)
    {J : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d)}
    (hJ : A.IsPath J) (o : Systems A) {x y : ↥(univ : Set E.Generator)}
    (h : hatSigned o J (single x 1) y ≠ 0) :
    ∃ (φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper))
      (x.1 : SymmetricProductSpace E.Surface E.d) y.1) (f : E.Surface → ℤ),
      IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f ∧ (∀ v ∈ range E.w, f v = 0) ∧
        ∀ v ∈ offCurves (range ∘ E.lower) (range ∘ E.upper), 0 ≤ f v := by
  classical
  rw [hatSigned_single_apply] at h
  unfold CoherentOrientation.signedCount at h
  obtain ⟨φ, hφ⟩ := not_forall.1 fun h0 => h (finsum_eq_zero_of_forall_eq_zero h0)
  split_ifs at hφ with hP
  · obtain ⟨O, hO, -⟩ : ∃ O ∈ unparametrizedModuli 𝓘(ℝ, Fin E.d → ℂ) J (torus (range ∘ E.lower))
        (torus (range ∘ E.upper)) (x.1 : SymmetricProductSpace E.Surface E.d) y.1 φ,
        o.diskSign J φ O ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hφ (finsum_mem_eq_zero_of_forall_eq_zero hno)
    obtain ⟨u, hu, rfl⟩ := hO
    obtain ⟨f, hf⟩ := exists_isDomain φ
    refine ⟨φ, f, hf, ?_, fun v hv =>
      GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu hv ((hf v hv _).2 rfl)⟩
    rintro _ ⟨i, rfl⟩
    exact ((hf _ (E.w_notMem i) 0).1 ((hP.2 i 0).2 rfl)).symm
  · exact absurd rfl hφ

/-- Signs, squares and a given property are shared by generic paths. -/
theorem holdsForGenericPath_orbitSigns_square {E : BasedDiagram} (hsq : HasHatSquareZero E)
    (A : AnalyticData E)
    {P : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d) → Prop}
    (hP : A.HoldsForGenericPath P) :
    A.HoldsForGenericPath fun J => P J ∧ HasOrbitSigns A J ∧
      ∀ o : Systems A, hatSigned o J ∘ₗ hatSigned o J = 0 := by
  obtain ⟨U, hU, hd, h⟩ := A.toNearlySymmetricData.holdsForGenericPath_forall (ι := Fin 3)
    (P := ![P, HasOrbitSigns A, fun J => ∀ o : Systems A, hatSigned o J ∘ₗ hatSigned o J = 0])
    (fun i => by
      fin_cases i
      exacts [hP, NearlySymmetricData.HoldsForGenericPath.mono
        (holdsForGenericPath_diskSign_eq_one_or A) fun J hJ o => hJ _ (fun _ h => h) o, hsq A])
  exact ⟨U, hU, hd, fun J hJ => ⟨h J hJ 0, h J hJ 1, h J hJ 2⟩⟩

variable {ha : IsDiagramFamily D a} {hb : IsDiagramFamily D b} {hc : IsDiagramFamily D c}
  {hab : CurveFamily.Crosses a b} {hac : CurveFamily.Crosses a c}
  {θ : SymmetricProductSpace D.Surface D.d} {T : D.Surface → D.Surface} {p p' : D.Surface}
  {k₀ i₀ : Fin D.d} {lo₀ hi₀ : ℝ} {Q K : Set D.Surface} {circ : D.Surface → Fin D.d}
  {lo hi : D.Surface → ℝ} {ch : D.Surface → OpenPartialHomeomorph (univ : Set D.Surface) ℂ}
  {qq : D.Surface → ZMod 4 → D.Surface} {side : D.Surface → ℤ}

variable (hcr : IsBirthCrossing (range ∘ a) (range ∘ b) (range ∘ c) k₀ i₀ T p p')
  (hfar : IsWindowData a b Q K circ lo hi ch qq) (hwQ : range D.w ⊆ Q)
  (hcK : Disjoint (circleSet c) K)
  (hK₀ : a k₀ (Circle.exp lo₀) ∈ K ∧ a k₀ (Circle.exp hi₀) ∈ K)
  (hside : ∀ f : D.Surface → ℤ, (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c,
      ∀ u' ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) u,
        f u' = f u) →
    ∀ m n : ℤ, HasJump f (a k₀) hi₀ m → HasJump f (a k₀) lo₀ n →
    ∀ u ∈ Q, ∀ v ∈ Q, v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) u →
      f v - f u = (side v - side u) * (m - n))
  (hW : IsBirthWindows a b circ lo hi T p p' k₀ lo₀ hi₀)
  (hadm : (withCircles ha hb hab).IsAdmissible)
  (hPP : HasSameHatGroups (withCircles ha hc hac) (withCircles ha hc hac))
  (hQQ : HasSameHatGroups (withCircles ha hb hab) (withCircles ha hb hab))
include hcr hfar hwQ hcK hK₀ hside hW hadm hPP hQQ

/-- **A birth.**  Every system of the diagram without the two new crossings has a partner on the
one with them. -/
theorem hasHatPartners_of_birth (hpair : HasHatPairUnits (withCircles ha hc hac) p p')
    (hsq : HasHatSquareZero (withCircles ha hc hac))
    (hsq' : HasHatSquareZero (withCircles ha hb hab))
    (hmaps : HasHatTriangleMaps ha hb hc hab hac θ (IsTranslateBy a T)) :
    HasHatPartners (withCircles ha hc hac) (withCircles ha hb hab) := by
  classical
  obtain ⟨E, par, par', e, hx, hx', hxT, hm, hm', hpts, hwc, hwc₀, hinj⟩ :=
    exists_birthAngles hcr hfar hW
  have := (withCircles ha hb hab).finite_generator
  have hfinY := (withCircles ha hc hac).finite_generator
  set e' := (Equiv.sumCongr (Equiv.Set.univ _) (Equiv.refl _)).trans
    (e.trans (Equiv.Set.univ _).symm) with he'
  have : Finite E := Finite.of_injective (fun m => e (.inr (.inl m)))
    fun m m' h => Sum.inl_injective (Sum.inr_injective (e.injective h))
  have haf := (withCircles ha hb hab).isCurveFamily_lower
  have hbf := (withCircles ha hb hab).isCurveFamily_upper
  have hcf := (withCircles ha hc hac).isCurveFamily_upper
  obtain ⟨A, A', hmap⟩ := hmaps
  refine hasHatPartners_of_mapPairs hPP hQQ A A' fun o' => ?_
  obtain ⟨o, hmap⟩ := hmap o'
  refine ⟨o, fun Good Good' hG hG' => ?_⟩
  obtain ⟨J, J', hJ, hJ', ⟨hgJ, hsJ, hdJ⟩, ⟨hgJ', -, hdJ'⟩, hnJ, -, F, hFsupp, hcomm, hunit⟩ :=
    hmap _ _ (holdsForGenericPath_orbitSigns_square hsq A hG)
      (holdsForGenericPath_orbitSigns_square hsq' A' hG') _ (fun _ => True) (hpair A)
      (Eventually.of_forall fun _ => trivial)
  refine ⟨J, J', hgJ, hgJ', ?_⟩
  have key := bijective_homology_of_finger haf hbf hcf hfar hwQ hcK hadm hK₀ hside e'
    (pX := fun x => x.1.1) (pY := fun y => y.1.1)
    (par := fun i => par (Sum.map (·.1) id i)) (par' := fun i => par' (Sum.map (·.1) id i))
    (by rintro (x | m); exacts [hx x.1, hm m]) (by rintro (x | m); exacts [hx' x.1, hm' m])
    (fun i => hwc _) (fun i => hwc₀ _)
    (fun i j h => (Sum.map_injective.2 ⟨Subtype.val_injective, injective_id⟩) (hinj _ _ h))
    (hdJ' o') (hdJ o) hcomm
    (fun x => hunit x _ ⟨_, fun k => ⟨_, rfl⟩, hx x.1, hxT x.1⟩)
    (fun m => by
      obtain ⟨R, h₁, h₂⟩ := hpts m
      exact hnJ hsJ o _ _ R h₁ h₂)
    (fun x y h => ⟨θ, hFsupp x y h⟩)
    fun y y' h => by
      obtain ⟨φ, f, hf, hfw, hnn⟩ := exists_domain_of_hatSigned_ne_zero A hJ o h
      exact ⟨φ, f, hf, hfw, fun v hv => hnn v fun hv' =>
        hv'.elim (fun h' => hv.1.2 (Or.inl h')) hv.2⟩
  exact ⟨F, hcomm, key.1, key.2⟩

/-- **A death.**  Every system of the diagram with the two new crossings has a partner on the one
without them. -/
theorem hasHatPartners_of_death (hpair : HasHatPairUnits (withCircles ha hc hac) p p')
    (hsq : HasHatSquareZero (withCircles ha hc hac))
    (hmaps : HasHatTriangleMaps ha hc hb hac hab θ fun x v => IsTranslateBy a T v x) :
    HasHatPartners (withCircles ha hb hab) (withCircles ha hc hac) := by
  classical
  obtain ⟨E, par, par', e, hx, hx', hxT, hm, hm', hpts, hwc, hwc₀, hinj⟩ :=
    exists_birthAngles hcr hfar hW
  have := (withCircles ha hb hab).finite_generator
  have hfinY := (withCircles ha hc hac).finite_generator
  set e' := (Equiv.sumCongr (Equiv.Set.univ _) (Equiv.refl _)).trans
    (e.trans (Equiv.Set.univ _).symm) with he'
  have : Finite E := Finite.of_injective (fun m => e (.inr (.inl m)))
    fun m m' h => Sum.inl_injective (Sum.inr_injective (e.injective h))
  have haf := (withCircles ha hb hab).isCurveFamily_lower
  have hbf := (withCircles ha hb hab).isCurveFamily_upper
  have hcf := (withCircles ha hc hac).isCurveFamily_upper
  obtain ⟨A, A', hmap⟩ := hmaps
  refine hasHatPartners_of_mapPairs hQQ hPP A A' fun o' => ?_
  obtain ⟨o, hmap⟩ := hmap o'
  refine ⟨o, fun Good Good' hG hG' => ?_⟩
  obtain ⟨J, J', hJ, hJ', hgJ, ⟨hgJ', hsJ', hdJ'⟩, -, hnJ', F, hFsupp, hcomm, hunit⟩ :=
    hmap _ _ hG (holdsForGenericPath_orbitSigns_square hsq A' hG')
      (fun _ => True) _ (Eventually.of_forall fun _ => trivial) (hpair A')
  refine ⟨J, J', hgJ, hgJ', ?_⟩
  have hoff : (univ \ (circleSet a ∪ circleSet b)) \ circleSet c =
      (univ \ (circleSet a ∪ circleSet c)) \ circleSet b := by
    ext u
    simp only [Set.mem_sdiff, mem_univ, true_and, mem_union]
    tauto
  have key := bijective_homology_of_finger_death haf hbf hcf hfar hwQ hcK hadm hK₀ hside e'
    (pX := fun x => x.1.1) (pY := fun y => y.1.1)
    (par := Sum.elim (fun x => par' (.inl x.1)) fun m => par (.inr m))
    (par' := Sum.elim (fun x => par (.inl x.1)) fun m => par' (.inr m))
    (by rintro (x | m); exacts [hx' x.1, hm m]) (by rintro (x | m); exacts [hx x.1, hm' m])
    (by rintro (x | m) q hq; exacts [(hwc (.inl x.1) q hq).symm, hwc (.inr m) q hq])
    (by rintro (x | m); exacts [(hwc₀ (.inl x.1)).symm, hwc₀ (.inr m)])
    (fun i j hij => Sum.map_injective.2 ⟨Subtype.val_injective, injective_id⟩
      (hinj (Sum.map (·.1) id i) (Sum.map (·.1) id j) fun q hq => by
        rcases i with x | m <;> rcases j with x' | m' <;>
          simpa only [Sum.map_inl, Sum.map_inr, id_eq, Sum.elim_inl, Sum.elim_inr, hwc _ q hq]
            using hij q hq))
    (hdJ' o') hcomm
    (fun x => hunit _ x ⟨_, fun k => ⟨_, rfl⟩, hx x.1, hxT x.1⟩)
    (fun m => by
      obtain ⟨R, h₁, h₂⟩ := hpts m
      exact hnJ' hsJ' o' _ _ R h₁ h₂)
    (fun y x h => by
      obtain ⟨f, hdom, hfw, hnn⟩ := hFsupp y x h
      exact ⟨θ, f, hdom, hfw, fun v hv => hnn v (hoff ▸ hv)⟩)
    fun y y' h => by
      obtain ⟨φ, f, hf, hfw, hnn⟩ := exists_domain_of_hatSigned_ne_zero A' hJ' o' h
      exact ⟨φ, f, hf, hfw, fun v hv => hnn v fun hv' =>
        hv'.elim (fun h' => hv.1.2 (Or.inl h')) hv.2⟩
  exact ⟨F, hcomm, key.1, key.2⟩

end FarFloer.Based

end
