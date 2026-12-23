/-
The sign of a current of framed curves in terms of functions on the union of the curves.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.FramedEnds
import Canon.Lemmas.FloerApplications.Taubes.Signs.CurrentSigns

/-!
# Signs of framed curves

The sign of a current compares framings along its curves, followed by the framings of the ends.  If
the curves are framed, these are framings of operators on the functions on the union of the curves.
So the sign of the current is that of the transport of framings of these operators.

## Main result

* `FarFloer.Taubes.HasCurrentSign.exists_framings`
-/

universe u

open Complex EmbeddedContact Filter Function Manifold3 Set
open SingularInstanton (Border TransportSign)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

/-- **Complex framings**, read along complex linear maps. -/
theorem IsIdentification.exists_isComplexFraming {U T U' T' : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T']
    {F : U →ₗ[ℝ] U'} {G : T →ₗ[ℝ] T'} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    {U0' : Set U'} {T0' : Set T'} {Q0' : Set (U' → ℝ)}
    (h : IsIdentification F G U0 T0 Q0 U0' T0' Q0') {D : U → T} {D' : U' → T'}
    (hD : ∀ u ∈ U0, D' (F u) = G (D u) ∧ (G (D u) ∈ T0' → D u ∈ T0)) {K : U → U} {K' : U' → U'}
    {L : T → T} {L' : T' → T'} (hK : ∀ u, F (K u) = K' (F u)) (hL : ∀ f, G (L f) = L' (G f))
    (hLT : ∀ f ∈ T0, L f ∈ T0) {c' : Border U' T'} (hc : c'.IsComplexFraming D' K' L' U0' T0' Q0') :
    ∃ c, IsReading F G c c' ∧ c.IsComplexFraming D K L U0 T0 Q0 := by
  obtain ⟨k, l, ψ, Q, A, rfl, hQ, hc⟩ := hc
  have h1 (a : Fin k) : ψ a ∈ T0' := by
    have h5 := hc.1 (finProdFinEquiv (a, (0 : Fin 2)))
    have h6 := finProdFinEquiv.symm_apply_apply (a, (0 : Fin 2))
    have h7 : (finProdFinEquiv (a, (0 : Fin 2))).divNat = a := congrArg Prod.fst h6
    have h8 : (finProdFinEquiv (a, (0 : Fin 2))).modNat = 0 := congrArg Prod.snd h6
    replace h5 : (if ((finProdFinEquiv (a, (0 : Fin 2))).modNat : ℕ) = 0 then
      ψ (finProdFinEquiv (a, (0 : Fin 2))).divNat else _) ∈ T0' := h5
    rwa [h8, h7, Fin.val_zero, if_pos rfl] at h5
  choose φ hφ hφψ using fun a => h.bijOn'.surjOn (h1 a)
  have h2 : IsReading F G (.ofComplex L k l φ (fun u => Q (F u)) A) (.ofComplex L' k l ψ Q A) := by
    refine ⟨_, congrArg (Sigma.mk _) (congrArg (Sigma.mk _) (congrArg (·, _)
      (funext fun j => ?_))), fun u => rfl⟩
    change (if (j.modNat : ℕ) = 0 then _ else _) = G (if (j.modNat : ℕ) = 0 then _ else _)
    split
    · exact (hφψ _).symm
    · rw [hL, hφψ]
  refine ⟨_, h2, k, l, φ, _, A, rfl, fun u hu i => ?_, h2.isFraming h hD (fun j => ?_) hc⟩
  · rw [hK]
    exact hQ _ (h.bijOn.mapsTo hu) i
  · change (if (j.modNat : ℕ) = 0 then _ else _) ∈ T0
    split
    exacts [hφ _, hLT _ (hφ _)]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {d : OrientationData α J}

section Lists

variable {ι : Type*} {u : ι → Parametrisation M} {lab : EndLabels u} {n m : ℕ} {e : Fin n ≃ ι}
  {q : Fin m → (sumCurve e u).Domain}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
variable (q) in
/-- Ends of the union as a list of ends of the curves. -/
private def endList : List (Σ k, (u k).Domain) := List.ofFn fun j => ⟨e (q j).1, (q j).2⟩

/-- Ends of the union in the order of the data are a listing. -/
private theorem isListing_endList {s : ℤˣ} (hq : Injective q)
    (hq' : ∀ p, p ∈ range q ↔ p ∈ (sumCurve e u).punctures ∧ onSum e lab.sign p = s)
    (ho : ∀ j j', j ≤ j' →
      Precedes d.order (onSum e lab.orbit (q j)) (onSum e lab.orbit (q j'))) :
    lab.IsListing d s (endList q) := by
  let E := Equiv.sigmaCongrLeft (β := fun k => (u k).Domain) e
  refine ⟨List.nodup_ofFn.2 (E.injective.comp hq), fun x => ?_, List.pairwise_ofFn.2 fun j j' h =>
    ho j j' h.le⟩
  obtain ⟨⟨i, p⟩, rfl⟩ := E.surjective x
  refine List.mem_ofFn.trans ((exists_congr fun j => ?_).trans ((hq' ⟨i, p⟩).trans
    (and_congr_left' toSum_mem_punctures)))
  exact E.injective.eq_iff

/-- The framings of the ends in the list are a chain. -/
private theorem withEnds_endList (b : Border (SectionAlong u) (FormAlong u)) (t : ℝ) :
    lab.withEnds d b (endList q) t = chain b fun j => lab.endBorder d ⟨e (q j).1, (q j).2⟩ t := by
  rw [EndLabels.withEnds, endList, List.ofFn_eq_map, List.foldl_map]
  rfl

/-- The translation as a function. -/
private theorem exists_translation [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hu : ∀ k, (u k).IsCurve α J)
    (hi : ∀ k, ∀ z ∈ (u k).interior, Injective (curveDeriv (u k) z))
    {X : (sumCurve e u).Domain → ℂ} {T : (sumCurve e u).Domain → ℂ →L[ℝ] ℂ}
    {F : ((sumCurve e u).Domain → ℂ) →ₗ[ℝ] SectionAlong u}
    {G : ((sumCurve e u).Domain → ℂ) →ₗ[ℝ] FormAlong u}
    (hI : IsIdentification F G (surfaceSpace (sumCurve e u) (onSum e lab.sign))
      (surfaceSpace (sumCurve e u) (onSum e lab.sign)) (surfaceForms (sumCurve e u))
      (normalSections α J u) (normalTargets α J u) (normalForms u))
    (hD : ∀ (b : (k : ι) → (u k).Domain → ℝ), ∀ f ∈ surfaceSpace (sumCurve e u) (onSum e lab.sign),
      let D := surfaceOperator (sumCurve e u) X (fun z => partlyComplex (onSum e b z) (T z)) f
      normalOperator α J u b (F f) = G D ∧
        (G D ∈ normalTargets α J u → D ∈ surfaceSpace (sumCurve e u) (onSum e lab.sign))) :
    ∃ t ∈ surfaceSpace (sumCurve e u) (onSum e lab.sign),
      surfaceOperator (sumCurve e u) X T t = 0 ∧ F t = translationField α J u := by
  obtain ⟨h1, h2⟩ := translationField_mem_normalSections hα hn hJ hu hi
  obtain ⟨t, ht, htF⟩ := hI.bijOn.surjOn h1
  have h3 : (fun z => partlyComplex (onSum e (0 : (k : ι) → (u k).Domain → ℝ) z) (T z)) = T :=
    funext fun z => partlyComplex_zero (T z)
  obtain ⟨h4, h5⟩ := hD 0 t ht
  rw [h3, htF, h2, ← map_zero G] at h4
  rw [h3, ← h4] at h5
  exact ⟨t, ht, hI.bijOn'.injOn (h5 (hI.bijOn'.mapsTo (Submodule.zero_mem _)))
    (Submodule.zero_mem _) h4.symm, htF⟩

end Lists

variable [CompactSpace M] [T2Space M] {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} {a₀ : ℤ}
  {u : ↥𝒞.support → Parametrisation M} {lab : EndLabels u} {n : ℕ} {e : Fin n ≃ ↥𝒞.support}
  (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
  (hp : IsAdmissibleOrbitSet α p) (hm : IsAdmissibleOrbitSet α m)
  (hs : HasCurrentSign d p m 𝒞 a₀) (h : lab.IsLabelling d)
include hα hn hJ hp hm hs h

/-- The sign of the transport of framings on functions is that of the current. -/
private theorem eq_of_transportSign (hu : Parametrises α J p m 𝒞 u)
    (hi : ∀ k, ∀ z ∈ (u k).interior, Injective (curveDeriv (u k) z))
    {X : (sumCurve e u).Domain → ℂ} {T : (sumCurve e u).Domain → ℂ →L[ℝ] ℂ}
    {F : ((sumCurve e u).Domain → ℂ) →ₗ[ℝ] SectionAlong u}
    {G : ((sumCurve e u).Domain → ℂ) →ₗ[ℝ] FormAlong u}
    (hI : IsIdentification F G (surfaceSpace (sumCurve e u) (onSum e lab.sign))
      (surfaceSpace (sumCurve e u) (onSum e lab.sign)) (surfaceForms (sumCurve e u))
      (normalSections α J u) (normalTargets α J u) (normalForms u))
    (hD : ∀ (b : (k : ↥𝒞.support) → (u k).Domain → ℝ),
      ∀ f ∈ surfaceSpace (sumCurve e u) (onSum e lab.sign),
        let D := surfaceOperator (sumCurve e u) X
          (fun z => partlyComplex (onSum e b z) (T z)) f
        normalOperator α J u b (F f) = G D ∧
          (G D ∈ normalTargets α J u → D ∈ surfaceSpace (sumCurve e u) (onSum e lab.sign)))
    {b c : Border (SectionAlong u) (FormAlong u)} (hb : IsTranslationBorder α J u b)
    (hc : IsComplexNormalFraming α J u c)
    {β γ : Border ((sumCurve e u).Domain → ℂ) ((sumCurve e u).Domain → ℂ)}
    (hβ : IsReading F G β b) (hγ : IsReading F G γ c) {l : ℤˣ → ℕ}
    {q : (s : ℤˣ) → Fin (l s) → (sumCurve e u).Domain}
    (hq : ∀ s, Injective (q s) ∧
      (∀ p, p ∈ range (q s) ↔ p ∈ (sumCurve e u).punctures ∧ onSum e lab.sign p = s) ∧
      ∀ j j', j ≤ j' →
        Precedes d.order (onSum e lab.orbit (q s j)) (onSum e lab.orbit (q s j')))
    {f : (s : ℤˣ) → Fin (l s) → ℝ →
      Border ((sumCurve e u).Domain → ℂ) ((sumCurve e u).Domain → ℂ)}
    (hf : ∀ s j, ∀ᶠ t in atTop, IsReading F G (f s j t)
      (lab.endBorder d ⟨e (q s j).1, (q s j).2⟩ ((s : ℤ) * t))) {a : ℤ} (ha : a ≠ 0)
    (ht : ∀ᶠ t in atTop, TransportSign (fun x => surfaceOperator (sumCurve e u) X fun z =>
      partlyComplex ((1 - x) * onSum e (lab.switchFunction t (switchValue (- -1))) z +
        x * onSum e (lab.switchFunction t (switchValue (-1))) z) (T z))
          (surfaceSpace (sumCurve e u) (onSum e lab.sign))
          (surfaceSpace (sumCurve e u) (onSum e lab.sign)) (surfaceForms (sumCurve e u))
          (chain β fun j => f (-1) j t) (chain γ fun j => f 1 j t) a) : a₀ = a := by
  have hord : lab.IsOrderedLabelling d (endList (q (-1))) (endList (q 1)) :=
    ⟨h, isListing_endList (hq _).1 (hq _).2.1 (hq _).2.2,
      isListing_endList (hq _).1 (hq _).2.1 (hq _).2.2⟩
  obtain ⟨a', ha', hg, -⟩ := exists_carriesWithSign hα hn hJ d hp hm hu hu hi hi hord hord hb hc hb hc
  have h1 : a' = a₀ := hs.2 a' (isGivenSign_iff.2
    ⟨ha', u, hu, hi, lab, _, _, b, c, hord, hb, hc, hg⟩)
  have hQ (s) : ∀ᶠ t : ℝ in atTop, ∀ j i, (fun η => (lab.endBorder d ⟨e (q s j).1, (q s j).2⟩
      ((s : ℤ) * t)).Q η i) ∈ normalForms u := eventually_all.2 fun j => by
    obtain ⟨h2, h3⟩ := ((hq s).2.1 _).1 ⟨j, rfl⟩
    have h4 := h.eventually_mem_normalForms hα hn hJ (toSum_mem_punctures.1 h2)
      ((h.isEndCover hp hm hu).1 _ _ (toSum_mem_punctures.1 h2))
    rwa [show lab.sign (e (q s j).1) (q s j).2 = s from h3] at h4
  obtain ⟨T₀, hT₀⟩ := hg
  obtain ⟨t, h2, h3, h4, h5, h6, h7⟩ := ((eventually_ge_atTop T₀).and (ht.and
    ((eventually_all.2 (hf (-1))).and ((eventually_all.2 (hf 1)).and ((hQ (-1)).and
      (hQ 1)))))).exists
  have h8 := hT₀ t h2
  have h9 (x : ℝ) : (fun z => partlyComplex
      ((1 - x) * onSum e (lab.switchFunction t (switchValue (- -1))) z +
        x * onSum e (lab.switchFunction t (switchValue (-1))) z) (T z)) =
      fun z => partlyComplex (onSum e (lab.switchFunction t x) z) (T z) := by
    rw [show switchValue (- -1) = 0 by norm_num [switchValue],
      show switchValue (-1) = 1 by norm_num [switchValue]]
    simp only [onSum, lab.switchFunction_eq t x]
  simp only [h9] at h3
  obtain ⟨h10, h11⟩ := h3.isFraming ha
  have h12 := IsReading.transportSign hI (fun x _ f hf => hD (lab.switchFunction t x) f hf)
    (hβ.chain h4) (hγ.chain h5) (forall_mem_chain hb.2.2.1.2.1 h6)
    (forall_mem_chain hc.isFraming_and_even.1.2.1 h7) h10 h11 h3
  refine h1.symm.trans (h8.eq_sign ?_)
  rw [withEnds_endList, withEnds_endList]
  simpa using h12

omit [CompactSpace M] hn hp hm h in
/-- Curves with the images of the components parametrise the current. -/
private theorem parametrises_of_image_eq (hu : ∀ k, (u k).IsCurve α J)
    (hi : ∀ k : ↥𝒞.support, (u k).image = k) : Parametrises α J p m 𝒞 u := by
  obtain ⟨-, u₀, -, ⟨h1, h2, P, N, h3, h4⟩, -⟩ := hs.1
  refine ⟨hu, hi, P, N, fun k => ?_, h4⟩
  obtain ⟨φ, hφ⟩ := exists_isReparametrisation hα hJ (h1 k) (hu k) ((h2 k).trans (hi k).symm)
  have := (h1 k).2.2.2.1
  have := (hu k).2.2.2.1
  exact hφ.hasEnds (h3 k)

/-- **Signs of framed curves.** The sign of a current of framed curves is that of the transport of
framings on the functions on the union of the curves. The frame of the curve `k` at the puncture `p`
is the function `ρ k p` of the angle in the frame of the data. -/
theorem HasCurrentSign.exists_framings (hu : ∀ k : ↥𝒞.support, (u k).image = k)
    {l : (k : ↥𝒞.support) → (u k).Domain → ℤ} {E : (k : ↥𝒞.support) → (u k).Domain → ℝ × Space}
    {X : (k : ↥𝒞.support) → (u k).Domain → ℂ} {T : (k : ↥𝒞.support) → (u k).Domain → ℂ →L[ℝ] ℂ}
    {A : (k : ↥𝒞.support) → (u k).Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hf : ∀ k, IsFramedCurve α J (u k) (lab.sign k) (l k) (E k) (X k) (T k) (A k))
    {ρ : (k : ↥𝒞.support) → (u k).Domain → ℝ → ℂ}
    (hρ : ∀ k, ∀ p ∈ (u k).punctures, Continuous (ρ k p) ∧ Periodic (ρ k p) 1 ∧
      (∀ t, ‖ρ k p t‖ = 1) ∧ ∃ W : (u k).Domain → ℂ,
        (∀ᶠ z in 𝓝[≠] p, E k z = complexLine α J ((u k).map z).2 (normalPart α J (u k) z
          (0, d.frame (lab.orbit k p) ((u k).map z).2)) (W z)) ∧
        Tendsto (fun z => W z - ρ k p (endCoordinate (u k) p (lab.sign k p) z).im) (𝓝[≠] p)
          (𝓝 0))
    (e : Fin n ≃ ↥𝒞.support) :
    let C := sumCurve e u
    let σ : C.Domain → ℤˣ := onSum e lab.sign
    let X' : C.Domain → ℂ := onSum e X
    let S : C.Domain → ℂ →L[ℝ] ℂ := onSum e T
    ∃ β γ : Border (C.Domain → ℂ) (C.Domain → ℂ),
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), IsBaseFraming C σ X' S δ 0 β ∧ IsBaseFraming C σ X' S δ 1 γ) ∧
      (∃ t ∈ surfaceSpace C σ, surfaceOperator C X' S t = 0 ∧
        (∀ i, ∀ z ∈ (u (e i)).interior, complexLine α J ((u (e i)).map z).2 (E (e i) z) (t ⟨i, z⟩) =
          normalPart α J (u (e i)) z (1, 0)) ∧ β.m = 0 ∧ β.n = 1 ∧ ∀ i, 0 < β.Q t i) ∧
      γ.IsComplexFraming (surfaceOperator C X' fun z => complexPart (S z)) (fun f z => I * f z)
        (fun f z => I * f z) (surfaceSpace C σ) (surfaceSpace C σ) (surfaceForms C) ∧
      ∀ {m : ℤˣ → ℕ} {q : (s : ℤˣ) → Fin (m s) → C.Domain},
        (∀ s, Injective (q s) ∧ (∀ p, p ∈ range (q s) ↔ p ∈ C.punctures ∧ σ p = s) ∧
          ∀ j j', j ≤ j' →
            Precedes d.order (onSum e lab.orbit (q s j)) (onSum e lab.orbit (q s j'))) →
        ∃ (f : (s : ℤˣ) → Fin (m s) → ℝ → Border (C.Domain → ℂ) (C.Domain → ℂ))
          (b : ℤˣ → ℝ → C.Domain → ℝ),
          (∀ s j, IsNearEnd C (q s j) s (onSum e l (q s j)) atTop (fun t => (s : ℤ) * t) (f s j)
            (turnedBorder (onSum e lab.turn (q s j)) (onSum e ρ (q s j))
              (d.framing (onSum e lab.orbit (q s j)) (onSum e lab.cover (q s j))))) ∧
          (∀ (s : ℤˣ) {K H r}, AreNecks σ (onSum e l) X' (q s) K H r →
            AreSwitches C σ (fun p => switchValue (σ p)) (q s) H (switchValue (-s)) atTop
              (fun t _ => t) (b s)) ∧
          ∀ a : ℤ, (∀ᶠ t in atTop, TransportSign (fun x => surfaceOperator C X' fun z =>
              partlyComplex ((1 - x) * b (-1) t z + x * b 1 t z) (S z)) (surfaceSpace C σ)
                (surfaceSpace C σ) (surfaceForms C) (chain β fun j => f (-1) j t)
                  (chain γ fun j => f 1 j t) a) → a ≠ 0 → a₀ = a := by
  replace hu := parametrises_of_image_eq hα hJ hs (fun k => (hf k).isCurve) hu
  have hi (k) := (hf k).injective_curveDeriv
  obtain ⟨F, G, hF, hG, hI, hD⟩ := exists_isIdentification_frames hα hn hJ hf e
  obtain ⟨-, u₀, hu₀, -, -, -, -, b₀, -, -, hb₀, -⟩ := isGivenSign_iff.1 hs.1
  choose φ hφ using fun k => exists_isReparametrisation hα hJ (hu.isCurve k) (hu₀.isCurve k)
    ((hu.image_eq k).trans (hu₀.image_eq k).symm)
  obtain ⟨b, hb, -⟩ := hb₀.exists_isReading hα hJ hu.isCurve hu₀.isCurve hφ
  obtain ⟨c, hc⟩ := exists_isComplexNormalFraming hα hn hJ hu.isCurve hi
  obtain ⟨β, hβ, hβ'⟩ := hI.exists_isReading hb.2.2.1.1
  have hK (f : (sumCurve e u).Domain → ℂ) : F (fun z => I * f z) = rotateSection α J u (F f) := by
    funext k z
    obtain ⟨i, rfl⟩ := e.surjective k
    rw [hF, rotateSection, hF, complexStructure_complexLine hα hJ]
  have hL (f : (sumCurve e u).Domain → ℂ) : G (fun z => I * f z) = rotateForm α J u (G f) := by
    funext k z
    obtain ⟨i, rfl⟩ := e.surjective k
    refine ContinuousLinearMap.ext fun a => ?_
    rw [hG, rotateForm, ContinuousLinearMap.comp_apply, hG, complexStructure_complexLine hα hJ,
      mul_assoc]
  obtain ⟨γ, hγ, hγ'⟩ := hI.exists_isComplexFraming (hD 1) hK hL (fun f => I_mul_mem_surfaceFields)
    hc
  obtain ⟨t, ht, ht0, htF⟩ := exists_translation hα hn hJ hu.isCurve hi hI hD
  have h1 : β.m = 0 ∧ β.n = 1 ∧ ∀ i, 0 < β.Q t i := by
    obtain ⟨Q, rfl, hQ⟩ := id hβ
    refine ⟨hb.1, hb.2.1, fun i => ?_⟩
    rw [← hQ, htF]
    exact hb.2.2.2 i
  have h2 : γ.IsFraming (surfaceOperator (sumCurve e u) (onSum e X) fun z => partlyComplex 1
      (onSum e T z)) (surfaceSpace (sumCurve e u) (onSum e lab.sign))
        (surfaceSpace (sumCurve e u) (onSum e lab.sign)) (surfaceForms (sumCurve e u)) ∧
      Even γ.m := by
    obtain ⟨k, _, _, _, _, rfl, -, h3⟩ := id hγ'
    exact ⟨h3, even_two.mul_left k⟩
  have hend (p : (sumCurve e u).Domain) : ∃ f : ℝ → Border ((sumCurve e u).Domain → ℂ)
      ((sumCurve e u).Domain → ℂ), p ∈ (sumCurve e u).punctures → (∀ᶠ t in atTop,
        IsReading F G (f t) (lab.endBorder d ⟨e p.1, p.2⟩ ((onSum e lab.sign p : ℤˣ) * t))) ∧
      IsNearEnd (sumCurve e u) p (onSum e lab.sign p) (onSum e l p) atTop
        (fun t => (onSum e lab.sign p : ℤˣ) * t) f (turnedBorder (onSum e lab.turn p) (onSum e ρ p)
          (d.framing (onSum e lab.orbit p) (onSum e lab.cover p))) := by
    by_cases hp' : p ∈ (sumCurve e u).punctures
    swap
    · exact ⟨fun _ => β, fun h => (hp' h).elim⟩
    have h3 := toSum_mem_punctures.1 hp'
    obtain ⟨h4, h5, h6, W, h7, h8⟩ := hρ _ _ h3
    obtain ⟨f, h9⟩ := exists_isNearEnd_frames hα hn hJ h hf hF hG hI h3
      ((h.isEndCover hp hm hu).1 _ _ h3) h4 h5 h6 h7 h8
    exact ⟨f, fun _ => h9⟩
  choose f hf' using hend
  refine ⟨β, γ, ?_, ⟨t, ht, ht0, fun i z hz => ?_, h1⟩, ?_, fun {l' q} hq =>
    ⟨fun s j => f (q s j), fun s t => onSum e (lab.switchFunction t (switchValue (-s))),
      fun s j => ?_, fun s K H r hN => ?_, fun a ha ha0 => ?_⟩⟩
  · filter_upwards [eventually_all.2 fun j => eventually_mem_decayingSpace (hβ' j),
      eventually_all.2 fun j => eventually_mem_decayingSpace (h2.1.1 j)] with δ h3 h4
    exact ⟨⟨hβ.isFraming hI (hD 0) hβ' hb.2.2.1, h3, h1.1 ▸ Even.zero⟩, h2.1, h4, h2.2⟩
  · exact (hF t i z).symm.trans ((congrFun (congrFun htF (e i)) z).trans (if_neg hz))
  · simp only [← partlyComplex_one]
    exact hγ'
  · obtain ⟨h3, h4⟩ := ((hq s).2.1 _).1 ⟨j, rfl⟩
    have h5 := (hf' _ h3).2
    rwa [h4] at h5
  · have h3 := EndLabels.areSwitches (lab := lab) (lab' := lab) (φ := fun k => .refl _) (c := 0)
      hu.isCurve (fun k => ⟨contMDiff_id, contMDiff_id, fun _ => Iff.rfl, fun _ _ => rfl⟩)
      (fun _ _ _ => rfl) (fun i p _ => tendsto_const_nhds.congr fun z => (sub_self _).symm) hN
      (fun j => (((hq s).2.1 _).1 ⟨j, rfl⟩).2) fun p hp hs => ((hq s).2.1 p).2 ⟨hp, hs⟩
    simpa using h3
  · have h3 (s j) : ∀ᶠ t in atTop, IsReading F G (f (q s j) t)
        (lab.endBorder d ⟨e (q s j).1, (q s j).2⟩ ((s : ℤ) * t)) := by
      obtain ⟨h3, h4⟩ := ((hq s).2.1 _).1 ⟨j, rfl⟩
      have h5 := (hf' _ h3).1
      rwa [h4] at h5
    exact eq_of_transportSign hα hn hJ hp hm hs h hu hi hI hD hb hc hβ hγ hq
      (f := fun s j => f (q s j)) h3 ha0 ha

end FarFloer.Taubes
