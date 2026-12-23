/-
The signs of framings along holomorphic curves that are followed by framings far out in the ends.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.CurveSwitches
import Canon.Lemmas.FloerApplications.Taubes.Gluing.NearEnds
import Canon.Lemmas.FloerApplications.Taubes.Gluing.SwitchedTransport
import Canon.Lemmas.FloerApplications.Taubes.Signs.ReparametrisedFramings

/-!
# Signs of framings along curves

Let a framing along holomorphic curves be followed by the framings of the ends of one sign, carried
far out.  On functions on the curves it has a sign, the same for all parametrisations of the curves.

## Main definition

* `FarFloer.Taubes.SectionModel.FramesLike`: framings in other parametrisations that give the same
  orientation.

## Main results

* `FarFloer.Taubes.SectionModel.eventually_framesLike`: framings of the normal operator.
* `FarFloer.Taubes.SectionModel.exists_hasSign`: the sign.
-/

universe u

open Complex EmbeddedContact Filter Manifold3 Set Topology
open FurtherProofs.InstantonKnot
open SingularInstanton (Border relSign relSign_comm isFraming_of_relSign_ne_zero)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

section Borders

variable {U T U' T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T'] {F : U →ₗ[ℝ] U'}
  {G : T →ₗ[ℝ] T'} {n : ℕ}

/-- Borders read in two steps. -/
theorem IsReading.comp {U'' T'' : Type*} [AddCommGroup U''] [Module ℝ U''] [AddCommGroup T'']
    [Module ℝ T''] {F' : U' →ₗ[ℝ] U''} {G' : T' →ₗ[ℝ] T''} {b : Border U T} {b' : Border U' T'}
    {b'' : Border U'' T''} (h : IsReading F G b b') (h' : IsReading F' G' b' b'') :
    IsReading (F' ∘ₗ F) (G' ∘ₗ G) b b'' := by
  obtain ⟨Q, rfl, hQ⟩ := h
  obtain ⟨Q', rfl, hQ'⟩ := h'
  exact ⟨Q', rfl, fun u => (hQ' (F u)).trans (hQ u)⟩

/-- Borders written one after the other. -/
theorem IsReading.chain {b : Border U T} {b' : Border U' T'} {f : Fin n → Border U T}
    {f' : Fin n → Border U' T'} (hb : IsReading F G b b') (hf : ∀ k, IsReading F G (f k) (f' k)) :
    IsReading F G (chain b f) (chain b' f') := by
  have h (L : List (Fin n)) : ∀ {b : Border U T} {b' : Border U' T'}, IsReading F G b b' →
      IsReading F G (L.foldl (fun g k => g.append (f k)) b)
        (L.foldl (fun g k => g.append (f' k)) b') := by
    induction L with
    | nil => exact fun h => h
    | cons k L ih => exact fun h => ih (h.append (hf k))
  exact h _ hb

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] in
/-- The forms of borders written one after the other. -/
theorem forall_mem_chain {Q₀ : Set (U → ℝ)} {b : Border U T} {f : Fin n → Border U T}
    (hb : ∀ i, (fun u => b.Q u i) ∈ Q₀) (hf : ∀ k i, (fun u => (f k).Q u i) ∈ Q₀) :
    ∀ i, (fun u => (FarFloer.Taubes.chain b f).Q u i) ∈ Q₀ := by
  have h (L : List (Fin n)) : ∀ {b : Border U T}, (∀ i, (fun u => b.Q u i) ∈ Q₀) →
      ∀ i, (fun u => (L.foldl (fun g k => g.append (f k)) b).Q u i) ∈ Q₀ := by
    induction L with
    | nil => exact fun h => h
    | cons k L ih =>
      refine fun {b} h => ih (b := b.append (f k)) fun i => ?_
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · have h1 : (fun u => (b.append (f k)).Q u (Fin.castAdd _ i)) = fun u => b.Q u i :=
          funext fun u => Fin.append_left _ _ i
        exact h1 ▸ h i
      · have h1 : (fun u => (b.append (f k)).Q u (Fin.natAdd _ i)) = fun u => (f k).Q u i :=
          funext fun u => Fin.append_right _ _ i
        exact h1 ▸ hf k i
  exact h _ hb

end Borders

/-- Each admitted function decays at some rate. -/
theorem eventually_mem_decayingSpace {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
    {f : v.Domain → ℂ} (hf : f ∈ surfaceSpace v σ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), f ∈ decayingSpace v σ δ := by
  refine (eventually_all_finset v.punctures).2 (fun p hp => ?_) |>.mono fun δ h => ⟨hf, h⟩
  by_cases h : σ p = 1
  · obtain ⟨δ₀, hδ₀, h1⟩ := (hf.2.2 p hp).1 h
    filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ _
    exact h1.trans (isBigO_exp_exp (by simpa [h] using hδ.2))
  · exact .of_forall fun _ h' => (h h').elim

/-- Far out in an end the forms of the borders are admitted. -/
theorem IsNearEnd.eventually_mem {M : Type u} {v : Parametrisation M} {p : v.Domain} {s : ℤˣ}
    {m : ℤ} {ι : Type*} {l : Filter ι} {x : ι → ℝ} {f : ι → Border (v.Domain → ℂ) (v.Domain → ℂ)}
    {g : Border CylinderField CylinderField} (h : IsNearEnd v p s m l x f g) :
    ∀ᶠ i in l, ∀ k, (fun u => (f i).Q u k) ∈ surfaceForms v := by
  obtain ⟨ψ, Q, h1, -, h2⟩ := h
  have h3 : ∀ᶠ i in l, ∀ k, (fun u => Q i u k) ∈ surfaceForms v := eventually_all.2 fun k => by
    obtain ⟨y, w, -, -, -, h4, -, h5, -⟩ := h2 k
    exact h5.mono fun i hi => ⟨y i, hi.1, w i, h4 i⟩
  filter_upwards [h1, h3] with i hi hi'
  rw [hi]
  exact hi'

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ι : Type*} {u u' : ι → Parametrisation M} {n m : ℕ}
  {d : OrientationData α J} {lab : EndLabels u} {lab' : EndLabels u'} {e : Fin n ≃ ι}

/-- The framing of the end at `p` in the frames of the curves, turned `j` times over itself. -/
private def SectionModel.endModel (S : SectionModel d lab e) (p : (sumCurve e u).Domain) (j : ℤ) :
    Border CylinderField CylinderField :=
  turnBorder (S.turns (e p.1) p.2) (lab.turn (e p.1) p.2 + j / lab.cover (e p.1) p.2)
    (d.framing (lab.orbit (e p.1) p.2) (lab.cover (e p.1) p.2))

/-- The border `b'` along the curves `u'`, read on functions on the curves `u`, frames the operator
that is deformed by the constant `b₀`, with vectors that decay at the rate `δ`, and orients it like
`β`. -/
def SectionModel.FramesLike (S : SectionModel d lab e)
    {φ : (k : ι) → (u k).Domain ≃ₜ (u' k).Domain} (hφ : ∀ k, IsReparametrisation (u k) (u' k) (φ k))
    (δ b₀ : ℝ) (β : Border ((sumCurve e u).Domain → ℂ) ((sumCurve e u).Domain → ℂ))
    (b' : Border (SectionAlong u') (FormAlong u')) : Prop :=
  (∀ i, (fun η => b'.Q η i) ∈ normalForms u') ∧
    ∃ β', IsBaseFraming (sumCurve e u) (onSum e lab.sign) S.field S.potential δ b₀ β' ∧
      relSign (surfaceOperator (sumCurve e u) S.field fun z => partlyComplex b₀ (S.potential z))
        (surfaceSpace (sumCurve e u) (onSum e lab.sign))
        (surfaceSpace (sumCurve e u) (onSum e lab.sign)) (surfaceForms (sumCurve e u)) β β' = 1 ∧
      IsReading ((sectionEquiv φ).toLinearMap ∘ₗ S.toSection)
        ((formEquiv hφ).toLinearMap ∘ₗ S.toForm) β' b'

section Reading

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (S : SectionModel d lab e)
  {b₀ : ℝ} {β : Border ((sumCurve e u).Domain → ℂ) ((sumCurve e u).Domain → ℂ)}
  {b : Border (SectionAlong u) (FormAlong u)} (hβ : IsReading S.toSection S.toForm β b)
  (hβ' : ∀ j, β.ψ j ∈ surfaceSpace (sumCurve e u) (onSum e lab.sign))
include hα hJ hβ hβ'

/-- Framings along the curves, read on functions. -/
theorem SectionModel.eventually_isBaseFraming
    (hb : b.IsFraming (normalOperator α J u fun _ _ => b₀) (normalSections α J u)
      (normalTargets α J u) (normalForms u)) (hm : Even b.m) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    IsBaseFraming (sumCurve e u) (onSum e lab.sign) S.field S.potential δ b₀ β := by
  have h1 : β.IsFraming (S.operator fun _ _ => b₀) (surfaceSpace (sumCurve e u) (onSum e lab.sign))
      (surfaceSpace (sumCurve e u) (onSum e lab.sign)) (surfaceForms (sumCurve e u)) :=
    hβ.isFraming S.isIdentification (fun f hf => S.normalOperator_toSection_and hα hJ hf) hβ' hb
  have h2 : Even β.m := by
    obtain ⟨Q, rfl, -⟩ := hβ
    exact hm
  filter_upwards [eventually_all.2 fun j => eventually_mem_decayingSpace (hβ' j)] with δ hδ
  exact ⟨h1, hδ, h2⟩

/-- Framings along reparametrised curves that give the same orientation. -/
theorem SectionModel.eventually_framesLike {φ : (k : ι) → (u k).Domain ≃ₜ (u' k).Domain}
    (hφ : ∀ k, IsReparametrisation (u k) (u' k) (φ k)) {b₁ : Border (SectionAlong u) (FormAlong u)}
    (hs : relSign (normalOperator α J u fun _ _ => b₀) (normalSections α J u) (normalTargets α J u)
      (normalForms u) b b₁ = 1) (hm : Even b₁.m) {b' : Border (SectionAlong u') (FormAlong u')}
    (hb' : IsReading (sectionEquiv φ).toLinearMap (formEquiv hφ).toLinearMap b₁ b')
    (hQ : ∀ i, (fun η => b'.Q η i) ∈ normalForms u') :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.FramesLike hφ δ b₀ β b' := by
  obtain ⟨hb, hb₁, -⟩ := isFraming_of_relSign_ne_zero (hs.trans_ne one_ne_zero)
  obtain ⟨β', hβ₁, hβ₁'⟩ := S.isIdentification.exists_isReading hb₁.1
  have hD (f) (hf : f ∈ surfaceSpace (sumCurve e u) (onSum e lab.sign)) :=
    S.normalOperator_toSection_and hα hJ (b := fun _ _ => b₀) hf
  have h1 := hβ.relSign_eq S.isIdentification hD hβ₁
    (hβ.isFraming S.isIdentification hD hβ' hb) (hβ₁.isFraming S.isIdentification hD hβ₁' hb₁) hb
    hb₁
  filter_upwards [S.eventually_isBaseFraming hα hJ hβ₁ hβ₁' hb₁ hm] with δ hδ
  exact ⟨hQ, β', hδ, h1.symm.trans hs, hβ₁.comp hb'⟩

end Reading

variable [CompactSpace M] [T2Space M] (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsCompatibleStructure α J) (h : lab.IsLabelling d)
  (hc : ∀ k, ∀ p ∈ (u k).punctures, IsEndCover α (lab.orbit k p) (lab.cover k p))
  (S : SectionModel d lab e)
include hα hn hJ h hc

/-- The framings of the ends in the frames of the curves. -/
private theorem SectionModel.endModel_spec {p : (sumCurve e u).Domain}
    (hp : p ∈ (sumCurve e u).punctures) (j : ℤ) :
    relSign (cylinderOperator (switchedPotential (S.limit p) fun t => complexPart (S.limit p t)))
        cylinderFields cylinderFields cylinderForms (S.endModel p 0) (S.endModel p j) = 1 ∧
      (∀ i, ∃ D : ℝ, ∀ s t, D < |s| → (S.endModel p j).ψ i s t = 0) ∧ Even (S.endModel p j).m := by
  obtain ⟨i, p⟩ := p
  replace hp : p ∈ (u (e i)).punctures := toSum_mem_punctures.1 hp
  have hO := (h (e i) p hp).1.mem_reebOrbits
  obtain ⟨φ, hφ, -⟩ := id hn
  obtain ⟨γ, -, -, hγ⟩ := d.isReebOrbit _ hO
  obtain ⟨-, h1, h2⟩ := d.isFraming _ hO _ (hc (e i) p hp) φ hφ (γ 0) hγ
  refine ⟨?_, fun k => ?_, h1⟩
  · have h3 := d.relSign_turnBorder hα hn hJ hO (hc (e i) p hp) hφ hγ (S.turns (e i) p) j
      (lab.turn (e i) p)
    rw [← S.limit_eq i p hp φ hφ _ hγ] at h3
    have h4 : S.endModel ⟨i, p⟩ 0 = turnBorder (S.turns (e i) p) (lab.turn (e i) p)
        (d.framing (lab.orbit (e i) p) (lab.cover (e i) p)) := by
      simp [endModel]
    rw [h4]
    exact (relSign_comm (U0 := cylinderSubmodule) (T0 := cylinderSubmodule)
      (isLinearOn_cylinderOperator _).isLinearMap).trans h3
  · obtain ⟨D, hD⟩ := h2 k
    refine ⟨D, fun s t hs => ?_⟩
    change exp _ * _ = 0
    rw [hD _ _ hs, mul_zero]

variable (hu : ∀ k, (u k).IsCurve α J)
include hu

/-- **The sign of a framing followed by framings of the ends of one sign**, carried far out. -/
theorem SectionModel.exists_hasSign [CompactSpace (sumCurve e u).Domain]
    [T2Space (sumCurve e u).Domain] [IsManifold 𝓘(ℂ) ω (sumCurve e u).Domain] {r δ : ℝ}
    {G : (sumCurve e u).Domain → ℝ}
    (hG : IsHeight (sumCurve e u) (onSum e lab.sign) (fun _ => -r) G) (hr : 0 < r) (hrδ : r < δ)
    (hA : ∀ p ∈ (sumCurve e u).punctures, ∀ c ∈ Ioc 0 δ,
      IsNondegeneratePotential (fun t => S.limit p t - c • .id ℝ ℂ) ∧
        IsNondegeneratePotential fun t => complexPart (S.limit p t) - c • .id ℝ ℂ)
    {ν : BorderFunction (testSpace S.isSurfaceField).fields (testSpace S.isSurfaceField).values}
    (hν : Orients (deformedOperators S.potential (fun p => switchValue (onSum e lab.sign p))
      S.isSurfaceField hG) ν) {s : ℤˣ} {q : Fin m → (sumCurve e u).Domain}
    (hq : Function.Injective q)
    (hq' : ∀ p, p ∈ range q ↔ p ∈ (sumCurve e u).punctures ∧ onSum e lab.sign p = s)
    {β : Border ((sumCurve e u).Domain → ℂ) ((sumCurve e u).Domain → ℂ)}
    (hβ : IsBaseFraming (sumCurve e u) (onSum e lab.sign) S.field S.potential δ (switchValue (-s))
      β) : ∃ a : ℤ, a * a = 1 ∧ ∀ {u' : ι → Parametrisation M}
      {φ : (k : ι) → (u k).Domain ≃ₜ (u' k).Domain} {lab' : EndLabels u'}
      {b' : Border (SectionAlong u') (FormAlong u')} (_ : ∀ k, (u' k).IsCurve α J)
      (hφ : ∀ k, IsReparametrisation (u k) (u' k) (φ k)), lab'.IsLabelling d →
      S.FramesLike hφ δ (switchValue (-s)) β b' →
      ∀ᶠ T : ℝ in atTop, ∃ f, IsReading ((sectionEquiv φ).toLinearMap ∘ₗ S.toSection)
          ((formEquiv hφ).toLinearMap ∘ₗ S.toForm) f
          (chain b' fun k => lab'.endBorder d ⟨e (q k).1, φ (e (q k).1) (q k).2⟩ ((s : ℤ) * T)) ∧
        (∀ i, (fun g => f.Q g i) ∈ surfaceForms (sumCurve e u)) ∧
        IsSwitch (sumCurve e u) (fun p => switchValue (onSum e lab.sign p))
          (onSum e fun k z => lab'.switchFunction T (switchValue (-s)) k (φ k z)) ∧
        (weightedSpaces S.isSurfaceField hG hr hrδ).HasSign
          ((testSpace S.isSurfaceField).operator (weightedPotential S.isSurfaceField hG fun z =>
            partlyComplex (onSum e (fun k z =>
              lab'.switchFunction T (switchValue (-s)) k (φ k z)) z) (S.potential z))) ν f a := by
  have : Finite ι := .of_equiv _ e
  have hmem (k : Fin m) := ((hq' _).1 ⟨k, rfl⟩).1
  have hmem' (k : Fin m) : (q k).2 ∈ (u (e (q k).1)).punctures := toSum_mem_punctures.1 (hmem k)
  have hs (k : Fin m) : onSum e lab.sign (q k) = s := ((hq' _).1 ⟨k, rfl⟩).2
  have hss : ((s : ℤ) : ℝ) * (s : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have hst : Tendsto (fun t : ℝ => ((s : ℤ) : ℝ) * ((s : ℤ) * t)) atTop atTop :=
    tendsto_id.congr fun t => by rw [← mul_assoc, hss, one_mul, id]
  obtain ⟨K, H, R, hN⟩ := exists_areNecks q S.isSurfaceField hq hmem
  have hstd (k : Fin m) : ∃ F, IsNearEnd (sumCurve e u) (q k) (onSum e lab.sign (q k))
      (S.fieldTurns (q k)) atTop (fun t => ((onSum e lab.sign (q k) : ℤˣ) : ℤ) * t) F
        (S.endModel (q k) 0) := by
    have h1 : Tendsto (fun t : ℝ => ((lab.sign (e (q k).1) (q k).2 : ℤˣ) : ℤ) * ((s : ℤ) * t)) atTop
        atTop := (hs k).symm ▸ hst
    obtain ⟨F, -, hF⟩ := S.exists_isNearEnd hα hn hJ hu hu
      (fun k => (⟨contMDiff_id, contMDiff_id, fun _ => Iff.rfl, fun _ _ => rfl⟩ :
        IsReparametrisation (u k) (u k) (.refl _))) h (lab' := lab) (hmem' k) (hc _ _ (hmem' k)) rfl
      rfl rfl (c := 0) (j := 0) (t := fun t => (s : ℤ) * t)
      (tendsto_const_nhds.congr fun z => by simp) h1 (by simp)
    rw [hs]
    exact ⟨F, (hs k) ▸ hF⟩
  choose F hF using hstd
  have hfr {β'} (hβ' : IsBaseFraming (sumCurve e u) (onSum e lab.sign) S.field S.potential δ
      (switchValue (-s)) β') (j : Fin m → ℤ) : AreFramings (sumCurve e u) (onSum e lab.sign) S.field
        S.potential S.limit δ (switchValue (-s)) q β' fun k => S.endModel (q k) (j k) :=
    ⟨hβ', fun k => (isFraming_of_relSign_ne_zero ((S.endModel_spec hα hn hJ h hc (hmem k)
      (j k)).1.trans_ne one_ne_zero)).2.1, fun k => (S.endModel_spec hα hn hJ h hc (hmem k)
        (j k)).2.1, fun k => (S.endModel_spec hα hn hJ h hc (hmem k) (j k)).2.2⟩
  obtain ⟨a, ha, ha'⟩ := hN.exists_hasSign S.isSurfaceField hG hr hrδ S.isSurfacePotential hA hs
    (fun p hp hps => (hq' p).2 ⟨hp, hps⟩) hν (hfr hβ 0) hF
  refine ⟨a, ha, fun {u' φ lab' b'} hu' hφ h' ⟨_, β', hβ', hββ, hb⟩ => ?_⟩
  have hl {i} {p} (hp : p ∈ (u (e i)).punctures) := h.exists_tendsto hα hφ h' hp
  have hl' (p : (sumCurve e u).Domain) : ∃ (c : ℝ) (j : ℤ), p ∈ (sumCurve e u).punctures →
      Tendsto (fun z => exp (2 * Real.pi * (endCoordinate (u' (e p.1)) (φ (e p.1) p.2)
        (lab.sign (e p.1) p.2) (φ (e p.1) z) - endCoordinate (u (e p.1)) p.2
          (lab.sign (e p.1) p.2) z))) (𝓝[≠] p.2) (𝓝 (exp (2 * Real.pi * (c +
            (lab.turn (e p.1) p.2 - lab'.turn (e p.1) (φ (e p.1) p.2) + j / lab.cover (e p.1) p.2) *
              I)))) := by
    by_cases hp : p ∈ (sumCurve e u).punctures
    · obtain ⟨-, -, -, c, j, h1⟩ := hl (toSum_mem_punctures.1 hp)
      exact ⟨c, j, fun _ => h1⟩
    · exact ⟨0, 0, fun h => (hp h).elim⟩
  choose c j hcj using hl'
  have hst' (k : Fin m) : Tendsto (fun T : ℝ => ((lab.sign (e (q k).1) (q k).2 : ℤˣ) : ℤ) *
      ((s : ℤ) * T - c (q k))) atTop atTop := by
    have h1 : lab.sign (e (q k).1) (q k).2 = s := hs k
    rw [h1]
    exact (tendsto_atTop_add_const_right _ (-((s : ℤ) * c (q k))) hst).congr fun T => by ring
  have hends (k : Fin m) := S.exists_isNearEnd hα hn hJ hu hu' hφ h (hmem' k) (hc _ _ (hmem' k))
    (hl (hmem' k)).1 (hl (hmem' k)).2.1 (hl (hmem' k)).2.2.1 (hcj (q k) (hmem k))
    (t := fun T => (s : ℤ) * T) (hst' k) (by simp)
  choose f hf hf' using hends
  have hsw := EndLabels.areSwitches hu' hφ (fun k p hp => (h.exists_tendsto hα hφ h' hp).1) (c := c)
    (fun i p hp => ?_) hN hs fun p hp hps => (hq' p).2 ⟨hp, hps⟩
  · have h1 := ha' (g' := fun k => S.endModel (q k) (j (q k))) (f := f)
      (τ := fun T k => T - (s : ℤ) * c (q k)) (hfr hβ' _)
      ⟨hββ, fun k => (S.endModel_spec hα hn hJ h hc (hmem k) _).1⟩
      (fun k => tendsto_atTop_add_const_right _ (-((s : ℤ) * c (q k))) tendsto_id) hsw fun k => ?_
    · filter_upwards [h1, eventually_all.2 hf, eventually_all.2 fun k => (hf' k).eventually_mem,
        hsw.isSwitch] with T h2 h3 h4 h5
      exact ⟨_, hb.chain h3, forall_mem_chain hβ'.isFraming.2.1 h4, h5, h2⟩
    · have h1 : (fun T : ℝ => ((onSum e lab.sign (q k) : ℤˣ) : ℤ) * (T - (s : ℤ) * c (q k))) =
          fun T => (s : ℤ) * T - c (q k) := funext fun T => by
        rw [hs]
        linear_combination -c (q k) * hss
      rw [h1]
      exact hf' k
  · have h1 := tendsto_of_tendsto_exp continuous_re.continuousAt (fun w => by simp)
      (hcj ⟨i, p⟩ (toSum_mem_punctures.2 hp))
    refine (h1.congr fun z => sub_re _ _).trans_eq (congrArg 𝓝 ?_)
    norm_cast
    simp

end FarFloer.Taubes
