/-
Signs of borders on a punctured surface that move into the ends.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.EndChange
import Canon.Lemmas.FloerApplications.Taubes.Gluing.NeckSwitches

/-!
# Signs of borders that move into the ends

Let a border on a punctured surface be followed by borders that move into the ends, and let an
operator be switched there.  Then the sign of the border depends in the end only on the borders of
the pieces.

## Main definitions

* `FarFloer.Taubes.IsBaseFraming`, `FarFloer.Taubes.AreFramings`: framings on the surface and on
  the cylinders of its ends.
* `FarFloer.Taubes.OrientAlike`: two such families with the same signs.

## Main result

* `FarFloer.Taubes.AreNecks.exists_hasSign`
-/

universe u

open Complex EmbeddedContact Filter Set Topology
open FurtherProofs.InstantonKnot
open SingularInstanton (Border relSign relSign_self)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

section Near

variable {X X' E F E' F' ι : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup X'] [Module ℝ X']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {U : Submodule ℝ X} {U' : Submodule ℝ X'} {l : Filter ι} {P : ι → Pieces E F E' F'}
  {W : WeakSpaces U E F} {W' : WeakSpaces U' E' F'}

theorem AreNear.chain {n : ℕ} {b : ι → Border X X} {b' : Border X' X'} {f : Fin n → ι → Border X X}
    {f' : Fin n → Border X' X'} (hb : AreNear l P W W' b b')
    (hf : ∀ k, AreNear l P W W' (f k) (f' k)) :
    AreNear l P W W' (fun i => chain (b i) fun k => f k i) (chain b' f') := by
  have h (L : List (Fin n)) : ∀ {b : ι → Border X X} {b' : Border X' X'}, AreNear l P W W' b b' →
      AreNear l P W W' (fun i => L.foldl (fun g k => g.append (f k i)) (b i))
        (L.foldl (fun g k => g.append (f' k)) b') := by
    induction L with
    | nil => exact fun h => h
    | cons k L ih => exact fun h => ih (h.append (hf k))
  exact h _ hb

/-- A number that near points have in common is the same for all far points. -/
private theorem exists_eventually_of_nearPairs {n : ℕ} {S : (Fin n → ℝ) → ℤ → Prop}
    (hS : ∀ τ a b, S τ a → S τ b → a = b) (h : ∀ᶠ p in nearPairs n, ∃ a, S p.1 a ∧ S p.2 a) :
    ∃ a, ∀ᶠ τ in atTop, S τ a := by
  classical
  obtain ⟨s, hs, t, ht, hst⟩ := eventually_inf.1 h
  obtain ⟨s', hs', hss⟩ := mem_comap.1 hs
  obtain ⟨t', ht', htt⟩ := mem_comap.1 ht
  obtain ⟨T, hT⟩ := mem_atTop_sets.1 hs'
  have h1 {τ τ' : Fin n → ℝ} (hτ : T ≤ τ) (h : τ' - τ ∈ t') : ∃ a, S τ a ∧ S τ' a :=
    hst (τ, τ') ⟨hss (hT τ hτ), htt h⟩
  have h2 {τ : Fin n → ℝ} (hτ : T ≤ τ) : ∃ a, S τ a := by
    obtain ⟨a, ha, -⟩ := h1 hτ (by rw [sub_self]; exact mem_of_mem_nhds ht')
    exact ⟨a, ha⟩
  let F (τ : Fin n → ℝ) : ℤ := if h : ∃ a, S τ a then h.choose else 0
  have hF {τ : Fin n → ℝ} (h : ∃ a, S τ a) : S τ (F τ) := by
    simp only [F, dif_pos h]
    exact h.choose_spec
  have hc : ContinuousOn F (Ici T) := fun τ hτ => by
    have h3 : ∀ᶠ τ' in 𝓝 τ, τ' - τ ∈ t' :=
      (continuous_id.sub continuous_const).continuousAt.eventually_mem (by simpa using ht')
    refine (tendsto_const_nhds (x := F τ)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds h3] with τ' h4
    obtain ⟨a, ha, ha'⟩ := h1 hτ h4
    exact (hS _ _ _ (hF ⟨a, ha⟩) ha).trans (hS _ _ _ (hF ⟨a, ha'⟩) ha').symm
  refine ⟨F T, (eventually_ge_atTop T).mono fun τ hτ => ?_⟩
  rw [(convex_Ici T).isPreconnected.constant hc self_mem_Ici hτ]
  exact hF (h2 hτ)

end Near

/-- Borders that move into an end do so near each time that comes close to theirs. -/
private theorem IsNearEnd.of_tendsto_sub {M : Type u} {v : Parametrisation M} {p : v.Domain}
    {s : ℤˣ} {m : ℤ} {ι : Type*} {l : Filter ι} {x y : ι → ℝ}
    {f : ι → Border (v.Domain → ℂ) (v.Domain → ℂ)} {g : Border CylinderField CylinderField}
    (h : IsNearEnd v p s m l x f g) (hg : ∀ j, IsPeriodicField (g.ψ j))
    (hg' : ∀ j, ∃ D : ℝ, ∀ a b, D < |a| → g.ψ j a b = 0)
    (hxy : Tendsto (fun i => y i - x i) l (𝓝 0)) : IsNearEnd v p s m l y f g := by
  obtain ⟨ψ, Q, h1, h2, h3⟩ := h
  have hc : Continuous fun t : ℝ => exp (2 * Real.pi * t) := by fun_prop
  have hxy' := (hc.tendsto 0).comp hxy
  rw [ofReal_zero, mul_zero, exp_zero] at hxy'
  refine ⟨ψ, Q, h1, fun j => ⟨(h2 j).contMDiffOn, ?_, ?_⟩, fun k => ?_⟩
  · obtain ⟨D, hD⟩ := (h2 j).exists_support
    refine ⟨D + 1, ?_⟩
    filter_upwards [hD, hxy.eventually (Metric.closedBall_mem_nhds 0 one_pos)] with i hi hi' z hz
    obtain ⟨h4, h5, h6⟩ := hi z hz
    rw [dist_zero_right, Real.norm_eq_abs] at hi'
    exact ⟨h4, h5, abs_le.2 ⟨by linarith [abs_le.1 h6, abs_le.1 hi'],
      by linarith [abs_le.1 h6, abs_le.1 hi']⟩⟩
  · obtain ⟨D, hD⟩ := hg' j
    have h4 := tendsto_sub_of_periodic (F := fun ζ => g.ψ j ζ.re ζ.im)
      ((hg j).smooth.continuous.comp (continuous_re.prodMk continuous_im)) (fun ζ => by
        simpa using (hg j).periodic ζ.re ζ.im) (fun ζ => hD _ _) (l := l ×ˢ 𝓝[≠] p)
      (A := fun w => endCoordinate v p s w.2 - x w.1)
      (B := fun w => endCoordinate v p s w.2 - y w.1)
      ((hxy'.comp tendsto_fst).congr fun w => congrArg exp (by
        push_cast
        ring))
    have h5 := (h2 j).tendsto.add h4
    rw [add_zero] at h5
    refine h5.congr fun w => ?_
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
    ring
  · obtain ⟨z, w, a, b, w', h4, h5, h6, h7, h8⟩ := h3 k
    refine ⟨z, w, a, b, w', h4, h5, h6, h7, ?_⟩
    have h9 := h8.mul (hxy'.inv₀ one_ne_zero)
    rw [inv_one, mul_one] at h9
    refine h9.congr fun i => ?_
    rw [Function.comp_apply, ← exp_neg, ← exp_add]
    push_cast
    ring_nf

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
  {G : v.Domain → ℝ} {r δ R b₀ : ℝ} {n : ℕ} {e : Fin n → v.Domain} {K : Fin n → Set v.Domain}
  {H : Fin n → v.Domain → ℝ}

variable (v σ X T δ b₀) in
/-- The border `β` frames the operator on the surface that is deformed by the constant `b₀`.  It has
evenly many vectors, which decay at the rate `δ`. -/
structure IsBaseFraming (β : Border (v.Domain → ℂ) (v.Domain → ℂ)) : Prop where
  isFraming : β.IsFraming (surfaceOperator v X fun z => partlyComplex b₀ (T z)) (surfaceSpace v σ)
    (surfaceSpace v σ) (surfaceForms v)
  mem (j : Fin β.m) : β.ψ j ∈ decayingSpace v σ δ
  even : Even β.m

variable (v σ X T A e δ b₀) in
/-- The border `β` frames the operator on the surface that is deformed by the constant `b₀`, and the
borders `g k` frame the operators of the ends.  These have evenly many vectors of compact
support. -/
structure AreFramings (β : Border (v.Domain → ℂ) (v.Domain → ℂ))
    (g : Fin n → Border CylinderField CylinderField) : Prop
    extends IsBaseFraming v σ X T δ b₀ β where
  isFraming_end (k : Fin n) : (g k).IsFraming (cylinderOperator (switchedPotential (A (e k))
    fun t => complexPart (A (e k) t))) cylinderFields cylinderFields cylinderForms
  eq_zero (k : Fin n) (j : Fin (g k).m) : ∃ D : ℝ, ∀ s t, D < |s| → (g k).ψ j s t = 0
  even_end (k : Fin n) : Even (g k).m

variable (v σ X T A b₀ e) in
/-- The framings `β` and `g` orient the operators of the surface and of the cylinders like `β'` and
`g'`. -/
structure OrientAlike (β β' : Border (v.Domain → ℂ) (v.Domain → ℂ))
    (g g' : Fin n → Border CylinderField CylinderField) : Prop where
  relSign_eq : relSign (surfaceOperator v X fun z => partlyComplex b₀ (T z)) (surfaceSpace v σ)
    (surfaceSpace v σ) (surfaceForms v) β β' = 1
  relSign_end (k : Fin n) : relSign (cylinderOperator (switchedPotential (A (e k)) fun t =>
    complexPart (A (e k) t))) cylinderFields cylinderFields cylinderForms (g k) (g' k) = 1

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  (hX : IsSurfaceField v σ l X) (hG : IsHeight v σ (fun _ => -r) G) (hr : 0 < r) (hrδ : r < δ)
  (hT : IsSurfacePotential v σ l T A)
  (hA : ∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 δ, IsNondegeneratePotential (fun t => A p t - c • .id ℝ ℂ) ∧
    IsNondegeneratePotential fun t => complexPart (A p t) - c • .id ℝ ℂ)
include hT hA

omit [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] hT in
theorem isNondegenerate_partlyComplex {p : v.Domain} (hp : p ∈ v.punctures) {c : ℝ}
    (hc : c ∈ Ioc 0 δ) {b : ℝ} (hb : b = 0 ∨ b = 1) :
    IsNondegeneratePotential fun t => partlyComplex b (A p t) - c • .id ℝ ℂ := by
  rcases hb with rfl | rfl
  · simpa only [partlyComplex_zero] using (hA p hp c hc).1
  · simpa only [partlyComplex_one] using (hA p hp c hc).2

variable {c b : v.Domain → ℝ}

include hr in
/-- **Deformed operators** in Banach spaces. -/
theorem realises_deformed (hb : IsSwitch v c b) (hc : ∀ p ∈ v.punctures, c p = 0 ∨ c p = 1) :
    (weightedSpaces hX hG hr hrδ).Realises (surfaceOperator v X fun z => partlyComplex (b z) (T z))
        ((testSpace hX).operator (weightedPotential hX hG fun z => partlyComplex (b z) (T z))) ∧
      ((testSpace hX).operator
        (weightedPotential hX hG fun z => partlyComplex (b z) (T z))).IsFredholm := by
  have h := hT.partlyComplex hb.contMDiffOn hb.eventually_eq
  have h1 (p) (hp : p ∈ v.punctures) (c') (hc' : c' ∈ Ioc 0 δ) :=
    isNondegenerate_partlyComplex hA hp hc' (hc p hp)
  rw [weightedPotential_eq hX hG h]
  exact ⟨realises_surfaceOperator hX h h1 hG hr hrδ,
    h.isFredholm_add_height hX hG fun p hp => h1 p hp r ⟨hr, hrδ.le⟩⟩

omit [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] hT hA in
variable (X T A e b₀) in
/-- The operators of the surface and of the cylinders. -/
private def pieceMap (x : (v.Domain → ℂ) × (Fin n → CylinderField)) :
    (v.Domain → ℂ) × (Fin n → CylinderField) :=
  (surfaceOperator v X (fun z => partlyComplex b₀ (T z)) x.1, fun k => cylinderOperator
    (switchedPotential (A (e k)) fun t => complexPart (A (e k) t)) (x.2 k))

variable (he : ∀ k, e k ∈ v.punctures) (hb₀ : b₀ = 0 ∨ b₀ = 1)
include he hb₀

omit [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] hA hb₀ in
private theorem isEndPotential_end (k : Fin n) : IsEndPotential
    (switchedPotential (A (e k)) fun t => complexPart (A (e k) t)) (A (e k))
    fun t => complexPart (A (e k) t) :=
  isEndPotential_switchedPotential (hT.isSymmetricLoop _ (he k))
    (isSymmetricLoop_complexPart (hT.isSymmetricLoop _ (he k)))

/-- The operators of the pieces in Banach spaces. -/
private theorem realises_pieceMap :
    (pieceSpaces n (weightedSpaces hX hG hr hrδ) (weightedFields hr hrδ)).Realises
        (pieceMap X T A b₀ e)
        (((testSpace hX).operator (weightedPotential hX hG fun z => partlyComplex b₀ (T z))).prodMap
          (.piMap fun k => cylinderSpace.operator (shiftedPotential
            (switchedPotential (A (e k)) fun t => complexPart (A (e k) t)) r))) ∧
      (((testSpace hX).operator (weightedPotential hX hG fun z => partlyComplex b₀ (T z))).prodMap
        (.piMap fun k => cylinderSpace.operator (shiftedPotential
          (switchedPotential (A (e k)) fun t => complexPart (A (e k) t)) r))).IsFredholm := by
  obtain ⟨h1, h2⟩ := realises_deformed hX hG hr hrδ hT hA (c := fun _ => b₀) (b := fun _ => b₀)
    ⟨contMDiffOn_const, fun _ _ => .of_forall fun _ => rfl⟩ fun _ _ => hb₀
  have h3 (k : Fin n) := isEndPotential_end hT he k
  have h4 (k : Fin n) := shiftedPotential_eq (h3 k).toIsCylinderPotential r
  refine ⟨realises_pieceSpaces h1 fun k => ?_, isFredholm_pieces h2 fun k => ?_⟩
  · rw [h4]
    exact (h3 k).realises (hA _ (he k)) hr hrδ
  · rw [h4]
    exact (h3 k).isFredholm (hA _ (he k) r ⟨hr, hrδ.le⟩).1 (hA _ (he k) r ⟨hr, hrδ.le⟩).2

variable {β β' : Border (v.Domain → ℂ) (v.Domain → ℂ)}
  {g g' : Fin n → Border CylinderField CylinderField}

omit [CompactSpace v.Domain] in
include hX in
/-- Framings on functions that decay at a fixed rate. -/
theorem AreFramings.decaying (h : AreFramings v σ X T A δ b₀ e β g) (hδ : 0 < δ) :
    β.IsFraming (surfaceOperator v X fun z => partlyComplex b₀ (T z)) (decayingSpace v σ δ)
        (decayingSpace v σ δ) (surfaceForms v) ∧
      ∀ k, (g k).IsFraming (cylinderOperator (switchedPotential (A (e k)) fun t =>
        complexPart (A (e k) t))) (decayingFields δ) (decayingFields δ) cylinderForms := by
  have h1 := hT.partlyComplex (b := fun _ => b₀) (c := fun _ => b₀) contMDiffOn_const
    fun _ _ => .of_forall fun _ => rfl
  refine ⟨Gains.isFraming (U := surfaceSpace v σ) (fun f hf => mem_decayingSpace hX h1
    (fun p hp c hc => isNondegenerate_partlyComplex hA hp hc hb₀) hδ hf) (fun f hf => hf.1)
      h.isFraming h.mem, fun k => ((isEndPotential_end hT he k).gains (hA _ (he k)) hδ).isFraming
        (decayingFields_le hδ) (h.isFraming_end k) fun j => ?_⟩
  obtain ⟨D, hD⟩ := h.eq_zero k j
  exact mem_decayingFields_of_forall_eq_zero (isPeriodicField_of_mem ((h.isFraming_end k).1 j)) hD

variable (hN : AreNecks σ l X e K H R) (hc : ∀ p ∈ v.punctures, c p = 0 ∨ c p = 1)
  {ν : BorderFunction (testSpace hX).fields (testSpace hX).values}
  (hν : Orients (deformedOperators T c hX hG) ν) {ι : Type*} {l' : Filter ι} {τ : ι → Fin n → ℝ}
  {b b' : ι → v.Domain → ℝ}

omit he in
include hc hν in
/-- **The signs of borders that become borders on the pieces** differ like these. -/
theorem AreNecks.eventually_hasSign_of_areNear (hτ : ∀ i k, 3 * R < τ i k)
    (hl : ∀ k, Tendsto (fun i => τ i k) l' atTop) (hb : AreSwitches v σ c e H b₀ l' τ b)
    (hb' : AreSwitches v σ c e H b₀ l' τ b')
    (hβ : β.IsFraming (surfaceOperator v X fun z => partlyComplex b₀ (T z)) (decayingSpace v σ δ)
      (decayingSpace v σ δ) univ)
    (hβ' : β'.IsFraming (surfaceOperator v X fun z => partlyComplex b₀ (T z)) (decayingSpace v σ δ)
      (decayingSpace v σ δ) univ)
    (hg : ∀ k, (g k).IsFraming (cylinderOperator (switchedPotential (A (e k)) fun t =>
      complexPart (A (e k) t))) (decayingFields δ) (decayingFields δ) univ)
    (hg' : ∀ k, (g' k).IsFraming (cylinderOperator (switchedPotential (A (e k)) fun t =>
      complexPart (A (e k) t))) (decayingFields δ) (decayingFields δ) univ)
    (hm : Even (β.m + β'.m)) (hm' : ∀ k, Even ((g k).m + (g' k).m))
    {F F' : ι → Border (v.Domain → ℂ) (v.Domain → ℂ)}
    (hF : AreNear l' (fun i => (hN.cuts hX (hτ i)).pieces) (weightedSpaces hX hG hr hrδ)
      (pieceSpaces n (weightedSpaces hX hG hr hrδ) (weightedFields hr hrδ)) F
        (chain (onBase CylinderField n β) fun k => onPiece (v.Domain → ℂ) k (g k)))
    (hF' : AreNear l' (fun i => (hN.cuts hX (hτ i)).pieces) (weightedSpaces hX hG hr hrδ)
      (pieceSpaces n (weightedSpaces hX hG hr hrδ) (weightedFields hr hrδ)) F'
        (chain (onBase CylinderField n β') fun k => onPiece (v.Domain → ℂ) k (g' k))) :
    ∀ᶠ i in l', ∃ s, s * s = 1 ∧ (weightedSpaces hX hG hr hrδ).HasSign ((testSpace hX).operator
        (weightedPotential hX hG fun z => partlyComplex (b i z) (T z))) ν (F i) s ∧
      (weightedSpaces hX hG hr hrδ).HasSign ((testSpace hX).operator
        (weightedPotential hX hG fun z => partlyComplex (b' i z) (T z))) ν (F' i)
          (s * (relSign (surfaceOperator v X fun z => partlyComplex b₀ (T z)) (decayingSpace v σ δ)
            (decayingSpace v σ δ) univ β β' * ∏ k, relSign (cylinderOperator (switchedPotential
              (A (e k)) fun t => complexPart (A (e k) t))) (decayingFields δ) (decayingFields δ)
                univ (g k) (g' k))) := by
  rcases l'.eq_or_neBot with rfl | hl'
  · exact eventually_bot
  obtain ⟨i, hi⟩ := hb.isSwitch.exists
  have h𝒟 := isOperatorClass_deformedOperators hX hG hT ⟨b i, hi⟩ fun p hp =>
    isNondegenerate_partlyComplex hA hp ⟨hr, hrδ.le⟩ (hc p hp)
  obtain ⟨h1, h2⟩ := realises_pieceMap hX hG hr hrδ hT hA hN.mem hb₀
  have h3 := hF.eventually_hasSign hF' (hN.isExhausting hX hτ hl)
    (hN.isSplitting_deformed hX hG hT hτ hl hb) (hN.isSplitting_deformed hX hG hT hτ hl hb')
    (hb.isSwitch.mono fun i hi => (realises_deformed hX hG hr hrδ hT hA hi hc).1)
    (hb'.isSwitch.mono fun i hi => (realises_deformed hX hG hr hrδ hT hA hi hc).1) hν h𝒟
    (hb.isSwitch.mono fun i hi => ⟨_, hi, rfl⟩) (hb'.isSwitch.mono fun i hi => ⟨_, hi, rfl⟩) h1 h2
    (isFraming_chain hβ hg) (isFraming_chain hβ' hg')
  have h4 := relSign_chain (isLinearMap_surfaceOperator (W := decayingSpace v σ δ)
    fun f hf => hf.1.2.1) (fun k => isLinearMap_cylinderOperator _) hβ hβ' hg hg' hm hm'
  rwa [← h4]

variable (h : AreFramings v σ X T A δ b₀ e β g) (h' : AreFramings v σ X T A δ b₀ e β' g')
  (hg : OrientAlike v σ X T A b₀ e β β' g g')
  {f f' : Fin n → ι → Border (v.Domain → ℂ) (v.Domain → ℂ)}

omit he in
include hN hc hν h h' hg in
/-- Two families of borders with the same signs on the pieces. -/
private theorem eventually_hasSign_of_forall (hτ : ∀ i k, 3 * R < τ i k)
    (hl : ∀ k, Tendsto (fun i => τ i k) l' atTop) (hb : AreSwitches v σ c e H b₀ l' τ b)
    (hb' : AreSwitches v σ c e H b₀ l' τ b')
    (hf : ∀ k, IsNearEnd v (e k) (σ (e k)) (l (e k)) l' (fun i => (σ (e k) : ℤ) * τ i k) (f k)
      (g k))
    (hf' : ∀ k, IsNearEnd v (e k) (σ (e k)) (l (e k)) l' (fun i => (σ (e k) : ℤ) * τ i k) (f' k)
      (g' k)) :
    ∀ᶠ i in l', ∃ s, s * s = 1 ∧ (weightedSpaces hX hG hr hrδ).HasSign ((testSpace hX).operator
        (weightedPotential hX hG fun z => partlyComplex (b i z) (T z))) ν
          (chain β fun k => f k i) s ∧
      (weightedSpaces hX hG hr hrδ).HasSign ((testSpace hX).operator
        (weightedPotential hX hG fun z => partlyComplex (b' i z) (T z))) ν
          (chain β' fun k => f' k i) s := by
  have h0 := hr.trans hrδ
  have hle : decayingSpace v σ δ ≤ surfaceSpace v σ := fun f hf => hf.1
  have key {β : Border (v.Domain → ℂ) (v.Domain → ℂ)}
      {g : Fin n → Border CylinderField CylinderField} (h : AreFramings v σ X T A δ b₀ e β g)
      {f : Fin n → ι → Border (v.Domain → ℂ) (v.Domain → ℂ)} (hf : ∀ k, IsNearEnd v (e k) (σ (e k))
        (l (e k)) l' (fun i => (σ (e k) : ℤ) * τ i k) (f k) (g k)) :=
    AreNear.chain (hN.areNear_onBase hX hτ hl hG hr hrδ h.mem h.isFraming.2.1) fun k =>
      hN.areNear_onPiece hX hτ hl hG hr hrδ (hf k) fun j =>
        ⟨isPeriodicField_of_mem ((h.isFraming_end k).1 j), h.eq_zero k j⟩
  obtain ⟨h1, h2⟩ := h.decaying hX hT hA hN.mem hb₀ h0
  obtain ⟨h1', h2'⟩ := h'.decaying hX hT hA hN.mem hb₀ h0
  have h3 := hN.eventually_hasSign_of_areNear hX hG hr hrδ hT hA hb₀ hc hν hτ hl hb hb'
    ⟨h1.1, fun _ => trivial, h1.2.2⟩ ⟨h1'.1, fun _ => trivial, h1'.2.2⟩
    (fun k => ⟨(h2 k).1, fun _ => trivial, (h2 k).2.2⟩)
    (fun k => ⟨(h2' k).1, fun _ => trivial, (h2' k).2.2⟩) (h.even.add h'.even)
    (fun k => (h.even_end k).add (h'.even_end k)) (key h hf) (key h' hf')
  rw [← relSign_eq_univ h1 h1', relSign_eq_of_le hle h.isFraming h'.isFraming h1 h1', hg.relSign_eq,
    one_mul, Finset.prod_eq_one fun k _ => ?_] at h3
  · simpa only [mul_one] using h3
  · rw [← relSign_eq_univ (h2 k) (h2' k)]
    exact (relSign_eq_of_le (decayingFields_le h0) (h.isFraming_end k) (h'.isFraming_end k) (h2 k)
      (h2' k)).trans (hg.relSign_end k)

omit he in
include hN hc hν h h' hg in
/-- Two families of borders with the same signs on the pieces, for necks that become long. -/
private theorem eventually_hasSign (hl : ∀ k, Tendsto (fun i => τ i k) l' atTop)
    (hb : AreSwitches v σ c e H b₀ l' τ b) (hb' : AreSwitches v σ c e H b₀ l' τ b')
    (hf : ∀ k, IsNearEnd v (e k) (σ (e k)) (l (e k)) l' (fun i => (σ (e k) : ℤ) * τ i k) (f k)
      (g k))
    (hf' : ∀ k, IsNearEnd v (e k) (σ (e k)) (l (e k)) l' (fun i => (σ (e k) : ℤ) * τ i k) (f' k)
      (g' k)) :
    ∀ᶠ i in l', ∃ s, s * s = 1 ∧ (weightedSpaces hX hG hr hrδ).HasSign ((testSpace hX).operator
        (weightedPotential hX hG fun z => partlyComplex (b i z) (T z))) ν
          (chain β fun k => f k i) s ∧
      (weightedSpaces hX hG hr hrδ).HasSign ((testSpace hX).operator
        (weightedPotential hX hG fun z => partlyComplex (b' i z) (T z))) ν
          (chain β' fun k => f' k i) s := by
  let κ := {i // ∀ k, 3 * R < τ i k}
  have hu : Tendsto (Subtype.val : κ → ι) (comap Subtype.val l') l' := tendsto_comap
  have h1 := eventually_hasSign_of_forall hX hG hr hrδ hT hA hb₀ hN hc hν h h' hg
    (τ := fun i : κ => τ i) (fun i => i.2) (fun k => (hl k).comp hu) (hb.comp hu) (hb'.comp hu)
    (fun k => (hf k).comp hu) fun k => (hf' k).comp hu
  filter_upwards [eventually_comap.1 h1, eventually_all.2 fun k =>
    (hl k).eventually_gt_atTop (3 * R)] with i hi hi'
  exact hi ⟨i, hi'⟩ rfl

omit he hb₀ in
/-- **The sign of borders that move into the ends** depends in the end only on the borders of the
pieces. -/
theorem AreNecks.exists_hasSign (hN : AreNecks σ l X e K H R) {s : ℤˣ} (hs : ∀ k, σ (e k) = s)
    (he : ∀ p ∈ v.punctures, σ p = s → p ∈ range e)
    {ν : BorderFunction (testSpace hX).fields (testSpace hX).values}
    (hν : Orients (deformedOperators T (fun p => switchValue (σ p)) hX hG) ν)
    (h : AreFramings v σ X T A δ (switchValue (-s)) e β g)
    {F : Fin n → ℝ → Border (v.Domain → ℂ) (v.Domain → ℂ)}
    (hF : ∀ k, IsNearEnd v (e k) (σ (e k)) (l (e k)) atTop (fun t => (σ (e k) : ℤ) * t) (F k)
      (g k)) :
    ∃ a : ℤ, a * a = 1 ∧ ∀ {β' : Border (v.Domain → ℂ) (v.Domain → ℂ)}
      {g' : Fin n → Border CylinderField CylinderField} {τ : ℝ → Fin n → ℝ} {b : ℝ → v.Domain → ℝ}
      {f : Fin n → ℝ → Border (v.Domain → ℂ) (v.Domain → ℂ)},
      AreFramings v σ X T A δ (switchValue (-s)) e β' g' →
      OrientAlike v σ X T A (switchValue (-s)) e β β' g g' →
      (∀ k, Tendsto (fun i => τ i k) atTop atTop) →
      AreSwitches v σ (fun p => switchValue (σ p)) e H (switchValue (-s)) atTop τ b →
      (∀ k, IsNearEnd v (e k) (σ (e k)) (l (e k)) atTop (fun i => (σ (e k) : ℤ) * τ i k) (f k)
        (g' k)) →
      ∀ᶠ i in atTop, (weightedSpaces hX hG hr hrδ).HasSign ((testSpace hX).operator
        (weightedPotential hX hG fun z => partlyComplex (b i z) (T z))) ν
          (chain β' fun k => f k i) a := by
  obtain ⟨B, hB⟩ := hN.exists_areSwitches hs he
  replace hF (k : Fin n) : IsNearEnd v (e k) (σ (e k)) (l (e k)) (nearPairs n)
      (fun p => (σ (e k) : ℤ) * p.1 k) (fun p => F k (p.2 k)) (g k) := by
    have h1 : Tendsto (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.2 k) (nearPairs n) atTop :=
      ((tendsto_nearPairs_apply k).atTop_add (tendsto_nearPairs_sub k)).congr fun p =>
        add_sub_cancel _ _
    refine ((hF k).comp h1).of_tendsto_sub
      (fun j => isPeriodicField_of_mem ((h.isFraming_end k).1 j)) (h.eq_zero k) ?_
    have h2 := (tendsto_nearPairs_sub k).const_mul (-((σ (e k) : ℤ) : ℝ))
    rw [mul_zero] at h2
    exact h2.congr fun p => by ring
  have hc (s : ℤˣ) : switchValue s = 0 ∨ switchValue s = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num [switchValue]
  have hgg : OrientAlike v σ X T A (switchValue (-s)) e β β g g :=
    ⟨relSign_self h.isFraming (zero_mem _) (zero_mem _) (isLinearMap_surfaceOperator
      (W := surfaceSpace v σ) fun f hf => hf.2.1).map_zero, fun k => relSign_self
        (h.isFraming_end k) (zero_mem cylinderSubmodule) (zero_mem cylinderSubmodule)
          (isLinearMap_cylinderOperator (δ := δ) _).map_zero⟩
  have hdiag {κ : Type} {l : Filter κ} {τ : κ → Fin n → ℝ} (h : Tendsto τ l atTop) :
      Tendsto (fun i => (τ i, τ i)) l (nearPairs n) := tendsto_inf.2 ⟨tendsto_comap_iff.2 h,
    tendsto_comap_iff.2 (tendsto_const_nhds.congr fun i => (sub_self (τ i)).symm)⟩
  have h1 := hdiag (l := nearPairs n) (tendsto_comap.mono_left inf_le_left)
  have h2 : ∃ a, ∀ᶠ τ in atTop, IsSwitch v (fun p => switchValue (σ p)) (B τ) ∧ a * a = 1 ∧
      (weightedSpaces hX hG hr hrδ).HasSign ((testSpace hX).operator
        (weightedPotential hX hG fun z => partlyComplex (B τ z) (T z))) ν
          (chain β fun k => F k (τ k)) a := by
    refine exists_eventually_of_nearPairs (fun τ a b ha hb => ?_) ?_
    · exact ha.2.2.unique hb.2.2
        (realises_deformed hX hG hr hrδ hT hA ha.1 fun p _ => hc (σ p)).1 hν ⟨_, ha.1, rfl⟩
    · have h3 := hB.comp h1
      filter_upwards [eventually_hasSign hX hG hr hrδ hT hA (hc _) hN (fun p _ => hc (σ p)) hν h h
        hgg tendsto_nearPairs_apply h3 hB (fun k => (hF k).comp h1) hF, hB.isSwitch, h3.isSwitch]
        with p ⟨a, ha, h₁, h₂⟩ hp hp'
      exact ⟨a, ⟨hp', ha, h₁⟩, hp, ha, h₂⟩
  obtain ⟨a, ha⟩ := h2
  obtain ⟨-, -, ha1, -⟩ := ha.exists
  refine ⟨a, ha1, fun {β' g' τ b f} h' hg hl hb hf => ?_⟩
  have h3 : Tendsto τ atTop atTop :=
    tendsto_atTop.2 fun x => eventually_all.2 fun k => (hl k).eventually_ge_atTop (x k)
  have h4 := hdiag h3
  filter_upwards [eventually_hasSign hX hG hr hrδ hT hA (hc _) hN (fun p _ => hc (σ p)) hν h h' hg
    hl (hB.comp h4) hb (fun k => (hF k).comp h4) hf, h3.eventually ha]
    with i ⟨a', _, h₁, h₂⟩ ⟨hi, _, h₃⟩
  rwa [h₃.unique h₁ (realises_deformed hX hG hr hrδ hT hA hi fun p _ => hc (σ p)).1 hν
    ⟨_, hi, rfl⟩]

end FarFloer.Taubes
