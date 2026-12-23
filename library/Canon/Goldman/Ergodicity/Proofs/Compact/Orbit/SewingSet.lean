/-
A connected dense set of tuples near each of which one kind of values is absent.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CentralizerFields
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.Chart
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.RegularSlice
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.RotatedTwist
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.SewingAbsorb
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.SewingFunctional
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.SewingPoints
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.SewingValue
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.TurnedValues

/-!
# The sewing set

The tuples of lifted commutators with all entries, and the closing one, off the values exceptional
for a maximal torus or for its inverses form a connected dense set.  Over each of them lies a
representation all of whose conjugates `a b a⁻¹` of handles fix exactly the torus.  In a box
through it the twists along the products of neighbouring conjugates, read in rotated markings,
move the tuples in all directions at almost every value, so near the tuple only one kind of
values occurs.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_nhds_one_kind_of_torus_handles`: near one tuple.
* `Goldman.CompactErgodicity.Orbit.exists_sewingSet`: the sewing set.
-/

open MeasureTheory Set Filter Function Module Metric LieGroup LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology commutatorElement Matrix.Norms.L2Operator

noncomputable section

universe u

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [IsTopologicalGroup G]
  {π : Type} [Group π] {n : ℕ} (hn : 1 ≤ n) (e : π ≃* SurfaceGroup (n + 1))
  (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ X Y, Bc X Y = B X Y)
  (hB : ∀ (h : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) h a) (chartAd 𝓘(ℝ, E) h b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {z : π × π →₀ ℤ}
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ z.support, (z ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    @Measure (HomConj π G) (borel (HomConj π G))}
  (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B z (centralLocus π G) ν)
  (hfin : ν univ < ⊤)
  (hsq : letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    ∀ β : MulAut π, ν.map (HomConj.comap (β * β)) = ν)
  (hval : ∀ e' : π ≃* SurfaceGroup (n + 1), ∃ r : ℝ, r ≠ 0 ∧
    ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
      ∑ ab ∈ z.support, (z ab : ℝ) * f ab.1 ab.2 =
        r * Goldman.handleSum (surfaceA (n + 1)) (surfaceB (n + 1))
          fun a b => f (e'.symm a) (e'.symm b))
  {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
  (hu : ∀ a, ι a ∈ Matrix.unitaryGroup (Fin N) ℂ)
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [SimplyConnectedSpace P]
  {p : P →* G ⧸ Subgroup.center G} (hp : IsCoveringMap p) {j : P →* G} [DiscreteTopology j.ker]
  (hj : Continuous j) (hjp : ∀ x, ((j x : G) : G ⧸ Subgroup.center G) = p x) {c : G → G → P}
  (hc : Continuous fun x : G × G => c x.1 x.2) (hcomm : ∀ a b, j (c a b) = ⁅a, b⁆)
  (hfib : ∀ g, 1 ≤ g → ∀ k : P, IsConnected ((fun x : Fin g ⊕ Fin g → G =>
    (List.ofFn fun i => c (x (.inl i)) (x (.inr i))).prod) ⁻¹' {k}))
  (k : P)

omit [T2Space P] [SimplyConnectedSpace P] in
include hn hBc hB hsym hpos hcyc hν hfin hsq hval hι hinj hu hp hjp hc hcomm in
/-- **One kind of values near a tuple.**  Near the tuple of a representation all of whose handles
fix only central vectors, with each `a b a⁻¹` fixing exactly a maximal abelian `t`, one of two
kinds of values filling the tuples of a conull part of the label is absent. -/
theorem exists_nhds_one_kind_of_torus_handles {t : Submodule ℝ E}
    (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
    (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t) {φ : π →* G}
    (hφ : (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k)
    (ht : ∀ i y, chartAd 𝓘(ℝ, E) (genValues e φ (.inl i) * genValues e φ (.inr i) *
      (genValues e φ (.inl i))⁻¹) y = y ↔ y ∈ t)
    (hirr : ∀ i y, chartAd 𝓘(ℝ, E) (genValues e φ (.inl i)) y = y →
      chartAd 𝓘(ℝ, E) (genValues e φ (.inr i)) y = y → y ∈ centerSubmodule 𝓘(ℝ, E) G)
    {A : Set (HomConj π G)}
    (hA : letI := homConjTopology π G; letI : MeasurableSpace (HomConj π G) := borel _
      MeasurableSet A)
    (hAinv : ∀ β : MulAut π, HomConj.comap (β * β) ⁻¹' A = A)
    {W : Set (π →* G)} {Q₁ Q₂ : Set (Fin n → P)}
    (hWnull : ν (HomConj.mk '' ({φ : π →* G |
      (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k} \ W)) = 0)
    (hQ₁ : IsOpen Q₁) (hQ₂ : IsOpen Q₂)
    (hcov : (fun (φ : π →* G) (i : Fin n) =>
      c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) '' W ⊆ Q₁ ∪ Q₂)
    (h₁ : ν (HomConj.mk '' (W ∩ (fun (φ : π →* G) (i : Fin n) =>
      c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ⁻¹' Q₁) \ A) = 0)
    (h₂ : ν (HomConj.mk '' (W ∩ (fun (φ : π →* G) (i : Fin n) =>
      c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ⁻¹' Q₂) ∩ A) = 0) :
    ∃ T ∈ 𝓝 (fun i : Fin n =>
      c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))),
      T ∩ Q₁ = ∅ ∨ T ∩ Q₂ = ∅ := by
  classical
  let _ := homTopology π G
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  obtain ⟨Λ, hΛa, hΛ, hΛreg, -⟩ := exists_centralizerFields hι hinj hu Bc hB hsym hpos
  have hmin : φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π := fun X => by
    refine ⟨fun h g => (adRepresentation_apply g X).trans ?_, fun h γ => h (φ γ)⟩
    exact chartAd_apply_of_mem_centerSubmodule _
      (hirr 0 X ((adRepresentation_apply _ X).symm.trans (h _))
        ((adRepresentation_apply _ X).symm.trans (h _))) g
  obtain ⟨a, l, δ, τ, M, Wχ, χ, hδ, hτ0, hτU, hτs, hτan, hvel, hM, -, hdet, hkerv, hWo, hχ, hleft,
    hright⟩ := exists_boxChart hι hinj e Bc hB hsym hpos (isOpen_setOf_label e (j := j) hcomm k hc)
      hφ hmin hirr
  subst hτ0
  have hfull : ∀ x ∈ ball
      (0 : (Fin (n + 1) → EuclideanSpace ℝ (Fin a)) × EuclideanSpace ℝ (Fin l)) δ,
      ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ x a) (u b)) →
        ∃ v, ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) x v = u γ := fun x hx u hu =>
    (hvel x hx u hu).exists
  have hball : ∀ (w : Fin (n + 1) → EuclideanSpace ℝ (Fin a)) (μ : EuclideanSpace ℝ (Fin l)),
      (w, μ) ∈ ball (0 : _ × _) δ ↔ w ∈ ball 0 δ ∧ μ ∈ ball 0 δ := fun w μ => by
    rw [show (0 : (Fin (n + 1) → EuclideanSpace ℝ (Fin a)) × EuclideanSpace ℝ (Fin l)) =
      ((0 : Fin (n + 1) → EuclideanSpace ℝ (Fin a)), (0 : EuclideanSpace ℝ (Fin l))) from rfl,
      ← ball_prod_same, mem_prod]
  -- the functional criterion
  obtain ⟨Bf, hBf, hfun⟩ := Filter.eventually_iff_exists_mem.1
    (exists_nhds_forall_functional_eq_zero Bc hB hsym hpos habel hmax e hδ hτs hvel hM hdet hkerv
      ht)
  -- a point near which neighbouring conjugates are in general position
  let lift : ∀ i : Fin (n + 1), EuclideanSpace ℝ (Fin a) →L[ℝ]
      (Fin (n + 1) → EuclideanSpace ℝ (Fin a)) × EuclideanSpace ℝ (Fin l) := fun i =>
    (ContinuousLinearMap.single ℝ (fun _ => EuclideanSpace ℝ (Fin a)) i).prod 0
  have hlift0 : ∀ i, lift i 0 = 0 := fun i => map_zero _
  have hsingle : ∀ i x, lift i x = (Pi.single i x, 0) := fun i x => rfl
  have h0 : (0 : (Fin (n + 1) → EuclideanSpace ℝ (Fin a)) × EuclideanSpace ℝ (Fin l)) ∈ ball 0 δ :=
    mem_ball_self hδ
  have hfam : ∀ (i : Fin (n + 1)) γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) 𝓘(ℝ, E) ∞
      (fun x => τ (lift i x) γ) 0 := fun i γ =>
    ContMDiffAt.comp 0 (g := fun q => τ q γ) (f := lift i) (by rw [hlift0]; exact hτs γ _ h0)
      (lift i).contDiff.contDiffAt.contMDiffAt
  have hfamd : ∀ (i : Fin (n + 1)) γ w, rightLogDeriv 𝓘(ℝ, E) (fun x => τ (lift i x) γ) 0 w =
      rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) 0 (Pi.single i w, 0) := fun i γ w => by
    rw [rightLogDeriv_comp 𝓘(ℝ, E) (y := fun q => τ q γ) (f := lift i) (q := 0)
      (by rw [hlift0]; exact hτs γ _ h0) (lift i).differentiableAt]
    simp [hlift0, hsingle]
  obtain ⟨w₁, hw₁, hgen₁⟩ := exists_sewingPoints Bc hB hsym hpos habel hmax
    (a := fun i x => genValues e (τ (lift i x)) (.inl i))
    (b := fun i x => genValues e (τ (lift i x)) (.inr i)) (p := fun _ => 0)
    (fun i => hfam i _) (fun i => hfam i _) (fun i α ε h => by
      simp only [hlift0] at h
      obtain ⟨w, hw, -⟩ := hkerv 0 h0 i (α, ε) h
      exact ⟨w, (hfamd i _ w).trans (Prod.ext_iff.1 hw).1,
        (hfamd i _ w).trans (Prod.ext_iff.1 hw).2⟩)
    (fun i v => by simpa only [hlift0] using ht i v)
    (ball_mem_nhds (0 : Fin (n + 1) → EuclideanSpace ℝ (Fin a)) hδ)
  have hmem₁ : (w₁, (0 : EuclideanSpace ℝ (Fin l))) ∈ ball (0 : _ × _) δ :=
    (hball w₁ 0).2 ⟨hw₁, mem_ball_self hδ⟩
  have hpair : ∀ i, genValues e (τ (w₁, 0)) (.inl i) = genValues e (τ (lift i (w₁ i))) (.inl i) ∧
      genValues e (τ (w₁, 0)) (.inr i) = genValues e (τ (lift i (w₁ i))) (.inr i) := fun i => by
    refine hdet _ hmem₁ (lift i (w₁ i)) ?_ rfl i (by simp [hsingle])
    rw [hsingle]
    refine (hball _ _).2 ⟨?_, mem_ball_self hδ⟩
    rw [mem_ball_zero_iff, pi_norm_lt_iff hδ] at hw₁ ⊢
    intro m
    rcases eq_or_ne m i with rfl | hm
    · simpa using hw₁ m
    · simpa [hm] using hδ
  obtain ⟨r, hr, hrf⟩ := Metric.mem_nhds_iff.1 hBf
  obtain ⟨N₁, hN₁, B₀, S, hN₁b, hB₀o, -, hB₀0, hN₁B, hBS, hBd, hregN⟩ :=
    exists_regular_sewingValues e Bc hB hsym hpos
      (V := ball 0 δ ∩ Prod.snd ⁻¹' ball (0 : EuclideanSpace ℝ (Fin l)) r)
      (isOpen_ball.inter (isOpen_ball.preimage continuous_snd))
      (fun x hx γ => hτs γ x hx.1) ⟨hmem₁, mem_ball_self hr⟩ (hfull _ hmem₁)
      (fun i i' hii' η h1 h2 => by
        rw [(hpair i).1, (hpair i).2] at h1
        rw [(hpair i').1, (hpair i').2] at h2
        exact hgen₁ i i' (fun h => by rw [h] at hii'; omega) η h1 h2)
      (isOpen_ball.mem_nhds hw₁)
  have hBin : ∀ μ ∈ B₀, μ ∈ ball 0 δ ∧ μ ∈ Bf := fun μ hμ => by
    have h := hN₁B (show (w₁, μ) ∈ N₁ ×ˢ B₀ from ⟨mem_of_mem_nhds hN₁, hμ⟩)
    exact ⟨((hball w₁ μ).1 h.1).2, hrf h.2⟩
  -- the motions
  let _ : MeasurableSpace (Fin (n + 1) → EuclideanSpace ℝ (Fin a)) := borel _
  have : BorelSpace (Fin (n + 1) → EuclideanSpace ℝ (Fin a)) := ⟨rfl⟩
  let ρ : Measure (Fin (n + 1) → EuclideanSpace ℝ (Fin a)) := Measure.addHaar
  let lam : Measure (EuclideanSpace ℝ (Fin l)) := volume
  choose s hs using fun q : {p : Fin (n + 1) × Fin (n + 1) // (p.2 : ℕ) = p.1 + 1} × E =>
    exists_rotatedTwist e B hBc hB hsym hpos (by omega) hcyc hν hval hfin hsq hι hinj hu A hΛ hΛa
      (ρ.prod lam) isOpen_ball (fun x hx γ => hτs γ x hx) (fun x hx u hu => by
        obtain ⟨v, hv⟩ := hfull x hx u hu
        exact ⟨v, fun γ => (hv γ).symm⟩)
      hM hWo hχ hleft (fun ψ hψ => (hright ψ hψ).2) hA
      (fun β => (hAinv β).symm ▸ EventuallyEq.rfl) q.1 q.2
  refine exists_nhds_one_kind_of_box (τ := τ) hn e B hBc hB hsym hpos hcyc hν hval hι hinj hp hjp
    hc hcomm k ρ lam hδ (fun x hx => (hτU x hx).1) (fun x hx γ => hτs γ x hx) hfull hM hWo
    hχ.continuousOn hleft hright hirr hB₀o hB₀0 (fun μ hμ => (hBin μ hμ).1) hBS hBd (s := s)
    (fun q x hx => (hs q x hx).1) (fun q x hx => (hs q x hx).2.1)
    (fun q x hx => (hs q x hx).2.2.1) (fun μ hμ f hf => ?_) hWnull hQ₁ hQ₂ hcov h₁ h₂
  refine hfun μ (hBin μ hμ.1).2 f fun i i' hii' => ?_
  let γ₀ : π := e.symm (surfaceA (n + 1) i) * e.symm (surfaceB (n + 1) i) *
    (e.symm (surfaceA (n + 1) i))⁻¹ * (e.symm (surfaceA (n + 1) i') *
      e.symm (surfaceB (n + 1) i') * (e.symm (surfaceA (n + 1) i'))⁻¹)
  have hγ₀ : ∀ ψ : π →* G, ψ γ₀ = genValues e ψ (.inl i) * genValues e ψ (.inr i) *
      (genValues e ψ (.inl i))⁻¹ * (genValues e ψ (.inl i') * genValues e ψ (.inr i') *
        (genValues e ψ (.inl i'))⁻¹) := fun ψ => by
    simp only [γ₀, map_mul, map_inv]
    rfl
  have hμ' : μ ∈ ball (0 : EuclideanSpace ℝ (Fin l)) δ := (hBin μ hμ.1).1
  have han : AnalyticOnNhd ℝ (fun w => ι (τ (w, μ) γ₀)) (ball 0 δ) := fun w hw =>
    AnalyticAt.comp (g := fun q => ι (τ q γ₀)) (f := fun w => (w, μ))
      (hτan γ₀ _ ((hball w μ).2 ⟨hw, hμ'⟩)) (analyticAt_id.prod analyticAt_const)
  obtain ⟨w₂, hw₂, hreg⟩ := hregN μ hμ i i' hii'
  obtain ⟨O, hO, -, hOd, hOreg⟩ := exists_open_dense_regular Bc hB hsym hpos hι hinj isOpen_ball
    (convex_ball _ _) han (hN₁b hw₂) (by
      show ∀ x y, _
      rw [hγ₀]
      exact hreg)
  refine ⟨O, hO, hOd, fun w hw hwμ ζ hζ => ?_⟩
  obtain ⟨v, hv⟩ := exists_chartAd_field_eq (F := fun g => Λ (ι g))
    (fun g hg x hx => (hΛreg g hg).1 x hx)
    (a := genValues e (τ (w, μ)) (.inl i)) (b := genValues e (τ (w, μ)) (.inr i))
    (c := genValues e (τ (w, μ)) (.inl i')) (d := genValues e (τ (w, μ)) (.inr i'))
    (by
      show ∀ x y, _
      rw [← hγ₀ (τ (w, μ))]
      exact hOreg w hw) hζ
  obtain ⟨-, -, -, h1, h2, h3⟩ := hs (⟨(i, i'), hii'⟩, v) (w, μ) hwμ
  refine ⟨_, hf (⟨(i, i'), hii'⟩, v) w hwμ, ?_⟩
  simp only at h1 h2 h3
  rw [hv, hM _ hwμ] at h1
  rw [hv] at h2
  exact ⟨h1, h2, h3⟩

include hn hBc hB hsym hpos hcyc hν hfin hsq hval hι hinj hu hp hj hjp hc hcomm hfib in
/-- **The sewing set.**  A preconnected set of tuples, dense among the values of every conull open
set of representations over the label, near each point of which one of two kinds filling these
values is absent. -/
theorem exists_sewingSet
    (hne : ∀ V : Set (π →* G), IsOpen[homTopology π G] V → V.Nonempty → ν (HomConj.mk '' V) ≠ 0)
    {A : Set (HomConj π G)}
    (hA : letI := homConjTopology π G; letI : MeasurableSpace (HomConj π G) := borel _
      MeasurableSet A)
    (hAinv : ∀ β : MulAut π, HomConj.comap (β * β) ⁻¹' A = A) :
    ∃ V : Set (Fin n → P), IsPreconnected V ∧
      ∀ W : Set (π →* G), IsOpen[homTopology π G] W →
        W ⊆ {φ : π →* G |
          (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k} →
        ν (HomConj.mk '' ({φ : π →* G |
          (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k} \ W)) =
            0 →
        V ⊆ closure ((fun (φ : π →* G) (i : Fin n) =>
            c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) '' W) ∧
        (fun (φ : π →* G) (i : Fin n) =>
            c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) '' W ⊆
          closure V ∧
        ∀ K L : Set (Fin n → P), IsOpen K → IsOpen L →
          K ∪ L = (fun (φ : π →* G) (i : Fin n) =>
            c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) '' W →
          ν (HomConj.mk '' (W ∩ (fun (φ : π →* G) (i : Fin n) =>
            c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ⁻¹' K) \ A) =
              0 →
          ν (HomConj.mk '' (W ∩ (fun (φ : π →* G) (i : Fin n) =>
            c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ⁻¹' L) ∩ A) =
              0 →
          ∀ M ∈ V, ∃ T ∈ 𝓝 M, T ∩ K = ∅ ∨ T ∩ L = ∅ := by
  by_cases hk : j k = 1
  swap
  · refine ⟨∅, isPreconnected_empty, fun W _ hWC _ => ⟨empty_subset _, ?_, fun _ _ _ _ _ _ _ M hM =>
      hM.elim⟩⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact absurd ((congrArg j (hWC hφ)).symm.trans
      (map_prod_commutatorLift_genValues e j hcomm φ)) hk
  obtain ⟨t, -, habel, hmax⟩ := exists_maximalAbelian (G := G) (s := (⊥ : Submodule ℝ E))
    fun x hx y _ => by simp [(Submodule.mem_bot ℝ).1 hx]
  obtain ⟨V, hVp, hVd, hV⟩ := exists_turnedValues e hB hsym hpos habel hmax hι hinj hp hj hjp hc
    hcomm hn hk
  refine ⟨V, hVp, fun W hWo hWC hWnull => ⟨?_, by simp [hVd.closure_eq], ?_⟩⟩
  · rw [(dense_image_commutatorTuple e j hcomm hc hfib hk hne hWnull).closure_eq]
    exact subset_univ _
  intro K L hK hL hKL h₁ h₂ M hM
  obtain ⟨φ, hφ, hφM, hxt, hxf⟩ := hV M hM
  obtain ⟨T, hT, hTKL⟩ := exists_nhds_one_kind_of_torus_handles hn e B hBc hB hsym hpos hcyc hν
    hfin hsq hval hι hinj hu hp hjp hc hcomm k habel hmax hφ
    hxt hxf hA hAinv hWnull hK hL hKL.ge h₁ h₂
  exact ⟨T, (funext hφM) ▸ hT, hTKL⟩

end Goldman.CompactErgodicity.Orbit
