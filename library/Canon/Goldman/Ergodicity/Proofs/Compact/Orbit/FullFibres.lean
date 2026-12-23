/-
The tuples of regular values over whose conjugates a fibre has a full point.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CrossTuples
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.FullValues
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.RegularLabel

/-!
# Tuples with full fibres

Fix the product `k` of the lifted commutators.  Conjugation acts on the tuples of lifted
commutators through lifts, so representations with the same tuple stay so when both are
conjugated.  Hence the tuples of regular values one of whose representations has a conjugate with
a full point in its fibre form an open set, on which every representation has such a conjugate.
Almost every class over regular values has its tuple in this set.

## Main results

* `Goldman.CompactErgodicity.Orbit.isPreconnected_setOf_range_eq`: the fibres are preconnected.
* `Goldman.CompactErgodicity.Orbit.exists_fullTuples`: the set of tuples.
-/

open Filter Function MeasureTheory Set LieGroup LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology commutatorElement Matrix.Norms.L2Operator

noncomputable section

universe u

namespace Goldman.CompactErgodicity.Orbit

/-- The fibres of the lifted commutators of all handles in the tuples of values are preconnected
when the fibres of the lifted commutator are. -/
theorem isPreconnected_setOf_range_eq {π : Type*} [Group π] {n : ℕ}
    (e : π ≃* SurfaceGroup (n + 1)) {G : Type*} [Group G] [TopologicalSpace G]
    {P : Type*} [Group P] {c : G → G → P} (j : P →* G) (hcomm : ∀ a b, j (c a b) = ⁅a, b⁆)
    (hconn : ∀ y, IsPreconnected {q : G × G | c q.1 q.2 = y}) {X : Type*} [TopologicalSpace X]
    {ev : (Fin (n + 1) ⊕ Fin (n + 1) → G) → X} (hev : Continuous ev) {F : X → Fin (n + 1) → P}
    (hF : ∀ y, F (ev y) = fun i => c (y (.inl i)) (y (.inr i))) (ψ : π →* G) :
    IsPreconnected {x | x ∈ range (fun φ : π →* G => ev (genValues e φ)) ∧
      F x = F (ev (genValues e ψ))} := by
  set v : Fin (n + 1) → P := fun i => c (genValues e ψ (.inl i)) (genValues e ψ (.inr i))
  convert (isPreconnected_univ_pi fun i => hconn (v i)).image
    (fun y : Fin (n + 1) → G × G => ev (Sum.elim (fun i => (y i).1) fun i => (y i).2))
    (hev.comp (continuous_pi fun s => by cases s <;> simp <;> fun_prop)).continuousOn using 1
  ext x
  constructor
  · rintro ⟨⟨φ, rfl⟩, hx⟩
    rw [hF, hF] at hx
    exact ⟨fun i => (genValues e φ (.inl i), genValues e φ (.inr i)), fun i _ => congrFun hx i,
      congrArg ev (funext fun s => by cases s <;> rfl)⟩
  · rintro ⟨y, hy, rfl⟩
    set t : Fin (n + 1) ⊕ Fin (n + 1) → G := Sum.elim (fun i => (y i).1) fun i => (y i).2
    have hv : (fun i => c (t (.inl i)) (t (.inr i))) = v := funext fun i => hy i (mem_univ i)
    have hrel : FreeGroup.lift t (freeRelator (n + 1)) = 1 := by
      have h := map_prod_commutatorLift j (MonoidHom.id G) (c := c) hcomm t
      rw [show (List.ofFn fun i => c (t (.inl i)) (t (.inr i))) = List.ofFn v from
        congrArg List.ofFn hv, map_prod_commutatorLift_genValues e j hcomm ψ] at h
      exact h.symm
    refine ⟨⟨homOfValues e t hrel, by simp only [genValues_homOfValues]; rfl⟩, ?_⟩
    show F (ev t) = F (ev (genValues e ψ))
    rw [hF, hF, hv]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {n : ℕ}
  (e : π ≃* SurfaceGroup (n + 1)) (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ a b, Bc a b = B a b)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {z : π × π →₀ ℤ}
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ z.support, (z ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    @Measure (HomConj π G) (borel (HomConj π G))}
  (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B z (centralLocus π G) ν)
  {r : ℝ} (hr : r ≠ 0)
  (hval : ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
    ∑ ab ∈ z.support, (z ab : ℝ) * f ab.1 ab.2 =
      r * Goldman.handleSum (surfaceA (n + 1)) (surfaceB (n + 1))
        fun a b => f (e.symm a) (e.symm b))
  {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
  {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {p : P →* G ⧸ Subgroup.center G} (hp : IsCoveringMap p) {j : P →* G} [DiscreteTopology j.ker]
  (hjp : ∀ x, ((j x : G) : G ⧸ Subgroup.center G) = p x) {c : G → G → P}
  (hc : Continuous fun x : G × G => c x.1 x.2) (hcomm : ∀ a b, j (c a b) = ⁅a, b⁆)
  (hcconj : ∀ (h : P) (h' : G), p h = h' → ∀ a b,
    c (h' * a * h'⁻¹) (h' * b * h'⁻¹) = h * c a b * h⁻¹)
  (hconn : ∀ y, IsPreconnected {q : G × G | c q.1 q.2 = y}) (k : P)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {κ : Type*} {fl : κ → ℝ → X → X}
  (hfl : ∀ i, AnalyticOnNhd ℝ (fun q : ℝ × X => fl i q.1 q.2) univ)
  (h0 : ∀ i x, fl i 0 x = x) (hinv : ∀ i t x, fl i (-t) (fl i t x) = x)
  {ev : (Fin (n + 1) ⊕ Fin (n + 1) → G) → X} (hev : Continuous ev)
  (hH : ∀ i t, ∀ x ∈ range (fun φ : π →* G => ev (genValues e φ)),
    fl i t x ∈ range fun φ : π →* G => ev (genValues e φ))
  {F : X → Fin (n + 1) → P} (hF : ∀ y, F (ev y) = fun i => c (y (.inl i)) (y (.inr i)))
  {U M : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]

include hBc hB hsym hpos hcyc hν hr hval hι hinj hp hjp hc hcomm hcconj hconn hfl h0 hinv hev hH
  hF in
/-- **Tuples with full fibres.**  Let `R₀` be an open set of tuples over which all
handles fix only central vectors, let boxes cover the representations with such handles, and let
every non-empty open set of representations over `k` with such handles contain one whose fibre
has a full point.  In an open part of `R₀`, outside of which the classes over `R₀` are null, every
representation has a conjugate over `R₀` whose fibre has a full point. -/
theorem exists_fullTuples {R₀ : Set (Fin n → P)} (hR₀ : IsOpen R₀)
    (hirr : ∀ φ : π →* G,
      (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k →
      (fun i : Fin n => c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ∈
        R₀ →
      ∀ i y, chartAd 𝓘(ℝ, E) (genValues e φ (.inl i)) y = y →
        chartAd 𝓘(ℝ, E) (genValues e φ (.inr i)) y = y → y ∈ centerSubmodule 𝓘(ℝ, E) G)
    (hboxes : ∀ φ : π →* G,
      (∀ i y, chartAd 𝓘(ℝ, E) (genValues e φ (.inl i)) y = y →
        chartAd 𝓘(ℝ, E) (genValues e φ (.inr i)) y = y → y ∈ centerSubmodule 𝓘(ℝ, E) G) →
      ∃ (τ : U × M → (π →* G)) (χ : X → U × M) (W : Set X) (I : Set U) (J : Set M),
        ev (genValues e φ) ∈ W ∧
        IsBox (range fun φ : π →* G => ev (genValues e φ)) F
          ((fun φ => ev (genValues e φ)) ∘ τ) χ W I J ∧
        (∀ y ∈ I ×ˢ J, ∀ γ, ContMDiffAt 𝓘(ℝ, U × M) 𝓘(ℝ, E) ∞ (fun w => τ w γ) y) ∧
        (∀ y ∈ I ×ˢ J, ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ y a) (u b)) →
          ∃ w, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) y w) ∧
        ∀ ψ, ev (genValues e ψ) ∈ W → τ (χ (ev (genValues e ψ))) = ψ)
    (hdense : ∀ O, IsOpen[homTopology π G] O → O.Nonempty →
      (∀ φ ∈ O, (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k ∧
        ∀ i y, chartAd 𝓘(ℝ, E) (genValues e φ (.inl i)) y = y →
          chartAd 𝓘(ℝ, E) (genValues e φ (.inr i)) y = y → y ∈ centerSubmodule 𝓘(ℝ, E) G) →
      ∃ ψ ∈ O, ∃ x ∈ range (fun φ : π →* G => ev (genValues e φ)),
        F x = F (ev (genValues e ψ)) ∧
          IsFullAt fl (range fun φ : π →* G => ev (genValues e φ)) x) :
    ∃ R ⊆ R₀, IsOpen R ∧
      ν (HomConj.mk '' {φ ∈ {φ : π →* G |
          (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k} |
        (fun i : Fin n =>
            c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ∈ R₀ ∧
          (fun i : Fin n =>
            c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ∉ R}) = 0 ∧
      ∀ φ : π →* G,
        (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k →
        (fun i : Fin n => c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ∈
          R →
        ∃ h : G,
          (List.ofFn fun i => c (genValues e (conjHom h φ) (.inl i))
            (genValues e (conjHom h φ) (.inr i))).prod = k ∧
          (fun i : Fin n => c (genValues e (conjHom h φ) (.inl i.castSucc))
            (genValues e (conjHom h φ) (.inr i.castSucc))) ∈ R₀ ∧
          ∃ x ∈ range (fun φ : π →* G => ev (genValues e φ)),
            F x = F (ev (genValues e (conjHom h φ))) ∧
              IsFullAt fl (range fun φ : π →* G => ev (genValues e φ)) x := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let _ := homTopology π G
  obtain ⟨ex, hex, hexs, hex0, -⟩ := exists_smooth_exponential (E := E) hι hinj
  set H := range fun φ : π →* G => ev (genValues e φ)
  let val : (π →* G) → Fin n → P := fun φ i =>
    c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))
  let all : (π →* G) → Fin (n + 1) → P := fun φ i =>
    c (genValues e φ (.inl i)) (genValues e φ (.inr i))
  let S : Set (π →* G) := {φ | (List.ofFn (all φ)).prod = k ∧ val φ ∈ R₀}
  have hS : IsOpen S := by
    have h := isOpen_setOf_cross e j hcomm k hc hR₀ (O := univ) isOpen_univ
    convert h using 1
    ext φ
    exact ⟨fun h => ⟨h.1, h.2, 0, fun l _ => mem_univ _⟩, fun h => ⟨h.1, h.2.1⟩⟩
  have hgv : Continuous (genValues (G := G) e) := (isInducing_genValues e).continuous
  have hbox : ∀ ψ ∈ S, ∀ x ∈ H, F x = F (ev (genValues e ψ)) →
      ∃ (τ : U × M → (π →* G)) (χ : X → U × M) (W : Set X) (I : Set U) (J : Set M),
        x ∈ W ∧ IsBox H F ((fun φ => ev (genValues e φ)) ∘ τ) χ W I J ∧
        (∀ y ∈ I ×ˢ J, ∀ γ, ContMDiffAt 𝓘(ℝ, U × M) 𝓘(ℝ, E) ∞ (fun w => τ w γ) y) ∧
        (∀ y ∈ I ×ˢ J, ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ y a) (u b)) →
          ∃ (w : U × M) (Y : E), ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) y w +
            (chartAd 𝓘(ℝ, E) (τ y γ) Y - Y)) ∧
        ∀ ψ', ev (genValues e ψ') ∈ W → τ (χ (ev (genValues e ψ'))) = ψ' := by
    rintro ψ hψ _ ⟨φ, rfl⟩ hφ
    rw [hF, hF] at hφ
    have hall : all φ = all ψ := hφ
    have hk : (List.ofFn (all φ)).prod = k := by rw [hall]; exact hψ.1
    have hR : val φ ∈ R₀ :=
      (show val φ = val ψ from funext fun i => congrFun hall i.castSucc) ▸ hψ.2
    obtain ⟨τ, χ, W, I, J, hW, hb, hs, hvel, hright⟩ := hboxes φ (hirr φ hk hR)
    refine ⟨τ, χ, W, I, J, hW, hb, hs, fun y hy u hu => ?_, hright⟩
    obtain ⟨w, hw⟩ := hvel y hy u hu
    exact ⟨w, 0, fun γ => by simp [hw γ]⟩
  set Full : Set (π →* G) := {ψ ∈ S | ∃ x ∈ H, F x = F (ev (genValues e ψ)) ∧ IsFullAt fl H x}
  have hfib : ∀ ψ ∈ S, IsPreconnected {x | x ∈ H ∧ F x = F (ev (genValues e ψ))} := fun ψ _ =>
    isPreconnected_setOf_range_eq e j hcomm hconn hev hF ψ
  have hFull : IsOpen Full :=
    isOpen_setOf_exists_isFullAt_fibre (emb := fun φ => ev (genValues e φ)) hfl h0 hinv hH
      (fun ψ _ => ⟨ψ, rfl⟩) hfib hbox hS (hev.comp hgv)
  let T : Set (π →* G) := S ∩ ⋃ h : G, conjHom h ⁻¹' Full
  have hT : IsOpen T := hS.inter (isOpen_iUnion fun h => hFull.preimage (continuous_conjHom h))
  refine ⟨val '' T, ?_, ?_, ?_, fun φ hφk hφR => ?_⟩
  · rintro _ ⟨ψ, hψ, rfl⟩
    exact hψ.1.2
  · refine isOpen_image_commutatorTuple e j hcomm k hT (fun φ hφ => hφ.1.1) fun φ hφ i V hV => ?_
    exact commutatorLift_image_mem_nhds hι hinj hex hexs hex0 Bc hB hsym hpos hp hc
      (fun a b => by rw [← hjp, hcomm]) (hirr φ hφ.1.1 hφ.1.2 i) hV
  · refine measure_mono_null (image_mono ?_) (measure_classes_forall_not_isFullAt_fibre_eq_zero
      (emb := fun φ => ev (genValues e φ)) hfl h0 hinv hH (fun ψ _ => ⟨ψ, rfl⟩) hfib hbox e B hBc
      hB hsym hpos hcyc hν hr hval hS (hev.comp hgv) fun O hO hne => ?_)
    · rintro φ ⟨hk, hR, hnR⟩
      refine ⟨⟨hk, hR⟩, fun ψ hψ heq x hx hxF hfull => hnR ⟨φ, ⟨⟨hk, hR⟩, ?_⟩, rfl⟩⟩
      obtain ⟨h, rfl⟩ := homConj_mk_eq_iff.1 heq.symm
      exact mem_iUnion.2 ⟨h, hψ, x, hx, hxF, hfull⟩
    · obtain ⟨ψ, hψ, hfull⟩ := hdense (O ∩ S) (hO.inter hS) hne fun φ hφ =>
        ⟨hφ.2.1, hirr φ hφ.2.1 hφ.2.2⟩
      exact ⟨ψ, hψ, hfull⟩
  obtain ⟨ψ, ⟨⟨hψk, -⟩, hψ⟩, hψφ⟩ := hφR
  obtain ⟨h, ⟨hψ'k, hψ'R⟩, hfull⟩ := mem_iUnion.1 hψ
  -- a lift of the conjugating element
  obtain ⟨x, hx⟩ : ∃ x : P, p x = (h : G ⧸ Subgroup.center G) := by
    have : PreconnectedSpace (G ⧸ Subgroup.center G) :=
      QuotientGroup.mk_surjective.denseRange.preconnectedSpace continuous_quot_mk
    have ho : IsOpen (p.range : Set (G ⧸ Subgroup.center G)) := by
      rw [MonoidHom.coe_range]; exact hp.isOpenMap.isOpen_range
    have hu : (p.range : Set (G ⧸ Subgroup.center G)) = univ :=
      IsClopen.eq_univ ⟨Subgroup.isClosed_of_isOpen _ ho, ho⟩ ⟨1, one_mem _⟩
    exact hu.symm.subset (mem_univ (h : G ⧸ Subgroup.center G))
  have hconj : ∀ χ : π →* G, all (conjHom h χ) = fun i => x * all χ i * x⁻¹ := fun χ =>
    funext fun i => hcconj x h hx _ _
  have hall : all φ = all ψ := by
    rw [show all φ = _ from (prod_eq_and_init_eq_iff k).1 ⟨hφk, rfl⟩,
      show all ψ = _ from (prod_eq_and_init_eq_iff k).1 ⟨hψk, hψφ⟩]
  have hsame : all (conjHom h φ) = all (conjHom h ψ) := by rw [hconj, hconj, hall]
  have hval' : val (conjHom h φ) = val (conjHom h ψ) := funext fun i => congrFun hsame i.castSucc
  obtain ⟨y, hy, hyF, hyfull⟩ := hfull
  exact ⟨h, (congrArg (fun v => (List.ofFn v).prod) hsame).trans hψ'k,
    (show val (conjHom h φ) ∈ R₀ from hval' ▸ hψ'R), y, hy, hyF.trans (by
      rw [hF, hF]; exact hsame.symm), hyfull⟩

end Goldman.CompactErgodicity.Orbit
