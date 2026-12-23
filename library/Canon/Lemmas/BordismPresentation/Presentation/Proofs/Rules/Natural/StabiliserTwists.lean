/-
Classes fixing a longitude, in the values of twists along handles.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.Configuration
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Nonseparating
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.NonseparatingClass
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StabiliserLantern
import Canon.Bridge.Proofs.Surface.ToHomeoMod

/-!
# The stabiliser of a longitude through an action by handle twists

Let a homomorphism of the mapping class group of a closed surface send the twists of a Humphries
system, of one handedness, to twists along handles with the relations of a closed surface.  A
subgroup of the values with the generators of the stabiliser of the first meridian holds, moved
by the two products of the first meridian and the first loop, every value of a class which fixes
the first longitude.

## Main results

* `BordismPresentation.Nonseparating.conj_mem_of_smul_eq`: left-handed twists.
* `BordismPresentation.Nonseparating.conj_mem_of_sameCircle`: either handedness, for circles.
-/

noncomputable section

open Set Function Topology Surface
open scoped Manifold ContDiff
open Lyubashenko.MappingClass
open BordismPresentation.Surgery (SameCircle)
open Surface.Wajnryb (flipWord upWord lanternWord)

namespace BordismPresentation.Nonseparating

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ} {c : ℕ → Set S}
  {G : Type*} [Group G] {T : HandleData G}

/-- **The stabiliser of the longitude**: through left-handed twists, its values lie in the two
conjugates of a subgroup with the generators of the stabiliser of the meridian. -/
theorem conj_mem_of_smul_eq (Sg : ClosedOriented S g) (hg : 1 ≤ g) (hc : IsHumphriesSystem g c)
    (hT : T.IsClosedHandleTwists g) (ρ : Mod Sg.orientation (∅ : Set S) →* G)
    (hρ : ∀ i ∈ humphriesIndices g, ∃ t, IsDehnTwist Sg.orientation ∅ (c i) t ∧
      ρ t⁻¹ = T.chainTwist i)
    (K : Subgroup G) (hK : ∀ i ∈ humphriesIndices g, i ≠ 2 → T.chainTwist i ∈ K)
    (hflip : T.b 1 * T.d 1 * T.d 1 * T.b 1 ∈ K) (he : 3 ≤ g → T.e 3 ∈ K)
    (h2 : IsSimpleClosedCurve (c 2)) {x : Mod Sg.orientation (∅ : Set S)}
    (hx : toHomeoMod Sg.orientation x • CurveClass.mk (c 2) h2 = CurveClass.mk (c 2) h2) :
    T.b 1 * T.d 1 * ρ x * (T.b 1 * T.d 1)⁻¹ ∈ K ∧
      (T.d 1 * T.b 1)⁻¹ * ρ x * (T.d 1 * T.b 1) ∈ K := by
  classical
  choose t ht hρt using hρ
  have hidx : ∀ {i}, 1 ≤ i → i ≤ 2 * g → i ∈ humphriesIndices g := fun {i} h1 h2 => by
    unfold humphriesIndices
    split <;> simp <;> omega
  have m1 : 1 ∈ humphriesIndices g := hidx le_rfl (by omega)
  have m2 : 2 ∈ humphriesIndices g := hidx (by omega) (by omega)
  let σ : ℕ → Mod Sg.orientation (∅ : Set S) := fun i =>
    if h : i ∈ humphriesIndices g then (t i h)⁻¹ else 1
  let L : ℕ → HomeoMod Sg.orientation (∅ : Set S) := fun i => toHomeoMod Sg.orientation (σ i)
  have hσ : ∀ i ∈ humphriesIndices g, ρ (σ i) = T.chainTwist i := fun i hi => by
    simp only [σ, dif_pos hi]
    exact hρt i hi
  have hL : ∀ i ∈ humphriesIndices g, IsLeftDehnTwist Sg.orientation (c i) (L i) := fun i hi => by
    simp only [L, σ, dif_pos hi]
    exact (ht i hi).isLeftDehnTwist
  -- the pull-back of the subgroup
  have hb1 : T.chainTwist 2 = T.b 1 := rfl
  have hd1 : T.chainTwist 1 = T.d 1 := rfl
  let K' : Subgroup (HomeoMod Sg.orientation (∅ : Set S)) :=
    (K.comap ρ).map (toHomeoMod Sg.orientation)
  have hmem : ∀ y, ρ y ∈ K → toHomeoMod Sg.orientation y ∈ K' := fun y hy =>
    Subgroup.mem_map_of_mem _ hy
  have key : ∀ a : Mod Sg.orientation (∅ : Set S),
      toHomeoMod Sg.orientation a • CurveClass.mk (c 1) (hc.isNonseparatingCurve 1 m1).1 =
        CurveClass.mk (c 1) (hc.isNonseparatingCurve 1 m1).1 → ρ a ∈ K := fun a ha => by
    have h := mem_of_smul_eq hg hc (fun i hi => ⟨_, ht i hi⟩) hL K'
      (fun i hi hi2 => hmem _ (by rw [hσ i hi]; exact hK i hi hi2))
      (by
        have e : flipWord L = toHomeoMod Sg.orientation (flipWord σ) := by
          simp only [flipWord, map_mul, L]
        rw [e]
        refine hmem _ ?_
        simp only [flipWord, map_mul]
        rw [hσ 1 m1, hσ 2 m2, hb1, hd1]
        exact hflip)
      (fun h3 => by
        have hle : ∀ i, i ≤ 2 * g → i ∈ humphriesIndices g := fun i hi => by
          rcases Nat.eq_zero_or_pos i with rfl | hp
          · simp [humphriesIndices, show 2 ≤ g by omega]
          · exact hidx hp hi
        have e : upWord g L * upWord g L * L 0 * (upWord g L * upWord g L)⁻¹ =
            toHomeoMod Sg.orientation
              (upWord g σ * upWord g σ * σ 0 * (upWord g σ * upWord g σ)⁻¹) := by
          simp [upWord, map_list_prod, L, List.map_map, Function.comp_def]
        rw [e]
        refine hmem _ ?_
        have eu : ρ (upWord g σ) = upWord g T.chainTwist := by
          simp only [upWord, map_list_prod, List.map_map]
          refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
          rw [List.mem_range'_1] at hi
          exact hσ i (hle i (by omega))
        simp only [map_mul, map_inv, eu, hσ 0 (hle 0 (by omega))]
        refine upWord_sq_conj_zero_mem (hT.relations h3) K
          (fun i hi hi2 => hK i (hle i (by omega)) hi2) ?_
        have e2 : lanternWord (T.localTwist 2) 2 = lanternWord T.chainTwist 2 :=
          Surface.Wajnryb.lanternWord_congr (fun i hi => by
            interval_cases i <;> simp [HandleData.localTwist, HandleData.chainTwist, hT.e_one]) 2
        rw [← e2, hT.toIsHandleTwists.lanternWord_widen le_rfl (by omega)]
        exact he h3)
      (hc.isNonseparatingCurve 1 m1).1 ha
    obtain ⟨y, hy, hya⟩ := Subgroup.mem_map.1 h
    rwa [← (Sg.bijective_toHomeoMod hg).1 hya]
  have c12 : CrossOnce (c 1) (c 2) := hc.crossOnce 1 m1 2 m2 (.inl ⟨le_rfl, rfl⟩)
  have c21 : CrossOnce (c 2) (c 1) := hc.crossOnce 2 m2 1 m1 (.inr (.inl ⟨le_rfl, rfl⟩))
  have e21 := (hL 2 m2).mul_smul_mk_of_crossOnce (hL 1 m1) h2 (hc.isNonseparatingCurve 1 m1).1 c21
  have e12 := (hL 1 m1).mul_smul_mk_of_crossOnce (hL 2 m2) (hc.isNonseparatingCurve 1 m1).1 h2 c12
  refine ⟨?_, ?_⟩
  · have h := key (σ 2 * σ 1 * x * (σ 2 * σ 1)⁻¹) (by
      simp only [map_mul, map_inv, mul_smul]
      rw [inv_smul_eq_iff.2 ((mul_smul _ _ _).trans e21).symm, hx]
      exact e21)
    simpa only [map_mul, map_inv, hσ 1 m1, hσ 2 m2, hb1, hd1] using h
  · have h := key ((σ 1 * σ 2)⁻¹ * x * (σ 1 * σ 2)) (by
      simp only [map_mul, map_inv, mul_smul]
      rw [e12, hx]
      exact inv_smul_eq_iff.2 ((mul_smul _ _ _).trans e12).symm)
    simpa only [map_mul, map_inv, hσ 1 m1, hσ 2 m2, hb1, hd1] using h

/-- **The same for either handedness and for circles**: a diffeomorphism which keeps the circle of
the longitude up to homotopy and reversal has its value in the two conjugates. -/
theorem conj_mem_of_sameCircle (Sg : ClosedOriented S g) (hg : 1 ≤ g)
    (hc : IsHumphriesSystem g c) (hT : T.IsClosedHandleTwists g)
    (ρ : Mod Sg.orientation (∅ : Set S) →* G) (s : Bool)
    (hρ : ∀ i ∈ humphriesIndices g, ∃ t, IsDehnTwist Sg.orientation ∅ (c i) t ∧
      ρ (if s then t else t⁻¹) = T.chainTwist i)
    (K : Subgroup G) (hK : ∀ i ∈ humphriesIndices g, i ≠ 2 → T.chainTwist i ∈ K)
    (hflip : T.b 1 * T.d 1 * T.d 1 * T.b 1 ∈ K) (he : 3 ≤ g → T.e 3 ∈ K)
    {γ : C(Circle, S)} (hγ : IsEmbedding γ) (hγr : range γ = c 2)
    (f : diffeoGroup Sg.orientation (∅ : Set S))
    (hf : SameCircle (((f : S ≃ₜ S) : C(S, S)).comp γ) γ) :
    T.b 1 * T.d 1 * ρ (QuotientGroup.mk f) * (T.b 1 * T.d 1)⁻¹ ∈ K ∧
      (T.d 1 * T.b 1)⁻¹ * ρ (QuotientGroup.mk f) * (T.d 1 * T.b 1) ∈ K := by
  have m2 : 2 ∈ humphriesIndices g := by
    unfold humphriesIndices
    split <;> simp <;> omega
  have hn := hc.isNonseparatingCurve 2 m2
  have hfγ : IsEmbedding (((f : S ≃ₜ S) : C(S, S)).comp γ) :=
    (f : S ≃ₜ S).isEmbedding.comp hγ
  have hfr : range (((f : S ≃ₜ S) : C(S, S)).comp γ) = (f : S ≃ₜ S) '' c 2 := by
    rw [← hγr]
    exact range_comp (f : S ≃ₜ S) γ
  have hcl := mk_eq_mk_of_sameCircle Sg.orientation hfγ hγ
    (by rw [hfr, ← image_compl_eq (f : S ≃ₜ S).bijective]
        exact hn.2.isPreconnected.image _ (f : S ≃ₜ S).continuous.continuousOn) hf
  have himg : (QuotientGroup.mk (⟨f, diffeoGroup_le_homeoGroup ∅ f.2⟩ :
        homeoGroup Sg.orientation (∅ : Set S)) : HomeoMod Sg.orientation (∅ : Set S)) •
      CurveClass.mk (c 2) hn.1 = CurveClass.mk (c 2) hn.1 := by
    rw [CurveClass.mk_smul_mk]
    convert hcl using 2
    · exact hfr.symm
    · exact hγr.symm
  cases s
  · refine conj_mem_of_smul_eq Sg hg hc hT ρ ?_ K hK hflip he hn.1 ?_
    · exact hρ
    · rw [toHomeoMod_mk]
      exact himg
  · let Sg' : ClosedOriented S g := ⟨-Sg.orientation, Sg.isOfType⟩
    have key : ∀ x : Mod Sg.orientation (∅ : Set S),
        (negModEquiv Sg.orientation).symm.toMonoidHom (negModEquiv Sg.orientation x) = x :=
      fun x => (negModEquiv Sg.orientation).symm_apply_apply x
    obtain ⟨f', hf'⟩ : ∃ f' : diffeoGroup (-Sg.orientation) (∅ : Set S),
        (f' : S ≃ₜ S) = f ∧ negModEquiv Sg.orientation (QuotientGroup.mk f) =
          QuotientGroup.mk f' :=
      ⟨(MulEquiv.subgroupCongr (diffeoGroup_neg_eq Sg.orientation).symm) f, rfl, rfl⟩
    have h := conj_mem_of_smul_eq Sg' hg hc hT
      (ρ.comp (negModEquiv Sg.orientation).symm.toMonoidHom)
      (fun i hi => by
        obtain ⟨t, ht, hρt⟩ := hρ i hi
        refine ⟨(negModEquiv Sg.orientation t)⁻¹, isDehnTwist_negModEquiv Sg.orientation ht, ?_⟩
        rw [inv_inv]
        exact (congrArg ρ (key t)).trans hρt)
      K hK hflip he hn.1 (x := QuotientGroup.mk f') (by
        rw [toHomeoMod_mk, CurveClass.mk_smul_mk]
        rw [CurveClass.mk_smul_mk] at himg
        simpa only [hf'.1] using himg)
    have e : (ρ.comp (negModEquiv Sg.orientation).symm.toMonoidHom) (QuotientGroup.mk f') =
        ρ (QuotientGroup.mk f) := by
      rw [← hf'.2]
      exact congrArg ρ (key _)
    rwa [e] at h

end BordismPresentation.Nonseparating
