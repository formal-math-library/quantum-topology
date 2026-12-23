/-
An end that develops to a horoball is a cusp.
-/
import Canon.Hyperbolic.CuspEnd
import Canon.Lemmas.DehnSurgeryCompleteness.CuspEnd
import Canon.Lemmas.Hyperbolic.CuspTorus

/-!
# An end that develops to a horoball is a cusp

Let `P` be a hyperbolic structure on a space with a complete hyperbolic structure, and let the
developing map of `P` send a neighbourhood of an end bijectively onto a horoball.  Then this end has
a closed neighbourhood that is isometric to the quotient of a closed horoball by a group of
translations of rank two.

## Main result

* `ComparisonTheorems.CompleteEnd.exists_isCusp_of_isCuspEnd`
-/

open Filter Set Topology
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups NNReal

noncomputable section

namespace ComparisonTheorems.CompleteEnd

/-- Two real numbers have the same image on the circle of length one if they differ by an
integer. -/
theorem coe_unitAddCircle_eq_iff {x y : ℝ} :
    (x : UnitAddCircle) = y ↔ ∃ n : ℤ, y = x + n := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun n => ?_
  rw [zsmul_one, eq_comm, neg_add_eq_iff_eq_add]

/-- **The product of a torus and a half-line.** Let `f` be defined on the points of the upper
half-space above some height, let two points have the same image exactly when they differ by an
integral combination of two independent translations, and let only points below some height be
mapped into a given compact set. Then `f` induces a closed embedding of `T² × [0, ∞)` onto its
image. -/
theorem exists_isClosedEmbedding_torus {X : Type*} [TopologicalSpace X] [T2Space X]
    [WeaklyLocallyCompactSpace X] {f : Hyperbolic.UpperHalfSpace → X} {c : ℝ} (hc : 0 < c)
    {w₁ w₂ : ℂ} (hw : LinearIndependent ℝ ![w₁, w₂]) (hf : ContinuousOn f {p | c ≤ p.t})
    (hfib : ∀ p q : Hyperbolic.UpperHalfSpace, c ≤ p.t → c ≤ q.t →
      (f p = f q ↔ ∃ m n : ℤ, q = shift (m * w₁ + n * w₂) p))
    (hK : ∀ K : Set X, IsCompact K → ∃ T, ∀ p : Hyperbolic.UpperHalfSpace,
      c ≤ p.t → f p ∈ K → p.t ≤ T) :
    ∃ G : (UnitAddCircle × UnitAddCircle) × ℝ≥0 → X, IsClosedEmbedding G ∧
      range G = f '' {p | c ≤ p.t} ∧ ∀ (x y : ℝ) (s : ℝ≥0), G ((x, y), s) =
        f (mk (x * w₁ + y * w₂) (c + s) (add_pos_of_pos_of_nonneg hc s.2)) := by
  obtain ⟨F, hFc, hF⟩ : ∃ F : (ℝ × ℝ) × ℝ≥0 → X, Continuous F ∧ ∀ b, F b =
      f (mk (b.1.1 * w₁ + b.1.2 * w₂) (c + b.2) (add_pos_of_pos_of_nonneg hc b.2.2)) :=
    ⟨_, hf.comp_continuous (Continuous.subtype_mk (by fun_prop) _) fun b =>
      le_add_of_nonneg_right b.2.2, fun b => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : (ℝ × ℝ) × ℝ≥0 → (UnitAddCircle × UnitAddCircle) × ℝ≥0,
    q = Prod.map (Prod.map QuotientAddGroup.mk QuotientAddGroup.mk) id := ⟨_, rfl⟩
  have hqo : IsOpenQuotientMap q := by
    rw [hq]
    exact (QuotientAddGroup.isOpenQuotientMap_mk.prodMap
      QuotientAddGroup.isOpenQuotientMap_mk).prodMap IsOpenQuotientMap.id
  have hFq : ∀ a b, F a = F b ↔ q a = q b := fun a b => by
    have h1 := hfib (mk (a.1.1 * w₁ + a.1.2 * w₂) (c + a.2) (add_pos_of_pos_of_nonneg hc a.2.2))
      (mk (b.1.1 * w₁ + b.1.2 * w₂) (c + b.2) (add_pos_of_pos_of_nonneg hc b.2.2))
      (le_add_of_nonneg_right a.2.2) (le_add_of_nonneg_right b.2.2)
    have h3 : q a = q b ↔ ((a.1.1 : UnitAddCircle) = b.1.1 ∧ (a.1.2 : UnitAddCircle) = b.1.2) ∧
        a.2 = b.2 := by
      rw [hq, Prod.ext_iff, Prod.ext_iff]
      rfl
    rw [hF, hF, h1, h3, coe_unitAddCircle_eq_iff, coe_unitAddCircle_eq_iff]
    constructor
    · rintro ⟨m, n, hmn⟩
      have hz : (b.1.1 * w₁ + b.1.2 * w₂ : ℂ) = a.1.1 * w₁ + a.1.2 * w₂ + (m * w₁ + n * w₂) :=
        congrArg Hyperbolic.UpperHalfSpace.z hmn
      have ht : c + (b.2 : ℝ) = c + a.2 := congrArg Hyperbolic.UpperHalfSpace.t hmn
      have h4 := LinearIndependent.pair_iff.1 hw (b.1.1 - a.1.1 - m) (b.1.2 - a.1.2 - n) (by
        simp only [Complex.real_smul]
        push_cast
        linear_combination hz)
      exact ⟨⟨⟨m, by linarith [h4.1]⟩, n, by linarith [h4.2]⟩,
        NNReal.coe_injective (add_left_cancel ht).symm⟩
    · rintro ⟨⟨⟨m, hm⟩, n, hn⟩, ht⟩
      refine ⟨m, n, Hyperbolic.UpperHalfSpace.ext ?_ ?_⟩
      · show (b.1.1 * w₁ + b.1.2 * w₂ : ℂ) = a.1.1 * w₁ + a.1.2 * w₂ + (m * w₁ + n * w₂)
        rw [hm, hn]
        push_cast
        ring
      · exact congrArg (fun s : ℝ≥0 => c + (s : ℝ)) ht.symm
  obtain ⟨G, hG⟩ : ∃ G : C((UnitAddCircle × UnitAddCircle) × ℝ≥0, X), ∀ b, G (q b) = F b := by
    have hqm : IsQuotientMap (⟨q, hqo.continuous⟩ : C(_, _)) := hqo.isQuotientMap
    have hfac : Function.FactorsThrough F q := fun a b hab => (hFq a b).2 hab
    exact ⟨hqm.lift ⟨F, hFc⟩ hfac, fun b =>
      congrArg (fun f : C((ℝ × ℝ) × ℝ≥0, X) => f b) (hqm.lift_comp ⟨F, hFc⟩ hfac)⟩
  refine ⟨G, ?_, Subset.antisymm (range_subset_iff.2 fun x => ?_)
    (image_subset_iff.2 fun p hp => ?_), fun x y s => ?_⟩
  · refine IsClosedEmbedding.of_continuous_injective_isClosedMap G.continuous (fun x y hxy => ?_)
      (isProperMap_iff_isCompact_preimage.2 ⟨G.continuous, fun K hK' => ?_⟩).isClosedMap
    · obtain ⟨a, rfl⟩ := hqo.surjective x
      obtain ⟨b, rfl⟩ := hqo.surjective y
      rw [hG, hG] at hxy
      exact (hFq a b).1 hxy
    · obtain ⟨T, hT⟩ := hK K hK'
      refine (isCompact_univ.prod (isCompact_Icc (a := 0)
        (b := (T - c).toNNReal))).of_isClosed_subset (hK'.isClosed.preimage G.continuous)
          fun x hx => ⟨mem_univ _, zero_le, ?_⟩
      obtain ⟨b, rfl⟩ := hqo.surjective x
      rw [mem_preimage, hG, hF] at hx
      have hb : c + (b.2 : ℝ) ≤ T := hT _ (le_add_of_nonneg_right b.2.2) hx
      rw [hq]
      exact NNReal.coe_le_coe.1 ((le_sub_iff_add_le'.2 hb).trans (Real.le_coe_toNNReal _))
  · obtain ⟨b, rfl⟩ := hqo.surjective x
    rw [hG, hF]
    exact mem_image_of_mem f (le_add_of_nonneg_right b.2.2)
  · obtain ⟨x, y, hxy⟩ : ∃ x y : ℝ, p.z = x * w₁ + y * w₂ := by
      have hz := (basisOfLinearIndependentOfCardEqFinrank hw (by simp)).sum_repr p.z
      rw [Fin.sum_univ_two, coe_basisOfLinearIndependentOfCardEqFinrank] at hz
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul] at hz
      exact ⟨_, _, hz.symm⟩
    refine ⟨q ((x, y), (p.t - c).toNNReal), ?_⟩
    rw [hG, hF]
    refine congrArg f (Hyperbolic.UpperHalfSpace.ext hxy.symm ?_)
    show c + ((p.t - c).toNNReal : ℝ) = p.t
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hp), add_sub_cancel]
  · rw [← hF ((x, y), s), ← hG, hq]
    rfl

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {m l : S.Γ}
  {P : DevelopingPair S.homeomorph}

/-- A section over a horoball is an open map. -/
theorem IsCuspSection.isOpen_image {g k : SL(2, ℂ)} {T : ℝ}
    {ψ : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace} (h : IsCuspSection P g k T ψ)
    {U : Set Hyperbolic.UpperHalfSpace} (hU : IsOpen U) (hUk : U ⊆ horoball k) :
    IsOpen (ψ '' U) := by
  have e : ψ '' U = {p | T < (g⁻¹ • p).t} ∩ P.dev ⁻¹' U := by
    refine Subset.antisymm (image_subset_iff.2 fun q hq => ⟨h.lt_t q (hUk hq), ?_⟩)
      fun p hp => ⟨_, hp.2, h.apply_dev p hp.1 (hUk hp.2)⟩
    rwa [mem_preimage, h.dev_apply q (hUk hq)]
  rw [e]
  exact (isOpen_lt continuous_const
    ((continuous_snd.comp continuous_coords).comp (moebius g⁻¹).continuous)).inter
      (hU.preimage P.continuous_dev)

/-- **An end that develops to a horoball is a cusp.** If the developing map of a hyperbolic
structure sends a neighbourhood of an end bijectively onto a horoball, then this end has a closed
neighbourhood, the image of an invariant set between two horoballs, which is for this structure the
quotient of a closed horoball by a group of translations of rank two. -/
theorem exists_isCusp_of_isCuspEnd (hS : S.IsCuspGenerators m l) (h : P.IsCuspEnd m l) :
    ∃ (g₁ g₂ : SL(2, ℂ)) (N : Set Hyperbolic.UpperHalfSpace), horoball g₂ ⊆ N ∧ N ⊆ horoball g₁ ∧
      (m : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) '' N = N ∧
      (l : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) '' N = N ∧
      P.toHyperbolicStructure.IsCusp (S.proj '' N) := by
  have := P.t2Space
  have := S.weaklyLocallyCompactSpace
  obtain ⟨g, a, b, hab, hm, hl, hstab⟩ := hS
  obtain ⟨k, ψ, T, hT, hT1, hkm, hkl, hψ⟩ := exists_isCuspSection hab hm hl h 1
  obtain ⟨w₁, w₂, hw, hw₁, hw₂⟩ := hψ.exists_shift hab hm hl hkm hkl
  have hk : ∀ p : Hyperbolic.UpperHalfSpace, 2 ≤ p.t → k • p ∈ horoball k := fun p hp =>
    mem_image_of_mem _ (one_lt_two.trans_le hp)
  have hhol : ∀ (i j : ℤ) (p : Hyperbolic.UpperHalfSpace),
      P.hol (m ^ i * l ^ j) (k • p) = k • shift (i * w₁ + j * w₂) p := fun i j p => by
    rw [map_mul, map_zpow, map_zpow]
    exact zpow_mul_zpow_apply_smul hw₁ hw₂ i j p
  have hψs : ∀ (i j : ℤ) (p : Hyperbolic.UpperHalfSpace), 2 ≤ p.t →
      ψ (k • shift (i * w₁ + j * w₂) p) = (m ^ i * l ^ j) • ψ (k • p) := fun i j p hp => by
    rw [← hhol]
    exact hψ.apply_hol (IsCuspSection.zpow_mul_zpow_smul_t hm hl i j) (hk p hp)
      (hhol i j p ▸ hk (shift _ p) hp)
  have hgk : ∀ p : Hyperbolic.UpperHalfSpace, 2 ≤ p.t → ψ (k • p) ∈ horoball g := fun p hp =>
    mem_smul_set_iff_inv_smul_mem.2 (hT1.trans_lt (hψ.lt_t _ (hk p hp)))
  have hψc : ContinuousOn (fun p => ψ (k • p)) {p | 2 ≤ p.t} :=
    hψ.continuousOn.comp (moebius k).continuous.continuousOn fun p hp => hk p hp
  -- two points of the closed horoball have the same image if they differ by a translation
  have hfib : ∀ p q : Hyperbolic.UpperHalfSpace, 2 ≤ p.t → 2 ≤ q.t →
      (S.proj (ψ (k • p)) = S.proj (ψ (k • q)) ↔ ∃ i j : ℤ, q = shift (i * w₁ + j * w₂) p) :=
    fun p q hp hq => by
      constructor
      · intro hpq
        obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 hpq
        obtain ⟨i, j, hij⟩ := (mem_closure_pair_iff_of_translation hm hl).1
          (hstab γ hγ ⟨_, mem_image_of_mem γ (hgk p hp), hγp ▸ hgk q hq⟩)
        have h1 : ψ (k • q) = (m ^ i * l ^ j) • ψ (k • p) := by
          obtain ⟨r, hr⟩ : ∃ r, g • r = ψ (k • p) := ⟨_, smul_inv_smul g _⟩
          rw [← hγp, ← hr, hij]
          exact (zpow_mul_zpow_apply_smul hm hl i j r).symm
        rw [← hψs i j p hp] at h1
        have h2 := congrArg P.dev h1
        rw [hψ.dev_apply _ (hk q hq), hψ.dev_apply _ (hk (shift _ p) hp)] at h2
        exact ⟨i, j, smul_left_cancel k h2⟩
      · rintro ⟨i, j, rfl⟩
        rw [hψs i j p hp]
        exact (S.proj_apply_of_mem (m ^ i * l ^ j : S.Γ).2 _).symm
  -- only points below some height are mapped to a compact set
  have hK : ∀ K : Set X, IsCompact K → ∃ T', ∀ p : Hyperbolic.UpperHalfSpace,
      2 ≤ p.t → S.proj (ψ (k • p)) ∈ K → p.t ≤ T' := fun K hK => by
    obtain ⟨K', hK', hKK'⟩ := S.exists_isCompact_subset_proj_image hK
    obtain ⟨T', -, hT'⟩ := S.exists_forall_lt_t_apply_notMem (hab.ne_zero 0) hm hK'
    have hkc : Continuous fun q : Hyperbolic.UpperHalfSpace => (k⁻¹ • q).t :=
      (continuous_snd.comp continuous_coords).comp (moebius k⁻¹).continuous
    obtain ⟨M, hM⟩ := exists_forall_le_of_invariant (hkc.comp P.continuous_dev) hab hm hl
      (fun p => (congrArg (fun q => (k⁻¹ • q).t) (P.dev_apply m p)).trans
        (inv_smul_apply_t_of_image_horoball hkm _))
      (fun p => (congrArg (fun q => (k⁻¹ • q).t) (P.dev_apply l p)).trans
        (inv_smul_apply_t_of_image_horoball hkl _)) hT T'
    refine ⟨M, fun p hp hpK => ?_⟩
    obtain ⟨q, hq, hqp⟩ := hKK' hpK
    obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 hqp.symm
    have h1 := hM (ψ (k • p)) ⟨(hψ.lt_t _ (hk p hp)).le, not_lt.1 fun h2 =>
      hT' _ h2 γ hγ (by rwa [smul_inv_smul, hγp])⟩
    rwa [Function.comp_apply, hψ.dev_apply _ (hk p hp), inv_smul_smul] at h1
  obtain ⟨G, hG, hGr, hGf⟩ := exists_isClosedEmbedding_torus (f := fun p => S.proj (ψ (k • p)))
    two_pos hw (S.proj_continuous.comp_continuousOn hψc) hfib hK
  obtain ⟨T', hT', hhigh⟩ := hψ.exists_forall_lt_inv_smul_dev_t hab hm hl hT hkm hkl 2
  have himage : ∀ i j : ℤ, (m ^ i * l ^ j : S.Γ).1 '' ((fun p => ψ (k • p)) '' {p | 2 ≤ p.t}) =
      (fun p => ψ (k • p)) '' {p | 2 ≤ p.t} := fun i j => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨shift (i * w₁ + j * w₂) p, hp, hψs i j p hp⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, ⟨shift (-(i * w₁ + j * w₂)) p, hp, rfl⟩,
        (hψs i j (shift (-(i * w₁ + j * w₂)) p) hp).symm.trans (congrArg (fun p => ψ (k • p))
          (Hyperbolic.UpperHalfSpace.ext (neg_add_cancel_right p.z _) rfl))⟩
  have hproj : S.proj '' ((fun p => ψ (k • p)) '' {p | 2 ≤ p.t}) = range G := by
    rw [hGr, image_image]
  refine ⟨g, g * dilationMatrix T' (hT.trans_le hT'), (fun p => ψ (k • p)) '' {p | 2 ≤ p.t}, ?_, ?_,
    by simpa using himage 1 0, by simpa using himage 0 1, ?_⟩
  · rw [horoball_mul_dilationMatrix]
    rintro _ ⟨p, hp, rfl⟩
    have h1 := hhigh (g • p) (by rwa [inv_smul_smul])
    refine ⟨k⁻¹ • P.dev (g • p), h1.le, ?_⟩
    show ψ (k • k⁻¹ • P.dev (g • p)) = g • p
    rw [smul_inv_smul]
    exact hψ.apply_dev _ (by rw [inv_smul_smul]; exact hT'.trans_lt hp)
      (mem_smul_set_iff_inv_smul_mem.2 (one_lt_two.trans h1))
  · exact image_subset_iff.2 hgk
  · obtain ⟨e, he⟩ : ∃ e : (UnitAddCircle × UnitAddCircle) × ℝ≥0 ≃ₜ range G, ∀ u, (e u : X) = G u :=
      ⟨hG.isEmbedding.toHomeomorph, fun _ => rfl⟩
    rw [hproj]
    refine ⟨hG.isClosed_range, ?_, e, 2, two_pos, w₁, w₂, hw, ?_⟩
    · refine ((isCompact_univ.prod (isCompact_singleton (x := 0))).image
        hG.continuous).of_isClosed_subset isClosed_frontier fun x hx => ?_
      obtain ⟨b, rfl⟩ := hG.isClosed_range.frontier_subset hx
      refine mem_image_of_mem G ⟨mem_univ _, ?_⟩
      by_contra hb
      -- the image of the open horoball is open
      have hO : IsOpen (S.proj '' ((fun p => ψ (k • p)) '' {p | 2 < p.t})) := by
        have h1 : IsOpen {p : Hyperbolic.UpperHalfSpace | 2 < p.t} :=
          isOpen_lt continuous_const (continuous_snd.comp continuous_coords)
        rw [← image_image ψ fun p => k • p]
        exact S.proj_isOpenMap _ (hψ.isOpen_image ((moebius k).toHomeomorph.isOpenMap _ h1)
          (image_subset_iff.2 fun p hp => hk p (le_of_lt hp)))
      refine hx.2 (interior_maximal ?_ hO ?_)
      · rw [← hproj]
        exact image_mono (image_mono fun p (hp : 2 < p.t) => hp.le)
      · obtain ⟨⟨x, y⟩, s⟩ := b
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
        rw [hGf]
        refine mem_image_of_mem _ (mem_image_of_mem _ ?_)
        exact lt_add_of_pos_right 2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hb))
    · intro x y s
      have hpt : Continuous fun b : ℝ × ℝ × ℝ≥0 => ψ (k • mk (b.1 * w₁ + b.2.1 * w₂) (2 + b.2.2)
          (add_pos_of_pos_of_nonneg two_pos b.2.2.2)) :=
        hψc.comp_continuous (Continuous.subtype_mk (by fun_prop) _) fun b =>
          le_add_of_nonneg_right b.2.2.2
      obtain ⟨φ, hφ, hφx⟩ := P.exists_mem_atlas (G ((x, y), s))
      rw [hGf] at hφx
      obtain ⟨f, hf⟩ := P.dev_eventuallyEq φ hφ _ hφx
      refine ⟨φ, hφ, f⁻¹ * moebius k, ?_⟩
      have h1 := (hpt.continuousAt (x := (x, y, s))).eventually hf
      have h2 := ((S.proj_continuous.comp hpt).continuousAt (x := (x, y, s))).eventually
        (φ.open_source.mem_nhds hφx)
      filter_upwards [h1, h2] with b hb1 hb2
      have hb3 : 2 ≤ (mk (b.1 * w₁ + b.2.1 * w₂) (2 + b.2.2)
        (add_pos_of_pos_of_nonneg two_pos b.2.2.2)).t := le_add_of_nonneg_right b.2.2.2
      rw [hψ.dev_apply _ (hk _ hb3)] at hb1
      rw [he, hGf]
      exact ⟨hb2, (f.symm_apply_eq.2 hb1).symm⟩

end ComparisonTheorems.CompleteEnd
