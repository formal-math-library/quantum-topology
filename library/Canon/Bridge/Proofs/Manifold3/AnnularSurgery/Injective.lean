/-
Annular surgery of an injective surface gives an injective surface.
-/
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.Basic
import Canon.Manifold3.Incompressible
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Annular surgery and fundamental groups

Surgery along an annulus whose core is injective keeps a connected injective surface injective,
and every component of the result contains the rim of one of the new annuli.

## Main results

* `Manifold3.AnnularSlab.isPi1Injective_diff_band`
* `Manifold3.AnnularSlab.isPi1Injective_surgered`
* `Manifold3.AnnularSlab.exists_rim_subset_component`
-/

noncomputable section

open Set Function Topology unitInterval
open scoped ContinuousMap Manifold

namespace Manifold3

variable {M : Type} [TopologicalSpace M]

namespace AnnularSlab

variable {S : Set M} (A : AnnularSlab S)

/-- The curve along which the slab meets the surface. -/
def core : C(Circle, M) :=
  ⟨fun u => A.map (u, 1, ⟨0, by norm_num⟩), A.isEmbedding.continuous.comp (by fun_prop)⟩

/-- A band lies in the surface. -/
theorem band_subset (w : ℝ) : A.band w ⊆ S := by
  rintro _ ⟨p, hp, rfl⟩
  exact (A.mem_iff p).2 hp.1

/-- A point of a slab at the level of the surface lies in the band of its width. -/
theorem map_mem_band_iff {w : ℝ} (u : Circle) (v : Ioo (-1 : ℝ) 1) :
    A.map (u, 1, v) ∈ A.band w ↔ |(v : ℝ)| < w :=
  ⟨fun ⟨_, hp, h⟩ => by
    obtain rfl := A.isEmbedding.injective h
    exact hp.2, fun h => ⟨_, ⟨rfl, h⟩, rfl⟩⟩

/-- Continuous coordinates of a map into a band. -/
theorem exists_coord {X : Type*} [TopologicalSpace X] {w : ℝ} (f : C(X, M))
    (hf : ∀ x, f x ∈ A.band w) : ∃ p : C(X, Circle × Ioo (-1 : ℝ) 1),
      ∀ x, A.map ((p x).1, 1, (p x).2) = f x ∧ |((p x).2 : ℝ)| < w := by
  choose q hq hqf using hf
  have hc : Continuous q := A.isEmbedding.continuous_iff.2
    (f.continuous.congr fun x => (hqf x).symm)
  refine ⟨⟨fun x => ((q x).1, (q x).2.2), by fun_prop⟩, fun x => ⟨?_, (hq x).2⟩⟩
  have h : ((q x).1, (1 : I), (q x).2.2) = q x := Prod.ext rfl (Prod.ext (hq x).1.symm rfl)
  exact (congrArg A.map h).trans (hqf x)

/-- The closed narrow band. -/
private def closedBand : Set M :=
  A.map '' {p | p.2.1 = 1 ∧ |(p.2.2 : ℝ)| ≤ 3 / 8}

private theorem isCompact_closedBand : IsCompact A.closedBand := by
  refine IsCompact.image ?_ A.isEmbedding.continuous
  let g : Circle × Icc (-(3 / 8) : ℝ) (3 / 8) → Circle × I × Ioo (-1 : ℝ) 1 := fun z =>
    (z.1, 1, ⟨z.2, by constructor <;> linarith [z.2.2.1, z.2.2.2]⟩)
  convert isCompact_range (f := g) (by fun_prop) using 1
  ext ⟨u, r, v⟩
  constructor
  · rintro ⟨hr, hv⟩
    exact ⟨(u, ⟨v, abs_le.1 hv⟩), Prod.ext rfl (Prod.ext hr.symm rfl)⟩
  · rintro ⟨z, hz⟩
    rw [← hz]
    exact ⟨rfl, abs_le.2 z.2.2⟩

/-- The narrow band is pushed off to its edges. -/
private def out (τ : I) (v : Ioo (-1 : ℝ) 1) : Ioo (-1 : ℝ) 1 :=
  ⟨(1 - (τ : ℝ)) * v + τ * if 0 < (v : ℝ) then max (v : ℝ) (3 / 8) else min (v : ℝ) (-(3 / 8)), by
    refine convex_Ioo (-1 : ℝ) 1 v.2 ?_ (sub_nonneg.2 τ.2.2) τ.2.1 (sub_add_cancel 1 _)
    split_ifs <;> constructor <;> first
      | exact lt_min v.2.1 (by norm_num)
      | exact max_lt v.2.2 (by norm_num)
      | exact lt_max_of_lt_left v.2.1
      | exact min_lt_of_left_lt v.2.2⟩

private theorem abs_out_one (v : Ioo (-1 : ℝ) 1) : 3 / 8 ≤ |(out 1 v : ℝ)| := by
  simp only [out, Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
  split_ifs
  · exact (le_max_right _ _).trans (le_abs_self _)
  · exact (le_neg.1 (min_le_right _ _)).trans (neg_le_abs _)

private theorem out_eq (τ : I) {v : Ioo (-1 : ℝ) 1} (h : 3 / 8 ≤ |(v : ℝ)|) : out τ v = v := by
  refine Subtype.ext ?_
  simp only [out]
  split_ifs with h0
  · rw [max_eq_left (abs_of_pos h0 ▸ h)]; ring
  · rw [min_eq_left (by rw [abs_of_nonpos (not_lt.1 h0)] at h; linarith)]; ring

private theorem out_zero (v : Ioo (-1 : ℝ) 1) : out 0 v = v := Subtype.ext (by simp [out])

private theorem out_ne_zero (τ : I) {v : Ioo (-1 : ℝ) 1} (h : (v : ℝ) ≠ 0) :
    (out τ v : ℝ) ≠ 0 := by
  simp only [out]
  split_ifs with h0
  · exact (convex_Ioi (0 : ℝ) h0 (lt_max_of_lt_left h0 : (0 : ℝ) < max (v : ℝ) (3 / 8))
      (sub_nonneg.2 τ.2.2) τ.2.1 (sub_add_cancel 1 _) :).ne'
  · exact (convex_Iio (0 : ℝ) (lt_of_le_of_ne (not_lt.1 h0) h : (v : ℝ) < 0)
      (lt_of_le_of_lt (min_le_right _ _) (by norm_num) : min (v : ℝ) (-(3 / 8)) < 0)
      (sub_nonneg.2 τ.2.2) τ.2.1 (sub_add_cancel 1 _) :).ne

private theorem continuousOn_out :
    ContinuousOn (fun z : I × Ioo (-1 : ℝ) 1 => out z.1 z.2) {z | (z.2 : ℝ) ≠ 0} := by
  refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
  intro z (hz : (z.2 : ℝ) ≠ 0)
  refine ContinuousAt.continuousWithinAt ?_
  rcases hz.lt_or_gt with h | h
  · refine (show Continuous fun z : I × Ioo (-1 : ℝ) 1 =>
      (1 - (z.1 : ℝ)) * z.2 + z.1 * min (z.2 : ℝ) (-(3 / 8)) by fun_prop).continuousAt.congr ?_
    filter_upwards [(isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd)).mem_nhds h]
      with w hw
    simp [out, not_lt.2 (le_of_lt (show (w.2 : ℝ) < 0 from hw))]
  · refine (show Continuous fun z : I × Ioo (-1 : ℝ) 1 =>
      (1 - (z.1 : ℝ)) * z.2 + z.1 * max (z.2 : ℝ) (3 / 8) by fun_prop).continuousAt.congr ?_
    filter_upwards [(isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_snd)).mem_nhds h]
      with w hw
    simp [out, show (0 : ℝ) < w.2 from hw]

/-- A nonzero height is that of no point of the core. -/
theorem map_mem_range_core_iff (u : Circle) (v : Ioo (-1 : ℝ) 1) :
    A.map (u, 1, v) ∈ range A.core ↔ (v : ℝ) = 0 :=
  ⟨fun ⟨_, h⟩ => (congrArg (fun q => (q.2.2 : ℝ)) (A.isEmbedding.injective h)).symm,
    fun h => ⟨u, congrArg A.map (Prod.ext rfl (Prod.ext rfl (Subtype.ext h.symm)))⟩⟩

/-- The surface less its core deforms to the surface less a narrow band. -/
theorem exists_homotopyEquiv_compl_core [T2Space M] :
    ∃ e : ↥(S \ A.band (3 / 8)) ≃ₕ ↥((Subtype.val ⁻¹' range A.core : Set S)ᶜ),
      ∀ x, ((e x : S) : M) = x := by
  classical
  let K : Set S := Subtype.val ⁻¹' range A.core
  let P : Set M := S \ A.band (3 / 8)
  have hnotK : ∀ x : P, (⟨x, x.2.1⟩ : S) ∈ Kᶜ := fun x ⟨u, hu⟩ => x.2.2
    (show (x : M) ∈ _ from hu ▸ (A.map_mem_band_iff u _).2 (by norm_num))
  let ι : C(P, (Kᶜ : Set S)) := ⟨fun x => ⟨⟨x, x.2.1⟩, hnotK x⟩, by fun_prop⟩
  let ρ : I × (Kᶜ : Set S) → M := fun z =>
    if h : ((z.2 : S) : M) ∈ A.band 1 then A.map (h.choose.1, 1, out z.1 h.choose.2.2)
    else (z.2 : S)
  have hρband : ∀ (τ : I) (x : (Kᶜ : Set S)) (u : Circle) (v : Ioo (-1 : ℝ) 1),
      A.map (u, 1, v) = (x : S) → ρ (τ, x) = A.map (u, 1, out τ v) := fun τ x u v h => by
    have hx : ((x : S) : M) ∈ A.band 1 := h ▸ (A.map_mem_band_iff u v).2 (abs_lt.2 v.2)
    simp only [ρ, dif_pos hx]
    rw [A.isEmbedding.injective (hx.choose_spec.2.trans h.symm)]
  have hcases : ∀ x : (Kᶜ : Set S), (∃ u v, A.map (u, 1, v) = (x : S) ∧ (v : ℝ) ≠ 0) ∨
      ((x : S) : M) ∉ A.band 1 := fun x => by
    by_cases h : ((x : S) : M) ∈ A.band 1
    · obtain ⟨⟨u, r, v⟩, ⟨hr, -⟩, he⟩ := h
      obtain rfl : r = 1 := hr
      exact .inl ⟨u, v, he, fun h0 => x.2 (show ((x : S) : M) ∈ range A.core from
        he ▸ (A.map_mem_range_core_iff u v).2 h0)⟩
    · exact .inr h
  have hρid : ∀ τ, ∀ x : (Kᶜ : Set S), ((x : S) : M) ∈ P → ρ (τ, x) = (x : S) := fun τ x hx => by
    rcases hcases x with ⟨u, v, he, -⟩ | h
    · rw [hρband τ x u v he, out_eq τ (not_lt.1 fun h' =>
        hx.2 (he ▸ (A.map_mem_band_iff u v).2 h')), he]
    · exact dif_neg h
  have hρS : ∀ τ x, ρ (τ, x) ∈ S ∧ ρ (τ, x) ∉ range A.core := fun τ x => by
    rcases hcases x with ⟨u, v, he, hv⟩ | h
    · rw [hρband τ x u v he]
      exact ⟨(A.mem_iff _).2 rfl, mt (A.map_mem_range_core_iff _ _).1 (out_ne_zero τ hv)⟩
    · simp only [ρ, dif_neg h]
      exact ⟨x.1.2, x.2⟩
  have hρP : ∀ x, ρ (1, x) ∈ P := fun x => by
    rcases hcases x with ⟨u, v, he, -⟩ | h
    · rw [hρband 1 x u v he]
      exact ⟨(A.mem_iff _).2 rfl,
        fun h' => ((A.map_mem_band_iff _ _).1 h').not_ge (abs_out_one v)⟩
    · simp only [ρ, dif_neg h]
      exact ⟨x.1.2, fun ⟨q, hq, hqx⟩ => h ⟨q, ⟨hq.1, hq.2.trans (by norm_num)⟩, hqx⟩⟩
  have hρ : Continuous ρ := by
    let U : Set (I × (Kᶜ : Set S)) := {z | ((z.2 : S) : M) ∈ A.band 1}
    let V : Set (I × (Kᶜ : Set S)) := {z | ((z.2 : S) : M) ∉ A.closedBand}
    have hU : IsOpen U :=
      (A.isOpen_band 1).preimage (continuous_subtype_val.comp continuous_snd)
    have hV : IsOpen V :=
      A.isCompact_closedBand.isClosed.isOpen_compl.preimage (by fun_prop)
    refine continuousOn_univ.1 ((eq_univ_of_forall fun x : I × (Kᶜ : Set S) =>
      (em (x ∈ U)).elim .inl fun h => .inr fun ⟨q, hq, hqx⟩ =>
        h ⟨q, ⟨hq.1, hq.2.trans_lt (by norm_num)⟩, hqx⟩ : U ∪ V = univ) ▸
      ContinuousOn.union_of_isOpen ?_ ?_ hU hV)
    · obtain ⟨q, hq⟩ := A.exists_coord (X := U) (w := 1)
        ⟨fun x => (((x.1.2 : (Kᶜ : Set S)) : S) : M), by fun_prop⟩ fun x => x.2
      refine continuousOn_iff_continuous_domRestrict.2 (Continuous.congr ?_ fun x =>
        (hρband x.1.1 x.1.2 _ _ (hq x).1).symm)
      refine A.isEmbedding.continuous.comp ((by fun_prop : Continuous fun x => (q x).1).prodMk
        (continuous_const.prodMk (continuousOn_out.comp_continuous
          (f := fun x : U => (x.1.1, (q x).2)) (by fun_prop) fun x => ?_)))
      intro h0
      obtain ⟨u, hu⟩ := (A.map_mem_range_core_iff _ _).2 h0
      exact x.1.2.2 ⟨u, hu.trans (hq x).1⟩
    · exact (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd)).continuousOn.congr fun z hz =>
          hρid z.1 z.2 ⟨z.2.1.2, fun ⟨q, hq, hqx⟩ => hz ⟨q, ⟨hq.1, hq.2.le⟩, hqx⟩⟩
  let r : C((Kᶜ : Set S), P) := ⟨fun y => ⟨ρ (1, y), hρP y⟩, by fun_prop⟩
  let H : C(I × (Kᶜ : Set S), (Kᶜ : Set S)) :=
    ⟨fun z => ⟨⟨ρ z, (hρS z.1 z.2).1⟩, (hρS z.1 z.2).2⟩, (hρ.subtype_mk _).subtype_mk _⟩
  refine ⟨⟨ι, r, ?_, ContinuousMap.Homotopic.symm ⟨⟨H, fun y => ?_, fun y => rfl⟩⟩⟩, fun x => rfl⟩
  · rw [show r.comp ι = ContinuousMap.id P from
      ContinuousMap.ext fun y => Subtype.ext (hρid 1 (ι y) y.2)]
  · rcases hcases y with ⟨u, v, he, -⟩ | h
    · exact Subtype.ext (Subtype.ext ((hρband 0 y u v he).trans (by rw [out_zero, he]; rfl)))
    · exact Subtype.ext (Subtype.ext (dif_neg h))

/-- The surface less a narrow band is injective when the surface and the core are. -/
theorem isPi1Injective_diff_band [T2Space M] (hinj : IsPi1Injective S)
    (hS2 : Canon.IsTopologicalManifoldWithBoundary 2 S)
    (hcore : ∀ u, Injective (FundamentalGroup.map A.core u)) :
    IsPi1Injective (S \ A.band (3 / 8)) := by
  classical
  let _ : ChartedSpace (EuclideanHalfSpace 2) S :=
    { atlas := range fun x => (hS2.exists_chart x).choose
      chartAt := fun x => (hS2.exists_chart x).choose
      mem_chart_source := fun x => (hS2.exists_chart x).choose_spec
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  let K : Set S := {x | (x : M) ∈ range A.core}
  let B : Set S := Subtype.val ⁻¹' A.band 1
  have hB : IsOpen B := A.isOpen_band 1
  have hK : IsClosed K := (isCompact_range A.core.continuous).isClosed.preimage (by fun_prop)
  have hKB : K ⊆ B := by
    rintro x ⟨u, hu⟩
    show (x : M) ∈ A.band 1
    exact hu ▸ (A.map_mem_band_iff u _).2 (by norm_num)
  have hne : ∀ {x : S} {u : Circle} {v : Ioo (-1 : ℝ) 1}, A.map (u, 1, v) = x → x ∉ K →
      (v : ℝ) ≠ 0 := fun {x u v} h hx h0 => by
    obtain rfl : v = ⟨0, by norm_num⟩ := Subtype.ext h0
    exact hx ⟨u, h⟩
  -- the overlap is injective in the ambient space
  obtain ⟨p, hp⟩ := A.exists_coord (X := ↥(Kᶜ ∩ B)) (w := 1)
    ⟨fun x => ((x : S) : M), by fun_prop⟩ fun x => x.2.2
  have hpv : ∀ x, ((p x).2 : ℝ) ≠ 0 := fun x => hne (hp x).1 x.2.1
  let c : C(↥(Kᶜ ∩ B), Circle) := ⟨fun x => (p x).1, by fun_prop⟩
  have hover : ∀ e : ↥(Kᶜ ∩ B), Injective (FundamentalGroup.map
      (⟨fun x => ((x : S) : M), by fun_prop⟩ : C(↥(Kᶜ ∩ B), M)) e) := fun e => by
    have hc : Injective (FundamentalGroup.map c e) := by
      rw [Canon.fundamentalGroup_map_injective_iff]
      intro q hq
      induction q using Path.Homotopic.Quotient.ind with | mk γ => ?_
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.eq] at hq
      rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq]
      obtain ⟨F⟩ := hq
      have hsign : ∀ t, 0 < ((p (γ t)).2 : ℝ) * (p e).2 := fun t => by
        by_contra! h
        have hg : Continuous fun t => ((p (γ t)).2 : ℝ) * (p e).2 := by fun_prop
        obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hg ⟨h, by
          rw [γ.source]; exact mul_self_nonneg _⟩
        exact mul_ne_zero (hpv _) (hpv e) hs
      let v : I × I → ℝ := fun z => (1 - (z.1 : ℝ)) * (p (γ z.2)).2 + z.1 * (p e).2
      have hv : ∀ z, v z ∈ Ioo (-1 : ℝ) 1 := fun z =>
        convex_Ioo (-1 : ℝ) 1 (p (γ z.2)).2.2 (p e).2.2 (sub_nonneg.2 z.1.2.2) z.1.2.1
          (sub_add_cancel 1 _)
      have hv0 : ∀ z, v z ≠ 0 := fun z h0 => by
        have h1 := hsign z.2
        have h2 : (0 : ℝ) < (p e).2 * (p e).2 := mul_self_pos.2 (hpv e)
        have h3 : v z * (p e).2 = 0 := by rw [h0, zero_mul]
        simp only [v] at h3
        have h4 := convex_Ioi (0 : ℝ) (mem_Ioi.2 h1) (mem_Ioi.2 h2) (sub_nonneg.2 z.1.2.2) z.1.2.1
          (sub_add_cancel 1 _)
        simp only [mem_Ioi, smul_eq_mul] at h4
        linarith
      let G : I × I → M := fun z => A.map (F z, 1, ⟨v z, hv z⟩)
      have hG : ∀ z, G z ∈ S := fun z => (A.mem_iff _).2 rfl
      have hGc : Continuous G := A.isEmbedding.continuous.comp (by fun_prop)
      have hGmem : ∀ z, (⟨G z, hG z⟩ : S) ∈ Kᶜ ∩ B := fun z =>
        ⟨fun ⟨u, hu⟩ => hv0 z (congrArg (fun q => (q.2.2 : ℝ))
          (A.isEmbedding.injective hu)).symm, (A.map_mem_band_iff _ _).2 (abs_lt.2 (hv z))⟩
      exact ⟨{ toFun := fun z => ⟨⟨G z, hG z⟩, hGmem z⟩
               continuous_toFun := (hGc.subtype_mk _).subtype_mk _
               map_zero_left := fun t => Subtype.ext (Subtype.ext (by
                 refine Eq.trans ?_ (hp (γ t)).1
                 refine congrArg A.map (Prod.ext (F.apply_zero t) (Prod.ext rfl
                   (Subtype.ext ?_)))
                 simp [v]))
               map_one_left := fun t => Subtype.ext (Subtype.ext (by
                 refine Eq.trans ?_ (hp e).1
                 refine congrArg A.map (Prod.ext ((F.apply_one t).trans rfl) (Prod.ext rfl
                   (Subtype.ext ?_)))
                 simp [v]))
               prop' := fun τ t ht => Subtype.ext (Subtype.ext (by
                 refine Eq.trans ?_ (hp (γ t)).1
                 refine congrArg A.map (Prod.ext ((F.eq_fst τ ht).trans rfl) (Prod.ext rfl
                   (Subtype.ext ?_)))
                 rcases ht with rfl | rfl <;> simp [v] <;> ring)) }⟩
    have hpath : ∀ z : I × ↥(Kᶜ ∩ B), (1 - (z.1 : ℝ)) * (p z.2).2 ∈ Ioo (-1 : ℝ) 1 := fun z => by
      constructor <;> nlinarith [(p z.2).2.2.1, (p z.2).2.2.2, z.1.2.1, z.1.2.2]
    refine Canon.fundamentalGroup_map_injective_of_homotopic (f := A.core.comp c)
      (ContinuousMap.Homotopic.symm (f := (⟨fun x => ((x : S) : M), by fun_prop⟩ :
        C(↥(Kᶜ ∩ B), M))) ⟨{
        toFun := fun z => A.map ((p z.2).1, 1, ⟨_, hpath z⟩)
        continuous_toFun := A.isEmbedding.continuous.comp (by fun_prop)
        map_zero_left := fun x => by
          refine Eq.trans (congrArg A.map ?_) (hp x).1
          exact Prod.ext rfl (Prod.ext rfl (Subtype.ext (by simp)))
        map_one_left := fun x => congrArg A.map (Prod.ext rfl (Prod.ext rfl
          (Subtype.ext (by simp)))) }⟩) ?_
    intro q q' h
    simp only [Canon.fundamentalGroup_map_comp_apply] at h
    exact hc (hcore _ h)
  have hunion : ∀ a : (Kᶜ : Set S), Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Kᶜ : Set S), S)) a) :=
    Canon.fundamentalGroup_map_injective_of_union hK.isOpen_compl hB
      (eq_univ_of_forall fun x => (em (x ∈ K)).elim (fun h => .inr (hKB h)) .inl)
      (fun x O hO => by
        obtain ⟨V, hVO, hV, hxV, hs⟩ :=
          Canon.exists_isOpen_isSimplyConnected_subset (𝓡∂ 2) x O hO
        exact ⟨V, hV, hxV, hVO, hs.simplyConnectedSpace⟩)
      (fun e => Canon.fundamentalGroup_map_injective_of_comp
        (g := (⟨fun x => ((x : S) : M), by fun_prop⟩ : C((Kᶜ : Set S), M))) (hover e))
      (fun e => Canon.fundamentalGroup_map_injective_of_comp
        (g := (⟨fun x => ((x : S) : M), by fun_prop⟩ : C(B, M))) (hover e))
  -- the push onto the surface less the narrow band
  obtain ⟨e, he⟩ := A.exists_homotopyEquiv_compl_core
  intro x
  have hι : Injective (FundamentalGroup.map e.toFun x) :=
    Canon.fundamentalGroup_map_injective_of_comp (g := e.invFun)
      (Canon.fundamentalGroup_map_injective_of_homotopic e.left_inv.symm
        (Canon.fundamentalGroup_map_id_injective x))
  have hcomp : (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)).comp
      ((⟨Subtype.val, continuous_subtype_val⟩ : C((Kᶜ : Set S), S)).comp e.toFun) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(S \ A.band (3 / 8)), M)) :=
    ContinuousMap.ext he
  rw [← hcomp]
  intro q q' h
  simp only [Canon.fundamentalGroup_map_comp_apply] at h
  exact hι (hunion _ (hinj _ h))

/-- The surgered surface is injective when the surface and the core are. -/
theorem isPi1Injective_surgered [T2Space M] [CompactSpace M] (hS : IsClosed S)
    (hinj : IsPi1Injective S) (hS2 : Canon.IsTopologicalManifoldWithBoundary 2 S)
    (hcore : ∀ u, Injective (FundamentalGroup.map A.core u)) :
    IsPi1Injective A.surgered := by
  obtain ⟨κ, -, -, H, hH0, hH1⟩ := A.exists_homeomorph_cut hS
  intro x
  refine Canon.fundamentalGroup_map_injective_of_homotopic
    (f := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(S \ A.band (3 / 8)), M)).comp
      (κ : C(A.surgered, ↥(S \ A.band (3 / 8)))))
    (ContinuousMap.Homotopic.symm ⟨⟨H, hH0, hH1⟩⟩) fun q q' h => ?_
  simp only [Canon.fundamentalGroup_map_comp_apply] at h
  exact (Canon.fundamentalGroup_map_bijective_of_homeomorph κ x).1
    (A.isPi1Injective_diff_band hinj hS2 hcore _ h)

/-- Every component of the surgered surface contains the rim of a new annulus. -/
theorem exists_rim_subset_component [T2Space M] [CompactSpace M] (hS : IsClosed S)
    (hc : IsPathConnected S) {x : M} (hx : x ∈ A.surgered) :
    ∃ s, ∀ u, A.annulus (s, u, 0) ∈ connectedComponentIn A.surgered x := by
  classical
  obtain ⟨κ, -, hκ, -⟩ := A.exists_homeomorph_cut hS
  let P : Set M := S \ A.band (3 / 8)
  let y : M := κ ⟨x, hx⟩
  have hy : y ∈ P := (κ ⟨x, hx⟩).2
  -- a path to the core first meets the closed band on one of its edges
  obtain ⟨γ, hγ⟩ := hc.joinedIn y hy.1 (A.core 1) ((A.mem_iff _).2 rfl)
  let Z : Set I := {t | γ t ∈ A.closedBand}
  have hZ : IsClosed Z := A.isCompact_closedBand.isClosed.preimage γ.continuous
  have hZ1 : (1 : I) ∈ Z := by
    show γ 1 ∈ A.closedBand
    rw [γ.target]
    exact ⟨_, ⟨rfl, by norm_num⟩, rfl⟩
  obtain ⟨τ, hτ, hmin⟩ := hZ.isCompact.exists_isLeast ⟨1, hZ1⟩
  have hlt : ∀ t < τ, γ t ∈ P := fun t ht => ⟨hγ t, fun ⟨q, hq, he⟩ =>
    ht.not_ge (hmin ⟨q, ⟨hq.1, hq.2.le⟩, he⟩)⟩
  have hτP : γ τ ∈ P := by
    rcases eq_or_lt_of_le (show (0 : I) ≤ τ from τ.2.1) with h0 | h0
    · rw [← h0, γ.source]
      exact hy
    · have := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
      refine (A.isClosed_diff_band hS (3 / 8)).mem_of_tendsto
        (γ.continuous.continuousWithinAt (s := Iio τ)) ?_
      exact eventually_nhdsWithin_of_forall hlt
  obtain ⟨⟨u₀, r, v⟩, ⟨hr, hv⟩, he⟩ := hτ
  obtain rfl : r = 1 := hr
  have hv' : |(v : ℝ)| = 3 / 8 := hv.antisymm (not_lt.1 fun h =>
    hτP.2 (he ▸ (A.map_mem_band_iff u₀ v).2 h))
  obtain ⟨s, hs⟩ : ∃ s : Bool, γ τ = A.edge s u₀ := by
    rcases le_or_gt 0 (v : ℝ) with h | h
    · exact ⟨true, he.symm.trans (congrArg A.map (Prod.ext rfl (Prod.ext rfl
        (Subtype.ext (by rw [← abs_of_nonneg h, hv']; rfl)))))⟩
    · exact ⟨false, he.symm.trans (congrArg A.map (Prod.ext rfl (Prod.ext rfl
        (Subtype.ext (by rw [abs_of_neg h] at hv'; simp only [cond_false]; linarith)))))⟩
  let Cy : Set M := γ '' Iic τ ∪ range (A.edge s)
  have hCy : IsPreconnected Cy :=
    IsPreconnected.union (A.edge s u₀) ⟨τ, self_mem_Iic, hs⟩ ⟨u₀, rfl⟩
      (isPreconnected_Iic.image _ γ.continuous.continuousOn)
      (isPreconnected_range (A.isEmbedding.continuous.comp (by fun_prop)))
  have hCyP : Cy ⊆ P := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨u, rfl⟩)
    · rcases (mem_Iic.1 ht).eq_or_lt with rfl | ht
      · exact hτP
      · exact hlt t ht
    · refine ⟨(A.mem_iff _).2 rfl, fun h => ?_⟩
      have h' := (A.map_mem_band_iff _ _).1 h
      cases s <;> norm_num at h'
  -- carried back by the homeomorphism
  refine ⟨s, fun u => ?_⟩
  let g : P → M := fun z => (κ.symm z : M)
  have hg : Continuous g := by fun_prop
  have himg : IsPreconnected (g '' (Subtype.val ⁻¹' Cy)) :=
    (IsInducing.subtypeVal.isPreconnected_image.1
      (by rwa [Subtype.image_preimage_coe, inter_eq_right.2 hCyP])).image g hg.continuousOn
  refine himg.subset_connectedComponentIn ⟨κ ⟨x, hx⟩, .inl ⟨0, mem_Iic.2 τ.2.1, γ.source⟩, ?_⟩
    (by rintro _ ⟨z, -, rfl⟩; exact (κ.symm z).2) ⟨⟨A.edge s u, hCyP (.inr ⟨u, rfl⟩)⟩,
      .inr ⟨u, rfl⟩, ?_⟩
  · simp [g]
  · have hT : A.annulus (s, u, 0) ∈ A.surgered := .inr (mem_range_self _)
    have h := hκ s u ⟨_, hT⟩ rfl
    show (κ.symm _ : M) = _
    rw [show (⟨A.edge s u, hCyP (.inr ⟨u, rfl⟩)⟩ : P) = κ ⟨_, hT⟩ from Subtype.ext h.symm,
      κ.symm_apply_apply]

end AnnularSlab

end Manifold3

end
