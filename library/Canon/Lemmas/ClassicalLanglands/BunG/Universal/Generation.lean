/-
Generation of a twisted bundle by a frame of its sections.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Vanishing
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Gram

/-!
# Generation by sections

When the Čech map of the twist by `m - 1` is surjective every frame of the sections of the twist
by `m` generates the bundle on both charts. Generating sections stay so under maps of families,
and when the entries of the comatrix generate the group's functions they determine such maps.
Sections that form a frame at a point where the twist by `m - 1` has no first cohomology do so
on a neighbourhood.

* `ClassicalLanglands.BunG.TwoChartTorsor.isGenerating_of_isFrame`: generation.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.isGenerating`: stability.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.eq_of_mapPair_eq`: maps are determined by
  generating sections.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_isFrame_of_field`: the frame condition is open.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor)

universe u

/-- In a chart of a module every element is in a submodule containing all that reach `N`, when
`M` is `N` moved by the inverse coordinate plus the chart and every element of the chart reaches
`N` after powers of it. -/
theorem Submodule.eq_top_of_coord {B₀ B M₀ M : Type*} [CommRing B₀] [CommRing B] [AddCommGroup M₀]
    [Module B₀ M₀] [AddCommGroup M] [Module B M] (ι : M₀ →+ M) (τ : B₀) (u : Bˣ)
    (hι : ∀ x, ι (τ • x) = (u : B) • ι x) (N : AddSubgroup M)
    (hN : ∀ y ∈ N, (↑u⁻¹ : B) • y ∈ N) (hsup : ∀ y, ∃ p, (u : B) • (y - ι p) ∈ N)
    (S : Submodule B₀ M₀) (hS : ∀ x, ι x ∈ N → x ∈ S)
    (hexh : ∀ x, ∃ j : ℕ, (↑u⁻¹ : B) ^ j • ι x ∈ N) : S = ⊤ := by
  have hpow : ∀ (j : ℕ) y, y ∈ N → (↑u⁻¹ : B) ^ j • y ∈ N := fun j y hy ↦ by
    induction j with
    | zero => simpa using hy
    | succ j ih => rw [pow_succ', mul_smul]; exact hN _ ih
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨j, hj⟩ := hexh x
  induction j generalizing x with
  | zero => exact hS x (by simpa using hj)
  | succ j ih =>
    obtain ⟨p, hp⟩ := hsup ((↑u⁻¹ : B) • ι x)
    rw [smul_sub, smul_smul, Units.mul_inv, one_smul, ← hι, ← map_sub] at hp
    have hp' := ih p Submodule.mem_top (by
      have h : (↑u⁻¹ : B) ^ j • ι p =
          (↑u⁻¹ : B) ^ (j + 1) • ι x - (↑u⁻¹ : B) ^ (j + 1) • ι (x - τ • p) := by
        rw [map_sub, smul_sub, sub_sub_cancel, hι, smul_smul, pow_succ, mul_assoc, Units.inv_mul,
          mul_one]
      rw [h]
      exact sub_mem hj (hpow _ _ hp))
    exact (sub_add_cancel x (τ • p)) ▸ add_mem (hS _ hp) (S.smul_mem τ hp')

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
  {n a : ℕ} {c : Fin n → Fin n → H} {φ : B →ₐ[k] B'} {v : Fin a → P.rows c}

/-- A map of torsors carries generating sections to generating sections. -/
theorem Hom.span_mapRows_eq_top (f : Hom φ P P') (hc : FDComod.IsComatrix (k := k) c)
    (hv : Submodule.span B (Set.range v) = ⊤) :
    Submodule.span B' (Set.range fun i ↦ f.mapRows (v i)) = ⊤ := by
  let : Algebra B B' := φ.toRingHom.toAlgebra
  let : Algebra B P' := ((algebraMap B' P').comp (algebraMap B B')).toAlgebra
  have : IsScalarTower B B' P' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let g : P.rows c →ₗ[B] P'.rows c :=
    { toFun := f.mapRows
      map_add' := map_add f.mapRows
      map_smul' := fun b w ↦ (f.mapRows_smul b w).trans (algebraMap_smul B' b _) }
  have hbij := f.bijective_liftBaseChange_rows (fun _ ↦ rfl) hc g fun _ ↦ rfl
  refine Submodule.eq_top_iff'.2 fun y ↦ ?_
  obtain ⟨z, rfl⟩ := hbij.2 y
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul b w =>
    rw [LinearMap.liftBaseChange_tmul]
    refine Submodule.smul_mem _ b ?_
    have hw : w ∈ Submodule.span B (Set.range v) := hv ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨i, rfl⟩ := hw; exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [map_smul, ← algebraMap_smul B' r (g x)]
      exact Submodule.smul_mem _ _ hx

/-- When the entries of the comatrix generate, maps of torsors over the same map of bases agreeing
on generating sections are equal. -/
theorem Hom.toAlgHom_eq_of_mapRows_eq (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    (hv : Submodule.span B (Set.range v) = ⊤) (f f' : Hom φ P P')
    (h : ∀ i, f.mapRows (v i) = f'.mapRows (v i)) : f.toAlgHom = f'.toAlgHom := by
  have hrows : ∀ w : P.rows c, f.mapRows w = f'.mapRows w := fun w ↦ by
    have hw : w ∈ Submodule.span B (Set.range v) := hv ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨i, rfl⟩ := hw; exact h i
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul r x _ hx => rw [f.mapRows_smul, f'.mapRows_smul, hx]
  refine AlgHom.ext fun z ↦ ?_
  have hz : z ∈ Algebra.adjoin B {z : P | ∃ e ∈ P.rows c, ∃ j, e j = z} := by
    rw [show Algebra.adjoin B {z : P | ∃ e ∈ P.rows c, ∃ j, e j = z} = ⊤ from
      P.isTorsor.adjoin_entries_eq_top hc htop]
    trivial
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨e, he, j, rfl⟩ := hz
    exact congrFun (congrArg Subtype.val (hrows ⟨e, he⟩)) j
  | algebraMap b => rw [f.map_algebraMap, f'.map_algebraMap]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {n a : ℕ} {c : Fin n → Fin n → H}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {m : ℤ}
  {v : Fin a → T.P₀.rows c × T.P₁.rows c}

/-- Sections of the twist in the span of a frame. -/
theorem IsFrame.mem_span (hv : T.IsFrame c m v) {p : T.P₀.rows c} {q : T.P₁.rows c}
    (h : T.ι₀.mapRows p = (↑(C.coord R ^ m) : R ⊗[k] C.A) • T.ι₁.mapRows q) :
    p ∈ Submodule.span (R ⊗[k] C.A₀) (Set.range fun i ↦ (v i).1) ∧
      q ∈ Submodule.span (R ⊗[k] C.A₁) (Set.range fun i ↦ (v i).2) := by
  obtain ⟨r, hr, -⟩ := hv.existsUnique (p, q) (LinearMap.mem_ker.2 (sub_eq_zero.2 h))
  rw [← show (∑ i, T.baseSMul c (r i) (v i)).1 = p from congrArg Prod.fst hr,
    ← show (∑ i, T.baseSMul c (r i) (v i)).2 = q from congrArg Prod.snd hr, Prod.fst_sum,
    Prod.snd_sum]
  exact ⟨Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩

/-- A frame spans the first chart when the Čech map one twist below is surjective. -/
theorem IsFrame.span_fst_eq_top (hv : T.IsFrame c m v) (hc : FDComod.IsComatrix (k := k) c)
    (hT : Function.Surjective (T.cech c (m - 1))) :
    Submodule.span (R ⊗[k] C.A₀) (Set.range fun i ↦ (v i).1) = ⊤ := by
  set u := C.coord R
  refine Submodule.eq_top_of_coord T.ι₀.mapRows.toAddMonoidHom ((1 : R) ⊗ₜ[k] C.t) u
    (fun x ↦ (T.ι₀.mapRows_smul _ x).trans (congrArg (· • T.ι₀.mapRows x) (C.res₀_tmul_t R)))
    ((DistribSMul.toAddMonoidHom (T.P.rows c) (↑(u ^ m) : R ⊗[k] C.A)).comp
      T.ι₁.mapRows.toAddMonoidHom).range ?_ (fun y ↦ ?_) _ ?_ fun x ↦ ?_
  · rintro _ ⟨q, rfl⟩
    exact ⟨((1 : R) ⊗ₜ[k] C.s) • q, (congrArg ((↑(u ^ m) : R ⊗[k] C.A) • ·)
      ((T.ι₁.mapRows_smul _ q).trans (congrArg (· • T.ι₁.mapRows q) (C.res₁_tmul_s R)))).trans
        (smul_comm _ _ _)⟩
  · obtain ⟨⟨p, q⟩, rfl⟩ := hT y
    refine ⟨p, -q, ?_⟩
    show (↑(u ^ m) : R ⊗[k] C.A) • T.ι₁.mapRows (-q) =
      (u : R ⊗[k] C.A) • (T.ι₀.mapRows p - (↑(u ^ (m - 1)) : R ⊗[k] C.A) • T.ι₁.mapRows q -
        T.ι₀.mapRows p)
    rw [sub_sub_cancel_left, map_neg, smul_neg, smul_neg, smul_smul, ← Units.val_mul,
      ← zpow_one_add, add_sub_cancel]
  · rintro x ⟨q, hq⟩
    exact (hv.mem_span hq.symm).1
  · obtain ⟨j, q, hq⟩ := (T.ι₁.isLocalChart hc (C.res₁_injective R) ⟨_, C.res₁_tmul_s R⟩
      (C.exists_pow_res₁ R)).exists_pow ((↑(u ^ m)⁻¹ : R ⊗[k] C.A) • T.ι₀.mapRows x)
    refine ⟨j, q, ?_⟩
    show (↑(u ^ m) : R ⊗[k] C.A) • T.ι₁.rowsRestrict c q =
      (↑u⁻¹ : R ⊗[k] C.A) ^ j • T.ι₀.mapRows x
    rw [hq, smul_smul, smul_smul, mul_right_comm, Units.mul_inv, one_mul]

/-- A frame spans the second chart when the Čech map one twist below is surjective. -/
theorem IsFrame.span_snd_eq_top (hv : T.IsFrame c m v) (hc : FDComod.IsComatrix (k := k) c)
    (hT : Function.Surjective (T.cech c (m - 1))) :
    Submodule.span (R ⊗[k] C.A₁) (Set.range fun i ↦ (v i).2) = ⊤ := by
  set u := C.coord R
  refine Submodule.eq_top_of_coord T.ι₁.mapRows.toAddMonoidHom ((1 : R) ⊗ₜ[k] C.s) u⁻¹
    (fun x ↦ (T.ι₁.mapRows_smul _ x).trans (congrArg (· • T.ι₁.mapRows x) (C.res₁_tmul_s R)))
    ((DistribSMul.toAddMonoidHom (T.P.rows c) (↑(u ^ m)⁻¹ : R ⊗[k] C.A)).comp
      T.ι₀.mapRows.toAddMonoidHom).range ?_ (fun y ↦ ?_) _ ?_ fun x ↦ ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨((1 : R) ⊗ₜ[k] C.t) • p, (congrArg ((↑(u ^ m)⁻¹ : R ⊗[k] C.A) • ·)
      ((T.ι₀.mapRows_smul _ p).trans (congrArg (· • T.ι₀.mapRows p) (C.res₀_tmul_t R)))).trans
        ((smul_comm _ _ _).trans (by rw [inv_inv]; rfl))⟩
  · obtain ⟨⟨p, q⟩, hpq⟩ := hT ((↑(u ^ (m - 1)) : R ⊗[k] C.A) • y)
    refine ⟨-q, p, ?_⟩
    simp only [cech, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_iff_eq_add] at hpq
    show (↑(u ^ m)⁻¹ : R ⊗[k] C.A) • T.ι₀.mapRows p =
      (↑u⁻¹ : R ⊗[k] C.A) • (y - T.ι₁.mapRows (-q))
    rw [hpq, map_neg, sub_neg_eq_add, smul_add, smul_add, smul_smul, smul_smul, ← Units.val_mul,
      ← zpow_neg, ← zpow_add, show -m + (m - 1) = -1 by ring, zpow_neg_one]
  · rintro x ⟨p, hp⟩
    refine (hv.mem_span (p := p) ?_).2
    rw [← (show (↑(u ^ m)⁻¹ : R ⊗[k] C.A) • T.ι₀.mapRows p = T.ι₁.mapRows x from hp),
      smul_smul, Units.mul_inv, one_smul]
  · obtain ⟨j, p, hp⟩ := (T.ι₀.isLocalChart hc (C.res₀_injective R) ⟨_, C.res₀_tmul_t R⟩
      (C.exists_pow_res₀ R)).exists_pow ((↑(u ^ m) : R ⊗[k] C.A) • T.ι₁.mapRows x)
    refine ⟨j, p, ?_⟩
    show (↑(u ^ m)⁻¹ : R ⊗[k] C.A) • T.ι₀.rowsRestrict c p =
      (↑(u⁻¹)⁻¹ : R ⊗[k] C.A) ^ j • T.ι₁.mapRows x
    rw [hp, smul_smul, smul_smul, mul_right_comm, Units.inv_mul, one_mul, inv_inv]

/-- **A frame of the sections generates** when the Čech map one twist below is surjective. -/
theorem isGenerating_of_isFrame (hc : FDComod.IsComatrix (k := k) c)
    (hT : Function.Surjective (T.cech c (m - 1))) (hv : T.IsFrame c m v) : T.IsGenerating v :=
  ⟨hv.span_fst_eq_top hc hT, hv.span_snd_eq_top hc hT⟩

variable {f : R →ₐ[k] R'}

/-- A map of families carries generating sections to generating sections. -/
theorem Hom.isGenerating (h : Hom f T T') (hc : FDComod.IsComatrix (k := k) c)
    (hv : T.IsGenerating v) : T'.IsGenerating (h.mapPair ∘ v) :=
  ⟨h.hom₀.span_mapRows_eq_top hc hv.1, h.hom₁.span_mapRows_eq_top hc hv.2⟩

/-- When the entries of the comatrix generate, maps of families over the same map of parameters
agreeing on generating sections are equal. -/
theorem Hom.eq_of_mapPair_eq (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    (hgen : T.IsGenerating v) (h h' : Hom f T T')
    (hv : ∀ i, h.mapPair (v i) = h'.mapPair (v i)) : h = h' := by
  let v₀ : Fin a → T.P.rows c := fun i ↦ T.ι₀.mapRows (v i).1
  have hspan : Submodule.span (R ⊗[k] C.A) (Set.range v₀) = ⊤ :=
    T.ι₀.span_mapRows_eq_top hc hgen.1
  refine Hom.ext (h.hom₀.toAlgHom_eq_of_mapRows_eq hc htop hgen.1 h'.hom₀ fun i ↦
      congrArg Prod.fst (hv i))
    (h.hom₁.toAlgHom_eq_of_mapRows_eq hc htop hgen.2 h'.hom₁ fun i ↦ congrArg Prod.snd (hv i))
    (h.homOverlap.toAlgHom_eq_of_mapRows_eq hc htop hspan h'.homOverlap fun i ↦
      Subtype.ext (funext fun j ↦ ?_))
  show h.map (T.ι₀.toAlgHom (((v i).1 : Fin n → T.P₀) j)) =
    h'.map (T.ι₀.toAlgHom (((v i).1 : Fin n → T.P₀) j))
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, h.comm₀, h'.comm₀, AlgHom.comp_apply,
    AlgHom.comp_apply]
  exact congrArg T'.ι₀.toAlgHom (congrFun (congrArg Subtype.val (congrArg Prod.fst (hv i))) j)

/-- An invertible change of a frame is a frame. -/
theorem IsFrame.isFrame_of_isUnit_det (hw : T.IsFrame c m v) {M : Matrix (Fin a) (Fin a) R}
    (hM : IsUnit M.det) : T.IsFrame c m fun i ↦ Fintype.linearCombination R v (M i) := by
  obtain ⟨hinj, hrange⟩ := T.isFrame_iff.1 hw
  have h : Fintype.linearCombination R (fun i ↦ Fintype.linearCombination R v (M i)) =
      Fintype.linearCombination R v ∘ₗ M.vecMulLinear := LinearMap.ext fun r ↦ by
    simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Fintype.linearCombination_apply,
      Matrix.vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  refine T.isFrame_iff.2 ⟨h ▸ hinj.comp ?_, ?_⟩
  · exact Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det M).2 hM)
  · rw [h, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2
      (Matrix.vecMul_surjective_iff_exists_left_inverse.2
        ⟨M⁻¹, Matrix.nonsing_inv_mul M hM⟩)), hrange]

/-- Surjectivity of the Čech map descends from a field extension. -/
theorem Hom.surjective_cech_of_field {K L : Type u} [Field K] [Algebra k K] [Field L]
    [Algebra k L] {φ : K →ₐ[k] L} {T₀ : TwoChartTorsor H C K} {T₁ : TwoChartTorsor H C L}
    (h : Hom φ T₀ T₁) (hc : FDComod.IsComatrix (k := k) c)
    (hs : Function.Surjective (T₁.cech c m)) : Function.Surjective (T₀.cech c m) := by
  let : Algebra K L := φ.toRingHom.toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algHom φ
  obtain ⟨e, e', -, he⟩ :=
    Hom.exists_cechEquiv (m := m) (h : Hom (IsScalarTower.toAlgHom k K L) T₀ T₁) hc
  refine T₀.surjective_cechBase_iff.1
    ((Module.FaithfullyFlat.lTensor_surjective_iff_surjective K L (T₀.cechBase c m)).1 fun y ↦ ?_)
  obtain ⟨x, hx⟩ := T₁.surjective_cechBase_iff.2 hs (e' y)
  exact ⟨e.symm x, e'.injective (((he _).symm.trans (congrArg _ (e.apply_symm_apply x))).trans hx)⟩

set_option maxHeartbeats 800000 in -- the module structures on the rows are slow to unify
/-- When at a point with values in a field the Čech map of the twist by `m - 1` is surjective and
given sections of the twist by `m` are a frame, both hold on an open around the point and the
sections generate there. -/
theorem exists_isFrame_of_field (hc : FDComod.IsComatrix (k := k) c)
    (hv : ∀ i, v i ∈ T.sections c m) {K : Type u} [Field K] [Algebra k K] {f₀ : R →ₐ[k] K}
    {T₀ : TwoChartTorsor H C K} (h₀ : Hom f₀ T T₀)
    (hs : Function.Surjective (T₀.cech c (m - 1))) (hv₀ : T₀.IsFrame c m (h₀.mapPair ∘ v)) :
    ∃ g, f₀ g ≠ 0 ∧ ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
      (T' : TwoChartTorsor H C R') (h : Hom f T T'), IsUnit (f g) →
        Function.Surjective (T'.cech c (m - 1)) ∧ T'.IsFrame c m (h.mapPair ∘ v) ∧
          T'.IsGenerating (h.mapPair ∘ v) := by
  classical
  let p : Ideal R := RingHom.ker f₀
  have : p.IsPrime := RingHom.ker_isPrime _
  let φ : p.ResidueField →ₐ[k] K :=
    Ideal.ResidueField.liftₐ p f₀ le_rfl fun r hr ↦ Ne.isUnit hr
  obtain ⟨Tp, ⟨hp⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R p.ResidueField)
  obtain ⟨hφ, -⟩ := hp.existsUnique_factor (χ := φ)
    (fun r ↦ by simp [φ, Ideal.ResidueField.liftₐ]) h₀
  obtain ⟨g₁, hg₁, a', b', hloc⟩ :=
    exists_frames_of_surjective_residue hc p hp (hφ.surjective_cech_of_field hc hs)
  let L := Localization.Away g₁
  obtain ⟨T₁, ⟨h₁⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R L)
  obtain ⟨hs₁, ⟨w, hw⟩, -⟩ := hloc L _ T₁ h₁ (IsLocalization.Away.algebraMap_isUnit g₁)
  have hs₁' := surjective_cech_mono hs₁ (sub_le_self m one_pos.le)
  have hmem : ∀ i, h₁.mapPair (v i) ∈ T₁.sections c m := fun i ↦ LinearMap.mem_ker.2 <| by
    rw [h₁.cech_mapPair, LinearMap.mem_ker.1 (hv i), map_zero]
  choose M hM using fun i ↦ (hw.existsUnique _ (hmem i)).exists
  have hcomb : ∀ (S : Type u) [CommRing S] [Algebra k S] (ψ : L →ₐ[k] S)
      (T' : TwoChartTorsor H C S) (f : R →ₐ[k] S) (h : Hom f T T') (h' : Hom ψ T₁ T'),
      h'.map₀.comp h₁.map₀ = h.map₀ → h'.map₁.comp h₁.map₁ = h.map₁ →
        (h.mapPair ∘ v) = fun i ↦
          Fintype.linearCombination S (h'.mapPair ∘ w) fun l ↦ ψ (M i l) := by
    intro S _ _ ψ T' f h h' e₀ e₁
    funext i
    have e : h.mapPair (v i) = h'.mapPair (h₁.mapPair (v i)) := Prod.ext
      (Subtype.ext (funext fun j ↦ (DFunLike.congr_fun e₀ _).symm))
      (Subtype.ext (funext fun j ↦ (DFunLike.congr_fun e₁ _).symm))
    rw [Function.comp_apply, e, ← hM i, map_sum, Fintype.linearCombination_apply]
    refine Finset.sum_congr rfl fun l _ ↦ Prod.ext ?_ ?_
    · exact (h'.hom₀.mapRows_smul _ _).trans (congrArg (· • _) (by simp))
    · exact (h'.hom₁.mapRows_smul _ _).trans (congrArg (· • _) (by simp))
  have hu₀ : IsUnit (f₀ g₁) := Ne.isUnit fun h ↦ hg₁ (RingHom.mem_ker.2 h)
  let lift : ∀ (S : Type u) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), IsUnit (f g₁) →
      {ψ : L →ₐ[k] S // ∀ z, ψ (algebraMap R L z) = f z} := fun S _ _ f hf ↦
    ⟨IsLocalization.liftAlgHom (M := Submonoid.powers g₁) (f := f) (fun y ↦ by
      obtain ⟨i, hi⟩ := y.2
      rw [← hi, map_pow]
      exact hf.pow i), fun z ↦ by simp [IsLocalization.liftAlgHom_apply]⟩
  obtain ⟨ψ₀, hψ₀⟩ := lift K _ hu₀
  obtain ⟨h₀', ⟨e₀, e₁, -⟩, -⟩ := h₁.existsUnique_factor (χ := ψ₀) (fun z ↦ (hψ₀ z).symm) h₀
  have hw₀ := h₀'.isFrame hc hs₁' hw
  obtain ⟨hinjv, hrv⟩ := T₀.isFrame_iff.1 hv₀
  obtain ⟨hinjw, hrw⟩ := T₀.isFrame_iff.1 hw₀
  obtain rfl : a = a' := by
    simpa using ((LinearEquiv.ofInjective _ hinjv).trans ((LinearEquiv.ofEq _ _
      (hrv.trans hrw.symm)).trans (LinearEquiv.ofInjective _ hinjw).symm)).finrank_eq
  let N : Matrix (Fin a) (Fin a) K := Matrix.of fun i l ↦ ψ₀ (M i l)
  have hN : IsUnit N.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.vecMul_injective_iff_isUnit]
    refine fun x y hxy ↦ hinjv ?_
    have key : ∀ r, Fintype.linearCombination K (h₀.mapPair ∘ v) r =
        Fintype.linearCombination K (h₀'.mapPair ∘ w) (Matrix.vecMul r N) := fun r ↦ by
      rw [hcomb _ ψ₀ T₀ _ h₀ h₀' e₀ e₁]
      simp only [Fintype.linearCombination_apply, Matrix.vecMul, dotProduct, Finset.sum_smul,
        Finset.smul_sum, mul_smul, N, Matrix.of_apply]
      exact Finset.sum_comm
    rw [key, key, show Matrix.vecMul x N = Matrix.vecMul y N from hxy]
  obtain ⟨j, r, hr⟩ := IsLocalization.Away.surj g₁ (Matrix.of M).det
  refine ⟨g₁ * r, (map_mul f₀ g₁ r).trans_ne (mul_ne_zero hu₀.ne_zero fun hr' ↦ ?_),
    fun R' _ _ f T' h hunit ↦ ?_⟩
  · have h0 := congrArg ψ₀ hr
    rw [map_mul, map_pow, hψ₀, hψ₀, AlgHom.map_det] at h0
    exact (hN.mul (hu₀.pow j)).ne_zero (h0.trans hr')
  rw [map_mul] at hunit
  obtain ⟨hu₁, hur⟩ := IsUnit.mul_iff.1 hunit
  obtain ⟨ψ, hψ⟩ := lift R' f hu₁
  obtain ⟨h', ⟨e₀', e₁', -⟩, -⟩ := h₁.existsUnique_factor (χ := ψ) (fun z ↦ (hψ z).symm) h
  have hdet : IsUnit (Matrix.of fun i l ↦ ψ (M i l)).det := by
    have h0 := congrArg ψ hr
    rw [map_mul, map_pow, hψ, hψ, AlgHom.map_det] at h0
    exact (IsUnit.mul_iff.1 (h0 ▸ hur)).1
  have hfr : T'.IsFrame c m (h.mapPair ∘ v) := by
    rw [hcomb R' ψ T' f h h' e₀' e₁']
    exact (h'.isFrame hc hs₁' hw).isFrame_of_isUnit_det hdet
  have hs' := h'.surjective_cech hc hs₁
  exact ⟨hs', hfr, isGenerating_of_isFrame hc hs' hfr⟩

end ClassicalLanglands.BunG.TwoChartTorsor
