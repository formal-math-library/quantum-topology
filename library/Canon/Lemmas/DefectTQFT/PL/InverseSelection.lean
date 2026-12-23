/-
The inverse of a piecewise linear homeomorphism of polyhedra is piecewise linear.
-/
import Canon.DefectTQFT.Bord.Complex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Data.Sign.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Inverses of piecewise linear maps

* `DefectTQFT.exists_affine_leftInverse`: an affine map that is injective on a convex set has an
  affine left inverse there.
* `DefectTQFT.eq_of_selection_of_preconnected`: a continuous selection is one of the maps on a
  preconnected set on which any two of them agree everywhere or nowhere.
* `DefectTQFT.StratifiedComplex.isAffineSelectionAt_of_symm`: a homeomorphism of realisations
  whose inverse is piecewise linear is piecewise linear.
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT

/-- An affine map that is injective on a convex set has an affine left inverse there. -/
theorem exists_affine_leftInverse {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (a : V →ᵃ[ℝ] W) {C : Set V} (hC : Convex ℝ C) (hinj : Set.InjOn a C) :
    ∃ b : W →ᵃ[ℝ] V, ∀ q ∈ C, b (a q) = q := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨AffineMap.const ℝ W 0, by simp⟩
  let E : Submodule ℝ V := Submodule.span ℝ ((fun q => q - p) '' C)
  have hE : ∀ v ∈ E, ∃ r : ℝ, ∃ q ∈ C, ∃ q' ∈ C, 0 ≤ r ∧ v = r • (q - q') := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨q, hq, rfl⟩ := hv
      exact ⟨1, q, hq, p, hp, zero_le_one, (one_smul ℝ _).symm⟩
    | zero => exact ⟨0, p, hp, p, hp, le_rfl, by simp⟩
    | add v v' _ _ ih ih' =>
      obtain ⟨r, q, hq, q', hq', hr, rfl⟩ := ih
      obtain ⟨s, t, ht, t', ht', hs, rfl⟩ := ih'
      rcases (add_nonneg hr hs).eq_or_lt with h0 | h0
      · obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := ⟨by linarith, by linarith⟩
        exact ⟨0, p, hp, p, hp, le_rfl, by simp⟩
      · have hsum : r / (r + s) + s / (r + s) = 1 := by field_simp
        refine ⟨r + s, (r / (r + s)) • q + (s / (r + s)) • t,
          hC hq ht (by positivity) (by positivity) hsum,
          (r / (r + s)) • q' + (s / (r + s)) • t',
          hC hq' ht' (by positivity) (by positivity) hsum, h0.le, ?_⟩
        have e1 : (r + s) * (r / (r + s)) = r := by field_simp
        have e2 : (r + s) * (s / (r + s)) = s := by field_simp
        simp only [smul_sub, smul_add, smul_smul, e1, e2]
        abel
    | smul m v _ ih =>
      obtain ⟨r, q, hq, q', hq', hr, rfl⟩ := ih
      rcases le_total 0 m with hm | hm
      · exact ⟨m * r, q, hq, q', hq', mul_nonneg hm hr, smul_smul _ _ _⟩
      · refine ⟨-m * r, q', hq', q, hq, mul_nonneg (neg_nonneg.2 hm) hr, ?_⟩
        rw [smul_smul, ← neg_sub q q', smul_neg, neg_mul, neg_smul, neg_neg]
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective (a.linear.comp E.subtype) <| by
    refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
    obtain ⟨r, q, hq, q', hq', -, hvq⟩ := hE v.1 v.2
    have h0 : r • (a q - a q') = 0 := by
      rw [← vsub_eq_sub (a q), ← a.linearMap_vsub, vsub_eq_sub, ← map_smul, ← hvq]
      exact hv
    refine Subtype.ext ?_
    rcases smul_eq_zero.1 h0 with rfl | hne
    · simpa using hvq
    · rw [hvq, hinj hq hq' (sub_eq_zero.1 hne)]
      simp
  refine ⟨AffineMap.mk' (fun z => p + (E.subtype.comp h) (z - a p)) (E.subtype.comp h) (a p)
    (fun z => by simp [add_comm]), fun q hq => ?_⟩
  have hmem : q - p ∈ E := Submodule.subset_span ⟨q, hq, rfl⟩
  have h1 := LinearMap.congr_fun hh ⟨q - p, hmem⟩
  have h2 : a q - a p = a.linear (q - p) := by
    rw [← vsub_eq_sub (a q), ← a.linearMap_vsub, vsub_eq_sub]
  show p + E.subtype (h (a q - a p)) = q
  rw [h2]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at h1
  rw [h1]
  simp

/-- A continuous selection among finitely many continuous maps is one of them on a preconnected
space on which any two of them agree everywhere or nowhere. -/
theorem eq_of_selection_of_preconnected {X Z ι : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [T2Space Z] [PreconnectedSpace X] (A : Finset ι) (g : ι → X → Z) (f : X → Z)
    (hf : Continuous f) (hg : ∀ i ∈ A, Continuous (g i)) (hsel : ∀ x, ∃ i ∈ A, f x = g i x)
    (hdich : ∀ i ∈ A, ∀ j ∈ A, ∀ x y, g i x = g j x → g i y = g j y) {i : ι} (hi : i ∈ A) {x : X}
    (hx : f x = g i x) (y : X) : f y = g i y := by
  have hS : IsClopen {z | f z = g i z} := by
    refine ⟨isClosed_eq hf (hg i hi), ?_⟩
    have h : {z | f z = g i z}ᶜ =
        ⋃ j ∈ {j ∈ (A : Set ι) | ∀ z, g i z ≠ g j z}, {z | f z = g j z} := by
      ext z
      simp only [mem_compl_iff, Set.mem_ofPred_eq, mem_iUnion₂, Finset.mem_coe]
      refine ⟨fun hz => ?_, fun ⟨j, ⟨_, hne⟩, hj⟩ h => hne z (h.symm.trans hj)⟩
      obtain ⟨j, hj, hzj⟩ := hsel z
      exact ⟨j, ⟨hj, fun w hw => hz (hzj.trans (hdich i hi j hj w z hw).symm)⟩, hzj⟩
    rw [← isClosed_compl_iff, h]
    exact (A.finite_toSet.subset fun j hj => hj.1).isClosed_biUnion fun j hj =>
      isClosed_eq hf (hg j hj.1)
  exact (hS.eq_univ ⟨x, hx⟩).ge (mem_univ y)

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- A homeomorphism of realisations whose inverse is piecewise linear is piecewise linear. -/
theorem isAffineSelectionAt_of_symm (e : P.Space ≃ₜ Q.Space)
    (h : ∀ y, PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ e.symm) y) (x : P.Space) :
    PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ e) x := by
  classical
  obtain ⟨u, hu, A, hA⟩ := h (e x)
  obtain ⟨W, hW, hWu⟩ := (mem_nhds_subtype _ _ _).1 hu
  obtain ⟨W', ⟨hW', hconv⟩, hW'W⟩ :=
    (LocallyConvexSpace.convex_basis (𝕜 := ℝ) (e x).1).mem_iff.1 hW
  let T := P.vertexFinset
  -- the values at the vertices of `P` of an affine map, as a map into `T → ℝ`
  let π : (ℕ → ℝ) →ₗ[ℝ] T → ℝ := LinearMap.funLeft ℝ ℝ Subtype.val
  let ext : (T → ℝ) →ₗ[ℝ] ℕ → ℝ :=
    { toFun := fun z v => if hv : v ∈ T then z ⟨v, hv⟩ else 0
      map_add' := fun z z' => funext fun v => by simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun m z => funext fun v => by
        simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hext : ∀ z : P.Space, ext (π z.1) = z.1 := fun z => funext fun v => by
    change (if hv : v ∈ T then z.1 v else 0) = z.1 v
    split_ifs with hv
    · rfl
    · exact (z.2.2.1 v hv).symm
  let key : Q.Space → Finset ℕ × (A → A → T → SignType) := fun y =>
    (Q.support y.1, fun a b v => SignType.sign ((a.1 y.1) v - (b.1 y.1) v))
  let C : Finset ℕ × (A → A → T → SignType) → Set (ℕ → ℝ) := fun k =>
    {q | ∃ hq : q ∈ Q.points, q ∈ W' ∧ key ⟨q, hq⟩ = k}
  have hconvC : ∀ k, Convex ℝ (C k) := by
    rintro k q ⟨hq, hqW, rfl⟩ q' ⟨hq', hqW', hk⟩ r r' hr hr' hrr
    have hsupp : Q.support q' = Q.support q := congrArg Prod.fst hk
    rcases hr.eq_or_lt with rfl | hrpos
    · obtain rfl : r' = 1 := by simpa using hrr
      exact ⟨by simpa using hq', by simpa using hqW', by simpa using hk⟩
    have hmix : Q.support (r • q + r' • q') = Q.support q := by
      ext v
      simp only [support, Finset.mem_filter, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine and_congr_right fun hv => ⟨fun hne h0 => hne ?_, fun hne => ?_⟩
      · have h0' : q' v = 0 := by
          by_contra hh
          have h1 : v ∈ Q.support q' := Finset.mem_filter.2 ⟨hv, hh⟩
          rw [hsupp] at h1
          exact (Finset.mem_filter.1 h1).2 h0
        simp [h0, h0']
      · have := (hq.1 v).lt_of_ne (Ne.symm hne)
        have := mul_pos hrpos this
        have := mul_nonneg hr' (hq'.1 v)
        linarith
    refine ⟨⟨fun v => add_nonneg (mul_nonneg hr (hq.1 v)) (mul_nonneg hr' (hq'.1 v)),
      fun v hv => by simp [hq.2.1 v hv, hq'.2.1 v hv], hmix ▸ hq.2.2.1, ?_⟩,
      hconv hqW hqW' hr hr' hrr, Prod.ext hmix ?_⟩
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hq.2.2.2, hq'.2.2.2, hrr]
    funext a b v
    have h' : SignType.sign ((a.1 q') v - (b.1 q') v) = SignType.sign ((a.1 q) v - (b.1 q) v) :=
      congrFun (congrFun (congrFun (congrArg Prod.snd hk) a) b) v
    have hlin : (a.1 (r • q + r' • q')) v - (b.1 (r • q + r' • q')) v =
        r * ((a.1 q) v - (b.1 q) v) + r' * ((a.1 q') v - (b.1 q') v) := by
      rw [Convex.combo_affine_apply hrr, Convex.combo_affine_apply hrr]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    show SignType.sign ((a.1 (r • q + r' • q')) v - (b.1 (r • q + r' • q')) v) =
      SignType.sign ((a.1 q) v - (b.1 q) v)
    rw [hlin]
    rcases lt_trichotomy ((a.1 q) v - (b.1 q) v) 0 with hneg | hzero | hpos
    · rw [sign_neg hneg] at h' ⊢
      have := sign_eq_neg_one_iff.1 h'
      exact sign_neg (by nlinarith)
    · rw [hzero, sign_zero] at h' ⊢
      simp [sign_eq_zero_iff.1 h']
    · rw [sign_pos hpos] at h' ⊢
      have := sign_eq_one_iff.1 h'
      exact sign_pos (by nlinarith)
  have hinv : ∀ k, ∃ b : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ),
      ∀ y : Q.Space, y.1 ∈ C k → y.1 = b (e.symm y).1 := by
    intro k
    rcases (C k).eq_empty_or_nonempty with hCk | ⟨q₀, hq₀⟩
    · exact ⟨AffineMap.id ℝ _, fun y hy => by rw [hCk] at hy; exact hy.elim⟩
    have : PreconnectedSpace (C k) := Subtype.preconnectedSpace (hconvC k).isPreconnected
    let j : C k → Q.Space := fun q => ⟨q.1, q.2.1⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    have hmem : ∀ q : C k, j q ∈ u := fun q => hWu (hW'W q.2.2.1)
    obtain ⟨a, ha, ha0⟩ := hA (j ⟨q₀, hq₀⟩) (hmem _)
    have hcont : ∀ b : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ), Continuous fun q : C k => π (b q.1) := fun b => by
      refine continuous_pi fun v => ?_
      have hb : ∀ q : C k, (b q.1) v.1 =
          ∑ w ∈ Q.vertexFinset, q.1 w * b.linear (Pi.single w 1) v.1 + b 0 v.1 := fun q => by
        have hq : q.1 = ∑ w ∈ Q.vertexFinset, q.1 w • Pi.single w (1 : ℝ) := funext fun z => by
          by_cases hz : z ∈ Q.vertexFinset <;>
            simp [Finset.sum_apply, Pi.single_apply, hz]
          exact q.2.1.2.1 z hz
        conv_lhs => rw [congrFun b.decomp q.1, hq]
        simp [map_sum, Finset.sum_apply]
      exact (Continuous.add (continuous_finsetSum _ fun w _ =>
        (((continuous_apply w).comp continuous_subtype_val).mul continuous_const))
        continuous_const).congr fun q => (hb q).symm
    have hfix : ∀ q : C k, π (e.symm (j q)).1 = π (a q.1) :=
      eq_of_selection_of_preconnected A (fun b (q : C k) => π (b q.1))
        (fun q => π (e.symm (j q)).1)
        (continuous_pi fun v => ((continuous_apply v.1).comp
          (continuous_subtype_val.comp (e.symm.continuous.comp hj))))
        (fun b _ => hcont b)
        (fun q => by
          obtain ⟨b, hb, hqb⟩ := hA (j q) (hmem q)
          exact ⟨b, hb, congrArg π hqb⟩)
        (fun b hb b' hb' q q' hbb => funext fun v => by
          have h1 := congrFun
            (congrFun (congrFun (congrArg Prod.snd q.2.2.2) ⟨b, hb⟩) ⟨b', hb'⟩) v
          have h2 := congrFun
            (congrFun (congrFun (congrArg Prod.snd q'.2.2.2) ⟨b, hb⟩) ⟨b', hb'⟩) v
          have h3 : b q.1 v.1 - b' q.1 v.1 = 0 := sub_eq_zero.2 (congrFun hbb v)
          simp only [key] at h1 h2
          rw [h3, sign_zero] at h1
          exact sub_eq_zero.1 (sign_eq_zero_iff.1 (h2.trans h1.symm)))
        ha (x := ⟨q₀, hq₀⟩) (congrArg π ha0)
    let a' : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ) := (ext.comp π).toAffineMap.comp a
    have ha' : ∀ q : C k, (e.symm (j q)).1 = a' q.1 := fun q => by
      rw [← hext (e.symm (j q)), hfix q]
      rfl
    obtain ⟨b, hb⟩ := exists_affine_leftInverse a' (hconvC k) fun q hq q' hq' hqq => by
      have h1 : e.symm (j ⟨q, hq⟩) = e.symm (j ⟨q', hq'⟩) :=
        Subtype.ext ((ha' ⟨q, hq⟩).trans (hqq.trans (ha' ⟨q', hq'⟩).symm))
      exact congrArg Subtype.val (e.symm.injective h1)
    refine ⟨b, fun y hy => ?_⟩
    rw [ha' ⟨y.1, hy⟩]
    exact (hb _ hy).symm
  choose b hb using hinv
  refine ⟨e ⁻¹' (Subtype.val ⁻¹' W'), e.continuous.continuousAt
    (continuous_subtype_val.continuousAt hW'),
    (Q.vertexFinset.powerset ×ˢ Finset.univ).image b, fun z hz => ?_⟩
  refine ⟨b (key (e z)), Finset.mem_image_of_mem b (Finset.mem_product.2
    ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), Finset.mem_univ _⟩), ?_⟩
  have h1 := hb (key (e z)) (e z) ⟨(e z).2, hz, rfl⟩
  rwa [e.symm_apply_apply] at h1

end StratifiedComplex

end DefectTQFT

end
