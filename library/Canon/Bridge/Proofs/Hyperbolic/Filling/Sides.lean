import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.FilledInterior
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.ModelExists
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorusRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingOfGluingMaps
import Mathlib.Topology.Instances.Shrink

/-!
# A space built from a cusped quotient and sides of horospherical tori

Let the quotient of a horoball truncation be an open part of a space `X`, whose other points make
up, with the ends of some cusps, compact sides of the horospherical tori, each inside an open solid
torus and with a null-homotopic curve of coprime coefficients. Then each side is a solid torus and
`X` is the interior of the filling of the truncation with these coefficients.

## Main results

* `Canon.IsCuspEnds.frontier_side`: a side is bounded by its horospherical torus.
* `Canon.IsCuspEnds.exists_filling_homeomorph_of_sides`: the filling and the homeomorphism.
-/

noncomputable section

open Set Topology Function
open scoped unitInterval MatrixGroups

namespace Canon

open SolidTorus

variable {ι M : Type} [Finite ι] [TopologicalSpace M]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}
  {η : ι → ℝ} {E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
  {X : Type*} [TopologicalSpace X] {f : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → X}

/-- The cusps whose coefficient is finite. -/
abbrev filledCusps (d : ι → PrimitiveSurgeryCoefficient) : Set ι :=
  {i | (d i).isSome}

/-- The side of the torus of the cusp `i` in `X`: the set `C` and the end above the truncation. -/
def cuspSide (h : ι → ℝ) (E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (f : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → X) (i : ι) (C : Set X) : Set X :=
  C ∪ f '' (E i '' {p | h i ≤ p.2})

/-- The torus of the cusp `i` in `X` with a bicollar by the heights above the margin. -/
def cuspBicollar (η h : ι → ℝ) (E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (f : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → X) (i : ι) (x : Torus × ℝ) : X :=
  f (E i (x.1, η i + (h i - η i) * Real.exp x.2))

variable (hE : IsCuspEnds g h a b j e η E) (hf : IsOpenEmbedding f)

omit [Finite ι] [TopologicalSpace M] [TopologicalSpace X] in
include hE in
/-- The bicollar at zero is the torus of the truncation. -/
theorem IsCuspEnds.cuspBicollar_zero (i : ι) (z : Torus) :
    cuspBicollar η h E f i (z, 0) = f (j (e i z)) := by
  rw [cuspBicollar, hE.apply_torus, Real.exp_zero, mul_one, add_sub_cancel]

omit [Finite ι] [TopologicalSpace M] in
include hE hf in
/-- The bicollar is an open embedding. -/
theorem IsCuspEnds.isOpenEmbedding_cuspBicollar (i : ι) :
    IsOpenEmbedding (cuspBicollar η h E f i) := by
  have hp : 0 < h i - η i := sub_pos.2 (hE.eta_lt i)
  let Ψ : Torus × ℝ ≃ₜ {x : Torus × ℝ // η i < x.2} :=
    { toFun := fun x => ⟨(x.1, η i + (h i - η i) * Real.exp x.2), by
        have : 0 < (h i - η i) * Real.exp x.2 := mul_pos hp (Real.exp_pos _)
        show η i < η i + _
        linarith⟩
      invFun := fun x => (x.1.1, Real.log ((x.1.2 - η i) / (h i - η i)))
      left_inv := fun x => Prod.ext rfl (by
        simp only [add_sub_cancel_left]
        rw [mul_div_cancel_left₀ _ hp.ne', Real.log_exp])
      right_inv := fun x => Subtype.ext (Prod.ext rfl (by
        simp only
        rw [Real.exp_log (div_pos (sub_pos.2 x.2) hp), mul_div_cancel₀ _ hp.ne', add_sub_cancel]))
      continuous_toFun := Continuous.subtype_mk (by fun_prop) fun x => by
        have : 0 < (h i - η i) * Real.exp x.2 := mul_pos hp (Real.exp_pos _)
        show η i < η i + _
        linarith
      continuous_invFun := Continuous.prodMk (by fun_prop) (Continuous.log (by fun_prop)
        fun x => (div_pos (sub_pos.2 x.2) hp).ne') }
  exact hf.comp ((hE.isOpenEmbedding.comp (IsOpenEmbedding.sigmaMk (i := i))).comp
    Ψ.isOpenEmbedding)

omit [Finite ι] in
include hE hf in
/-- The bicollar meets the side in its half of non-negative parameter. -/
theorem IsCuspEnds.cuspBicollar_mem_cuspSide_iff (i : ι) {C : Set X}
    (hC : Disjoint C (range f)) (x : Torus × ℝ) :
    cuspBicollar η h E f i x ∈ cuspSide h E f i C ↔ 0 ≤ x.2 := by
  have hp : 0 < h i - η i := sub_pos.2 (hE.eta_lt i)
  have he : η i < η i + (h i - η i) * Real.exp x.2 := by
    have : 0 < (h i - η i) * Real.exp x.2 := mul_pos hp (Real.exp_pos _)
    linarith
  rw [cuspSide, mem_union, cuspBicollar, or_iff_right (disjoint_right.1 hC (mem_range_self _)),
    hf.injective.mem_set_image,
    hE.mem_image_iff (p := (x.1, η i + (h i - η i) * Real.exp x.2))
      (S := {p : Torus × ℝ | h i ≤ p.2}) he fun p hp' => (hE.eta_lt i).trans_le hp']
  rw [← Real.one_le_exp_iff (x := x.2), ← mul_le_mul_iff_of_pos_left hp (b := 1)]
  simp only [mem_ofPred_eq, true_and, mul_one]
  constructor <;> intro h' <;> linarith

variable [T2Space X] [CompactSpace M] (hj : IsEmbedding j)

section General

variable {F : Set ι} {C : F → Set X}
  (hcov : range f ∪ ⋃ i, C i = univ) (hCf : ∀ i, Disjoint (C i) (range f))
  (hCC : Pairwise fun i k => Disjoint (C i) (C k))
  (hV : ∀ i : F, IsCompact (cuspSide h E f i (C i)))
  (hunf : ∀ i ∉ F, IsClosed (f '' (E i '' {p | h i ≤ p.2})))

omit [Finite ι] [T2Space X] [CompactSpace M] in
include hE hf in
/-- A point of a side that is in the image of the truncation is on its torus. -/
theorem IsCuspEnds.exists_of_mem_cuspSide {i : ι} {C : Set X} (hC : Disjoint C (range f)) {m : M}
    (hm : f (j m) ∈ cuspSide h E f i C) : ∃ z, f (j m) = cuspBicollar η h E f i (z, 0) := by
  rcases hm with hm | ⟨_, ⟨p, hp, rfl⟩, hpm⟩
  · exact absurd (mem_range_self _) (disjoint_left.1 hC hm)
  · change h i ≤ p.2 at hp
    have hle : p.2 ≤ h i :=
      (hE.mem_range_iff ((hE.eta_lt i).trans_le hp)).1 ⟨m, (hf.injective hpm).symm⟩
    exact ⟨p.1, by rw [hE.cuspBicollar_zero, hE.apply_torus, ← le_antisymm hle hp, ← hpm]⟩

omit [Finite ι] [TopologicalSpace M] [TopologicalSpace X] [T2Space X] [CompactSpace M] in
include hE hcov in
/-- The truncation, the sides and the ends of the other cusps cover `X`. -/
theorem IsCuspEnds.cover_sides (x : X) : (∃ m, f (j m) = x) ∨
    (∃ i : F, x ∈ cuspSide h E f i (C i)) ∨ ∃ i ∉ F, x ∈ f '' (E i '' {p | h i < p.2}) := by
  rcases (hcov ▸ mem_univ x : x ∈ range f ∪ ⋃ i, C i) with ⟨y, rfl⟩ | hx
  · by_cases hy : y ∈ range j
    · obtain ⟨m, rfl⟩ := hy
      exact .inl ⟨m, rfl⟩
    · rw [hE.range_eq, notMem_compl_iff, mem_iUnion] at hy
      obtain ⟨i, hi⟩ := hy
      by_cases hiF : i ∈ F
      · exact .inr (.inl ⟨⟨i, hiF⟩, .inr ⟨y,
          image_mono (f := E i) (s := {p | h i < p.2}) (t := {p | h i ≤ p.2})
          (fun p hp => le_of_lt (show h i < p.2 from hp)) hi, rfl⟩⟩)
      · exact .inr (.inr ⟨i, hiF, y, hi, rfl⟩)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact .inr (.inl ⟨i, .inl hi⟩)

omit [Finite ι] [T2Space X] [CompactSpace M] in
include hE hf in
/-- The ends above the truncation, of different cusps, have disjoint images. -/
theorem IsCuspEnds.disjoint_ends {i k : ι} (hik : i ≠ k) :
    Disjoint (f '' (E i '' {p | h i ≤ p.2})) (f '' (E k '' {p | h k ≤ p.2})) := by
  rw [disjoint_image_iff hf.injective, disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ hmem
  exact hik ((hE.mem_image_iff (i := i) (k := k) (p := p) (S := {q : Torus × ℝ | h k ≤ q.2})
    ((hE.eta_lt i).trans_le hp) fun q hq => (hE.eta_lt k).trans_le hq).1 hmem).1

omit [Finite ι] [T2Space X] [CompactSpace M] in
include hE hf hCf hCC in
/-- Different sides are disjoint. -/
theorem IsCuspEnds.disjoint_sides {i k : F} (hik : i ≠ k) :
    Disjoint (cuspSide h E f i (C i)) (cuspSide h E f k (C k)) := by
  simp only [cuspSide, disjoint_union_left, disjoint_union_right]
  exact ⟨⟨hCC hik, ((hCf k).mono_right (image_subset_range _ _)).symm⟩,
    (hCf i).mono_right (image_subset_range _ _),
    hE.disjoint_ends hf (Subtype.coe_injective.ne hik)⟩

include hE hf hj hcov hCf hCC hV hunf in
/-- A side is bounded by its torus. -/
theorem IsCuspEnds.frontier_side (i : F) :
    frontier (cuspSide h E f i (C i)) = range fun z => cuspBicollar η h E f i (z, 0) := by
  classical
  set V := cuspSide h E f i (C i) with hVdef
  set Z : Set X := range (f ∘ j) ∪ ((⋃ k ∈ {k : F | k ≠ i}, cuspSide h E f k (C k)) ∪
    ⋃ k ∈ Fᶜ, f '' (E k '' {p | h k ≤ p.2}))
  have hZ : IsClosed Z := (isCompact_range (hf.continuous.comp hj.continuous)).isClosed.union
    (((toFinite _).isClosed_biUnion fun k _ => (hV k).isClosed).union
      ((toFinite _).isClosed_biUnion hunf))
  have hZV : ∀ x ∉ V, x ∈ Z := fun x hx => by
    rcases hE.cover_sides hcov x with ⟨m, rfl⟩ | ⟨k, hk⟩ | ⟨k, hk, hx'⟩
    · exact .inl ⟨m, rfl⟩
    · exact .inr (.inl (mem_biUnion (show k ≠ i from fun hki => hx (by subst hki; exact hk)) hk))
    · exact .inr (.inr (mem_biUnion hk
        (image_mono (image_mono (f := E k) (s := {p | h k < p.2}) (t := {p | h k ≤ p.2})
          fun p hp => le_of_lt (show h k < p.2 from hp)) hx')))
  refine Subset.antisymm (fun x hx => ?_) ?_
  · have hxV : x ∈ V := (hV i).isClosed.frontier_subset hx
    have hxZ : x ∈ Z := by_contra fun hn => hx.2 (mem_interior.2
      ⟨Zᶜ, fun y hy => by_contra fun hyV => hy (hZV y hyV), hZ.isOpen_compl, hn⟩)
    rcases hxZ with ⟨m, rfl⟩ | hxk | hxk
    · obtain ⟨z, hz⟩ := hE.exists_of_mem_cuspSide hf (hCf i) hxV
      exact ⟨z, hz.symm⟩
    · obtain ⟨k, hki, hxk⟩ := mem_iUnion₂.1 hxk
      exact absurd hxk (disjoint_left.1 (hE.disjoint_sides hf hCf hCC (Ne.symm hki)) hxV)
    · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hxk
      rcases hxV with hxC | hxE
      · exact absurd (image_subset_range _ _ hxk) (disjoint_left.1 (hCf i) hxC)
      · exact absurd hxk (disjoint_left.1 (hE.disjoint_ends hf fun hik => hk (by
          show k ∈ F
          rw [← hik]; exact i.2)) hxE)
  · rintro _ ⟨z, rfl⟩
    rw [frontier_eq_closure_inter_closure]
    have hθ := hE.isOpenEmbedding_cuspBicollar hf (i : ι)
    have hside := hE.cuspBicollar_mem_cuspSide_iff hf (i : ι) (hCf i)
    refine ⟨subset_closure ((hside _).2 le_rfl), ?_⟩
    refine mem_closure_of_tendsto (b := 𝓝[<] (0 : ℝ))
      (((hθ.continuous.comp (Continuous.prodMk continuous_const continuous_id)).tendsto 0
        ).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht hmem
    exact not_le.2 (show t < 0 from ht) ((hside (z, t)).1 hmem)

end General

section Build

variable {d : ι → PrimitiveSurgeryCoefficient} {C : filledCusps d → Set X}
  (hcov : range f ∪ ⋃ i, C i = univ) (hCf : ∀ i, Disjoint (C i) (range f))
  (hCC : Pairwise fun i k => Disjoint (C i) (C k))
  (hV : ∀ i : filledCusps d, IsCompact (cuspSide h E f i (C i)))
  (hunf : ∀ i ∉ filledCusps d, IsClosed (f '' (E i '' {p | h i ≤ p.2})))
  (hconn : ∀ i : filledCusps d, IsPreconnected (cuspSide h E f i (C i)))
  (htube : ∀ i : filledCusps d, ∃ ρ : Circle × ℂ → X, IsOpenEmbedding ρ ∧
    cuspSide h E f i (C i) ⊆ range ρ)
  (hnull : ∀ (i : filledCusps d) pq, d i = some pq →
    ∃ γ : C(Circle, cuspSide h E f i (C i)),
      (∀ z, (γ z : X) = f (j (e i (torusCurve pq.1.1 pq.1.2 z)))) ∧ γ.Nullhomotopic)

include hE hf hj hcov hCf hCC hV hunf hconn htube hnull in
/-- The truncation and the sides, which are solid tori, make up a filling of the truncation inside
`X`, in the lowest universe. -/
theorem IsCuspEnds.exists_fillingBy_of_sides (H : IsHoroballTruncationBy Γ g h a b j e) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (jN : M → N)
      (tori : filledCusps d → SolidTorus → N) (val : N → X), IsClosedEmbedding val ∧
      IsDehnFillingBy (fun i : {i : ι // (d i).isSome} => e i.1)
        (fun i => Slope.ofCoprime _ _ ((d i.1).get i.2).2) jN tori ∧
      (∀ m, val (jN m) = f (j m)) ∧
      ∀ i, range (val ∘ tori i) = cuspSide h E f i (C i) := by
  classical
  have hsolid : ∀ i : filledCusps d, ∃ T : SolidTorus → X, IsTube T ∧
      range T = cuspSide h E f i (C i) ∧ ∃ φ : Torus ≃ₜ Torus,
        (∀ t, T (boundaryMap t) = cuspBicollar η h E f i (φ t, 0)) ∧
          (Slope.ofCoprime _ _ ((d i.1).get i.2).2).IsRepresentedBy (φ '' meridian) := fun i => by
    obtain ⟨ρ, hρ, hVρ⟩ := htube i
    obtain ⟨γ, hγ, hn⟩ := hnull i ((d i.1).get i.2) (Option.some_get i.2).symm
    exact exists_solidTorus_of_null_slope Smoothing.handleStraightens hρ
      (hE.isOpenEmbedding_cuspBicollar hf i) (hV i) (hconn i) hVρ
      (hE.cuspBicollar_mem_cuspSide_iff hf i (hCf i))
      (hE.frontier_side hf hj hcov hCf hCC hV hunf i) ((d i.1).get i.2).2 γ
      (fun z => by rw [hγ, hE.cuspBicollar_zero]) hn
  choose T hT hTV φ hTφ hslope using hsolid
  let K : Set X := range (f ∘ j) ∪ ⋃ i, range (T i)
  have hfj : Continuous (f ∘ j) := hf.continuous.comp hj.continuous
  have hKc : IsCompact K := (isCompact_range hfj).union
    (isCompact_iUnion fun i => isCompact_range (hT i).isEmbedding.continuous)
  have : Small.{0} K := by
    refine small_of_surjective (f := fun x : M ⊕ ((_ : filledCusps d) × SolidTorus) =>
      (Sum.elim (fun m => ⟨f (j m), Or.inl ⟨m, rfl⟩⟩)
        (fun p => ⟨T p.1 p.2, Or.inr (mem_iUnion.2 ⟨p.1, p.2, rfl⟩)⟩) x : K)) ?_
    rintro ⟨x, ⟨m, rfl⟩ | hx⟩
    · exact ⟨.inl m, rfl⟩
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hx
      exact ⟨.inr ⟨i, p⟩, rfl⟩
  let G : K ≃ₜ Shrink.{0} K := Shrink.homeomorph K
  let val : Shrink.{0} K → X := fun n => (G.symm n : X)
  have hval : IsClosedEmbedding val :=
    hKc.isClosed.isClosedEmbedding_subtypeVal.comp G.symm.isClosedEmbedding
  have hvalG : ∀ x : K, val (G x) = (x : X) := fun x =>
    congrArg Subtype.val (G.symm_apply_apply x)
  let jN : M → Shrink.{0} K := fun m => G ⟨f (j m), Or.inl ⟨m, rfl⟩⟩
  let tori : filledCusps d → SolidTorus → Shrink.{0} K := fun i p =>
    G ⟨T i p, Or.inr (mem_iUnion.2 ⟨i, p, rfl⟩)⟩
  have hvalj : ∀ m, val (jN m) = f (j m) := fun m => hvalG _
  have hvalt : ∀ i p, val (tori i p) = T i p := fun i p => hvalG _
  have hmemV : ∀ (i : filledCusps d) (p : SolidTorus), T i p ∈ cuspSide h E f i (C i) :=
    fun i p => hTV i ▸ mem_range_self p
  refine ⟨Shrink.{0} K, inferInstance, G.t2Space, jN, tori, val, hval, ?_, hvalj, fun i => by
    rw [show val ∘ tori i = T i from funext (hvalt i), hTV i]⟩
  refine isDehnFillingBy_of_gluingMaps φ
    (fun i => H.isEmbedding_torus.comp IsEmbedding.sigmaMk) ?_ (fun i => ?_) ?_ ?_ ?_ ?_ hslope
  · exact IsClosedEmbedding.of_comp_iff hval |>.1 (by
      rw [show val ∘ jN = f ∘ j from funext hvalj]
      exact hfj.isClosedEmbedding (hf.injective.comp hj.injective))
  · exact IsClosedEmbedding.of_comp_iff hval |>.1 (by
      rw [show val ∘ tori i = T i from funext (hvalt i)]
      exact (hT i).isEmbedding.continuous.isClosedEmbedding (hT i).isEmbedding.injective)
  · intro i k hik
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h' : T k q = T i p := by rw [← hvalt, ← hvalt, hq]
    exact disjoint_left.1 (hE.disjoint_sides hf hCf hCC hik) (hmemV i p) (h' ▸ hmemV k q)
  · intro n
    rcases (G.symm n).2 with ⟨m, hm⟩ | hn
    · exact .inl ⟨m, hval.injective ((hvalj m).trans hm)⟩
    · obtain ⟨i, p, hp⟩ := mem_iUnion.1 hn
      exact .inr ⟨i, p, hval.injective ((hvalt i p).trans hp)⟩
  · intro i t
    apply hval.injective
    rw [hvalj, hvalt, hTφ, hE.cuspBicollar_zero]
  · intro i m p hmp
    have hm : f (j m) = T i p := by rw [← hvalj, ← hvalt, hmp]
    obtain ⟨z, hz⟩ := hE.exists_of_mem_cuspSide hf (i := (i : ι)) (hCf i) (m := m)
      (hm ▸ hmemV i p)
    refine ⟨(φ i).symm z, (hT i).isEmbedding.injective ?_⟩
    rw [hTφ, (φ i).apply_symm_apply, ← hz, hm]

include hE hf hj hcov hCf hCC hV hunf hconn htube hnull in
/-- A space made of a cusped quotient and compact connected sides of tori in open solid tori, with
null-homotopic coefficient curves, is the interior of the filling of the truncation with these
coefficients. -/
theorem IsCuspEnds.exists_filling_homeomorph_of_sides
    (H : IsHoroballTruncationBy Γ g h a b j e) [Nonempty M] :
    ∃ (N : Type) (_ : TopologicalSpace N), IsDehnFillingWithPrimitiveCoefficients e d N ∧
      Nonempty (X ≃ₜ manifoldInterior 3 N) := by
  classical
  obtain ⟨N, _, _, jN, tori, val, hval, hfill, hvalj, hvalV⟩ :=
    hE.exists_fillingBy_of_sides hf hj hcov hCf hCC hV hunf hconn htube hnull H
  refine ⟨N, inferInstance, ⟨jN, tori, hfill⟩, ?_⟩
  have : T2Space (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) := hf.isEmbedding.t2Space
  have : T2Space M := hj.t2Space
  obtain ⟨tori', A, k', -, -, hm, -, -⟩ := hE.exists_isFilledModel_of_isDehnFillingBy hj
    H.linearIndependent (fun i => (H.isEmbedding_torus.comp IsEmbedding.sigmaMk).continuous) hfill
  have hint := hm.manifoldInterior_eq H
  clear hm
  obtain ⟨k, hk, hkinj, hkim, hkopen, hktorus, -⟩ :=
    hE.exists_partToFilling hj (filledCusps d) hfill.isClosedEmbedding.isEmbedding
  set D := filledDomain (filledCusps d) h E
  let V : filledCusps d → Set X := fun i => cuspSide h E f i (C i)
  let P : Set X := f '' D
  let fi : X → MulAction.orbitRel.Quotient Γ UpperHalfSpace3 := invFun f
  have : Nonempty (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) := ⟨j (Classical.arbitrary M)⟩
  have : Nonempty N := ⟨jN (Classical.arbitrary M)⟩
  have hfi : ContinuousOn fi (range f) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hf.isEmbedding.toHomeomorph.symm.continuous.congr fun x => ?_
    obtain ⟨y, hy⟩ := x.2
    obtain rfl : x = hf.isEmbedding.toHomeomorph y := Subtype.ext hy.symm
    rw [Homeomorph.symm_apply_apply]
    exact (leftInverse_invFun hf.injective y).symm
  -- `P` is the closed rest of the open sides
  have hVfr := hE.frontier_side hf hj hcov hCf hCC hV hunf
  have hD : ∀ (i : filledCusps d) (z : Torus), E i (z, h i) ∈ D := fun i z =>
    (hE.mem_filledDomain_iff (hE.eta_lt i)).2 fun _ => le_rfl
  have hPV : ∀ (i : filledCusps d) x, x ∈ P → x ∈ V i →
      ∃ z, x = cuspBicollar η h E f i (z, 0) := by
    rintro i _ ⟨q, hq, rfl⟩ hx
    rcases hx with hx | ⟨_, ⟨p, hp, rfl⟩, hpq⟩
    · exact absurd (mem_range_self q) (disjoint_left.1 (hCf i) hx)
    · change h i ≤ p.2 at hp
      have hle := (hE.mem_filledDomain_iff (F := filledCusps d) ((hE.eta_lt i).trans_le hp)).1
        (hf.injective hpq ▸ hq) i.2
      exact ⟨p.1, by rw [hE.cuspBicollar_zero, hE.apply_torus, ← le_antisymm hle hp, ← hpq]⟩
  have hcover : ∀ x, x ∈ P ∨ ∃ i, x ∈ V i := fun x => by
    rcases (hcov ▸ mem_univ x : x ∈ range f ∪ ⋃ i, C i) with ⟨q, rfl⟩ | hx
    · by_cases hq : q ∈ D
      · exact .inl ⟨q, hq, rfl⟩
      · simp only [D, filledDomain, mem_compl_iff, mem_iUnion, exists_prop, not_not] at hq
        obtain ⟨i, hi, p, hp, rfl⟩ := hq
        exact .inr ⟨⟨i, hi⟩, .inr ⟨_, ⟨p, le_of_lt (show h i < p.2 from hp), rfl⟩, rfl⟩⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact .inr ⟨i, .inl hi⟩
  have hP : IsClosed P := by
    have : P = (⋃ i, interior (V i))ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      refine ⟨fun hx i hxi => ?_, fun hx => (hcover x).elim id fun ⟨i, hi⟩ => ?_⟩
      · obtain ⟨z, hz⟩ := hPV i x hx (interior_subset hxi)
        exact (show x ∈ frontier (V i) from
          (hVfr i).symm ▸ mem_range.2 ⟨z, hz.symm⟩).2 hxi
      · have hfr : x ∈ frontier (V i) := ⟨subset_closure hi, hx i⟩
        rw [hVfr i] at hfr
        obtain ⟨z, rfl⟩ := hfr
        exact ⟨_, hD i z, by rw [← hE.apply_torus, ← hE.cuspBicollar_zero (f := f)]⟩
    rw [this]
    exact (isOpen_iUnion fun i => isOpen_interior).isClosed_compl
  have hVval : ∀ (i : filledCusps d) x, x ∈ V i → ∃ p, val (tori i p) = x := fun i x hx => by
    rw [show V i = range (val ∘ tori i) from (hvalV i).symm] at hx
    exact hx
  let Φ : X → N := fun x => if x ∈ P then k (fi x) else invFun val x
  have hΦP : ∀ q ∈ D, Φ (f q) = k q := fun q hq => by
    simp only [Φ, fi, if_pos (mem_image_of_mem f hq), leftInverse_invFun hf.injective q, P]
  have hΦV : ∀ (i : filledCusps d) x, x ∈ V i → val (Φ x) = x := fun i x hx => by
    by_cases hxP : x ∈ P
    · obtain ⟨z, rfl⟩ := hPV i x hxP hx
      rw [hE.cuspBicollar_zero, hE.apply_torus, hΦP _ (hD i z), hktorus i i.2, hvalj,
        hE.apply_torus]
    · obtain ⟨p, hp⟩ := hVval i x hx
      simp only [Φ, if_neg hxP]
      exact invFun_eq ⟨_, hp⟩
  have hkrange : ∀ q ∈ D, k q ∈ range jN \ jN '' ⋃ l ∈ (filledCusps d)ᶜ, range (e l) :=
    fun q hq => hkim ▸ mem_image_of_mem k hq
  have hΦc : Continuous Φ := by
    rw [← continuousOn_univ, show (univ : Set X) = P ∪ ⋃ i, V i from
      (eq_univ_of_forall fun x => (hcover x).imp_right fun ⟨i, hi⟩ => mem_iUnion.2 ⟨i, hi⟩).symm]
    refine ContinuousOn.union_of_isClosed ?_
      ((locallyFinite_of_finite _).continuousOn_iUnion (fun i => (hV i).isClosed) fun i => ?_) hP
      (isClosed_iUnion_of_finite fun i => (hV i).isClosed)
    · refine (hk.comp (hfi.mono (image_subset_range _ _)) ?_).congr fun x hx => if_pos hx
      rintro _ ⟨q, hq, rfl⟩
      simpa only [fi, leftInverse_invFun hf.injective q] using hq
    · exact (hval.isInducing.continuousOn_iff).2 (continuousOn_id.congr (hΦV i))
  have hmemV : ∀ (i : filledCusps d) q, q ∈ D → val (k q) ∈ V i → f q = val (k q) := by
    intro i q hq hmem
    obtain ⟨⟨m, hm⟩, -⟩ := hkrange q hq
    rw [← hm, hvalj] at hmem
    obtain ⟨z, hz⟩ := hE.exists_of_mem_cuspSide hf (i := (i : ι)) (hCf i) hmem
    rw [hE.cuspBicollar_zero] at hz
    obtain rfl := hkinj hq (hD i z) (by rw [hktorus i i.2, ← hm, hj.injective (hf.injective hz)])
    rw [hktorus i i.2, hvalj, hE.apply_torus]
  have hΦinj : Injective Φ := fun x y hxy => by
    have hv := congrArg val hxy
    rcases hcover x with ⟨q, hq, rfl⟩ | ⟨i, hi⟩ <;> rcases hcover y with ⟨r, hr, rfl⟩ | ⟨l, hl⟩
    · rw [hΦP q hq, hΦP r hr] at hxy
      rw [hkinj hq hr hxy]
    · rw [hΦP q hq, hΦV l y hl] at hv
      rw [hmemV l q hq (hv.symm ▸ hl), hv]
    · rw [hΦP r hr, hΦV i x hi] at hv
      rw [hmemV i r hr (hv ▸ hi), hv]
    · rw [hΦV i x hi, hΦV l y hl] at hv
      exact hv
  have hΦmem : ∀ x, Φ x ∈ manifoldInterior 3 N := fun x => by
    rw [hint]
    rintro ⟨m, hm, hmx⟩
    rcases hcover x with ⟨q, hq, rfl⟩ | ⟨i, hi⟩
    · rw [hΦP q hq] at hmx
      exact (hkrange q hq).2 ⟨m, hm, hmx⟩
    · obtain ⟨l, hl, z, rfl⟩ := mem_iUnion₂.1 hm
      have hx : f (E l (z, h l)) = x := by
        rw [← hE.apply_torus, ← hvalj, hmx, hΦV i x hi]
      rcases hi with hC | hE'
      · exact disjoint_left.1 (hCf i) hC (hx ▸ mem_range_self _)
      · exact disjoint_left.1
          (hE.disjoint_ends hf (i := l) (k := (i : ι)) fun hli => hl (by rw [hli]; exact i.2))
          ⟨_, ⟨(z, h l), le_refl (h l), rfl⟩, hx⟩ hE'
  have hΦsurj : ∀ n ∈ manifoldInterior 3 N, ∃ x, Φ x = n := fun n hn => by
    rw [hint] at hn
    rcases (hfill.union_eq_univ ▸ mem_univ n : n ∈ range jN ∪ ⋃ i, range (tori i)) with h' | h'
    · obtain ⟨q, hq, rfl⟩ : n ∈ k '' D := hkim ▸ ⟨h', hn⟩
      exact ⟨f q, hΦP q hq⟩
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 h'
      exact ⟨val (tori i p), hval.injective (hΦV i _ ((hvalV i).subset ⟨p, rfl⟩))⟩
  let Ψ : X → manifoldInterior 3 N := fun x => ⟨Φ x, hΦmem x⟩
  refine ⟨(Equiv.ofBijective Ψ ⟨fun x y hxy => hΦinj (congrArg Subtype.val hxy), fun n => by
    obtain ⟨x, hx⟩ := hΦsurj n n.2
    exact ⟨x, Subtype.ext hx⟩⟩).toHomeomorphOfContinuousClosed (hΦc.subtype_mk _) ?_⟩
  -- closed sets go to closed sets
  intro S hS
  show IsClosed (Ψ '' S)
  rw [← inter_univ S, show (univ : Set X) = P ∪ ⋃ i, V i from
    (eq_univ_of_forall fun x => (hcover x).imp_right fun ⟨i, hi⟩ => mem_iUnion.2 ⟨i, hi⟩).symm,
    inter_union_distrib_left, image_union, inter_iUnion, image_iUnion]
  refine IsClosed.union ?_ (isClosed_iUnion_of_finite fun i =>
    (((hV i).inter_left hS).image (hΦc.subtype_mk _)).isClosed)
  obtain ⟨U, hU, hUk⟩ := hkopen (f ⁻¹' Sᶜ) (hS.isOpen_compl.preimage hf.continuous)
  have : Ψ '' (S ∩ P) = Subtype.val ⁻¹' (range jN ∩ Uᶜ) := by
    ext ⟨n, hn⟩
    constructor
    · rintro ⟨_, ⟨hxS, q, hq, rfl⟩, he⟩
      obtain rfl : k q = n := (hΦP q hq).symm.trans (congrArg Subtype.val he)
      refine ⟨(hkrange q hq).1, fun hqU => ?_⟩
      obtain ⟨r, ⟨hr, hrS⟩, hrq⟩ : k q ∈ k '' (D ∩ f ⁻¹' Sᶜ) :=
        hUk ▸ ⟨mem_image_of_mem k hq, hqU⟩
      exact hrS (hkinj hr hq hrq ▸ hxS)
    · rintro ⟨hn1, hn2⟩
      obtain ⟨q, hq, rfl⟩ : n ∈ k '' D := hkim ▸ ⟨hn1, hint.subset hn⟩
      refine ⟨f q, ⟨?_, q, hq, rfl⟩, Subtype.ext (hΦP q hq)⟩
      by_contra hS'
      exact hn2 (show k q ∈ k '' D ∩ U from hUk ▸ ⟨q, ⟨hq, hS'⟩, rfl⟩).2
  rw [this]
  exact (hfill.isClosedEmbedding.isClosed_range.inter hU.isClosed_compl).preimage
    continuous_subtype_val

end Build

end Canon

end
