/-
Primitives of singular cochains on open covers by three sets.
-/
import Canon.Lemmas.SingularCohomology.ClosedMayerVietoris
import Canon.Lemmas.SingularCohomology.Zero

/-!
# Primitives of cochains on covers

A cochain `φ` of a space `X` is treated as exact on a set `S` when `φ - δ a` vanishes on the
simplices in `S` for some cochain `a` of `X`.  Primitives on open sets are glued without passing
to subspaces: this is the double complex of a cover, element by element.

## Main results

* `AlgebraicTopology.exists_primitive_union`: primitives which agree on the intersection glue.
* `AlgebraicTopology.exists_primitive_iUnion`: primitives on disjoint open sets glue.
* `AlgebraicTopology.exists_primitive_of_homotopy`: exactness of a set which retracts.
* `AlgebraicTopology.exists_primitive_cover_one`, `AlgebraicTopology.exists_primitive_cover`:
  three open sets covering `X`.
* `AlgebraicTopology.exists_cocycle_cover`: cocycles with given differences of primitives.
-/

open CategoryTheory Simplicial Opposite Set

universe u v w

noncomputable section

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v}
  [AddCommGroup A] [Module R A]

/-- A cochain of degree zero vanishes on a set exactly when it is zero at its points. -/
theorem isVanishingOn_zero_iff {φ : singularCochain X A 0} {S : Set X} :
    IsVanishingOn φ S ↔ ∀ x ∈ S, φ (SingularSimplex.vertexAt x) = 0 := by
  refine ⟨fun h x hx => h _ fun t => ?_, fun h σ hσ => ?_⟩
  · rw [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap]
    exact hx
  · obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt σ
    refine h x ?_
    have := hσ default
    rwa [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap] at this

/-- The cup product with a cochain of degree zero which is a constant `a` on `S` is, on `S`, the
product with `a`. -/
theorem isVanishingOn_cochainCupAux_const {B C : Type v} [AddCommGroup B] [AddCommGroup C]
    [Module R B] [Module R C] (m : A →ₗ[R] B →ₗ[R] C) (q : ℕ) {φ : singularCochain X A 0} (a : A)
    {S : Set X} (hφ : IsVanishingOn (φ - fun _ => a) S) (β : singularCochain X B q) :
    IsVanishingOn ((cochainCupAux m 0 q q φ β : singularCochain X C q) - fun σ => m a (β σ)) S :=
  fun σ hσ => by
    have h := hφ ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 0 q).op σ) fun t => by
      rw [SingularSimplex.toMap_map_op_apply]
      exact hσ _
    rw [Pi.sub_apply, sub_eq_zero] at h
    rw [Pi.sub_apply, cochainCupAux_apply, h, map_backFace_self _ q q rfl]
    exact sub_self _

/-- The coboundary of a cochain of degree zero vanishes on a union of disjoint open sets on each
of which it is constant. -/
theorem isVanishingOn_coboundary_iUnion {ι : Type*} {s : ι → Set X} (hs : ∀ i, IsOpen (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) {φ : singularCochain X A 0} (a : ι → A)
    (hφ : ∀ i, ∀ x ∈ s i, φ (SingularSimplex.vertexAt x) = a i) :
    IsVanishingOn (singularCoboundary R X A 0 φ) (⋃ i, s i) := by
  intro σ hσ
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hσ (stdSimplex.vertex 0))
  -- the simplex is connected, so it lies in one of the sets
  have hall : ∀ t, SingularSimplex.toMap σ t ∈ s i := by
    have : PreconnectedSpace (stdSimplex ℝ (Fin (1 + 1))) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (1 + 1))).isPreconnected
    have hc : IsClopen (SingularSimplex.toMap σ ⁻¹' s i) := by
      refine ⟨?_, (hs i).preimage (SingularSimplex.toMap σ).continuous⟩
      have e : (SingularSimplex.toMap σ ⁻¹' s i)ᶜ =
          SingularSimplex.toMap σ ⁻¹' ⋃ j ∈ {j | j ≠ i}, s j := by
        ext t
        simp only [mem_compl_iff, mem_preimage, mem_iUnion, exists_prop]
        refine ⟨fun h => ?_, fun ⟨j, hj, hj'⟩ h => disjoint_left.1 (hd hj) hj' h⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hσ t)
        exact ⟨j, fun e => h (e ▸ hj), hj⟩
      exact isOpen_compl_iff.1
        (e ▸ (isOpen_biUnion fun j _ => hs j).preimage (SingularSimplex.toMap σ).continuous)
    intro t
    have h := hc.eq_univ ⟨stdSimplex.vertex 0, hi⟩
    exact (h ▸ mem_univ t : t ∈ SingularSimplex.toMap σ ⁻¹' s i)
  have hv : ∀ j, φ ((TopCat.toSSet.obj (TopCat.of X)).δ j σ) = a i := fun j => by
    obtain ⟨x, hx⟩ := SingularSimplex.exists_vertexAt ((TopCat.toSSet.obj (TopCat.of X)).δ j σ)
    have := forall_toMap_δ_mem σ j hall default
    rw [← hx, SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap] at this
    rw [← hx]
    exact hφ i x this
  rw [singularCoboundary_zero_apply, hv, hv, sub_self]

/-- A cochain of degree zero whose coboundary vanishes on `S` has one value along a path in `S`. -/
theorem eq_of_path_of_isVanishingOn {φ : singularCochain X A 0} {S : Set X}
    (h : IsVanishingOn (singularCoboundary R X A 0 φ) S) {x y : X} (p : Path x y)
    (hp : ∀ t, p t ∈ S) :
    φ (SingularSimplex.vertexAt x) = φ (SingularSimplex.vertexAt y) := by
  have := h (SingularSimplex.ofPath p) fun t => by
    rw [SingularSimplex.toMap_ofPath]
    exact hp _
  rw [singularCoboundary_zero_ofPath, sub_eq_zero] at this
  exact this.symm

open Classical in
/-- **Primitives which agree on the intersection glue.** -/
theorem exists_primitive_union {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) {k : ℕ}
    {φ : singularCochain X A (k + 1)}
    (hφ : IsVanishingOn (singularCoboundary R X A (k + 1) φ) (U ∪ V))
    {a b : singularCochain X A k} (ha : IsVanishingOn (φ - singularCoboundary R X A k a) U)
    (hb : IsVanishingOn (φ - singularCoboundary R X A k b) V)
    (hab : IsVanishingOn (a - b) (U ∩ V)) :
    ∃ c : singularCochain X A k, IsVanishingOn (φ - singularCoboundary R X A k c) (U ∪ V) ∧
      IsVanishingOn (c - a) U ∧ IsVanishingOn (c - b) V := by
  let c₀ : singularCochain X A k := fun σ =>
    if ∀ t, SingularSimplex.toMap σ t ∈ U then a σ else b σ
  have hca : IsVanishingOn (c₀ - a) U := fun σ hσ => by
    rw [Pi.sub_apply, sub_eq_zero]
    exact if_pos hσ
  have hcb : IsVanishingOn (c₀ - b) V := fun σ hσ => by
    rw [Pi.sub_apply, sub_eq_zero]
    show (if _ then _ else _) = _
    split_ifs with h
    · exact sub_eq_zero.1 (hab σ fun t => ⟨h t, hσ t⟩)
    · rfl
  have hU' : IsVanishingOn (φ - singularCoboundary R X A k c₀) U := by
    have := ha.sub (hca.singularCoboundary R)
    rwa [map_sub, sub_sub, add_sub_cancel] at this
  have hV' : IsVanishingOn (φ - singularCoboundary R X A k c₀) V := by
    have := hb.sub (hcb.singularCoboundary R)
    rwa [map_sub, sub_sub, add_sub_cancel] at this
  obtain ⟨ζ, hζU, hζV, hζ⟩ := exists_isVanishingOn_sub_coboundary_union (R := R) hU hV _ hU' hV'
    (by rwa [map_sub, singularCoboundary_sq_apply, sub_zero])
  refine ⟨c₀ + ζ, by rwa [map_add, ← sub_sub], ?_, ?_⟩
  · simpa only [add_sub_right_comm] using hca.add hζU
  · simpa only [add_sub_right_comm] using hcb.add hζV

/-- **Primitives on disjoint open sets glue.** -/
theorem exists_primitive_iUnion {ι : Type*} [Finite ι] {s : ι → Set X} (hs : ∀ i, IsOpen (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) {k : ℕ} {φ : singularCochain X A (k + 1)}
    (hφ : IsVanishingOn (singularCoboundary R X A (k + 1) φ) (⋃ i, s i))
    (h : ∀ i, ∃ a, IsVanishingOn (φ - singularCoboundary R X A k a) (s i)) :
    ∃ c, IsVanishingOn (φ - singularCoboundary R X A k c) (⋃ i, s i) := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ T : Finset ι, ∃ c, IsVanishingOn (φ - singularCoboundary R X A k c) (⋃ i ∈ T, s i) by
    obtain ⟨c, hc⟩ := this Finset.univ
    exact ⟨c, hc.mono fun x hx => by simpa using hx⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨0, fun σ hσ => absurd (hσ (stdSimplex.vertex 0)) (by simp)⟩
  | insert j T hj ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨a, ha⟩ := h j
    rw [Finset.set_biUnion_insert]
    have hsub : s j ∪ (⋃ i ∈ T, s i) ⊆ ⋃ i, s i :=
      union_subset (subset_iUnion s j) (iUnion₂_subset fun i _ => subset_iUnion s i)
    obtain ⟨c, hc, -, -⟩ := exists_primitive_union (hs j) (isOpen_biUnion fun i _ => hs i)
      (hφ.mono hsub) ha hb fun σ hσ => by
        obtain ⟨h1, h2⟩ := hσ (stdSimplex.vertex 0)
        obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 h2
        exact absurd hi' (disjoint_left.1 (hd fun e : j = i => hj (e ▸ hi)) h1)
    exact ⟨c, hc⟩

/-- **A set which retracts by a homotopy onto a space on which a cochain is exact.** -/
theorem exists_primitive_of_homotopy {Y : Type u} [TopologicalSpace Y] {S : Set X}
    (i : C(Y, ↥S)) (r : C(↥S, Y)) (H : (i.comp r).Homotopic (ContinuousMap.id ↥S)) {k : ℕ}
    {φ : singularCochain X A (k + 1)}
    (hφ : IsVanishingOn (singularCoboundary R X A (k + 1) φ) S) {b : singularCochain Y A k}
    (hb : singularCochainMap R A (k + 1) ((subsetInclusion S).comp i) φ =
      singularCoboundary R Y A k b) :
    ∃ a, IsVanishingOn (φ - singularCoboundary R X A k a) S := by
  have hz : singularCochainMap R A (k + 1) (subsetInclusion S) φ ∈
      singularCocyclesB R ↥S A (k + 1) := by
    rw [mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary,
      ← isVanishingOn_iff_restriction_eq_zero]
    exact hφ
  let α : singularCohomologyB R ↥S A (k + 1) := Submodule.Quotient.mk ⟨_, hz⟩
  have hiα : singularCohomologyB.map R A (k + 1) i α = 0 := by
    rw [singularCohomologyB.map_mk]
    refine singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨b, ?_⟩)
    rw [coe_singularCocycleMap, ← hb, singularCochainMap_comp, LinearMap.comp_apply]
  have hα : α = 0 := by
    have h := LinearMap.congr_fun (singularCohomologyB.map_eq_of_homotopic R A (k + 1) H) α
    rw [singularCohomologyB.map_comp, LinearMap.comp_apply, hiα, map_zero,
      singularCohomologyB.map_id, LinearMap.id_apply] at h
    exact h.symm
  obtain ⟨a, ha⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 hα)
  refine ⟨extendByZero S a, ?_⟩
  rw [isVanishingOn_iff_restriction_eq_zero (R := R), map_sub,
    singularCochainMap_singularCoboundary, singularCochainMap_subsetInclusion_extendByZero,
    sub_eq_zero]
  exact ha.symm

open Classical in
/-- **Cocycles on two open sets which agree on the intersection glue.** -/
theorem exists_closed_union {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) {k : ℕ}
    {a b : singularCochain X A k} (ha : IsVanishingOn (singularCoboundary R X A k a) U)
    (hb : IsVanishingOn (singularCoboundary R X A k b) V) (hab : IsVanishingOn (a - b) (U ∩ V)) :
    ∃ Ψ : singularCochain X A k, IsVanishingOn (singularCoboundary R X A k Ψ) (U ∪ V) ∧
      IsVanishingOn (Ψ - a) U ∧ IsVanishingOn (Ψ - b) V := by
  let Ψ₀ : singularCochain X A k := fun τ =>
    if ∀ t, SingularSimplex.toMap τ t ∈ U then a τ else b τ
  have hca : IsVanishingOn (Ψ₀ - a) U := fun τ hτ => by
    rw [Pi.sub_apply, sub_eq_zero]
    exact if_pos hτ
  have hcb : IsVanishingOn (Ψ₀ - b) V := fun τ hτ => by
    rw [Pi.sub_apply, sub_eq_zero]
    show (if _ then _ else _) = _
    split_ifs with h
    · exact sub_eq_zero.1 (hab τ fun t => ⟨h t, hτ t⟩)
    · rfl
  obtain ⟨Ψ, hΨ, hΨU, hΨV⟩ := exists_isVanishingOn_coboundary_union (R := R) hU hV Ψ₀
    (by simpa using (hca.singularCoboundary R).add ha)
    (by simpa using (hcb.singularCoboundary R).add hb)
  exact ⟨Ψ, hΨ, by simpa using hΨU.add hca, by simpa using hΨV.add hcb⟩

variable {S₀ S₁ S₂ : Set X} (h₀ : IsOpen S₀) (h₁ : IsOpen S₁) (h₂ : IsOpen S₂)
  (hcov : S₀ ∪ S₁ ∪ S₂ = univ)

include h₀ h₁ h₂ hcov

/-- **A cocycle of degree one with agreeing primitives on three sets is exact.** -/
theorem exists_primitive_cover_one {φ : singularCochain X A 1}
    (hφ : singularCoboundary R X A 1 φ = 0) {f₀ f₁ f₂ : singularCochain X A 0}
    (hf₀ : IsVanishingOn (φ - singularCoboundary R X A 0 f₀) S₀)
    (hf₁ : IsVanishingOn (φ - singularCoboundary R X A 0 f₁) S₁)
    (hf₂ : IsVanishingOn (φ - singularCoboundary R X A 0 f₂) S₂)
    (h01 : IsVanishingOn (f₀ - f₁) (S₀ ∩ S₁)) (h02 : IsVanishingOn (f₀ - f₂) (S₀ ∩ S₂))
    (h12 : IsVanishingOn (f₁ - f₂) (S₁ ∩ S₂)) :
    ∃ c, singularCoboundary R X A 0 c = φ := by
  have hd : ∀ S : Set X, IsVanishingOn (singularCoboundary R X A 1 φ) S := fun S =>
    hφ.symm ▸ isVanishingOn_zero _ _
  obtain ⟨c, hc, hc₀, hc₁⟩ := exists_primitive_union h₀ h₁ (hd _) hf₀ hf₁ h01
  obtain ⟨d, hd', -, -⟩ := exists_primitive_union (h₀.union h₁) h₂ (hd _) hc hf₂ (by
    rw [isVanishingOn_zero_iff] at h02 h12 hc₀ hc₁ ⊢
    rintro x ⟨hx | hx, hx'⟩
    · simpa using congrArg₂ (· + ·) (hc₀ x hx) (h02 x ⟨hx, hx'⟩)
    · simpa using congrArg₂ (· + ·) (hc₁ x hx) (h12 x ⟨hx, hx'⟩))
  rw [hcov, isVanishingOn_univ_iff, sub_eq_zero] at hd'
  exact ⟨d, hd'.symm⟩

/-- **A cocycle of higher degree on three sets is exact** when the differences of its primitives
have primitives whose alternating sum vanishes on the triple intersection. -/
theorem exists_primitive_cover {m : ℕ} {φ : singularCochain X A (m + 1 + 1)}
    (hφ : singularCoboundary R X A (m + 1 + 1) φ = 0)
    {f₀ f₁ f₂ : singularCochain X A (m + 1)} {u₀₁ u₀₂ u₁₂ : singularCochain X A m}
    (hf₀ : IsVanishingOn (φ - singularCoboundary R X A (m + 1) f₀) S₀)
    (hf₁ : IsVanishingOn (φ - singularCoboundary R X A (m + 1) f₁) S₁)
    (hf₂ : IsVanishingOn (φ - singularCoboundary R X A (m + 1) f₂) S₂)
    (h01 : IsVanishingOn (f₀ - f₁ - singularCoboundary R X A m u₀₁) (S₀ ∩ S₁))
    (h02 : IsVanishingOn (f₀ - f₂ - singularCoboundary R X A m u₀₂) (S₀ ∩ S₂))
    (h12 : IsVanishingOn (f₁ - f₂ - singularCoboundary R X A m u₁₂) (S₁ ∩ S₂))
    (hτ : IsVanishingOn (u₀₁ - u₀₂ + u₁₂) (S₀ ∩ S₁ ∩ S₂)) :
    ∃ c, singularCoboundary R X A (m + 1) c = φ := by
  have hd : ∀ S : Set X, IsVanishingOn (singularCoboundary R X A (m + 1 + 1) φ) S := fun S =>
    hφ.symm ▸ isVanishingOn_zero _ _
  obtain ⟨c, hc, hc₀, hc₁⟩ := exists_primitive_union h₀ h₁ (hd _)
    (a := f₀ - singularCoboundary R X A m u₀₁)
    (by rw [map_sub, singularCoboundary_sq_apply, sub_zero]; exact hf₀) hf₁
    (by rwa [sub_right_comm])
  -- the difference to the third primitive is exact on the two remaining intersections
  obtain ⟨e, he, -, -⟩ := exists_primitive_union (R := R) (φ := c - f₂) (a := u₀₂ - u₀₁)
    (b := u₁₂) (h₀.inter h₂) (h₁.inter h₂)
    (by
      have h := (hf₂.mono inter_subset_right).sub (hc.mono inter_subset_left :
        IsVanishingOn _ ((S₀ ∪ S₁) ∩ S₂))
      rw [sub_sub_sub_cancel_left, union_inter_distrib_right] at h
      rwa [map_sub])
    (by
      have h := (hc₀.mono inter_subset_left).add h02
      rw [map_sub]
      convert h using 1
      abel)
    (by
      have h := (hc₁.mono inter_subset_left).add h12
      convert h using 1
      abel)
    (by
      have h := (isVanishingOn_zero m (S₀ ∩ S₁ ∩ S₂)).sub hτ
      refine IsVanishingOn.mono (S := S₀ ∩ S₁ ∩ S₂) ?_
        (fun x hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩)
      convert h using 1
      abel)
  obtain ⟨d, hd', -, -⟩ := exists_primitive_union (h₀.union h₁) h₂ (hd _)
    (a := c - singularCoboundary R X A m e)
    (by rw [map_sub, singularCoboundary_sq_apply, sub_zero]; exact hc) hf₂
    (by
      rw [union_inter_distrib_right, sub_right_comm]
      exact he)
  rw [hcov, isVanishingOn_univ_iff, sub_eq_zero] at hd'
  exact ⟨d, hd'.symm⟩

/-- **A cocycle with given differences of primitives.**  Cochains whose coboundaries agree on the
intersections are, up to a change on the last set which keeps the differences closed, primitives of
one cocycle. -/
theorem exists_cocycle_cover {m : ℕ} (f₀ f₁ f₂ : singularCochain X A (m + 1))
    (h01 : IsVanishingOn (singularCoboundary R X A (m + 1) (f₀ - f₁)) (S₀ ∩ S₁))
    (h02 : IsVanishingOn (singularCoboundary R X A (m + 1) (f₀ - f₂)) (S₀ ∩ S₂))
    (h12 : IsVanishingOn (singularCoboundary R X A (m + 1) (f₁ - f₂)) (S₁ ∩ S₂)) :
    ∃ φ : singularCochain X A (m + 1 + 1), singularCoboundary R X A (m + 1 + 1) φ = 0 ∧
      ∃ ζ : singularCochain X A (m + 1), IsVanishingOn ζ (S₀ ∩ S₂) ∧ IsVanishingOn ζ (S₁ ∩ S₂) ∧
        IsVanishingOn (φ - singularCoboundary R X A (m + 1) f₀) S₀ ∧
        IsVanishingOn (φ - singularCoboundary R X A (m + 1) f₁) S₁ ∧
        IsVanishingOn (φ - singularCoboundary R X A (m + 1) (f₂ + ζ)) S₂ := by
  rw [map_sub] at h01 h02 h12
  have hsq : ∀ (f : singularCochain X A (m + 1)) (S : Set X), IsVanishingOn
      (singularCoboundary R X A (m + 1 + 1) (singularCoboundary R X A (m + 1) f)) S :=
    fun f S => by rw [singularCoboundary_sq_apply]; exact isVanishingOn_zero _ _
  obtain ⟨Ψ, hΨ, hΨ₀, hΨ₁⟩ := exists_closed_union h₀ h₁ (hsq f₀ S₀) (hsq f₁ S₁) h01
  obtain ⟨ζ, hζ, hζ', hζW⟩ := exists_isVanishingOn_sub_coboundary_union (R := R)
    (h₀.inter h₂) (h₁.inter h₂) (Ψ - singularCoboundary R X A (m + 1) f₂)
    (by simpa using (hΨ₀.mono inter_subset_left).add h02)
    (by simpa using (hΨ₁.mono inter_subset_left).add h12) (by
      rw [← union_inter_distrib_right, map_sub]
      exact (hΨ.mono inter_subset_left).sub (hsq f₂ _))
  obtain ⟨φ, hφ, hφU, hφV⟩ := exists_closed_union (h₀.union h₁) h₂ hΨ (hsq (f₂ + ζ) S₂) (by
    rw [union_inter_distrib_right, map_add, ← sub_sub]
    exact hζW)
  rw [hcov, isVanishingOn_univ_iff] at hφ
  exact ⟨φ, hφ, ζ, hζ, hζ', by simpa using (hφU.mono subset_union_left).add hΨ₀,
    by simpa using (hφU.mono subset_union_right).add hΨ₁, hφV⟩

end AlgebraicTopology
