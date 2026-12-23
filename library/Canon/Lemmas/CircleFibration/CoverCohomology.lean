/-
The first cohomology of the infinite cyclic covering of a fibred class is finitely generated.
-/
import Canon.Surface.ChiMinus
import Canon.Topology.FibersOverCircle
import Canon.Lemmas.CircleFibration.Unwrapping
import Canon.Lemmas.Surface.FirstCohomologyRank
import Canon.Lemmas.Topology.BruschlinskyPairing
import Canon.Lemmas.Topology.CircleMonodromy

/-!
# The infinite cyclic covering of a fibred class

Let `g : N → S¹` be a continuous map.  Its fibre product with `Circle.exp : ℝ → S¹`, the space
`Topology.CircleBundle.Unwrapped g`, is the infinite cyclic covering of `N` that unwraps `g`.
If the class of `g` is induced by a fibration `f : N → S¹` whose fibres are compact surfaces,
this covering is the product of the line and a fibre of `f`, so its first cohomology, the
Bruschlinsky group of classes of maps to the circle, is a finitely generated abelian group.
This is the classical obstruction to fibring over the circle: a class whose infinite cyclic
covering has first cohomology of infinite rank is not fibred.

## Main results

* `Bruschlinsky.finite_H1_of_hasChiMinus`: the classes of maps to the circle of a compact
  orientable surface, possibly disconnected, form a finitely generated abelian group.
* `Topology.CircleBundle.unwrappedCongr`: the unwrapped spaces of two maps to the circle whose
  quotient has a continuous logarithm are homeomorphic.
* `Topology.CircleBundle.finite_H1_unwrapped`: the unwrapped space of a map in the class of a
  fibration with compact orientable surfaces as fibres has finitely generated first cohomology.
* `Topology.CircleBundle.finite_H1_unwrapped_of_windingNumber_eq`: the same for a map that
  induces the same homomorphism on fundamental groups as the fibration, on a path connected and
  locally path connected space.
-/

open Bundle

noncomputable section

namespace Bruschlinsky

variable {S : Type*} [TopologicalSpace S]

/-- A space that is the union of finitely many pairwise disjoint open pieces, each with a
finitely generated group of classes of maps to the circle, has a finitely generated group of
classes of maps to the circle: a class is determined by its restrictions to the pieces. -/
theorem finite_H1_of_iUnion_eq_univ {k : ℕ} (C : Fin k → Set S) (hopen : ∀ j, IsOpen (C j))
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j)) (hcover : ⋃ j, C j = Set.univ)
    (hfin : ∀ j, Module.Finite ℤ (H1 ↥(C j))) : Module.Finite ℤ (H1 S) := by
  let ι : ∀ j, C(↥(C j), S) := fun j => ⟨Subtype.val, continuous_subtype_val⟩
  let ρ : H1 S →ₗ[ℤ] ∀ j, H1 ↥(C j) := LinearMap.pi fun j => pullback (ι j)
  refine Module.Finite.of_injective ρ ((injective_iff_map_eq_zero ρ).2 fun a ha => ?_)
  obtain ⟨u, rfl⟩ := cls_surjective a
  have hnull : ∀ j, IsNull (u.comp (ι j)) := fun j =>
    cls_eq_zero_iff.1 (congrFun ha j)
  choose F hF using hnull
  have hcompat : ∀ (i j : Fin k) (x : S) (hxi : x ∈ C i) (hxj : x ∈ C j),
      F i ⟨x, hxi⟩ = F j ⟨x, hxj⟩ := fun i j x hxi hxj => by
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) hxi hxj
    subst hij
    rfl
  have hnhds : ∀ x : S, ∃ j, C j ∈ nhds x := fun x => by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover ▸ Set.mem_univ x)
    exact ⟨j, (hopen j).mem_nhds hj⟩
  refine cls_eq_zero_iff.2 ⟨ContinuousMap.liftCover C F hcompat hnhds, fun x => ?_⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover ▸ Set.mem_univ x)
  have h1 : ContinuousMap.liftCover C F hcompat hnhds x = F j ⟨x, hj⟩ :=
    ContinuousMap.liftCover_coe (⟨x, hj⟩ : C j)
  rw [h1]
  exact hF j ⟨x, hj⟩

/-- **The first cohomology of a compact orientable surface is finitely generated.**  On a space
with a complexity `χ₋`, a finite union of compact connected orientable surfaces of finite type,
the classes of maps to the circle form a finitely generated abelian group. -/
theorem finite_H1_of_hasChiMinus {c : ℕ} (h : Surface.HasChiMinus S c) :
    Module.Finite ℤ (H1 S) := by
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, -⟩ := h
  exact finite_H1_of_iUnion_eq_univ C hopen hdisj hcover fun j => (htype j).finrank_H1.1

/-- The classes of maps to the circle of a product with the real line come from the other
factor: the line is contractible. -/
theorem pullback_snd_surjective (F : Type*) [TopologicalSpace F] :
    Function.Surjective (pullback (ContinuousMap.snd : C(ℝ × F, F))) := by
  intro a
  let i : C(F, ℝ × F) := ⟨fun y => (0, y), by fun_prop⟩
  have hhom : (ContinuousMap.id (ℝ × F)).Homotopic (i.comp ContinuousMap.snd) :=
    ⟨{ toFun := fun p => ((1 - (p.1 : ℝ)) * p.2.1, p.2.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun x => by simp
       map_one_left := fun x => by simp [i] }⟩
  refine ⟨pullback i a, ?_⟩
  rw [← pullback_comp, ← pullback_eq_of_homotopic hhom, pullback_id]

/-- The product of the real line with a space whose classes of maps to the circle form a
finitely generated group has the same property. -/
theorem finite_H1_real_prod (F : Type*) [TopologicalSpace F] [Module.Finite ℤ (H1 F)] :
    Module.Finite ℤ (H1 (ℝ × F)) :=
  Module.Finite.of_surjective _ (pullback_snd_surjective F)

end Bruschlinsky

namespace Topology.CircleBundle

open Bruschlinsky

variable {N : Type*} [TopologicalSpace N]

/-- The unwrapped spaces of two maps to the circle that differ by a map with a continuous
logarithm are homeomorphic: if `g = f * exp ∘ v`, then `(x, r) ↦ (x, r + v x)` carries the
fibre product of `f` with `Circle.exp` onto that of `g`. -/
def unwrappedCongr (f g : C(N, Circle)) (v : C(N, ℝ)) (hv : ∀ x, g x = f x * Circle.exp (v x)) :
    Unwrapped f ≃ₜ Unwrapped g where
  toFun p := ⟨(p.1.1, p.1.2 + v p.1.1), by
    rw [hv, Circle.exp_add]
    exact congrArg (· * Circle.exp (v p.1.1)) p.2⟩
  invFun q := ⟨(q.1.1, q.1.2 - v q.1.1), by
    have h := q.2
    rw [hv] at h
    rw [Circle.exp_sub, ← h, mul_div_cancel_right]⟩
  left_inv p := Subtype.ext (Prod.ext rfl (add_sub_cancel_right _ _))
  right_inv q := Subtype.ext (Prod.ext rfl (sub_add_cancel _ _))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The infinite cyclic covering of the class of a fibration has finitely generated first
cohomology.**  Let `f : N → S¹` be locally trivial with a compact orientable surface as the
fibre through `x₀`, and let `g : N → S¹` differ from `f` by a map with a continuous logarithm.
Then the unwrapped space of `g`, the infinite cyclic covering of `N` that unwraps `g`, is
homeomorphic to the product of the line and the fibre, and its classes of maps to the circle
form a finitely generated abelian group. -/
theorem finite_H1_unwrapped (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) (x₀ : N) {c : ℕ}
    (hc : Surface.HasChiMinus ↥(f ⁻¹' {f x₀}) c) (g : C(N, Circle)) (hg : IsNull (g / f)) :
    Module.Finite ℤ (H1 (Unwrapped g)) := by
  obtain ⟨v, hv⟩ := hg
  obtain ⟨Φ, h, -⟩ := exists_isUnwrapping f hf x₀
  have hv' : ∀ x, g x = f x * Circle.exp (v x) := fun x => by
    rw [← hv x, ContinuousMap.div_apply, mul_div_cancel]
  have := finite_H1_of_hasChiMinus hc
  have := finite_H1_real_prod ↥(f ⁻¹' {f x₀})
  exact Module.Finite.equiv (pullbackEquiv ((unwrappedCongr f g v hv').symm.trans Φ))

/-- **The obstruction to fibring.**  Let `f : N → S¹` be locally trivial with a compact
orientable surface as the fibre through `x₀`, on a path connected and locally path connected
space, and let `g : N → S¹` be any continuous map that induces the same homomorphism on
fundamental groups as `f`.  Then the infinite cyclic covering of `N` that unwraps `g` has a
finitely generated group of classes of maps to the circle: it is the product of the line and a
compact surface. -/
theorem finite_H1_unwrapped_of_windingNumber_eq [PathConnectedSpace N]
    [LocallyPathConnectedSpace N] (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) (x₀ : N) {c : ℕ}
    (hc : Surface.HasChiMinus ↥(f ⁻¹' {f x₀}) c) (g : C(N, Circle))
    (hg : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) =
        Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ)) :
    Module.Finite ℤ (H1 (Unwrapped g)) := by
  refine finite_H1_unwrapped f hf x₀ hc g
    (isNull_of_loopDegree_eq_one x₀ (MonoidHom.ext fun γ => ?_))
  have h1 : loopDegree x₀ (g / f * f) = loopDegree x₀ (g / f) * loopDegree x₀ f :=
    loopDegree_mul x₀ _ _
  rw [div_mul_cancel] at h1
  have hf' : loopDegree x₀ f γ = Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) :=
    (Circle.ofAdd_round_monodromy_exp _ _).symm
  have hg' : loopDegree x₀ g γ = Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) :=
    (Circle.ofAdd_round_monodromy_exp _ _).symm.trans (hg γ)
  have h2 := DFunLike.congr_fun h1 γ
  rw [MonoidHom.mul_apply, hf', hg'] at h2
  exact mul_eq_right.1 h2.symm

end Topology.CircleBundle

end
