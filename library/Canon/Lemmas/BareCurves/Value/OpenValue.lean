/-
The value of a function of curves that all lie in an open part.
-/
import Canon.Lemmas.BareCurves.Value.Classes
import Canon.Lemmas.BareCurves.Value.OpenFamily

/-!
# Values in open parts

If all curves for structures near a given one at which a function does not vanish lie in an open
part of the manifold, then the value of the function can be computed there.

## Main result

* `BareCurves.IsValue.eq_of_forall_mem`: the values are equal.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X' : Type} [TopologicalSpace X']
  [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X'] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {o' : Orientation (𝓡 3) M'} {o : Orientation (𝓡 3) M}
  {closes' : C(Circle, OrientedFrameBundle o') → Prop} {σ' : SymplecticForm 𝓘(ℝ, E') X'}
  {J' : EndoField E' X'} {i' : M' → X'} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {i : M → X} {φ : X' → X} {ψ : M' → M}

namespace IsOpenPart

variable (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ)

include h

theorem isIsomorphic_push_iff {u v : BareMap (range i')} :
    (h.push u).IsIsomorphic (h.push v) ↔ u.IsIsomorphic v :=
  exists_congr fun _ => and_congr_right fun _ => h.injective.comp_left.eq_iff

/-- A bare map whose values lie in the open part, as a bare map to this part. -/
def pull (u : BareMap (range i)) (hu : ∀ p, u.toFun p ∈ range φ) : BareMap (range i') where
  carrier := u.carrier
  toFun p := (hu p).choose
  continuous_toFun := h.isOpenEmbedding.isInducing.continuous_iff.2 <|
    u.continuous_toFun.congr fun p => (hu p).choose_spec.symm
  mapsTo_boundary p hp := by
    obtain ⟨m, hm⟩ := u.mapsTo_boundary hp
    obtain ⟨m', h1, -⟩ := h.exists_eq _ m ((hu p).choose_spec.trans hm.symm)
    exact ⟨m', h1⟩
  isBare p := (u.isBare p).imp fun q hq => ⟨hq.1, fun h => hq.2 <|
    (hu q).choose_spec.symm.trans ((congrArg φ h).trans (hu p).choose_spec)⟩

theorem push_pull {u : BareMap (range i)} (hu : ∀ p, u.toFun p ∈ range φ) :
    h.push (h.pull u hu) = u := by
  obtain ⟨S, f, hf, hL, hb⟩ := u
  have h1 : φ ∘ (h.pull ⟨S, f, hf, hL, hb⟩ hu).toFun = f := funext fun p => (hu p).choose_spec
  simp only [push, h1]
  rfl

theorem pull_push {u : BareMap (range i')} (hu : ∀ p, (h.push u).toFun p ∈ range φ) :
    h.pull (h.push u) hu = u := by
  obtain ⟨S, f, hf, hL, hb⟩ := u
  have h1 : (h.pull (h.push ⟨S, f, hf, hL, hb⟩) hu).toFun = f :=
    funext fun p => h.injective (hu p).choose_spec
  simp only [pull, push] at h1 ⊢
  simp only [h1]

/-- A bare map whose values lie in the open part is a bare map to this part. -/
theorem exists_push_eq {u : BareMap (range i)} (hu : ∀ p, u.toFun p ∈ range φ) :
    ∃ v : BareMap (range i'), h.push v = u :=
  ⟨_, h.push_pull hu⟩

theorem isClean_of_push {u : BareMap (range i')} (hu : IsClean E (h.push u)) : IsClean E' u := by
  have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun :=
    (h.isLocalDiffeomorph.contMDiff_comp_iff_left u.continuous_toFun).1 hu.1
  refine ⟨h1, .of_comp (f := φ) hu.2.1, fun p v w hvw => hu.2.2.1 p ?_, fun p hp ⟨m, hm⟩ =>
    hu.2.2.2 p hp ⟨ψ m, (h.comm m).symm.trans (congrArg φ hm)⟩⟩
  exact (h.mfderiv_push h1 p v).trans ((congrArg _ hvw).trans (h.mfderiv_push h1 p w).symm)

end IsOpenPart

/-- If all curves for structures near `J` at which a function does not vanish lie in an open part,
then the function has **the same value** there and in the whole manifold. -/
theorem IsValue.eq_of_forall_mem [CompleteSpace E'] {V : Type*} [AddCommGroup V] [Module ℚ V]
    (hσ : σ.IsTamed J) (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ)
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {ε : ℝ}
    (hε : 0 < ε) {f : BareMap (range i) → V} {f' : BareMap (range i') → V}
    (hK : ∀ (u : BareMap (range i)) (J₁ : u.carrier → EndoField E X),
      (∀ p, IsWithin σ J ε (u.toFun p) (J₁ p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J₁ →
      n ≤ eulerCharacteristic u.carrier → (∃ A ∈ 𝒜, HasClass (range i) u.toFun A) → IsClean E u →
        f u ≠ 0 → ∀ p, u.toFun p ∈ range φ)
    {𝒜' : Set (relativeHomology ℤ (univ : Set X') (range i') (subset_univ _) 2)}
    (h𝒜 : ∀ u : BareMap (range i'), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun →
      ((∃ A ∈ 𝒜', HasClass (range i') u.toFun A) ↔
        ∃ A ∈ 𝒜, HasClass (range i) (h.push u).toFun A))
    (hf : ∀ u, IsClean E' u → f' u = f (h.push u)) {x x' : V}
    (hx : IsValue closes 𝒜 n σ J f x) (hx' : IsValue closes' 𝒜' n σ' J' f' x') : x = x' := by
  classical
  obtain ⟨δ, ⟨⟨⟨Λ, hΛ, hΛr⟩, h1⟩, -, h2⟩, hδ⟩ := ((hx.and hx').and
    (Ioo_mem_nhdsGT hε)).exists
  obtain ⟨Λ', hΛ', hu⟩ := h.exists_family Λ
  have hmem (u) : u ∈ Λ'.solutions 𝒜' n () ↔ h.push u ∈ Λ.solutions 𝒜 n () := by
    refine ⟨fun ⟨h3, h4⟩ => ⟨(hu u).1.1 h3, h4.imp_right (h𝒜 u h3.choose_spec.1).1⟩,
      fun ⟨h3, h4⟩ => ?_⟩
    have h3 := (hu u).1.2 h3
    exact ⟨h3, h4.imp_right (h𝒜 u h3.choose_spec.1).2⟩
  have hr : IsRegularFor closes' 𝒜' n Λ' := fun u hu' => by
    obtain ⟨h3, w, hw⟩ := hΛr _ ((hmem u).1 hu')
    exact ⟨h.isClean_of_push h3, w, (hu u).2 w hw⟩
  obtain ⟨⟨m, u, hS⟩, h3⟩ := h1 Λ hΛ hΛr
  choose w hw using fun k => (hΛr _ (hS.1 k)).2
  -- the solutions in the open part
  obtain ⟨m', e, he⟩ := hS.exists_part
    (R' := {u ∈ Λ.solutions 𝒜 n () | ∀ p, u.toFun p ∈ range φ}) (fun u hu => hu.1)
    fun k v hv ⟨d, _, hd⟩ => ⟨hS.1 k, d.surjective.forall.2 fun p => (congrFun hd p ▸ hv.2 p :)⟩
  choose v hv using fun j => h.exists_push_eq (he.1 j).2
  have hS' : IsListFor (Λ'.solutions 𝒜' n ()) v :=
    ⟨fun j => (hmem _).2 (hv j ▸ (he.1 j).1), fun u' hu' => by
      simpa only [← hv, h.isIsomorphic_push_iff] using
        he.2 (h.push u') ⟨(hmem u').1 hu', fun p => mem_range_self _⟩⟩
  rw [← h3 m _ w hS hw, ← (h2 Λ' (hΛ' δ hΛ) hr).2 m' v (fun j => w (e j)) hS' fun j =>
    (hu _).2 _ (hv j ▸ hw (e j))]
  have h4 (j) : f' (v j) = f (u (e j)) := by
    rw [hf _ (h.isClean_of_push ((hv j).symm ▸ (hΛr _ (he.1 j).1).1)), hv j]
  simp only [h4]
  rw [Equiv.sum_comp e fun k => w k.1 • f (u k.1), ← Finset.sum_subtype
    (Finset.univ.filter fun k => _) (fun k => Finset.mem_filter_univ k) fun k => w k • f (u k)]
  refine (Finset.sum_filter_of_ne fun k _ hk => ⟨hS.1 k, ?_⟩).symm
  obtain ⟨⟨l, hl⟩, hn, hA⟩ := hS.1 k
  exact hK (u k) _ (fun p => isWithin_mono hσ hδ.1.le hδ.2.le (hΛ () (u k) l p _)) hl hn hA
    (hΛr _ (hS.1 k)).1 (right_ne_zero_of_smul hk)

end BareCurves
