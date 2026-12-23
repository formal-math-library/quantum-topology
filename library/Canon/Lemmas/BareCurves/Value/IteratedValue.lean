/-
The value of a function of curves in two disjoint parts, one part after the other.
-/
import Canon.Lemmas.BareCurves.NearbyClass
import Canon.Lemmas.BareCurves.Value.AreaClass
import Canon.Lemmas.BareCurves.Value.BraneUnique
import Canon.Lemmas.BareCurves.Value.CurveSum
import Canon.Lemmas.BareCurves.Value.EmptyCurve
import Canon.Lemmas.BareCurves.Value.ExtendFamily
import Canon.Lemmas.BareCurves.Value.SelectFamily
import Canon.Lemmas.BareCurves.Value.SplitValue

/-!
# Iterated values

The curves of a manifold that consists of two open parts are disjoint unions of curves in both
parts.  So the value of a function of curves is a sum of iterated values: first the curves in one of
the parts are counted for a given curve in the other one.

## Main result

* `BareCurves.IsValue.eq_sum_of_isCompl`: the value is a sum of iterated values.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X} {i : M → X}

section List

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X' : Type} [TopologicalSpace X']
  [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X'] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] {o' : Orientation (𝓡 3) M'}
  {closes' : C(Circle, OrientedFrameBundle o') → Prop} {σ' : SymplecticForm 𝓘(ℝ, E') X'}
  {J' : EndoField E' X'} {i' : M' → X'} {φ : X' → X} {ψ : M' → M}

/-- The solutions of an extended perturbation in the open part. -/
theorem IsOpenPart.isListFor_extendFamily [CompleteSpace E]
    (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ) {hc : IsClosed (range φ)}
    {hJ : IsAlmostComplexStructure J} {hσ : σ.IsTamed J}
    (hclass : ∀ u v : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun → ∀ A, HasClass (range i) u.toFun A →
        HasClass (range i) v.toFun A → area u σ = area v σ) {a : ℝ} {n : ℤ}
    {Λ : StaticFamily σ' J' (range i')} {m : ℕ} {u : Fin m → BareMap (range i')}
    (hu : IsListFor (Λ.solutions (areaClass σ' a) n ()) u) :
    IsListFor {u | (∃ k, u.IsHolomorphic ((h.extendFamily hc hJ hσ Λ).branch () u k)) ∧
      n ≤ eulerCharacteristic u.carrier ∧ area u σ = a ∧ ∀ p, u.toFun p ∈ range φ}
        fun k => h.push (u k) := by
  have hφ (u : BareMap (range i')) (p) : (h.push u).toFun p ∈ range φ := ⟨_, rfl⟩
  have h1 {u : BareMap (range i')} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun) :
      (∃ A ∈ areaClass σ' a, HasClass (range i') u.toFun A) ↔ area u σ' = a :=
    BareCurves.exists_mem_areaClass_iff (fun _ _ hu hv _ => h.area_eq hclass hu hv) a hu
  refine ⟨fun k => ?_, fun v ⟨⟨k, hk⟩, hn, ha, hv⟩ => ?_⟩
  · obtain ⟨⟨j, hj⟩, hn, hA⟩ := hu.1 k
    refine ⟨⟨j, (h.isHolomorphic_extendFamily_iff (hφ _) j).2 ?_⟩, hn,
      (h.area_push hj.1).trans ((h1 hj.1).1 hA), hφ _⟩
    rwa [h.pull_push]
  · have h2 := (h.isHolomorphic_extendFamily_iff hv k).1 hk
    obtain ⟨j, hj, hj'⟩ := hu.2 (h.pull v hv) ⟨⟨k, h2⟩, hn, (h1 h2.1).2 <| by
      rw [← h.area_push h2.1, h.push_pull, ha]⟩
    rw [← h.push_pull hv]
    exact ⟨j, h.isIsomorphic_push_iff.2 hj, fun j' h3 => hj' j' (h.isIsomorphic_push_iff.1 h3)⟩

end List

variable {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {X₁ : Type} [TopologicalSpace X₁]
  [ChartedSpace E₁ X₁] [IsManifold 𝓘(ℝ, E₁) ∞ X₁] {M₁ : Type} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁] {o₁ : Orientation (𝓡 3) M₁}
  {closes₁ : C(Circle, OrientedFrameBundle o₁) → Prop} {σ₁ : SymplecticForm 𝓘(ℝ, E₁) X₁}
  {J₁ : EndoField E₁ X₁} {i₁ : M₁ → X₁} {φ₁ : X₁ → X} {ψ₁ : M₁ → M}
  {E₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {X₂ : Type} [TopologicalSpace X₂]
  [ChartedSpace E₂ X₂] [IsManifold 𝓘(ℝ, E₂) ∞ X₂] {M₂ : Type} [TopologicalSpace M₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] [IsManifold (𝓡 3) ∞ M₂] {o₂ : Orientation (𝓡 3) M₂}
  {closes₂ : C(Circle, OrientedFrameBundle o₂) → Prop} {σ₂ : SymplecticForm 𝓘(ℝ, E₂) X₂}
  {J₂ : EndoField E₂ X₂} {i₂ : M₂ → X₂} {φ₂ : X₂ → X} {ψ₂ : M₂ → M}
  {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- **Iterated values**: let the manifold consist of two open parts, and let the curves of area `a`
consist of a curve in the first part, whose area is one of finitely many numbers `b k`, and of one
in the second part.  Then the value of a function of the curves of area `a` is a sum over `k`: first
take the values for the curves in the second part, and then the value `y k` of these values for the
curves in the first part.  Here `P` is a property that all curves have that are holomorphic for
structures near `J`. -/
theorem IsValue.eq_sum_of_isCompl [FiniteDimensional ℝ E] [CompleteSpace E₂] [T4Space X]
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hi : IsClosedEmbedding i)
    (hclass : ∀ u v : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun → ∀ A, HasClass (range i) u.toFun A →
        HasClass (range i) v.toFun A → area u σ = area v σ)
    (g₁ : IsOpenPart closes₁ σ₁ J₁ i₁ closes σ J i φ₁ ψ₁)
    (g₂ : IsOpenPart closes₂ σ₂ J₂ i₂ closes σ J i φ₂ ψ₂) (hφ : IsCompl (range φ₁) (range φ₂))
    {κ : Type*} [Fintype κ] [Nonempty κ] {a : ℝ} {b : κ → ℝ} (hb : Injective b) {n n' : ℤ} {ε : ℝ}
    (hε : 0 < ε) {P : BareMap (range i) → Prop}
    (hP : ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) →
        u.IsHolomorphic J' → P u) (hP' : ∀ u, P u → IsNearlyHolomorphic σ J u)
    (h : ∀ u v, P u → P v → (∀ p, u.toFun p ∈ range φ₁) → (∀ p, v.toFun p ∈ range φ₂) →
      area u σ + area v σ = a →
        n ≤ eulerCharacteristic u.carrier + eulerCharacteristic v.carrier →
          ∃ k, area u σ = b k ∧ n' ≤ eulerCharacteristic u.carrier ∧
            n' ≤ eulerCharacteristic v.carrier) {f : BareMap (range i) → V}
    (hf : ∀ u : BareMap (range i), eulerCharacteristic u.carrier < n → f u = 0)
    {f₂ : κ → BareMap (range i) → BareMap (range i) → V} {f₁ : κ → BareMap (range i) → V}
    (hf₂ : ∀ k u v, P (u.sum v) → IsClean E (u.sum v) → IsEdgeHolomorphic J (u.sum v).toFun →
      (∀ p, u.toFun p ∈ range φ₁) → (∀ p, v.toFun p ∈ range φ₂) → area u σ = b k →
        area v σ = a - b k → f (u.sum v) = f₂ k u v) {x : V} {y : κ → V}
    (hx : IsValue closes (areaClass σ a) n σ J f x)
    (h₂ : ∀ k u, ∀ᶠ m in atBot, IsValue closes₂ (areaClass σ₂ (a - b k)) m σ₂ J₂
      (fun v => f₂ k u (g₂.push v)) (f₁ k u))
    (h₁ : ∀ k, IsValue closes₁ (areaClass σ₁ (b k)) n' σ₁ J₁ (fun u => f₁ k (g₁.push u)) (y k)) :
    x = ∑ k, y k := by
  classical
  have hc₁ : IsClosed (range φ₁) := by
    rw [← isOpen_compl_iff, hφ.compl_eq]
    exact g₂.isOpenEmbedding.isOpen_range
  have hc₂ : IsClosed (range φ₂) := by
    rw [← isOpen_compl_iff, hφ.symm.compl_eq]
    exact g₁.isOpenEmbedding.isOpen_range
  have hU : IsClopen (range φ₁) := ⟨hc₁, g₁.isOpenEmbedding.isOpen_range⟩
  -- a perturbation in the first part, for each area
  obtain ⟨δ, ⟨⟨-, hx⟩, h₁⟩, hδ⟩ :=
    ((hx.and (eventually_all.2 h₁)).and (Ioo_mem_nhdsGT hε)).exists
  choose Λ₁ hΛ₁ hr₁ using fun k => (h₁ k).1
  choose l₁ u₁ hu₁ using fun k => ((h₁ k).2 (Λ₁ k) (hΛ₁ k) (hr₁ k)).1
  choose w₁ hw₁ using fun k j => (hr₁ k _ ((hu₁ k).1 j)).2
  have hs₁ (k) := ((h₁ k).2 (Λ₁ k) (hΛ₁ k) (hr₁ k)).2 _ _ _ (hu₁ k) (hw₁ k)
  -- a smaller one in the second part
  obtain ⟨m, h₂, hm⟩ := ((eventually_all.2 fun k => (h₂ k (emptyMap _)).and
    (eventually_all.2 fun j => h₂ k (g₁.push (u₁ k j)))).and (eventually_le_atBot n')).exists
  obtain ⟨δ₂, h₂, hδ₂⟩ := ((eventually_all.2 fun k => (h₂ k).1.and (eventually_all.2 (h₂ k).2)).and
    (Ioo_mem_nhdsGT hδ.1)).exists
  choose Λ₂ hΛ₂ hr₂ using fun k => (h₂ k).1.1
  choose l₂ u₂ hu₂ using fun k => ((h₂ k).1.2 (Λ₂ k) (hΛ₂ k) (hr₂ k)).1
  choose w₂ hw₂ using fun k j => (hr₂ k _ ((hu₂ k).1 j)).2
  have hs₂ (k j) := (((h₂ k).2 j).2 (Λ₂ k) (hΛ₂ k) (hr₂ k)).2 _ _ _ (hu₂ k) (hw₂ k)
  have hΛ₂' (k) : (Λ₂ k).IsSmall δ := fun t u j p x =>
    isWithin_mono (g₂.isTamed hσ) hδ₂.1.le hδ₂.2.le (hΛ₂ k t u j p x)
  -- both of them on the whole manifold
  let Γ₁ (k) := g₁.extendFamily hc₁ hJ hσ (Λ₁ k)
  let Γ₂ (k) := g₂.extendFamily hc₂ hJ hσ (Λ₂ k)
  have hΓ₁ (k) : (Γ₁ k).IsSmall δ := g₁.isSmall_extendFamily (hΛ₁ k)
  have hΓ₂ (k) : (Γ₂ k).IsSmall δ := g₂.isSmall_extendFamily (hΛ₂' k)
  have hv₁ (k) := g₁.isListFor_extendFamily (hc := hc₁) (hJ := hJ) (hσ := hσ) hclass (hu₁ k)
  have hv₂ (k) := g₂.isListFor_extendFamily (hc := hc₂) (hJ := hJ) (hσ := hσ) hclass (hu₂ k)
  have hn {Λ : StaticFamily σ J (range i)} (hΛ : Λ.IsSmall δ) {u v : BareMap (range i)}
      (hvu : v.IsIsomorphic u) (hu : ∃ k, u.IsHolomorphic (Λ.branch () u k)) : P v := by
    obtain ⟨e, he, h3⟩ := hvu
    obtain ⟨k, hk⟩ := hu
    refine hP v _ (fun p => isWithin_mono hσ hδ.1.le hδ.2.le ?_)
      (hk.comp he h3 (Λ.comp_self () u k))
    exact hΛ () u k (e p) _
  have hφ₁ (u : BareMap (range i₁)) (p) : (g₁.push u).toFun p ∈ range φ₁ := ⟨_, rfl⟩
  have hφ₂ (u : BareMap (range i₂)) (p) : (g₂.push u).toFun p ∈ range φ₂ := ⟨_, rfl⟩
  have hw₁' (k j) (v : BareMap (range i)) (hv : v.IsIsomorphic (g₁.push (u₁ k j))) :
      HasWeight closes (Γ₁ k) () v (w₁ k j) := by
    refine (g₁.hasWeight_extendFamily (hφ₁ _) ?_).of_isIsomorphic hσ
      (hP' _ (hn (hΓ₁ k) hv ((hv₁ k).1 j).1)) hv
    rw [g₁.pull_push]
    exact hw₁ k j
  have hw₂' (k j) (v : BareMap (range i)) (hv : v.IsIsomorphic (g₂.push (u₂ k j))) :
      HasWeight closes (Γ₂ k) () v (w₂ k j) := by
    refine (g₂.hasWeight_extendFamily (hφ₂ _) ?_).of_isIsomorphic hσ
      (hP' _ (hn (hΓ₂ k) hv ((hv₂ k).1 j).1)) hv
    rw [g₂.pull_push]
    exact hw₂ k j
  -- one perturbation for all areas
  let C (S : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 → Prop) : κ :=
    if h : ∃ k, ∃ A ∈ areaClass σ (b k), S A then h.choose else Classical.arbitrary κ
  let c (w : BareMap (range i)) : κ := C fun A => HasClass (range i) (partIn w hU).toFun A
  have hc (u P) : ∀ᶠ q in nearly σ J u P, c q.1 = c u := by
    filter_upwards [eventually_partIn hU (fun p => Finset.mem_preimage) (eventually_hasClass hi
      (partIn u hU) (P.preimage Subtype.val Subtype.val_injective.injOn)) isOpen_univ
        (subset_univ _)] with q ⟨ψ, h3, _⟩
    exact congrArg C (funext fun A => propext (h3 A))
  have hck {w : BareMap (range i)} (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w.toFun) {k}
      (hk : area (partIn w hU) σ = b k) : c w = k := by
    have h3 (k) := exists_mem_areaClass_iff hclass (b k) (u := partIn w hU)
      (hw.comp contMDiff_subtype_val)
    have h4 : ∃ k, ∃ A ∈ areaClass σ (b k), HasClass (range i) (partIn w hU).toFun A :=
      ⟨k, (h3 k).2 hk⟩
    have h5 : c w = h4.choose := dif_pos h4
    exact h5.trans (hb (((h3 _).1 h4.choose_spec).symm.trans hk))
  let Λ := selectFamily (fun k => splitFamily hJ hσ hU (Γ₁ k) (Γ₂ k)) c hc
  have hΛ : Λ.IsSmall δ := isSmall_selectFamily fun k => isSmall_splitFamily (hΓ₁ k) (hΓ₂ k)
  have hU' {u : BareMap (range i₂)} (p) : (g₂.push u).toFun p ∉ range φ₁ := fun h =>
    disjoint_right.1 hφ.disjoint (hφ₂ u p) h
  let s (z : Σ k, Fin (l₁ k) × Fin (l₂ k)) : BareMap (range i) :=
    (g₁.push (u₁ z.1 z.2.1)).sum (g₂.push (u₂ z.1 z.2.2))
  have hsU (z) : (g₁.push (u₁ z.1 z.2.1)).IsIsomorphic (partIn (s z) hU) :=
    isIsomorphic_partIn_sum hU (hφ₁ _) hU'
  have hsU' (z) : (g₂.push (u₂ z.1 z.2.2)).IsIsomorphic (partIn (s z) hU.compl) :=
    (isIsomorphic_partIn_sum hU.compl hU' fun p hp => hp (hφ₁ _ p)).trans
      (isIsomorphic_partIn (isIsomorphic_sum_comm _ _) _)
  have hiso {u v : BareMap (range i)} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
      (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) (h : u.IsIsomorphic v) : area u σ = area v σ := by
    obtain ⟨A, hA, -⟩ := existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary
    exact hclass u v hu hv A hA (((invariants_eq_of_isIsomorphic h).2 A).1 hA)
  have hrefl (u : BareMap (range i)) : u.IsIsomorphic u :=
    ⟨.refl _ _ _, BorderedRiemannSurface.isBiholomorphism_refl, rfl⟩
  have hsm₁ (k j) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (g₁.push (u₁ k j)).toFun :=
    ((hv₁ k).1 j).1.choose_spec.1
  have hsm₂ (k j) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (g₂.push (u₂ k j)).toFun :=
    ((hv₂ k).1 j).1.choose_spec.1
  have hsm (z) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (s z).toFun := (hsm₁ _ _).sumElim (hsm₂ _ _)
  have hsp {u : BareMap (range i)} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) {U : Set X}
      (hU : IsClopen U) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (partIn u hU).toFun :=
    hu.comp contMDiff_subtype_val
  have hcs (z) : c (s z) = z.1 := hck (hsm z) <|
    (hiso (hsm₁ _ _) (hsp (hsm z) hU) (hsU z)).symm.trans ((hv₁ _).1 _).2.2.1
  have hsw {w : BareMap (range i)} {k} (hk : c w = k) {j j'}
      (h3 : (partIn w hU).IsIsomorphic (g₁.push (u₁ k j)))
      (h4 : (partIn w hU.compl).IsIsomorphic (g₂.push (u₂ k j'))) :
      HasWeight closes Λ () w (w₁ k j * w₂ k j') := by
    subst hk
    exact hasWeight_selectFamily (hasWeight_splitFamily hJ hσ hU (hw₁' _ _ _ h3) (hw₂' _ _ _ h4))
  have hsw' (z) : HasWeight closes Λ () (s z) (w₁ z.1 z.2.1 * w₂ z.1 z.2.2) :=
    hsw (hcs z) (hsU z).symm (hsU' z).symm
  -- the solutions of this perturbation
  have hpart (w) (hw : w ∈ Λ.solutions (areaClass σ a) n ()) :
      ∃ z : Σ k, Fin (l₁ k) × Fin (l₂ k), c w = z.1 ∧
        (∀ j, (partIn w hU).IsIsomorphic (g₁.push (u₁ z.1 j)) ↔ j = z.2.1) ∧
          ∀ j, (partIn w hU.compl).IsIsomorphic (g₂.push (u₂ z.1 j)) ↔ j = z.2.2 := by
    obtain ⟨h3, h4, h5⟩ := hw
    have h6 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w.toFun := h3.choose_spec.1
    have h7 := isIsomorphic_sum_partIn w hU
    have h8 : area (partIn w hU) σ + area (partIn w hU.compl) σ = a := by
      rw [← area_sum (hsp h6 hU) (hsp h6 hU.compl),
        ← hiso h6 ((hsp h6 hU).sumElim (hsp h6 hU.compl)) h7]
      exact (exists_mem_areaClass_iff hclass a h6).1 h5
    have h9 (p) : (partIn w hU.compl).toFun p ∈ range φ₂ := hφ.compl_eq ▸ p.2
    obtain ⟨k', h3⟩ := exists_isHolomorphic_selectFamily_iff.1 h3
    obtain ⟨h10, h10'⟩ := (isHolomorphic_splitFamily_iff k').1 h3
    obtain ⟨k, hk, hk₁, hk₂⟩ := h _ _ (hn (hΓ₁ _) (hrefl _) ⟨_, h10⟩)
      (hn (hΓ₂ _) (hrefl _) ⟨_, h10'⟩) (fun p => p.2) h9 h8 <| h4.trans_eq <|
        (invariants_eq_of_isIsomorphic h7).1.trans (eulerCharacteristic_sum _ _)
    have hck' := hck h6 hk
    obtain ⟨j₁, h11, h12⟩ := (hv₁ k).2 (partIn w hU) ⟨hck' ▸ ⟨_, h10⟩, hk₁, hk, fun p => p.2⟩
    obtain ⟨j₂, h13, h14⟩ := (hv₂ k).2 (partIn w hU.compl)
      ⟨hck' ▸ ⟨_, h10'⟩, hm.trans hk₂, by rw [← h8, hk, add_sub_cancel_left], h9⟩
    exact ⟨⟨k, j₁, j₂⟩, hck', fun j => ⟨h12 j, fun h => h ▸ h11⟩,
      fun j => ⟨h14 j, fun h => h ▸ h13⟩⟩
  have hr : IsRegularFor closes (areaClass σ a) n Λ := fun w hw => by
    obtain ⟨z, h3, h4, h5⟩ := hpart w hw
    refine ⟨isClean_of_partIn (hU := hU) hw.1.choose_spec.1 ?_ ?_, _,
      hsw h3 ((h4 _).2 rfl) ((h5 _).2 rfl)⟩
    · exact (g₁.isClean_push (hr₁ _ _ ((hu₁ _).1 _)).1).of_isIsomorphic ((h4 _).2 rfl)
    · exact (g₂.isClean_push (hr₂ _ _ ((hu₂ _).1 _)).1).of_isIsomorphic ((h5 _).2 rfl)
  have hsa (z) (m) (hm : m ≤ eulerCharacteristic (s z).carrier) :
      s z ∈ Λ.solutions (areaClass σ a) m () := by
    obtain ⟨-, -, -, h3, -⟩ := hsw' z
    refine ⟨h3, hm, (exists_mem_areaClass_iff hclass a (hsm z)).2 ?_⟩
    rw [area_sum (hsm₁ _ _) (hsm₂ _ _), ((hv₁ _).1 _).2.2.1, ((hv₂ _).1 _).2.2.1,
      add_sub_cancel]
  let Q : Finset (Σ k, Fin (l₁ k) × Fin (l₂ k)) := {z | n ≤ eulerCharacteristic (s z).carrier}
  have hQ (z) : z ∈ Q ↔ n ≤ eulerCharacteristic (s z).carrier := by simp [Q]
  have hlist : IsListFor (Λ.solutions (areaClass σ a) n ()) fun j => s (Q.equivFin.symm j) := by
    refine ⟨fun j => hsa _ _ ((hQ _).1 (Q.equivFin.symm j).2), fun w hw => ?_⟩
    obtain ⟨z, h3, h4, h5⟩ := hpart w hw
    have h6 : w.IsIsomorphic (s z) := (isIsomorphic_sum_partIn w hU).trans
      (isIsomorphic_sum ((h4 _).2 rfl) ((h5 _).2 rfl))
    have h7 : z ∈ Q := (hQ z).2 ((invariants_eq_of_isIsomorphic h6).1 ▸ hw.2.1)
    refine ⟨Q.equivFin ⟨z, h7⟩, by simpa using h6, fun j hj => ?_⟩
    refine Q.equivFin.symm_apply_eq.1 (Subtype.ext ?_)
    have h8 := (isIsomorphic_partIn hj hU).trans (hsU _).symm
    have h9 := (isIsomorphic_partIn hj hU.compl).trans (hsU' _).symm
    have h10 := hck hw.1.choose_spec.1
      ((hiso (hsp hw.1.choose_spec.1 hU) (hsm₁ _ _) h8).trans ((hv₁ _).1 _).2.2.1)
    generalize (Q.equivFin.symm j).1 = z' at h8 h9 h10
    obtain ⟨k, j₁, j₂⟩ := z
    obtain ⟨k', j₁', j₂'⟩ := z'
    obtain rfl : k = k' := h3.symm.trans h10
    obtain rfl : j₁' = j₁ := (h4 _).1 h8
    obtain rfl : j₂' = j₂ := (h5 _).1 h9
    rfl
  have hfs (z) : f (s z) = f₂ z.1 (g₁.push (u₁ z.1 z.2.1)) (g₂.push (u₂ z.1 z.2.2)) := by
    have h3 := hsa z _ le_rfl
    refine hf₂ _ _ _ (hn hΛ (hrefl _) h3.1) ?_
      (isEdgeHolomorphic_of_mem_solutions (fun _ _ => rfl) h3) (hφ₁ _) (hφ₂ _)
      ((hv₁ _).1 _).2.2.1 ((hv₂ _).1 _).2.2.1
    exact isClean_sum (g₁.isClean_push (hr₁ _ _ ((hu₁ _).1 _)).1)
      (g₂.isClean_push (hr₂ _ _ ((hu₂ _).1 _)).1) fun p q h => hU' q (h ▸ hφ₁ _ p)
  rw [← (hx Λ hΛ hr).2 _ _ _ hlist fun j => hsw' _,
    Q.equivFin.symm.sum_comp fun q : Q => (w₁ q.1.1 q.1.2.1 * w₂ q.1.1 q.1.2.2) • f (s q.1),
    Q.sum_coe_sort fun z => (w₁ z.1 z.2.1 * w₂ z.1 z.2.2) • f (s z), Finset.sum_filter_of_ne
      fun z _ h => not_lt.1 fun h3 => h (by rw [hf _ h3, smul_zero]), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hs₁ k, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Eq.trans ?_ (congrArg (w₁ k j • ·) (hs₂ k j))
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j' _ => by rw [hfs, smul_smul]

end BareCurves
