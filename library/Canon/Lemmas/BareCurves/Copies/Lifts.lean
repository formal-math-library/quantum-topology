/-
Lemmas only: closed curves in two copies of a symplectic manifold.
-/
import Canon.Lemmas.BareCurves.Copies.TwoCopies
import Canon.Lemmas.BareCurves.Value.AreaClass
import Canon.Lemmas.BareCurves.Value.Local
import Canon.Lemmas.BareCurves.Value.Retracts

/-!
# Closed curves in two copies of a symplectic manifold

A closed curve with `D` components has `2 ^ D` lifts to two copies of the manifold: a copy may be
chosen for each component.  So the value of a function of such curves is multiplied by `2 ^ D`.

## Main definitions

* `BareCurves.lift`: the lifts of a closed curve to two copies.

## Main result

* `BareCurves.IsValue.eq_two_pow_smul`: **values in two copies**.
-/

open AlgebraicTopology Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M M' : Type} [IsEmpty M] {i : M → X} {i' : M' → X ⊕ X}

/-- The lift of the closed curve `u` to two copies of the manifold; the function `c` chooses a copy
for each component. -/
def lift (i' : M' → X ⊕ X) (u : BareMap (range i)) (c : ConnectedComponents u.carrier → Bool) :
    BareMap (range i') where
  carrier := u.carrier
  toFun p := bif c p then .inl (u.toFun p) else .inr (u.toFun p)
  continuous_toFun := by
    have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
    have h : Continuous fun q : Bool × X => (bif q.1 then .inl q.2 else .inr q.2 : X ⊕ X) := by
      refine continuous_prod_of_discrete_left.2 ?_
      rintro (_ | _)
      exacts [continuous_inr, continuous_inl]
    exact h.comp ((continuous_of_discreteTopology.comp ConnectedComponents.continuous_coe).prodMk
      u.continuous_toFun)
  mapsTo_boundary p hp := by
    obtain ⟨m, -⟩ := u.mapsTo_boundary hp
    exact isEmptyElim m
  isBare p := by
    obtain ⟨q, hq, hne⟩ := u.isBare p
    refine ⟨q, hq, fun h => hne ?_⟩
    rw [ConnectedComponents.coe_eq_coe'.2 hq] at h
    cases hc : c p <;> simpa [hc] using h

variable {u : BareMap (range i)} {c c' : ConnectedComponents u.carrier → Bool}

theorem lift_apply (p : u.carrier) :
    (lift i' u c).toFun p = bif c p then .inl (u.toFun p) else .inr (u.toFun p) :=
  rfl

theorem elim_lift (p : u.carrier) : Sum.elim id id ((lift i' u c).toFun p) = u.toFun p := by
  rw [lift_apply]
  cases c p <;> rfl

/-- The lifts of an injective curve are different. -/
theorem eq_of_isIsomorphic_lift (hu : Injective u.toFun) {v : BareMap (range i')}
    (hc : v.IsIsomorphic (lift i' u c)) (hc' : v.IsIsomorphic (lift i' u c')) : c = c' := by
  obtain ⟨(e : v.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier), -, he⟩ := hc
  obtain ⟨(e' : v.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier), -, he'⟩ := hc'
  funext x
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe x
  obtain ⟨p, rfl⟩ := e.surjective q
  have h1 : (lift i' u c).toFun (e p) = (lift i' u c').toFun (e' p) :=
    congrFun (he.trans he'.symm) p
  have h2 : e p = e' p := hu ((elim_lift (e p)).symm.trans
    ((congrArg (Sum.elim id id) h1).trans (elim_lift (e' p))))
  rw [← h2, lift_apply, lift_apply] at h1
  cases h3 : c (e p) <;> cases h4 : c' (e p) <;> simp_all

variable [IsEmpty M'] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ' : SymplecticForm 𝓘(ℝ, E) (X ⊕ X)}
  {J' : EndoField E (X ⊕ X)} {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
  (h : IsLocalCopy σ' J' σ J (Sum.elim id id))

theorem push_lift : h.push (lift i' u c) = u := by
  have h1 : Sum.elim id id ∘ (lift i' u c).toFun = u.toFun := funext (elim_lift (i' := i') (c := c))
  obtain ⟨S, f, hf, hL, hb⟩ := u
  simp only [IsLocalCopy.push, h1]
  rfl

/-- A curve in two copies is a lift of its image. -/
theorem exists_isIsomorphic_lift {v : BareMap (range i')} (hv : (h.push v).IsIsomorphic u) :
    ∃ c, v.IsIsomorphic (lift i' u c) := by
  obtain ⟨(e : v.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier), he, hev⟩ := hv
  have h1 : Continuous (Sum.isLeft : X ⊕ X → Bool) :=
    continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩
  have h2 := h1.comp (v.continuous_toFun.comp e.symm.continuous)
  refine ⟨h2.connectedComponentsLift, e, he, funext fun p => ?_⟩
  have h3 : u.toFun (e p) = Sum.elim id id (v.toFun p) := congrFun hev p
  refine (lift_apply (i' := i') (e p)).trans ?_
  rw [h2.connectedComponentsLift_apply_coe, comp_apply, comp_apply, e.symm_apply_apply, h3]
  cases v.toFun p <;> rfl

variable [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] {o' : Orientation (𝓡 3) M'}
  {closes' : C(Circle, OrientedFrameBundle o') → Prop} {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- **Values in two copies**: if the curves have `D` components, the value of a function is
multiplied by `2 ^ D`. -/
theorem IsValue.eq_two_pow_smul (h₁ : IsAdmissiblePath closes σ (fun _ => J) i)
    (h₂ : IsAdmissiblePath closes' σ' (fun _ => J') i') {a : ℝ} {n : ℤ} {D : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hD : ∀ (u : BareMap (range i)) (J₁ : u.carrier → EndoField E X),
      (∀ q, IsWithin σ J ε (u.toFun q) (J₁ q (u.toFun q)) (J (u.toFun q))) → u.IsHolomorphic J₁ →
        n ≤ eulerCharacteristic u.carrier → area u σ = a →
          Nat.card (ConnectedComponents u.carrier) = D) {f : BareMap (range i) → V} {x x' : V}
    (hx : IsValue closes (areaClass σ a) n σ J f x)
    (hx' : IsValue (i := i') closes' (areaClass σ' a) n σ' J' (fun u => f (h.push u)) x') :
    x' = (2 : ℚ) ^ D • x := by
  classical
  obtain ⟨W, _, _, _, w, hw⟩ := h₁.exists_isSmoothEmbedding
  obtain ⟨W', _, _, _, w', hw'⟩ := h₂.exists_isSmoothEmbedding
  have hA {u : BareMap (range i)} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) :=
    exists_mem_areaClass_iff (σ := σ) (fun _ _ h3 h4 _ h5 h6 =>
      area_eq_of_isSmoothEmbedding hw h₁.isLagrangianEmbedding h3 h4 h5 h6) a hu
  have hA' {u : BareMap (range i')} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) :=
    exists_mem_areaClass_iff (σ := σ') (fun _ _ h3 h4 _ h5 h6 =>
      area_eq_of_isSmoothEmbedding hw' h₂.isLagrangianEmbedding h3 h4 h5 h6) a hu
  -- a small regular perturbation, and the one that is pulled back
  obtain ⟨δ, ⟨⟨⟨Λ, hΛ, hr⟩, hx⟩, -, hx'⟩, hδ⟩ := ((hx.and hx').and (Ioo_mem_nhdsGT hε)).exists
  obtain ⟨Λ', hΛ', hu'⟩ := h.exists_family (closes := closes) (i' := i') (closes' := closes') Λ
  obtain ⟨⟨m, u, hu⟩, hx⟩ := hx Λ hΛ hr
  choose w hw using fun k => (hr (u k) (hu.1 k)).2
  have hmem (v : BareMap (range i')) : v ∈ Λ'.solutions (areaClass σ' a) n () ↔
      h.push v ∈ Λ.solutions (areaClass σ a) n () := by
    refine and_congr_left' (hu' v).1 |>.trans (and_congr_right fun ⟨k, hk⟩ => and_congr_right' ?_)
    have h3 := (h.contMDiff_push_iff (i := i)).1 hk.1
    rw [hA' h3, hA hk.1, h.area_push h3]
  have hr' : IsRegularFor closes' (areaClass σ' a) n Λ' := fun v hv => by
    obtain ⟨h3, c, hc⟩ := hr _ ((hmem v).1 hv)
    exact ⟨h.isClean_of_push h3, c, (hu' v).2 c hc⟩
  -- the lifts of its solutions
  have hfin (k) : Fintype (ConnectedComponents (u k).carrier) :=
    have := (StatementNotions.CurveArea.eulerCharacteristic_le_two_mul_card (u k).carrier).1
    .ofFinite _
  let e := Fintype.equivFin (Σ k, ConnectedComponents (u k).carrier → Bool)
  let s (z : Σ k, ConnectedComponents (u k).carrier → Bool) := lift i' (u z.1) z.2
  have hs (z) : h.push (s z) = u z.1 := push_lift h
  have hlist : IsListFor (Λ'.solutions (areaClass σ' a) n ()) fun j => s (e.symm j) := by
    refine ⟨fun j => (hmem _).2 (hs _ ▸ hu.1 _), fun v hv => ?_⟩
    obtain ⟨k, hk, hk'⟩ := hu.2 _ ((hmem v).1 hv)
    obtain ⟨c, hc⟩ := exists_isIsomorphic_lift h hk
    refine ⟨e ⟨k, c⟩, ?_, fun j hj => e.symm_apply_eq.1 ?_⟩
    · show v.IsIsomorphic (s (e.symm (e ⟨k, c⟩)))
      rwa [e.symm_apply_apply]
    replace hj : v.IsIsomorphic (s (e.symm j)) := hj
    generalize e.symm j = z at hj ⊢
    obtain ⟨k', c'⟩ := z
    have h3 : (h.push v).IsIsomorphic (h.push (i := i) (s ⟨k', c'⟩)) :=
      hj.imp fun _ h4 => ⟨h4.1, congrArg (Sum.elim id id ∘ ·) h4.2⟩
    rw [hs] at h3
    obtain rfl := hk' k' h3
    exact congrArg (Sigma.mk k') (eq_of_isIsomorphic_lift (hr _ (hu.1 k')).1.2.1 hj hc)
  rw [← (hx' Λ' (hΛ' δ hΛ) hr').2 _ _ (fun j => w (e.symm j).1) hlist fun j =>
    (hu' _).2 _ (hs _ ▸ hw _), ← hx m u w hu hw]
  simp only [hs]
  rw [e.symm.sum_comp fun z : Σ k, ConnectedComponents (u k).carrier → Bool => w z.1 • f (u z.1),
    Fintype.sum_sigma, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨⟨j, hj⟩, h3, h4⟩ := hu.1 k
  have h5 := hD (u k) _ (fun q => isWithin_mono (h₁.isTamed 0) hδ.1.le hδ.2.le
    (hΛ () (u k) j q _)) hj h3 ((hA hj.1).1 h4)
  refine Finset.sum_const (w k • f (u k)) |>.trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, ← Nat.card_eq_fintype_card, h5,
    ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, Nat.cast_ofNat]

end BareCurves
