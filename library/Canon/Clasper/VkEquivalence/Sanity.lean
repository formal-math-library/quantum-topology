/-
Tests for `V_k`-equivalence.
-/
import Canon.Clasper.VkEquivalence
import Canon.Clasper.TypeInvariant.Sanity

/-!
# Tests for `V_k`-equivalence

Two links are `V_k`-equivalent exactly when no invariant of type `k` tells them apart, and
exactly when the difference of their classes lies in the term `J_{k+1}(γ)` of the filtration
based at the first of them, which is `Clasper.Link.VEquivalent`.  `V_k`-equivalence is an
equivalence relation, coarser than equivalence of links and finer than homotopy, and it becomes
finer as `k` grows.  The two circles lying apart and the Hopf link are `V_0`-equivalent and not
`V_1`-equivalent.
-/

namespace Clasper

open scoped Manifold ContDiff
open Set Module

universe uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c k : ℕ} {P : Fin a × Bool → M}

namespace Link

/-! ### Invariants of type `k` and the filtration with a base link -/

/-- **Two links are `V_k`-equivalent exactly when every invariant of type `k` takes the same
value on them**, whatever its abelian group of values. -/
theorem isVkEquivalent_iff_forall_isTypeInvariant (o : Manifold.Orientation I M) (k : ℕ)
    (γ γ' : Link I M P c) :
    IsVkEquivalent o k γ γ' ↔ ∀ (G : Type uM) [AddCommGroup G]
      (f : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))) →+ G),
      IsTypeInvariant o k f →
        f (FreeAbelianGroup.of (Quot.mk _ γ)) = f (FreeAbelianGroup.of (Quot.mk _ γ')) := by
  constructor
  · intro h G _ f hf
    have h0 := hf _ h
    rwa [map_sub, sub_eq_zero] at h0
  · intro h
    have h1 := h _ (QuotientAddGroup.mk' (⨆ γ₀ : Link I M P c, vassilievFiltration o γ₀ (k + 1)))
      (fun x hx => (QuotientAddGroup.eq_zero_iff x).2 hx)
    exact QuotientAddGroup.eq_iff_sub_mem.1 h1

/-- The filtration on the formal sums of all classes is the direct sum of the filtrations over
the homotopy classes of links, so `V_k`-equivalence is the relation `Clasper.Link.VEquivalent`:
the difference of the classes lies in the term `J_{k+1}(γ)` of the filtration based at `γ`. -/
theorem isVkEquivalent_iff_vEquivalent (o : Manifold.Orientation I M) (k : ℕ)
    (γ γ' : Link I M P c) : IsVkEquivalent o k γ γ' ↔ VEquivalent o k γ γ' :=
  sub_mem_iSup_vassilievFiltration_iff o k γ γ'

/-- The definition in the body of the source, with a base link `γ₀`: for links `γ` and `γ'` of
which the first is homotopic to `γ₀`, being `V_k`-equivalent means that the difference of their
classes lies in `J_{k+1}(γ₀)`. -/
theorem isVkEquivalent_iff_of_curveHomotopic (o : Manifold.Orientation I M) (k : ℕ)
    {γ₀ γ : Link I M P c} (γ' : Link I M P c) (h : CurveHomotopic γ.curves γ₀.curves) :
    IsVkEquivalent o k γ γ' ↔
      FreeAbelianGroup.of (Quot.mk _ γ) - FreeAbelianGroup.of (Quot.mk _ γ') ∈
        vassilievFiltration o γ₀ (k + 1) :=
  (isVkEquivalent_iff_vEquivalent o k γ γ').trans (vEquivalent_iff_of_curveHomotopic o k γ' h)

/-! ### An equivalence relation between equivalence and homotopy -/

/-- Every link is `V_k`-equivalent to itself. -/
theorem isVkEquivalent_refl (o : Manifold.Orientation I M) (k : ℕ) (γ : Link I M P c) :
    IsVkEquivalent o k γ γ := by
  unfold IsVkEquivalent
  rw [sub_self]
  exact zero_mem _

/-- `V_k`-equivalence is symmetric. -/
theorem IsVkEquivalent.symm {o : Manifold.Orientation I M} {γ γ' : Link I M P c}
    (h : IsVkEquivalent o k γ γ') : IsVkEquivalent o k γ' γ := by
  unfold IsVkEquivalent at h ⊢
  rw [← neg_sub]
  exact neg_mem h

/-- `V_k`-equivalence is transitive. -/
theorem IsVkEquivalent.trans {o : Manifold.Orientation I M} {γ γ' γ'' : Link I M P c}
    (h : IsVkEquivalent o k γ γ') (h' : IsVkEquivalent o k γ' γ'') : IsVkEquivalent o k γ γ'' := by
  unfold IsVkEquivalent at h h' ⊢
  rw [← sub_add_sub_cancel _ (FreeAbelianGroup.of (Quot.mk _ γ')) _]
  exact add_mem h h'

/-- Links are considered up to ambient isotopy: equivalent links are `V_k`-equivalent for
every `k`. -/
theorem Equivalent.isVkEquivalent {γ γ' : Link I M P c} (h : γ.Equivalent γ')
    (o : Manifold.Orientation I M) (k : ℕ) : IsVkEquivalent o k γ γ' :=
  (isVkEquivalent_iff_vEquivalent o k γ γ').2 (h.vEquivalent o k)

/-- `V_l`-equivalent links are `V_k`-equivalent for every `k ≤ l`: the filtration descends. -/
theorem IsVkEquivalent.of_le {o : Manifold.Orientation I M} {γ γ' : Link I M P c} {l : ℕ}
    (h : IsVkEquivalent o l γ γ') (hkl : k ≤ l) : IsVkEquivalent o k γ γ' := by
  have hle : (⨆ γ₀ : Link I M P c, vassilievFiltration o γ₀ (l + 1)) ≤
      ⨆ γ₀ : Link I M P c, vassilievFiltration o γ₀ (k + 1) :=
    iSup_mono fun γ₀ => antitone_nat_of_succ_le (fun n => vassilievFiltration_succ_le o γ₀ n)
      (Nat.succ_le_succ hkl)
  exact hle h

/-- `V_k`-equivalent links are homotopic relative to the end points. -/
theorem IsVkEquivalent.curveHomotopic {o : Manifold.Orientation I M} {γ γ' : Link I M P c}
    (h : IsVkEquivalent o k γ γ') : CurveHomotopic γ.curves γ'.curves :=
  ((isVkEquivalent_iff_vEquivalent o k γ γ').1 h).curveHomotopic

/-- `V_k`-equivalence does not depend on the orientation of the manifold. -/
theorem isVkEquivalent_neg_iff (o : Manifold.Orientation I M) (k : ℕ) (γ γ' : Link I M P c) :
    IsVkEquivalent (-o) k γ γ' ↔ IsVkEquivalent o k γ γ' := by
  rw [isVkEquivalent_iff_vEquivalent, isVkEquivalent_iff_vEquivalent, vEquivalent_neg_iff]

/-- If the manifold is not of dimension three there are no singular links with double points,
and `V_k`-equivalence is equivalence of links. -/
theorem isVkEquivalent_iff_equivalent_of_finrank_ne (o : Manifold.Orientation I M) (k : ℕ)
    (γ γ' : Link I M P c) (hdim : finrank ℝ E ≠ 3) : IsVkEquivalent o k γ γ' ↔ γ.Equivalent γ' :=
  (isVkEquivalent_iff_vEquivalent o k γ γ').trans
    (vEquivalent_iff_equivalent_of_finrank_ne o k γ γ' hdim)

/-! ### Examples -/

/-- A crossing change: the two resolutions of a singular link with one double point are
`V_0`-equivalent. -/
theorem isVkEquivalent_zero_of_isUnfolding {o : Manifold.Orientation I M}
    {F : (Fin 1 → ℝ) → CurveParam a c → M} {A B : Fin 1 → CurveParam a c}
    (h : vassilievFiltration.IsUnfolding o F A B) {γ γ' : Link I M P c}
    (hγ : γ.curves = F fun _ => 1) (hγ' : γ'.curves = F fun _ => -1) : IsVkEquivalent o 0 γ γ' :=
  (isVkEquivalent_iff_vEquivalent o 0 γ γ').2 (vEquivalent_zero_of_isUnfolding h hγ hγ')

/-- The unlink and the Hopf link.  The two circles `t ↦ (cos t, sin t, 0)` and
`t ↦ (3 + cos t, 0, sin t)` of Euclidean `3`-space, which lie apart, and the same circles with
the second one centred at `(1, 0, 0)`, which form the Hopf link, are `V_0`-equivalent: they are
the two resolutions `Vassiliev.crossingResolution` of two circles meeting in a point. -/
theorem isVkEquivalent_zero_unlink_hopfLink :
    IsVkEquivalent (Manifold.Orientation.euclidean 3) 0
      (Link.ofLink (Vassiliev.crossingResolution fun _ => true) :
        Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 2)
      (Link.ofLink (Vassiliev.crossingResolution fun _ => false)) :=
  (isVkEquivalent_iff_vEquivalent _ 0 _ _).2 linkingHom_circlesApart_sub_hopfCircles.1

/-- The unlink of two circles and the Hopf link are not `V_1`-equivalent: the linking number,
an invariant of type `1`, tells them apart. -/
theorem not_isVkEquivalent_one_unlink_hopfLink :
    ¬ IsVkEquivalent (Manifold.Orientation.euclidean 3) 1
      (Link.ofLink (Vassiliev.crossingResolution fun _ => true) :
        Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 2)
      (Link.ofLink (Vassiliev.crossingResolution fun _ => false)) := by
  intro h
  have h1 := (isVkEquivalent_iff_forall_isTypeInvariant _ 1 _ _).1 h ℤ linkingHom
    isTypeInvariant_one_linkingHom
  have h2 := linkingHom_circlesApart_sub_hopfCircles.2
  rw [map_sub] at h2
  have h3 : linkingHom (FreeAbelianGroup.of (Quot.mk _ circlesApart)) =
      linkingHom (FreeAbelianGroup.of (Quot.mk _ hopfCircles)) := h1
  rw [h3, sub_self] at h2
  exact zero_ne_one h2

/-- **`V_k`-equivalence and Vassiliev invariants.**  Two links without arcs in Euclidean
`3`-space are `V_k`-equivalent exactly when no Vassiliev invariant of order at most `k`, in the
sense of `Knot.Link.IsVassilievOfOrderLE`, with values in any abelian group, tells them apart. -/
theorem isVkEquivalent_euclidean_iff_forall_isVassilievOfOrderLE
    {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)} (k : ℕ)
    (γ γ' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P c) :
    IsVkEquivalent (Manifold.Orientation.euclidean 3) k γ γ' ↔
      ∀ (G : Type) [AddCommGroup G] (v : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c → G),
        Knot.Link.IsVassilievOfOrderLE k v → v γ.toLink = v γ'.toLink :=
  (isVkEquivalent_iff_vEquivalent _ k γ γ').trans
    (vEquivalent_euclidean_iff_forall_isVassilievOfOrderLE k γ γ')

/-- In the plane, which is not of dimension three, two concentric circles of radii `r₀ ≠ r₁`
are homotopic to the same circles with their labels exchanged, but not `V_0`-equivalent to them:
no isotopy of the plane exchanges the two circles. -/
theorem exists_curveHomotopic_and_not_isVkEquivalent_zero (r₀ r₁ : ℝ) (h₀ : 0 < r₀) (h₁ : 0 < r₁)
    (h : r₀ ≠ r₁) :
    ∃ γ γ' : Link 𝓘(ℝ, ℂ) ℂ (fun e : Fin 0 × Bool => e.1.elim0) 2,
      (∀ t : ℝ, γ.toFun 0 t = r₀ * Complex.exp (t * Complex.I)) ∧
      (∀ t : ℝ, γ.toFun 1 t = r₁ * Complex.exp (t * Complex.I)) ∧
      (∀ t : ℝ, γ'.toFun 0 t = r₁ * Complex.exp (t * Complex.I)) ∧
      (∀ t : ℝ, γ'.toFun 1 t = r₀ * Complex.exp (t * Complex.I)) ∧
      CurveHomotopic γ.curves γ'.curves ∧
      ∀ o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ, ¬ IsVkEquivalent o 0 γ γ' := by
  obtain ⟨γ, γ', h1, h2, h3, h4, h5, h6⟩ :=
    exists_curveHomotopic_and_not_vEquivalent_zero r₀ r₁ h₀ h₁ h
  exact ⟨γ, γ', h1, h2, h3, h4, h5, fun o hV =>
    h6 o ((isVkEquivalent_iff_vEquivalent o 0 γ γ').1 hV)⟩

end Link

end Clasper
