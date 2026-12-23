/-
Tests for the desingularization map.
-/
import Canon.Clasper.Desingularization
import Canon.Clasper.SingularLink.Sanity
import Canon.Clasper.Vassiliev.Sanity
import Canon.Lemmas.Clasper.UnfoldingChange
import Canon.Lemmas.Knot.TubeCone

namespace Clasper

namespace Link

namespace IsDesingularizationSanity

open scoped Manifold ContDiff
open Set

universe uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c k : ℕ} {P : Fin a × Bool → M}
  {o : Manifold.Orientation I M} {γ₀ : Link I M P c}

/-- There is at most one desingularization map. -/
theorem unique {e e' : FreeAbelianGroup (SingularLink.Class γ₀ k) →+
    FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (he : IsDesingularization o γ₀ k e) (he' : IsDesingularization o γ₀ k e') : e = e' := by
  ext x
  induction x using Quot.ind with
  | mk γ =>
    obtain ⟨γ, hk, h⟩ := γ
    obtain ⟨⟨x, hx⟩, hv⟩ := he.2 γ hk h
    exact (hv x hx).trans ((he'.2 γ hk h).2 x hx).symm

/-- The image of the desingularization map is the term `J_k(γ₀)` of the Vassiliev–Goussarov
filtration, as in the definition of that filtration in the source. -/
theorem range_eq [IsManifold I ∞ M] [T2Space M]
    {e : FreeAbelianGroup (SingularLink.Class γ₀ k) →+
      FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (he : IsDesingularization o γ₀ k e) : e.range = vassilievFiltration o γ₀ k := by
  refine le_antisymm ?_ ((AddSubgroup.closure_le _).2 ?_)
  · rintro _ ⟨x, rfl⟩
    induction x using FreeAbelianGroup.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | of x =>
      induction x using Quot.ind with
      | mk γ =>
        obtain ⟨γ, hk, h⟩ := γ
        obtain ⟨⟨x, hx⟩, hv⟩ := he.2 γ hk h
        obtain ⟨F, A, B, R, hF, h0, hR, rfl⟩ := hx
        refine AddSubgroup.subset_closure ⟨F, A, B, R, hF, h0 ▸ h, hR, ?_⟩
        exact hv _ ⟨F, A, B, R, hF, h0, hR, rfl⟩
    | neg x hx => rw [map_neg]; exact neg_mem hx
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · rintro x ⟨F, A, B, R, hF, h0, hR, rfl⟩
    have hP : ∀ i : Fin a,
        F 0 (Sum.inl (i, 0)) = P (i, false) ∧ F 0 (Sum.inl (i, 1)) = P (i, true) := fun i => by
      obtain ⟨h1, h2⟩ := (hF.2.2 fun l => if (fun _ => true) l then (1 : ℝ) else -1).2.2.1 i
      rw [← h1, ← h2, ← hR]
      exact ⟨(R _).arc_zero i, (R _).arc_one i⟩
    obtain ⟨γ, hγ, hk, -⟩ := SingularLink.Sanity.exists_of_isUnfolding hF hP
    exact ⟨_, (he.2 γ hk (hγ.symm ▸ h0)).2 _ ⟨F, A, B, R, hF, hγ.symm, hR, rfl⟩⟩

/-- Without double points the desingularization map exists, and it sends the class of a link
homotopic to `γ₀` to the class of that link. -/
theorem exists_zero (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M)
    (γ₀ : Link I M P c) :
    ∃ e : FreeAbelianGroup (SingularLink.Class γ₀ 0) →+
        FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c))),
      IsDesingularization o γ₀ 0 e ∧
      ∀ (L : Link I M P c) (h : CurveHomotopic L.curves γ₀.curves),
        e (FreeAbelianGroup.of (SingularLink.Class.mk (SingularLink.ofLink L) rfl h)) =
          FreeAbelianGroup.of (Quot.mk _ L) := by
  have hex : ∀ γ : {γ : SingularLink I M P c //
      γ.doublePoints.card = 0 ∧ CurveHomotopic γ.curves γ₀.curves},
      ∃ L : Link I M P c, L.curves = γ.1.curves := fun γ =>
    (SingularLink.Sanity.exists_link_iff' γ.1).2 γ.2.1
  choose L hL using hex
  have hwd : ∀ γ γ' : {γ : SingularLink I M P c //
      γ.doublePoints.card = 0 ∧ CurveHomotopic γ.curves γ₀.curves},
      γ.1.Equivalent γ'.1 → (L γ).Equivalent (L γ') := by
    rintro γ γ' ⟨ψ, hψ, h0, hfix, harc, hcirc⟩
    refine ⟨ψ, hψ, h0, hfix, fun i => ?_, fun j => ?_⟩
    · obtain ⟨φ, hφ, heq⟩ := harc i
      refine ⟨φ, hφ, fun t => ?_⟩
      have := heq t
      rw [← hL γ, ← hL γ'] at this
      exact this
    · obtain ⟨φ, hφ, heq⟩ := hcirc j
      refine ⟨φ, hφ, fun s => ?_⟩
      have := heq s
      rw [← hL γ, ← hL γ'] at this
      exact this
  let g : SingularLink.Class γ₀ 0 → Quot (Equivalent (I := I) (M := M) (P := P) (c := c)) :=
    Quot.lift (fun γ => Quot.mk _ (L γ)) fun γ γ' h => Quot.sound (hwd γ γ' h)
  refine ⟨FreeAbelianGroup.map g, ⟨hE, fun γ hk h => ⟨?_, ?_⟩⟩, fun L' h => ?_⟩
  · exact ⟨_, fun _ => (L ⟨γ, hk, h⟩).curves, Fin.elim0, Fin.elim0, fun _ => L ⟨γ, hk, h⟩,
      vassilievFiltration.isUnfolding_const o _, hL ⟨γ, hk, h⟩, fun _ => rfl, rfl⟩
  · rintro x ⟨F, A, B, R, hF, h0, hR, rfl⟩
    rw [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_smul,
      FreeAbelianGroup.map_of_apply]
    have key : ∀ ε, R ε = L ⟨γ, hk, h⟩ := fun ε => by
      refine Link.curves_injective ?_
      rw [hR ε, hL ⟨γ, hk, h⟩, ← h0]
      exact congrArg F (Subsingleton.elim _ _)
    rw [key]
    rfl
  · show FreeAbelianGroup.map g (FreeAbelianGroup.of _) = _
    rw [FreeAbelianGroup.map_of_apply]
    show FreeAbelianGroup.of (Quot.mk _ (L _)) = _
    congr 2
    exact Link.curves_injective (hL ⟨SingularLink.ofLink L', rfl, h⟩)

/-- Without double points the zero map is not the desingularization map. -/
theorem not_zero (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M)
    (γ₀ : Link I M P c) :
    ¬ IsDesingularization o γ₀ 0 0 := by
  intro h0
  obtain ⟨e, he, hval⟩ := exists_zero hE o γ₀
  have h1 := hval γ₀ (CurveHomotopic.refl γ₀.continuous_curves fun _ _ h => γ₀.curves_eq_iff.2 h)
  rw [← unique h0 he, AddMonoidHom.zero_apply] at h1
  exact absurd (congrArg (FreeAbelianGroup.lift fun _ => (1 : ℤ)) h1) (by simp)

/-- Two strands that cross once go to the class of their positive resolution minus the class of
their negative one, for the orientation for which `Clasper.strandFamily` is positive towards
positive parameters. -/
theorem apply_crossedStrands
    {o : Manifold.Orientation (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval)}
    (ho : vassilievFiltration.IsUnfolding o strandFamily strandA strandB)
    {γ₀ : Link (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval) SingularLink.Sanity.strandPattern 0}
    {e : FreeAbelianGroup (SingularLink.Class γ₀ 1) →+
      FreeAbelianGroup (Quot (Equivalent (I := 𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (M := ℂ × unitInterval)
        (P := SingularLink.Sanity.strandPattern) (c := 0)))}
    (he : IsDesingularization o γ₀ 1 e)
    (h : CurveHomotopic SingularLink.Sanity.crossedStrands.curves γ₀.curves)
    (hk : SingularLink.Sanity.crossedStrands.doublePoints.card = 1)
    {L L' : Link (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) (ℂ × unitInterval) SingularLink.Sanity.strandPattern 0}
    (hL : L.curves = strandFamily fun _ => 1) (hL' : L'.curves = strandFamily fun _ => -1) :
    e (FreeAbelianGroup.of (SingularLink.Class.mk SingularLink.Sanity.crossedStrands hk h)) =
      FreeAbelianGroup.of (Quot.mk _ L) - FreeAbelianGroup.of (Quot.mk _ L') := by
  rw [(he.2 _ hk h).2 _ ⟨strandFamily, strandA, strandB, fun ε => if ε 0 then L else L', ho, rfl,
    ?_, rfl⟩]
  · rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    simp [sub_eq_add_neg]
  · intro ε
    have hε : (fun l : Fin 1 => if ε l then (1 : ℝ) else -1) =
        fun _ => if ε 0 then 1 else -1 := by
      funext l
      rw [Subsingleton.elim l 0]
    rw [hε]
    cases hb : ε 0
    · simpa [hb] using hL'
    · simpa [hb] using hL

/-- The signed sum of the resolutions of a singular link with a double point has coefficient
sum zero. -/
theorem lift_one_eq_zero {γ : SingularLink I M P c}
    {x : FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))}
    (hx : γ.IsResolutionSum o (k + 1) x) : FreeAbelianGroup.lift (fun _ => (1 : ℤ)) x = 0 := by
  obtain ⟨F, A, B, R, -, -, -, rfl⟩ := hx
  exact lift_one_sum_sign k fun ε => Quot.mk _ (R ε)

/-- Every singular link is equivalent to itself. -/
theorem equivalent_refl (γ : SingularLink I M P c) : γ.Equivalent γ :=
  ⟨fun _ => Diffeomorph.refl I M ∞, contMDiff_snd, rfl, fun _ _ => rfl,
    fun _ => ⟨Diffeomorph.refl _ _ _, rfl, fun _ => rfl⟩,
    fun _ => ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl⟩⟩

/-- The plane figure-eight curve has a signed resolution sum, the difference of its positive and
its negative resolution, which is in the group for the orientation of Euclidean space. -/
theorem exists_isResolutionSum_figureEight :
    ∃ (γ : SingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1)
      (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1),
      γ.doublePoints.card = 1 ∧
      (∀ t, L.toFun 0 t = !₂[Real.cos t, Real.sin (2 * t), Real.sin t]) ∧
      (∀ t, L'.toFun 0 t = !₂[Real.cos t, Real.sin (2 * t), -Real.sin t]) ∧
      γ.IsResolutionSum (Manifold.Orientation.euclidean 3) 1
        (FreeAbelianGroup.of (Quot.mk _ L) - FreeAbelianGroup.of (Quot.mk _ L')) := by
  obtain ⟨γ, hγ, hk, -⟩ := SingularLink.Sanity.exists_of_isUnfolding
    (P := fun e : Fin 0 × Bool => e.1.elim0) vassilievFiltration.isUnfolding_figureEight
    fun i => i.elim0
  refine ⟨γ, figureEightKnot 1 one_ne_zero, figureEightKnot (-1) (neg_ne_zero.2 one_ne_zero), hk,
    figureEightKnot_one_toFun, figureEightKnot_neg_one_toFun,
    _, _, _, fun ε => if ε 0 then figureEightKnot 1 one_ne_zero
      else figureEightKnot (-1) (neg_ne_zero.2 one_ne_zero),
    vassilievFiltration.isUnfolding_figureEight, hγ.symm, fun ε => ?_, ?_⟩
  · have hε : (fun l : Fin 1 => if ε l then (1 : ℝ) else -1) =
        fun _ => if ε 0 then 1 else -1 := by
      funext l
      rw [Subsingleton.elim l 0]
    simp only [hε]
    cases hb : ε 0
    · simp only [Bool.false_eq_true, if_false]
      exact curves_figureEightKnot _ _
    · simp only [if_true]
      exact curves_figureEightKnot _ _
  · rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    simp [sub_eq_add_neg]

/-- For the orientation of Euclidean space the desingularization map sends the plane figure-eight
curve to the class of `t ↦ (cos t, sin 2t, sin t)` minus the class of
`t ↦ (cos t, sin 2t, -sin t)`. -/
theorem exists_apply_figureEight :
    ∃ (γ : SingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1)
      (hk : γ.doublePoints.card = 1)
      (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1)
      (h : CurveHomotopic γ.curves L.curves),
      (∀ t, L.toFun 0 t = !₂[Real.cos t, Real.sin (2 * t), Real.sin t]) ∧
      (∀ t, L'.toFun 0 t = !₂[Real.cos t, Real.sin (2 * t), -Real.sin t]) ∧
      ∀ (e : FreeAbelianGroup (SingularLink.Class L 1) →+
          FreeAbelianGroup (Quot (Equivalent (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3))
            (P := fun e : Fin 0 × Bool => e.1.elim0) (c := 1)))),
        IsDesingularization (Manifold.Orientation.euclidean 3) L 1 e →
          e (FreeAbelianGroup.of (SingularLink.Class.mk γ hk h)) =
            FreeAbelianGroup.of (Quot.mk _ L) - FreeAbelianGroup.of (Quot.mk _ L') := by
  obtain ⟨γ, hγ, hk, -⟩ := SingularLink.Sanity.exists_of_isUnfolding
    (P := fun e : Fin 0 × Bool => e.1.elim0) vassilievFiltration.isUnfolding_figureEight
    fun i => i.elim0
  have h : CurveHomotopic γ.curves (figureEightKnot 1 one_ne_zero).curves := by
    rw [hγ, curves_figureEightKnot]
    exact curveHomotopic_figureEightFamily _
  refine ⟨γ, hk, figureEightKnot 1 one_ne_zero, figureEightKnot (-1) (neg_ne_zero.2 one_ne_zero),
    h, figureEightKnot_one_toFun, figureEightKnot_neg_one_toFun, fun e he => ?_⟩
  rw [(he.2 γ hk h).2 _ ⟨_, _, _, fun ε => if ε 0 then figureEightKnot 1 one_ne_zero
      else figureEightKnot (-1) (neg_ne_zero.2 one_ne_zero),
    vassilievFiltration.isUnfolding_figureEight, hγ.symm, fun ε => ?_, rfl⟩]
  · rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    simp [sub_eq_add_neg]
  · rw [show (fun l : Fin 1 => if ε l then (1 : ℝ) else -1) = fun _ => if ε 0 then 1 else -1 from
      funext fun l => by rw [Subsingleton.elim l 0]]
    cases hb : ε 0
    · simp only [hb, Bool.false_eq_true, if_false]
      exact curves_figureEightKnot _ _
    · simp only [hb, if_true]
      exact curves_figureEightKnot _ _

/-- **The sign of a resolution.**  Let a singular link of closed curves in Euclidean space have one
double point, and let it join the components `i` and `i'`.  An additive map which is the linking
number of `i` and `i'` on links takes the value one at its signed sum of resolutions: in the
positive resolution the two components have the greater linking number. -/
theorem linkingNumber_eq_one {c : ℕ} {i i' : Fin c} (hi : i ≠ i')
    {γ : SingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) c}
    {s t : ℝ} (hst : γ.curves (Sum.inr (i, s)) = γ.curves (Sum.inr (i', t)))
    {v : FreeAbelianGroup (Quot (Equivalent (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3))
      (P := fun e : Fin 0 × Bool => e.1.elim0) (c := c))) →+ ℤ}
    (hv : ∀ L, v (FreeAbelianGroup.of (Quot.mk _ L)) = L.toLink.linkingNumber i i')
    {x : FreeAbelianGroup (Quot (Equivalent (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3))
      (P := fun e : Fin 0 × Bool => e.1.elim0) (c := c)))}
    (hx : γ.IsResolutionSum (Manifold.Orientation.euclidean 3) 1 x) : v x = 1 := by
  obtain ⟨F, A, B, R, ⟨-, hsm, hF⟩, h0, hR, rfl⟩ := hx
  have hframe := fun u => (hF u).2.2.2.2
  have hU := isUnfolding_singularLinkOfFamily hsm (fun u => (hF u).1)
    (fun u => (hF u).2.2.2.1) hframe fun j t => by
      simp [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
        ModelWithCorners.IsBoundaryPoint]
  have hbr : ∃ b, (closedParam (branchParam A B 0 b)).1 = i ∧
      (closedParam (branchParam A B 0 !b)).1 = i' := by
    rcases ((hF 0).2.2.2.1 _ _).1 ((congrFun h0 _).trans (hst.trans (congrFun h0 _).symm)) with
      h | ⟨l, -, h⟩
    · exact absurd (sameParam_inr_inr.1 h).1 hi
    · obtain rfl := Subsingleton.elim l 0
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [⟨true, (sameParam_iff_closedParam.1 h1).1.symm,
        (sameParam_iff_closedParam.1 h2).1.symm⟩, ⟨false, (sameParam_iff_closedParam.1 h1).1.symm,
        (sameParam_iff_closedParam.1 h2).1.symm⟩]
  obtain ⟨b, hb, hb'⟩ := hbr
  have key := hU.linkingNumber_sub_of_mixed (tripleProduct_pos_of_family hframe 0 0 rfl)
    (T := fun ε => (R ε).toLink) (fun ε j t => congrFun (hR ε) (Sum.inr (j, t))) hi b hb hb'
  have hc : ∀ b, (Equiv.funUnique (Fin 1) Bool).symm b = fun _ => b := fun b =>
    (Equiv.symm_apply_eq _).2 rfl
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, map_add, map_zsmul,
    map_zsmul, hv, hv, hc, hc]
  simpa [sub_eq_add_neg] using key

/-- **The sign convention.**  The desingularization map sends a singular link of Euclidean space
with one double point, where the components `i` and `i'` meet, to the class of a link minus the
class of another one; the linking number of `i` and `i'` in the first exceeds that in the second by
one. -/
theorem linkingNumber_apply_eq_one {c : ℕ} {i i' : Fin c} (hi : i ≠ i')
    {γ₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) c}
    {e : FreeAbelianGroup (SingularLink.Class γ₀ 1) →+
      FreeAbelianGroup (Quot (Equivalent (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3))
        (P := fun e : Fin 0 × Bool => e.1.elim0) (c := c)))}
    (he : IsDesingularization (Manifold.Orientation.euclidean 3) γ₀ 1 e)
    {γ : SingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) c}
    (hk : γ.doublePoints.card = 1) (h : CurveHomotopic γ.curves γ₀.curves)
    {s t : ℝ} (hst : γ.curves (Sum.inr (i, s)) = γ.curves (Sum.inr (i', t)))
    {v : FreeAbelianGroup (Quot (Equivalent (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3))
      (P := fun e : Fin 0 × Bool => e.1.elim0) (c := c))) →+ ℤ}
    (hv : ∀ L, v (FreeAbelianGroup.of (Quot.mk _ L)) = L.toLink.linkingNumber i i') :
    v (e (FreeAbelianGroup.of (SingularLink.Class.mk γ hk h))) = 1 := by
  obtain ⟨⟨x, hx⟩, hval⟩ := he.2 γ hk h
  rw [hval x hx]
  exact linkingNumber_eq_one hi hst hv hx

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P₀ : Fin 0 × Bool → V}

/-- A singular link of closed curves in a real normed space of dimension three has resolutions,
and only one signed sum of them. -/
theorem existsUnique_isResolutionSum (hV : Module.finrank ℝ V = 3)
    (o : Manifold.Orientation 𝓘(ℝ, V) V) {γ₀ : Link 𝓘(ℝ, V) V P₀ c}
    (γ : SingularLink 𝓘(ℝ, V) V P₀ c) (hk : γ.doublePoints.card = k)
    (h : CurveHomotopic γ.curves γ₀.curves) : ∃! x, γ.IsResolutionSum o k x := by
  obtain ⟨K, hK⟩ := γ.exists_knot
  subst hk
  obtain ⟨F, hF, h0⟩ := vassilievFiltration.exists_isUnfolding_of_singularLink hV o K
  have hF0 : F 0 = γ.curves := funext fun x => by
    rcases x with p | p
    · exact p.1.elim0
    · exact (h0 p.1 p.2).trans (hK p.1 p.2)
  choose R hR using fun ε : Fin γ.doublePoints.card → Bool =>
    TreeSurgery.exists_link_of_isUnfolding hF (hF0.symm ▸ h) (TreeSurgery.corner_ne_zero ε)
  refine ⟨_, ⟨F, _, _, R, hF, hF0, hR, rfl⟩, ?_⟩
  rintro x ⟨F', A, B, R', hF', hF'0, hR', rfl⟩
  exact Unfolding.sum_eq_of_centre_eq hF' hF (hF'0.trans hF0.symm) hR' hR

/-- The signed sum of the resolutions depends only on the class of the singular link. -/
theorem isResolutionSum_of_equivalent (o : Manifold.Orientation 𝓘(ℝ, V) V)
    {γ₀ : Link 𝓘(ℝ, V) V P₀ c} {γ γ' : SingularLink 𝓘(ℝ, V) V P₀ c}
    (h' : CurveHomotopic γ'.curves γ₀.curves) (he : γ.Equivalent γ')
    {x : FreeAbelianGroup (Quot (Equivalent (I := 𝓘(ℝ, V)) (M := V) (P := P₀) (c := c)))}
    (hx : γ.IsResolutionSum o k x) : γ'.IsResolutionSum o k x := by
  obtain ⟨F, A, B, R, hF, h0, hR, rfl⟩ := hx
  obtain ⟨ψ, hψ, hψ0, -, -, hcirc⟩ := he
  choose φ hφ heq using hcirc
  have hG := TreeSurgery.isUnfolding_comp (g := ψ 1) (Unfolding.reparam hF hφ) isOpen_univ
    (ψ 1).contMDiff.contMDiffOn (ψ 1).injective.injOn
    (fun p _ => Manifold.Orientation.preserves_of_diffeomorph_family o ψ hψ hψ0 1 p)
    (fun p _ hp => by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp)
    fun _ _ => Set.mem_univ _
  have hG0 : ⇑(ψ 1) ∘ F 0 ∘ Unfolding.changeParam φ = γ'.curves := funext fun x => by
    rcases x with p | p
    · exact p.1.elim0
    · exact (congrArg (ψ 1) (congrFun h0 (Sum.inr (p.1, φ p.1 p.2)))).trans (heq p.1 p.2).symm
  choose R' hR' using fun ε : Fin k → Bool =>
    TreeSurgery.exists_link_of_isUnfolding hG (hG0.symm ▸ h') (TreeSurgery.corner_ne_zero ε)
  refine ⟨_, _, _, R', hG, hG0, hR', Finset.sum_congr rfl fun ε _ => ?_⟩
  refine congrArg (fun q => (∏ l, if ε l then (1 : ℤ) else -1) • FreeAbelianGroup.of q)
    (Quot.sound (show (R ε).Equivalent (R' ε) from ⟨ψ, hψ, hψ0, fun _ e => e.1.elim0,
      fun i => i.elim0, fun j => ⟨φ j, hφ j, fun s => ?_⟩⟩))
  exact (congrFun (hR' ε) (Sum.inr (j, s))).trans
    (congrArg (ψ 1) (congrFun (hR ε) (Sum.inr (j, φ j s))).symm)

/-- **Existence.**  For the closed curves in an oriented real normed space of dimension three the
desingularization map exists in every degree: the resolutions of a singular link do not depend
on the unfolding, nor on the representative of its class. -/
theorem exists_normedSpace (hV : Module.finrank ℝ V = 3) (o : Manifold.Orientation 𝓘(ℝ, V) V)
    (γ₀ : Link 𝓘(ℝ, V) V P₀ c) (k : ℕ) : ∃ e, IsDesingularization o γ₀ k e := by
  choose x hx hu using fun γ : {γ : SingularLink 𝓘(ℝ, V) V P₀ c //
      γ.doublePoints.card = k ∧ CurveHomotopic γ.curves γ₀.curves} =>
    existsUnique_isResolutionSum hV o γ.1 γ.2.1 γ.2.2
  refine ⟨FreeAbelianGroup.lift (Quot.lift x fun γ γ' he =>
      hu γ' _ (isResolutionSum_of_equivalent o γ'.2.2 he (hx γ))), hV,
    fun γ hk h => ⟨⟨_, hx ⟨γ, hk, h⟩⟩, fun y hy => ?_⟩⟩
  exact (FreeAbelianGroup.lift_apply_of _ _).trans (hu ⟨γ, hk, h⟩ y hy).symm

end NormedSpace

/-- Two circles meeting in a point go to the class of the two circles lying apart minus the class
of the Hopf link, and this difference is not zero: the linking numbers differ by one. -/
theorem exists_apply_crossingCircles_ne_zero :
    ∃ (γ₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 2)
      (e : FreeAbelianGroup (SingularLink.Class γ₀ 1) →+
        FreeAbelianGroup (Quot (Equivalent (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3))
          (P := fun e : Fin 0 × Bool => e.1.elim0) (c := 2)))),
      IsDesingularization (Manifold.Orientation.euclidean 3) γ₀ 1 e ∧
      ∃ L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 2,
        (∀ t, L.toFun 1 t = !₂[3 + Real.cos t, 0, Real.sin t]) ∧
        (∀ t, L'.toFun 1 t = !₂[1 + Real.cos t, 0, Real.sin t]) ∧
        ∃ x, e x = FreeAbelianGroup.of (Quot.mk _ L) - FreeAbelianGroup.of (Quot.mk _ L') ∧
          e x ≠ 0 := by
  have hU := vassilievFiltration.isUnfolding_of_singularLink
    (Manifold.Orientation.euclidean 3) Vassiliev.isUnfolding_crossingFamily fun u l hl =>
      (isPositiveFrame_euclidean_iff_tripleProduct _ _ _ _).2
        (tripleProduct_crossingFamilyPi_pos u l hl)
  let R : Bool → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 2 :=
    fun b => Link.ofLink (Vassiliev.crossingResolution fun _ => b)
  obtain ⟨γ, hγ, hk, -⟩ := SingularLink.Sanity.exists_of_isUnfolding
    (P := fun e : Fin 0 × Bool => e.1.elim0) hU fun i => i.elim0
  have hR : ∀ b, (R b).curves = Sum.elim (fun p => p.1.elim0) fun p =>
      Vassiliev.crossingFamilyPi (fun _ => if b then 1 else -1) p.1 p.2 := fun b =>
    funext fun x => by
      rcases x with p | p
      · exact p.1.elim0
      · cases b <;> rfl
  have h : CurveHomotopic γ.curves (R true).curves := by
    rw [hγ, hR]
    exact TreeSurgery.curveHomotopic_of_isUnfolding hU _
  obtain ⟨e, he⟩ := exists_normedSpace finrank_euclideanSpace_fin
    (Manifold.Orientation.euclidean 3) (R true) 1
  have hval : e (FreeAbelianGroup.of (SingularLink.Class.mk γ hk h)) =
      FreeAbelianGroup.of (Quot.mk _ (R true)) - FreeAbelianGroup.of (Quot.mk _ (R false)) := by
    rw [(he.2 γ hk h).2 _ ⟨_, _, _, fun ε => R (ε 0), hU, hγ.symm, fun ε => ?_, rfl⟩]
    · rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
      simp [sub_eq_add_neg]
    · rw [hR, show (fun l : Fin 1 => if ε l then (1 : ℝ) else -1) = fun _ => if ε 0 then 1 else -1
        from funext fun l => by rw [Subsingleton.elim l 0]]
  refine ⟨R true, e, he, R true, R false, crossingResolution_true_one,
    crossingResolution_false_one, _, hval, fun h0 => ?_⟩
  rw [hval] at h0
  have hv := Knot.Link.isVassilievOfOrderLE_one_linkingNumber (0 : Fin 2) 1
  have h1 := congrArg (FreeAbelianGroup.lift (Quot.lift (fun L => L.toLink.linkingNumber 0 1)
    fun _ _ h12 => hv.1 _ _ (Equivalent.isotopic_toLink h12))) h0
  rw [map_sub, map_zero, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of] at h1
  exact one_ne_zero (linkingNumber_crossingResolution_sub.symm.trans h1)

end IsDesingularizationSanity

end Link

end Clasper
