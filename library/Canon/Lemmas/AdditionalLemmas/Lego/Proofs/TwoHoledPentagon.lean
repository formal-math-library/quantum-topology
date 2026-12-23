/-
Pentagons of curves of a torus with two holes, from nine moves.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledPotential
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledRelator

/-!
# Pentagons of curves from nine moves

A move keeps a curve up to isotopy, so its label is the product of the labels of curves over this
one.  The labels of the nine moves which lead back in a torus with two holes thus give those of the
curves of a pentagon.

## Main definitions

* `AdditionalLemmas.Lego.HasCurve e a C`: the markings of the class `a` have a curve isotopic to `C`.

## Main results

* `AdditionalLemmas.Lego.IsEssentialLabel.exists_classLabel`: the labels of moves.
* `AdditionalLemmas.Lego.IsEssentialLabel.mul_eq_of_moves`: a pentagon of curves near each other.
* `AdditionalLemmas.Lego.exists_pentagon_of_near`: a pentagon of disjoint curves.
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph BordismPresentation BordismPresentation.Markings
open BordismPresentation.CurveComplex BordismPresentation.FlagWalks Published2.Links.TwoComplex

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {g n : ℕ}

/-- A marking of the class has a curve which is isotopic to the given one. -/
def HasCurve {T : Type*} [TopologicalSpace T] (e : T ≃ₜ ↥(I.interior S))
    (a : StandardMarkingClass X) (C : {C : Set T // IsEssentialCurve C}) : Prop :=
  ∃ (M : StandardMarking X) (D : {C : Set T // IsEssentialCurve C}),
    cls M = a ∧ place e D.1 ∈ M.1.curves ∧ classOf D = classOf C

variable {Γ : Type*} [Group Γ] {θ : StandardMarkingClass X → StandardMarkingClass X → Γ}
  {k : ℕ} {U : TopologicalSpace.Opens (standard k)} [CompactSpace (standard k)] [ConnectedSpace U]
  {e : U ≃ₜ ↥(I.interior S)} {L : {C : Set U // IsEssentialCurve C} →
    {C : Set U // IsEssentialCurve C} → Γ}
  {G : {C : Set U // IsEssentialCurve C} → StandardMarking X → Γ}

/-- **The label of a move** is the product of the labels over a curve which it keeps. -/
theorem IsEssentialLabel.exists_eq_mul (hG : IsEssentialLabel θ e L G) (hθ : IsFlat θ)
    (h4 : IsSimplyConnectedType 0 4) (hS : IsOfType S g n 0) (hk : 3 * g + n = 5)
    {A B : StandardMarking X} (h : Near (Surface.legoGraph X) (cls A) (cls B))
    {C D : {C : Set U // IsEssentialCurve C}} (hC : place e C.1 ∈ A.1.curves)
    (hD : place e D.1 ∈ B.1.curves) :
    ∃ K : {C : Set U // IsEssentialCurve C}, Near (curveGraph U) (classOf C) (classOf K) ∧
      Near (curveGraph U) (classOf K) (classOf D) ∧
      θ (cls A) (cls B) = (G C A)⁻¹ * (nearLabel L C K * nearLabel L K D) * G D B := by
  rcases h with h | h
  · refine ⟨C, .refl _, near_of_toClass_eq hS (congrArg Subtype.val h) hC hD, ?_⟩
    rw [nearLabel_self hG.isCocycle, one_mul, hG.eq_nearLabel_mul hθ h4 hS hk h hC hD, h, hθ.self]
    group
  · obtain ⟨A', B', hA, hB, V, p, hV, hag, hp, e'⟩ := exists_insideWalk_of_adj hS h
    obtain ⟨c, hc, hcV⟩ := exists_curve_of_isMovePiece hS hk hV hag.1
    obtain ⟨K, rfl⟩ := exists_place (e := e) hS hc
    have hc' := (hag.2.2.1.subset ⟨hc, hcV⟩).1
    refine ⟨K, near_of_toClass_eq hS (congrArg Subtype.val hA.symm) hC hc,
      near_of_toClass_eq hS (congrArg Subtype.val hB) hc' hD, ?_⟩
    have hθ' : θ (cls A) (cls B) = (G K A')⁻¹ * G K B' := by
      rw [hG.step hc hV hcV hag, inv_mul_cancel_left,
        ← hθ.walkLabel_eq_stepLabel h4 hS hV hag hp, ← walkLabel_copy p hA hB, e']
      exact (mul_one _).symm
    rw [hθ', hG.eq_nearLabel_mul hθ h4 hS hk hA.symm hC hc,
      hG.eq_nearLabel_mul hθ h4 hS hk hB hc' hD]
    group

/-- **Labels of a curve in a class of markings.**  The label of a move is the product of the labels
over a curve near one of each end. -/
theorem IsEssentialLabel.exists_classLabel (hG : IsEssentialLabel θ e L G) (hθ : IsFlat θ)
    (h4 : IsSimplyConnectedType 0 4) (hS : IsOfType S g n 0) (hk : 3 * g + n = 5) :
    ∃ F : {C : Set U // IsEssentialCurve C} → StandardMarkingClass X → Γ,
      (∀ {C D a}, HasCurve e a C → HasCurve e a D → F C a = nearLabel L C D * F D a) ∧
      ∀ {C D a b}, Near (Surface.legoGraph X) a b → HasCurve e a C → HasCurve e b D →
        ∃ K, Near (curveGraph U) (classOf C) (classOf K) ∧
          Near (curveGraph U) (classOf K) (classOf D) ∧
          θ a b = (F C a)⁻¹ * (nearLabel L C K * nearLabel L K D) * F D b := by
  classical
  have hL := hG.isCocycle
  obtain ⟨F, hF⟩ : ∃ F : {C : Set U // IsEssentialCurve C} → StandardMarkingClass X → Γ,
      ∀ {C D} {M : StandardMarking X}, place e D.1 ∈ M.1.curves → classOf D = classOf C →
        F C (cls M) = nearLabel L C D * G D M := by
    refine ⟨fun C a => if h : HasCurve e a C then
      nearLabel L C h.choose_spec.choose * G h.choose_spec.choose h.choose else 1,
      fun {C D M} hD hCD => ?_⟩
    have h : HasCurve e (cls M) C := ⟨M, D, rfl, hD, hCD⟩
    obtain ⟨h1, h2, h3⟩ := h.choose_spec.choose_spec
    simp only [dif_pos h]
    rw [hG.eq_nearLabel_mul hθ h4 hS hk h1 h2 hD, ← mul_assoc,
      nearLabel_mul hL (.inl h3.symm) (.inl (h3.trans hCD.symm)) (.inl hCD.symm)]
  refine ⟨F, ?_, ?_⟩
  · rintro C D _ ⟨M, C', rfl, hC, hC'⟩ ⟨N, D', h, hD, hD'⟩
    have hn := near_of_toClass_eq hS (congrArg Subtype.val h.symm) hC hD
    rw [hF hC hC', ← h, hF hD hD', hG.eq_nearLabel_mul hθ h4 hS hk h.symm hC hD, ← mul_assoc,
      ← mul_assoc, nearLabel_mul hL (.inl hC'.symm) hn (hC' ▸ hn),
      nearLabel_mul hL (hC' ▸ hD' ▸ hn) (.inl hD'.symm) (hC' ▸ hn)]
  · rintro C D _ _ h ⟨M, C', rfl, hC, hC'⟩ ⟨N, D', rfl, hD, hD'⟩
    obtain ⟨K, h1, h2, e'⟩ := hG.exists_eq_mul hθ h4 hS hk h hC hD
    refine ⟨K, hC' ▸ h1, hD' ▸ h2, ?_⟩
    rw [e', hF hC hC', hF hD hD', ← nearLabel_mul hL (.inl hC'.symm) h1 (hC' ▸ h1),
      ← nearLabel_mul hL h2 (.inl hD') (hD' ▸ h2)]
    have := nearLabel_mul_symm hL (C := D') (D := D) (.inl hD')
    rw [show nearLabel L D D' = (nearLabel L D' D)⁻¹ from eq_inv_of_mul_eq_one_right this]
    group

/-- **A pentagon of curves from nine moves.**  Let nine moves lead from a class back to it, where
three classes have a curve `y`, the next five a curve `z` and the last two a curve `x`.  If their
labels cancel, then so do those of the curves. -/
theorem IsEssentialLabel.mul_eq_of_moves (hG : IsEssentialLabel θ e L G) (hθ : IsFlat θ)
    (h4 : IsSimplyConnectedType 0 4) (hS : IsOfType S g n 0) (hk : 3 * g + n = 5)
    {N M M₀ M₁ M₂ M₃ M₄ M₅ M₆ : StandardMarkingClass X}
    (hc : [M₀, M₁, M₂, M₃, M₄, M₅, M₆, N, M, M₀].IsChain (Near (Surface.legoGraph X)))
    (hp : θ M₀ M₁ * θ M₁ M₂ * θ M₂ M₃ * θ M₃ M₄ * θ M₄ M₅ * θ M₅ M₆ * θ M₆ N * θ N M * θ M M₀ = 1)
    {x y z : {C : Set U // IsEssentialCurve C}} (hy : ∀ a ∈ [N, M, M₀], HasCurve e a y)
    (hz : ∀ a ∈ [M₁, M₂, M₃, M₄, M₅], HasCurve e a z) (hx : ∀ a ∈ [M₆, N], HasCurve e a x) :
    ∃ C D : {C : Set U // IsEssentialCurve C}, Near (curveGraph U) (classOf y) (classOf C) ∧
      Near (curveGraph U) (classOf C) (classOf z) ∧ Near (curveGraph U) (classOf x) (classOf D) ∧
      Near (curveGraph U) (classOf D) (classOf z) ∧
      nearLabel L x y * (nearLabel L y C * nearLabel L C z) =
        nearLabel L x D * nearLabel L D z := by
  obtain ⟨F, hF, hF'⟩ := hG.exists_classLabel hθ h4 hS hk
  have hL := hG.isCocycle
  have hs : ∀ {C a b}, Near (Surface.legoGraph X) a b → HasCurve e a C → HasCurve e b C →
      θ a b = (F C a)⁻¹ * F C b := fun h ha hb => by
    obtain ⟨K, h1, -, e'⟩ := hF' h ha hb
    rw [e', nearLabel_mul_symm hL h1, mul_one]
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx hy hz
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc
  obtain ⟨y1, y2, y3⟩ := hy
  obtain ⟨z1, z2, z3, z4, z5⟩ := hz
  obtain ⟨C, h1, h2, eC⟩ := hF' c0 y3 z1
  obtain ⟨D, h3, h4, eD⟩ := hF' c5 z5 hx.1
  refine ⟨C, D, h1, h2, h4.symm, h3.symm, ?_⟩
  rw [eC, eD, hs c1 z1 z2, hs c2 z2 z3, hs c3 z3 z4, hs c4 z4 z5, hs c6 hx.1 hx.2, hs c7 y1 y2,
    hs c8 y2 y3, hF hx.2 y1] at hp
  have hi : ∀ {A B : {C : Set U // IsEssentialCurve C}},
      Near (curveGraph U) (classOf A) (classOf B) → nearLabel L A B = (nearLabel L B A)⁻¹ :=
    fun h => eq_inv_of_mul_eq_one_left (nearLabel_mul_symm hL h)
  rw [hi h4.symm, hi h3.symm, ← mul_inv_rev]
  refine eq_inv_of_mul_eq_one_right ?_
  have := congrArg (fun a => (nearLabel L y C * nearLabel L C z)⁻¹ * F y M₀ * a * (F y M₀)⁻¹ *
    (nearLabel L y C * nearLabel L C z)) hp
  refine Eq.trans ?_ (this.trans (by group))
  group

/-- **Disjoint curves.**  If the labels cancel round a pentagon of curves near each other, where two
of them cross a third one once, then they do so round a pentagon of disjoint curves. -/
theorem exists_pentagon_of_near {P : Finset (standard 1)} [CompactSpace (standard 1)]
    [ConnectedSpace (puncturedTorus P)] {L : {C : Set (puncturedTorus P) // IsEssentialCurve C} →
      {C : Set (puncturedTorus P) // IsEssentialCurve C} → Γ}
    (hL : IsCocycle (curveComplex (puncturedTorus P)) L)
    {x y z : Canon.SimpleClosedCurve (𝓡 2) (puncturedTorus P)} (hxz : x.MeetsOnce z)
    (hyz : y.MeetsOnce z) {X Y Z C D : {C : Set (puncturedTorus P) // IsEssentialCurve C}}
    (hX : X.1 = x.range) (hY : Y.1 = y.range) (hZ : Z.1 = z.range) (hXY : Disjoint X.1 Y.1)
    (hYC : Near (curveGraph (puncturedTorus P)) (classOf Y) (classOf C))
    (hCZ : Near (curveGraph (puncturedTorus P)) (classOf C) (classOf Z))
    (hXD : Near (curveGraph (puncturedTorus P)) (classOf X) (classOf D))
    (hDZ : Near (curveGraph (puncturedTorus P)) (classOf D) (classOf Z))
    (h : nearLabel L X Y * (nearLabel L Y C * nearLabel L C Z) =
      nearLabel L X D * nearLabel L D Z) :
    ∃ D E : {C : Set (puncturedTorus P) // IsEssentialCurve C}, Disjoint X.1 D.1 ∧
      Disjoint D.1 Z.1 ∧ Disjoint Y.1 E.1 ∧ Disjoint E.1 Z.1 ∧
        L X Y * (L Y E * L E Z) = L X D * L D Z := by
  obtain ⟨X, hXe⟩ := X
  obtain ⟨Y, hYe⟩ := Y
  obtain ⟨Z, hZe⟩ := Z
  dsimp only at hX hY hZ
  subst hX hY hZ
  obtain ⟨D', hD, hD'⟩ := exists_disjoint_of_near hxz hXe hZe hXD.symm hDZ
  obtain ⟨E', hE, hE'⟩ := exists_disjoint_of_near hyz hYe hZe hYC.symm hCZ
  obtain ⟨d1, d2⟩ := disjoint_union_right.1 hD'
  obtain ⟨e1, e2⟩ := disjoint_union_right.1 hE'
  have hn : ∀ {A B : {C : Set (puncturedTorus P) // IsEssentialCurve C}}, Disjoint A.1 B.1 →
      Near (curveGraph (puncturedTorus P)) (classOf A) (classOf B) := fun h =>
    near_classOf (literalGraph_adj_of_disjoint h)
  have h1 : Disjoint x.range D'.1 := d1.symm
  have h2 : Disjoint y.range E'.1 := e1.symm
  refine ⟨D', E', h1, d2, h2, e2, ?_⟩
  have k1 := nearLabel_mul_congr hL hXD hDZ (hn (A := ⟨x.range, hXe⟩) h1)
    (hn (B := ⟨z.range, hZe⟩) d2) (.inl hD.symm)
  have k2 := nearLabel_mul_congr hL hYC hCZ (hn (A := ⟨y.range, hYe⟩) h2)
    (hn (B := ⟨z.range, hZe⟩) e2) (.inl hE.symm)
  rwa [← nearLabel_eq hL (C := ⟨x.range, hXe⟩) (D := ⟨y.range, hYe⟩) hXY,
    ← nearLabel_eq hL (C := ⟨y.range, hYe⟩) h2, ← nearLabel_eq hL (D := ⟨z.range, hZe⟩) e2,
    ← nearLabel_eq hL (C := ⟨x.range, hXe⟩) h1, ← nearLabel_eq hL (D := ⟨z.range, hZe⟩) d2, ← k1,
    ← k2]

end AdditionalLemmas.Lego
