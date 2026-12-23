/-
The manifold of a bordered diagram is the fundamental domain of the doubled diagram.
-/
import Canon.Lemmas.BorderedFloer.Doubling.Proofs.BodyBoundary
import Canon.Lemmas.BorderedFloer.Doubling.Proofs.BodyOfLoops
import Canon.Lemmas.BorderedFloer.Doubling.Proofs.Closure
import Canon.Lemmas.BorderedFloer.Doubling.Proofs.DoubledDiagram
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.CutExtension
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.OutsideSurface
import Canon.Lemmas.Surface.Annulus
import Canon.Lemmas.Surface.TypeCompact

/-!
# Fundamental domains of doubled diagrams

Two copies of a bordered Heegaard diagram, glued along the boundary circle, are a Heegaard diagram
of a closed manifold with an involution.  The manifolds that the bordered diagram represents are the
fundamental domains of these involutions, with the boundary identified with the surface of the
matched circle by the marked disc and the cores of the handles.

## Main result

* `BorderedFloer.AnalyticBorderedDiagram.represents_iff_exists_doubledDiagram`.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function BorderedFloer.PointedMatchedCircle BorderedFloer.Gluing

noncomputable section

namespace BorderedFloer.Doubling

section Fold

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {j j' : X → M}

/-- Two closed copies of a space that meet in equal points fold onto it. -/
theorem exists_fold (hj : Topology.IsClosedEmbedding j) (hj' : Topology.IsClosedEmbedding j')
    (hc : range j ∪ range j' = univ) (h : ∀ x y, j x = j' y → x = y) :
    ∃ r : C(M, X), (∀ x, r (j x) = x) ∧ ∀ x, r (j' x) = x := by
  let q : C(X ⊕ X, M) := ⟨Sum.elim j j', hj.continuous.sumElim hj'.continuous⟩
  have hq : Topology.IsQuotientMap q :=
    (hj.isClosedMap.sumElim hj'.isClosedMap).isQuotientMap q.continuous fun y => by
      rcases hc.ge (mem_univ y) with ⟨x, rfl⟩ | ⟨x, rfl⟩
      exacts [⟨.inl x, rfl⟩, ⟨.inr x, rfl⟩]
  have hf : FactorsThrough (Sum.elim id id : X ⊕ X → X) q := by
    rintro (x | x) (y | y) hxy
    exacts [hj.injective hxy, h x y hxy, (h y x hxy.symm).symm, hj'.injective hxy]
  let r := hq.lift ⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩ hf
  have hr := hq.lift_comp ⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩ hf
  exact ⟨r, fun x => congrArg (· (.inl x)) hr, fun x => congrArg (· (.inr x)) hr⟩

/-- A simple closed curve that `j` carries into a family of disjoint circles bounding discs in `A`
is null-homotopic in the part of `A` onto which they are folded. -/
theorem exists_loop_of_bounds [T2Space M] {A : Set M} {n : ℕ} {γ : Fin n → Circle → M}
    (hγ : ∀ i, Topology.IsEmbedding (γ i))
    (hd : Pairwise fun i i' => Disjoint (range (γ i)) (range (γ i')))
    (hb : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, Continuous F ∧ range F ⊆ A ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ i u)
    (hj : Topology.IsEmbedding j) {r : C(M, X)} (hr : ∀ x, r (j x) = x)
    (hrA : MapsTo r A (j ⁻¹' A)) {c : Set X} (hc : _root_.Surface.IsSimpleClosedCurve c)
    (hcγ : j '' c ⊆ Manifold3.circleSet γ) :
    ∃ f : C(Circle, j ⁻¹' A), f.Nullhomotopic ∧ Injective f ∧ (range fun u => (f u : X)) = c := by
  have hcj : _root_.Surface.IsSimpleClosedCurve (j '' c) := by
    obtain ⟨τ, hτ, rfl⟩ := hc
    exact ⟨j ∘ τ, hj.comp hτ, range_comp j τ⟩
  obtain ⟨i, hi⟩ := _root_.Surface.Annulus.subset_of_subset_iUnion
    (fun i => (isCompact_range (hγ i).continuous).isClosed) hd hcj hcγ
  have hci := _root_.Surface.Annulus.eq_of_subset ⟨γ i, hγ i, rfl⟩ hcj hi
  obtain ⟨F, hF, hFA, hFγ⟩ := hb i
  let D : C(closedBall (0 : ℂ) 1, j ⁻¹' A) := ⟨fun z => ⟨r (F z), hrA (hFA (mem_range_self z))⟩,
    (r.continuous.comp hF).subtype_mk _⟩
  let k : C(Circle, closedBall (0 : ℂ) 1) := ⟨Circle.toClosedBall, by fun_prop⟩
  have hk : ∀ u, (D (k u) : X) = r (γ i u) := fun u => congrArg r (hFγ _ u rfl)
  refine ⟨D.comp k, (Circle.nullhomotopic_iff_exists_extension_closedBall _).2 ⟨D, fun _ => rfl⟩,
    fun u v huv => (hγ i).injective ?_, ?_⟩
  · obtain ⟨x, -, hx⟩ := hci.ge (mem_range_self u)
    obtain ⟨y, -, hy⟩ := hci.ge (mem_range_self v)
    have := (hk u).symm.trans ((congrArg Subtype.val huv).trans (hk v))
    rw [← hx, ← hy, hr, hr] at this
    rw [← hx, ← hy, this]
  · have : (range fun u => (D (k u) : X)) = r '' range (γ i) := by
      rw [← range_comp]
      exact congrArg range (funext hk)
    exact this.trans (by rw [← hci, image_image]; simp [hr])

end Fold

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {k : ℕ} {W : PointedMatchedCircle k}

/-- The marked disc and its complement cover the surface. -/
theorem markedDisc_union_markedComplement :
    Surface.markedDisc W ∪ Surface.markedComplement W = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := Quot.exists_rep x
  have hz1 := mem_closedBall_zero_iff.1 hz
  have hp : Quot.mk _ ⟨z, hz⟩ = Surface.polar W ‖z‖ (z.arg / (2 * π)) := by
    rw [Surface.polar, dif_pos ⟨norm_nonneg _, hz1⟩]
    refine congrArg (Quot.mk _) (Subtype.ext ?_)
    show z = (‖z‖ : ℂ) * Complex.exp (((2 * π * (z.arg / (2 * π)) : ℝ) : ℂ) * Complex.I)
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Complex.norm_mul_exp_arg_mul_I]
  rcases le_total ‖z‖ (1 / 2) with h | h
  · exact .inl ⟨_, _, ⟨norm_nonneg _, h⟩, hp⟩
  · exact .inr ⟨_, _, ⟨h, hz1⟩, hp⟩

variable {H : AnalyticBorderedDiagram W} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
  {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : W.Surface → Y} {e : H.Surface → Y} {Hα Hβ : Set Y}
  {turn : ℝ → ℝ}

/-- Two compact sets that cover a bordered manifold and meet in the closure of the embedded surface
of a diagram are the bodies of a splitting if one of them has the marked disc on the boundary. -/
theorem isPiece_of_inter_eq (hY : IsBorderedManifold W o φ)
    (hreg : ∀ x, x ≠ H.puncture → (𝓡∂ 3).IsInteriorPoint (e x) ∧
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) (⊤ : ℕ∞) e x ∧ Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x))
    (hemb : Topology.IsEmbedding (({H.puncture}ᶜ : Set H.Surface).domRestrict e))
    (hturn : AnalyticBorderedDiagram.IsTurn H.angle turn)
    (hend : ContinuousOn (fun v : ℝ × ℝ => if v.2 = 0 then φ (Surface.markedCircle W v.1)
      else e (chartPolar H v.2 (turn v.1))) (Icc 0 1 ×ˢ Ico 0 1))
    (hα : IsCompact Hα) (hβ : IsCompact Hβ) (hun : Hα ∪ Hβ = univ)
    (hint : Hα ∩ Hβ = closure (e '' {H.puncture}ᶜ))
    (hb : Hβ ∩ range φ = φ '' Surface.markedDisc W) (hco : H.IsCooriented o e Hβ) :
    IsPiece H o φ e Hα Hβ turn := by
  have hφ := hY.isEmbedding_boundary.1.injective
  have hint' : Hα ∩ Hβ = e '' {H.puncture}ᶜ ∪ range fun t => φ (Surface.markedCircle W t) := by
    rw [hint, closure_surface_of_end (fun x hx => (hreg x hx).2.1.continuousAt) hturn hend,
      ← range_comp]
    rfl
  refine ⟨hY, hreg, hemb, hturn, hend, hun, hint', ?_, hb, hα, hβ, hco⟩
  ext y
  constructor
  · rintro ⟨hy, z, rfl⟩
    rcases (markedDisc_union_markedComplement (W := W)).ge (mem_univ z) with hz | hz
    · rcases hint'.le ⟨hy, (hb.ge (mem_image_of_mem φ hz)).1⟩ with ⟨x, hx, hxz⟩ | ⟨t, ht⟩
      · have h1 := (hreg x hx).1
        rw [hxz] at h1
        exact absurd h1 ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1
          (hY.isEmbedding_boundary.2.le (mem_range_self z)))
      · exact ht ▸ mem_image_of_mem φ (markedCircle_mem t).2
    · exact mem_image_of_mem φ hz
  · rintro ⟨z, hz, rfl⟩
    refine ⟨by_contra fun hA => hA ?_, mem_range_self z⟩
    obtain ⟨z', hz', hzz⟩ := hb.le ⟨(hun.ge (mem_univ (φ z))).resolve_left hA, mem_range_self z⟩
    obtain ⟨t, rfl⟩ := (markedDisc_inter_markedComplement W).le ⟨hφ hzz ▸ hz', hz⟩
    exact (hint'.ge (.inr ⟨t, rfl⟩)).1

/-- A splitting into handlebodies in which the curves of the diagram bound discs: the diagram
represents the manifold. -/
theorem _root_.BorderedFloer.Gluing.IsPiece.represents (h : IsPiece H o φ e Hα Hβ turn)
    (hα : (∃ f : Hα ≃ₜ Manifold3.handlebody (H.genus + k), ∀ y : Hα,
        (y : Y) ∈ e '' {H.puncture}ᶜ ∪ φ '' Surface.markedComplement W ↔
          (f y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (H.genus + k))) ∧
      ∀ a, ∃ D : closedBall (0 : ℂ) 1 → Y, Topology.IsEmbedding D ∧ range D ⊆ Hα ∧
        (∀ z, D z ∈ e '' {H.puncture}ᶜ ∪ φ '' Surface.markedComplement W ↔ ‖(z : ℂ)‖ = 1) ∧
        D '' {z | ‖(z : ℂ)‖ = 1} = alphaCurve H e φ a)
    (hβ : (∃ f : Hβ ≃ₜ Manifold3.handlebody H.genus, ∀ y : Hβ,
        (y : Y) ∈ e '' {H.puncture}ᶜ ∪ φ '' Surface.markedDisc W ↔
          (f y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody H.genus)) ∧
      ∀ b, ∃ D : closedBall (0 : ℂ) 1 → Y, Topology.IsEmbedding D ∧ range D ⊆ Hβ ∧
        (∀ z, D z ∈ e '' {H.puncture}ᶜ ∪ φ '' Surface.markedDisc W ↔ ‖(z : ℂ)‖ = 1) ∧
        D '' {z | ‖(z : ℂ)‖ = 1} = betaCurve H e b) : H.Represents o φ := by
  have hF : ∀ {P : Set W.Surface}, range (Surface.markedCircle W) ⊆ P →
      (e '' {H.puncture}ᶜ ∪ range fun t => φ (Surface.markedCircle W t)) ∪ φ '' P =
        e '' {H.puncture}ᶜ ∪ φ '' P := fun {P} hP => by
    rw [union_assoc, union_eq_right.2 (show (range fun t => φ (Surface.markedCircle W t)) ⊆ φ '' P
      from range_subset_iff.2 fun t => mem_image_of_mem φ (hP (mem_range_self t)))]
  rw [← hF (range_subset_iff.2 fun t => (markedCircle_mem t).2)] at hα
  rw [← hF (range_subset_iff.2 fun t => (markedCircle_mem t).1)] at hβ
  exact ⟨h.bordered, e, Hα, Hβ, turn, h.regular, h.isEmbedding, h.isTurn, h.continuousOn_end,
    h.union_eq, h.inter_eq, ⟨h.fst_boundary, h.snd_boundary⟩, hβ.1, hα.1, fun j => hβ.2 (.inl j),
    fun i => hα.2 (.inl i), fun i => hα.2 (.inr i), h.cooriented⟩

omit [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y] in
/-- A circle of the diagram away from the puncture is a simple closed curve in the manifold. -/
theorem isSimpleClosedCurve_image_range
    (hemb : Topology.IsEmbedding (({H.puncture}ᶜ : Set H.Surface).domRestrict e))
    {γ : Circle → H.Surface} (hγ : Topology.IsEmbedding γ)
    (hp : range γ ⊆ ({H.puncture}ᶜ : Set H.Surface)) :
    _root_.Surface.IsSimpleClosedCurve (e '' range γ) :=
  ⟨fun u => e (γ u), hemb.comp (hγ.codRestrict _ fun u => hp (mem_range_self u)), range_comp e γ⟩

variable (H) in
/-- The curves of the first body, numbered. -/
private def curveIndex : Fin (H.genus + k) ≃ Fin H.alphaCount ⊕ Fin (2 * k) :=
  (finCongr (show H.genus + k = H.alphaCount + 2 * k by
    simp only [AnalyticBorderedDiagram.genus]; omega)).trans finSumFinEquiv.symm

/-- The bodies of a cut splitting are three-manifolds. -/
theorem _root_.BorderedFloer.Gluing.IsCutPiece.isTopologicalManifold {κ μ : E2 → W.Surface}
    {ed : Fin (2 * k) × Bool → ℝ → E2} (h : IsCutPiece H o φ κ μ ed e Hα Hβ turn) :
    TopManifold.IsTopologicalManifold 3 Hα ∧ TopManifold.IsTopologicalManifold 3 Hβ := by
  have hm : ∀ {g : ℕ} {C : Set Y}, (C ≃ₜ Manifold3.handlebody g) →
      TopManifold.IsTopologicalManifold 3 C := fun f =>
    .ofOther (Bridge.isHandlebody_iff_other.2 ⟨f⟩).isTopologicalManifoldWithBoundary
  obtain ⟨⟨_, _, _, hα, -⟩, _, _, _, hβ, -⟩ := h.fst_cut, h.snd_cut
  have h₁ := FloerTheory.BorderedUniqueness.isOfType_outsideSurface h.isPiece
  have h₂ := FloerTheory.BorderedUniqueness.isOfType_insideSurface h.isPiece
  obtain ⟨f₁, -⟩ := hα.exists_homeomorph_handlebody (curveIndex H)
    (isCompact_iff_compactSpace.2 h₁.compactSpace).isClosed h₁
    (FloerTheory.BorderedSides.isSimpleClosedCurve_of_isBallCut hα) h.isPiece.disjoint_alphaCurve
    h.isPiece.isConnected_sdiff_alphaCurve
  obtain ⟨f₂, -⟩ := hβ.exists_homeomorph_handlebody (Equiv.sumEmpty (Fin H.genus) Empty).symm
    (isCompact_iff_compactSpace.2 h₂.compactSpace).isClosed h₂
    (FloerTheory.BorderedSides.isSimpleClosedCurve_of_isBallCut hβ) h.isPiece.disjoint_betaCurve
    h.isPiece.isConnected_sdiff_betaCurve
  exact ⟨hm f₁, hm f₂⟩

/-- **The manifold specified by a bordered diagram.**  The diagram represents the bordered manifold
`Y` if and only if `Y` is by `j` a fundamental domain of an orientation reversing involution `s` of
a closed manifold `M`, of which the double of the diagram is a Heegaard diagram `(A, B, α, β)`.  The
surface is drawn by `e` in `Y`, where its end runs out to the marked circle, and `double` is what
the copies of a part of it in `Y` and in its mirror image make together; `s` keeps the handlebodies
`A` and `B`.  The boundary of `Y` is identified with the surface of the matched circle: the marked
disc is its part in `B`, and the cores of the handles close up the arcs to boundaries of discs in
`A`. -/
theorem _root_.BorderedFloer.AnalyticBorderedDiagram.represents_iff_exists_doubledDiagram
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
    [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : W.Surface → Y} :
    H.Represents o φ ↔ IsBorderedManifold W o φ ∧
    ∃ (M : BordismB.ClosedOrientedManifold 3) (s : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier)
      (j : Y → M.carrier) (e : H.Surface → Y) (turn : ℝ → ℝ)
      (double : Set H.Surface → Set M.carrier) (A B : Set M.carrier)
      (α β : Fin (2 * H.genus) → Circle → M.carrier),
      Involutive s ∧ Manifold.IsDouble o M.orientation j (s ∘ j) ∧
      (∀ x, x ≠ H.puncture → (𝓡∂ 3).IsInteriorPoint (e x) ∧
        ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ e x ∧ Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x)) ∧
      Topology.IsEmbedding (({H.puncture}ᶜ : Set H.Surface).domRestrict e) ∧
      AnalyticBorderedDiagram.IsTurn H.angle turn ∧
      ContinuousOn (fun v : ℝ × ℝ => if v.2 = 0 then φ (Surface.markedCircle W v.1)
        else e (H.endChart.symm ((v.2 : ℂ) * Complex.exp ((turn v.1 : ℂ) * Complex.I))))
        (Icc 0 1 ×ˢ Ico 0 1) ∧
      (∀ C, double C = closure (j '' (e '' (C \ {H.puncture}))) ∪
        s '' closure (j '' (e '' (C \ {H.puncture})))) ∧
      Manifold3.IsPointedHeegaardDiagram (2 * H.genus) 1 A B α β
        (fun _ => j (φ (Surface.markedCircle W 0))) ∧ s '' A = A ∧ s '' B = B ∧
      A ∩ B = double univ ∧ Manifold3.circleSet α = double H.alphaSet ∧
      Manifold3.circleSet β = double H.betaSet ∧ H.IsCooriented o e (j ⁻¹' B) ∧
      TopManifold.IsTopologicalManifold 3 (j ⁻¹' A) ∧
      TopManifold.IsTopologicalManifold 3 (j ⁻¹' B) ∧
      j ⁻¹' B ∩ range φ = φ '' Surface.markedDisc W ∧
      ∀ i, ∃ F : closedBall (0 : ℂ) 1 → Y, Topology.IsEmbedding F ∧ range F ⊆ j ⁻¹' A ∧
        F '' {z | ‖(z : ℂ)‖ = 1} =
          e '' (range (H.arc i) \ {H.puncture}) ∪ φ '' Surface.handleCore W i := by
  constructor
  · intro h
    obtain ⟨κ, ed, hκs, hκi, hκf, hκc⟩ := exists_outsideSeamDisc W
    have hκ : IsOutsideDisc W κ ed := ⟨hκs, hκi, hκf, hκc⟩
    obtain ⟨μ, hμs, hμi, hμf⟩ := exists_markedSeamDisc W
    have hμ : IsMarkedDisc W μ := ⟨hμs, hμi, hμf⟩
    obtain ⟨e, Hα, Hβ, turn, hP⟩ := exists_isCutPiece h hκ hμ
    obtain ⟨M, s, j, double, A, B, α, β, hs, hj, hdouble, hD, hsA, hsB, hAB, hα, hβ, rfl, rfl⟩ :=
      hP.exists_doubledDiagram hκ hμ
    have hp := hP.isPiece
    refine ⟨h.1, M, s, j, e, turn, double, A, B, α, β, hs, hj, hp.regular, hp.isEmbedding,
      hp.isTurn, hp.continuousOn_end, hdouble, hD, hsA, hsB, hAB, hα, hβ, hp.cooriented,
      hP.isTopologicalManifold.1, hP.isTopologicalManifold.2, hp.snd_boundary, fun i => ?_⟩
    obtain ⟨_, _, _, hG, -⟩ := hP.fst_cut
    obtain ⟨F, hF, hFA, -, hFc⟩ := hG.exists_spanningDisc (.inr i)
    exact ⟨F, hF, hFA, hFc⟩
  rintro ⟨hY, M, s, j, e, turn, double, A, B, α, β, hs, ⟨hj, -⟩, hreg, hemb, hturn, hend,
    hdouble, hD, hsA, hsB, hAB, hα, hβ, hco, hA, hB, hb, harc⟩
  have := hY.compactSpace
  have hsplit := hD.isHeegaardSplitting
  obtain ⟨f₁, -⟩ := hsplit.exists_homeomorph_fst
  obtain ⟨f₂, -⟩ := hsplit.exists_homeomorph_snd
  have hcpt : ∀ {C : Set M.carrier}, (C ≃ₜ Manifold3.handlebody (2 * H.genus)) →
      IsCompact (j ⁻¹' C) := fun f => by
    have := isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody (2 * H.genus))
    exact ((isCompact_iff_compactSpace.2 f.symm.compactSpace).isClosed.preimage
      hj.1.continuous).isCompact
  have hint : j ⁻¹' A ∩ j ⁻¹' B = closure (e '' {H.puncture}ᶜ) := by
    rw [← preimage_inter, hAB, hdouble, ← compl_eq_univ_sdiff, hj.1.closure_image_eq,
      preimage_union, preimage_image_eq _ hj.1.injective, union_eq_left]
    rintro x ⟨_, ⟨y, hy, rfl⟩, hyx⟩
    exact ((hj.2.2.2 x y).1 hyx.symm).1 ▸ hy
  have hP : IsPiece H o φ e (j ⁻¹' A) (j ⁻¹' B) turn :=
    isPiece_of_inter_eq hY hreg hemb hturn hend (hcpt f₁) (hcpt f₂)
      (by rw [← preimage_union, hsplit.union_eq_univ, preimage_univ]) hint hb hco
  -- the closed manifold folds onto the fundamental domain
  obtain ⟨r, hr, hr'⟩ := exists_fold hj.1 hj.2.1 hj.2.2.1 fun x y h => ((hj.2.2.2 x y).1 h).1
  have hrC : ∀ {C : Set M.carrier}, s '' C = C → MapsTo r C (j ⁻¹' C) := fun {C} hC x hx => by
    rcases hj.2.2.1.ge (mem_univ x) with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rwa [mem_preimage, hr]
    · rw [mem_preimage, hr']
      have := hC.le (mem_image_of_mem s hx)
      rwa [comp_apply, hs] at this
  -- the curves are null-homotopic in the bodies
  have hsub : ∀ {C D : Set H.Surface}, C ⊆ ({H.puncture}ᶜ : Set H.Surface) → C ⊆ D →
      j '' (e '' C) ⊆ double D := fun {C D} hC hCD => by
    have hCp : C ⊆ D \ {H.puncture} := fun x hx => ⟨hCD hx, hC hx⟩
    rw [hdouble]
    exact ((image_mono (image_mono hCp)).trans subset_closure).trans subset_union_left
  have hloopα : ∀ a, ∃ f : C(Circle, j ⁻¹' A), f.Nullhomotopic ∧ Injective f ∧
      (range fun u => (f u : Y)) = alphaCurve H e φ a := by
    rintro (i | i)
    · refine exists_loop_of_bounds hD.lower_isEmbedding hD.lower_disjoint (fun i => ?_)
        hj.1.isEmbedding hr (hrC hsA) (isSimpleClosedCurve_image_range hemb
          (H.circle_spec.2.1 i).1.isEmbedding (range_alpha_subset i))
        ((hsub (D := H.alphaSet) (range_alpha_subset i) fun x hx =>
          .inl (.inr (mem_iUnion.2 ⟨i, hx⟩))).trans hα.ge)
      obtain ⟨F, hF, hFA, -, hFα⟩ := hD.lower_bounds i
      exact ⟨F, hF.continuous, hFA, hFα⟩
    · obtain ⟨F, hF, hFA, hFc⟩ := harc i
      exact exists_loop_of_disc hF hFA hFc
  have hloopβ : ∀ b, ∃ f : C(Circle, j ⁻¹' B), f.Nullhomotopic ∧ Injective f ∧
      (range fun u => (f u : Y)) = betaCurve H e b := by
    rintro (i | i)
    · refine exists_loop_of_bounds hD.upper_isEmbedding hD.upper_disjoint (fun i => ?_)
        hj.1.isEmbedding hr (hrC hsB) (isSimpleClosedCurve_image_range hemb
          (H.circle_spec.1 i).1.isEmbedding (range_beta_subset i))
        ((hsub (range_beta_subset i) (subset_iUnion (fun j => range (H.beta j)) i)).trans hβ.ge)
      obtain ⟨F, hF, hFB, -, hFβ⟩ := hD.upper_bounds i
      exact ⟨F, hF.continuous, hFB, hFβ⟩
    · exact i.elim
  -- the bodies are handlebodies
  have hemb : ∀ {C : Set M.carrier} (f : C ≃ₜ Manifold3.handlebody (2 * H.genus)),
      Topology.IsEmbedding fun x : j ⁻¹' C => f ⟨j x, x.2⟩ := fun {C} f => f.isEmbedding.comp
    ((hj.1.isEmbedding.comp Topology.IsEmbedding.subtypeVal).codRestrict C fun x => x.2)
  refine hP.represents
    (exists_handlebody_of_loops hP.isCompact_fst hA ?_ (hP.boundary_fst hA hB)
      (FloerTheory.BorderedUniqueness.isOfType_outsideSurface hP) (hemb f₁) (curveIndex H) ?_ hloopα
      hP.disjoint_alphaCurve hP.isConnected_sdiff_alphaCurve)
    (exists_handlebody_of_loops hP.isCompact_snd hB ?_ (hP.boundary_snd hA hB)
      (FloerTheory.BorderedUniqueness.isOfType_insideSurface hP) (hemb f₂)
      (Equiv.sumEmpty (Fin H.genus) Empty).symm ?_ hloopβ hP.disjoint_betaCurve
      hP.isConnected_sdiff_betaCurve)
  · exact union_subset ((subset_union_left.trans hP.inter_eq.ge).trans inter_subset_left)
      (hP.fst_boundary.ge.trans inter_subset_left)
  · rintro (i | i)
    · exact (image_mono (range_alpha_subset i)).trans subset_union_left
    · exact union_subset_union (image_mono fun x hx => hx.2)
        (image_mono fun x ⟨_, r, _, hr, hx⟩ => ⟨r, _, hr, hx⟩)
  · exact union_subset ((subset_union_left.trans hP.inter_eq.ge).trans inter_subset_right)
      (hP.snd_boundary.ge.trans inter_subset_left)
  · rintro (i | i)
    · exact (image_mono (range_beta_subset i)).trans subset_union_left
    · exact i.elim

end BorderedFloer.Doubling
