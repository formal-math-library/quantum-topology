/-
Values of ribbon graphs in the surgery on the unknot with framing `0`, with classes of the
manifold.
-/
import Canon.Lemmas.CGP.Keychain.Model
import Canon.Lemmas.CGP.EmptyValue
import Canon.Lemmas.CGP.Modification.CubeClass
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.CGP.SphereClassCobordism
import Canon.Lemmas.CGP.SurgeryChart
import Canon.Lemmas.CGP.SurgeryCobordism
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.RibbonGraph.LoopSystem
import Canon.Lemmas.SingularCohomology.One

/-!
# Ribbon graphs in the surgery on the unknot with framing `0`

Let a ribbon graph `T` of a manifold be presented by a knot of
framing `0` and the other ribbons of a diagram `Λ`, let the colours of `T` have degree `0`,
and let a class of the whole manifold take the value of `α`, not an integer, on the meridians of
the knot.  The class vanishes on the meridians of `T`, as they bound discs in the
manifold, so the triple is compatible and the presentation is computable: a value of `F'` on `Λ`,
with the Kirby colour of degree `α` on the knot, is a value of `N`.

## Main results

* `AlgebraicTopology.singularCohomologyB.evalLoop_circleLoop_eq_zero`: a class vanishes on a
  closed curve that extends to a disc.
* `CGP.isCompatible_of_class`: a class of the manifold is compatible with colours of degree `0`.
* `CGP.surgeryDrawing`: the drawing of a graph through the surgery map.
* `CGP.isSurgeryValue_of_class`: the value of `N`.
* `CGP.DecoratedCobordism.isValue_ofClosedClass_of_class`: the value of `Z`.
* `CGP.evalLoop_circleLoop_eq_of_roundWinding`: meridians of the round circle by winding.
* `CGP.Keychain.closedKeychain`, `CGP.Keychain.isValue_closedKeychain`: the closed keychain in
  `S² × S¹` and its value; `CGP.Keychain.evalLoop_meridian_of_loop`: the colour of its knot.
-/

open scoped Manifold ContDiff
open AlgebraicTopology QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Metric Set

noncomputable section

universe v

/-- A class of the first cohomology vanishes on a closed curve that extends to the disc. -/
theorem AlgebraicTopology.singularCohomologyB.evalLoop_circleLoop_eq_zero {R : Type}
    [CommRing R] {X : Type} [TopologicalSpace X] {A : Type v} [AddCommGroup A] [Module R A]
    (μ : C(Circle, X)) {f : ℂ → X} (hf : ContinuousOn f (closedBall 0 1))
    (hμ : ∀ z : Circle, μ z = f z) (w : singularCohomologyB R X A 1) :
    singularCohomologyB.evalLoop R A (FundamentalGroup.circleLoop μ) w = 0 := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let j : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩, by fun_prop⟩
  let g : C(closedBall (0 : ℂ) 1, X) := ⟨fun x => f x, hf.domRestrict⟩
  rw [singularCohomologyB.evalLoop_congr _
    ((FundamentalGroup.circleLoop j).map g.continuous) (fun t => hμ _) w,
    ← singularCohomologyB.evalLoop_map,
    (subsingleton_singularCohomology_one (R := R) (X := closedBall (0 : ℂ) 1)
      (A := A)).elim (singularCohomologyB.map R A 1 g w) 0, map_zero]

namespace RibbonGraphB

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}

/-- All but the first of a system of framed closed curves form a system. -/
theorem IsLoopSystem.tail {γ ν : Fin (n + 1) → ℝ → ℝ × ℝ × ℝ} (h : IsLoopSystem γ ν) :
    IsLoopSystem (Fin.tail γ) (Fin.tail ν) where
  strand_contDiff r := h.strand_contDiff r.succ
  framing_contDiff r := h.framing_contDiff r.succ
  periodic r := h.periodic r.succ
  independent r := h.independent r.succ
  injective r r' s hs s' hs' e :=
    ⟨Fin.succ_injective _ (h.injective r.succ r'.succ s hs s' hs' e).1,
      (h.injective r.succ r'.succ s hs s' hs' e).2⟩
  mem_openCube r := h.mem_openCube r.succ

/-- A closed curve of a system takes on the period `[0, 1]` all its values. -/
theorem IsLoopSystem.exists_mem_Icc {γ ν : Fin n → ℝ → ℝ × ℝ × ℝ} (h : IsLoopSystem γ ν)
    (r : Fin n) (t : ℝ) : ∃ s ∈ Icc (0 : ℝ) 1, γ r s = γ r t := by
  refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
  have h1 := (h.periodic r).1.sub_int_mul_eq (x := t) ⌊t⌋
  rwa [mul_one] at h1

/-- The part of the figure of a system off its first curve is the figure of the other curves. -/
theorem Diagram.figure_ofLoops_tail {γ ν : Fin (n + 1) → ℝ → ℝ × ℝ × ℝ} (h : IsLoopSystem γ ν)
    (col : Fin (n + 1) → C) :
    ({z ∈ (Diagram.ofLoops h col).figure.1 | ∀ (_ : Fin 1) s, z.1 ≠ γ 0 s},
      (Diagram.ofLoops h col).figure.2) = (Diagram.ofLoops h.tail (Fin.tail col)).figure := by
  rw [figure_ofLoops, figure_ofLoops]
  refine Prod.ext (Set.ext fun z => ?_) rfl
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨⟨r, hr⟩, hz⟩
    induction r using Fin.cases with
    | zero =>
      obtain ⟨s, hs, a, -, b, -, c, rfl⟩ := hr
      exact absurd rfl (hz 0 s)
    | succ r => exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩
    refine ⟨⟨r.succ, hr⟩, fun _ t ht => ?_⟩
    obtain ⟨s, hs, a, -, b, -, c, rfl⟩ := hr
    obtain ⟨s', hs', e⟩ := h.exists_mem_Icc 0 t
    exact Fin.succ_ne_zero r (h.injective r.succ 0 s hs s' hs' (ht.trans e.symm)).1

end RibbonGraphB

namespace CGP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A class of the whole manifold, read in the complement of a ribbon graph with colours of
degree `0`, is compatible with the graph: the meridians bound discs in the manifold. -/
theorem isCompatible_of_class {r : ℕ} [NeZero r] (T : InManifold (WeightModuleB r) o)
    (hT : ∀ (e : Set M) (X : WeightModuleB r), T.IsEdge e X → WeightModuleB.hasDegree r 0 X)
    (ι : C(↥(T.support)ᶜ, M)) (hι : ∀ y, ι y = y)
    (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    IsCompatible r T (singularCohomologyB.map ℤ _ 1 ι w) := by
  intro e X he μ hμ
  obtain ⟨N, β, -, hdisc, hβ, -, -, -, -, hμβ⟩ := hμ
  have h0 : singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (FundamentalGroup.circleLoop μ) (singularCohomologyB.map ℤ _ 1 ι w) = 0 := by
    rw [singularCohomologyB.evalLoop_map]
    exact singularCohomologyB.evalLoop_circleLoop_eq_zero (ι.comp μ)
      (f := fun x => β (x.re, x.im, 0))
      (hβ.continuousOn.comp (by fun_prop) fun x hx => hdisc x hx)
      (fun z => (hι _).trans (hμβ z)) w
  rw [h0]
  exact hT e X he

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L}

/-- A meridian disc of a ribbon meets no other ribbon, even outside the standard period of an
annulus. -/
theorem ne_strand_of_isMeridianDisc {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {ρ₀ ρ : Fin Λ.graph.ribbons} (ha : Λ.graph.annular ρ₀ = true) (hne : ρ ≠ ρ₀)
    {p u v : ℝ × ℝ × ℝ} (h : Λ.IsMeridianDisc ρ p u v) {x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≤ 1)
    (t : ℝ) : p + x • u + y • v ≠ Λ.strand ρ₀ t := by
  intro ht
  obtain ⟨s, hs, rfl, hdisc, -⟩ := h
  have hmem : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hfr : Λ.strand ρ₀ (Int.fract t) = Λ.strand ρ₀ t := by
    have h1 := (Λ.annular_periodic ρ₀ ha).1.sub_int_mul_eq (x := t) ⌊t⌋
    rwa [mul_one] at h1
  rw [← hfr] at ht
  obtain ⟨rfl, rfl⟩ := hdisc x y hxy (ht ▸ Or.inl (mem_iUnion.2 ⟨ρ₀, _, hmem, rfl⟩))
  simp only [zero_smul, add_zero] at ht
  exact hne (Λ.strand_injective ρ ρ₀ s _ (Ioo_subset_Icc_self hs) hmem ht).1

/-- The points of space read in the complement of the link form an open set. -/
theorem isOpen_preimage_complement :
    IsOpen (sphereChart ⁻¹'
      (L.complement : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
  L.complement.isOpen.preimage continuous_sphereChart

/-- The drawing of a diagram that avoids the link through the surgery map after the inverse
stereographic projection. -/
def surgeryDrawing {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ)
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (hD : D.support ⊆ sphereChart ⁻¹'
      (L.complement : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    InManifold.Drawing C o :=
  InManifold.Drawing.mk D (sphereChart ⁻¹' L.complement) (φ ∘ sphereChart)
    isOpen_preimage_complement hD
    (fun q hq => (contMDiffAt_comp_sphereChart (q := q) hφ hq).1.contMDiffWithinAt)
    (hφ.injOn.comp sphereChart_injective.injOn (mapsTo_preimage _ _))
    fun q hq => (contMDiffAt_comp_sphereChart (q := q) hφ hq).2

variable {r : ℕ} [NeZero r] {T : InManifold (WeightModuleB r) o}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Tb : Knot.Tube L}
  {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty}
  {ρ₀ : Fin Λ.graph.ribbons}

/-- A value of `F'` on a presentation by a knot with framing `0`, coloured by the Kirby colour of
degree `α`, not an integer, is a value of `N` for a graph with colours of degree `0` and a class
of the manifold with the value of `α` on the meridians of the knot. -/
theorem isSurgeryValue_of_class (h4 : ¬ 4 ∣ r) {α : ℂ}
    (hα : ∀ n : ℤ, α ≠ n) (hP : IsSurgeryPresentation Tb φ Λ (fun _ => ρ₀) T)
    (hlk : (Tb.corePair 0).sphereLinkingNumber 0 1 = 0)
    (hT : ∀ (e : Set M) (X : WeightModuleB r), T.IsEdge e X → WeightModuleB.hasDegree r 0 X)
    (ι : C(↥(T.support)ᶜ, M)) (hι : ∀ y, ι y = y)
    (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (hw : ∀ p u v : ℝ × ℝ × ℝ, Λ.IsMeridianDisc ρ₀ p u v →
      ∀ μ : C(Circle, M),
        (∀ z : Circle, μ z = φ (sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v))) →
        singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w =
          ((α : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    {v : ℂ} (hv : IsKirbyColouredValue r Λ (fun _ : Fin 1 => ρ₀) (fun _ => α) v) :
    IsSurgeryValue r T (singularCohomologyB.map ℤ _ 1 ι w) v := by
  classical
  let g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
    fun ρ => if ρ = ρ₀ then ((α : ℂ) : ℂ ⧸ _) else 0
  have hg : IsPresentationColouring Tb φ Λ (fun _ => ρ₀) T
      (singularCohomologyB.map ℤ _ 1 ι w) g := by
    refine ⟨hP, fun ρ p u v' hd μ hμ => ?_⟩
    have hμ' : ∀ z : Circle, (ι.comp μ) z =
        φ (sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v')) := fun z => (hι _).trans (hμ z)
    rw [singularCohomologyB.evalLoop_map]
    by_cases hρ : ρ = ρ₀
    · subst hρ
      rw [show g ρ = ((α : ℂ) : ℂ ⧸ _) from if_pos rfl]
      exact hw p u v' hd (ι.comp μ) hμ'
    · rw [show g ρ = 0 from if_neg hρ]
      obtain ⟨-, -, -, -, -, he, -⟩ := id hP.1
      have hmem : ∀ x ∈ closedBall (0 : ℂ) 1,
          sphereChart (p + x.re • u + x.im • v') ∈ L.complement := fun x hx =>
        sphereChart_mem_complement_of_forall_ne (fun i => (hP.2.2.1 i).2.2) fun i =>
          ne_strand_of_isMeridianDisc (hP.2.2.1 i).1 hρ hd (by
            have h1 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg x) (mem_closedBall_zero_iff.1 hx)
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
            linarith)
      refine singularCohomologyB.evalLoop_circleLoop_eq_zero (ι.comp μ)
        (f := fun x => φ (sphereChart (p + x.re • u + x.im • v'))) ?_ hμ' w
      rw [continuousOn_iff_continuous_domRestrict]
      exact he.continuous.comp
        ((continuous_sphereChart.comp (by fun_prop)).subtype_mk fun x : closedBall (0 : ℂ) 1 =>
          hmem x x.2)
  refine ⟨h4, isCompatible_of_class T hT ι hι w, 1, L, Tb, φ, Λ,
    fun _ => ρ₀, g, fun _ => α, v,
    ⟨hg, Or.inl ⟨one_ne_zero, fun _ k hk => ?_⟩⟩, fun _ => (if_pos rfl).symm, hv, ?_⟩
  · rw [show g ρ₀ = ((α : ℂ) : ℂ ⧸ _) from if_pos rfl, QuotientAddGroup.eq] at hk
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 hk
    rw [zsmul_eq_mul] at hm
    exact hα (k - 2 * m) (by push_cast; linear_combination hm)
  · have hB : L.linkingMatrix (fun i => (Tb.corePair i).sphereLinkingNumber 0 1)
        = 0 := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [Knot.Link.linkingMatrix, hlk]
    have e : (0 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ) =
        Matrix.diagonal fun _ => (0 : ℝ) := by
      ext i j
      fin_cases i; fin_cases j
      simp
    rw [hB, surgeryNormalization, e, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
    simp

/-- **Closed decorated cobordisms with a class of the manifold.**  In a closed connected
3-manifold with first Betti number `1` the closed decorated cobordism of a graph with colours of
degree `0`, one of them projective, and minus a class of the manifold has the value
`δ ^ n η λ F'`. -/
theorem DecoratedCobordism.isValue_ofClosedClass_of_class {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    (h4 : ¬ 4 ∣ r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
    [IsManifold (𝓡∂ (2 + 1)) ∞ M] [BoundarylessManifold (𝓡∂ (2 + 1)) M]
    (o : Manifold.Orientation (𝓡∂ (2 + 1)) M) (hb : bettiNumber 1 M = 1)
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Tb : Knot.Tube L}
    (hlk : (Tb.corePair 0).sphereLinkingNumber 0 1 = 0)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty}
    {ρ₀ : Fin Λ.graph.ribbons} (P : InManifold.Drawing (WeightModuleB r) o)
    (hP : IsSurgeryPresentation Tb φ Λ (fun _ => ρ₀) P.graph)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (P.diagram.colouring.ribbon ρ))
    (hproj : ∃ ρ, Projective (P.diagram.colouring.ribbon ρ))
    (ι : C(↥(P.graph.support)ᶜ, M)) (hι : ∀ y, ι y = y)
    (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (hw : ∀ p u v : ℝ × ℝ × ℝ, Λ.IsMeridianDisc ρ₀ p u v →
      ∀ μ : C(Circle, M),
        (∀ z : Circle, μ z = φ (sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v))) →
        singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w =
          ((α : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (n : ℤ) {v : ℂ}
    (hv : IsKirbyColouredValue r Λ (fun _ : Fin 1 => ρ₀) (fun _ => α) v) :
    have : ConnectedSpace (BordismB.ofClosed (M := (DecoratedSurface.empty r).surface)
      (N := (DecoratedSurface.empty r).surface) M o).carrier := inferInstanceAs (ConnectedSpace M)
    (DecoratedCobordism.ofClosedClass (E := DecoratedSurface.empty r)
      (E' := DecoratedSurface.empty r) (BordismB.ofClosed M o) P (singularCohomologyB.map ℤ _ 1 ι w)
      (isCompatible_of_class P.graph (fun e X he => by
        obtain ⟨ρ, rfl⟩ := he.exists_ribbon
        exact hdeg ρ) ι hι w) hproj n).IsValue
      ((lambda r * deltaPlus r) ^ n * (eta r * lambda r * v)) := by
  intro
  have hs := isSurgeryValue_of_class h4 hα hP hlk (fun e X he => by
    obtain ⟨ρ, rfl⟩ := he.exists_ribbon
    exact hdeg ρ) ι hι w hw hv
  have h := DecoratedCobordism.isValue_ofClosedClass_of_isSurgeryValue
    (E := DecoratedSurface.empty r) (E' := DecoratedSurface.empty r) (BordismB.ofClosed M o) P
    (singularCohomologyB.map ℤ _ 1 ι w) (isCompatible_of_class P.graph (fun e X he => by
        obtain ⟨ρ, rfl⟩ := he.exists_ribbon
        exact hdeg ρ) ι hι w) hproj n hr h4 hs
  rw [show bettiNumber 1 (BordismB.ofClosed (M := (DecoratedSurface.empty r).surface)
      (N := (DecoratedSurface.empty r).surface) M o).carrier = 1 from hb, map_one, pow_one] at h
  exact h

/-- The value of a class on the image of the boundary of a meridian disc of the round circle is
its value on the image of any loop that winds once around the circle. -/
theorem evalLoop_circleLoop_eq_of_roundWinding
    {ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hψ : ∀ p : ℝ × ℝ × ℝ, ψ (sphereChart p) = roundChart p) {M : Type} [TopologicalSpace M]
    {A : Type v} [AddCommGroup A] (f : C(roundLink.complement, M))
    (w : singularCohomologyB ℤ M A 1) {x : roundLink.complement} (γ : Path x x)
    (hγ : roundWinding ψ hψ x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd 1)
    (X : C) {ρ : Fin (Diagram.roundAnnulus X true).graph.ribbons} {p u v : ℝ × ℝ × ℝ}
    (hd : (Diagram.roundAnnulus X true).IsMeridianDisc ρ p u v)
    (ν : C(Circle, roundLink.complement))
    (hν : ∀ z : Circle, (ν z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v)) :
    singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop (f.comp ν)) w =
      singularCohomologyB.evalLoop ℤ A γ (singularCohomologyB.map ℤ A 1 f w) := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace roundLink.complement := isPathConnected_iff_pathConnectedSpace.1 (by
    rw [Knot.Tube.coe_complement_eq_compl_range roundLink]
    exact (roundLinkTube.isPathConnected_compl_range 0))
  rw [← singularCohomologyB.evalLoop_congr ((FundamentalGroup.circleLoop ν).map f.continuous)
      (FundamentalGroup.circleLoop (f.comp ν)) (fun _ => rfl), ← singularCohomologyB.evalLoop_map,
    singularCohomologyB.evalLoop_eq_equivHom x _ (FundamentalGroup.circleLoop ν)
      (PathConnectedSpace.somePath _ _),
    singularCohomologyB.evalLoop_eq_equivHom x _ γ (Path.refl x)]
  congr 2
  refine roundWinding_injective ψ hψ x ?_
  rw [roundWinding_transport, roundWinding_transport, hγ,
    roundWinding_circleLoop_of_isMeridianDisc ψ hψ X hd ν hν]

namespace Keychain

/-- The product `S² × S¹` is path connected. -/
theorem pathConnectedSpace_space : PathConnectedSpace Space := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
    inferInstance
  exact ofProd.surjective.pathConnectedSpace ofProd.continuous

/-- The product `S² × S¹` is connected. -/
instance : ConnectedSpace Space :=
  have := pathConnectedSpace_space
  inferInstance

/-- The product `S² × S¹` has first Betti number `1`. -/
theorem bettiNumber_one_space : bettiNumber 1 Space = 1 := by
  rw [bettiNumber_eq_of_homotopyEquiv 1 ofProd.toHomeomorph.symm.toHomotopyEquiv]
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  obtain ⟨p⟩ := (inferInstance : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  have : Unique (FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p) :=
    { default := 1, uniq := fun _ => Subsingleton.elim _ _ }
  exact bettiNumber_one_of_abelianization_mulEquiv_int _ (p, (1 : Circle))
    ((((FundamentalGroup.prodMulEquiv p (1 : Circle)).trans MulEquiv.uniqueProd).trans
      (Circle.fundamentalGroupEquiv 1)).abelianizationCongr.trans Abelianization.equivOfComm.symm)

/-- The class of `S² × S¹` with the value `a` on a loop of winding `1`. -/
def windingClass {A : Type v} [AddCommGroup A] (a : A) : singularCohomologyB ℤ Space A 1 :=
  singularCohomologyB.map ℤ A 1 winding (circleValueClass A a)

/-- The value of the class on a loop is its winding times `a`. -/
theorem evalLoop_windingClass {A : Type v} [AddCommGroup A] (a : A) {x : Space} (γ : Path x x) :
    singularCohomologyB.evalLoop ℤ A γ (windingClass a) =
      Multiplicative.toAdd (Circle.fundamentalGroupEquiv (winding x)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map winding.continuous)))) • a :=
  evalLoop_map_circleValueClass winding a γ

/-- The curves of a system other than a curve of the link avoid the link. -/
theorem support_ofLoops_tail_subset {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {N : ℕ} {γ ν : Fin (N + 1) → ℝ → ℝ × ℝ × ℝ} (h : IsLoopSystem γ ν)
    (col : Fin (N + 1) → C)
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Tb : Knot.Tube L}
    (hann : IsAnnulusOf (fun x => Tb 0 x) (Diagram.ofLoops h col) (0 : Fin (N + 1))) :
    (Diagram.ofLoops h.tail (Fin.tail col)).support ⊆
      sphereChart ⁻¹' (L.complement : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  rintro q (hq | hq)
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hq
    refine sphereChart_mem_complement_of_forall_ne (κ := fun _ : Fin 1 => (0 : Fin (N + 1)))
      (fun i => by rwa [Subsingleton.elim i 0]) fun _ t ht => ?_
    obtain ⟨s', hs', e⟩ := h.exists_mem_Icc 0 t
    exact Fin.succ_ne_zero r (h.injective r.succ 0 s hs s' hs' (ht.trans e.symm)).1
  · obtain ⟨c, -⟩ := mem_iUnion.1 hq
    exact c.elim0

variable {r : ℕ} [NeZero r] {N : ℕ} {γ ν : Fin (N + 1) → ℝ → ℝ × ℝ × ℝ}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Tb : Knot.Tube L}
  {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Space}

/-- The drawing in `S² × S¹` of the curves of a system other than the surgery knot. -/
def drawing (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 orientation φ)
    (h : IsLoopSystem γ ν) (col : Fin (N + 1) → WeightModuleB r)
    (hann : IsAnnulusOf (fun x => Tb 0 x) (Diagram.ofLoops h col) (0 : Fin (N + 1))) :
    InManifold.Drawing (WeightModuleB r) orientation :=
  surgeryDrawing hφ (Diagram.ofLoops h.tail (Fin.tail col))
    (support_ofLoops_tail_subset h col hann)

variable (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 orientation φ)
  (h : IsLoopSystem γ ν) (col : Fin (N + 1) → WeightModuleB r)
  (hann : IsAnnulusOf (fun x => Tb 0 x) (Diagram.ofLoops h col) (0 : Fin (N + 1)))

/-- The system is a surgery presentation of the graph of the drawing. -/
theorem isSurgeryPresentation_drawing :
    IsSurgeryPresentation Tb φ (Diagram.ofLoops h col) (fun _ => (0 : Fin (N + 1)))
      (drawing hφ h col hann).graph :=
  ⟨hφ, Function.injective_of_subsingleton _, fun i => ⟨rfl, rfl, by rwa [Subsingleton.elim i 0]⟩,
    ((drawing hφ h col hann).figure_graph).trans
      (congrArg (Figure.image (𝓡∂ 3) (φ ∘ sphereChart)) (Diagram.figure_ofLoops_tail h col).symm)⟩

variable (hdeg : ∀ j, WeightModuleB.hasDegree r 0 (Fin.tail col j))
  (hproj : ∃ j, Projective (Fin.tail col j)) (a : ℂ) (n : ℤ)

/-- The inclusion of the complement of the graph into `S² × S¹`. -/
def complVal : C(↥((drawing hφ h col hann).graph.support)ᶜ, Space) :=
  ⟨Subtype.val, continuous_subtype_val⟩

include hdeg in
/-- The winding class is compatible with the graph. -/
theorem isCompatible_drawing :
    IsCompatible r (drawing hφ h col hann).graph (singularCohomologyB.map ℤ _ 1
      (complVal hφ h col hann)
      (windingClass ((a : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))) :=
  isCompatible_of_class _ (fun e X he => by
    obtain ⟨ρ, rfl⟩ := he.exists_ribbon
    exact hdeg ρ) _ (fun _ => rfl) _

/-- The closed keychain: `S² × S¹` with the graph of the drawing, minus the class of winding
times `a`, and the weight `n`. -/
def closedKeychain :
    DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r) :=
  haveI : ConnectedSpace (BordismB.ofClosed (M := (DecoratedSurface.empty r).surface)
    (N := (DecoratedSurface.empty r).surface) Space orientation).carrier :=
    inferInstanceAs (ConnectedSpace Space)
  DecoratedCobordism.ofClosedClass (E := DecoratedSurface.empty r)
    (E' := DecoratedSurface.empty r) (BordismB.ofClosed Space orientation)
    (drawing hφ h col hann) _ (isCompatible_drawing hφ h col hann hdeg a) hproj n

include hdeg hproj in
/-- A value of `F'` on the system gives the value `δ ^ n η λ F'` of the closed keychain, when the
winding of the meridians of the knot times `a` is `α`, not an integer, modulo `2`. -/
theorem isValue_closedKeychain (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) {α : ℂ} (hα : ∀ m : ℤ, α ≠ m)
    (hlk : (Tb.corePair 0).sphereLinkingNumber 0 1 = 0)
    (hw : ∀ p u v : ℝ × ℝ × ℝ,
      (Diagram.ofLoops h col).IsMeridianDisc (0 : Fin (N + 1)) p u v →
      ∀ μ : C(Circle, Space),
        (∀ z : Circle, μ z = φ (sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v))) →
        singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ)
          (windingClass ((a : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) =
          ((α : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    {v : ℂ} (hv : IsKirbyColouredValue r (Diagram.ofLoops h col) (fun _ : Fin 1 => (0 : Fin (N + 1)))
      (fun _ => α) v) :
    (closedKeychain hφ h col hann hdeg hproj a n).IsValue
      ((lambda r * deltaPlus r) ^ n * (eta r * lambda r * v)) :=
  DecoratedCobordism.isValue_ofClosedClass_of_class hr h4 hα orientation bettiNumber_one_space hlk
    (drawing hφ h col hann) (isSurgeryPresentation_drawing hφ h col hann) hdeg hproj _
    (fun _ => rfl) _ hw n hv

include h in
/-- A meridian disc of a first curve that is the round circle is one of the round annulus. -/
theorem isMeridianDisc_roundAnnulus (h0 : γ 0 = roundStrand) (X : WeightModuleB r)
    {p u v : ℝ × ℝ × ℝ}
    (hd : (Diagram.ofLoops h col).IsMeridianDisc (0 : Fin (N + 1)) p u v) :
    (Diagram.roundAnnulus X true).IsMeridianDisc (0 : Fin 1) p u v := by
  obtain ⟨s, hs, hp, hdisc, hdet⟩ := hd
  refine ⟨s, hs, hp.trans (congrFun h0 s), fun x y hxy hm => hdisc x y hxy ?_, ?_⟩
  · rw [Diagram.roundAnnulus_support] at hm
    obtain ⟨t, ht⟩ := hm
    obtain ⟨s', hs', e⟩ := h.exists_mem_Icc 0 t
    exact Or.inl (mem_iUnion.2 ⟨(0 : Fin (N + 1)), s', hs', e.trans ((congrFun h0 t).trans ht)⟩)
  · simp only [Diagram.ofLoops, loopsGraph, h0] at hdet
    exact hdet

/-- When one loop with winding `1` around the round circle is carried by the surgery map to a
loop of winding `m`, the meridians of the circle have the value `m • a`. -/
theorem evalLoop_meridian_of_loop {A : Type v} [AddCommGroup A] (a : A)
    {ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hψ : ∀ p : ℝ × ℝ × ℝ, ψ (sphereChart p) = roundChart p)
    (f : C(roundLink.complement, Space)) (hf : ∀ y, f y = φ y) {x : roundLink.complement}
    (l : Path x x)
    (hl : roundWinding ψ hψ x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
      Multiplicative.ofAdd 1)
    {m : ℤ} (hm : Multiplicative.toAdd (Circle.fundamentalGroupEquiv (winding (f x))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((l.map f.continuous).map winding.continuous)))) = m)
    (h0 : γ 0 = roundStrand) {p u v : ℝ × ℝ × ℝ}
    (hd : (Diagram.ofLoops h col).IsMeridianDisc (0 : Fin (N + 1)) p u v) (μ : C(Circle, Space))
    (hμ : ∀ z : Circle, μ z = φ (sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v))) :
    singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ) (windingClass a) = m • a := by
  have hd' := isMeridianDisc_roundAnnulus h col h0 (typicalModule r 0) hd
  obtain ⟨s, -, -, hdisc, -⟩ := id hd'
  have hmem : ∀ z : Circle, sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v) ∈
      roundLink.complement := fun z => sphereChart_mem_complement_roundLink fun hq => by
    have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have h1 := Circle.normSq_coe z
      rw [Complex.normSq_apply] at h1
      linarith
    obtain ⟨hx, hy⟩ := hdisc _ _ hz.le (by rwa [Diagram.roundAnnulus_support])
    rw [hx, hy] at hz
    norm_num at hz
  let μ' : C(Circle, roundLink.complement) :=
    ⟨fun z => ⟨_, hmem z⟩, (continuous_sphereChart.comp (by fun_prop)).subtype_mk _⟩
  obtain rfl : μ = f.comp μ' := ContinuousMap.ext fun z => (hμ z).trans (hf (μ' z)).symm
  rw [evalLoop_circleLoop_eq_of_roundWinding hψ f _ l hl _ hd' μ' (fun _ => rfl),
    singularCohomologyB.evalLoop_map, evalLoop_windingClass, hm]

/-- When the surgery map carries the circle dual to the round circle to a curve of winding `m`,
the meridians of the round circle have the value `m • a`. -/
theorem evalLoop_meridian_of_axis {A : Type v} [AddCommGroup A] (a : A)
    {ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hψ : ∀ p : ℝ × ℝ × ℝ, ψ (sphereChart p) = roundChart p)
    (f : C(roundLink.complement, Space)) (hf : ∀ y, f y = φ y) {m : ℤ}
    (hax : ∀ (θ : ℝ) (y : roundLink.complement),
      (ψ y : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos θ, Real.sin θ] →
      winding (f y) = Circle.exp (m * θ))
    (h0 : γ 0 = roundStrand) {p u v : ℝ × ℝ × ℝ}
    (hd : (Diagram.ofLoops h col).IsMeridianDisc (0 : Fin (N + 1)) p u v) (μ : C(Circle, Space))
    (hμ : ∀ z : Circle, μ z = φ (sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v))) :
    singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ) (windingClass a) = m • a := by
  have hS : ∀ θ : ℝ, (!₂[0, 0, Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 4)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun θ => by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_four]
  have hcompl : ∀ θ : ℝ, (⟨_, hS θ⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      Sphere3.greatCircleᶜ := fun θ hm => by
    obtain ⟨h2, h3⟩ := hm
    simp only [Matrix.cons_val] at h2 h3
    have h1 := Real.sin_sq_add_cos_sq θ
    rw [show Real.cos θ = 0 by simpa using h2, show Real.sin θ = 0 by simpa using h3] at h1
    norm_num at h1
  let c : C(ℝ, roundLink.complement) :=
    ⟨fun θ => (roundComplHomeomorph ψ hψ).symm ⟨⟨_, hS θ⟩, hcompl θ⟩,
      (roundComplHomeomorph ψ hψ).symm.continuous.comp
        (((PiLp.continuous_toLp 2 _).comp (by fun_prop)).subtype_mk hS |>.subtype_mk hcompl)⟩
  have hc : ∀ θ, (ψ (c θ) : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos θ, Real.sin θ] :=
    fun θ => congrArg
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (y : EuclideanSpace ℝ (Fin 4)))
      (ψ.apply_symm_apply _)
  let l : Path (c 0) (c 0) :=
    { toFun := fun t => c (2 * Real.pi * t)
      continuous_toFun := c.continuous.comp (by fun_prop)
      source' := by simp
      target' := by
        refine Subtype.ext (ψ.injective (Subtype.ext ?_))
        rw [hc, hc]
        simp }
  refine evalLoop_meridian_of_loop h col a hψ f hf l ?_ ?_ h0 hd μ hμ
  · rw [roundWinding_mk]
    refine (Sphere3.groupEquivOfEq_eq_iff rfl _ ⟨fun t => 2 * Real.pi * t, by fun_prop⟩
      (fun _ => 1) (fun _ => one_pos) (fun t => ?_) (fun t => ?_) 1).2 (by simp)
    all_goals
      rw [one_mul]
      show (ψ (c (2 * Real.pi * t)) : EuclideanSpace ℝ (Fin 4)) _ = _
      rw [hc]
      simp
  · rw [(Circle.fundamentalGroupEquiv_apply_eq_iff _ ⟨fun t => m * (2 * Real.pi * t), by fun_prop⟩
      (fun t => (hax _ _ (hc _)).symm) m).2 (by simp)]
    rfl

/-- The factor `δ ^ n η λ` does not vanish, so a nonzero value of `F'` gives a nonzero `Z`. -/
theorem value_ne_zero (h4 : ¬ 4 ∣ r) (n : ℤ) {v : ℂ} (hv : v ≠ 0) :
    (lambda r * deltaPlus r) ^ n * (eta r * lambda r * v) ≠ 0 := by
  have h := lambda_mul_deltaPlus_ne_zero h4
  refine mul_ne_zero (zpow_ne_zero _ h) (mul_ne_zero (mul_ne_zero ?_ (left_ne_zero_of_mul h)) hv)
  have hr0 : r ≠ 0 := NeZero.ne r
  simp only [eta, ne_eq, one_div, inv_eq_zero, mul_eq_zero, Nat.cast_eq_zero, hr0, false_or,
    Complex.ofReal_eq_zero]
  refine (Real.sqrt_pos.2 ?_).ne'
  have : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr0
  split_ifs <;> positivity

end Keychain

end CGP

end
