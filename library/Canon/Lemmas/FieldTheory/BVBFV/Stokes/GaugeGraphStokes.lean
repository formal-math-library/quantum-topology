/-
Integration by parts for the integrand of a graph of a gauge fixing.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.BoundaryShift
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GraphStokes
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.KernelBases
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.Regular

/-!
# Stokes' theorem for a graph of a gauge fixing away from the faces

Two boundary vertices joined by an edge carry fields on complementary parts of the boundary, both
open and closed.  Where they meet one of these fields vanishes, so only bulk points have to be
kept apart and off the boundary.  The forms need not be those of a gauge fixing: the
representatives need not be closed.

## Main definitions

* `BVBFV.IsStokesGaugeData`: what is used of the boundary, the propagator and the representatives.

## Main results

* `BVBFV.isStokesGaugeData_gaugeData`: a gauge fixing provides this.
* `BVBFV.exists_eventually_boundaryFieldForm_eq_zero`
* `BVBFV.configurationIntegral_gaugeGraph_stokes`

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Manifold Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- What Stokes' theorem uses of gauge data on a polarised manifold: the boundary and its part,
a propagator smooth on two points, smooth representatives, and the derivative of the propagator
off the diagonal as the kernel of the representatives. -/
structure IsStokesGaugeData (P : PolarisedManifold n) (G : GaugeData n P.M P.N) : Prop where
  /-- The boundary map is that of the manifold. -/
  incl_eq : G.incl = P.incl
  /-- The part of the boundary is open and closed. -/
  isClopen_aPart : IsClopen G.aPart
  /-- The propagator is smooth on two points. -/
  smooth_eta : IsSmoothOnTwoPoints P G.eta
  /-- The representatives of the `A`-fields are smooth. -/
  smooth_chi : ∀ r, IsSmoothForm (𝓡∂ (n + 1)) (G.chi r)
  /-- The representatives of the `B`-fields are smooth. -/
  smooth_chiDual : ∀ r, IsSmoothForm (𝓡∂ (n + 1)) (G.chiDual r)
  /-- The degrees do not exceed the dimension. -/
  deg_le : ∀ r, G.deg r ≤ n + 1
  /-- The derivative of the propagator off the diagonal. -/
  extDeriv_eta : ∀ x : P.M × P.M, x.1 ≠ x.2 →
    ∀ w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) G.eta x w =
        ∑ r, (-1) ^ (n + (n + 1) * G.deg r) *
          crossValue (G.chi r x.1) (G.chiDual r x.2) w

/-- The forms of a gauge fixing are such data. -/
theorem isStokesGaugeData_gaugeData {gf : GaugeFixing P} (c : ResidualBases gf) :
    IsStokesGaugeData P c.gaugeData where
  incl_eq := rfl
  isClopen_aPart := P.isClopen_aPart
  smooth_eta := gf.isPropagator.1
  smooth_chi r := (gf.repA _ (c.basisA r.1 r.2)).1.2.1
  smooth_chiDual r := (gf.repB _ (c.basisB r.1 r.2)).1.2.1
  deg_le r := Nat.le_of_lt_succ r.1.2
  extDeriv_eta x hx w := c.extDeriv_propagator x hx w

variable {ι : Type} {V : Interaction n P.M ι} {G : GaugeData n P.M P.N} {k q : ℕ}
  {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
  {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

/-- A boundary field vanishes outside its part of the boundary. -/
theorem boundaryFieldForm_eq_zero_of_not_mem (b : Fin (boundaryCount G l)) {z : P.N}
    (hz : z ∉ (bif (blockAt G l b).1 then G.aPart else G.aPartᶜ)) :
    boundaryFieldForm (G := G) (l := l) b z = 0 := by
  ext v
  refine (castDegree_apply (V := EuclideanSpace ℝ (Fin n)) _ _ v).trans ?_
  suffices key : ∀ a : Fin l.length, (CompositeIndex.block? (l.get a).1).isSome →
      (z ∉ bif ((CompositeIndex.block? (l.get a).1).getD (true, [])).1 then G.aPart
        else G.aPartᶜ) →
      ∀ w : Fin (boundaryForm (G := G) a z).1 → EuclideanSpace ℝ (Fin n),
        (boundaryForm (G := G) a z).2 w = 0 from
    key _ (isSome_block_boundaryPositions b) hz _
  intro a
  unfold boundaryForm
  rcases l.get a with ⟨(r | ⟨inA, I, q'⟩), α⟩
  · intro hb
    simp [CompositeIndex.block?] at hb
  · intro _ hz w
    have h0 := (show sideForms n P.N (bif inA then G.aPart else G.aPartᶜ) q' from α).2.2 z
      (by simpa [CompositeIndex.block?] using hz)
    exact DFunLike.congr_fun h0 w

/-- Insertions that can be joined lie at distinct points of configurations of distinct points
with the bulk points off the boundary. -/
theorem IsStokesGaugeData.point_ne (hG : IsStokesGaugeData P G) {x : Fin k → P.M}
    {y : Fin (boundaryCount G l) → P.N} (hx : Injective x) (hy : Injective y)
    (hint : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) {h h' : HalfEdge V G τ l}
    (hj : h.CanJoin h') : h.point x y ≠ h'.point x y := by
  have hne := hj.vertex_ne
  have hib : ∀ v z, x v ≠ G.incl z := fun v z e =>
    ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).mp (hint v)
      (e ▸ hG.incl_eq ▸ isBoundaryPoint_incl P z)
  rcases h with ⟨v, p⟩ | ⟨b, p⟩ <;> rcases h' with ⟨v', p'⟩ | ⟨b', p'⟩
  · exact fun e => hne (congrArg Sum.inl (hx e))
  · exact hib v _
  · exact (hib v' _).symm
  · exact fun e => hne (congrArg Sum.inr (hy ((hG.incl_eq ▸ injective_incl P) e)))

/-- The residual field carried by a variable is smooth. -/
theorem isSmoothForm_residualFieldForm (hchi : ∀ r, IsSmoothForm (𝓡∂ (n + 1)) (G.chi r))
    (hdual : ∀ r, IsSmoothForm (𝓡∂ (n + 1)) (G.chiDual r)) (a : Fin l.length) : IsSmoothForm (𝓡∂ (n + 1)) (residualFieldForm (G := G) a) := by
  by_cases hb : CompositeIndex.block? (l.get a).1 = none
  · obtain ⟨p, f, hf, he⟩ := exists_residualForm_eq (G := G) hchi hdual a
    rcases isEmpty_or_nonempty P.M with hM | ⟨⟨x₀⟩⟩
    · have h0 : residualFieldForm (G := G) a = 0 := funext fun x => isEmptyElim x
      exact h0 ▸ Manifold.isSmoothForm_zero
    obtain rfl : p = variableFormDegree G (l.get a).1 :=
      (congrArg Sigma.fst (he x₀)).symm.trans (residualForm_degree hb x₀)
    suffices residualFieldForm (G := G) a = f from this ▸ hf
    funext x
    ext v
    simp only [residualFieldForm, dif_pos hb]
    suffices key : ∀ (b : HomForm (EuclideanSpace ℝ (Fin (n + 1))))
        (hq : b.1 = variableFormDegree G (l.get a).1), b = ⟨_, f x⟩ →
        castDegree hq b.2 v = f x v from key _ _ (he x)
    intro b hq hb'
    subst hb'
    rfl
  · have h0 : residualFieldForm (G := G) a = 0 := funext fun x => dif_neg hb
    exact h0 ▸ Manifold.isSmoothForm_zero

/-- The residual field carried by a variable is smooth for Stokes gauge data. -/
theorem IsStokesGaugeData.isSmoothForm_residualFieldForm (hG : IsStokesGaugeData P G)
    (a : Fin l.length) : IsSmoothForm (𝓡∂ (n + 1)) (residualFieldForm (G := G) a) :=
  BVBFV.isSmoothForm_residualFieldForm hG.smooth_chi hG.smooth_chiDual a

/-- **Two boundary fields on complementary parts of the boundary**: where their points meet,
one of them vanishes nearby. -/
theorem exists_eventually_boundaryFieldForm_eq_zero_of_eq (hA : IsClopen G.aPart)
    {b b' : Fin (boundaryCount G l)} (hne : (blockAt G l b).1 ≠ (blockAt G l b').1)
    {y : Fin (boundaryCount G l) → P.N} (hy : y b = y b') :
    ∃ b₀, ∀ᶠ z in 𝓝 (y b₀), boundaryFieldForm (G := G) (l := l) b₀ z = 0 := by
  by_cases hmem : y b ∈ G.aPart
  · obtain ⟨b₀, hb₀, hy₀⟩ : ∃ b₀, (blockAt G l b₀).1 = false ∧ y b₀ = y b := by
      cases hA : (blockAt G l b).1
      · exact ⟨b, hA, rfl⟩
      · exact ⟨b', by simpa [hA] using hne, hy.symm⟩
    refine ⟨b₀, ?_⟩
    filter_upwards [hA.isOpen.mem_nhds (hy₀ ▸ hmem)] with z hz
    exact boundaryFieldForm_eq_zero_of_not_mem b₀ (by simpa [hb₀] using hz)
  · obtain ⟨b₀, hb₀, hy₀⟩ : ∃ b₀, (blockAt G l b₀).1 = true ∧ y b₀ = y b := by
      cases hA : (blockAt G l b).1
      · exact ⟨b', by simpa [hA] using hne, hy.symm⟩
      · exact ⟨b, hA, rfl⟩
    refine ⟨b₀, ?_⟩
    filter_upwards [hA.isClosed.isOpen_compl.mem_nhds
      (show y b₀ ∈ G.aPartᶜ from hy₀ ▸ hmem)] with z hz
    exact boundaryFieldForm_eq_zero_of_not_mem b₀ (by simpa [hb₀] using hz)

/-- Joined boundary vertices carry fields on different parts of the boundary. -/
theorem HalfEdge.CanJoin.side_ne {g g' : Σ b : Fin (boundaryCount G l), Fin (blockAt G l b).2.length}
    (hj : HalfEdge.CanJoin (V := V) (G := G) (τ := τ) (Sum.inr g) (Sum.inr g')) :
    (blockAt G l g.1).1 ≠ (blockAt G l g'.1).1 := fun e => by
  rcases hj.1 with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ <;>
    cases hA : (blockAt G l g'.1).1 <;>
    simp [HalfEdge.field, e, hA] at h1 h2

/-- **Joined boundary vertices at one point**: one of the two fields vanishes near it. -/
theorem exists_eventually_boundaryFieldForm_eq_zero (hG : IsStokesGaugeData P G)
    {h h' : HalfEdge V G τ l} (hj : h.CanJoin h') {x : Fin k → P.M}
    {y : Fin (boundaryCount G l) → P.N} (hx : Injective x)
    (hint : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) (he : h.point x y = h'.point x y) :
    ∃ b, ∀ᶠ z in 𝓝 (y b), boundaryFieldForm (G := G) (l := l) b z = 0 := by
  have hib : ∀ v z, x v ≠ G.incl z := fun v z e =>
    ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).mp (hint v)
      (e ▸ hG.incl_eq ▸ isBoundaryPoint_incl P z)
  rcases h with ⟨v, p⟩ | ⟨b, p⟩ <;> rcases h' with ⟨v', p'⟩ | ⟨b', p'⟩
  · exact absurd (congrArg Sum.inl (hx he)) hj.vertex_ne
  · exact absurd he (hib v _)
  · exact absurd he.symm (hib v' _)
  · exact exists_eventually_boundaryFieldForm_eq_zero_of_eq hG.isClopen_aPart hj.side_ne
      ((hG.incl_eq ▸ injective_incl P) he)

/-- **Integration by parts for a graph of a gauge fixing** against a weight which vanishes near
every configuration with equal bulk points or a bulk point on the boundary. -/
theorem configurationIntegral_gaugeGraph_stokes (hG : IsStokesGaugeData P G) (hΓ : IsGraph V G τ l Γ)
    (φ : (Fin k → P.M) → (Fin (boundaryCount G l) → P.N) → ℝ)
    (dφ : (Fin k → P.M) → (Fin (boundaryCount G l) → P.N) →
      ConfigurationVector n k (boundaryCount G l) →L[ℝ] ℝ)
    (hφ0 : ∀ p ∈ tsupport (uncurry φ), Injective p.1 ∧ (n = 0 → Injective p.2) ∧
      ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (p.1 v))
    (hφ : ∀ (c' : Fin k → P.M) (e : Fin (boundaryCount G l) → P.N)
      (u : ConfigurationVector n k (boundaryCount G l)), IsInteriorCoordinate c' e u →
      ContDiffAt ℝ 1 (fun u => φ (configurationBulkPoint c' u) (configurationBoundaryPoint e u))
        u)
    (hdφ : ∀ x y, (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      HasFDerivAt (fun u => φ (configurationBulkPoint x u) (configurationBoundaryPoint y u))
        (dφ x y) (configurationCoordinates x y))
    (hdeg : slotDegreeSum Γ (graphSlots V G τ l Γ) = q)
    (hq : q + 1 = k * (n + 1) + boundaryCount G l * n) :
    let F := fun x y (w : Fin (k * (n + 1) + boundaryCount G l * n) →
        ConfigurationVector n k (boundaryCount G l)) =>
      (wedgeValue ((⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ
          (ConfigurationVector n k (boundaryCount G l)) ℝ (0 : Fin 1) (dφ x y)⟩ ::
        (graphSlots V G τ l Γ).map fun s => ⟨slotDegree Γ s, slotFormAt Γ x y s⟩) :
          List (HomForm (ConfigurationVector n k (boundaryCount G l)))) w : ℂ) +
      (φ x y : ℂ) * ((∑ i : Fin (graphSlots V G τ l Γ).length,
        (-1 : ℝ) ^ slotDegreeSum Γ ((graphSlots V G τ l Γ).take i) *
          wedgeValue
            (((graphSlots V G τ l Γ).map fun s =>
                (⟨slotDegree Γ s, slotFormAt Γ x y s⟩ :
                  HomForm (ConfigurationVector n k (boundaryCount G l)))).set i
              ⟨slotDegree Γ ((graphSlots V G τ l Γ).get i) + 1,
                slotDifferentialAt Γ x y ((graphSlots V G τ l Γ).get i)⟩) w : ℝ) : ℂ)
    IsConfigurationIntegrable P.orientation P.boundaryOrientation F ∧
      configurationIntegral P.orientation P.boundaryOrientation F = 0 := by
  have hsm : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ G.incl := hG.incl_eq ▸ P.smooth_incl
  refine configurationIntegral_graph_stokes (fun x y hx hy hi => ⟨hsm,
    fun _ a _ => hG.isSmoothForm_residualFieldForm a,
    fun e e' he _ => hG.smooth_eta.contDiffWithinAt _ (hG.point_ne hx hy hi (hΓ.1 e e' he).2)⟩)
    (fun x y _ hx _ hi => ?_)
    φ dφ hφ0 hφ hdφ hdeg hq
  by_cases h : ∀ e e', Γ e = Sum.inl e' → e.point x y ≠ e'.point x y
  · exact Or.inl ⟨hsm, fun _ a _ => hG.isSmoothForm_residualFieldForm a,
      fun e e' he _ => hG.smooth_eta.contDiffWithinAt _ (h e e' he)⟩
  · push Not at h
    obtain ⟨e, e', he, hpt⟩ := h
    exact Or.inr (exists_eventually_boundaryFieldForm_eq_zero hG (hΓ.1 e e' he).2 hx hi hpt)

end BVBFV
