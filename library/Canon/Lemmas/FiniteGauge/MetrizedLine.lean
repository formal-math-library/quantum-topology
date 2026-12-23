/-
The metrized line of a principal bundle: the phases of the homotopies of classifying maps, the
elements with a given value, dimension one.
-/
import Canon.FiniteGauge.MetrizedLine

/-!
# The metrized line of a principal bundle is a line

For a universal principal `Γ`-bundle `E` over `B`, a singular cocycle `α` of `B` of degree
`d + 1` with values in the circle group and a principal `Γ`-bundle `Q` over a closed oriented
manifold `Y` of dimension `d`, the metrized line `FiniteGauge.metrizedLine E α hα Q` has
dimension one.

## Main results

* `FiniteGauge.PrincipalBundleB.ClassifyingHomotopy.chainPhase_base_eq`: the phase of a
  homotopy of classifying maps, the value of the pulled back cocycle on a chain of the cylinder
  between two fundamental cycles, depends neither on the homotopy nor on the chain.
* `FiniteGauge.PrincipalBundleB.ClassifyingHomotopy.exists_trans`: homotopies of classifying
  maps can be run one after the other.
* `FiniteGauge.metrizedLine.exists_apply_eq_of`: there is an element with a given value at a
  given classifying map and fundamental cycle.
* `FiniteGauge.metrizedLine.evalEquiv`, `FiniteGauge.metrizedLine.finrank_eq_one`: evaluation is
  a linear bijection onto `ℂ`, so the line has dimension one.
* `FiniteGauge.metrizedLine.inner_eq`, `FiniteGauge.metrizedLine.norm_eq`: the inner product and
  the norm, at any classifying map and fundamental cycle.
-/

universe v

open AlgebraicTopology ComplexConjugate

open scoped Manifold

noncomputable section

namespace FiniteGauge

open BordismB

section Pullback

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n : ℕ}

/-- The value of a pulled back cochain on a chain is the value of the cochain on the image of
the chain. -/
theorem chainPhase_singularCochainMap (g : C(X, X')) (φ : singularCochain X' (Additive Circle) n)
    (z : singularChain X n) :
    chainPhase (singularCochainMap ℤ (Additive Circle) n g φ) z =
      chainPhase φ (singularChainPush n g z) :=
  (chainPhase_singularChainPush g φ z).symm

/-- The pull-back of a cocycle is a cocycle. -/
theorem singularCoboundary_singularCochainMap_eq_zero (g : C(X, X'))
    {φ : singularCochain X' (Additive Circle) n}
    (hφ : singularCoboundary ℤ X' (Additive Circle) n φ = 0) :
    singularCoboundary ℤ X (Additive Circle) n (singularCochainMap ℤ (Additive Circle) n g φ) =
      0 := by
  rw [← singularCochainMap_singularCoboundary, hφ, map_zero]

end Pullback

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {B : Type} [TopologicalSpace B] {E : PrincipalBundleB Γ B}

section Maps

variable {Y : Type} [TopologicalSpace Y] {Q : PrincipalBundleB Γ Y}

/-- A classifying map commutes with the actions of the group. -/
theorem ClassifyingMap.map_smul (f : ClassifyingMap E Q) (g : Γᵐᵒᵖ) (q : Q.TotalSpace) :
    f.toMap (g • q) = g • f.toMap q :=
  f.2.1 g q

/-- The map of the bases of a classifying map `f` sends the image of a point `q` to the image
of `f q`. -/
theorem ClassifyingMap.proj_toMap (f : ClassifyingMap E Q) (q : Q.TotalSpace) :
    E.proj (f.toMap q) = f.base (Q.proj q) :=
  f.2.2 q

/-- The map of the bases of a classifying map is determined by the map of the total spaces. -/
theorem ClassifyingMap.base_eq_of_toMap_eq {f f' : ClassifyingMap E Q}
    (h : ∀ q, f.toMap q = f'.toMap q) : f.base = f'.base := by
  ext1 y
  obtain ⟨q, rfl⟩ := Q.isQuotientCoveringMap.surjective y
  rw [← f.proj_toMap, ← f'.proj_toMap, h]

/-- Two classifying maps with the same map of the total spaces are equal. -/
theorem ClassifyingMap.ext_toMap {f f' : ClassifyingMap E Q} (h : ∀ q, f.toMap q = f'.toMap q) :
    f = f' :=
  Subtype.ext (Prod.ext (ContinuousMap.ext h) (ClassifyingMap.base_eq_of_toMap_eq h))

variable {f f' : ClassifyingMap E Q}

/-- The map from `[0, 1] × Q` to the total space of `E` of a homotopy of classifying maps. -/
def ClassifyingHomotopy.toMap (h : ClassifyingHomotopy f f') :
    C(unitInterval × Q.TotalSpace, E.TotalSpace) :=
  h.1.1

/-- At the time `0` a homotopy from `f` to `f'` is `f`. -/
theorem ClassifyingHomotopy.map_zero (h : ClassifyingHomotopy f f') (q : Q.TotalSpace) :
    h.toMap (0, q) = f.toMap q :=
  h.2.1 q

/-- At the time `1` a homotopy from `f` to `f'` is `f'`. -/
theorem ClassifyingHomotopy.map_one (h : ClassifyingHomotopy f f') (q : Q.TotalSpace) :
    h.toMap (1, q) = f'.toMap q :=
  h.2.2.1 q

/-- At every time a homotopy of classifying maps commutes with the actions of the group. -/
theorem ClassifyingHomotopy.map_smul (h : ClassifyingHomotopy f f') (g : Γᵐᵒᵖ) (t : unitInterval)
    (q : Q.TotalSpace) : h.toMap (t, g • q) = g • h.toMap (t, q) :=
  h.2.2.2.1 g t q

/-- At every time `t` the map of the cylinder over the base of a homotopy `h` of classifying
maps sends the image of a point `q` to the image of `h (t, q)`. -/
theorem ClassifyingHomotopy.proj_toMap (h : ClassifyingHomotopy f f') (t : unitInterval)
    (q : Q.TotalSpace) : E.proj (h.toMap (t, q)) = h.base (t, Q.proj q) :=
  h.2.2.2.2 t q

/-- At the time `0` the map of the cylinder over the base induced by a homotopy from `f` to `f'`
is the map of the bases of `f`. -/
theorem ClassifyingHomotopy.base_zero (h : ClassifyingHomotopy f f') (y : Y) :
    h.base (0, y) = f.base y := by
  obtain ⟨q, rfl⟩ := Q.isQuotientCoveringMap.surjective y
  rw [← h.proj_toMap, h.map_zero, f.proj_toMap]

/-- At the time `1` the map of the cylinder over the base induced by a homotopy from `f` to `f'`
is the map of the bases of `f'`. -/
theorem ClassifyingHomotopy.base_one (h : ClassifyingHomotopy f f') (y : Y) :
    h.base (1, y) = f'.base y := by
  obtain ⟨q, rfl⟩ := Q.isQuotientCoveringMap.surjective y
  rw [← h.proj_toMap, h.map_one, f'.proj_toMap]

end Maps

variable {d : ℕ} {α : singularCochain B (Additive Circle) (d + 1)} {Y : ClosedOrientedManifold d}
  {Q : PrincipalBundleB Γ Y.carrier} {f f' : ClassifyingMap E Q}

/-- **The phase of a homotopy of classifying maps depends neither on the homotopy nor on the
chain.**  For two homotopies `h`, `h'` between the same classifying maps of a bundle over a
closed oriented manifold `Y` of dimension `d`, to a bundle with contractible total space, and
two chains `x`, `x'` of the cylinder from a fundamental cycle `y` at the time `0` to a
fundamental cycle `y'` at the time `1`, a cocycle `α` of degree `d + 1` has the same value on
the image of `x` under the map of the cylinder of `h` and on the image of `x'` under that of
`h'`: the two homotopies are homotopic relative to the ends, and the cylinder has no homology
in degree `d + 1`. -/
theorem ClassifyingHomotopy.chainPhase_base_eq [ContractibleSpace E.TotalSpace]
    (hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0)
    (h h' : ClassifyingHomotopy f f') {y y' : FundamentalCycle Y}
    (x x' : ChainBetween
      (y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y'.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))) :
    chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) h.base α) x.chain =
      chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) h'.base α) x'.chain := by
  have hc : ∀ k : C(unitInterval × Y.carrier, B),
      singularCoboundary ℤ (unitInterval × Y.carrier) (Additive Circle) (d + 1)
        (singularCochainMap ℤ (Additive Circle) (d + 1) k α) = 0 := fun k =>
    singularCoboundary_singularCochainMap_eq_zero k hα
  rw [← chainPhase_eq_of_boundary_eq_cylinder Y (hc h'.base)
    (x.boundary_eq.trans x'.boundary_eq.symm)]
  obtain ⟨Φ, hΦ0, hΦ1, hΦz, hΦo, hΦg⟩ := Q.exists_homotopy_homotopy_smul E h.toMap h'.toMap
    h.map_smul h'.map_smul (fun q => (h.map_zero q).trans (h'.map_zero q).symm)
    fun q => (h.map_one q).trans (h'.map_one q).symm
  obtain ⟨Kb, hKb⟩ := Q.exists_continuousMap_proj_eq E (T := unitInterval × unitInterval)
    (Φ.comp ⟨fun p : (unitInterval × unitInterval) × Q.TotalSpace => (p.1.1, (p.1.2, p.2)),
      by fun_prop⟩)
    fun g t q => hΦg g t.1 t.2 q
  let K : C(unitInterval × (unitInterval × Y.carrier), B) :=
    Kb.comp ⟨fun p : unitInterval × (unitInterval × Y.carrier) => ((p.1, p.2.1), p.2.2),
        by fun_prop⟩
  have hsurj := Q.isQuotientCoveringMap.surjective
  have hK : ∀ (s t : unitInterval) (q : Q.TotalSpace),
      K (s, (t, Q.proj q)) = E.proj (Φ (s, (t, q))) := fun s t q => (hKb (s, t) q).symm
  have hK0 : ∀ (t : unitInterval) (y : Y.carrier), K (0, (t, y)) = h.base (waitTime t, y) := by
    intro t y
    obtain ⟨q, rfl⟩ := hsurj y
    rw [hK, hΦ0, h.proj_toMap]
  have hK1 : ∀ (t : unitInterval) (y : Y.carrier), K (1, (t, y)) = h'.base (waitTime t, y) := by
    intro t y
    obtain ⟨q, rfl⟩ := hsurj y
    rw [hK, hΦ1, h'.proj_toMap]
  have hKz : ∀ (s : unitInterval) (y : Y.carrier), K (s, (0, y)) = f.base y := by
    intro s y
    obtain ⟨q, rfl⟩ := hsurj y
    rw [hK, hΦz, h.map_zero, f.proj_toMap]
  have hKo : ∀ (s : unitInterval) (y : Y.carrier), K (s, (1, y)) = f'.base y := by
    intro s y
    obtain ⟨q, rfl⟩ := hsurj y
    rw [hK, hΦo, h.map_one, f'.proj_toMap]
  have key := chainPhase_homotopySlice_eq Y hα K f.base f'.base hKz hKo
    y.isFundamentalCycle.boundary_eq_zero y'.isFundamentalCycle.boundary_eq_zero x.boundary_eq
  set w : C(unitInterval × Y.carrier, unitInterval × Y.carrier) :=
    waitTime.prodMap (ContinuousMap.id Y.carrier) with hw
  have e0 : homotopySlice K 0 = h.base.comp w := by
    ext1 p
    exact hK0 p.1 p.2
  have e1 : homotopySlice K 1 = h'.base.comp w := by
    ext1 p
    exact hK1 p.1 p.2
  rw [e0, e1, singularChainPush_comp, singularChainPush_comp] at key
  have ew0 : w.comp ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
      (ContinuousMap.id Y.carrier)) =
      (ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk (ContinuousMap.id Y.carrier) := by
    ext1 p
    exact Prod.ext waitTime_zero rfl
  have ew1 : w.comp ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
      (ContinuousMap.id Y.carrier)) =
      (ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk (ContinuousMap.id Y.carrier) := by
    ext1 p
    exact Prod.ext waitTime_one rfl
  have hbw : singularChainBoundary (unitInterval × Y.carrier) (d + 1)
      (singularChainPush (d + 1) w x.chain) =
      singularChainBoundary (unitInterval × Y.carrier) (d + 1) x.chain := by
    have hpush := singularChainBoundary_singularChainPush (d + 1) w x.chain
    rw [hpush]
    change singularChainPush d w
      (singularChainBoundary (unitInterval × Y.carrier) (d + 1) x.chain) = _
    rw [x.boundary_eq]
    change singularChainPush d w
      (singularChainPush d ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)) y'.chain -
        singularChainPush d ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)) y.chain) = _
    rw [map_sub, ← singularChainPush_comp, ← singularChainPush_comp, ew0, ew1]
    rfl
  rw [← chainPhase_eq_of_boundary_eq_cylinder Y (hc h.base) hbw,
    ← chainPhase_eq_of_boundary_eq_cylinder Y (hc h'.base) hbw, chainPhase_singularCochainMap,
    chainPhase_singularCochainMap]
  exact key.symm

section Trans

variable {Y : Type} [TopologicalSpace Y] {Q : PrincipalBundleB Γ Y} {f f' f'' : ClassifyingMap E Q}

/-- **Homotopies of classifying maps can be run one after the other**: for homotopies `h₁` from
`f` to `f'` and `h₂` from `f'` to `f''` there is a homotopy from `f` to `f''` whose map of the
cylinder over the base is that of `h₁` on the first half of the time and that of `h₂` on the
second half. -/
theorem ClassifyingHomotopy.exists_trans (h₁ : ClassifyingHomotopy f f')
    (h₂ : ClassifyingHomotopy f' f'') :
    ∃ h : ClassifyingHomotopy f f'', (∀ t y, h.base (halfFst t, y) = h₁.base (t, y)) ∧
      ∀ t y, h.base (halfSnd t, y) = h₂.base (t, y) := by
  obtain ⟨K, hK1, hK2⟩ := exists_concat h₁.toMap h₂.toMap
    fun q => (h₁.map_one q).trans (h₂.map_zero q).symm
  obtain ⟨Kb, hKb1, hKb2⟩ := exists_concat h₁.base h₂.base
    fun y => (h₁.base_one y).trans (h₂.base_zero y).symm
  have h0 : halfFst 0 = 0 := Subtype.ext (by
    change ((0 : unitInterval) : ℝ) / 2 = ((0 : unitInterval) : ℝ)
    norm_num)
  have h1 : halfSnd 1 = 1 :=
    Subtype.ext (by change (((1 : unitInterval) : ℝ) + 1) / 2 = ((1 : unitInterval) : ℝ); norm_num)
  refine ⟨⟨(K, Kb), fun q => ?_, fun q => ?_, fun g t q => ?_, fun t q => ?_⟩, hKb1, hKb2⟩
  · change K (0, q) = f.toMap q
    rw [← h0, hK1]
    exact h₁.map_zero q
  · change K (1, q) = f''.toMap q
    rw [← h1, hK2]
    exact h₂.map_one q
  · rcases exists_halfFst_or_halfSnd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · change K (halfFst s, g • q) = g • K (halfFst s, q)
      rw [hK1, hK1]
      exact h₁.map_smul g s q
    · change K (halfSnd s, g • q) = g • K (halfSnd s, q)
      rw [hK2, hK2]
      exact h₂.map_smul g s q
  · rcases exists_halfFst_or_halfSnd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · change E.proj (K (halfFst s, q)) = Kb (halfFst s, Q.proj q)
      rw [hK1, hKb1]
      exact h₁.proj_toMap s q
    · change E.proj (K (halfSnd s, q)) = Kb (halfSnd s, Q.proj q)
      rw [hK2, hKb2]
      exact h₂.proj_toMap s q

end Trans

variable [ContractibleSpace E.TotalSpace] {f'' : ClassifyingMap E Q}

/-- **The phases of homotopies of classifying maps multiply.**  For classifying maps `f`, `f'`,
`f''`, fundamental cycles `y`, `y'`, `y''` and chains of the cylinder from `y` to `y'`, from `y'`
to `y''` and from `y` to `y''`, always from the time `0` to the time `1`, the phase of a
homotopy from `f` to `f''` on the third chain is the product of the phases of a homotopy from
`f` to `f'` on the first and of a homotopy from `f'` to `f''` on the second. -/
theorem ClassifyingHomotopy.chainPhase_base_trans
    (hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0)
    (h₁ : ClassifyingHomotopy f f') (h₂ : ClassifyingHomotopy f' f'')
    (h : ClassifyingHomotopy f f'') {y y' y'' : FundamentalCycle Y}
    (x₁ : ChainBetween
      (y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y'.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier))))
    (x₂ : ChainBetween
      (y'.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y''.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier))))
    (x : ChainBetween
      (y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y''.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))) :
    chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) h.base α) x.chain =
      chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) h₁.base α) x₁.chain *
        chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) h₂.base α) x₂.chain := by
  obtain ⟨k, hk1, hk2⟩ := h₁.exists_trans h₂
  have e1 : k.base.comp (halfFst.prodMap (ContinuousMap.id Y.carrier)) = h₁.base := by
    ext1 p
    exact hk1 p.1 p.2
  have e2 : k.base.comp (halfSnd.prodMap (ContinuousMap.id Y.carrier)) = h₂.base := by
    ext1 p
    exact hk2 p.1 p.2
  rw [ClassifyingHomotopy.chainPhase_base_eq hα h k x
      ⟨_, boundary_half_add_half x₁.boundary_eq x₂.boundary_eq⟩,
    chainPhase_add_right, chainPhase_singularCochainMap, chainPhase_singularCochainMap,
    ← singularChainPush_comp, ← singularChainPush_comp, e1, e2, chainPhase_singularCochainMap,
    chainPhase_singularCochainMap]

/-- **The phase of a homotopy of classifying maps and a chain of the manifold.**  For a
homotopy `h` from `f` to `f'`, a chain `x` of the cylinder from a fundamental cycle `y` at the
time `0` to `y'` at the time `1`, a chain `a` of the manifold from `y'` to `y''` and a chain `x'`
of the cylinder from `y` to `y''`, the phase of `h` on `x'` is the phase of `h` on `x` times
the value on `a` of the cocycle pulled back along the map of the bases of `f'`. -/
theorem ClassifyingHomotopy.chainPhase_base_add
    (hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0) (h : ClassifyingHomotopy f f')
    {y y' y'' : FundamentalCycle Y}
    (x : ChainBetween
      (y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y'.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier))))
    (a : ChainBetween y'.chain y''.chain)
    (x' : ChainBetween
      (y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y''.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))) :
    chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) h.base α) x'.chain =
      chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) f'.base α) a.chain *
        chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) h.base α) x.chain := by
  have e : h.base.comp ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
      (ContinuousMap.id Y.carrier)) = f'.base := by
    ext1 p
    exact h.base_one p
  have hb : singularChainBoundary (unitInterval × Y.carrier) (d + 1)
      (x.chain + singularChainPush (d + 1) ((ContinuousMap.const Y.carrier (1 :
        unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)) a.chain) =
      y''.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)) -
        y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
            (ContinuousMap.id Y.carrier)) := by
    have hpush := singularChainBoundary_singularChainPush (d + 1)
      ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)) a.chain
    rw [map_add, x.boundary_eq, hpush]
    change _ + singularChainPush d ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
      (ContinuousMap.id Y.carrier)) (singularChainBoundary Y.carrier (d + 1) a.chain) = _
    rw [a.boundary_eq, map_sub]
    change y'.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)) -
        _ + (y''.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)) -
        y'.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
            (ContinuousMap.id Y.carrier))) = _
    abel
  rw [ClassifyingHomotopy.chainPhase_base_eq hα h h x' ⟨_, hb⟩, chainPhase_add_right,
    chainPhase_singularCochainMap _ _ (singularChainPush (d + 1)
      ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)) a.chain),
    ← singularChainPush_comp, e, ← chainPhase_singularCochainMap, mul_comm]

/-- The constant homotopy of a classifying map. -/
def ClassifyingHomotopy.refl (f : ClassifyingMap E Q) : ClassifyingHomotopy f f :=
  ⟨(f.toMap.comp ContinuousMap.snd, f.base.comp ContinuousMap.snd), fun _ => rfl, fun _ => rfl,
    fun g _ q => f.map_smul g q, fun _ q => f.proj_toMap q⟩

/-- **No holonomy.**  The phase of a homotopy from a classifying map to itself, on a chain of
the cylinder from a fundamental cycle at the time `0` to the same cycle at the time `1`, is
`1`: the homotopy can be replaced by the constant one, for which the chain gives a cycle of the
manifold of degree `d + 1`, a boundary. -/
theorem ClassifyingHomotopy.chainPhase_base_self
    (hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0) (h : ClassifyingHomotopy f f)
    {y : FundamentalCycle Y}
    (x : ChainBetween
      (y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))) :
    chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) h.base α) x.chain = 1 := by
  rw [ClassifyingHomotopy.chainPhase_base_eq hα h (ClassifyingHomotopy.refl f) x x]
  change chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1)
    (f.base.comp ContinuousMap.snd) α) x.chain = 1
  rw [chainPhase_singularCochainMap, singularChainPush_comp]
  have hcyc : singularChainBoundary Y.carrier (d + 1)
      (singularChainPush (d + 1) (ContinuousMap.snd : C(unitInterval × Y.carrier,
        Y.carrier)) x.chain) =
      0 := by
    have hpush := singularChainBoundary_singularChainPush (d + 1)
      (ContinuousMap.snd : C(unitInterval × Y.carrier, Y.carrier)) x.chain
    rw [hpush]
    change singularChainPush d (ContinuousMap.snd : C(unitInterval × Y.carrier, Y.carrier))
      (singularChainBoundary (unitInterval × Y.carrier) (d + 1) x.chain) = 0
    rw [x.boundary_eq]
    change singularChainPush d (ContinuousMap.snd : C(unitInterval × Y.carrier, Y.carrier))
      (singularChainPush d ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)) y.chain -
        singularChainPush d ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)) y.chain) = 0
    rw [map_sub, ← singularChainPush_comp, ← singularChainPush_comp]
    exact sub_self _
  obtain ⟨b, hb⟩ := Manifold.exists_boundary_eq_of_finrank_lt (I := 𝓡 d) (M := Y.carrier)
    (i := d + 1) (by simp) hcyc
  rw [← hb, ← chainPhase_singularCochainMap]
  exact chainPhase_boundary_eq_one (singularCoboundary_singularCochainMap_eq_zero f.base hα) b

end PrincipalBundleB

namespace metrizedLine

open _root_.FiniteGauge.PrincipalBundleB

variable {Γ : Type v} [Group Γ] {B : Type} [TopologicalSpace B] {E : PrincipalBundleB Γ B}
  [ContractibleSpace E.TotalSpace] {d : ℕ} {α : singularCochain B (Additive Circle) (d + 1)}
  {hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0} {Y : ClosedOrientedManifold d}
  {Q : PrincipalBundleB Γ Y.carrier}

/-- **The first law of the metrized line**: for a fixed classifying map `f`, the values of an
element at two fundamental cycles joined by a chain `a` of the manifold differ by the value on
`a` of the cocycle pulled back along the map of the bases of `f`. -/
theorem apply_eq (l : metrizedLine E α hα Q) (f : ClassifyingMap E Q) {y y' : FundamentalCycle Y}
    (a : ChainBetween y.chain y'.chain) :
    l f y' = (chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) f.base α) a.chain : ℂ) *
      l f y :=
  l.2.1 f y y' a

/-- **The second law of the metrized line**: the values of an element at two classifying maps
joined by a homotopy `h`, and at two fundamental cycles joined by a chain `x` of the cylinder,
differ by the value on `x` of the cocycle pulled back along the map of the cylinder of `h`. -/
theorem apply_eq_of_homotopy (l : metrizedLine E α hα Q) {f f' : ClassifyingMap E Q}
    (h : ClassifyingHomotopy f f') {y y' : FundamentalCycle Y}
    (x : ChainBetween
      (y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y'.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))) :
    l f' y' = (chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) h.base α) x.chain : ℂ) *
      l f y :=
  l.2.2 f f' h y y' x

/-- The element of the metrized line with the function `l`. -/
def mk (l : ClassifyingMap E Q → FundamentalCycle Y → ℂ)
    (h₁ : ∀ (f : ClassifyingMap E Q) (y y' : FundamentalCycle Y)
      (a : ChainBetween y.chain y'.chain),
      l f y' = (chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) f.base α)
        a.chain : ℂ) * l f y)
    (h₂ : ∀ (f f' : ClassifyingMap E Q) (h : ClassifyingHomotopy f f')
      (y y' : FundamentalCycle Y)
      (x : ChainBetween
        (y.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)))
        (y'.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)))),
      l f' y' = (chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) h.base α)
        x.chain : ℂ) * l f y) : metrizedLine E α hα Q :=
  (⟨l, h₁, h₂⟩ : classifyingLine E α Q)

/-- The function of the element `metrizedLine.mk l h₁ h₂` is `l`. -/
@[simp]
theorem mk_apply (l : ClassifyingMap E Q → FundamentalCycle Y → ℂ) (h₁ h₂)
    (f : ClassifyingMap E Q) (y : FundamentalCycle Y) :
    (mk (α := α) (hα := hα) l h₁ h₂) f y = l f y :=
  rfl

/-- Two elements of the metrized line with the same values are equal. -/
@[ext]
theorem ext {l l' : metrizedLine E α hα Q} (h : ∀ f y, l f y = l' f y) : l = l' :=
  Subtype.ext (funext fun f => funext (h f))

/-- The values of a sum. -/
@[simp]
theorem add_apply (l l' : metrizedLine E α hα Q) (f : ClassifyingMap E Q)
    (y : FundamentalCycle Y) : (l + l') f y = l f y + l' f y :=
  rfl

/-- The values of a multiple. -/
@[simp]
theorem smul_apply (c : ℂ) (l : metrizedLine E α hα Q) (f : ClassifyingMap E Q)
    (y : FundamentalCycle Y) : (c • l) f y = c * l f y :=
  rfl

/-- The value of an element of the metrized line at a classifying map and a fundamental cycle
is its value at any other classifying map and fundamental cycle, times a complex number of
modulus one. -/
theorem exists_apply_eq (f₀ f : ClassifyingMap E Q) (y₀ y : FundamentalCycle Y) :
    ∃ c : Circle, ∀ l : metrizedLine E α hα Q, l f y = (c : ℂ) * l f₀ y₀ :=
  exists_classifyingLine_apply_eq E α Q f₀ f y₀ y

/-- **The inner product of the metrized line** is `conj (l f y) * l' f y`, for every
classifying map `f` and every fundamental cycle `y`. -/
theorem inner_eq (l l' : metrizedLine E α hα Q) (f : ClassifyingMap E Q)
    (y : FundamentalCycle Y) : inner ℂ l l' = conj (l f y) * l' f y := by
  obtain ⟨c, hc⟩ := exists_apply_eq (α := α) (hα := hα) f
    (Classical.choice (ClassifyingMap.nonempty E Q)) y
    ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩
  change conj (l (Classical.choice (ClassifyingMap.nonempty E Q))
      ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩) *
    l' (Classical.choice (ClassifyingMap.nonempty E Q))
      ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩ = _
  rw [hc l, hc l', map_mul, mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self,
    Circle.normSq_coe, Complex.ofReal_one, one_mul]

/-- The norm of an element of the metrized line is its constant modulus. -/
theorem norm_eq (l : metrizedLine E α hα Q) (f : ClassifyingMap E Q) (y : FundamentalCycle Y) :
    ‖l‖ = ‖l f y‖ := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) l
  rw [inner_eq l l f y, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at h
  have h2 : ‖l f y‖ ^ 2 = ‖l‖ ^ 2 := Complex.ofReal_injective (by simpa using h)
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2).symm

/-- An element of the metrized line that vanishes at one classifying map and one fundamental
cycle is zero. -/
theorem eq_zero_of_apply_eq_zero (l : metrizedLine E α hα Q) (f : ClassifyingMap E Q)
    (y : FundamentalCycle Y) (h : l f y = 0) : l = 0 := by
  have h0 : ‖l‖ = 0 := by rw [norm_eq l f y, h, norm_zero]
  exact norm_eq_zero.1 h0

/-- **Every complex number is a value**: for a classifying map `f₀`, a fundamental cycle `y₀`
and a complex number `z` there is an element of the metrized line with the value `z` at `f₀`
and `y₀`.  Its value at `f` and `y` is `z` times the phase of a homotopy from `f₀` to `f` on a
chain of the cylinder from `y₀` to `y`, up to a constant; the phase depends neither on the
homotopy nor on the chain, and the phases multiply. -/
theorem exists_apply_eq_of (f₀ : ClassifyingMap E Q) (y₀ : FundamentalCycle Y) (z : ℂ) :
    ∃ l : metrizedLine E α hα Q, l f₀ y₀ = z := by
  have H : ∀ f : ClassifyingMap E Q, ClassifyingHomotopy f₀ f := fun f =>
    Classical.choice (ClassifyingHomotopy.nonempty f₀ f)
  have X : ∀ y : FundamentalCycle Y, ChainBetween
      (y₀.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier))) :=
    fun y => Classical.choice (nonempty_chainBetween_cylinder Y y₀ y)
  let l₁ : metrizedLine E α hα Q := mk (fun f y =>
    (chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) (H f).base α) (X y).chain : ℂ))
    (fun f y y' a => by
      rw [ClassifyingHomotopy.chainPhase_base_add hα (H f) (X y) a (X y'), Circle.coe_mul])
    (fun f f' h y y' x => by
      rw [ClassifyingHomotopy.chainPhase_base_trans hα (H f) h (H f') (X y) x (X y'),
        Circle.coe_mul, mul_comm])
  have hne : l₁ f₀ y₀ ≠ 0 := Circle.coe_ne_zero _
  exact ⟨(z / l₁ f₀ y₀) • l₁, by rw [smul_apply, div_mul_cancel₀ z hne]⟩

/-- Evaluation at a classifying map and a fundamental cycle identifies the metrized line with
the complex numbers. -/
def evalEquiv (f : ClassifyingMap E Q) (y : FundamentalCycle Y) :
    metrizedLine E α hα Q ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective
    { toFun := fun l => l f y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨(injective_iff_map_eq_zero _).2 fun l hl => eq_zero_of_apply_eq_zero l f y hl,
      fun z => exists_apply_eq_of f y z⟩

/-- The identification of the metrized line with the complex numbers is the evaluation. -/
@[simp]
theorem evalEquiv_apply (f : ClassifyingMap E Q) (y : FundamentalCycle Y)
    (l : metrizedLine E α hα Q) : evalEquiv f y l = l f y :=
  rfl

variable (E hα Q) in
/-- **The metrized line of a bundle is a line**: for every universal bundle, every cocycle and
every principal bundle over a closed oriented manifold, it has dimension one. -/
theorem finrank_eq_one : Module.finrank ℂ (metrizedLine E α hα Q) = 1 := by
  rw [(evalEquiv (α := α) (hα := hα) (Classical.choice (ClassifyingMap.nonempty E Q))
    ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩).finrank_eq, Module.finrank_self]

/-- **For the zero cocycle the elements are constant**: an element of the metrized line of the
zero cocycle has the same value at all classifying maps and all fundamental cycles. -/
theorem apply_eq_apply_of_zero
    (l : metrizedLine E (0 : singularCochain B (Additive Circle) (d + 1)) (map_zero _) Q)
    (f f' : ClassifyingMap E Q) (y y' : FundamentalCycle Y) : l f' y' = l f y := by
  obtain ⟨h⟩ := ClassifyingHomotopy.nonempty f f'
  obtain ⟨x⟩ := nonempty_chainBetween_cylinder Y y y'
  rw [apply_eq_of_homotopy l h x, map_zero, chainPhase_zero_left, Circle.coe_one, one_mul]

/-- **The line of a coboundary is trivialised**: for a cochain `β` of degree `d` of the base
of the universal bundle, the function `(f, y) ↦ ⟨f̄^*β, y⟩` of the classifying maps and the
fundamental cycles is an element of the metrized line of the coboundary `δβ`. -/
def ofCochain (E : PrincipalBundleB Γ B) [ContractibleSpace E.TotalSpace]
    {Y : ClosedOrientedManifold d} (Q : PrincipalBundleB Γ Y.carrier)
    (β : singularCochain B (Additive Circle) d) :
    metrizedLine E (singularCoboundary ℤ B (Additive Circle) d β)
      (singularCoboundary_sq_apply ℤ B (Additive Circle) d β) Q :=
  mk (fun f y => (chainPhase (singularCochainMap ℤ (Additive Circle) d f.base β) y.chain : ℂ))
    (fun f y y' a => by
      have h : y'.chain = HAdd.hAdd (β := singularChain Y.carrier d) y.chain
          (singularChainBoundary Y.carrier (d + 1) a.chain) := by
        rw [a.boundary_eq]
        exact (add_sub_cancel _ _).symm
      have h' : chainPhase (singularCochainMap ℤ (Additive Circle) d f.base β) y'.chain =
          chainPhase (singularCochainMap ℤ (Additive Circle) d f.base β) y.chain *
            chainPhase (singularCochainMap ℤ (Additive Circle) d f.base β)
              (singularChainBoundary Y.carrier (d + 1) a.chain) := by
        rw [← chainPhase_add_right]
        exact congrArg (chainPhase _) h
      rw [singularCochainMap_singularCoboundary, chainPhase_singularCoboundary, h',
        Circle.coe_mul, mul_comm])
    (fun f f' h y y' x => by
      have e0 : h.base.comp ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)) = f.base := by
        ext1 p
        exact h.base_zero p
      have e1 : h.base.comp ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
          (ContinuousMap.id Y.carrier)) = f'.base := by
        ext1 p
        exact h.base_one p
      have hx : chainPhase (singularCochainMap ℤ (Additive Circle) d h.base β)
          (singularChainBoundary (unitInterval × Y.carrier) (d + 1) x.chain) =
          chainPhase (singularCochainMap ℤ (Additive Circle) d f'.base β) y'.chain /
            chainPhase (singularCochainMap ℤ (Additive Circle) d f.base β) y.chain := by
        rw [x.boundary_eq]
        change chainPhase _ (singularChainPush d ((ContinuousMap.const Y.carrier (1 :
            unitInterval)).prodMk
            (ContinuousMap.id Y.carrier)) y'.chain -
          singularChainPush d ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
            (ContinuousMap.id Y.carrier)) y.chain) = _
        rw [chainPhase_sub_right, chainPhase_singularCochainMap, chainPhase_singularCochainMap,
          ← singularChainPush_comp, ← singularChainPush_comp, e0, e1,
          ← chainPhase_singularCochainMap, ← chainPhase_singularCochainMap]
      rw [singularCochainMap_singularCoboundary, chainPhase_singularCoboundary, hx,
        ← Circle.coe_mul, div_mul_cancel])

/-- The values of the trivialising element of the line of a coboundary. -/
@[simp]
theorem ofCochain_apply (β : singularCochain B (Additive Circle) d) (f : ClassifyingMap E Q)
    (y : FundamentalCycle Y) :
    ofCochain E Q β f y =
      (chainPhase (singularCochainMap ℤ (Additive Circle) d f.base β) y.chain : ℂ) :=
  rfl

/-- The trivialising element of the line of a coboundary has norm one. -/
theorem norm_ofCochain (β : singularCochain B (Additive Circle) d) : ‖ofCochain E Q β‖ = 1 := by
  rw [norm_eq _ (Classical.choice (ClassifyingMap.nonempty E Q))
    ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩, ofCochain_apply, Circle.norm_coe]

end metrizedLine

end FiniteGauge
