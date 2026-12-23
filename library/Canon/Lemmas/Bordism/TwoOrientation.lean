/-
The orientation conventions of the collars of the two sides of a bordism between bordisms.
-/
import Canon.Bordism.TwoBordism
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.SideCollar
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# The collars of the two sides of a bordism between bordisms and the orientations

A bordism `W` from `S` to `T`, both from `M` to `N`, carries conditions on the orientations for
the collars of its source and of its target only.  The behaviour of the collars of the two sides
is then forced by the conditions at the corners: the collar of the side `[0, 1] × M` reverses
the product orientation of `[0, ∞) × ([0, 1] × M)`, and the collar of the side `[0, 1] × N`
preserves the product orientation of `[0, ∞) × ([0, 1] × N)`.

Near the corner of the source and of the side over `M`, the collar of the side at
`(t, (s, x))` is the collar of the source at `(s, (t, x))`; exchanging the two half-line
coordinates reverses the product orientation, and the collars of the source of `W`, of the
incoming end of `S` and of the incoming end of the cylinder preserve the orientations.  Every
point of `[0, ∞) × ([0, 1] × M)` is joined to such a corner point inside a connected set, and a
local diffeomorphism which reverses orientation at one point of a connected set does so on the
whole set.

## Main results

* `BordismB.reverses_prodLeftComm`: the rearrangement `A × (P × Y) ≃ P × (A × Y)` reverses the
  product orientations when `dim A * dim P` is odd.
* `BordismB.TwoBordism.reverses_inCollar`, `BordismB.TwoBordism.preserves_outCollar`.
-/

open scoped Manifold ContDiff Topology
open Set Module

noncomputable section

namespace BordismB

section Rearrange

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} {A : Type*}
  [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {P : Type*}
  [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J 1 Y]

/-- The rearrangement `A × (P × Y) ≃ P × (A × Y)`, `(a, (p, y)) ↦ (p, (a, y))`, reverses the
product orientations when `dim A * dim P` is odd: it exchanges the first two factors. -/
theorem reverses_prodLeftComm (oA : Manifold.Orientation IA A) (oP : Manifold.Orientation IP P)
    (oY : Manifold.Orientation J Y) (h : Odd (finrank ℝ EA * finrank ℝ EP)) :
    (oA.prod (oP.prod oY)).Reverses (oP.prod (oA.prod oY)) (prodLeftComm IA A IP P J Y) := by
  intro q
  -- `(a, (p, y)) ↦ ((a, p), y) ↦ ((p, a), y) ↦ (p, (a, y))`
  have hassoc : ContMDiff ((IA.prod IP).prod J) (IA.prod (IP.prod J)) ∞
      (Equiv.prodAssoc A P Y) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
  have hassoc' : ContMDiff ((IP.prod IA).prod J) (IP.prod (IA.prod J)) ∞
      (Equiv.prodAssoc P A Y) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
  have hsymm : ContMDiff (IA.prod (IP.prod J)) ((IA.prod IP).prod J) ∞
      (fun q : A × (P × Y) => ((q.1, q.2.1), q.2.2)) :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hsw : ContMDiff (IA.prod IP) (IP.prod IA) ∞ (Prod.swap : A × P → P × A) :=
    contMDiff_snd.prodMk contMDiff_fst
  have hswap : ContMDiff ((IA.prod IP).prod J) ((IP.prod IA).prod J) ∞
      (Prod.map (Prod.swap : A × P → P × A) (id : Y → Y)) :=
    (hsw.comp contMDiff_fst).prodMk contMDiff_snd
  -- the inverse of the reassociation preserves the orientations
  have h1 : (oA.prod (oP.prod oY)).PreservesAt ((oA.prod oP).prod oY)
      (fun q : A × (P × Y) => ((q.1, q.2.1), q.2.2)) q :=
    Manifold.Orientation.PreservesAt.of_comp_right (j := Equiv.prodAssoc A P Y)
      (ψ := fun q : A × (P × Y) => ((q.1, q.2.1), q.2.2)) (w := ((q.1, q.2.1), q.2.2))
      (Manifold.Orientation.preserves_prodAssoc oA oP oY _)
      (Manifold.Orientation.preservesAt_id _ _)
      (hsymm.mdifferentiableAt (by simp)) (hassoc.mdifferentiableAt (by simp))
  -- the exchange of the first two factors reverses them
  have h2 : ((oA.prod oP).prod oY).PreservesAt (-((oP.prod oA).prod oY))
      (Prod.map (Prod.swap : A × P → P × A) (id : Y → Y)) ((q.1, q.2.1), q.2.2) := by
    rw [← Manifold.Orientation.neg_prod]
    exact Manifold.Orientation.PreservesAt.prodMap
      (Manifold.Orientation.reverses_prod_swap_of_odd oA oP h _)
      (Manifold.Orientation.preservesAt_id _ _)
      (hsw.mdifferentiableAt (by simp)) mdifferentiableAt_id
  have h3 : (-((oP.prod oA).prod oY)).PreservesAt (-(oP.prod (oA.prod oY)))
      (Equiv.prodAssoc P A Y) ((q.2.1, q.1), q.2.2) :=
    (Manifold.Orientation.preserves_prodAssoc oP oA oY _).neg_neg
  have h23 : ((oA.prod oP).prod oY).PreservesAt (-(oP.prod (oA.prod oY)))
      (Equiv.prodAssoc P A Y ∘ Prod.map (Prod.swap : A × P → P × A) (id : Y → Y))
      ((q.1, q.2.1), q.2.2) :=
    Manifold.Orientation.PreservesAt.comp
      (f := Prod.map (Prod.swap : A × P → P × A) (id : Y → Y)) (g := Equiv.prodAssoc P A Y)
      (x := ((q.1, q.2.1), q.2.2)) h3 h2 (hassoc'.mdifferentiableAt (by simp))
      (hswap.mdifferentiableAt (by simp))
  exact Manifold.Orientation.PreservesAt.comp
    (f := fun q : A × (P × Y) => ((q.1, q.2.1), q.2.2))
    (g := Equiv.prodAssoc P A Y ∘ Prod.map (Prod.swap : A × P → P × A) (id : Y → Y)) (x := q)
    h23 h1 ((hassoc'.comp hswap).mdifferentiableAt (by simp))
    (hsymm.mdifferentiableAt (by simp))

end Rearrange

section Corner

variable {m : ℕ} {Mc : Type} [TopologicalSpace Mc] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Mc]
  [IsManifold (𝓡 m) 1 Mc]
  {Sc : Type} [TopologicalSpace Sc] [ChartedSpace (EuclideanHalfSpace (m + 1)) Sc]
  [IsManifold (𝓡∂ (m + 1)) 1 Sc]
  {Cc : Type} [TopologicalSpace Cc] [ChartedSpace (EuclideanHalfSpace (m + 1)) Cc]
  [IsManifold (𝓡∂ (m + 1)) 1 Cc]
  {X : Type} [TopologicalSpace X]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) X]
  [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) 1 X]

/-- Two collars at a corner.  Let `face : [0, ∞) × S → X` and `side : [0, ∞) × C → X` be local
diffeomorphisms, and `cS : [0, ∞) × M → S`, `cC : [0, ∞) × M → C` collars of `M` in `S` and in
`C`, such that `face (s, cS (t, x)) = side (t, cC (s, x))` for `s, t < ε`.  If `face`, `cS` and
`cC` preserve the product orientations, then `side` reverses them at the points
`(t, cC (s, x))` with `s, t < ε`: the two half-line coordinates are exchanged. -/
theorem preservesAt_neg_side_of_corner {oM : Manifold.Orientation (𝓡 m) Mc}
    {oS : Manifold.Orientation (𝓡∂ (m + 1)) Sc} {oC : Manifold.Orientation (𝓡∂ (m + 1)) Cc}
    {oX : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) X}
    {face : EuclideanHalfSpace 1 × Sc → X} {side : EuclideanHalfSpace 1 × Cc → X}
    {cS : EuclideanHalfSpace 1 × Mc → Sc} {cC : EuclideanHalfSpace 1 × Mc → Cc}
    (hface : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ face)
    (hface' : (halfLine.prod oS).Preserves oX face)
    (hside : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ side)
    (hcS : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ cS)
    (hcS' : (halfLine.prod oM).Preserves oS cS)
    (hcC : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ cC)
    (hcC' : (halfLine.prod oM).Preserves oC cC) {ε : ℝ}
    (hcorner : ∀ (s t : EuclideanHalfSpace 1) (x : Mc), s.1 0 < ε → t.1 0 < ε →
      face (s, cS (t, x)) = side (t, cC (s, x)))
    {s t : EuclideanHalfSpace 1} {x : Mc} (hs : s.1 0 < ε) (ht : t.1 0 < ε) :
    (halfLine.prod oC).PreservesAt (-oX) side (t, cC (s, x)) := by
  have hL : (halfLine.prod (halfLine.prod oM)).PreservesAt (-(halfLine.prod (halfLine.prod oM)))
      (prodLeftComm (𝓡∂ 1) (EuclideanHalfSpace 1) (𝓡∂ 1) (EuclideanHalfSpace 1) (𝓡 m) Mc)
      (t, (s, x)) :=
    reverses_prodLeftComm halfLine halfLine oM (by simp) _
  have hd1 : MDifferentiableAt ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 m))) ((𝓡∂ 1).prod (𝓡∂ (m + 1)))
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) cS) (s, (t, x)) :=
    MDifferentiableAt.prodMap mdifferentiableAt_id ((hcS (t, x)).mdifferentiableAt (by simp))
  have h1 : (halfLine.prod (halfLine.prod oM)).PreservesAt (halfLine.prod oS)
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) cS) (s, (t, x)) :=
    Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
      (hcS' (t, x)) mdifferentiableAt_id ((hcS (t, x)).mdifferentiableAt (by simp))
  have h12 : (halfLine.prod (halfLine.prod oM)).PreservesAt oX
      (face ∘ Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) cS) (s, (t, x)) :=
    Manifold.Orientation.PreservesAt.comp
      (f := Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) cS) (g := face)
      (x := (s, (t, x))) (hface' (s, cS (t, x))) h1
      ((hface (s, cS (t, x))).mdifferentiableAt (by simp)) hd1
  have h3 : (halfLine.prod (halfLine.prod oM)).PreservesAt (-oX)
      ((face ∘ Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) cS) ∘
        prodLeftComm (𝓡∂ 1) (EuclideanHalfSpace 1) (𝓡∂ 1) (EuclideanHalfSpace 1) (𝓡 m) Mc)
      (t, (s, x)) :=
    Manifold.Orientation.PreservesAt.comp
      (f := prodLeftComm (𝓡∂ 1) (EuclideanHalfSpace 1) (𝓡∂ 1) (EuclideanHalfSpace 1) (𝓡 m) Mc)
      (g := face ∘ Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) cS)
      (x := (t, (s, x))) h12.neg_neg hL
      (((hface (s, cS (t, x))).mdifferentiableAt (by simp)).comp (s, (t, x)) hd1)
      ((prodLeftComm (𝓡∂ 1) (EuclideanHalfSpace 1) (𝓡∂ 1) (EuclideanHalfSpace 1) (𝓡 m)
        Mc).mdifferentiable (by simp) _)
  -- near `(t, (s, x))` this map is the collar of the side at the points of the collar `cC`
  have hopen : IsOpen {q : EuclideanHalfSpace 1 × (EuclideanHalfSpace 1 × Mc) |
      Manifold.halfLineCoord q.1 < ε ∧ Manifold.halfLineCoord q.2.1 < ε} :=
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const).inter
      (isOpen_lt (Manifold.continuous_halfLineCoord.comp (continuous_fst.comp continuous_snd))
        continuous_const)
  have heq : ((face ∘ Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) cS) ∘
      prodLeftComm (𝓡∂ 1) (EuclideanHalfSpace 1) (𝓡∂ 1) (EuclideanHalfSpace 1) (𝓡 m) Mc)
        =ᶠ[𝓝 (t, (s, x))]
      (side ∘ Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) cC) := by
    filter_upwards [hopen.mem_nhds ⟨ht, hs⟩] with q hq
    exact hcorner q.2.1 q.1 q.2.2 hq.2 hq.1
  have h5 : (halfLine.prod (halfLine.prod oM)).PreservesAt (halfLine.prod oC)
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) cC) (t, (s, x)) :=
    Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
      (hcC' (s, x)) mdifferentiableAt_id ((hcC (s, x)).mdifferentiableAt (by simp))
  exact Manifold.Orientation.PreservesAt.of_comp_right
    (j := Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) cC) (ψ := side)
    (w := (t, (s, x))) h5 (h3.congr_of_eventuallyEq heq)
    ((hside (t, cC (s, x))).mdifferentiableAt (by simp))
    (MDifferentiableAt.prodMap mdifferentiableAt_id ((hcC (s, x)).mdifferentiableAt (by simp)))

end Corner

variable {m : ℕ}

/-- Every point of `[0, ∞) × ([0, 1] × M)` lies in a preconnected set which contains a point
`(0, c)` with `c` on the end `{0} × M` of the cylinder: the set `[0, ∞) × ([0, 1] × {x})`. -/
theorem exists_isPreconnected_halfLine_prod_cylinder (M : ClosedOrientedManifold m)
    (p : EuclideanHalfSpace 1 × (cylinder M).carrier) :
    ∃ (U : Set (EuclideanHalfSpace 1 × (cylinder M).carrier)) (x : M.carrier),
      IsPreconnected U ∧ p ∈ U ∧
        (Manifold.halfLineMk 0, (cylinder M).inCollar (Manifold.halfLineMk 0, x)) ∈ U := by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hcont : Continuous fun u : Icc (0 : ℝ) 1 =>
      (cylinderDiffeomorph M).symm (u, (cylinderDiffeomorph M p.2).2) :=
    (cylinderDiffeomorph M).symm.continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨univ ×ˢ range fun u : Icc (0 : ℝ) 1 =>
      (cylinderDiffeomorph M).symm (u, (cylinderDiffeomorph M p.2).2),
    (cylinderDiffeomorph M p.2).2, isPreconnected_univ.prod (isPreconnected_range hcont),
    ⟨mem_univ _, ⟨(cylinderDiffeomorph M p.2).1, (cylinderDiffeomorph M).symm_apply_apply p.2⟩⟩,
    ⟨mem_univ _, ⟨⟨0, by simp⟩, ?_⟩⟩⟩
  show (cylinderDiffeomorph M).symm (⟨0, by simp⟩, (cylinderDiffeomorph M p.2).2) =
    (cylinder M).inCollar (Manifold.halfLineMk 0, (cylinderDiffeomorph M p.2).2)
  rw [← cylinderDiffeomorph_inCollar_zero, Diffeomorph.symm_apply_apply]

namespace TwoBordism

variable {M N : ClosedOrientedManifold m} {S T : BordismB M N} (W : TwoBordism S T)

/-- The collar of the side `[0, 1] × M` of a bordism between bordisms reverses the product
orientation of `[0, ∞) × ([0, 1] × M)`, half-line first: this follows from the conditions on the
collar of the source and from the corner of the source and of this side. -/
theorem reverses_inCollar :
    (BordismB.halfLine.prod (cylinder M).orientation).Reverses W.orientation W.inCollar := by
  intro p
  obtain ⟨U, x, hU, hpU, hxU⟩ := exists_isPreconnected_halfLine_prod_cylinder M p
  obtain ⟨ε, hε, hcorner⟩ := W.exists_sourceCollar_inCollar
  have h0lt : (Manifold.halfLineMk 0).1 0 < ε := by
    show Manifold.halfLineCoord (Manifold.halfLineMk 0) < ε
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    exact hε
  have h0 : (BordismB.halfLine.prod (cylinder M).orientation).PreservesAt (-W.orientation)
      W.inCollar (Manifold.halfLineMk 0, (cylinder M).inCollar (Manifold.halfLineMk 0, x)) :=
    preservesAt_neg_side_of_corner W.isLocalDiffeomorph_sourceCollar W.preserves_sourceCollar
      W.isLocalDiffeomorph_inCollar S.isLocalDiffeomorph_inCollar S.preserves_inCollar
      (cylinder M).isLocalDiffeomorph_inCollar (cylinder M).preserves_inCollar hcorner h0lt h0lt
  exact Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) hU (fun q _ => W.isLocalDiffeomorph_inCollar q) hxU h0 hpU

/-- The collar of the side `[0, 1] × N` of a bordism between bordisms preserves the product
orientation of `[0, ∞) × ([0, 1] × N)`, half-line first: this follows from the conditions on the
collar of the source and from the corner of the source and of this side, where the collar of the
outgoing end of the source reverses orientation. -/
theorem preserves_outCollar :
    (BordismB.halfLine.prod (cylinder N).orientation).Preserves W.orientation W.outCollar := by
  intro p
  obtain ⟨U, y, hU, hpU, hyU⟩ := exists_isPreconnected_halfLine_prod_cylinder N p
  obtain ⟨ε, hε, hcorner⟩ := W.exists_sourceCollar_outCollar
  have h0lt : (Manifold.halfLineMk 0).1 0 < ε := by
    show Manifold.halfLineCoord (Manifold.halfLineMk 0) < ε
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    exact hε
  have hface : (BordismB.halfLine.prod (-S.orientation)).Preserves (-W.orientation)
      W.sourceCollar := fun q => by
    rw [Manifold.Orientation.prod_neg]
    exact (W.preserves_sourceCollar q).neg_neg
  have h0 : (BordismB.halfLine.prod (cylinder N).orientation).PreservesAt (-(-W.orientation))
      W.outCollar (Manifold.halfLineMk 0, (cylinder N).inCollar (Manifold.halfLineMk 0, y)) :=
    preservesAt_neg_side_of_corner W.isLocalDiffeomorph_sourceCollar hface
      W.isLocalDiffeomorph_outCollar S.isLocalDiffeomorph_outCollar S.reverses_outCollar
      (cylinder N).isLocalDiffeomorph_inCollar (cylinder N).preserves_inCollar hcorner h0lt h0lt
  rw [Manifold.Orientation.neg_neg] at h0
  exact Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) hU (fun q _ => W.isLocalDiffeomorph_outCollar q) hyU h0 hpU

end TwoBordism

end BordismB
