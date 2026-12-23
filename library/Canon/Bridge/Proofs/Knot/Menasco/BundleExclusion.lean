/-
The exterior of a link is no interval bundle over a closed non-orientable surface, and that of an
alternating link that is no necklace is no product of a torus with an interval.
-/
import Canon.Bridge.Proofs.Knot.Menasco.MeridianGroup
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.Menasco.DehnNonabelian
import Canon.Lemmas.Surface.ClosedTypesUnique
import Canon.Lemmas.Topology.IBundleHomotopyEquiv
import Mathlib.Topology.Separation.Regular

/-!
# The exceptional bundles of hyperbolisation and link exteriors

The hyperbolisation theorem excepts the product of the torus with the interval and the interval
bundle over the Klein bottle.  The first has a commutative group, the group of an alternating
link that is no necklace of bigons has not.  The abelianised group of an interval bundle over a
closed non-orientable surface has an element of order two, that of a link in the sphere is free.

## Main results

* `Knot.Tube.isEmpty_homeomorph_torusProduct_of_not_isNecklace`
* `Knot.Tube.not_isIBundle_exterior_of_isNonorientableOfGenus`
-/

noncomputable section

open Set Topology Metric
open scoped Manifold

namespace Knot.Tube

open Diagram

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The group of the product of the torus with the interval is commutative. -/
theorem commute_fundamentalGroup_torusProduct (z : (Circle × Circle) × unitInterval)
    (g h : FundamentalGroup ((Circle × Circle) × unitInterval) z) : Commute g h := by
  obtain ⟨⟨a, b⟩, t⟩ := z
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  let φ := (FundamentalGroup.fstMulEquiv (a, b) t).trans (FundamentalGroup.torusEquiv a b)
  simpa using (Commute.all (φ g) (φ h)).map φ.symm.toMonoidHom

/-- **No product of a torus with an interval.**  The exterior of a link with a connected reduced
prime alternating code that is no necklace of bigons is not homeomorphic to `T² × [0, 1]`. -/
theorem isEmpty_homeomorph_torusProduct_of_not_isNecklace {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOf o L) (hc : D.IsConnected) (hr : D.IsReduced) (ha : D.IsAlternating)
    (hp : D.IsPrime) (d₀ : D.Dart) (hN : ¬(Menasco.arcData D hc hr ha hp d₀).IsNecklace)
    (T : Tube L.toSphere) : IsEmpty (↥T.exterior ≃ₜ (Circle × Circle) × unitInterval) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨x₀, Ψ, -⟩ := exists_mulEquiv_dehnGroup_sphere hD hc d₀ T
  obtain ⟨g, h, hgh⟩ := DehnGroup.exists_not_commute (d₀ := d₀) hc hr ha hp hN
  let E : ContinuousMap.HomotopyEquiv ↥L.toSphere.complement ((Circle × Circle) × unitInterval) :=
    T.exteriorHomotopyEquiv.symm.trans e.toHomotopyEquiv
  let f := FundamentalGroup.mulEquivOfHomotopyEquiv E x₀
  refine hgh ?_
  have hcomm := (commute_fundamentalGroup_torusProduct _ (f (Ψ.symm g)) (f (Ψ.symm h))).map
    (f.symm.trans Ψ).toMonoidHom
  simpa using hcomm

/-- **No interval bundle over a non-orientable surface.**  The exterior of a link in the sphere is
not the total space of an interval bundle over a closed non-orientable surface, of any genus. -/
theorem not_isIBundle_exterior_of_isNonorientableOfGenus {n : ℕ} {L : Link (𝓡 3) S3 n}
    (T : Tube L) {F : Type*} [TopologicalSpace F] {g : ℕ}
    (hF : Surface.IsNonorientableOfGenus F g) (p : ↥T.exterior → F) : ¬IsIBundle p := by
  intro hp
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have : CompactSpace F := hp.compactSpace_base
  have : T2Space F := by
    refine ⟨fun y z hyz => ?_⟩
    obtain ⟨U, V, hU, hV, hyU, hzV, hUV⟩ := normal_separation
      ((hp.isProperMap.isCompact_preimage (isCompact_singleton (x := y))).isClosed)
      ((hp.isProperMap.isCompact_preimage (isCompact_singleton (x := z))).isClosed)
      (disjoint_left.2 fun x (hx : p x = y) (hx' : p x = z) => hyz (hx.symm.trans hx'))
    refine ⟨(p '' Uᶜ)ᶜ, (p '' Vᶜ)ᶜ, (hp.isClosedMap _ hU.isClosed_compl).isOpen_compl,
      (hp.isClosedMap _ hV.isClosed_compl).isOpen_compl, fun ⟨x, hx, hxy⟩ => hx (hyU hxy),
      fun ⟨x, hx, hxz⟩ => hx (hzV hxz), disjoint_left.2 fun w hwU hwV => ?_⟩
    obtain ⟨x, rfl⟩ := hp.surjective w
    by_cases hxU : x ∈ U
    · exact hwV ⟨x, disjoint_left.1 hUV hxU, rfl⟩
    · exact hwU ⟨x, hxU, rfl⟩
  obtain ⟨e, he⟩ := hp.exists_homotopyEquiv
  obtain ⟨y, a, ha, hsq⟩ := hF.exists_abelianization_sq_eq_one
  obtain ⟨x, hx⟩ := hp.surjective y
  obtain rfl : e x = y := (he x).trans hx
  obtain ⟨φ⟩ := L.nonempty_abelianization_addEquiv_sphere (T.exteriorHomotopyEquiv x)
  let ι := ((FundamentalGroup.mulEquivOfHomotopyEquiv e x).symm.trans
    (FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv x)).abelianizationCongr
  refine ha (ι.injective (Additive.ofMul.injective (φ.injective ?_)))
  have h2 : 2 • φ (Additive.ofMul (ι a)) = 0 := by
    rw [← map_nsmul, ← ofMul_pow, ← map_pow, hsq, map_one, ofMul_one, map_zero]
  rw [map_one, ofMul_one, map_zero]
  funext i
  simpa using congrFun h2 i

end Knot.Tube
