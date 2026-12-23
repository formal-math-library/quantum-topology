/-
The collar of a product `K × W` with a closed manifold `K`, from a collar of `W`.
-/
import Canon.Bordism.HalfLine
import Canon.Lemmas.Bordism.SideCollar
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# Collars of a product with a closed manifold

Let `c : [0, ∞) × Y → W` be a collar of a boundary piece `Y` of a manifold `W`, and let `K` be
a manifold.  The product `K × W` has the boundary piece `K × Y`, with the collar
`BordismB.prodCollar K c`, `(t, (k, y)) ↦ (k, c (t, y))`: the product of the identity of `K`
with `c`, after the rearrangement of the three factors.

## Main results

* `BordismB.reverses_prodLeftComm_of_odd`: the rearrangement `A × (P × Y) → P × (A × Y)`
  reverses the product orientations when `dim A * dim P` is odd.
* `BordismB.isLocalDiffeomorph_prodCollar`, `BordismB.injective_prodCollar`,
  `BordismB.image_prodCollar`: the collar of the product is a local diffeomorphism, injective,
  and the points with half-line coordinate `0` go onto `K × c '' {t = 0}`.
* `BordismB.preserves_prodCollar_of_odd`: if `c` reverses the product orientation of
  `[0, ∞) × Y` and `K` has odd dimension, the collar of `K × W` preserves the product
  orientations; so it reverses them for the opposite of the product orientation of `K × W`
  (`BordismB.reverses_prodCollar_of_odd`).
-/

open scoped ContDiff Topology Manifold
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

/-- The reassociation `(A × P) × Y ≃ A × (P × Y)` as a diffeomorphism, for arbitrary models. -/
def prodAssocDiffeomorph (IA : ModelWithCorners ℝ EA HA) (A : Type*) [TopologicalSpace A]
    [ChartedSpace HA A] (IP : ModelWithCorners ℝ EP HP) (P : Type*) [TopologicalSpace P]
    [ChartedSpace HP P] (J : ModelWithCorners ℝ F G) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace G Y] :
    ((A × P) × Y) ≃ₘ^∞⟮(IA.prod IP).prod J, IA.prod (IP.prod J)⟯ (A × (P × Y)) where
  toEquiv := Equiv.prodAssoc A P Y
  contMDiff_toFun :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
  contMDiff_invFun :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)

/-- The rearrangement `A × (P × Y) → P × (A × Y)` of the factors of a product of oriented
manifolds reverses the product orientations when `dim A * dim P` is odd. -/
theorem reverses_prodLeftComm_of_odd (oA : Manifold.Orientation IA A)
    (oP : Manifold.Orientation IP P) (oY : Manifold.Orientation J Y)
    (h : Odd (finrank ℝ EA * finrank ℝ EP)) :
    (oA.prod (oP.prod oY)).Reverses (oP.prod (oA.prod oY)) (prodLeftComm IA A IP P J Y) := by
  have h1 : (oA.prod (oP.prod oY)).Preserves ((oA.prod oP).prod oY)
      (prodAssocDiffeomorph IA A IP P J Y).symm :=
    Manifold.Orientation.Preserves.diffeomorph_symm (f := prodAssocDiffeomorph IA A IP P J Y)
      (Manifold.Orientation.preserves_prodAssoc oA oP oY)
  have h2 : ((oA.prod oP).prod oY).Preserves (-((oP.prod oA).prod oY))
      ((Diffeomorph.prodComm IA IP A P ∞).prodCongr (Diffeomorph.refl J Y ∞)) := by
    rw [← Manifold.Orientation.neg_prod]
    exact Manifold.Orientation.Preserves.prodMap
      (Manifold.Orientation.reverses_prod_swap_of_odd oA oP h)
      (Manifold.Orientation.preserves_diffeomorph_refl oY)
      ((Diffeomorph.prodComm IA IP A P ∞).mdifferentiable (by simp))
      ((Diffeomorph.refl J Y ∞).mdifferentiable (by simp))
  have h3 : (-((oP.prod oA).prod oY)).Preserves (-(oP.prod (oA.prod oY)))
      (prodAssocDiffeomorph IP P IA A J Y) :=
    Manifold.Orientation.preserves_neg_neg_iff.2
      (Manifold.Orientation.preserves_prodAssoc oP oA oY)
  exact h1.diffeomorph_trans (h2.diffeomorph_trans h3)

end Rearrange

/-- The collar of the boundary piece `K × Y` of the product `K × W` given by a collar
`c : [0, ∞) × Y → W`: the point `(t, (k, y))` of `[0, ∞) × (K × Y)` goes to `(k, c (t, y))`. -/
def prodCollar (K : Type*) {Y W : Type*} (c : EuclideanHalfSpace 1 × Y → W)
    (p : EuclideanHalfSpace 1 × (K × Y)) : K × W :=
  (p.2.1, c (p.1, p.2.2))

section ProdCollar

variable {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] {HK : Type*}
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} {K : Type*} [TopologicalSpace K]
  [ChartedSpace HK K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y]
  {c : EuclideanHalfSpace 1 × Y → W}

omit [TopologicalSpace W] in
/-- The collar of the product is the product of the identity of `K` with the collar, after the
rearrangement of the factors. -/
theorem prodCollar_eq_prodMap_comp (c : EuclideanHalfSpace 1 × Y → W) :
    prodCollar K c = Prod.map (id : K → K) c ∘
      prodLeftComm (𝓡∂ 1) (EuclideanHalfSpace 1) IK K J Y := by
  funext q
  rfl

/-- The collar of the product given by a local diffeomorphism is a local diffeomorphism. -/
theorem isLocalDiffeomorph_prodCollar (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (IK.prod J)) (IK.prod I) ∞ (prodCollar K c) := by
  rw [prodCollar_eq_prodMap_comp (IK := IK) (J := J),
    Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff]
  exact IsLocalDiffeomorph.prodMap (Diffeomorph.refl IK K ∞).isLocalDiffeomorph hc

omit [TopologicalSpace K] [ChartedSpace HK K] [TopologicalSpace W] [ChartedSpace H W]
  [TopologicalSpace Y] [ChartedSpace G Y] in
/-- The collar of the product given by an injective map is injective. -/
theorem injective_prodCollar (hc : Function.Injective c) :
    Function.Injective (prodCollar K c) := by
  rintro ⟨t, u, y⟩ ⟨t', u', y'⟩ h
  have h1 : u = u' := congrArg Prod.fst h
  have h2 : c (t, y) = c (t', y') := congrArg Prod.snd h
  have h3 := hc h2
  rw [Prod.mk.injEq] at h3
  rw [h1, h3.1, h3.2]

omit [TopologicalSpace K] [ChartedSpace HK K] [TopologicalSpace W] [ChartedSpace H W]
  [TopologicalSpace Y] [ChartedSpace G Y] in
/-- The collar of the product sends the points with half-line coordinate `0` onto the product
of `K` with the image of such points under the collar. -/
theorem image_prodCollar (c : EuclideanHalfSpace 1 × Y → W) :
    prodCollar K c '' {p | p.1.1 0 = 0} = (univ : Set K) ×ˢ (c '' {p | p.1.1 0 = 0}) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨mem_univ _, ⟨(p.1, p.2.2), hp, rfl⟩⟩
  · rintro ⟨-, ⟨p, hp, hpq⟩⟩
    exact ⟨(p.1, (q.1, p.2)), hp, Prod.ext rfl hpq⟩

variable [FiniteDimensional ℝ EK] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold IK 1 K] [IsManifold I 1 W] [IsManifold J 1 Y]

/-- If the collar `c` reverses the product orientation of `[0, ∞) × Y`, half-line first, and
`K` has odd dimension, then the collar of `K × W` preserves the product orientation of
`[0, ∞) × (K × Y)`, for the product orientation of `K × W`. -/
theorem preserves_prodCollar_of_odd (oK : Manifold.Orientation IK K)
    (oY : Manifold.Orientation J Y) (oW : Manifold.Orientation I W)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c)
    (hr : (BordismB.halfLine.prod oY).Reverses oW c) (hK : Odd (finrank ℝ EK)) :
    (BordismB.halfLine.prod (oK.prod oY)).Preserves (oK.prod oW) (prodCollar K c) := by
  have hodd : Odd (finrank ℝ (EuclideanSpace ℝ (Fin 1)) * finrank ℝ EK) := by
    rw [finrank_euclideanSpace_fin, one_mul]
    exact hK
  have h1 : (BordismB.halfLine.prod (oK.prod oY)).Preserves
      (-(oK.prod (BordismB.halfLine.prod oY)))
      (prodLeftComm (𝓡∂ 1) (EuclideanHalfSpace 1) IK K J Y) :=
    reverses_prodLeftComm_of_odd BordismB.halfLine oK oY hodd
  have h2 : (-(oK.prod (BordismB.halfLine.prod oY))).Preserves (oK.prod oW)
      (Prod.map (id : K → K) c) := by
    have h := Manifold.Orientation.Preserves.prodMap
      (Manifold.Orientation.preserves_diffeomorph_refl oK) hr
      ((Diffeomorph.refl IK K ∞).mdifferentiable (by simp))
      (hc.contMDiff.mdifferentiable (by simp))
    rw [Manifold.Orientation.prod_neg] at h
    exact Manifold.Orientation.neg_preserves_iff.2 h
  intro x
  rw [prodCollar_eq_prodMap_comp (IK := IK) (J := J)]
  exact Manifold.Orientation.PreservesAt.comp (h2 _) (h1 x)
    (((Diffeomorph.refl IK K ∞).isLocalDiffeomorph.prodMap hc).contMDiff.mdifferentiable
      (by simp) _)
    ((prodLeftComm (𝓡∂ 1) (EuclideanHalfSpace 1) IK K J Y).mdifferentiable (by simp) _)

/-- If the collar `c` reverses the product orientation of `[0, ∞) × Y`, half-line first, and
`K` has odd dimension, then the collar of `K × W` reverses the product orientation of
`[0, ∞) × (K × Y)`, for the opposite of the product orientation of `K × W`. -/
theorem reverses_prodCollar_of_odd (oK : Manifold.Orientation IK K)
    (oY : Manifold.Orientation J Y) (oW : Manifold.Orientation I W)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c)
    (hr : (BordismB.halfLine.prod oY).Reverses oW c) (hK : Odd (finrank ℝ EK)) :
    (BordismB.halfLine.prod (oK.prod oY)).Reverses (-(oK.prod oW)) (prodCollar K c) :=
  Manifold.Orientation.reverses_neg_iff.2 (preserves_prodCollar_of_odd oK oY oW hc hr hK)

end ProdCollar

end BordismB
