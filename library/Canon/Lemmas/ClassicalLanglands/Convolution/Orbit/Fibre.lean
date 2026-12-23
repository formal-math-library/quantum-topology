/-
The dimension of the fibres of the convolution map over two orbits.
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Cosets
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Translation
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Shear

/-!
# The dimension of a convolution fibre

The fibre of the convolution map over a point of `Gr^l`, inside the part of the twisted product
over two orbits, embeds by the first projection into the affine Grassmannian.  After a translation
by an arc its image lies in the semi-infinite orbits allowed by the second orbit, so its dimension
is bounded by that of any closed set containing these.

## Main results

* `AlgebraicGeometry.isInducing_twistedFst`: the first projection on a fibre.
* `HopfAlgebra.BorelTorus.topologicalKrullDim_fibre_le`: the dimension bound.
* `HopfAlgebra.BorelTorus.eq_of_convolutionMul_eq`: fibres with one point.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Topology

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] [IsDomain k] {H : Type u} [CommRing H] [HopfAlgebra k H]

attribute [local instance] zariskiTopologyPoints

/-- The first projection is continuous on points. -/
theorem continuous_twistedFst : Continuous ((twistedFst k H).app (CommAlgCat.of k k)) :=
  continuous_zariskiTopologyPoints (fun R => (twistedFst k H).app R)
    fun φ x => NatTrans.naturality_apply (twistedFst k H) φ x

/-- On a set of points with a given product the first projection is inducing. -/
theorem isInducing_twistedFst (y : (loopQuotient k H).obj (CommAlgCat.of k k))
    {s : Set ((twistedSquare k H).obj (CommAlgCat.of k k))}
    (hs : ∀ p ∈ s, (convolutionMul k H).app (CommAlgCat.of k k) p = y) :
    IsInducing fun p : s => (twistedFst k H).app (CommAlgCat.of k k) p.1 := by
  let η : ∀ R : CommAlgCat.{u} k, (loopQuotient k H).obj R → (twistedSquare k H).obj R := fun R x =>
    (twistedShear k H).inv.app R (x, (loopQuotient k H).map (constantHom k R) y)
  have hη : Continuous (η (CommAlgCat.of k k)) := by
    refine continuous_zariskiTopologyPoints η fun {R S} φ x => ?_
    have hc : constantHom k S = constantHom k R ≫ φ := CommAlgCat.hom_ext (Subsingleton.elim _ _)
    show (twistedShear k H).inv.app S _ = (twistedSquare k H).map φ _
    rw [hc, Functor.map_comp_apply]
    exact NatTrans.naturality_apply (twistedShear k H).inv φ
      ((x, (loopQuotient k H).map (constantHom k R) y) :
        (FunctorToTypes.prod (loopQuotient k H) (loopQuotient k H)).obj R)
  refine IsInducing.of_comp (continuous_twistedFst.comp continuous_subtype_val) hη ?_
  convert (IsInducing.subtypeVal : IsInducing (Subtype.val : s → _)) using 1
  funext p
  show (twistedShear k H).inv.app _ _ = p.1
  rw [show constantHom k (CommAlgCat.of k k) = 𝟙 (CommAlgCat.of k k) from
    CommAlgCat.hom_ext (Subsingleton.elim _ _), Functor.map_id_apply, ← hs p.1 p.2]
  exact Iso.hom_inv_id_app_apply (twistedShear k H) _ p.1

end AlgebraicGeometry

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

attribute [local instance] zariskiTopologyPoints

open ConvolutionStrata in
/-- Let `y` and `t^σ` lie in `Gr^l`, let every semi-infinite orbit `S_η` that meets `Gr^μ₂` have
`-m ≤ h η`, and let `C` be a closed set that contains the part of `Gr^μ₁` in the `S_ν` with
`h ν ≤ h σ + m`.  Then the fibre over `y` of the convolution map on the part over `Gr^μ₁` and
`Gr^μ₂` has at most the dimension of `C`. -/
theorem topologicalKrullDim_fibre_le (h : (X →+ ℤ) →+ ℤ) {m : ℤ} {μ₁ μ₂ l σ : X →+ ℤ}
    (hex : ∀ x : (loopQuotient k H).obj (CommAlgCat.of k k), ∃ ν, x ∈ P.semiInfiniteOrbit ν)
    (hlow : ∀ η, (P.arcOrbit μ₂ ∩ P.semiInfiniteOrbit η).Nonempty → -m ≤ h η)
    (hσ : P.grassmannianPoint σ ∈ P.arcOrbit l)
    {y : (loopQuotient k H).obj (CommAlgCat.of k k)} (hy : y ∈ P.arcOrbit l)
    {C : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hC : ∀ ν, h ν ≤ h σ + m → P.arcOrbit μ₁ ∩ P.semiInfiniteOrbit ν ⊆ C) :
    topologicalKrullDim {p : (twistedSquare k H).obj (CommAlgCat.of k k) |
        p ∈ twistedLocus k H (P.arcOrbit μ₁) (P.arcOrbit μ₂) ∧
          (convolutionMul k H).app (CommAlgCat.of k k) p = y} ≤
      topologicalKrullDim C := by
  obtain ⟨τ, hτ⟩ := P.exists_translationHom
  obtain ⟨N, hN⟩ := P.exists_radicalLoops
  obtain ⟨b, hb, rfl⟩ := P.exists_arc_loopPoint hσ hy
  obtain ⟨f, hf, hf'⟩ := exists_homeomorph_loopQuotient_translation k H b⁻¹
  set F := {p : (twistedSquare k H).obj (CommAlgCat.of k k) |
    p ∈ twistedLocus k H (P.arcOrbit μ₁) (P.arcOrbit μ₂) ∧
      (convolutionMul k H).app (CommAlgCat.of k k) p =
        loopQuotientPoint k H (CommAlgCat.of k k) (b * P.loopPoint σ)}
  have hmem : ∀ p : F, f ((twistedFst k H).app (CommAlgCat.of k k) p.1) ∈ C := fun p => by
    obtain ⟨g, hg, hfib⟩ := P.exists_of_mem_twistedLocus hτ p.2.1 p.2.2
    rw [hg, hf']
    rw [← hτ σ, ← smul_mem_fibre_iff (inv_mem hb), inv_mul_cancel_left,
      MulAction.Quotient.smul_coe, smul_eq_mul] at hfib
    obtain ⟨ν, hν⟩ := exists_mem_stratum P hτ hN hex (↑(b⁻¹ * g) : LoopGroup k H k ⧸ _)
    refine hC ν ?_ ⟨(P.mem_arcOrbit_iff hτ).2 hfib.1, (P.mem_semiInfiniteOrbit_iff hτ hN).2 hν⟩
    exact le_of_mem_fibre (fun ν n hn => P.translation_conj_mem hτ hN ν hn) h
      (fun η hη => hlow η ((P.nonempty_inter_iff hτ hN).2 hη)) hfib hν
  exact ((hf.isInducing.comp (isInducing_twistedFst _ fun p hp => hp.2)).codRestrict
    hmem).topologicalKrullDim_le

open ConvolutionStrata in
/-- If every semi-infinite orbit that meets `Gr^μᵢ` is above `S_σᵢ` for a cone `C` without lines
and `S_σ₁` meets `Gr^μ₁` in one point, then only one point over `Gr^μ₁` and `Gr^μ₂` maps to a given
point of the orbit of `t^(σ₁+σ₂)`. -/
theorem eq_of_convolutionMul_eq (C : AddSubmonoid (X →+ ℤ)) (hC₀ : ∀ c ∈ C, -c ∈ C → c = 0)
    {μ₁ μ₂ l σ₁ σ₂ : X →+ ℤ}
    (hex : ∀ x : (loopQuotient k H).obj (CommAlgCat.of k k), ∃ ν, x ∈ P.semiInfiniteOrbit ν)
    (hlow₁ : ∀ η, (P.arcOrbit μ₁ ∩ P.semiInfiniteOrbit η).Nonempty → η - σ₁ ∈ C)
    (hlow₂ : ∀ η, (P.arcOrbit μ₂ ∩ P.semiInfiniteOrbit η).Nonempty → η - σ₂ ∈ C)
    (hone : (P.arcOrbit μ₁ ∩ P.semiInfiniteOrbit σ₁).Subsingleton)
    (hσ : P.grassmannianPoint (σ₁ + σ₂) ∈ P.arcOrbit l)
    {p q : (twistedSquare k H).obj (CommAlgCat.of k k)}
    (hp : p ∈ twistedLocus k H (P.arcOrbit μ₁) (P.arcOrbit μ₂))
    (hq : q ∈ twistedLocus k H (P.arcOrbit μ₁) (P.arcOrbit μ₂))
    (hy : (convolutionMul k H).app (CommAlgCat.of k k) p ∈ P.arcOrbit l)
    (hpq : (convolutionMul k H).app (CommAlgCat.of k k) p =
      (convolutionMul k H).app (CommAlgCat.of k k) q) : p = q := by
  obtain ⟨τ, hτ⟩ := P.exists_translationHom
  obtain ⟨N, hN⟩ := P.exists_radicalLoops
  obtain ⟨b, hb, e⟩ := P.exists_arc_loopPoint hσ hy
  obtain ⟨g, hg, hfib⟩ := P.exists_of_mem_twistedLocus hτ hp e
  obtain ⟨g', hg', hfib'⟩ := P.exists_of_mem_twistedLocus hτ hq (hpq ▸ e)
  rw [← hτ, ← smul_mem_fibre_iff (inv_mem hb), inv_mul_cancel_left] at hfib hfib'
  have key := eq_of_mem_fibre_of_eq (fun ν n hn => P.translation_conj_mem hτ hN ν hn) C hC₀
    (P.exists_mem_stratum hτ hN hex) (fun η hη => hlow₁ η ((P.nonempty_inter_iff hτ hN).2 hη))
    (fun η hη => hlow₂ η ((P.nonempty_inter_iff hτ hN).2 hη)) ?_ hfib hfib'
  · have key' : (g : LoopGroup k H k ⧸ (ArcGroup.toLoopGroup k H k).range) = ↑g' :=
      smul_left_cancel _ key
    refine twistedSquare_ext ?_ hpq
    rw [hg, hg']
    exact loopQuotientPoint_ground_eq_iff.2 (QuotientGroup.eq.1 key')
  · intro c hc c' hc'
    induction c using QuotientGroup.induction_on with
    | H x =>
      induction c' using QuotientGroup.induction_on with
      | H x' =>
        exact QuotientGroup.eq.2 (loopQuotientPoint_ground_eq_iff.1 (hone
          ⟨(P.mem_arcOrbit_iff hτ).2 hc.1, (P.mem_semiInfiniteOrbit_iff hτ hN).2 hc.2⟩
          ⟨(P.mem_arcOrbit_iff hτ).2 hc'.1, (P.mem_semiInfiniteOrbit_iff hτ hN).2 hc'.2⟩))

open ConvolutionStrata in
/-- The product of points of two orbits lies in orbits bounded by the two: if every semi-infinite
orbit that meets `Gr^μᵢ` is above `S_σᵢ`, then `σ - (σ₁ + σ₂)` lies in the cone for every `t^σ`
in the orbit of the product. -/
theorem sub_mem_of_convolutionMul_mem (C : AddSubmonoid (X →+ ℤ)) {μ₁ μ₂ l σ₁ σ₂ σ : X →+ ℤ}
    (hex : ∀ x : (loopQuotient k H).obj (CommAlgCat.of k k), ∃ ν, x ∈ P.semiInfiniteOrbit ν)
    (hlow₁ : ∀ η, (P.arcOrbit μ₁ ∩ P.semiInfiniteOrbit η).Nonempty → η - σ₁ ∈ C)
    (hlow₂ : ∀ η, (P.arcOrbit μ₂ ∩ P.semiInfiniteOrbit η).Nonempty → η - σ₂ ∈ C)
    (hσ : P.grassmannianPoint σ ∈ P.arcOrbit l)
    {p : (twistedSquare k H).obj (CommAlgCat.of k k)}
    (hp : p ∈ twistedLocus k H (P.arcOrbit μ₁) (P.arcOrbit μ₂))
    (hy : (convolutionMul k H).app (CommAlgCat.of k k) p ∈ P.arcOrbit l) :
    σ - (σ₁ + σ₂) ∈ C := by
  obtain ⟨τ, hτ⟩ := P.exists_translationHom
  obtain ⟨N, hN⟩ := P.exists_radicalLoops
  obtain ⟨b, hb, e⟩ := P.exists_arc_loopPoint hσ hy
  obtain ⟨g, hg, hfib⟩ := P.exists_of_mem_twistedLocus hτ hp e
  rw [← hτ, ← smul_mem_fibre_iff (inv_mem hb), inv_mul_cancel_left] at hfib
  exact sub_mem_of_mem_fibre (fun ν n hn => P.translation_conj_mem hτ hN ν hn) C
    (P.exists_mem_stratum hτ hN hex) (fun η hη => hlow₁ η ((P.nonempty_inter_iff hτ hN).2 hη))
    (fun η hη => hlow₂ η ((P.nonempty_inter_iff hτ hN).2 hη)) hfib

end HopfAlgebra.BorelTorus
