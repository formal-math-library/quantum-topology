/-
Seifert blocks as a filling of the planar base times the circle.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertPresentation.PlanarBase
import Canon.Other.Proofs.Manifold.DehnFilling

/-!
# Seifert blocks as a filling

The product of the compact pants and the circle is filled by the closed unit tubes of the blocks,
turned so that they run along the meridians: on the `i`-th boundary torus the meridian runs
`β i` times round the disc and `-α i` times along the circle.

## Main definitions

* `Manifold3.SeifertBlocks.pantsMap`: the product, as a map of the sphere times the circle.
* `Manifold3.SeifertBlocks.tubeMap`: the closed tubes.

## Main results

* `Manifold3.SeifertBlocks.isDehnFillingBy_pantsMap`.
-/

open Set Metric Topology Function
open Canon (IsDehnFillingBy Slope SolidTorus Torus torusCurve)
open scoped Manifold ComplexConjugate

noncomputable section

namespace Manifold3.SeifertBlocks

/-- The rim of the disc at an end runs against the boundary circle there. -/
theorem endDisc_castSucc_exp (i : Fin 3) (χ : ℝ) :
    endDisc i.castSucc (Circle.exp χ) = ((ring i 0 (-χ) : ℂ) : OnePoint ℂ) := by
  rw [Circle.coe_exp]
  fin_cases i
  · show endDisc 0 _ = _
    rw [endDisc_zero, Canon.RiemannSphere.inversion, OnePoint.elim_some,
      if_neg (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))]
    simp only [ring, Fin.zero_eta, Matrix.cons_val_zero, outerRadius_zero, mul_inv,
      ← Complex.exp_neg]
    push_cast
    congr 1
    ring_nf
  · show endDisc (Fin.succ 0) _ = _
    rw [endDisc_succ]
    simp only [innerCentre, ring, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      innerRadius_zero]
    push_cast
    congr 1
    ring_nf
  · show endDisc (Fin.succ 1) _ = _
    rw [endDisc_succ]
    simp only [innerCentre, ring, Fin.reduceFinMk, Matrix.cons_val, innerRadius_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast
    congr 1
    ring_nf

/-- The boundary circles of the discs at the ends lie in the compact pants. -/
theorem endDisc_mem_planarPart (i : Fin 3) (u : Circle) :
    endDisc i.castSucc u ∈ planarPart := by
  obtain ⟨χ, rfl⟩ := Circle.exp_surjective u
  exact ⟨_, ((coe_boundaryCircle_exp i (-χ)) ▸ (boundaryCircle 1 i (Circle.exp (-χ))).2),
    (endDisc_castSucc_exp i χ).symm⟩

/-- The compact pants are compact. -/
theorem isCompact_planarPart : IsCompact planarPart := by
  refine IsCompact.image ?_ OnePoint.continuous_coe
  exact ((isCompact_closedBall (0 : ℂ) 2).diff isOpen_ball).diff
    (isOpen_iUnion fun _ => isOpen_ball)

/-- The numbers of the meridian of the `i`-th block are coprime. -/
theorem isCoprime_neg {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ} (B : SeifertBlocks o α β a b)
    (i : Fin 3) : IsCoprime (β i) (-α i) :=
  (B.isCoprime i).symm.neg_right

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b)

/-- The product of the pants and the circle, as a map of the sphere times the circle. -/
def pantsMap (x : OnePoint ℂ × Circle) : M :=
  B.pants (Complex.arg (x.2 : ℂ), x.1.elim 0 id)

/-- The closed tubes about the cores, running against the first coordinates of the blocks. -/
def tubeMap (i : Fin 3) (p : SolidTorus) : M :=
  B.torus i (-Complex.arg (p.1 : ℂ), conj (p.2 : ℂ))

/-- The product at an exponential. -/
theorem pantsMap_exp {z : ℂ} (hz : z ∈ domain) (φ : ℝ) :
    B.pantsMap ((z : OnePoint ℂ), Circle.exp φ) = B.pants (φ, z) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp φ))
  exact (B.pants_eq_iff _ _ _ _ hz hz).2 ⟨rfl, k, by linarith⟩

/-- The tubes at an exponential. -/
theorem tubeMap_exp (i : Fin 3) (σ : ℝ) (w : Canon.ClosedDisc) :
    B.tubeMap i (Circle.exp σ, w) = B.torus i (-σ, conj (w : ℂ)) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp σ))
  exact (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, rfl, -k, by rw [Int.cast_neg]; linarith⟩

/-- The boundary of a tube in the coordinates of the product. -/
theorem tubeMap_boundaryMap (i : Fin 3) (σ ω : ℝ) :
    B.tubeMap i (SolidTorus.boundaryMap (Circle.exp σ, Circle.exp ω)) =
      B.pantsMap (endDisc i.castSucc (Circle.exp ((β i : ℝ) * ω + (b i : ℝ) * σ)),
        Circle.exp (-(α i : ℝ) * ω - (a i : ℝ) * σ)) := by
  rw [SolidTorus.boundaryMap, tubeMap_exp, endDisc_castSucc_exp i,
    pantsMap_exp _ (ring_mem_domain _ _ _)]
  have h := B.torus_exp i (-σ) 0 (-ω)
  simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_neg] at h
  rw [Circle.coe_exp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    ← neg_mul, h]
  congr 2 <;> ring_nf

/-- The boundary of a tube in the coordinates of the product, with powers. -/
theorem tubeMap_boundaryMap_eq (i : Fin 3) (t : Torus) :
    B.tubeMap i (SolidTorus.boundaryMap t) =
      B.pantsMap (endDisc i.castSucc (t.2 ^ β i * t.1 ^ b i : Circle),
        t.2 ^ (-α i) * t.1 ^ (-a i)) := by
  obtain ⟨s, w⟩ := t
  obtain ⟨σ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨ω, rfl⟩ := Circle.exp_surjective w
  rw [B.tubeMap_boundaryMap]
  simp only [← Circle.exp_zsmul, ← Circle.exp_add, zsmul_eq_mul, Int.cast_neg]
  congr 3
  ring

/-- Two points of the product are equal only if they are equal in the sphere times the circle. -/
theorem injOn_pantsMap : InjOn B.pantsMap (planarPart ×ˢ univ) := by
  rintro ⟨_, v⟩ ⟨⟨z, hz, rfl⟩, -⟩ ⟨_, v'⟩ ⟨⟨z', hz', rfl⟩, -⟩ h
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
  obtain ⟨φ', rfl⟩ := Circle.exp_surjective v'
  rw [B.pantsMap_exp (holedAnnulus_subset_domain hz),
    B.pantsMap_exp (holedAnnulus_subset_domain hz')] at h
  obtain ⟨rfl, k, hk⟩ := (B.pants_eq_iff _ _ _ _ (holedAnnulus_subset_domain hz)
    (holedAnnulus_subset_domain hz')).1 h
  exact Prod.ext rfl (Circle.exp_eq_exp.2 ⟨k, by linarith⟩)

/-- The product is continuous over the compact pants. -/
theorem continuousOn_pantsMap : ContinuousOn B.pantsMap (planarPart ×ˢ univ) := by
  rw [planarPart, ← image_id (univ : Set Circle), ← prodMap_image_prod]
  refine (OnePoint.isOpenEmbedding_coe.prodMap
    IsOpenEmbedding.id).isInducing.continuousOn_image_iff.2 ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous fun x : holedAnnulus 1 × Circle =>
      B.pantsMap (((x.1 : ℂ) : OnePoint ℂ), x.2) :=
    continuous_descend (g := fun x : ℝ × holedAnnulus 1 => B.pants (x.1, x.2))
      (continuous_iff_continuousAt.2 fun x => (B.continuousAt_pants
        (holedAnnulus_subset_domain x.2.2)).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt)
      fun t x => B.pantsMap_exp (holedAnnulus_subset_domain x.2) t
  exact hc.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk fun x => x.2.1).prodMk
    (continuous_snd.comp continuous_subtype_val))

/-- The closed tubes are closed embeddings. -/
theorem isClosedEmbedding_tubeMap [T2Space M] (i : Fin 3) : IsClosedEmbedding (B.tubeMap i) := by
  have hc : Continuous fun x : Canon.ClosedDisc × Circle => B.tubeMap i (x.2, x.1) :=
    continuous_descend (g := fun x : ℝ × Canon.ClosedDisc => B.torus i (-x.1, conj (x.2 : ℂ)))
      ((B.contMDiff_torus i).continuous.comp (continuous_fst.neg.prodMk
        (Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_snd))))
      fun t x => B.tubeMap_exp i t x
  refine Continuous.isClosedEmbedding (hc.comp continuous_swap) ?_
  rintro ⟨s, w⟩ ⟨s', w'⟩ h
  obtain ⟨-, h2, k, hk⟩ := (B.torus_eq_iff _ _ _ _ _ _).1 h
  refine Prod.ext ?_ (Subtype.ext ((starRingEnd ℂ).injective h2))
  rw [← Circle.exp_arg s, ← Circle.exp_arg s']
  exact Circle.exp_eq_exp.2 ⟨-k, by rw [Int.cast_neg]; linarith⟩

/-- Every point over a rim comes from the boundary of the tube there. -/
theorem exists_tubeMap_eq (i : Fin 3) (t : Torus) :
    ∃ s : Torus, B.tubeMap i (SolidTorus.boundaryMap s) =
      B.pantsMap (endDisc i.castSucc t.2, t.1) := by
  obtain ⟨φ, hφ⟩ := Circle.exp_surjective t.1
  obtain ⟨χ, hχ⟩ := Circle.exp_surjective t.2
  have hdet : (α i : ℝ) * b i - β i * a i = 1 := by exact_mod_cast B.det i
  refine ⟨(Circle.exp (α i * χ + β i * φ), Circle.exp (-(a i : ℝ) * χ - b i * φ)), ?_⟩
  rw [B.tubeMap_boundaryMap, ← hφ, ← hχ]
  rw [show (β i : ℝ) * (-(a i : ℝ) * χ - b i * φ) + b i * (α i * χ + β i * φ) = χ by
      linear_combination χ * hdet,
    show -(α i : ℝ) * (-(a i : ℝ) * χ - b i * φ) - a i * (α i * χ + β i * φ) = φ by
      linear_combination φ * hdet]

/-- A point of a tube in the product lies on the boundary of the tube. -/
theorem exists_boundary_of_eq {i : Fin 3} {p : SolidTorus} {x : OnePoint ℂ × Circle}
    (hx : x ∈ planarPart ×ˢ (univ : Set Circle)) (h : B.pantsMap x = B.tubeMap i p) :
    ∃ t : Torus, p = SolidTorus.boundaryMap t := by
  obtain ⟨⟨z, hz, hzx⟩, -⟩ := hx
  obtain ⟨s, ⟨w, hw⟩⟩ := p
  obtain ⟨φ, hφ⟩ := Circle.exp_surjective x.2
  obtain ⟨σ, rfl⟩ := Circle.exp_surjective s
  rw [show x = ((z : OnePoint ℂ), Circle.exp φ) from Prod.ext hzx.symm hφ.symm,
    B.pantsMap_exp (holedAnnulus_subset_domain hz), B.tubeMap_exp] at h
  have hw0 : conj w ≠ 0 := fun h0 => by
    rw [show conj ((⟨w, hw⟩ : Canon.ClosedDisc) : ℂ) = 0 from h0] at h
    exact B.torus_zero_ne _ _ _ z (holedAnnulus_subset_domain hz) h.symm
  obtain ⟨u, θ, hu⟩ := SurgeryData.exists_exp_eq hw0
  simp only [← hu, B.torus_exp] at h
  obtain ⟨h1, -⟩ :=
    (B.pants_eq_iff _ _ _ _ (holedAnnulus_subset_domain hz) (ring_mem_domain _ _ _)).1 h
  have hu0 : 0 ≤ u := nonneg_of_ring_mem (h1 ▸ hz)
  have hn : Real.exp u = ‖w‖ := by
    rw [← Complex.norm_conj w, ← hu, Complex.norm_exp]
    simp
  have hw1 : ‖w‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hw)
    (hn ▸ Real.one_le_exp hu0)
  exact ⟨(Circle.exp σ, ⟨w, mem_sphere_zero_iff_norm.2 hw1⟩), rfl⟩

/-- **The filling.** The compact pants times the circle are filled by the closed tubes. -/
theorem isDehnFillingBy_pantsMap [T2Space M] :
    IsDehnFillingBy
      (fun i (t : Torus) => (⟨B.pantsMap (endDisc i.castSucc t.2, t.1),
          mem_image_of_mem B.pantsMap
            (show (endDisc i.castSucc t.2, t.1) ∈ planarPart ×ˢ (univ : Set Circle) from
              ⟨endDisc_mem_planarPart i t.2, mem_univ _⟩)⟩ :
        B.pantsMap '' (planarPart ×ˢ (univ : Set Circle))))
      (fun i => Slope.ofCoprime (β i) (-α i) (B.isCoprime_neg i)) Subtype.val B.tubeMap := by
  have hgc := B.continuousOn_pantsMap
  have hcl : IsClosed (B.pantsMap '' (planarPart ×ˢ univ)) :=
    ((isCompact_planarPart.prod isCompact_univ).image_of_continuousOn hgc).isClosed
  have hinj : ∀ i : Fin 3, Injective fun t : Torus => B.pantsMap (endDisc i.castSucc t.2, t.1) :=
    fun i t t' e => by
      have he := B.injOn_pantsMap ⟨endDisc_mem_planarPart i t.2, mem_univ _⟩
        ⟨endDisc_mem_planarPart i t'.2, mem_univ _⟩ e
      simp only [Prod.mk.injEq] at he
      exact Prod.ext he.2 (Circle.ext (injective_endDisc _ he.1))
  have hmer : ∀ i (u : Circle), B.tubeMap i (SolidTorus.boundaryMap (1, u)) =
      B.pantsMap (endDisc i.castSucc (u ^ β i : Circle), u ^ (-α i)) := fun i u => by
    simp [B.tubeMap_boundaryMap_eq]
  refine
    { isEmbedding := fun i => (Continuous.isClosedEmbedding ?_ fun t t' e =>
        hinj i (congrArg Subtype.val e)).isEmbedding
      isClosedEmbedding := hcl.isClosedEmbedding_subtypeVal
      isClosedEmbedding_solidTorus := B.isClosedEmbedding_tubeMap
      disjoint := fun i k hik => disjoint_left.2 ?_
      union_eq_univ := ?_
      inter_eq := fun i => ?_
      image_torus := fun i => ?_
      meridian_slope := fun i => ?_ }
  · have hb : Continuous fun t : Torus => (endDisc i.castSucc t.2, t.1) :=
      ((continuous_endDisc _).comp (continuous_subtype_val.comp continuous_snd)).prodMk
        continuous_fst
    exact (hgc.comp_continuous hb
      fun t => ⟨endDisc_mem_planarPart i t.2, mem_univ _⟩).subtype_mk _
  · rintro _ ⟨p, rfl⟩ ⟨p', hp'⟩
    exact hik ((B.torus_eq_iff _ _ _ _ _ _).1 hp'.symm).1
  · refine eq_univ_of_forall fun x => ?_
    rw [Subtype.range_coe]
    rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
    · by_cases h : z ∈ holedAnnulus 1
      · exact .inl ⟨((z : OnePoint ℂ), Circle.exp φ), ⟨⟨z, h, rfl⟩, mem_univ _⟩,
          B.pantsMap_exp hz φ⟩
      · obtain ⟨i, u, χ, hu, rfl⟩ := exists_ring_eq hz h
        have hdet : (α i : ℝ) * b i - β i * a i = 1 := by exact_mod_cast B.det i
        refine .inr (mem_iUnion.2 ⟨i, (Circle.exp (-(α i * χ - β i * φ)), ⟨conj (Complex.exp
          ((u : ℂ) + ((b i * φ - a i * χ : ℝ) : ℂ) * Complex.I)),
          mem_closedBall_zero_iff.2 ?_⟩), ?_⟩)
        · simpa [Complex.norm_exp] using hu.le
        · rw [B.tubeMap_exp, neg_neg, Complex.conj_conj, B.torus_exp]
          congr 2
          · linear_combination φ * hdet
          · congr 1
            linear_combination χ * hdet
    · refine .inr (mem_iUnion.2 ⟨i, SolidTorus.core (Circle.exp (-t)), ?_⟩)
      rw [SolidTorus.core, B.tubeMap_exp]
      simp
  · rw [Subtype.range_coe]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨y, hy, e⟩, p, rfl⟩
      obtain ⟨t, ht⟩ := B.exists_boundary_of_eq hy e
      exact ⟨p, ⟨t, ht.symm⟩, rfl⟩
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨⟨_, ⟨endDisc_mem_planarPart i _, mem_univ _⟩, (B.tubeMap_boundaryMap_eq i t).symm⟩,
        _, rfl⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      obtain ⟨s, hs⟩ := B.exists_tubeMap_eq i t
      exact ⟨_, ⟨s, rfl⟩, hs⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨_, ⟨(t.2 ^ (-α i) * t.1 ^ (-a i), t.2 ^ β i * t.1 ^ b i), rfl⟩,
        (B.tubeMap_boundaryMap_eq i t).symm⟩
  · refine Canon.Slope.ofCoprime_isRepresentedBy _ ?_
    ext t
    simp only [mem_preimage, mem_image, comp_apply, mem_range]
    constructor
    · rintro ⟨s, hs, e⟩
      simp only [SolidTorus.meridian, mem_ofPred_eq] at hs
      obtain ⟨s₁, s₂⟩ := s
      obtain rfl : s₁ = 1 := hs
      rw [hmer] at e
      exact ⟨s₂, hinj i (a₁ := torusCurve (β i) (-α i) s₂) e⟩
    · rintro ⟨u, rfl⟩
      exact ⟨(1, u), rfl, hmer i u⟩

end Manifold3.SeifertBlocks
