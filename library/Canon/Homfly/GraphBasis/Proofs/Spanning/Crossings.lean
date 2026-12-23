/-
A level of an embedded column that a shown figure crosses in straight lines over a row.
-/
import Canon.DGGPR.Proofs.Local.BentColumn
import Canon.Homfly.GraphBasis.Proofs.Spanning.CrossingGerms
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.RibbonDiagram.RowComparison
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Straight crossings of a column

A shown figure that meets an embedded column only in ribbons over the open square has a height of
the column which all of its strands cross transversally.  A diffeomorphism supported in the open
column makes the figure, in a short column about this height, the straight lines over a row.

## Main results

* `SkeinStructure.GraphBasis.exists_conjugate_supported`: a supported diffeomorphism read in an
  embedded open set.
* `SkeinStructure.GraphBasis.exists_straight_crossings`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set Filter Function
  MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {U : Set (ℝ × ℝ × ℝ)} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The coordinates of an embedded open set of space. -/
theorem exists_coordinates (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U) (hinj : InjOn Φ U)
    (hdet : ∀ p ∈ U, 0 < det3 (fderiv ℝ Φ p (1, 0, 0)) (fderiv ℝ Φ p (0, 1, 0))
      (fderiv ℝ Φ p (0, 0, 1))) :
    ∃ κ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsOpen (Φ '' U) ∧ ContDiffOn ℝ ∞ κ (Φ '' U) ∧
      (∀ p ∈ U, κ (Φ p) = p) ∧ ∀ p ∈ U, (∀ v, fderiv ℝ κ (Φ p) (fderiv ℝ Φ p v) = v) ∧
        ∀ v, fderiv ℝ Φ p (fderiv ℝ κ (Φ p) v) = v := by
  have hbij : ∀ p ∈ U, Bijective (fderiv ℝ Φ p) := fun p hp =>
    have h := injective_of_det3_pos _ (hdet p hp)
    ⟨h, LinearMap.injective_iff_surjective.1
      (show Injective (fderiv ℝ Φ p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) from h)⟩
  obtain ⟨hT, hκ⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hU hΦ hinj hbij
  have hleft : ∀ p ∈ U, invFunOn Φ U (Φ p) = p := fun p hp => hinj.leftInvOn_invFunOn hp
  refine ⟨_, hT, hκ, hleft, fun p hp => ?_⟩
  have hl : ∀ v, fderiv ℝ (invFunOn Φ U) (Φ p) (fderiv ℝ Φ p v) = v := fun v => by
    have h1 := ((hκ.contDiffAt (hT.mem_nhds (mem_image_of_mem Φ hp))).differentiableAt
      (by simp)).hasFDerivAt.comp p
        (((hΦ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt)
    have h2 : HasFDerivAt (invFunOn Φ U ∘ Φ) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p :=
      (hasFDerivAt_id p).congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hp) hleft)
    exact congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L v) (h1.unique h2)
  refine ⟨hl, fun v => ?_⟩
  obtain ⟨w, rfl⟩ := (hbij p hp).2 v
  rw [hl]

/-- **A supported diffeomorphism read in an embedded open set.** -/
theorem exists_conjugate_supported (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U) (hinj : InjOn Φ U)
    (hdet : ∀ p ∈ U, 0 < det3 (fderiv ℝ Φ p (1, 0, 0)) (fderiv ℝ Φ p (0, 1, 0))
      (fderiv ℝ Φ p (0, 0, 1))) {g : SpaceDiffeo} (hg : IsSupportedIn g U) :
    ∃ φ : SpaceDiffeo, IsSupportedIn φ (Φ '' U) ∧ ∀ p ∈ U, φ (Φ p) = Φ (g p) := by
  classical
  obtain ⟨κ, hT, hκ, hκΦ, hκd⟩ := exists_coordinates hU hΦ hinj hdet
  obtain ⟨K, hK, hKU, hfix⟩ := hg.2
  set f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => if x ∈ Φ '' U then Φ (g (κ x)) else x with hf
  have hin : ∀ p ∈ U, f (Φ p) = Φ (g p) := fun p hp => by
    simp only [hf, if_pos (mem_image_of_mem Φ hp), hκΦ p hp]
  have hKc : IsCompact (Φ '' K) := hK.image_of_continuousOn (hΦ.continuousOn.mono hKU)
  have hffix : ∀ x ∉ Φ '' K, f x = x := fun x hx => by
    by_cases h : x ∈ Φ '' U
    · obtain ⟨p, hp, rfl⟩ := h
      rw [hin p hp, hfix p fun hh => hx (mem_image_of_mem Φ hh)]
    · simp only [hf, if_neg h]
  have hfinj : Function.Injective f := fun x y h => by
    by_cases hx : x ∈ Φ '' U <;> by_cases hy : y ∈ Φ '' U
    · obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨q, hq, rfl⟩ := hy
      rw [hin p hp, hin q hq] at h
      rw [g.injective (hinj (hg.apply_mem_iff.2 hp) (hg.apply_mem_iff.2 hq) h)]
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [hin p hp, hffix y fun hh => hy (image_mono hKU hh)] at h
      exact absurd (h ▸ mem_image_of_mem Φ (hg.apply_mem_iff.2 hp)) hy
    · obtain ⟨q, hq, rfl⟩ := hy
      rw [hin q hq, hffix x fun hh => hx (image_mono hKU hh)] at h
      exact absurd (h.symm ▸ mem_image_of_mem Φ (hg.apply_mem_iff.2 hq)) hx
    · rwa [hffix x fun hh => hx (image_mono hKU hh), hffix y fun hh => hy (image_mono hKU hh)] at h
  have hgd : Differentiable ℝ g := g.contMDiff.contDiff.differentiable (by simp)
  have hid : ∀ x ∉ Φ '' U, f =ᶠ[𝓝 x] id := fun x hx => eventually_of_mem
    (hKc.isClosed.isOpen_compl.mem_nhds fun h => hx (image_mono hKU h)) hffix
  have hfs : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ Φ '' U
    · obtain ⟨p, hp, rfl⟩ := hx
      refine ContDiffAt.congr_of_eventuallyEq ?_ (eventually_of_mem
        (hT.mem_nhds (mem_image_of_mem Φ hp)) fun y hy => if_pos hy)
      refine (hΦ.contDiffAt (hU.mem_nhds ?_)).comp (Φ p)
        (g.contMDiff.contDiff.contDiffAt.comp (Φ p) (hκ.contDiffAt (hT.mem_nhds
          (mem_image_of_mem Φ hp))))
      show g (κ (Φ p)) ∈ U
      rw [hκΦ p hp]
      exact hg.apply_mem_iff.2 hp
    · exact contDiffAt_id.congr_of_eventuallyEq (hid x hx)
  have hfd : ∀ x, 0 < det3 (fderiv ℝ f x (1, 0, 0)) (fderiv ℝ f x (0, 1, 0))
      (fderiv ℝ f x (0, 0, 1)) := fun x => by
    by_cases hx : x ∈ Φ '' U
    · obtain ⟨p, hp, rfl⟩ := hx
      have hgp := hg.apply_mem_iff.2 hp
      have h1 := ((hκ.contDiffAt (hT.mem_nhds (mem_image_of_mem Φ hp))).differentiableAt
        (by simp)).hasFDerivAt
      have h2 := (hgd p).hasFDerivAt
      have h3 := ((hΦ.contDiffAt (hU.mem_nhds hgp)).differentiableAt (by simp)).hasFDerivAt
      rw [← hκΦ p hp] at h2 h3
      have h4 := (h3.comp (Φ p) (h2.comp (Φ p) h1)).congr_of_eventuallyEq
        (f₁ := f) (eventually_of_mem (hT.mem_nhds (mem_image_of_mem Φ hp)) fun y hy => if_pos hy)
      rw [h4.fderiv]
      simp only [hκΦ p hp, ContinuousLinearMap.coe_comp, Function.comp_apply]
      rw [det3_map (fderiv ℝ Φ (g p)), det3_map (fderiv ℝ g p)]
      refine mul_pos (hdet _ hgp) (mul_pos (hg.1 p) ?_)
      have e := det3_map (fderiv ℝ Φ p) (fderiv ℝ κ (Φ p) (1, 0, 0))
        (fderiv ℝ κ (Φ p) (0, 1, 0)) (fderiv ℝ κ (Φ p) (0, 0, 1))
      simp only [(hκd p hp).2] at e
      rw [show det3 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) (0, 1, 0) (0, 0, 1) = 1 by norm_num [det3]] at e
      exact pos_of_mul_pos_right (e ▸ one_pos) (hdet p hp).le
    · rw [(hid x hx).fderiv_eq, fderiv_id]
      norm_num [det3]
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_det3_pos hfs hfinj hfd hKc hffix
  exact ⟨φ, ⟨fun x => hφ ▸ hfd x, Φ '' K, hKc, image_mono hKU, fun x hx => hφ ▸ hffix x hx⟩,
    fun p hp => by rw [hφ, hin p hp]⟩

/-- A common regular value of finitely many functions of a real variable, outside a finite set. -/
theorem exists_regular_level {ι : Type*} [Finite ι] {I : ι → Set ℝ} (hI : ∀ i, IsOpen (I i))
    {f : ι → ℝ → ℝ} (hf : ∀ i, DifferentiableOn ℝ (f i) (I i)) {E : Set ℝ} (hE : E.Finite)
    {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, c ∉ E ∧ ∀ i, ∀ s ∈ I i, f i s = c → deriv (f i) s ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : volume (E ∪ ⋃ i, f i '' {s | s ∈ I i ∧ deriv (f i) s = 0}) = 0 :=
    measure_union_null (hE.measure_zero _) (measure_iUnion_null fun i =>
      addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
        (fun s hs => by
          have h1 := (((hf i s hs.1).differentiableAt ((hI i).mem_nhds hs.1)).hasDerivAt
            ).hasFDerivAt.hasFDerivWithinAt (s := {s | s ∈ I i ∧ deriv (f i) s = 0})
          rw [hs.2] at h1
          simpa using h1)
        fun s _ => by simp)
  have h1 : Ioo a b ⊆ E ∪ ⋃ i, f i '' {s | s ∈ I i ∧ deriv (f i) s = 0} := fun c hc => by
    by_cases hcE : c ∈ E
    · exact Or.inl hcE
    · obtain ⟨i, s, hs, e, hd⟩ := h c hc hcE
      exact Or.inr (mem_iUnion.2 ⟨i, s, ⟨hs, hd⟩, e⟩)
  have h2 := measure_mono_null h1 h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
  linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S₀ S : DecoratedSurface C} {M : DecoratedCobordism S₀ S} {G : Figure C}

/-- **Straight crossings in a column.** -/
theorem exists_straight_crossings (hG : IsShown M G) {U : Set (ℝ × ℝ × ℝ)}
    {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hU : IsOpen U) (hcol : column ⊆ U)
    (hΨ : ContDiffOn ℝ ∞ Ψ U) (hinj : InjOn Ψ U) (hmaps : MapsTo Ψ U (drawingSpace M))
    (hdet : ∀ p ∈ U, 0 < det3 (fderiv ℝ Ψ p (1, 0, 0)) (fderiv ℝ Ψ p (0, 1, 0))
      (fderiv ℝ Ψ p (0, 0, 1)))
    (hside : ∀ z ∈ G.1, ∀ p ∈ column, z.1 = Ψ p → (p.1, p.2.1) ∈ openSquare)
    (hcoup : ∀ w ∈ G.2, ∀ q, w.1 q ∉ Ψ '' column) :
    ∃ (φ : SpaceDiffeo) (X : FreeMonoidalCategory (C × Bool)) (a b : ℝ) (rest : Figure C),
      IsSupportedIn φ (Ψ '' squareSlab (1 / 2) (3 / 2)) ∧ 0 < b ∧
        Icc (a - b) (a + 2 * b) ⊆ Ioo (-1) 2 ∧
      let Ψ' := Ψ ∘ fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, a + b * p.2.2)
      G.map φ = rest ⊔ (columnFigure (RibbonDiagramB.id X)).map Ψ' ∧
        (∀ z ∈ rest.1, z.1 ∉ Ψ' '' columnSlab) ∧ ∀ w ∈ rest.2, ∀ q, w.1 q ∉ Ψ' '' column := by
  classical
  obtain ⟨D, -, g₀, hg₀, he⟩ := hG
  have hg₀d : Differentiable ℝ g₀ := g₀.contMDiff.contDiff.differentiable (by simp)
  have hg₀i : ∀ x, Function.Injective (fderiv ℝ g₀ x) := fun x => injective_of_det3_pos _ (hg₀.1 x)
  have hΨd : ∀ p ∈ U, DifferentiableAt ℝ Ψ p := fun p hp =>
    (hΨ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := ⇑g₀ ∘ Ψ with hΦ
  have hΦc : ContDiffOn ℝ ∞ Φ U := g₀.contMDiff.contDiff.comp_contDiffOn hΨ
  have hΦd : ∀ p ∈ U, ∀ v, fderiv ℝ Φ p v = fderiv ℝ g₀ (Ψ p) (fderiv ℝ Ψ p v) := fun p hp v => by
    rw [hΦ, fderiv_comp p (hg₀d _) (hΨd p hp)]
    rfl
  obtain ⟨κ, hT, hκ, hκΦ, hκd⟩ := exists_coordinates hU hΦc (g₀.injective.comp_injOn hinj)
    fun p hp => by
      simp only [hΦd p hp]
      rw [det3_map]
      exact mul_pos (hg₀.1 _) (hdet p hp)
  -- the strands in coordinates
  set Ω : Fin D.graph.ribbons → Set ℝ := fun r => D.strand r ⁻¹' (Φ '' U) with hΩ
  have hΩo : ∀ r, IsOpen (Ω r) := fun r => hT.preimage (D.strand_contDiff r).continuous
  set γ : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ := fun r u => κ (D.strand r u) with hγ
  set N : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ := fun r u =>
    fderiv ℝ κ (D.strand r u) (D.framing r u) with hN
  have hγU : ∀ r, ∀ u ∈ Ω r, γ r u ∈ U ∧ Φ (γ r u) = D.strand r u := by
    rintro r u ⟨p, hp, e⟩
    simp only [hγ]
    rw [← e, hκΦ p hp]
    exact ⟨hp, rfl⟩
  have hγs : ∀ r, ContDiffOn ℝ ∞ (γ r) (Ω r) := fun r =>
    hκ.comp (D.strand_contDiff r).contDiffOn fun u hu => hu
  have hNs : ∀ r, ContDiffOn ℝ ∞ (N r) (Ω r) := fun r =>
    ((hκ.fderiv_of_isOpen hT (by simp)).comp (D.strand_contDiff r).contDiffOn
      fun u hu => hu).clm_apply (D.framing_contDiff r).contDiffOn
  have hγd : ∀ r, ∀ u ∈ Ω r,
      deriv (γ r) u = fderiv ℝ κ (D.strand r u) (deriv (D.strand r) u) := fun r u hu =>
    (((hκ.contDiffAt (hT.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u
      ((D.strand_contDiff r).differentiable (by simp) u).hasDerivAt).deriv
  have hΦγ : ∀ r, ∀ u ∈ Ω r, ∀ v,
      fderiv ℝ Φ (γ r u) (fderiv ℝ κ (D.strand r u) v) = v := fun r u hu v => by
    conv_lhs => rw [← (hγU r u hu).2]
    exact (hκd _ (hγU r u hu).1).2 v
  have hmemG : ∀ p ∈ U, ∀ τ ν c, (Ψ p, fderiv ℝ Ψ p τ, fderiv ℝ Ψ p ν, c) ∈ G.1 ↔
      ∃ r, ∃ u ∈ Icc (0 : ℝ) 1, u ∈ Ω r ∧ ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ, p = γ r u ∧
        τ = (x * outward (D.graph.dir r)) • deriv (γ r) u ∧
        ν = y • N r u + k • deriv (γ r) u ∧ c = D.colouring.ribbon r := by
    intro p hp τ ν c
    constructor
    · intro hz
      have hz' : (Φ p, fderiv ℝ Φ p τ, fderiv ℝ Φ p ν, c) ∈ (innerFigure D.figure).1 := by
        rw [he, hΦd p hp, hΦd p hp]
        exact ⟨_, hz, rfl⟩
      obtain ⟨⟨r, u, hu, x, hx, y, hy, k, e⟩, -⟩ := hz'
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3, e4⟩ := e
      have huΩ : u ∈ Ω r := ⟨p, hp, e1⟩
      have hp' : p = γ r u := by simp only [hγ, ← e1, hκΦ p hp]
      refine ⟨r, u, hu, huΩ, x, hx, y, hy, k, hp', ?_, ?_, e4⟩
      · rw [← (hκd p hp).1 τ, e2, map_smul, hγd r u huΩ, e1]
      · rw [← (hκd p hp).1 ν, e3, map_add, map_smul, map_smul, hγd r u huΩ, e1]
    · rintro ⟨r, u, hu, huΩ, x, hx, y, hy, k, rfl, rfl, rfl, rfl⟩
      have hz' : (Φ (γ r u), fderiv ℝ Φ (γ r u) ((x * outward (D.graph.dir r)) • deriv (γ r) u),
          fderiv ℝ Φ (γ r u) (y • N r u + k • deriv (γ r) u), D.colouring.ribbon r) ∈
          (G.map g₀).1 := by
        rw [← he]
        refine ⟨⟨r, u, hu, x, hx, y, hy, k, ?_⟩,
          (hg₀.apply_mem_iff.2 (hmaps hp)).2⟩
        simp only [hN, hγd r u huΩ, map_add, map_smul, hΦγ r u huΩ, (hγU r u huΩ).2]
      obtain ⟨z, hz, e⟩ := hz'
      simp only [Prod.mk.injEq, hΦd _ hp] at e
      obtain ⟨e1, e2, e3, e4⟩ := e
      obtain ⟨z1, z2, z3, z4⟩ := z
      obtain rfl := g₀.injective e1
      obtain rfl := hg₀i _ e2
      obtain rfl := hg₀i _ e3
      obtain rfl : z4 = D.colouring.ribbon r := e4
      exact hz
  -- a regular height off the ends
  set h : Fin D.graph.ribbons → ℝ → ℝ := fun r u => (γ r u).2.2 with hh
  have hhs : ∀ r, ContDiffOn ℝ ∞ (h r) (Ω r) := fun r => (hγs r).snd.snd
  have hhd : ∀ r, ∀ u ∈ Ω r, deriv (h r) u = (deriv (γ r) u).2.2 := fun r u hu =>
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt u
      ((((hγs r).contDiffAt ((hΩo r).mem_nhds hu)).differentiableAt (by simp)).hasDerivAt)).deriv
  obtain ⟨a, ha, haE, hreg⟩ := exists_regular_level hΩo
    (fun r => (hhs r).differentiableOn (by simp))
    (finite_range fun x : Fin D.graph.ribbons × Bool => h x.1 (level x.2))
    (show (-1 : ℝ) < 2 by norm_num)
  set η := min (a + 1) (2 - a) with hη
  have hη0 : 0 < η := lt_min (by linarith [ha.1]) (by linarith [ha.2])
  have hslab : squareSlab a η ⊆ column := fun p hp =>
    ⟨⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩,
      by linarith [hp.2.1, min_le_left (a + 1) (2 - a)],
      by linarith [hp.2.2, min_le_right (a + 1) (2 - a)]⟩
  -- the crossings
  set A : Fin D.graph.ribbons → Set ℝ := fun r =>
    Icc 0 1 ∩ D.strand r ⁻¹' (Φ '' column) with hA
  set Cs : Fin D.graph.ribbons → Set ℝ := fun r =>
    Icc 0 1 ∩ D.strand r ⁻¹' (Φ '' (column ∩ {p | p.2.2 = a})) with hCs
  have hAc : ∀ r, IsCompact (A r) := fun r => isCompact_Icc.inter_right
    ((isCompact_column.image_of_continuousOn (hΦc.continuousOn.mono hcol)).isClosed.preimage
      (D.strand_contDiff r).continuous)
  have hCc : ∀ r, IsCompact (Cs r) := fun r => isCompact_Icc.inter_right
    (((isCompact_column.inter_right (isClosed_eq (by fun_prop) continuous_const)
      ).image_of_continuousOn (hΦc.continuousOn.mono (inter_subset_left.trans hcol))
      ).isClosed.preimage (D.strand_contDiff r).continuous)
  have hAΩ : ∀ r, ∀ u ∈ A r, u ∈ Ω r ∧ γ r u ∈ column := by
    rintro r u ⟨-, p, hp, e⟩
    refine ⟨⟨p, hcol hp, e⟩, ?_⟩
    simp only [hγ, ← e, hκΦ p (hcol hp), hp]
  have hCA : ∀ r, ∀ u ∈ Cs r, u ∈ A r ∧ h r u = a := by
    rintro r u ⟨hu, p, hp, e⟩
    refine ⟨⟨hu, p, hp.1, e⟩, ?_⟩
    simp only [hh, hγ, ← e, hκΦ p (hcol hp.1)]
    exact hp.2
  have hAC : ∀ r, ∀ u ∈ A r, h r u = a → u ∈ Cs r := fun r u hu e =>
    ⟨hu.1, γ r u, ⟨(hAΩ r u hu).2, e⟩, (hγU r u (hAΩ r u hu).1).2⟩
  have hCd : ∀ r, ∀ u ∈ Cs r, deriv (h r) u ≠ 0 := fun r u hu =>
    hreg r u (hAΩ r u (hCA r u hu).1).1 (hCA r u hu).2
  have hCfin : ∀ r, (Cs r).Finite := fun r => by
    have hiso : ∀ u ∈ Cs r, ∀ᶠ v in 𝓝[≠] u, v ∉ Cs r := fun u hu => by
      have h1 := ((((hhs r).differentiableOn (by simp)).differentiableAt
        ((hΩo r).mem_nhds (hAΩ r u (hCA r u hu).1).1)).hasDerivAt).eventually_ne
          (hCd r u hu) (c := a)
      exact h1.mono fun v hv hv' => hv (hCA r v hv').2
    obtain ⟨t, -, ht⟩ := (hCc r).elim_nhds_subcover (fun u => insert u (Cs r)ᶜ) fun u hu =>
      (eventually_nhdsWithin_iff.1 (hiso u hu)).mono fun v hv => by
        by_cases e : v = u
        exacts [Or.inl e, Or.inr (hv e)]
    refine t.finite_toSet.subset fun v hv => ?_
    obtain ⟨u, hu, hvu⟩ := mem_iUnion₂.1 (ht hv)
    rcases hvu with e | e
    exacts [e ▸ hu, absurd hv e]
  let ι := Σ r, Cs r
  have : ∀ r, Finite (Cs r) := fun r => (hCfin r).to_subtype
  set s : ι → ℝ := fun i => i.2.1 with hs
  have hsΩ : ∀ i : ι, s i ∈ Ω i.1 := fun i => (hAΩ _ _ (hCA _ _ i.2.2).1).1
  have hs01 : ∀ i : ι, s i ∈ Ioo (0 : ℝ) 1 := fun i => by
    refine ⟨(i.2.2.1.1).lt_of_ne fun e => ?_, (i.2.2.1.2).lt_of_ne fun e => ?_⟩
    · exact haE ⟨(i.1, false), by simpa [level, hs, ← e] using (hCA _ _ i.2.2).2⟩
    · exact haE ⟨(i.1, true), by simpa [level, hs, e] using (hCA _ _ i.2.2).2⟩
  have hsq : ∀ i : ι, ((γ i.1 (s i)).1, (γ i.1 (s i)).2.1) ∈ openSquare := fun i => by
    refine hside _ ((hmemG _ (hγU _ _ (hsΩ i)).1 _ _ _).2 ⟨i.1, s i, Ioo_subset_Icc_self (hs01 i),
      hsΩ i, 1, one_pos, 1, one_pos, 0, rfl, rfl, rfl, rfl⟩) _ (hAΩ _ _ (hCA _ _ i.2.2).1).2 rfl
  have hc : Function.Injective fun i : ι => ((γ i.1 (s i)).1, (γ i.1 (s i)).2.1) := by
    intro i j e
    simp only [Prod.mk.injEq] at e
    have e' : γ i.1 (s i) = γ j.1 (s j) := Prod.ext e.1 (Prod.ext e.2
      (show h i.1 (s i) = h j.1 (s j) from (hCA _ _ i.2.2).2.trans (hCA _ _ j.2.2).2.symm))
    have e'' : D.strand i.1 (s i) = D.strand j.1 (s j) := by
      rw [← (hγU _ _ (hsΩ i)).2, ← (hγU _ _ (hsΩ j)).2, e']
    obtain ⟨hr, hu⟩ := D.strand_injective _ _ _ _ (Ioo_subset_Icc_self (hs01 i))
      (Ioo_subset_Icc_self (hs01 j)) e''
    rcases hu with hu | ⟨-, hu⟩
    · exact Sigma.subtype_ext hr hu
    · linarith [abs_lt.2 (⟨by linarith [(hs01 i).1, (hs01 j).2], by
        linarith [(hs01 i).2, (hs01 j).1]⟩ : -1 < s i - s j ∧ s i - s j < 1)]
  -- the row
  set d : ι → ℝ := fun i => outward (D.graph.dir i.1) * (deriv (γ i.1) (s i)).2.2 with hdd
  have hd0 : ∀ i : ι, (deriv (γ i.1) (s i)).2.2 ≠ 0 := fun i =>
    hhd _ _ (hsΩ i) ▸ hCd _ _ i.2.2
  have hout : ∀ i : ι, 0 < outward (decide (0 < d i)) * d i := fun i => by
    have hne : d i ≠ 0 := mul_ne_zero (by cases D.graph.dir i.1 <;> norm_num [outward]) (hd0 i)
    rcases hne.lt_or_gt with hlt | hgt
    · rw [decide_eq_false hlt.not_gt]
      simp [outward, hlt]
    · rw [decide_eq_true hgt]
      simp [outward, hgt]
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  set l : List (C × Bool) := List.ofFn fun j : Fin n =>
    (D.colouring.ribbon (e.symm j).1, decide (0 < d (e.symm j))) with hl
  set X := RibbonDiagramB.listRow l with hX
  have hlen : (RibbonDiagramB.ends X).length = n := by
    rw [hX, RibbonDiagramB.ends_listRow, hl, List.length_ofFn]
  set j : ι → Fin (RibbonDiagramB.ends X).length := fun i => (e i).cast hlen.symm with hj
  have hend : ∀ i, RibbonDiagramB.rowEnd X (j i) =
      (D.colouring.ribbon i.1, decide (0 < d i)) := fun i => by
    simp only [RibbonDiagramB.rowEnd, hX, RibbonDiagramB.ends_listRow, hl, hj, List.getElem_ofFn,
      Fin.val_cast, Fin.eta, Equiv.symm_apply_apply]
  set q : ι → ℝ × ℝ := fun i => (1 / 2, RibbonDiagramB.rowY X (j i)) with hq
  have hrow : ∀ i, ((q i, (1, 0), D.colouring.ribbon i.1, decide (0 < d i)) :
      (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) ∈ (RibbonDiagramB.boundary X).pts := fun i =>
    (RibbonDiagramB.mem_boundary_pts_iff X).2 ⟨j i, by simp [hq, hend i]⟩
  have hind : ∀ i : ι, LinearIndependent ℝ ![deriv (γ i.1) (s i), N i.1 (s i)] := fun i => by
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    refine LinearIndependent.pair_iff.1 (D.framing_independent i.1 (s i)
      (Ioo_subset_Icc_self (hs01 i))) x y ?_
    have := congrArg (fderiv ℝ Φ (γ i.1 (s i))) hxy
    simpa only [hN, hγd _ _ (hsΩ i), map_add, map_smul, hΦγ _ _ (hsΩ i), map_zero] using this
  obtain ⟨g, hg, hgz, hgerm⟩ := exists_straightened_germs (a := a) hη0 (fun i : ι => hΩo i.1) hsΩ
    (fun i => hγs i.1) (fun i => hNs i.1) (fun i => (hCA _ _ i.2.2).2) hd0 hind hc hsq
    (q := q) (fun i => (RibbonDiagramB.boundary X).mem_openSquare _ (hrow i))
    fun i i' hii => by
      simp only [hq, Prod.mk.injEq, true_and, hj] at hii
      exact e.injective ((Fin.cast_injective _) ((RibbonDiagramB.strictMono_rowY X).injective hii))
  have hgcol : ∀ p, g p ∈ column ↔ p ∈ column := fun p => (hg.mono hslab).apply_mem_iff
  have hslab' : squareSlab a η ⊆ U ∩ squareSlab (1 / 2) (3 / 2) := fun p hp =>
    ⟨hcol (hslab hp), hp.1, by linarith [hp.2.1, min_le_left (a + 1) (2 - a)],
      by linarith [hp.2.2, min_le_right (a + 1) (2 - a)]⟩
  obtain ⟨φ, hφ, hφg'⟩ := exists_conjugate_supported (hU.inter (isOpen_squareSlab _ _))
    (hΨ.mono inter_subset_left) (hinj.mono inter_subset_left) (fun p hp => hdet p hp.1)
    (hg.mono hslab')
  have hφg : ∀ p ∈ U, φ (Ψ p) = Ψ (g p) := fun p hp => by
    by_cases h' : p ∈ squareSlab (1 / 2) (3 / 2)
    · exact hφg' p ⟨hp, h'⟩
    · rw [hg.apply_eq fun h'' => h' (hslab' h'').2]
      refine hφ.apply_eq ?_
      rintro ⟨p', hp', e⟩
      exact h' (hinj hp'.1 hp e ▸ hp'.2)
  -- neighbourhoods of the crossings
  have hWev : ∀ i : ι, ∀ᶠ u in 𝓝 (s i), u ∈ Ioo (0 : ℝ) 1 ∧ u ∈ Ω i.1 ∧
      g (γ i.1 u) = ((q i).1, (q i).2, h i.1 u) ∧
      fderiv ℝ g (γ i.1 u) (deriv (γ i.1) u) = (0, 0, (deriv (γ i.1) u).2.2) ∧
      fderiv ℝ g (γ i.1 u) (N i.1 u) = (1, 0, (N i.1 u).2.2) ∧
      0 < outward (decide (0 < d i)) *
        (outward (D.graph.dir i.1) * (deriv (γ i.1) u).2.2) := fun i => by
    have hcont : ContinuousAt (fun u => outward (decide (0 < d i)) *
        (outward (D.graph.dir i.1) * (deriv (γ i.1) u).2.2)) (s i) :=
      (((hγs i.1).deriv_of_isOpen (hΩo _) (m := ∞) (by simp)).continuousOn.continuousAt
        ((hΩo _).mem_nhds (hsΩ i))).snd.snd.const_mul _ |>.const_mul _
    filter_upwards [Ioo_mem_nhds (hs01 i).1 (hs01 i).2, (hΩo _).mem_nhds (hsΩ i), hgerm i,
      hcont.eventually_const_lt (hout i)] with u h1 h2 h3 h4
    exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2, h4⟩
  set W : ι → Set ℝ := fun i => interior {u | u ∈ Ioo (0 : ℝ) 1 ∧ u ∈ Ω i.1 ∧
      g (γ i.1 u) = ((q i).1, (q i).2, h i.1 u) ∧
      fderiv ℝ g (γ i.1 u) (deriv (γ i.1) u) = (0, 0, (deriv (γ i.1) u).2.2) ∧
      fderiv ℝ g (γ i.1 u) (N i.1 u) = (1, 0, (N i.1 u).2.2) ∧
      0 < outward (decide (0 < d i)) *
        (outward (D.graph.dir i.1) * (deriv (γ i.1) u).2.2)} with hW
  have hWn : ∀ i, W i ∈ 𝓝 (s i) := fun i => interior_mem_nhds.2 (hWev i)
  obtain ⟨b, ⟨⟨hb, hb2⟩, hba⟩, hbW⟩ : ∃ b : ℝ, ((0 < b ∧ 2 * b < η) ∧
      ∀ r, ∀ u ∈ A r, |h r u - a| < 2 * b → ∃ c : Cs r, u ∈ W ⟨r, c⟩) ∧
      ∀ i : ι, Ioo (a - 2 * b) (a + 2 * b) ⊆ h i.1 '' W i := by
    have h2b : Tendsto (fun b : ℝ => 2 * b) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b ∧ 2 * b < η :=
      eventually_mem_nhdsWithin.and (h2b.eventually_lt_const hη0)
    have h2 : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ r, ∀ u ∈ A r, |h r u - a| < 2 * b →
        ∃ c : Cs r, u ∈ W ⟨r, c⟩ := eventually_all.2 fun r => by
      have hK : IsCompact (h r '' (A r ∩ (⋃ c : Cs r, W ⟨r, c⟩)ᶜ)) :=
        ((hAc r).inter_right (isOpen_iUnion fun c => isOpen_interior).isClosed_compl
          ).image_of_continuousOn ((hhs r).continuousOn.mono fun u hu => (hAΩ r u hu.1).1)
      have ha' : a ∉ h r '' (A r ∩ (⋃ c : Cs r, W ⟨r, c⟩)ᶜ) := by
        rintro ⟨u, ⟨hu, hu'⟩, e⟩
        exact hu' (mem_iUnion.2 ⟨⟨u, hAC r u hu e⟩, mem_of_mem_nhds (hWn ⟨r, ⟨u, hAC r u hu e⟩⟩)⟩)
      filter_upwards [h2b.eventually (eventually_closedBall_subset
        (hK.isClosed.isOpen_compl.mem_nhds ha'))] with b hb u hu hub
      by_contra hno
      push Not at hno
      exact hb (Metric.mem_closedBall.2 (by rw [Real.dist_eq]; exact hub.le))
        (mem_image_of_mem _ ⟨hu, fun h' => (mem_iUnion.1 h').elim hno⟩)
    have h3 : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ i : ι, Ioo (a - 2 * b) (a + 2 * b) ⊆ h i.1 '' W i :=
      eventually_all.2 fun i => by
        have him : h i.1 '' W i ∈ 𝓝 a := by
          have hst := ((hhs i.1).contDiffAt ((hΩo _).mem_nhds (hsΩ i))).hasStrictDerivAt
            (n := ∞) (by simp)
          rw [← (hCA _ _ i.2.2).2, ← hst.map_nhds_eq (hCd _ _ i.2.2)]
          exact image_mem_map (hWn i)
        filter_upwards [h2b.eventually (eventually_closedBall_subset him)] with b hb
        refine fun t ht => hb ?_
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ((h1.and h2).and h3).exists
  set T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, p.2.1, a + b * p.2.2) with hTdef
  have hTd : ∀ p v, fderiv ℝ T p v = (v.1, v.2.1, b * v.2.2) := fun p v => by
    have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) p :=
      hasFDerivAt_snd
    have h1 : HasFDerivAt T _ p :=
      (hasFDerivAt_fst (p := p)).prodMk (h2.fst.prodMk ((h2.snd.const_mul b).const_add a))
    rw [h1.fderiv]
    simp
  have hIcc : Icc (a - b) (a + 2 * b) ⊆ Ioo (-1 : ℝ) 2 := fun t ht =>
    ⟨by linarith [ht.1, min_le_left (a + 1) (2 - a)],
      by linarith [ht.2, min_le_right (a + 1) (2 - a)]⟩
  have hTcol : ∀ p ∈ column, T p ∈ column := fun p hp => ⟨hp.1, Ioo_subset_Icc_self (hIcc
    ⟨by simp only [hTdef]; nlinarith [hp.2.1], by simp only [hTdef]; nlinarith [hp.2.2]⟩)⟩
  have hT' : ∀ p ∈ column, ∀ v, fderiv ℝ (Ψ ∘ T) p v = fderiv ℝ Ψ (T p) (fderiv ℝ T p v) :=
    fun p hp v => by
      rw [fderiv_comp p (hΨd _ (hcol (hTcol p hp))) (by simp only [hTdef]; fun_prop)]
      rfl
  have hφd : ∀ p ∈ U, ∀ v, fderiv ℝ φ (Ψ p) (fderiv ℝ Ψ p v) =
      fderiv ℝ Ψ (g p) (fderiv ℝ g p v) := fun p hp v => by
    have hgp : g p ∈ U := (hg.mono (hslab.trans hcol)).apply_mem_iff.2 hp
    have hd : ∀ f : SpaceDiffeo, Differentiable ℝ f := fun f =>
      f.contMDiff.contDiff.differentiable (by simp)
    have h1 := (hd φ (Ψ p)).hasFDerivAt.comp p (hΨd p hp).hasFDerivAt
    have h2 := ((hΨd _ hgp).hasFDerivAt.comp p (hd g p).hasFDerivAt).congr_of_eventuallyEq
      (f₁ := φ ∘ Ψ) (eventually_of_mem (hU.mem_nhds hp) hφg)
    exact congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L v) (h1.unique h2)
  refine ⟨φ, X, a, b, ({z ∈ (G.map φ).1 | z.1 ∉ (Ψ ∘ T) '' columnSlab}, (G.map φ).2),
    hφ.mono (image_mono inter_subset_right), hb, hIcc, ?_, fun z hz => hz.2, ?_⟩
  · rw [columnFigure_id]
    refine Prod.ext (Set.ext fun z => ⟨fun hz => ?_, ?_⟩) ?_
    · by_cases hzc : z.1 ∈ (Ψ ∘ T) '' columnSlab
      swap
      · exact Or.inl ⟨hz, hzc⟩
      refine Or.inr ?_
      obtain ⟨p', hp', ep'⟩ := hzc
      obtain ⟨⟨z1, z2, z3, z4⟩, hz0, rfl⟩ := hz
      have hTp := hTcol p' (columnSlab_subset_column hp')
      set p := g.symm (T p') with hp
      have hgp : g p = T p' := g.apply_symm_apply _
      have hpc : p ∈ column := (hgcol p).1 (hgp ▸ hTp)
      obtain rfl : z1 = Ψ p := φ.injective (by
        show φ z1 = φ (Ψ p)
        rw [hφg p (hcol hpc), hgp]
        exact ep'.symm)
      have hsurj : ∀ v, ∃ τ, fderiv ℝ Ψ p τ = v := fun v =>
        ⟨fderiv ℝ κ (Φ p) (fderiv ℝ g₀ (Ψ p) v), hg₀i _ (by
          rw [← hΦd p (hcol hpc), (hκd p (hcol hpc)).2])⟩
      obtain ⟨τ, rfl⟩ := hsurj z2
      obtain ⟨ν, rfl⟩ := hsurj z3
      obtain ⟨r, u, hu, huΩ, x, hx, y, hy, k, hpγ, rfl, rfl, rfl⟩ :=
        (hmemG p (hcol hpc) τ ν z4).1 hz0
      have hheight : h r u = a + b * p'.2.2 := by
        simp only [hh, ← hpγ]
        rw [← hgz p, hgp]
      have huA : u ∈ A r := ⟨hu, γ r u, hpγ ▸ hpc, (hγU r u huΩ).2⟩
      obtain ⟨c, hc⟩ := hba r u huA (by
        rw [hheight, add_sub_cancel_left, abs_mul, abs_of_pos hb, mul_comm 2 b]
        exact mul_lt_mul_of_pos_left (abs_lt.2 ⟨by linarith [hp'.2.1], hp'.2.2⟩) hb)
      obtain ⟨-, -, hval, htan, hfr, hsgn⟩ := interior_subset hc
      set i : ι := ⟨r, c⟩
      have hp'eq : p' = ((q i).1, (q i).2, p'.2.2) := by
        have e1 : T p' = ((q i).1, (q i).2, h r u) := hgp ▸ hpγ ▸ hval
        simp only [hTdef, Prod.mk.injEq] at e1
        exact Prod.ext e1.1 (Prod.ext e1.2.1 rfl)
      set σ := decide (0 < d i) with hσ
      have hσσ : outward σ * outward σ = 1 := by cases σ <;> norm_num [outward]
      refine ⟨_, ⟨_, hrow i, p'.2.2, hp'.2,
        x * (outward σ * (outward (D.graph.dir r) * (deriv (γ r) u).2.2)) / b,
        div_pos (mul_pos hx hsgn) hb, y, hy,
        (y * (N r u).2.2 + k * (deriv (γ r) u).2.2) / b, rfl⟩, ?_⟩
      have hpe : ((1 / 2, (q i).2, p'.2.2) : ℝ × ℝ × ℝ) = p' := hp'eq.symm
      have hgφ : φ (Ψ p) = Ψ (T p') := (hφg p (hcol hpc)).trans (congrArg Ψ hgp)
      simp only [deriv_const', ← hTdef, hpe]
      refine Prod.ext hgφ.symm (Prod.ext ?_ (Prod.ext ?_ rfl))
      · show fderiv ℝ (Ψ ∘ T) p' _ = fderiv ℝ φ (Ψ p) _
        rw [hT' _ (columnSlab_subset_column hp'), hTd, hφd p (hcol hpc), hgp, map_smul, hpγ, htan]
        refine congrArg (fderiv ℝ Ψ (T p')) ?_
        simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk.injEq, true_and]
        field_simp
        linear_combination (outward (D.graph.dir r) * (deriv (γ r) u).2.2) * hσσ
      · show fderiv ℝ (Ψ ∘ T) p' _ = fderiv ℝ φ (Ψ p) _
        rw [hT' _ (columnSlab_subset_column hp'), hTd, hφd p (hcol hpc), hgp, map_add, map_smul,
          map_smul, hpγ, htan, hfr]
        refine congrArg (fderiv ℝ Ψ (T p')) ?_
        simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero,
          zero_add, Prod.mk.injEq, true_and]
        field_simp
        rfl
    · rintro (hz | ⟨_, ⟨a₀, ha₀, t, ht, x, hx, y, hy, k, rfl⟩, rfl⟩)
      · exact hz.1
      obtain ⟨jj, rfl⟩ := (RibbonDiagramB.mem_boundary_pts_iff X).1 ha₀
      set i := e.symm (jj.cast hlen)
      have hji : jj = j i := Fin.ext (by simp [hj, i])
      obtain ⟨u, hu, hut⟩ := hbW i (show a + b * t ∈ Ioo (a - 2 * b) (a + 2 * b) by
        constructor <;> nlinarith [ht.1, ht.2])
      obtain ⟨hu01, huΩ, hval, htan, hfr, hsgn⟩ := interior_subset hu
      set σ := decide (0 < d i) with hσ
      have hD' : (deriv (γ i.1) u).2.2 ≠ 0 := fun e0 => by simp [e0] at hsgn
      have hσσ : outward σ * outward σ = 1 := by cases σ <;> norm_num [outward]
      have hγu := hγU _ _ huΩ
      have hcolp : ((1 / 2, RibbonDiagramB.rowY X (j i), t) : ℝ × ℝ × ℝ) ∈ column :=
        ⟨⟨⟨by norm_num, by norm_num⟩,
          Ioo_subset_Icc_self (RibbonDiagramB.rowY_mem X (j i))⟩, ht.1.le, ht.2.le⟩
      refine ⟨_, (hmemG _ hγu.1 _ _ _).2 ⟨i.1, u, Ioo_subset_Icc_self hu01, huΩ,
        x * b / (outward σ * (outward (D.graph.dir i.1) * (deriv (γ i.1) u).2.2)),
        div_pos (mul_pos hx hb) hsgn,
        y, hy, (k * b - y * (N i.1 u).2.2) / (deriv (γ i.1) u).2.2, rfl, rfl, rfl, rfl⟩, ?_⟩
      have hgu : g (γ i.1 u) = T (1 / 2, RibbonDiagramB.rowY X (j i), t) := by
        rw [hval, hut, hTdef]
      simp only [hji, deriv_const', hend, ← hTdef]
      refine Prod.ext ((hφg _ hγu.1).trans (congrArg Ψ hgu)) (Prod.ext ?_ (Prod.ext ?_ rfl))
      · show fderiv ℝ φ (Ψ (γ i.1 u)) _ = fderiv ℝ (Ψ ∘ T) _ _
        rw [hT' _ hcolp, hTd, hφd _ hγu.1, hgu, map_smul, htan]
        refine congrArg (fderiv ℝ Ψ _) ?_
        simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk.injEq, true_and]
        have : outward (D.graph.dir i.1) ≠ 0 := by cases D.graph.dir i.1 <;> norm_num [outward]
        have : outward σ ≠ 0 := by cases σ <;> norm_num [outward]
        field_simp
        linear_combination -hσσ
      · show fderiv ℝ φ (Ψ (γ i.1 u)) _ = fderiv ℝ (Ψ ∘ T) _ _
        rw [hT' _ hcolp, hTd, hφd _ hγu.1, hgu, map_add, map_smul, map_smul, htan, hfr]
        refine congrArg (fderiv ℝ Ψ _) ?_
        simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero,
          zero_add, Prod.mk.injEq, true_and]
        field_simp
        ring
    · simp [Figure.map]
  · rintro _ ⟨w, hw, rfl⟩ o ⟨p', hp', ep'⟩
    have hpc : g.symm (T p') ∈ column :=
      (hgcol _).1 (by rw [g.apply_symm_apply]; exact hTcol p' hp')
    refine hcoup w hw o ⟨_, hpc, φ.injective ?_⟩
    show φ (Ψ (g.symm (T p'))) = φ (w.1 o)
    rw [hφg _ (hcol hpc), g.apply_symm_apply]
    exact ep'

end SkeinStructure.GraphBasis

end
