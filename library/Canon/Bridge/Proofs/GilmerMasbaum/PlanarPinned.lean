/-
From the planar closures of a box to links in space.
-/
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.Negligible
import Canon.Other.Proofs.Lemmas.Skein.MobiusBundle
import Canon.Other.Proofs.Lemmas.Skein.Slide.RoundVanishing

/-!
# From planar closures to links in space

Space is an interval bundle over the plane by the vertical projection.  A combination of flat
contents of a box whose closures in the plane all vanish, a negligible morphism, has bracket zero
in every link of space that runs straight over the window of the box, whatever it does elsewhere.
So two combinations with equal closures have equal brackets there.

## Main results

* `Canon.Skein.BoxAlgebra.isIntervalBundleWithZeroSection_planeProj`
* `Canon.Skein.BoxAlgebra.negligible_mem_killed_space`
* `Canon.Skein.BoxAlgebra.sum_mul_spaceBracket_eq_zero`
* `Canon.Skein.BoxAlgebra.IsFlatRow.exists_stack_val`
* `Canon.TL.diagram_comp_middle_eq_zero`
-/

noncomputable section

open Set Function Polynomial CategoryTheory
open scoped Manifold ContDiff

namespace Canon.TL

variable {R : Type*} [CommRing R] {δ : R}

/-- A diagram that turns between neighbouring top points is followed by the generator there with
one loop value. -/
theorem diagram_comp_e_of_turn {n m : ℕ} (D : PlanarMatching m n) (i : Fin (n - 1))
    (h : D.partner (.inr ⟨i, by omega⟩) = .inr ⟨i + 1, by omega⟩) :
    diagram δ D ≫ (e δ i : TLCat.of δ n ⟶ TLCat.of δ n) = δ • diagram δ D := by
  have hi := i.isLt
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 2 := ⟨n - 2, by omega⟩
  obtain ⟨D', hD'⟩ := exists_diagram_eq_comp_cupAt_of_adjacent (δ := δ) D ⟨i, hi⟩ h
  rw [show (e δ i : TLCat.of δ (l + 2) ⟶ TLCat.of δ (l + 2)) =
      e δ (n := l + 2) (⟨i, hi⟩ : Fin (l + 1)) from rfl, ← capAt_cupAt, hD', Category.assoc,
    ← Category.assoc (diagram δ (PlanarMatching.cupAt _)), cupAt_capAt_self,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul]

/-- **A turn back into a bundle kills.** A diagram with an arc between neighbouring top points of
a middle bundle, followed on that bundle by an element that the generators kill, is zero. -/
theorem diagram_comp_middle_eq_zero [IsDomain R] (hδ : δ ≠ 0) {n k c l : ℕ}
    (D : PlanarMatching n (k + c + l)) {f : TLCat.of δ c ⟶ TLCat.of δ c}
    (hf : ∀ i, (e δ i : TLCat.of δ c ⟶ TLCat.of δ c) ≫ f = 0) {a b : Fin c}
    (hab : (b : ℕ) = a + 1)
    (h : D.partner (.inr (Fin.castAdd l (Fin.natAdd k a))) =
      .inr (Fin.castAdd l (Fin.natAdd k b))) :
    diagram δ D ≫ tensorHom δ (tensorHom δ (𝟙 (TLCat.of δ k)) f) (𝟙 (TLCat.of δ l)) = 0 := by
  have hb := b.isLt
  let i : Fin (c - 1) := ⟨a, by omega⟩
  let j : Fin (k + c + l - 1) := ⟨k + a, by omega⟩
  have hj : (e δ j : TLCat.of δ (k + c + l) ⟶ TLCat.of δ (k + c + l)) =
      tensorHom δ (tensorHom δ (𝟙 (TLCat.of δ k)) (e δ i : TLCat.of δ c ⟶ TLCat.of δ c))
        (𝟙 (TLCat.of δ l)) := by
    rw [← diagram_id, ← diagram_id]
    simp only [e, tensorHom_diagram, PlanarMatching.id_tensor_capCup,
      PlanarMatching.capCup_tensor_id]
    rfl
  have hD := diagram_comp_e_of_turn (δ := δ) D j (by
    rw [show (⟨j, by omega⟩ : Fin (k + c + l)) = Fin.castAdd l (Fin.natAdd k a) from
        Fin.ext rfl, h]
    exact congrArg Sum.inr (Fin.ext (by simp [j]; omega)))
  have h0 : δ • (diagram δ D ≫ tensorHom δ (tensorHom δ (𝟙 (TLCat.of δ k)) f)
      (𝟙 (TLCat.of δ l))) = 0 := by
    rw [← Linear.smul_comp, ← hD, Category.assoc, hj, tensorHom_comp, tensorHom_comp,
      Category.id_comp, hf]
    simp [tensorHom_zero, zero_tensorHom]
  refine (basis δ n (k + c + l)).repr.injective (Finsupp.ext fun E => ?_)
  have := congrArg (fun v => (basis δ n (k + c + l)).repr v E) h0
  simpa [hδ] using this

end Canon.TL

namespace Canon.Skein.BoxAlgebra

open LineKink (Space)
open SpaceBracket (spaceBracket)

/-- Space is an interval bundle over the plane, with the points of height zero as zero
section. -/
theorem isIntervalBundleWithZeroSection_planeProj :
    IsIntervalBundleWithZeroSection 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Canon.planeProj flatPt := by
  have hflat : ContDiff ℝ ∞ flatPt := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [flatPt, Encircling.graphPt] <;> fun_prop
  refine ⟨Canon.contDiff_planeProj.contMDiff, hflat.contMDiff, planeProj_flatPt, fun b => ⟨⊤,
    { toFun := fun x => (⟨Canon.planeProj x.1, trivial⟩,
        ⟨Real.sigmoid (x.1 2), Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩)
      invFun := fun y => ⟨!₂[(y.1 : ℝ × ℝ).1, (y.1 : ℝ × ℝ).2, MobiusBand.logit y.2], trivial⟩
      left_inv := fun x => Subtype.ext (PiLp.ext fun i => by
        fin_cases i
        · rfl
        · rfl
        · exact Real.sigmoid_injective (MobiusBand.sigmoid_logit _))
      right_inv := fun y => Prod.ext (Subtype.ext rfl) (Subtype.ext (MobiusBand.sigmoid_logit _))
      contMDiff_toFun := ((ContMDiff.subtypeVal_comp_iff _ _).1
          (Canon.contDiff_planeProj.contMDiff.comp contMDiff_subtype_val)).prodMk
        ((ContMDiff.subtypeVal_comp_iff _ _).1
          (((contDiff_sigmoid.of_le le_top).comp
            (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff).contMDiff.comp
              contMDiff_subtype_val))
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1
        ((show ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (!₂[q.1.1, q.1.2, q.2] : Space) from
          contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop).contMDiff.comp
          ((contMDiff_subtype_val.comp contMDiff_fst).prodMk_space
            (MobiusBand.contMDiff_logit.comp contMDiff_snd))) },
    trivial, fun x => rfl, fun y hy => ?_⟩⟩
  refine Prod.ext (Subtype.ext (planeProj_flatPt _)) (Subtype.ext ?_)
  show Real.sigmoid (flatPt (y : ℝ × ℝ) 2) = _
  rw [show flatPt (y : ℝ × ℝ) 2 = 0 by simp [flatPt, Encircling.graphPt], Real.sigmoid_zero]
  norm_num [middleHeight]

variable {K : Type*} [Field K] {A : Kˣ} {δ : K} {r : ℕ}
  (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0)
  (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)

include hr hA hrK

/-- The bracket of space kills every threading of the colour `r - 1`. -/
theorem spaceBracket_threadEach_eq_zero (G : FramedLink (𝓡 3) Space)
    (i : Fin G.numComponents) (Q : Fin G.numComponents → K[X])
    (hQ : Q i = Chebyshev.S K ((r : ℤ) - 1)) :
    spaceBracket A (SkeinModule.threadEach (standardOrientation 3) A G Q) = 0 := by
  refine SpaceBracket.spaceBracket_threadEach_colour_eq_zero (fun x hx => ?_) (by omega)
    (by rw [pow_mul, ← hA, pow_orderOf_eq_one])
    (fun x hx => (mul_eq_zero.1 hx).resolve_left hrK) G i Q hQ
  refine (mul_eq_zero.1 hx).resolve_left fun h => ?_
  rw [sub_eq_zero, Units.val_inj] at h
  have h4 : A ^ 4 = 1 := by
    calc A ^ 4 = A ^ (2 : ℤ) * A ^ (2 : ℤ) := by rw [← zpow_add]; rfl
      _ = 1 := by nth_rw 1 [h]; rw [← zpow_add]; simp
  rw [h4, orderOf_one] at hA
  omega

include hδA hδ

/-- **Planar closures decide in space.** A box content whose planar closures vanish has bracket
zero at every flat row over the plane. -/
theorem negligible_mem_killed_space {N : ℕ} {z : TemperleyLieb δ N}
    (hz : TL.IsNegligible z.asHom) (x : Fin N → ℝ) :
    z ∈ killed 𝓘(ℝ, ℝ × ℝ) Canon.planeProj δ
      (spaceBracket A : SkeinModule (standardOrientation 3) K A →ₗ[K] K) x :=
  negligible_mem_killed (by simp) isIntervalBundleWithZeroSection_planeProj hδA hδ hr hA hrK
    (spaceBracket_threadEach_eq_zero hr hA hrK) hz x

/-- Box contents with the same planar closures have the same bracket in space. -/
theorem spaceBracket_val_eq_of_isNegligible_sub {N : ℕ}
    {W : FibreWindow 𝓘(ℝ, ℝ × ℝ) (standardOrientation 3) Canon.planeProj}
    {C : Set (TangentBundle (𝓡 3) Space)} {x : Fin N → ℝ}
    {val : TemperleyLieb δ N →ₗ[K] SkeinModule (standardOrientation 3) K A}
    (hC : IsFlatRow W C x) (hval : IsRowValue W C x val) {z w : TemperleyLieb δ N}
    (h : TL.IsNegligible (z - w).asHom) :
    spaceBracket A (val z) = spaceBracket A (val w) := by
  have h0 := mem_killed.1 (negligible_mem_killed_space hr hA hrK hδA hδ h x) W C val hC hval
  rwa [map_sub, map_sub, sub_eq_zero] at h0

/-- Links in space straight over a window that realise there the matchings of a negligible
combination: the same combination of their brackets, each divided by its loop values, is
zero. -/
theorem sum_mul_spaceBracket_eq_zero {ι : Type*} {N : ℕ} (t : Finset ι) (a : ι → K)
    (D : ι → PlanarMatching N N)
    (hz : TL.IsNegligible (∑ j ∈ t, a j • TL.diagram δ (D j)))
    {W : FibreWindow 𝓘(ℝ, ℝ × ℝ) (standardOrientation 3) Canon.planeProj}
    {C : Set (TangentBundle (𝓡 3) Space)} {x : Fin N → ℝ} (hC : IsFlatRow W C x)
    {c : ι → ℕ} {L : ι → FramedLink (𝓡 3) Space}
    (hL : ∀ j ∈ t, Realises W C x (D j) (c j) (L j)) :
    ∑ j ∈ t, a j * (δ ^ c j)⁻¹ *
      spaceBracket A (SkeinModule.mk (standardOrientation 3) K A (L j)) = 0 := by
  obtain ⟨val, hval⟩ := hC.exists_isRowValue (A := A) (by simp)
    isIntervalBundleWithZeroSection_planeProj hδA hδ
  have h0 := mem_killed.1 (negligible_mem_killed_space hr hA hrK hδA hδ
    (z := (∑ j ∈ t, a j • TL.diagram δ (D j) : TemperleyLieb δ N)) hz x) W C val hC hval
  rw [map_sum, map_sum] at h0
  refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) h0
  rw [hval _ _ _ (hL j hj), map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero _ hδ)]

end Canon.Skein.BoxAlgebra

namespace Canon.Skein.BoxAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  [T2Space F] [T2Space M] [SecondCountableTopology M]
  {o : ManifoldOrientation J M} {p : M → F} {s : F → M} {K : Type*} [Field K] {A : Kˣ} {δ : K}
  {W : FibreWindow I o p} {C : Set (TangentBundle J M)} {N : ℕ} {x : Fin N → ℝ}

open TL in
/-- **Contents above a realised matching.** At a flat row every matching is realised in the lower
half of the window, and the value of the upper half over such a link is that of the matching
followed by the content, times the loop values of the link. -/
theorem IsFlatRow.exists_stack_val (hE : Module.finrank ℝ E = 2)
    (hps : IsIntervalBundleWithZeroSection I J p s)
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0) (hC : IsFlatRow W C x)
    {val : TemperleyLieb δ N →ₗ[K] SkeinModule o K A} (hval : IsRowValue W C x val) :
    ∃ (W₁ : FibreWindow I o p) (C₁ : Set (TangentBundle J M)), IsFlatRow W₁ C₁ x ∧
      ∀ D c L, Realises W₁ C₁ x D c L →
        ∃ (W₂ : FibreWindow I o p) (C₂ : Set (TangentBundle J M))
          (val₂ : TemperleyLieb δ N →ₗ[K] SkeinModule o K A),
          IsFlatRow W₂ C₂ x ∧ IsRowValue W₂ C₂ x val₂ ∧
            ∀ z : TLCat.of δ N ⟶ TLCat.of δ N, val₂ z = δ ^ c • val (diagram δ D ≫ z) := by
  obtain ⟨W₁, C₁, hC₁, hstack⟩ := hC.exists_stack_above hps.isLineFibred
  refine ⟨W₁, C₁, hC₁, fun D c L hL => ?_⟩
  obtain ⟨W₂, C₂, hC₂, hstack₂⟩ := hstack D c L hL
  obtain ⟨val₂, hval₂⟩ := hC₂.exists_isRowValue (A := A) hE hps hδA hδ
  refine ⟨W₂, C₂, val₂, hC₂, hval₂, fun z => ?_⟩
  refine LinearMap.congr_fun (show val₂ = δ ^ c • val ∘ₗ Linear.leftComp K _ (diagram δ D) from
    (basis δ N N).ext fun G => ?_) z
  obtain ⟨c₂, L₂, hL₂⟩ := hC₂.exists_realises hps.isLineFibred G
  have h1 := (hval₂ G c₂ L₂ hL₂).symm.trans (hval _ _ L₂ (hstack₂ G c₂ L₂ hL₂))
  rw [basis_apply]
  refine smul_right_injective _ (pow_ne_zero c₂ hδ) ?_
  show δ ^ c₂ • val₂ (diagram δ G) = δ ^ c₂ • δ ^ c • val (diagram δ D ≫ diagram δ G)
  rw [h1, diagram_comp, map_smul, smul_smul, smul_smul]
  congr 1
  ring

end Canon.Skein.BoxAlgebra

end
