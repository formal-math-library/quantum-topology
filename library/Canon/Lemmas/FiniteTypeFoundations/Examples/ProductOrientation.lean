/-
The orientation of the product cobordism is the standard one of three-space.
-/
import Canon.FiniteTypeFoundations.Cobordism.Identity
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation

/-!
# The orientation of the product

Over the patch of the square the product `F_g × [-1, 1]` is a slab of three-space, and the
orientation which its parametrisation preserves is the standard one all along the interval.
-/

open AlgebraicTopology Set Topology TopManifold

noncomputable section

namespace FiniteTypeFoundations

open LocalDegree

/-- The product has the standard orientation of three-space all along the interval over the patch
of the square: the surface, oriented by the third axis, followed by the interval.  So the
parametrisation keeps the orientation at the bottom end also, the model having there the opposite
of the orientation of the surface. -/
theorem Cobordism.identity_orientation_standard (g : ℕ) :
    ∃ (φ : Space → (Cobordism.identity g).carrier)
      (hφ : ContinuousOn φ {q | q 0 ∈ Ioo (-1) 1 ∧ q 1 ∈ Ioo (1 / 2) 1 ∧ q 2 ∈ Ioc (-1) 1}),
      ∀ q : Space, q 0 ∈ Ioo (-1) 1 → q 1 ∈ Ioo (1 / 2) 1 → q 2 ∈ Ioo (-1) 1 →
        (((φ q).1 : Space) = !₂[q 0, q 1, 0] ∧ ((φ q).2 : ℝ) = q 2) ∧
        ∃ h : φ q ∈ manifoldInterior 3 (Cobordism.identity g).carrier,
          HasSimplexClass hφ (φ q) spaceOrientation
            ((homologyAlong.map ℤ
              (Subtype.val : manifoldInterior 3 (Cobordism.identity g).carrier → _)
              continuous_subtype_val Subtype.val_injective ⟨φ q, h⟩ 3).hom
              ((Cobordism.identity g).orientation.toFun ⟨φ q, h⟩).val) := by
  let D : Set Space := {q | q 0 ∈ Ioo (-1) 1 ∧ q 1 ∈ Ioo (1 / 2) 1 ∧ q 2 ∈ Ioc (-1) 1}
  let W : Set Space := {q | q 0 ∈ Ioo (-1) 1 ∧ q 1 ∈ Ioo (1 / 2) 1 ∧ q 2 ∈ Ioo (-1) 1}
  have hflat : ∀ q ∈ D, (!₂[q 0, q 1, 0] : Space) ∈ standardSurface g := fun q hq => by
    refine ⟨by simpa using (abs_lt.2 ⟨hq.1.1, hq.1.2⟩).le, ?_, by simp, Or.inl ⟨by simp, fun i => ?_⟩⟩
    · simpa [abs_le] using And.intro (by linarith [hq.2.1.1] : (-1 : ℝ) ≤ q 1) hq.2.1.2.le
    · refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
      simpa using (by nlinarith [hq.2.1.1] : ((1 : ℝ) / 12) ^ 2 ≤ q 1 ^ 2)
  classical
  let φ : Space → standardSurface g × Icc (-1 : ℝ) 1 := fun q =>
    (if h : q ∈ D then ⟨_, hflat q h⟩ else surfaceBasepoint g, projIcc (-1) 1 (by norm_num) (q 2))
  have hφ1 : ∀ q ∈ D, ((φ q).1 : Space) = !₂[q 0, q 1, 0] := fun q hq => by simp [φ, hq]
  have hφ2 : ∀ q ∈ D, ((φ q).2 : ℝ) = q 2 := fun q hq =>
    congrArg Subtype.val (projIcc_of_mem (by norm_num) ⟨hq.2.2.1.le, hq.2.2.2⟩)
  have hφc : ContinuousOn φ D := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.prodMk ?_ (continuous_projIcc.comp
      ((continuous_coord 2).comp continuous_subtype_val))
    refine continuous_induced_rng.2 ?_
    have e : Subtype.val ∘ (fun q : D => (φ q).1) =
        fun q : D => (!₂[(q : Space) 0, (q : Space) 1, 0] : Space) := funext fun q => hφ1 q q.2
    rw [e]
    fun_prop
  -- the images are open and the height and the point of the square are the inverse
  let back : standardSurface g × Icc (-1 : ℝ) 1 → Space := fun z =>
    (z.1 : Space) + (z.2 : ℝ) • vertical
  have hback : ∀ q ∈ D, back (φ q) = q := fun q hq => by
    show ((φ q).1 : Space) + ((φ q).2 : ℝ) • vertical = q
    rw [hφ1 q hq, hφ2 q hq]
    ext i
    fin_cases i <;> simp [vertical]
  have hopen : ∀ (a : ℝ) (S : Set Space), -1 ≤ a → S ⊆ D →
      (∀ q, q ∈ S ↔ q ∈ D ∧ a < q 2) → IsOpenEmbedding (S.domRestrict φ) := by
    intro a S ha hSD hS
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact IsInducing.of_comp (hφc.mono hSD).domRestrict (by fun_prop : Continuous back)
        (by
          have e : back ∘ S.domRestrict φ = Subtype.val := funext fun q => hback q (hSD q.2)
          rw [e]
          exact IsInducing.subtypeVal)
    · exact injOn_iff_injective.1 fun x hx y hy e => by
        rw [← hback x (hSD hx), ← hback y (hSD hy), e]
    · have e : range (S.domRestrict φ) = {z | (z.1 : Space) 0 ∈ Ioo (-1) 1 ∧
          (z.1 : Space) 1 ∈ Ioo (1 / 2) 1 ∧ a < (z.2 : ℝ)} := by
        rw [range_domRestrict]
        ext z
        constructor
        · rintro ⟨q, hq, rfl⟩
          obtain ⟨hqD, hqa⟩ := (hS q).1 hq
          show ((φ q).1 : Space) 0 ∈ _ ∧ ((φ q).1 : Space) 1 ∈ _ ∧ a < ((φ q).2 : ℝ)
          rw [hφ1 q hqD, hφ2 q hqD]
          simpa using And.intro hqD.1 (And.intro hqD.2.1 hqa)
        · rintro ⟨h0, h1, h2⟩
          have hz : (z.1 : Space) 2 = 0 := by
            rcases z.1.2.2.2.2 with ⟨e, -⟩ | ⟨i, e⟩
            · exact e
            · have : (z.1 : Space) 1 ^ 2 ≤ (1 / 12) ^ 2 :=
                e ▸ le_add_of_nonneg_left (sq_nonneg _)
              nlinarith [h1.1]
          have hq : back z ∈ D :=
            ⟨by simpa [back, vertical] using h0, by simpa [back, vertical] using h1,
              by simpa [back, vertical, hz] using And.intro (ha.trans_lt h2) z.2.2.2⟩
          refine ⟨back z, (hS _).2 ⟨hq, by simpa [back, vertical, hz] using h2⟩,
            Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
          · rw [hφ1 _ hq]
            ext i
            fin_cases i <;> simp [back, vertical, hz]
          · rw [hφ2 _ hq]
            simp [back, vertical, hz]
      rw [e]
      have hc1 : Continuous fun z : standardSurface g × Icc (-1 : ℝ) 1 => (z.1 : Space) :=
        continuous_subtype_val.comp continuous_fst
      exact (isOpen_Ioo.preimage ((continuous_coord 0).comp hc1)).inter
        ((isOpen_Ioo.preimage ((continuous_coord 1).comp hc1)).inter
          (isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_snd)))
  have hbox : patchBox ⊆ D := fun q hq => ⟨hq.1, hq.2.1, by linarith [hq.2.2.1], hq.2.2.2⟩
  have hψ : IsPatch (productParam g) φ := by
    refine ⟨hφc.mono hbox, hopen 0 patchBox (by norm_num) hbox fun q =>
      ⟨fun h => ⟨hbox h, h.2.2.1⟩, fun h => ⟨h.1.1, h.1.2.1, h.2, h.1.2.2.2⟩⟩, fun p q h2 hpq => ?_⟩
    have hp : productHeight (p : Space) = 1 := by
      have hm := mem_modelSurface_of_patch (g := g) (f := g) q.2 h2
      rw [hpq]
      rcases hm with (⟨x, hx, e⟩ | hs) | ⟨x, hx, e⟩
      · exact e ▸ productHeight_top hx
      · rw [productHeight_side hs, h2]
      · have := congrArg (fun y : Space => y 2) e
        simp [vertical] at this
        linarith [apply_two_le hx]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [productParam_apply_fst, hp, hφ1 _ (hbox q.2), hpq]
      ext i
      fin_cases i <;> simp [vertical, h2]
    · rw [productParam_apply_snd, hp, hφ2 _ (hbox q.2), h2]
  have hM := (Cobordism.identity g).isTopologicalManifold
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  obtain ⟨ψ, hψ', hc⟩ :=
    preservesBoundaryOrientation_iff.1 (Cobordism.identity g).preservesBoundaryOrientation
  have hW : IsOpen W := (isOpen_Ioo.preimage (continuous_coord 0)).inter
    ((isOpen_Ioo.preimage (continuous_coord 1)).inter (isOpen_Ioo.preimage (continuous_coord 2)))
  have hWc : IsPreconnected W :=
    (((convex_Ioo (-1 : ℝ) 1).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 0)).inter
      (((convex_Ioo (1 / 2 : ℝ) 1).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 1)).inter
        ((convex_Ioo (-1 : ℝ) 1).linear_preimage
          (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 2)))).isPreconnected
  have hWD : W ⊆ D := fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.le⟩
  have hWe : IsOpenEmbedding (W.domRestrict φ) := by
    refine (hopen (-1) D le_rfl subset_rfl fun q => ⟨fun h => ⟨h, h.2.2.1⟩, And.left⟩).comp
      ⟨IsEmbedding.inclusion hWD, ?_⟩
    rw [range_inclusion]
    exact hW.preimage continuous_subtype_val
  have hWI : MapsTo φ W (manifoldInterior 3 (Cobordism.identity g).carrier) := fun q hq =>
    (mem_manifoldInterior_iff_of_embedding hW hWe hq).2
      fun {_} => notMem_boundary_of_mem_source (OpenPartialHomeomorph.refl Space) (mem_univ q)
  have hq₀ := patchInterior_nonempty
  have hat := hψ.carries_of_carries hψ' hM (isFamilyOn_localClass _ hM) hc hq₀
  refine ⟨φ, hφc, fun q h0 h1 h2 => ?_⟩
  have hqW : q ∈ W := ⟨h0, h1, h2⟩
  refine ⟨⟨hφ1 q (hWD hqW), hφ2 q (hWD hqW)⟩, hWI hqW, ?_⟩
  rw [localClass_eq (Cobordism.identity g).orientation ⟨φ q, hWI hqW⟩]
  exact (hasSimplexClass_iff_carries hφc
    (fun x hx y hy e => by rw [← hback x hx, ← hback y hy, e]) hW hWD hqW _).2
    (LocalDegree.carries_of_carries (isFamilyOn_spaceClass.mono hW (subset_univ _))
      (isFamilyOn_localClass _ hM) hWc hWe hWI
      ⟨hq₀.1, hq₀.2.1, by linarith [hq₀.2.2.1], hq₀.2.2.2⟩ hat hqW)

end FiniteTypeFoundations

end
