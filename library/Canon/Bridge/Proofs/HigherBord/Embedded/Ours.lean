import Canon.Bordism.Higher.Comparison
import Canon.Bridge.Proofs.Bordism.Unoriented.CollarModel
import Canon.Bridge.Proofs.HigherBord.Embedded.SlabCarried
import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Restriction
import Canon.Lemmas.Bordism.Higher.EmbeddedCopies

/-!
# Embedded closed manifolds and bordisms, restricted to topological simplices

A closed manifold embedded as the fibre of a vertex of the tuples of bordisms over the midpoint of
its interval is embedded onto the slice at the midpoint of an element with the restricted manifold
and the same midpoint, and a bordism embedded between two midpoints onto the slab between them.

## Main results

* `HigherBord.PBordGamma.IsEmbeddedClosedManifold.isMidSlice`.
* `HigherBord.PBordGamma.IsEmbeddedBordism.isSlabEmbedding`.
-/

open CategoryTheory Simplicial Opposite Set Function
open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

open Canon.Bordism (IsMidSlice IsSlabEmbedding)

variable {k : ℕ}

/-- The zero of the half line is its point of coordinate zero. -/
theorem halfLineMk_zero_eq : Manifold.halfLineMk 0 = (0 : EuclideanHalfSpace 1) := by
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  fin_cases i
  simp [Manifold.halfLineMk]
  rfl

/-- The vertex of the topological simplex is that of the extended one. -/
theorem stdToExt_vertex_zero :
    stdToExt (stdSimplex.vertex 0 : Canon.TopologicalSimplex 0) = ExtSimplex.vertex 0 :=
  ExtSimplex.ext <| funext fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    simp [stdToExt, ExtSimplex.vertex]

/-- A point of the restriction of a set, at the vertex. -/
theorem mem_restrictStd_vertex {A : Set (TotalInf 1 0)} {a : ℕ → ℝ} {t : Fin 1 → ℝ} :
    ((a, t), stdSimplex.vertex 0) ∈ restrictStd A ↔ (a, t, ExtSimplex.vertex 0) ∈ A := by
  show (a, t, stdToExt _) ∈ A ↔ _
  rw [stdToExt_vertex_zero]

/-- The incoming end is the zero section of the collar of the other part of the library. -/
theorem toOtherPoint_inEnd {M N : Unoriented.BordismB.ClosedManifold k}
    (W : Unoriented.BordismB M N) (x : M.carrier) :
    W.toOtherPoint (W.inEnd x) = W.toOther.inCollar (x, 0) :=
  (W.toOtherPoint_inCollar _).trans (congrArg (fun t ↦ W.toOther.inCollar (x, t))
    halfLineMk_zero_eq)

/-- The outgoing end is the zero section of the collar of the other part of the library. -/
theorem toOtherPoint_outEnd {M N : Unoriented.BordismB.ClosedManifold k}
    (W : Unoriented.BordismB M N) (y : N.carrier) :
    W.toOtherPoint (W.outEnd y) = W.toOther.outCollar (y, 0) :=
  (W.toOtherPoint_outCollar _).trans (congrArg (fun t ↦ W.toOther.outCollar (y, t))
    halfLineMk_zero_eq)

/-- A closed manifold embedded as the fibre over the midpoint is embedded onto the slice at the
midpoint of an element with the restricted manifold and the same midpoint. -/
theorem PBordGamma.IsEmbeddedClosedManifold.isMidSlice
    {K : (Fin (1 + 0) → SimplexCategory)ᵒᵖ}
    {p : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌}
    {M : Unoriented.BordismB.ClosedManifold k} {j : M.carrier → TotalInf (1 + 0) 0}
    (h : PBordGamma.IsEmbeddedClosedManifold p M j)
    {x : ((Canon.Bordism.segalSpaceOne k) _⦋0⦌) _⦋0⦌}
    (hc : Canon.Bordism.BordismFamilyOfDim.midTime (d := k) x =
      PBordGamma.midpoint p (Fin.addNat 0 0) 0)
    (hx : Canon.Bordism.BordismFamilyOfDim.part (n := 1) (D := k + 1) x 0 =
      restrictStd (PBordGamma.total p 0)) :
    IsMidSlice x M.toOther fun m ↦ (j m).1 := by
  obtain ⟨r, j', hs, hi, hd, hj, hrange⟩ := h
  set c := PBordGamma.midpoint p (Fin.addNat 0 0) 0
  have hmem : ∀ m, j m ∈ PBordGamma.total p 0 ∧ ((j' m).2 : Fin 1 → ℝ) = fun _ ↦ c := fun m ↦ by
    obtain ⟨hm, hm'⟩ := hrange.le (mem_range_self m)
    refine ⟨hm, funext fun i ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    replace hm' : (j m).2.1 (Fin.addNat 0 0) = c := hm'
    rw [hj] at hm'
    exact hm'
  have hfst : ContMDiff (𝓡 k) 𝓘(ℝ, Fin r → ℝ) ∞ fun m ↦ (j' m).1 :=
    ((contMDiff_prod_module_iff _).1 hs).1
  have he : Canon.Bordism.IsEmbeddingFamily (M := M.toOther)
      fun (_ : Canon.TopologicalSimplex 0) m ↦ (j m).1 := by
    refine ⟨0, r, fun q ↦ (j' q.2).1, fun _ ↦ 0, hfst.comp contMDiff_snd, continuous_const,
      fun s m ↦ ?_, fun s ↦ ⟨fun a b hab ↦ hi (Prod.ext hab ?_), fun m ↦ ?_⟩⟩
    · show (j m).1 = _
      rw [hj]
      exact funext fun i ↦ rfl
    · exact (hmem a).2.trans (hmem b).2.symm
    · refine Canon.Bordism.injective_mfderiv_of_comp ((hfst m).mdifferentiableAt (by simp))
        (φ := fun y : Fin r → ℝ ↦ (y, fun _ : Fin (1 + 0) ↦ c)) (by fun_prop)
        (Filter.Eventually.of_forall fun m ↦
          show ((j' m).1, fun _ ↦ c) = j' m from Prod.ext rfl (hmem m).2.symm) (hd m)
  refine ⟨he.exists_isSmoothEmbedding (stdSimplex.vertex 0), ?_⟩
  rw [hc, hx]
  ext a
  refine Iff.trans ?_ mem_restrictStd_vertex.symm
  constructor
  · rintro ⟨m, rfl⟩
    have hm := (hmem m).1
    show ((j m).1, (fun _ ↦ c), ExtSimplex.vertex 0) ∈ PBordGamma.total p 0
    rw [hj] at hm ⊢
    rwa [show Total.toInf ((j' m).1, (j' m).2, ExtSimplex.vertex 0) =
      (extendZero r (j' m).1, (fun _ ↦ c), ExtSimplex.vertex 0) from
        Prod.ext rfl (Prod.ext (hmem m).2 rfl)] at hm
  · intro ha
    obtain ⟨m, hm⟩ := hrange.ge (show (a, (fun _ ↦ c), ExtSimplex.vertex 0) ∈
      PBordGamma.total p 0 ∩ {y | y.2.1 (Fin.addNat 0 0) = c} from ⟨ha, rfl⟩)
    exact ⟨m, congrArg Prod.fst hm⟩

/-- A bordism embedded between the midpoints is embedded onto the slab between the midpoints of an
element with the restricted manifold and the same midpoints. -/
theorem PBordGamma.IsEmbeddedBordism.isSlabEmbedding
    {K : (Fin (1 + 0) → SimplexCategory)ᵒᵖ}
    {q : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌}
    {M N : Unoriented.BordismB.ClosedManifold k} {W : Unoriented.BordismB M N}
    {J : W.carrier → TotalInf (1 + 0) 0}
    (h : PBordGamma.IsEmbeddedBordism q (Fin.addNat 0 0) (PBordGamma.midpoint q (Fin.addNat 0 0) 0)
      (PBordGamma.midpoint q (Fin.addNat 0 0) (Fin.last _)) W J)
    {v : Canon.Bordism.BordismFamilyOfDim (k + 1) 1 1 (Canon.Bordism.stepIndex ⦋1⦌)
      (⦋0⦌ : SimplexCategory).len}
    (hc₀ : Canon.Bordism.midOf v 0 = PBordGamma.midpoint q (Fin.addNat 0 0) 0)
    (hc₁ : Canon.Bordism.midOf v 1 = PBordGamma.midpoint q (Fin.addNat 0 0) (Fin.last _))
    (hv : v.part 0 = restrictStd (PBordGamma.total q 0)) :
    IsSlabEmbedding W.toOther v (fun x ↦ (J (W.inEnd x)).1) (fun y ↦ (J (W.outEnd y)).1)
      fun w ↦ ((J (W.toOtherPoint.symm w)).1, (J (W.toOtherPoint.symm w)).2.1 0) := by
  obtain ⟨-, r, J', hs, hi, hd, hJ, hrange, hrin, hrout⟩ := h
  let L : (Fin r → ℝ) × (Fin (1 + 0) → ℝ) →L[ℝ] (Fin r → ℝ) × ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _))
  have hL : Injective L := fun a b hab ↦ by
    refine Prod.ext (congrArg Prod.fst hab :) (funext fun i ↦ ?_)
    rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0]
    exact (congrArg Prod.snd hab :)
  have htrunc : ∀ w, Canon.Bordism.truncate r ((J w).1, (J w).2.1 0) = L (J' w) := fun w ↦ by
    rw [hJ]
    refine Prod.ext (funext fun i ↦ ?_) rfl
    simp [Canon.Bordism.truncate, Total.toInf, extendZero, L]
  have hsymm := W.toOtherDiffeomorph.symm.contMDiff
  refine
    { exists_immersed := ⟨r, fun w i hi ↦ ?_, ?_, fun w ↦ ?_⟩
      injective := fun a b hab ↦ ?_
      range_eq := ?_
      apply_in := fun x ↦ ?_
      apply_out := fun y ↦ ?_ }
  · rw [hJ]
    exact dif_neg (not_lt.2 hi)
  · exact (L.contMDiff.comp (hs.comp hsymm)).congr fun w ↦ htrunc _
  · rw [show (Canon.Bordism.truncate r ∘ fun w ↦ ((J (W.toOtherPoint.symm w)).1,
        (J (W.toOtherPoint.symm w)).2.1 0)) = L ∘ J' ∘ W.toOtherDiffeomorph.symm from
      funext fun w ↦ htrunc _]
    rw [mfderiv_comp w L.mdifferentiableAt ((hs.comp hsymm).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, L.fderiv, mfderiv_comp w (hs.mdifferentiableAt (by simp))
        (hsymm.mdifferentiableAt (by simp))]
    exact hL.comp ((hd _).comp
      (W.toOtherDiffeomorph.symm.mfderivToContinuousLinearEquiv (by simp) w).injective)
  · refine W.toOtherPoint.symm.injective (hi (hL ?_))
    rw [← htrunc, ← htrunc]
    exact congrArg _ hab
  · rw [hc₀, hc₁, hv]
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨hm, hl, hu⟩ := hrange.le (mem_range_self (W.toOtherPoint.symm w))
      refine ⟨⟨hl, hu⟩, mem_restrictStd_vertex.2 ?_⟩
      show ((J (W.toOtherPoint.symm w)).1, (fun _ ↦ (J (W.toOtherPoint.symm w)).2.1 0),
        ExtSimplex.vertex 0) ∈ PBordGamma.total q 0
      rw [hJ] at hm ⊢
      convert hm using 2
      refine Prod.ext (funext fun i ↦ ?_) rfl
      rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0]
    · rintro ⟨ht, hy⟩
      obtain ⟨w, hw⟩ := hrange.ge (show (y.1, (fun _ ↦ y.2), ExtSimplex.vertex 0) ∈ _ from
        ⟨mem_restrictStd_vertex.1 hy, ht⟩)
      refine ⟨W.toOtherPoint w, ?_⟩
      simp only [Equiv.symm_apply_apply, hw]
  · rw [← toOtherPoint_inEnd, hc₀]
    simp only [Equiv.symm_apply_apply]
    exact Prod.ext rfl (hrin.le ⟨x, rfl⟩).2
  · rw [← toOtherPoint_outEnd, hc₁]
    simp only [Equiv.symm_apply_apply]
    exact Prod.ext rfl (hrout.le ⟨y, rfl⟩).2

end HigherBord
