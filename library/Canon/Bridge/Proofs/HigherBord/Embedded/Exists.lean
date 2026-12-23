import Canon.Bridge.Proofs.HigherBord.Embedded.Functor
import Canon.Bridge.Proofs.HigherBord.Embedded.SlabExists
import Canon.Lemmas.Bordism.Higher.EmbeddedCopies
import Canon.Lemmas.Manifold.ConnectedSum.Interior

/-!
# Every object and every arrow is read off between midpoints

Every object of the bordisms in one direction has a closed manifold embedded as its fibre over the
midpoint, and every morphism whose two midpoints differ has a bordism embedded as its slab, with
any given embeddings of its ends.

## Main results

* `HigherBord.IsRestrictedTo.exists_isEmbeddedClosedManifold`.
* `HigherBord.IsRestrictedTo.exists_isEmbeddedBordism`.
-/

open CategoryTheory Simplicial Opposite Set Function
open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

open Canon.Bordism (IsMidSlice IsSlabEmbedding)

variable {k n : ℕ} {K : (Fin (1 + 0) → SimplexCategory)ᵒᵖ}
  {p : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌}

/-- The slice at the midpoint of an element with the restricted manifold and the same midpoint is
a closed manifold embedded as the fibre over the midpoint. -/
theorem PBordGamma.exists_isEmbeddedClosedManifold_of_isMidSlice
    {x : ((Canon.Bordism.segalSpaceOne k) _⦋0⦌) _⦋0⦌} {X : Canon.ClosedManifold k}
    {e : X.carrier → ℕ → ℝ} (h : IsMidSlice x X e)
    (hc : Canon.Bordism.BordismFamilyOfDim.midTime (d := k) x =
      PBordGamma.midpoint p (Fin.addNat 0 0) 0)
    (hx : Canon.Bordism.BordismFamilyOfDim.part (n := 1) (D := k + 1) x 0 =
      restrictStd (PBordGamma.total p 0)) :
    ∃ (M : Unoriented.BordismB.ClosedManifold k) (j : M.carrier → TotalInf (1 + 0) 0),
      PBordGamma.IsEmbeddedClosedManifold p M j := by
  obtain ⟨⟨r, hr, he⟩, hrange⟩ := h
  rw [hc, hx] at hrange
  set c := PBordGamma.midpoint p (Fin.addNat 0 0) 0
  let j' : X.carrier → (Fin r → ℝ) × (Fin (1 + 0) → ℝ) := fun m ↦ (fun i ↦ e m i, fun _ ↦ c)
  let v : ExtSimplex 0 := ExtSimplex.vertex 0
  have hj : ∀ m, Total.toInf ((j' m).1, (j' m).2, v) = (e m, (fun _ ↦ c), v) := fun m ↦ by
    refine Prod.ext (funext fun i ↦ ?_) rfl
    by_cases hi : i < r
    · simp [Total.toInf, extendZero, j', hi]
    · simp [Total.toInf, extendZero, j', hi, hr m i (not_lt.1 hi)]
  have hs : ContMDiff (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + 0) → ℝ)) ∞ j' :=
    he.contMDiff.prodMk_space contMDiff_const
  refine ⟨.ofOther X, fun m ↦ (e m, (fun _ ↦ c), v), r, j',
    hs, fun a b hab ↦ he.isEmbedding.injective
      (congrArg Prod.fst hab), fun m ↦ ?_, fun m ↦ (hj m).symm, ?_⟩
  · refine Canon.Bordism.injective_mfderiv_of_comp
      ((hs m).mdifferentiableAt (by simp))
      (φ := Prod.fst) differentiableAt_fst (Filter.Eventually.of_forall fun _ ↦ rfl) ?_
    exact (he.isImmersion.isImmersionAt m).mfderiv_injective (by simp)
  · ext y
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨mem_restrictStd_vertex.1 (hrange.le (mem_range_self m)), rfl⟩
    · rintro ⟨hy, hyc⟩
      obtain ⟨a, t, s⟩ := y
      obtain rfl : t = fun _ ↦ c := funext fun i ↦ by
        obtain rfl : i = Fin.addNat 0 0 := Subsingleton.elim (α := Fin 1) _ _
        exact hyc
      obtain rfl : s = ExtSimplex.vertex 0 := ExtSimplex.ext <| funext fun i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
        simpa [ExtSimplex.vertex] using s.2
      obtain ⟨m, rfl⟩ := hrange.ge (mem_restrictStd_vertex.2 hy)
      exact ⟨m, rfl⟩

/-- The slice of an object at the midpoint of its interval is a closed manifold. -/
theorem exists_isMidSlice (x : ((Canon.Bordism.segalSpaceOne k) _⦋0⦌) _⦋0⦌) :
    ∃ (X : Canon.ClosedManifold k) (e : X.carrier → ℕ → ℝ), IsMidSlice x X e := by
  let v : Canon.Bordism.BordismFamilyOfDim (k + 1) 1 1 (Canon.Bordism.stepIndex ⦋0⦌) 0 := x
  obtain ⟨X, e, he, hprod⟩ :=
    Canon.Bordism.BordismFamilyOfDim.exists_isThickening_contraction v rfl
  refine ⟨X, e, he, Set.ext fun a ↦ ?_⟩
  let q : Canon.Bordism.Point 1 0 :=
    ((a, fun _ ↦ v.midTime), (default : Canon.TopologicalSimplex 0))
  have hbox : Canon.Bordism.timeParam q ∈ v.intervals.box :=
    (Canon.Bordism.BordismFamilyOfDim.mem_box_iff v).2
      (Canon.Bordism.BordismFamilyOfDim.midTime_mem v)
  have h := Set.ext_iff.1 hprod q
  rw [Canon.Bordism.BordismFamilyOfDim.mem_part_reindex_contraction v rfl,
    Canon.Bordism.BordismFamilyOfDim.intervals_reindex_contraction v rfl] at h
  show a ∈ range e ↔ ((a, fun _ ↦ v.midTime), stdSimplex.vertex 0) ∈ v.part 0
  rw [Subsingleton.elim (stdSimplex.vertex 0) (default : Canon.TopologicalSimplex 0)]
  constructor
  · intro ha
    simpa [Canon.Bordism.BordismFamilyOfDim.drawnTime, q] using (h.2 ⟨hbox, ha⟩).2
  · intro ha
    exact (h.1 ⟨Canon.Bordism.BordismFamilyOfDim.midTime_mem v,
      by simpa [Canon.Bordism.BordismFamilyOfDim.drawnTime, q] using ha⟩).2

/-- An object with the restricted manifold and the same midpoint gives a closed manifold embedded
as the fibre over the midpoint. -/
theorem IsRestrictedTo.exists_isEmbeddedClosedManifold (hn : n = k + 1)
    {x : (((Canon.PBordOfDim n 1).segalSpaces.obj (Canon.SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌}
    (h : IsRestrictedTo (n := n) x p) :
    ∃ (M : Unoriented.BordismB.ClosedManifold k) (j : M.carrier → TotalInf (1 + 0) 0),
      PBordGamma.IsEmbeddedClosedManifold p M j := by
  subst hn
  obtain ⟨hx, hc, -⟩ := h
  obtain ⟨X, e, he⟩ := exists_isMidSlice x
  refine PBordGamma.exists_isEmbeddedClosedManifold_of_isMidSlice he ?_ hx
  rw [← hc]
  show (_ + _) / 2 = (_ + _) / 2
  rw [Canon.Bordism.eq_vertex_zero default]
  rfl

/-- A bordism of the other part of the library embedded onto the slab of an element with the restricted
manifold and the same midpoints is embedded between the midpoints. -/
theorem PBordGamma.exists_isEmbeddedBordism_of_isSlabEmbedding
    {M N : Unoriented.BordismB.ClosedManifold k}
    (W : Canon.UnorientedBordism M.toOther N.toOther)
    {v : Canon.Bordism.BordismFamilyOfDim (k + 1) 1 1 (Canon.Bordism.stepIndex ⦋1⦌)
      (⦋0⦌ : SimplexCategory).len}
    {e₀ : M.carrier → ℕ → ℝ} {e₁ : N.carrier → ℕ → ℝ} {ι : W.carrier → (ℕ → ℝ) × ℝ}
    (hι : IsSlabEmbedding W v e₀ e₁ ι)
    (h₀ : range e₀ = {a | ((a, fun _ ↦ Canon.Bordism.midOf v 0), stdSimplex.vertex 0) ∈ v.part 0})
    (h₁ : range e₁ = {a | ((a, fun _ ↦ Canon.Bordism.midOf v 1), stdSimplex.vertex 0) ∈ v.part 0})
    (hc₀ : Canon.Bordism.midOf v 0 = PBordGamma.midpoint p (Fin.addNat 0 0) 0)
    (hc₁ : Canon.Bordism.midOf v 1 = PBordGamma.midpoint p (Fin.addNat 0 0) (Fin.last _))
    (hv : v.part 0 = restrictStd (PBordGamma.total p 0))
    (hne : PBordGamma.midpoint p (Fin.addNat 0 0) 0 ≠
      PBordGamma.midpoint p (Fin.addNat 0 0) (Fin.last _)) :
    ∃ (W : Unoriented.BordismB M N) (J : W.carrier → TotalInf (1 + 0) 0),
      PBordGamma.IsEmbeddedBordism p (Fin.addNat 0 0) (PBordGamma.midpoint p (Fin.addNat 0 0) 0)
          (PBordGamma.midpoint p (Fin.addNat 0 0) (Fin.last _)) W J ∧
        J ∘ W.inEnd = (fun x ↦ (e₀ x, (fun _ ↦ PBordGamma.midpoint p (Fin.addNat 0 0) 0),
          ExtSimplex.vertex 0)) ∧
        J ∘ W.outEnd = (fun y ↦ (e₁ y,
          (fun _ ↦ PBordGamma.midpoint p (Fin.addNat 0 0) (Fin.last _)),
          ExtSimplex.vertex 0)) := by
  obtain ⟨⟨r, hi⟩, hinj, hrange, hin, hout⟩ := hι
  let φ := Unoriented.BordismB.ofOtherDiffeomorph W
  let v₀ : ExtSimplex 0 := ExtSimplex.vertex 0
  let J : (Unoriented.BordismB.ofOther W).carrier → TotalInf (1 + 0) 0 := fun w ↦
    ((ι (φ.symm w)).1, (fun _ ↦ (ι (φ.symm w)).2), v₀)
  let L : (Fin r → ℝ) × ℝ →L[ℝ] (Fin r → ℝ) × (Fin (1 + 0) → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.snd ℝ _ _)
  have hL : Injective L := fun a b hab ↦
    Prod.ext (congrArg Prod.fst hab :) (congrFun (congrArg Prod.snd hab) 0 :)
  let J' : (Unoriented.BordismB.ofOther W).carrier → (Fin r → ℝ) × (Fin (1 + 0) → ℝ) :=
    L ∘ (Canon.Bordism.truncate r ∘ ι) ∘ φ.symm
  have hJ : ∀ w, J w = Total.toInf ((J' w).1, (J' w).2, v₀) := fun w ↦ by
    refine Prod.ext (funext fun i ↦ ?_) rfl
    by_cases hir : i < r
    · simp [Total.toInf, extendZero, J, J', L, Canon.Bordism.truncate, hir]
    · simp [Total.toInf, extendZero, J, J', L, hir, hi.eq_zero _ i (not_lt.1 hir)]
  have hφ := φ.symm.contMDiff
  have hcoll : ∀ x, φ.symm ((Unoriented.BordismB.ofOther W).inEnd x) = W.inCollar (x, 0) :=
    fun x ↦ φ.toEquiv.symm_apply_eq.2
      (congrArg (fun t ↦ φ (W.inCollar (x, t))) halfLineMk_zero_eq)
  have hcoll' : ∀ y, φ.symm ((Unoriented.BordismB.ofOther W).outEnd y) = W.outCollar (y, 0) :=
    fun y ↦ φ.toEquiv.symm_apply_eq.2
      (congrArg (fun t ↦ φ (W.outCollar (y, t))) halfLineMk_zero_eq)
  have hein : J ∘ (Unoriented.BordismB.ofOther W).inEnd =
      fun x ↦ (e₀ x, (fun _ ↦ PBordGamma.midpoint p (Fin.addNat 0 0) 0), v₀) :=
    funext fun x ↦ by simp only [comp_apply, J, hcoll, hin, hc₀]
  have heout : J ∘ (Unoriented.BordismB.ofOther W).outEnd =
      fun y ↦ (e₁ y, (fun _ ↦ PBordGamma.midpoint p (Fin.addNat 0 0) (Fin.last _)), v₀) :=
    funext fun y ↦ by simp only [comp_apply, J, hcoll', hout, hc₁]
  have hy : ∀ y : TotalInf (1 + 0) 0, y = (y.1, (fun _ ↦ y.2.1 (Fin.addNat 0 0)), v₀) :=
    fun y ↦ Prod.ext rfl (Prod.ext
      (funext fun i ↦ congrArg y.2.1 (Subsingleton.elim (α := Fin 1) i _))
      (ExtSimplex.ext <| funext fun i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
        simpa [v₀, ExtSimplex.vertex] using y.2.2.2))
  have hend : ∀ {X : Type} (e : X → ℕ → ℝ) (c : ℝ),
      range e = {a | ((a, fun _ ↦ c), stdSimplex.vertex 0) ∈ restrictStd (PBordGamma.total p 0)} →
        range (fun x ↦ ((e x, (fun _ ↦ c), v₀) : TotalInf (1 + 0) 0)) =
          PBordGamma.total p 0 ∩ {y | y.2.1 (Fin.addNat 0 0) = c} := fun e c he ↦ by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨mem_restrictStd_vertex.1 (he.le (mem_range_self x)), rfl⟩
    · rintro ⟨hyp, rfl⟩
      obtain ⟨x, hx⟩ := he.ge (show y.1 ∈ _ from mem_restrictStd_vertex.2 (hy y ▸ hyp))
      exact ⟨x, (congrArg (fun a ↦ (a, (fun _ ↦ y.2.1 (Fin.addNat 0 0)), v₀)) hx).trans
        (hy y).symm⟩
  refine ⟨Unoriented.BordismB.ofOther W, J, ⟨PBordGamma.midpoint_lt_and_exists_cutInterval hne, r,
    J', L.contMDiff.comp (hi.contMDiff.comp hφ), fun a b hab ↦ φ.symm.injective (hinj ?_),
    fun w ↦ ?_, hJ, ?_, ?_, ?_⟩, hein, heout⟩
  · refine Prod.ext (funext fun i ↦ ?_) (congrArg Prod.snd (hL hab) :)
    by_cases hir : i < r
    · exact congrFun (congrArg Prod.fst (hL hab)) ⟨i, hir⟩
    · rw [hi.eq_zero _ i (not_lt.1 hir), hi.eq_zero _ i (not_lt.1 hir)]
  · rw [mfderiv_comp w L.mdifferentiableAt ((hi.contMDiff.comp hφ).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, L.fderiv, mfderiv_comp w (hi.contMDiff.mdifferentiableAt (by simp))
        (hφ.mdifferentiableAt (by simp))]
    exact hL.comp ((hi.injective_mfderiv _).comp
      (φ.symm.mfderivToContinuousLinearEquiv (by simp) w).injective)
  · rw [hc₀, hc₁, hv] at hrange
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨ht, hq⟩ := hrange.le (mem_range_self (φ.symm w))
      exact ⟨mem_restrictStd_vertex.1 hq, ht⟩
    · rintro ⟨hyp, ht⟩
      obtain ⟨w, hw⟩ := hrange.ge (show (y.1, y.2.1 (Fin.addNat 0 0)) ∈ _ from
        ⟨ht, mem_restrictStd_vertex.2 (hy y ▸ hyp)⟩)
      refine ⟨φ w, ?_⟩
      simp only [J, Diffeomorph.symm_apply_apply, hw]
      exact (hy y).symm
  · rw [hc₀, hv] at h₀
    rw [hein]
    exact hend e₀ _ h₀
  · rw [hc₁, hv] at h₁
    rw [heout]
    exact hend e₁ _ h₁

/-- The embedding of a closed manifold onto the fibre over the midpoint is determined by its
positions. -/
theorem PBordGamma.IsEmbeddedClosedManifold.eq_apply {M : Unoriented.BordismB.ClosedManifold k}
    {j : M.carrier → TotalInf (1 + 0) 0} (h : PBordGamma.IsEmbeddedClosedManifold p M j) :
    j = fun x ↦ ((j x).1, (fun _ ↦ PBordGamma.midpoint p (Fin.addNat 0 0) 0),
      ExtSimplex.vertex 0) := by
  obtain ⟨r, j', -, -, -, hj, hrange⟩ := h
  funext x
  obtain ⟨-, hm⟩ := hrange.le (mem_range_self x)
  refine Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) ?_)
  · obtain rfl : i = Fin.addNat 0 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hm
  · rw [hj x]
    rfl

/-- An arrow whose midpoints differ, with the restricted manifold and the same midpoints, gives a
bordism embedded between the midpoints, with the ends embedded as given. -/
theorem IsRestrictedTo.exists_isEmbeddedBordism (hn : n = k + 1)
    {v : (((Canon.PBordOfDim n 1).segalSpaces.obj (Canon.SegalGamma.mk 1)) _⦋1⦌) _⦋0⦌}
    (h : IsRestrictedTo (n := n) v p) {K₀ K₁ : (Fin (1 + 0) → SimplexCategory)ᵒᵖ}
    {p₀ : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K₀) _⦋0⦌}
    {p₁ : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K₁) _⦋0⦌}
    {M N : Unoriented.BordismB.ClosedManifold k} {j₀ : M.carrier → TotalInf (1 + 0) 0}
    {j₁ : N.carrier → TotalInf (1 + 0) 0}
    (r₀ : IsRestrictedTo (n := n) ((((Canon.PBordOfDim n 1).segalSpaces.obj
      (Canon.SegalGamma.mk 1)).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) v) p₀)
    (h₀ : PBordGamma.IsEmbeddedClosedManifold p₀ M j₀)
    (r₁ : IsRestrictedTo (n := n) ((((Canon.PBordOfDim n 1).segalSpaces.obj
      (Canon.SegalGamma.mk 1)).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) v) p₁)
    (h₁ : PBordGamma.IsEmbeddedClosedManifold p₁ N j₁)
    (hne : PBordGamma.midpoint p (Fin.addNat 0 0) 0 ≠
      PBordGamma.midpoint p (Fin.addNat 0 0) (Fin.last _)) :
    ∃ (W : Unoriented.BordismB M N) (J : W.carrier → TotalInf (1 + 0) 0),
      PBordGamma.IsEmbeddedBordism p (Fin.addNat 0 0) (PBordGamma.midpoint p (Fin.addNat 0 0) 0)
          (PBordGamma.midpoint p (Fin.addNat 0 0) (Fin.last _)) W J ∧
        J ∘ W.inEnd = j₀ ∧ J ∘ W.outEnd = j₁ := by
  subst hn
  obtain ⟨hv, hc₀, hc₁⟩ := h
  have hmid : ∀ {K' : (Fin (1 + 0) → SimplexCategory)ᵒᵖ}
      {p' : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K') _⦋0⦌}
      {x : ((Canon.Bordism.segalSpaceOne k) _⦋0⦌) _⦋0⦌},
      IsRestrictedTo (n := k + 1) x p' → Canon.Bordism.BordismFamilyOfDim.midTime (d := k) x =
        PBordGamma.midpoint p' (Fin.addNat 0 0) 0 := fun ⟨_, hc, _⟩ ↦ by
    rw [← hc]
    show (_ + _) / 2 = (_ + _) / 2
    rw [Canon.Bordism.eq_vertex_zero default]
    rfl
  have s₀ := h₀.isMidSlice (hmid r₀) r₀.1
  have s₁ := h₁.isMidSlice (hmid r₁) r₁.1
  have hlt : Canon.Bordism.midOf v 0 < Canon.Bordism.midOf v 1 :=
    lt_of_le_of_ne Canon.Bordism.midOf_zero_le_one fun he ↦
      hne (hc₀.symm.trans (he.trans hc₁))
  obtain ⟨W, ι, hι⟩ := Canon.Bordism.exists_isSlabEmbedding (M := ⟨M.toOther⟩) (N := ⟨N.toOther⟩)
    s₀ s₁ hlt
  obtain ⟨W', J, hW, hin, hout⟩ := PBordGamma.exists_isEmbeddedBordism_of_isSlabEmbedding W hι
    s₀.range_eq_midOf s₁.range_eq_midOf hc₀ hc₁ hv hne
  have e₀ : PBordGamma.midpoint p₀ (Fin.addNat 0 0) 0 =
      PBordGamma.midpoint p (Fin.addNat 0 0) 0 :=
    (hmid r₀).symm.trans ((Canon.Bordism.midTime_vertexMap v 0).trans hc₀)
  have e₁ : PBordGamma.midpoint p₁ (Fin.addNat 0 0) 0 =
      PBordGamma.midpoint p (Fin.addNat 0 0) (Fin.last _) :=
    (hmid r₁).symm.trans ((Canon.Bordism.midTime_vertexMap v 1).trans hc₁)
  exact ⟨W', J, hW, hin.trans (e₀ ▸ h₀.eq_apply.symm), hout.trans (e₁ ▸ h₁.eq_apply.symm)⟩

end HigherBord
