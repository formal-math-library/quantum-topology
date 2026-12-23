import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Resolution
import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowRight
import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowSplit
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Split

/-!
# A loop round a point resolved into windows

Beside a strand a small loop round a point and the strand are parallel strands, away from the
point.  There they are the sum, over simple colours and dual bases, of two vertices joined by one
strand, and every summand is a window of the disc round the point.

## Main results

* `BordismPresentation.StringNets.IsLeftWindow.exists_splitWindow`: a split of the right part.
* `BordismPresentation.StringNets.IsLocalIn.eq_sum_glueLines`: parallel strands in a disc resolved.
* `BordismPresentation.StringNets.IsLocalIn.exists_loop_windows`: the loop resolved into windows.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set TensorCat TensorNetwork StateSum
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe w s v u

section Split

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}
  {a : C × Bool} {j : C}

/-- The legs of the right part in its chart. -/
noncomputable abbrev chartLegs (a : C × Bool) (j : C) : List (Leg C) :=
  [⟨⟨0, 3 / 8⟩, (j, false)⟩, ⟨⟨0, 1 / 12⟩, opposite a⟩, ⟨⟨0, 11 / 12⟩, a⟩,
    ⟨⟨0, 5 / 8⟩, (j, true)⟩]

/-- **A split of the right part is a window**: parallel strands on the right of a graph with the
left of a window are replaced by two vertices joined by one strand. -/
theorem IsLeftWindow.exists_splitWindow (hd : IsEmbeddedDisc σ univ h) (E : ℂ ≃ᵃ[ℝ] ℂ)
    (hdet : 0 < LinearMap.det (E.linear : ℂ →ₗ[ℝ] ℂ))
    (hE : ∀ z, E z = ⟨9 / 16 + 7 / 16 * z.re, z.im⟩) (himg : E '' unitSquare = rightPart)
    (hdE : IsEmbeddedDisc σ U (h ∘ E)) (G₁ : ColouredGraph C σ U)
    (hL : IsLeftWindow G₁.toGraphData h a j) {c : 𝟙_ C ⟶ legsObj (chartLegs a j)}
    (hv : HasValue G₁.toGraphData (h ∘ E) unitSquare (chartLegs a j) c) (r : C)
    (u : 𝟙_ C ⟶ lineObj [(r, false), a, (j, true)])
    (w : 𝟙_ C ⟶ lineObj [(j, false), opposite a, (r, true)]) :
    ∃ Γ : ColouredGraph C σ U, G₁.AgreeOutside Γ.toGraphData (h '' rightPart) ∧
      IsWindow Γ.toGraphData h a (opposite a) j r u w ∧
      HasValue Γ.toGraphData (h ∘ E) unitSquare (chartLegs a j)
        (glueLines [(j, false), opposite a] [(r, true)] [a, (j, true)] w u) := by
  have hI : ∀ z : ℂ, (conj Complex.I * z).re = z.im ∧ (conj Complex.I * z).im = -z.re :=
    fun z => ⟨by simp, by simp⟩
  have hcut : IsCutLegs unitSquare Complex.I (1 / 2)
      [⟨⟨0, 3 / 8⟩, (j, false)⟩, ⟨⟨0, 1 / 12⟩, opposite a⟩] [⟨⟨1 / 7, 1 / 2⟩, (r, true)⟩]
      [⟨⟨0, 11 / 12⟩, a⟩, ⟨⟨0, 5 / 8⟩, (j, true)⟩] := by
    refine isCutLegs_of_midpoint Complex.I_ne_zero (s := ⟨0, 1 / 2⟩) (t := ⟨1, 1 / 2⟩)
      (by rw [unitSquare, interior_box]; constructor <;> norm_num)
      (mem_frontier_box (by norm_num) (by norm_num) (by norm_num))
      (mem_frontier_box (by norm_num) (by norm_num) (by norm_num)) (hI _).1 (hI _).1
      (by rw [(hI _).2, (hI _).2]; norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true, unitSquare, interior_box]
      exact ⟨⟨by norm_num, by norm_num⟩, (hI _).1⟩
    · simp; norm_num
    · simp
    all_goals (simp [cross]; norm_num)
  obtain ⟨Γ, v₁, v₂, hag, hs₁, hs₂, ⟨he₁, hc₁⟩, ⟨he₂, hc₂⟩, -, -, hval⟩ :=
    exists_splitReplace G₁ hdE isPiece_unitSquare (hasLegs_of_hasValue G₁ hdE hv isPiece_unitSquare)
      hcut (z₁ := ⟨1 / 7, 1 / 6⟩) (z₂ := ⟨1 / 7, 5 / 6⟩)
      (by rw [interior_inter, interior_lowerSide Complex.I_ne_zero, unitSquare, interior_box]
          exact ⟨⟨by norm_num, by norm_num⟩, by simp; norm_num⟩)
      (by rw [interior_inter, interior_upperSide Complex.I_ne_zero, unitSquare, interior_box]
          exact ⟨⟨by norm_num, by norm_num⟩, by simp; norm_num⟩)
      w u
  rw [image_comp, himg] at hag
  have hside := hasValue_congr (hasValue_image_affine E hdet hval)
    (L' := sideLegs a j) (by simp [moveLeg, hE]) _ rfl (comp_castLine_heq _ _)
  rw [himg] at hside
  exact ⟨Γ, hag, isWindow_of_split E hdet hE hdE Γ
    (hL.transfer hd G₁ Γ hag (hasLegs_of_hasValue Γ hd hside
      (isPiece_box (by norm_num) le_rfl le_rfl le_rfl))) he₁ hc₁ he₂ hc₂ hs₁ hs₂, hval⟩

end Split

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] {S : Type s} [TopologicalSpace S]
  [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U Q : Set S} {h : ℂ → S} {p : S} {M : Type*} [AddCommGroup M]
  [Module k M] {f : ColouredGraph C σ U → M}

omit [T2Space S] in
/-- **Parallel strands in a disc resolved** by local functions: they are the sum, over simple
colours and dual bases, of two vertices joined by one strand. -/
theorem IsLocalIn.eq_sum_glueLines [IsFusion k C] [Fintype (SimpleClass C)]
    (hf : IsLocalIn k Q f) (hd : IsEmbeddedDisc σ Q h) {G : ColouredGraph C σ U} {a : C × Bool}
    {j : C} {p₁ p₂ p₃ p₄ : ℂ} (hv : HasValue G.toGraphData h unitSquare
      [⟨p₁, (j, false)⟩, ⟨p₂, opposite a⟩, ⟨p₃, a⟩, ⟨p₄, (j, true)⟩]
      (linePairing.cup [a, (j, true)]))
    {ι : SimpleClass C → Type*} [∀ r, Fintype (ι r)]
    (x : ∀ r, ι r → (lineObj [a, (j, true)] ⟶ lineObj [(r.out, true)]))
    (y : ∀ r, ι r → (lineObj [(r.out, true)] ⟶ lineObj [a, (j, true)]))
    (hxy : ∀ r, IsDualPair (tracePairing (scalarTraceForm k) (lineObj [(r.out, true)])
      (lineObj [a, (j, true)])) (y r) (x r)) {Γ : ∀ r, ι r → ColouredGraph C σ U}
    (hΓ : ∀ r t, G.AgreeOutside (Γ r t).toGraphData (h '' unitSquare))
    (hΓv : ∀ r t, HasValue (Γ r t).toGraphData h unitSquare
      [⟨p₁, (j, false)⟩, ⟨p₂, opposite a⟩, ⟨p₃, a⟩, ⟨p₄, (j, true)⟩]
      (glueLines [(j, false), opposite a] [(r.out, true)] [a, (j, true)]
        (linePairing.unbend (x r t) ≫ castLine (by simp [revFlip, opposite]))
        (linePairing.unbend (y r t)))) :
    f G = ∑ r, PivotalCategoryB.scalarDim k r.out • ∑ t, f (Γ r t) := by
  let e := (Fintype.equivFin (Option (Σ r, ι r))).symm
  let b : Option (Σ r, ι r) → k := fun o =>
    o.elim (-1) fun q => PivotalCategoryB.scalarDim k q.1.out
  let N : Option (Σ r, ι r) → ColouredGraph C σ U := fun o => o.elim G fun q => Γ q.1 q.2
  let L : List (Leg C) := [⟨p₁, (j, false)⟩, ⟨p₂, opposite a⟩, ⟨p₃, a⟩, ⟨p₄, (j, true)⟩]
  let c : Option (Σ r, ι r) → (𝟙_ C ⟶ legsObj L) := fun o =>
    o.elim (linePairing.cup [a, (j, true)]) fun q =>
      glueLines [(j, false), opposite a] [(q.1.out, true)] [a, (j, true)]
        (linePairing.unbend (x q.1 q.2) ≫ castLine (by simp [revFlip, opposite]))
        (linePairing.unbend (y q.1 q.2))
  have hN : ∀ o, G.AgreeOutside (N o).toGraphData (h '' unitSquare) := by
    rintro (- | ⟨r, t⟩)
    exacts [agreeOutside_self G _, hΓ r t]
  have h0 : ∑ o, b o • c o = 0 := by
    rw [Fintype.sum_option, Fintype.sum_sigma]
    simp only [b, c, Option.elim, ← Finset.smul_sum]
    refine (congrArg (· + _) (neg_one_smul k _)).trans ?_
    refine neg_add_eq_zero.2 ?_
    refine Eq.trans ?_ (Finset.sum_congr rfl fun r _ => congrArg _ (Finset.sum_congr rfl fun t _ =>
      congrArg (fun w => glueLines [(j, false), opposite a] [(r.out, true)] [a, (j, true)] w
        (linePairing.unbend (y r t))) (Category.comp_id (linePairing.unbend (x r t))).symm))
    exact (nestedTurnOn_eq _).symm.trans
      (sum_glueLines_eq_nestedTurnOn k inferInstance true [a, (j, true)] x y hxy).symm
  have key := hf.sum_smul_eq_zero hd (fun i => b (e i)) (fun i => N (e i)) (L := L)
    (fun i => c (e i))
    (fun i => by
      rcases e i with - | ⟨r, t⟩
      exacts [hv, hΓv r t])
    (fun i l => AgreeOutside.trans ⟨(hN _).2, (hN _).1⟩ (hN _))
    ((e.sum_comp fun o => b o • c o).trans h0)
  rw [e.sum_comp fun o => b o • f (N o), Fintype.sum_option, Fintype.sum_sigma] at key
  simp only [b, N, Option.elim, neg_one_smul, ← Finset.smul_sum] at key
  exact neg_add_eq_zero.1 key

/-- **A loop round a point is resolved into windows** by local functions. -/
theorem IsLocalIn.exists_loop_windows [IsFusion k C] [Fintype (SimpleClass C)]
    (hf : IsLocalIn k Qᶜ f) (hC : IsUnitCentral C) (hU : IsOpen U) (hQ : Q.Finite) (hQU : Qᶜ ⊆ U)
    (hd : IsEmbeddedDisc σ univ h) (hc : h squareCentre = p) (hhQ : h '' unitSquare ∩ Q = {p})
    (G : ColouredGraph C σ U) {a : C × Bool}
    (hs : IsStrand G.toGraphData h unitSquare (cond a.2 (⟨1 / 2, 0⟩ : ℂ) ⟨1 / 2, 1⟩)
      ⟨7 / 8, 1 / 2⟩ (cond a.2 (⟨1 / 2, 1⟩ : ℂ) ⟨1 / 2, 0⟩) a.1) (j : C)
    {ι : SimpleClass C → Type*} [∀ r, Fintype (ι r)]
    (x : ∀ r, ι r → (lineObj [a, (j, true)] ⟶ lineObj [(r.out, true)]))
    (y : ∀ r, ι r → (lineObj [(r.out, true)] ⟶ lineObj [a, (j, true)]))
    (hxy : ∀ r, IsDualPair (tracePairing (scalarTraceForm k) (lineObj [(r.out, true)])
      (lineObj [a, (j, true)])) (y r) (x r)) :
    ∃ Γ : ∀ r, ι r → ColouredGraph C σ U,
      (∀ r t, G.AgreeOutside (Γ r t).toGraphData (h '' unitSquare) ∧
        IsWindow (Γ r t).toGraphData h a (opposite a) j r.out (linePairing.unbend (y r t))
          (linePairing.unbend (x r t) ≫ castLine (by simp [revFlip, opposite]))) ∧
      roundValue f Q p j G = ∑ r, PivotalCategoryB.scalarDim k r.out • ∑ t, f (Γ r t) := by
  subst hc
  obtain ⟨H, g, hg, hdata, hag, hL, hv⟩ := exists_windowLoop hU hQU hd hhQ hs j
  rw [hf.roundValue_eq hC hU hQ hQU (hhQ.superset rfl).2 j hg, ← eq_loopValue f hdata]
  obtain ⟨E, hdet, hE, himg, hdE⟩ := exists_boxChart hd hhQ.subset (a₁ := 9 / 16) (a₂ := 1)
    (b₁ := 0) (b₂ := 1) (by norm_num) one_pos (by norm_num) le_rfl le_rfl le_rfl
    fun hm => absurd hm.1.1 (by norm_num [squareCentre])
  replace hE : ∀ z, E z = ⟨9 / 16 + 7 / 16 * z.re, z.im⟩ := fun z => by
    rw [hE]; norm_num
  replace himg : E '' unitSquare = rightPart := himg
  have hsymm : ∀ y : ℝ, E.symm ⟨9 / 16, y⟩ = ⟨0, y⟩ := fun y => E.injective (by
    rw [E.apply_symm_apply, hE]; simp)
  rw [← himg] at hv
  have hv' := hasValue_congr ((hasValue_comp_affine_iff E hdet).2 hv) (L' := chartLegs a j)
    (by simp [moveLeg, hsymm]) (linePairing.cup [a, (j, true)]) rfl (comp_castLine_heq _ _)
  erw [Category.comp_id] at hv'
  choose Γ hΓ hW hΓv using fun (r : SimpleClass C) (t : ι r) =>
    hL.exists_splitWindow hd E hdet hE himg (hdE.mono hQU) H hv' r.out (linePairing.unbend (y r t))
    (linePairing.unbend (x r t) ≫ castLine (by simp [revFlip, opposite]))
  have hsub : h '' rightPart ⊆ h '' unitSquare :=
    image_mono (himg ▸ mapsTo_iff_image_subset.1 fun z hz => by
      rw [hE]; exact ⟨⟨by simp; linarith [hz.1.1], by simp; linarith [hz.1.2]⟩, hz.2⟩)
  refine ⟨Γ, fun r t => ⟨AgreeOutside.trans hag (agreeOutside_mono hsub (hΓ r t)), hW r t⟩, ?_⟩
  refine hf.eq_sum_glueLines hdE hv' x y hxy (fun r t => ?_) hΓv
  rw [image_comp, himg]
  exact hΓ r t

end BordismPresentation.StringNets
