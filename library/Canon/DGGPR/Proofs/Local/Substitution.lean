/-
Substitution of expressions with one evaluation in closed cube families.
-/
import Canon.DGGPR.Proofs.Local.CommonPresentation
import Canon.DGGPR.Proofs.Local.ConnectedModel
import Canon.DGGPR.Proofs.Local.FamilyParts
import Canon.DGGPR.Proofs.Local.PresentedValues

/-!
# Substitution in closed cube families

Values of an extension of the renormalised invariant see only the Reshetikhin–Turaev values of
what a cube shows: a vanishing combination of these values, for expressions with a projective
colour at an end, is one of the values of every closed cube family with these expressions.

## Main results

* `DGGPR.Spanning.IsInvariantExtension.sum_mul_eq_zero_of_isCubeFamily`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open Canon TensorCat Lyubashenko Lyubashenko.Contraction Lyubashenko.Bichrome
open RibbonDiagramB.OtherBridge (line)

noncomputable section

universe w v

namespace DGGPR.Spanning

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {dm D : k}
  {hF : IsDualCoend (𝟭 C) F i}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

/-- **Substitution.**  If a combination of the Reshetikhin–Turaev values of expressions with a
projective colour at an end vanishes, so does that of the values of every admissible closed cube
family with these expressions. -/
theorem IsInvariantExtension.sum_mul_eq_zero_of_isCubeFamily (hC : IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C))
    (hm : IsDualCoendMul (𝟭 C) hF m) (hε : IsCoendCounit (𝟭 C) F i ε)
    (hΛi : IsTwoSidedIntegral m ε Λ) (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hZ : IsInvariantExtension θ hF Λ t D dm Z) {ι : Type w} [Fintype ι]
    {X Y : FreeMonoidalCategory (C × Bool)} {E : ι → RibbonDiagramB C X Y}
    (hP : ∃ e ∈ (line X).ends ++ (line Y).ends, Projective e.1) (c : ι → k)
    (hsum : ∑ a, c a • RibbonDiagramB.eval θ (E a) = 0)
    {V : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty}
    (h : IsCubeFamily V E) (hV : ∀ a, (V a).IsAdmissible) : ∑ a, c a * Z (V a) = 0 := by
  cases isEmpty_or_nonempty ι
  · exact Finset.sum_eq_zero fun a _ => isEmptyElim a
  refine h.sum_mul_eq_zero_of_connected hZ.mul c (fun P hPf hPA hPc => ?_) hV
  obtain ⟨M, hM, T, χ, U, rest, n, hUo, hcU, hχ, hinj, hor, hr₁, hr₂, hT, hval⟩ :=
    hZ.exists_cube_model hPf hPA hPc
  obtain ⟨l, L, Tb, φ, G, κ, Dr, δ, hG, hDr, hpic, hoff, hsame⟩ :=
    exists_cubePresentation M E T hUo hcU hχ hinj hor hr₁ hr₂ hT
  have key : ∀ a, ∃ (W : C) (x : k), IsCutValueAt k θ hF Λ t (G a) (κ a) W x ∧
      Z (P a) = (D / dm) ^ n * (D ^ (-1 - (l : ℤ)) * (D / dm) ^ (-((L.linkingMatrix fun j =>
        (Tb.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature) * x) :=
    fun a => by
    obtain ⟨⟨e, he, hep⟩, hz⟩ := hval a
    obtain ⟨r, hr, hcol⟩ := Lyubashenko.exists_ribbon_of_mem_strands (hG a) he
    obtain ⟨T', hT', hex, -⟩ := hZ.closed (P a) (hPA a) (hPc a)
    obtain ⟨e', he', hep'⟩ := exists_projective_strand (hPA a) hT'
    obtain ⟨z', hN, _, _, _, _, _, _, _, -, hcut, -⟩ := hex e' he' hep'
    obtain ⟨x, hx⟩ := exists_isCutValueAt k hθ hF Λ t (hG a).2.1
      (fun j => ((hG a).2.2.1 j).1) hr
      (show isProjective C ((G a).colouring.ribbon r) from hcol.symm ▸ hep) hcut.2.1 ht
    exact ⟨_, x, hx, hz _ _ ⟨hN, l, L, Tb, φ, G a, κ a, x, hG a, hx, rfl⟩⟩
  choose W x hx hPx using key
  simp only [hPx, mul_left_comm (c _), ← mul_assoc]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [sum_mul_cutValue_eq_zero hC h1 hθ hu hF hm hε hΛi ht E c hP hsum (fun a => (hval a).1) G κ
    hG Dr hDr hpic hoff hsame hx, mul_zero, mul_zero, mul_zero]

/-- **Equal evaluations give equal values** in closed cube families of one projective strand. -/
theorem IsInvariantExtension.eq_of_eval_eq (hC : IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C))
    (hm : IsDualCoendMul (𝟭 C) hF m) (hε : IsCoendCounit (𝟭 C) F i ε)
    (hΛi : IsTwoSidedIntegral m ε Λ) (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hZ : IsInvariantExtension θ hF Λ t D dm Z) (A : C) (hA : Projective A)
    (E : Fin 2 → RibbonDiagramB C (.of (A, true)) (.of (A, true)))
    (hE : RibbonDiagramB.eval θ (E 0) = RibbonDiagramB.eval θ (E 1))
    (V : Fin 2 → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty) (h : IsCubeFamily V E) (hV : ∀ a, (V a).IsAdmissible) :
    Z (V 0) = Z (V 1) := by
  have := hZ.sum_mul_eq_zero_of_isCubeFamily hC h1 hθ hu hm hε hΛi ht
    ⟨_, List.mem_append_left _ (List.mem_cons_self ..), hA⟩ ![1, -1]
    (by rw [Fin.sum_univ_two, hE, ← add_smul]; norm_num) h hV
  simpa [Fin.sum_univ_two, add_neg_eq_zero] using this

end DGGPR.Spanning

end
