import Canon.Bridge.Proofs.FactorizationHomology.Finality.Fibrewise
import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomEquivalence
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Factorisation
import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.StronglyFinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SliceQuasicategory

/-!
# A vertex of a right fibration that represents it is terminal

Let `π : E ⟶ X` be a right fibration over a quasicategory, `a` a vertex of `X`, and
`θ : X_{/a} ⟶ E` a map over `X` that is a weak equivalence on every fibre. Then the image of the
identity of `a` is terminal in `E`: it is cofinal, so the slice of `E` over it projects to `E` by a
trivial fibration. This is the form of representability by which limit cones are recognised.

## Main results

* `InfinityCat.IsStronglyFinal.isHomTerminal`: a strongly final vertex has contractible spaces of
  maps into it.
* `SSet.overVertex.isStronglyFinal_app_idVertex`, `SSet.overVertex.isHomTerminal_app_idVertex`:
  the criterion.

See more: Lurie, *Higher topos theory*, Proposition 4.4.4.5.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace InfinityCat

open SSet

variable {C : SSet.{u}}

/-- A strongly final vertex is final over the point. -/
theorem IsStronglyFinal.isFinalOver {x : C _⦋0⦌} (hx : IsStronglyFinal x) :
    IsFinalOver (stdSimplex.isTerminalObj₀.from C) x := fun n σ _ _ h => by
  obtain ⟨l, hl⟩ := hx n σ h
  exact ⟨l, hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- A strongly final vertex has contractible mapping spaces from every vertex. -/
theorem IsStronglyFinal.isHomTerminal {y : C _⦋0⦌} (hy : IsStronglyFinal y) :
    SSet.IsHomTerminal C y := by
  intro x
  rw [trivialFibrations_toUnit_iff_boundary]
  intro n s
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
    (CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫ homSpaceCylinder s) (const x) (const y)
    (by
      rw [comp_const]
      exact lift_const_zero_homSpaceCylinder s)
    (by
      rw [comp_const]
      exact lift_const_one_homSpaceCylinder s)
  let A : ((Δ[n] : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  obtain ⟨F, hF, -⟩ := IsFinalOver.exists_extension A
    (fun b ↦ (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))) f
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _) (fun m b _ hb ↦ by
      refine Eq.mpr (congrArg _ ?_) hy.isFinalOver
      refine (hf₁ _ _ ?_).trans (SSet.const_app_vertex y _)
      have hb' : b.2 ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋m + 1⦌) := fun h ↦
        hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      obtain ⟨j, hj⟩ := not_not.1 hb' 1
      have h1 : b.2 (Fin.last (m + 1)) = 1 := le_antisymm (Fin.le_last _)
        (hj ▸ stdSimplex.monotone_apply b.2 (Fin.le_last j))
      exact SSet.stdSimplex.ext _ _ fun i ↦ by
        fin_cases i
        exact h1)
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (a : (Δ[n] : SSet.{u}).obj d) (j : Fin 2),
      (a, endSimplex d j) ∈ A.obj d := fun d a j ↦
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  obtain ⟨k, hk⟩ := exists_homSpaceCylinder_eq (x := x) (y := y)
    (CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫ F)
    (by
      ext d a
      exact (congrArg (fun φ ↦ φ.app d ⟨(a, endSimplex d 0), hends d a 0⟩) hF).trans
        (hf₀ d _ rfl))
    (by
      ext d a
      exact (congrArg (fun φ ↦ φ.app d ⟨(a, endSimplex d 1), hends d a 1⟩) hF).trans
        (hf₁ d _ rfl))
  refine ⟨k, homSpaceCylinder_injective ?_⟩
  rw [homSpaceCylinder_comp, hk]
  ext d ⟨t, a⟩
  exact (congrArg (fun φ ↦ φ.app d ⟨(a.1, t),
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr a.2)⟩) hF).trans (hfG d _ a.2)

end InfinityCat

namespace SSet.overVertex

variable {E X : SSet.{u}}

/-- The image of the identity under a fibrewise equivalence from a slice to a right fibration is
cofinal. -/
theorem isCofinal_app_idVertex [Quasicategory X] {π : E ⟶ X} (hπ : IsRightFibration_o π)
    {a : X _⦋0⦌} (θ : overVertex a ⟶ E) (hθ : θ ≫ π = forget a)
    (h : ∀ x : (Δ[0] : SSet.{u}) ⟶ X,
      Canon.IsWeakEquivalence ((vertexFibre π x).fromPreimage θ)) :
    IsCofinal (yonedaEquiv.symm (θ.app _ (idVertex a))) := by
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := exists_finalFactorisation_over hπ θ
    (isWeakEquivalence_baseChange_fibrewise hπ θ (hθ ▸ isRightFibration_overVertex_forget a) h)
  refine isCofinal_of_factorisation (rightAnodyne.comp_mem _ _ (rightAnodyne_idAt a) hi) ht htq ?_
  rw [Category.assoc, hiq, idAt, yonedaEquiv_symm_comp]

/-- The projection of the slice over a cofinal vertex is a trivial fibration. -/
theorem rlp_forget_of_isCofinal [Quasicategory E] {c : E _⦋0⦌}
    (hc : IsCofinal (yonedaEquiv.symm c)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (forget c) := by
  have hr := isRightFibration_overVertex_forget c
  refine hr.rlp_of_isWeakEquivalence_vertexFibre (hr.isWeakEquivalence_vertexFibre_of_isCofinal
    ((isCofinal_of_rightAnodyne (rightAnodyne_idAt c)).of_comp ?_))
  rwa [idAt_forget]

/-- If the projection of the slice over a vertex is a trivial fibration then it is strongly
final. -/
theorem isStronglyFinal_of_rlp_forget {c : E _⦋0⦌}
    (hc : (MorphismProperty.monomorphisms SSet.{u}).rlp (forget c)) :
    InfinityCat.IsStronglyFinal c := by
  intro n β hβ
  obtain _ | n := n
  · -- an edge from the other vertex
    obtain ⟨e, he⟩ := Canon.surjective_app_zero_of_rlp hc
      (β.app _ (InfinityCat.boundaryVertex 0 0))
    refine ⟨yonedaEquiv.symm e.1, (InfinityCat.boundary_ι_comp_eq_iff _ _).2 fun i => ?_⟩
    rw [Equiv.apply_symm_apply]
    have hι : ∀ i : Fin 2, yonedaEquiv (boundary.ι i ≫ β) =
        β.app _ (InfinityCat.boundaryVertex 0 (i.rev)) := fun i => by
      rw [yonedaEquiv_comp]
      refine congrArg (β.app _) (Subtype.ext (stdSimplex.ext _ _ fun j => ?_))
      fin_cases i <;> fin_cases j <;> rfl
    rw [hι]
    fin_cases i
    · refine Eq.trans ?_ hβ.symm
      refine Eq.trans ?_ e.2
      refine congrArg (fun g => E.map g e.1) (Quiver.Hom.unop_inj ?_)
      ext j : 3
      fin_cases j
      rfl
    · refine Eq.trans ?_ he
      exact (forget_app_eq_δ e).symm
  let F : Fin (n + 3) → E _⦋n + 1⦌ := fun i => yonedaEquiv (boundary.ι i ≫ β)
  have hFF : ∀ (j k : Fin (n + 3)) (hjk : j < k),
      E.δ (k.pred (Fin.ne_zero_of_lt hjk)) (F j) =
        E.δ (j.castPred (Fin.ne_last_of_lt hjk)) (F k) := by
    intro j k hjk
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      ← Category.assoc]
    refine congrArg (fun φ => yonedaEquiv (φ ≫ β)) ?_
    rw [← cancel_mono ∂Δ[n + 2].ι, Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι]
    obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
    obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjk)
    rw [Fin.pred_succ, Fin.castPred_castSucc]
    exact (CosimplicialObject.δ_comp_δ (X := SSet.stdSimplex)
      (Fin.castSucc_lt_succ_iff.1 hjk)).symm
  have hlast : ∀ j : Fin (n + 2),
      E.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op (F j.castSucc) = c := fun j => by
    have h : (boundary.ι.{u} j.castSucc).app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) =
        InfinityCat.boundaryVertex (n + 1) (Fin.last (n + 2)) := by
      refine Subtype.ext (stdSimplex.ext _ _ fun i => ?_)
      exact Fin.succAbove_ne_last_last (Fin.castSucc_lt_last j).ne
    refine Eq.trans ?_ ((congrArg (β.app _) h).trans hβ)
    exact (yonedaEquiv_naturality _ _).trans ((yonedaEquiv_comp _ _).trans rfl)
  let G : Fin (n + 2) → (overVertex c) _⦋n⦌ := fun j => ⟨F j.castSucc, hlast j⟩
  obtain ⟨f, hf⟩ : ∃ f : (∂Δ[n + 1] : SSet.{u}) ⟶ overVertex c,
      ∀ j, boundary.ι j ≫ f = yonedaEquiv.symm (G j) := by
    obtain _ | n := n
    · obtain ⟨f, hf⟩ := boundary.exists_desc₁ fun j => yonedaEquiv.symm (G j)
      exact ⟨f, hf⟩
    refine boundary.exists_desc (fun j => yonedaEquiv.symm (G j)) fun j k hjk => ?_
    refine yonedaEquiv.injective ?_
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    refine Subtype.ext ?_
    rw [δ_val, δ_val]
    exact hFF j.castSucc k.castSucc (by simpa using hjk)
  let σ : Δ[n + 1] ⟶ E := boundary.ι (Fin.last (n + 2)) ≫ β
  have hw : f ≫ forget c = ∂Δ[n + 1].ι ≫ σ := by
    refine boundary.hom_ext fun j => ?_
    rw [reassoc_of% (hf j), boundary.ι_ι_assoc]
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp,
      forget_app_eq_δ]
    exact hFF j.castSucc (Fin.last (n + 2)) (Fin.castSucc_lt_last j)
  have := hc ∂Δ[n + 1].ι inferInstance
  have sq : CommSq f ∂Δ[n + 1].ι (forget c) σ := ⟨hw⟩
  refine ⟨yonedaEquiv.symm (yonedaEquiv sq.lift).1, (InfinityCat.boundary_ι_comp_eq_iff _ _).2 fun i => ?_⟩
  rw [Equiv.apply_symm_apply]
  induction i using Fin.lastCases with
  | last =>
    have h := congrArg yonedaEquiv sq.fac_right
    rw [yonedaEquiv_comp, forget_app_eq_δ] at h
    exact h
  | cast j =>
    have h := congrArg yonedaEquiv (congrArg (boundary.ι j ≫ ·) sq.fac_left)
    rw [hf j, boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at h
    exact (δ_val j _).symm.trans (congrArg Subtype.val h)

/-- A vertex that represents a right fibration is strongly final in it. -/
theorem isStronglyFinal_app_idVertex [Quasicategory X] {π : E ⟶ X} (hπ : IsRightFibration_o π)
    {a : X _⦋0⦌} (θ : overVertex a ⟶ E) (hθ : θ ≫ π = forget a)
    (h : ∀ x : (Δ[0] : SSet.{u}) ⟶ X,
      Canon.IsWeakEquivalence ((vertexFibre π x).fromPreimage θ)) :
    InfinityCat.IsStronglyFinal (θ.app _ (idVertex a)) :=
  have := hπ.innerFibration
  have : Quasicategory E := quasicategory_of_innerFibration π
  isStronglyFinal_of_rlp_forget (rlp_forget_of_isCofinal (isCofinal_app_idVertex hπ θ hθ h))

/-- A vertex that represents a right fibration is terminal in it. -/
theorem isHomTerminal_app_idVertex [Quasicategory X] {π : E ⟶ X} (hπ : IsRightFibration_o π)
    {a : X _⦋0⦌} (θ : overVertex a ⟶ E) (hθ : θ ≫ π = forget a)
    (h : ∀ x : (Δ[0] : SSet.{u}) ⟶ X,
      Canon.IsWeakEquivalence ((vertexFibre π x).fromPreimage θ)) :
    IsHomTerminal E (θ.app _ (idVertex a)) :=
  (isStronglyFinal_app_idVertex hπ θ hθ h).isHomTerminal

end SSet.overVertex
