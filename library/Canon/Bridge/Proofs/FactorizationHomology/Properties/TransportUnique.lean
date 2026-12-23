import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.Bridge.Proofs.InfinityCat.Rectification.FibreTransport
import Canon.Bridge.Proofs.InfinityCat.Rectification.CoCartesianEdges

/-!
# Ends of coCartesian transformations

Two coCartesian transformations with the same composite with a coCartesian fibration over the
nerve of a category, whose starts are naturally equivalent over the base, have ends that are
naturally equivalent over the base.

## Main results

* `InfinityCat.IsCoCartesianFibration.areNaturallyEquivalentOver_of_transformations`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {D : Type u} [Category.{0} D] {X : SSet.{u}} {p : X ⟶ nerve D}

/-- A simplex of `Δ[1]` that is not surjective is constant. -/
theorem eq_const_of_not_surjective {Δ : SimplexCategoryᵒᵖ} (b : (Δ[1] : SSet.{u}).obj Δ)
    (hb : ¬ Function.Surjective (stdSimplex.asOrderHom b)) :
    b = stdSimplex.const 1 (stdSimplex.asOrderHom b 0) Δ := by
  refine stdSimplex.ext _ _ fun i => ?_
  change stdSimplex.asOrderHom b i = stdSimplex.asOrderHom b 0
  have h0 := (stdSimplex.asOrderHom b).monotone (Fin.zero_le i)
  by_contra h
  refine hb fun y => ?_
  have hlt : stdSimplex.asOrderHom b 0 < stdSimplex.asOrderHom b i := lt_of_le_of_ne h0 (Ne.symm h)
  fin_cases y
  · exact ⟨0, Fin.ext (by simp only [Fin.lt_def] at hlt; simp; omega)⟩
  · exact ⟨i, Fin.ext (by simp only [Fin.lt_def] at hlt; simp; omega)⟩

/-- CoCartesian transformations over one transformation of the base whose starts are naturally
equivalent over the base have naturally equivalent ends over the base. -/
theorem IsCoCartesianFibration.areNaturallyEquivalentOver_of_transformations
    (hp : IsCoCartesianFibration p) {K : SSet.{u}} {G G' : K ⊗ Δ[1] ⟶ X}
    (hpG : G' ≫ p = G ≫ p)
    (hG : ∀ k, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)))
    (hG' : ∀ k, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G')))
    (h₀ : AreNaturallyEquivalentOver p (ι₀ ≫ G) (ι₀ ≫ G')) :
    AreNaturallyEquivalentOver p (ι₁ ≫ G) (ι₁ ≫ G') := by
  obtain ⟨E₀, hE₀₀, hE₀₁, hE₀p, hE₀i⟩ := h₀.exists_invertibleTransformation
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  let A := ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).preimage (snd K Δ[1]) :
    (K ⊗ Δ[1]).Subcomplex)
  let H : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ nerve D := fst K Δ[1] ▷ Δ[1] ≫ G ≫ p
  have hglue : ∀ (Δ) (z : ((A : SSet.{u}) ⊗ Δ[1]).obj Δ),
      (glueEnds G G').app Δ z = if stdSimplex.asOrderHom z.1.1.2 0 = 0
        then G.app Δ ((z.1.1.1, z.2) : (K ⊗ Δ[1] : SSet.{u}).obj Δ)
        else G'.app Δ ((z.1.1.1, z.2) : (K ⊗ Δ[1] : SSet.{u}).obj Δ) := fun _ _ => rfl
  obtain ⟨L, hLp, hLA, hL₀, hLc⟩ := hp.exists_coCartesian_homotopy_of_mono A.ι E₀ H
    (glueEnds G G')
    (by rw [ι₀_comp_assoc, hE₀p, Category.assoc])
    (NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => by
      show p.app Δ ((glueEnds G G').app Δ z) = H.app Δ ((A.ι ▷ Δ[1]).app Δ z)
      rw [hglue]
      split
      · rfl
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app hpG Δ)
          ((z.1.1.1, z.2) : (K ⊗ Δ[1] : SSet.{u}).obj Δ)))
    (NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => by
      obtain ⟨⟨x, b⟩, hb⟩ := z
      have hbc := eq_const_of_not_surjective b hb
      show (glueEnds G G').app Δ ((ι₀ : (A : SSet.{u}) ⟶ _).app Δ ⟨(x, b), hb⟩) = E₀.app Δ (x, b)
      rw [hglue]
      by_cases h0 : stdSimplex.asOrderHom b 0 = 0
      · rw [h0] at hbc
        refine (if_pos h0).trans ?_
        subst hbc
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hE₀₀ Δ) x).symm
      · refine (if_neg h0).trans ?_
        rw [(Fin.exists_fin_two.1 ⟨_, rfl⟩ :
          stdSimplex.asOrderHom b 0 = 0 ∨ stdSimplex.asOrderHom b 0 = 1).resolve_left h0] at hbc
        subst hbc
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hE₀₁ Δ) x).symm))
    (fun k => by
      show IsCoCartesianEdge p ((glueEnds G G').app _ _)
      rw [hglue]
      split
      · exact hG k.1.1
      · exact hG' k.1.1)
  let id₁ : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
  let v (c : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm c
  have hv₁ : (Δ[1] : SSet.{u}).δ 1 id₁ = v 0 :=
    stdSimplex.obj₀Equiv.injective (by simp [id₁, v]; rfl)
  have hv₀ : (Δ[1] : SSet.{u}).δ 0 id₁ = v 1 :=
    stdSimplex.obj₀Equiv.injective (by simp [id₁, v]; rfl)
  have mem : ∀ (c : Fin 2) (Δ) (x : K.obj Δ),
      (x, (SSet.const (stdSimplex.obj₀Equiv.symm c) : K ⟶ Δ[1]).app Δ x) ∈ A.obj Δ := by
    intro c Δ x hsurj
    obtain ⟨a, ha⟩ := hsurj (if c = 0 then 1 else 0)
    replace ha : c = if c = 0 then 1 else 0 := ha
    fin_cases c <;> simp at ha
  have hL : ∀ (Δ) (z : (A : SSet.{u}).obj Δ) (c : (Δ[1] : SSet.{u}).obj Δ),
      L.app Δ ((z.1, c) : ((K ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj Δ) =
        (glueEnds G G').app Δ ((z, c) : ((A : SSet.{u}) ⊗ Δ[1]).obj Δ) := fun Δ z c =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hLA Δ) ((z, c) : ((A : SSet.{u}) ⊗ Δ[1]).obj Δ)
  refine InfinityCat.areNaturallyEquivalentOver_of_transformation (ι₁ ≫ L) ?_ ?_ ?_
    ((isInvertibleTransformation_iff_edges _).2 fun k => ?_)
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact (hL Δ ⟨_, mem 0 Δ x⟩ _).trans ((hglue Δ _).trans (if_pos rfl))
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact (hL Δ ⟨_, mem 1 Δ x⟩ _).trans ((hglue Δ _).trans
      (if_neg (show ¬ (1 : Fin 2) = 0 by decide)))
  · rw [Category.assoc, hLp, ι₁_comp_assoc, Category.assoc]
  let P := ((K ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u})
  have hcomp : ∀ (w : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge p (L.app _ ((K ⊗ Δ[1] : SSet.{u}).σ 0 w, id₁)) := fun w => by
    refine (congrArg (IsCoCartesianEdge p) ?_).mp (hLc w)
    exact congrArg (L.app _) (Prod.ext (const_app_one (A := Δ[1]) w id₁) rfl)
  have hflat : IsCoCartesianEdge p
      (L.app _ ((K.σ 0 k, id₁), (Δ[1] : SSet.{u}).σ 0 (v 0))) := by
    refine (congrArg (IsCoCartesianEdge p) ?_).mp
      (isCoCartesianEdge_of_isEquivalenceEdge hp.1
        ((isInvertibleTransformation_iff_edges E₀).1 hE₀i k))
    refine Eq.trans ?_ (congrArg (L.app _) (Prod.ext rfl
      (const_app_one (A := (K ⊗ Δ[1] : SSet.{u})) (v 0) (K.σ 0 k, id₁))))
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hL₀ (op ⦋1⦌))
      ((K.σ 0 k, id₁) : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌)).symm
    exact congrArg (E₀.app _) (Prod.ext rfl (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))
  have hd : IsCoCartesianEdge p (L.app _ ((K.σ 0 k, id₁), id₁)) := by
    let T : P _⦋2⦌ := ((K.σ 0 (K.σ 0 k), (Δ[1] : SSet.{u}).σ 1 id₁), (Δ[1] : SSet.{u}).σ 0 id₁)
    have d₂ : P.δ 2 T = ((K.σ 0 k, id₁), (Δ[1] : SSet.{u}).σ 0 (v 0)) :=
      Prod.ext (Prod.ext ((δ_comp_σ_of_gt_apply (S := K) (i := (1 : Fin 2)) (j := (0 : Fin 1))
          (by decide) _).trans (congrArg _ (δ_comp_σ_succ_apply (S := K) (0 : Fin 1) k)))
          (δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u})) (1 : Fin 2) id₁))
        ((δ_comp_σ_of_gt_apply (S := (Δ[1] : SSet.{u})) (i := (1 : Fin 2)) (j := (0 : Fin 1))
          (by decide) id₁).trans (congrArg _ hv₁))
    have d₀ : P.δ 0 T = ((K ⊗ Δ[1] : SSet.{u}).σ 0 (k, v 1), id₁) :=
      Prod.ext (Prod.ext (δ_comp_σ_self_apply (S := K) (0 : Fin 2) _)
          ((δ_comp_σ_of_le_apply (S := (Δ[1] : SSet.{u})) (i := (0 : Fin 2)) (j := (0 : Fin 1))
            le_rfl id₁).trans (congrArg _ hv₀)))
        (δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u})) (0 : Fin 2) id₁)
    have d₁ : P.δ 1 T = ((K.σ 0 k, id₁), id₁) :=
      Prod.ext (Prod.ext (δ_comp_σ_succ_apply (S := K) (0 : Fin 2) _)
          (δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u})) (1 : Fin 2) id₁))
        (δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u})) (0 : Fin 2) id₁)
    have := IsCoCartesianEdge.comp_triangle hp.1 (L.app _ T)
      (by rw [← δ_naturality_apply, d₂]; exact hflat)
      (by rw [← δ_naturality_apply, d₀]; exact hcomp _)
    rwa [← δ_naturality_apply, d₁] at this
  let T : P _⦋2⦌ := ((K.σ 0 (K.σ 0 k), (Δ[1] : SSet.{u}).σ 0 id₁), (Δ[1] : SSet.{u}).σ 1 id₁)
  have d₂ : P.δ 2 T = ((K ⊗ Δ[1] : SSet.{u}).σ 0 (k, v 0), id₁) :=
    Prod.ext (Prod.ext ((δ_comp_σ_of_gt_apply (S := K) (i := (1 : Fin 2)) (j := (0 : Fin 1))
        (by decide) _).trans (congrArg _ (δ_comp_σ_succ_apply (S := K) (0 : Fin 1) k)))
        ((δ_comp_σ_of_gt_apply (S := (Δ[1] : SSet.{u})) (i := (1 : Fin 2)) (j := (0 : Fin 1))
          (by decide) id₁).trans (congrArg _ hv₁)))
      (δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u})) (1 : Fin 2) id₁)
  have d₁ : P.δ 1 T = ((K.σ 0 k, id₁), id₁) :=
    Prod.ext (Prod.ext (δ_comp_σ_succ_apply (S := K) (0 : Fin 2) _)
        (δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u})) (0 : Fin 2) id₁))
      (δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u})) (1 : Fin 2) id₁)
  have d₀ : P.δ 0 T = ((K.σ 0 k, id₁), (Δ[1] : SSet.{u}).σ 0 (v 1)) :=
    Prod.ext (Prod.ext (δ_comp_σ_self_apply (S := K) (0 : Fin 2) _)
        (δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u})) (0 : Fin 2) id₁))
      ((δ_comp_σ_of_le_apply (S := (Δ[1] : SSet.{u})) (i := (0 : Fin 2)) (j := (0 : Fin 1))
        le_rfl id₁).trans (congrArg _ hv₀))
  have hlast := IsCoCartesianEdge.of_triangle hp.1 (L.app _ T)
    (by rw [← δ_naturality_apply, d₂]; exact hcomp _)
    (by rw [← δ_naturality_apply, d₁]; exact hd)
  rw [← δ_naturality_apply, d₀] at hlast
  have hbase : p.app _ (L.app _ ((K.σ 0 k, id₁), (Δ[1] : SSet.{u}).σ 0 (v 1))) =
      (nerve D).σ 0 ((ι₁ ≫ G ≫ p).app _ k) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hLp (op ⦋1⦌)) _).trans ?_
    refine Eq.trans ?_ (σ_naturality_apply (ι₁ ≫ G ≫ p) 0 k)
    refine congrArg ((G ≫ p).app _) (Prod.ext rfl ?_)
    exact stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  refine SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
    (hlast.isEquivalenceEdge_of_degenerate hp.1 hbase)
  refine congrArg (L.app _) (Prod.ext (Prod.ext rfl ?_) ?_)
  · exact stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  · exact stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl

end InfinityCat
