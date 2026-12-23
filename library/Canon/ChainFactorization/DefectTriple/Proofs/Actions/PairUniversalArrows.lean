/-
Universal arrows to pairs of an object and a module with given algebra part.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.PairComparison
import Canon.Lemmas.InfinityCat.InitialExtension
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowInvertible
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.StronglyInitialExtension

/-!
# Universal arrows to pairs with given algebra part

An arrow from an object and a module to the forgetful functor of the pairs is universal when its
component at the object is invertible and its image is universal to the restriction of actions:
an extension of the data in the two factors is moved along the restriction, an isofibration, until
the algebra parts agree (Lurie, *Higher topos theory*, Proposition 4.4.4.5; *Higher algebra*,
Corollary 4.7.3.16).

## Main results

* `FieldTheoryResults.DefectTriple.isUniversalArrow_pairsForget`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.underObjects

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- An invertible edge is initial among the objects under its start. -/
theorem isStronglyInitial_ofEdge_of_isInvertibleEdge {X : SSet.{u}} [Quasicategory X]
    {a b : X _⦋0⦌} (e : Edge a b) (he : IsInvertibleEdge e) :
    IsStronglyInitial (ofEdge (G := 𝟙 X) e) := by
  refine isStronglyInitial_of_isUniversalArrow
    (IsUniversalArrow.of_isInvertibleEdge (G := 𝟙 X) (e := Edge.id a) ?_ e he
      (Edge.CompStruct.idComp e))
  refine isUniversalArrow_of_isStronglyInitial ?_
  have h : ofEdge (G := 𝟙 X) (Edge.id a) =
      SSet.yonedaEquiv (mk (G := 𝟙 X) (c := a) (SSet.const a : Δ[0] ⟶ X) (SSet.const a)
        (comp_const _ _) ((comp_const _ _).trans (Category.comp_id _).symm)) := by
    refine congrArg SSet.yonedaEquiv (hom_ext ?_ ?_)
    · rw [mk_base, mk_base]
    · rw [homotopy_mk, homotopy_mk]
      refine (congrArg (snd _ _ ≫ ·) (?_ : _ = SSet.const a)).trans (comp_const _ _)
      refine (Equiv.symm_apply_eq _).2 ?_
      exact (congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map φ.op a)
        (Subsingleton.elim _ _))
  exact h ▸ isStronglyInitial_mk_const a

variable {An Ad A₁ Act : SSet.{u}} {fd : Act ⟶ Ad} {rA : Act ⟶ A₁} {g : An ⟶ A₁}

/-- **An arrow to pairs is universal** when its component at the object is invertible and its
image is universal to the restriction of actions. -/
theorem isUniversalArrow_pairsForget [Quasicategory An] [Quasicategory Ad] [Quasicategory A₁]
    (hI : InfinityCat.IsIsofibration (lift fd rA)) {x : (An ⊗ Ad : SSet.{u}) _⦋0⦌}
    {p : (pullback rA g : SSet.{u}) _⦋0⦌} (e : Edge x ((pairsForget fd rA g).app _ p))
    (hA : IsInvertibleEdge (e.map (fst An Ad)))
    {e' : Edge ((pairsBase g).app _ x) ((lift fd rA).app _ ((pullback.fst rA g).app _ p))}
    (he' : e'.edge = (pairsBase g).app _ e.edge) (hu : IsUniversalArrow (lift fd rA) e') :
    IsUniversalArrow (pairsForget fd rA g) e := by
  obtain ⟨hQ, hQ', hri, -⟩ := id hI
  have : Quasicategory (An ⊗ Ad : SSet.{u}) := quasicategory_tensorObj _ _
  have : Quasicategory (pullback rA g : SSet.{u}) :=
    (hI.of_isPullback (isPullback_pairsForget fd rA g)).1
  refine isUniversalArrow_of_isStronglyInitial fun n σ hσ => ?_
  let U := pairsForget fd rA g
  let π := lift fd rA
  let x₁ : An _⦋0⦌ := (fst An Ad).app _ x
  let S : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let K := homotopy σ
  let f := σ ≫ base U x
  let v₀ : (Δ[0] : SSet.{u}) ⟶ (S : SSet.{u}) := SSet.yonedaEquiv.symm (boundaryVertex n 0)
  have hv₀ : v₀ ≫ σ = SSet.yonedaEquiv.symm (ofEdge e) :=
    SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hσ, Equiv.apply_symm_apply])
  have hf₀ : v₀ ≫ f = SSet.const p := by
    rw [← Category.assoc, hv₀, ofEdge, Equiv.symm_apply_apply, mk_base]
  have hK₀ : v₀ ▷ Δ[1] ≫ K = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge := by
    rw [← homotopy_comp, hv₀, ofEdge, Equiv.symm_apply_apply, homotopy_mk]
  have hK₁ : ι₁ ≫ K = f ≫ U := (homotopy_ends σ).2
  -- the boundary in the two factors
  let σ₁ : (S : SSet.{u}) ⟶ underObjects (𝟙 An) x₁ :=
    mk (f ≫ pullback.snd rA g) (K ≫ fst An Ad)
      (by rw [← Category.assoc, (homotopy_ends σ).1, const_comp])
      (by rw [← Category.assoc, hK₁, Category.assoc, Category.comp_id]; simp [U])
  let σ₂ : (S : SSet.{u}) ⟶ underObjects π ((pairsBase g).app _ x) :=
    mk (f ≫ pullback.fst rA g) (K ≫ pairsBase g)
      (by rw [← Category.assoc, (homotopy_ends σ).1, const_comp])
      (by
        rw [← Category.assoc, hK₁, Category.assoc, Category.assoc,
          ← (isPullback_pairsForget fd rA g).w]
        simp only [f, π, Category.assoc])
  have hσ₁ : σ₁.app _ (boundaryVertex n 0) = ofEdge (G := 𝟙 An) (e.map (fst An Ad)) := by
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [← SSet.yonedaEquiv_symm_comp]
    refine Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm
    refine hom_ext ?_ ?_
    · rw [Category.assoc, mk_base, mk_base, ← Category.assoc, hf₀, const_comp]
      exact congrArg SSet.const (congrArg (fun φ : pullback rA g ⟶ An => φ.app _ p)
        (show pullback.snd rA g = U ≫ fst An Ad from (lift_fst _ _).symm))
    · rw [homotopy_comp, homotopy_mk, homotopy_mk, reassoc_of% hK₀]
      exact congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv_symm_comp _ _)
  have hσ₂ : σ₂.app _ (boundaryVertex n 0) = ofEdge e' := by
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [← SSet.yonedaEquiv_symm_comp]
    refine Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm
    refine hom_ext ?_ ?_
    · rw [Category.assoc, mk_base, mk_base, ← Category.assoc, hf₀, const_comp]
    · rw [homotopy_comp, homotopy_mk, homotopy_mk, reassoc_of% hK₀, he']
      exact congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv_symm_comp _ _)
  obtain ⟨τ₁, hτ₁⟩ := isStronglyInitial_ofEdge_of_isInvertibleEdge _ hA n σ₁ hσ₁
  obtain ⟨τ₂, hτ₂⟩ := isStronglyInitial_of_isUniversalArrow hu n σ₂ hσ₂
  let a := τ₁ ≫ base (𝟙 An) x₁
  let b := τ₂ ≫ base π _
  have ha : S.ι ≫ a = f ≫ pullback.snd rA g := by rw [← Category.assoc, hτ₁, mk_base]
  have hb : S.ι ≫ b = f ≫ pullback.fst rA g := by rw [← Category.assoc, hτ₂, mk_base]
  have ha' : S.ι ▷ Δ[1] ≫ homotopy τ₁ = K ≫ fst An Ad := by
    rw [← homotopy_comp, hτ₁, homotopy_mk]
  have hb' : S.ι ▷ Δ[1] ≫ homotopy τ₂ = K ≫ pairsBase g := by
    rw [← homotopy_comp, hτ₂, homotopy_mk]
  -- the two algebra parts are homotopic relative to the boundary
  let y₁ : Δ[n + 1] ⟶ underObjects (𝟙 A₁) (g.app _ x₁) :=
    mk (a ≫ g) (homotopy τ₁ ≫ g)
      (by rw [← Category.assoc, (homotopy_ends τ₁).1, const_comp])
      (by rw [← Category.assoc, (homotopy_ends τ₁).2, Category.comp_id, Category.comp_id])
  let y₂ : Δ[n + 1] ⟶ underObjects (𝟙 A₁) (g.app _ x₁) :=
    mk (b ≫ rA) (homotopy τ₂ ≫ snd Ad A₁)
      (by rw [← Category.assoc, (homotopy_ends τ₂).1, const_comp]; rfl)
      (by rw [← Category.assoc, (homotopy_ends τ₂).2, Category.comp_id, Category.assoc, lift_snd])
  have hy : S.ι ≫ y₁ = S.ι ≫ y₂ := by
    refine hom_ext ?_ ?_
    · simp only [y₁, y₂, Category.assoc, mk_base]
      rw [reassoc_of% ha, reassoc_of% hb, pullback.condition]
    · rw [homotopy_comp, homotopy_mk, homotopy_comp, homotopy_mk, reassoc_of% ha',
        reassoc_of% hb', lift_snd]
  let G : (S : SSet.{u}) ⊗ Δ[1] ⟶ underObjects (𝟙 A₁) (g.app _ x₁) := fst _ _ ≫ S.ι ≫ y₂
  obtain ⟨F, hF₀, hF₁, hFG⟩ := exists_glueEnds (S := S) (G := G) (g₀ := y₂) (g₁ := y₁)
    (ι₀_fst_assoc _ _) ((ι₁_fst_assoc _ _).trans hy.symm)
  let B := S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hgA : IsInvertibleEdge ((e.map (fst An Ad)).map g) := hA.map g
  have hy₀ : y₂.app _ (boundaryVertex n 0).1 =
      ofEdge (G := 𝟙 A₁) ((e.map (fst An Ad)).map g) := by
    refine Eq.trans (congrArg (fun φ : (S : SSet.{u}) ⟶ _ => φ.app _ (boundaryVertex n 0))
      hy).symm (SSet.yonedaEquiv.symm.injective ?_)
    rw [← SSet.yonedaEquiv_symm_comp]
    refine Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm
    refine hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, mk_base, mk_base, reassoc_of% ha, reassoc_of% hf₀]
      rw [const_comp]
      exact congrArg SSet.const (congrArg (fun φ : pullback rA g ⟶ An => g.app _ (φ.app _ p))
        (show pullback.snd rA g = U ≫ fst An Ad from (lift_fst _ _).symm))
    · rw [homotopy_comp, homotopy_comp, homotopy_mk, homotopy_mk, reassoc_of% ha',
        reassoc_of% hK₀]
      exact congrArg (snd _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g) (SSet.yonedaEquiv_symm_comp _ _)).trans
          (SSet.yonedaEquiv_symm_comp _ _)))
  obtain ⟨L, hL⟩ := (isStronglyInitial_ofEdge_of_isInvertibleEdge _ hgA).exists_extension B
    (fun z => (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inr (by simp [S, boundary_obj_eq_univ]))) F fun m z _ hz => by
    have h0 : z.1 0 = 0 := by
      have hsurj : Function.Surjective (stdSimplex.asOrderHom z.1) := by
        by_contra h
        exact hz ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
      obtain ⟨i, hi⟩ := hsurj 0
      exact le_antisymm (((stdSimplex.asOrderHom z.1).monotone (Fin.zero_le i)).trans hi.le)
        (Fin.zero_le _)
    have hz₁ : ((Δ[n + 1] ⊗ Δ[1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op z).1 = (boundaryVertex n 0).1 :=
      SSet.stdSimplex.ext _ _ fun _ => h0
    refine (hFG _ ⟨_, _⟩ (hz₁ ▸ (boundaryVertex n 0).2)).trans ?_
    refine Eq.trans ?_ hy₀
    exact congrArg (y₂.app _) hz₁
  have hend : ∀ d i, endSimplex d i ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d :=
    fun d i hs => by
      obtain ⟨j, hj⟩ := hs (1 - i)
      have : (i : Fin 2) = 1 - i := hj
      fin_cases i <;> simp at this
  have hL₀ : ι₀ ≫ L = y₂ := SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t => by
    refine Eq.trans ?_ (hF₀ d ⟨(t, endSimplex d 0), ?_⟩ rfl)
    · exact (congrArg (fun φ : (B : SSet.{u}) ⟶ _ => φ.app d ⟨(t, endSimplex d 0),
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hend d 0))⟩) hL :)
  have hL₁ : ι₁ ≫ L = y₁ := SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t => by
    refine Eq.trans ?_ (hF₁ d ⟨(t, endSimplex d 1), ?_⟩ rfl)
    · exact (congrArg (fun φ : (B : SSet.{u}) ⟶ _ => φ.app d ⟨(t, endSimplex d 1),
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hend d 1))⟩) hL :)
  have hLS : S.ι ▷ Δ[1] ≫ L = G := SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _
    fun ⟨⟨t, ht⟩, i⟩ =>
      Eq.trans (congrArg (fun φ : (B : SSet.{u}) ⟶ _ => φ.app d ⟨(t, i),
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ht)⟩) hL :) (hFG d _ ht)
  -- the action moves along the restriction
  let h := L ≫ base (𝟙 A₁) (g.app _ x₁)
  obtain ⟨M, hMS, hM₀, hMπ, -⟩ := exists_coCartesian_homotopy_extension (p := π) S
    (fst _ _ ≫ S.ι ≫ b) b (lift (fst _ _ ≫ b ≫ fd) h) (ι₀_fst_assoc _ _) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [π, Category.assoc, lift_fst, whiskerRight_fst_assoc]
      · simp only [π, h, Category.assoc, lift_snd, reassoc_of% hLS]
        simp only [G, y₂, Category.assoc, mk_base])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [π, Category.assoc, lift_fst, ι₀_fst_assoc]
      · simp only [π, h, Category.assoc, lift_snd, reassoc_of% hL₀, y₂, mk_base])
    (fun k => by
      rw [show lift (SSet.const k) (𝟙 Δ[1]) ≫ fst _ _ ≫ S.ι ≫ b =
          SSet.const ((S.ι ≫ b).app _ k) by rw [lift_fst_assoc, const_comp]]
      refine (congrArg (IsCoCartesianEdge π) ?_).mpr
        (isCoCartesianEdge_σ hri ((S.ι ≫ b).app _ k))
      exact congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => Act.map φ.op _)
        (Subsingleton.elim _ _))
    fun c hc => absurd (show c ∈ S.obj (op ⦋0⦌) by simp [S, boundary_obj_eq_univ]) hc
  let b' := ι₁ ≫ M
  have hbd : b' ≫ fd = b ≫ fd := by
    have := congrArg (fun φ => ι₁ ≫ φ ≫ fst Ad A₁) hMπ
    simpa [b', π] using this
  have hbA : b' ≫ rA = a ≫ g := by
    have := congrArg (fun φ => ι₁ ≫ φ ≫ snd Ad A₁) hMπ
    simpa [b', π, h, reassoc_of% hL₁, y₁, mk_base] using this
  have hb'S : S.ι ≫ b' = f ≫ pullback.fst rA g := by
    rw [← hb, ← ι₁_comp_assoc, hMS, ι₁_fst_assoc]
  refine ⟨mk (pullback.lift b' a hbA) (lift (homotopy τ₁) (homotopy τ₂ ≫ fst Ad A₁)) ?_ ?_,
    hom_ext ?_ ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, (homotopy_ends τ₁).1, const_comp]
    · rw [Category.assoc, lift_snd, ← Category.assoc, (homotopy_ends τ₂).1, const_comp,
        const_comp]
      rfl
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, (homotopy_ends τ₁).2, Category.comp_id, Category.assoc,
        lift_fst, pullback.lift_snd]
    · rw [Category.assoc, lift_snd, ← Category.assoc, (homotopy_ends τ₂).2]
      show (b ≫ lift fd rA) ≫ _ = (_ ≫ pairsForget fd rA g) ≫ _
      simp only [Category.assoc, lift_fst, lift_snd, pullback.lift_fst_assoc, hbd]
  · rw [Category.assoc, mk_base]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst]; exact hb'S
    · rw [Category.assoc, pullback.lift_snd]; exact ha
  · rw [homotopy_comp, homotopy_mk, comp_lift, ha', reassoc_of% hb', lift_fst]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [K]) (by simp [K])

end FieldTheoryResults.DefectTriple

end
