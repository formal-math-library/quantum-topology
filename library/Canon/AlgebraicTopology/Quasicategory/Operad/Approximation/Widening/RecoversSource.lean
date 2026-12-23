import Canon.AlgebraicTopology.Quasicategory.Operad.Approximation.Sanity

universe u
open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet SimplicialCategory
noncomputable section
namespace ApproximationSanity

theorem δ_zero_comp_diagramOf {C : SSet.{u}} (W : Δ[0] ⟶ (ihom Δ[1]).obj C) :
    stdSimplex.δ 0 ≫ diagramOf W = W ≫ evalAt C (stdSimplex.obj₀Equiv.symm 1) := by
  have hδ : (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      const (stdSimplex.obj₀Equiv.symm 1) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    rfl
  have hW : (stdSimplex.δ 0 ≫ stdSimplex.isTerminalObj₀.from Δ[1]) ≫ W = W := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 0 ≫ _) (𝟙 _), Category.id_comp]
  rw [diagramOf, evalAt, uncurry_eq, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    comp_lift, Category.comp_id, lift_whiskerLeft, hW, comp_lift, comp_const, Category.comp_id,
    hδ]

theorem approximationFactorizations_vertex_spec {C O : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (f : C ⟶ O) (c : C _⦋0⦌) (α : O _⦋1⦌) (z : (approximationFactorizations p f c α) _⦋0⦌) :
    ∃ (β : C _⦋1⦌) (σ : O _⦋2⦌), C.δ 0 β = c ∧ O.δ 1 σ = α ∧ O.δ 0 σ = f.app _ β ∧
      IsInertOver p (O.δ 2 σ) := by
  obtain ⟨z, hz⟩ := z
  have hR := of_mem_largestWith hz
  obtain ⟨Z, rfl⟩ := SSet.yonedaEquiv.surjective z
  let t := (pre (SSet.stdSimplex.δ (n := 1) 1)).app O
  let cv : Δ[0] ⟶ (ihom Δ[1]).obj O := const (diagramVertex (SSet.yonedaEquiv.symm α))
  let g₁ := lift ((ihom Δ[1]).map f) (evalAt C (stdSimplex.obj₀Equiv.symm 1))
  let g₂ : pullback t cv ⟶ _ := lift (pullback.fst t cv ≫ (pre (SSet.stdSimplex.δ 0)).app O)
    (const (X := pullback t cv) c)
  let σm := Z ≫ pullback.snd g₁ g₂ ≫ pullback.fst t cv
  let βm := Z ≫ pullback.fst g₁ g₂
  let s : O _⦋2⦌ := SSet.yonedaEquiv (diagramOf σm)
  let b : C _⦋1⦌ := SSet.yonedaEquiv (diagramOf βm)
  have hs : diagramOf σm = SSet.yonedaEquiv.symm s := (Equiv.symm_apply_apply _ _).symm
  have hb : diagramOf βm = SSet.yonedaEquiv.symm b := (Equiv.symm_apply_apply _ _).symm
  have h1 : σm ≫ t = cv := by
    simp only [σm, Category.assoc, pullback.condition, comp_const, cv]
  have hcv : cv = SSet.yonedaEquiv.symm (diagramVertex (SSet.yonedaEquiv.symm α)) :=
    SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const])
  have hα : O.δ 1 s = α := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← hs, ← diagramOf_pre, h1, hcv,
      diagramOf_diagramVertex]
  have h2 : βm ≫ (ihom Δ[1]).map f = σm ≫ (pre (SSet.stdSimplex.δ 0)).app O := by
    have := congrArg (fun k => Z ≫ k ≫ fst _ _) (pullback.condition (f := g₁) (g := g₂))
    simpa only [βm, σm, g₁, g₂, Category.assoc, lift_fst] using this
  have h3 : βm ≫ evalAt C (stdSimplex.obj₀Equiv.symm 1) = const c := by
    have := congrArg (fun k => Z ≫ k ≫ snd _ _) (pullback.condition (f := g₁) (g := g₂))
    simpa only [βm, g₁, g₂, Category.assoc, lift_snd, comp_const] using this
  have hδ0 : O.δ 0 s = f.app _ b := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← hs, ← diagramOf_pre, ← h2, diagramOf_map, hb,
      SSet.yonedaEquiv_symm_comp]
  have hc : C.δ 0 b = c := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← hb, δ_zero_comp_diagramOf, h3]
    exact SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const])
  have hγ : edgeOfArrowVertex (SSet.yonedaEquiv (σm ≫ (pre (SSet.stdSimplex.δ 2)).app O)) =
      O.δ 2 s := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← hs, ← diagramOf_pre]
    simp only [edgeOfArrowVertex, Equiv.symm_apply_apply, diagramOf]
  change IsInertOver p (edgeOfArrowVertex
    (SSet.yonedaEquiv (σm ≫ (pre (SSet.stdSimplex.δ 2)).app O))) at hR
  rw [hγ] at hR
  exact ⟨b, s, hc, hα, hδ0, hR⟩

theorem isEmpty_approximationFactorizations_of_ne {C O : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (f : C ⟶ O) (c : C _⦋0⦌) (α : O _⦋1⦌) (h : O.δ 0 α ≠ f.app _ c) :
    IsEmpty ((approximationFactorizations p f c α) _⦋0⦌) := by
  refine ⟨fun z => h ?_⟩
  obtain ⟨β, σ, hβ, hα, hf, -⟩ := approximationFactorizations_vertex_spec p f c α z
  have key : O.δ 0 (O.δ 1 σ) = O.δ 0 (O.δ 0 σ) :=
    SSet.δ_comp_δ_apply (n := 0) (i := 0) (j := 0) le_rfl σ
  rw [← hα, ← hβ, key, hf]
  exact (NatTrans.naturality_apply f (SimplexCategory.δ 0).op β).symm

theorem approximationFactorizations_vertex_iff {C O : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (f : C ⟶ O) (c : C _⦋0⦌) (α : O _⦋1⦌) :
    Nonempty ((approximationFactorizations p f c α) _⦋0⦌) ↔
      ∃ (β : C _⦋1⦌) (σ : O _⦋2⦌), C.δ 0 β = c ∧ O.δ 1 σ = α ∧ O.δ 0 σ = f.app _ β ∧
        IsInertOver p (O.δ 2 σ) := by
  refine ⟨fun ⟨z⟩ => approximationFactorizations_vertex_spec p f c α z, ?_⟩
  rintro ⟨β, σ, hβ, hα, hf, hγ⟩
  have hinj : ∀ {K X : SSet.{u}} (W W' : Δ[0] ⟶ (ihom K).obj X),
      diagramOf W = diagramOf W' → W = W' := by
    intro K X W W' h
    have e : ∀ V : Δ[0] ⟶ (ihom K).obj X, uncurry V = fst K Δ[0] ≫ diagramOf V := by
      intro V
      rw [diagramOf, ← Category.assoc, comp_lift, Category.comp_id,
        stdSimplex.isTerminalObj₀.hom_ext (fst K Δ[0] ≫ _) (snd K Δ[0]), lift_fst_snd,
        Category.id_comp]
    exact MonoidalClosed.uncurry_injective (by rw [e, e, h])
  have hy : ∀ {X : SSet.{u}} (x : X _⦋0⦌), SSet.yonedaEquiv.symm x = const x := fun x =>
    SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const])
  let t := (pre (SSet.stdSimplex.δ (n := 1) 1)).app O
  let cv : Δ[0] ⟶ (ihom Δ[1]).obj O := const (diagramVertex (SSet.yonedaEquiv.symm α))
  let g₁ := lift ((ihom Δ[1]).map f) (evalAt C (stdSimplex.obj₀Equiv.symm 1))
  let g₂ : pullback t cv ⟶ _ := lift (pullback.fst t cv ≫ (pre (SSet.stdSimplex.δ 0)).app O)
    (const (X := pullback t cv) c)
  let B : Δ[0] ⟶ (ihom Δ[1]).obj C :=
    SSet.yonedaEquiv.symm (diagramVertex (SSet.yonedaEquiv.symm β))
  let S : Δ[0] ⟶ (ihom Δ[2]).obj O :=
    SSet.yonedaEquiv.symm (diagramVertex (SSet.yonedaEquiv.symm σ))
  have hB : diagramOf B = SSet.yonedaEquiv.symm β := diagramOf_diagramVertex _
  have hS : diagramOf S = SSet.yonedaEquiv.symm σ := diagramOf_diagramVertex _
  have hcv : cv = SSet.yonedaEquiv.symm (diagramVertex (SSet.yonedaEquiv.symm α)) :=
    (hy _).symm
  have h1 : S ≫ t = 𝟙 _ ≫ cv := by
    apply hinj
    rw [Category.id_comp, diagramOf_pre, hS, stdSimplex.δ_comp_yonedaEquiv_symm, hα, hcv,
      diagramOf_diagramVertex]
  have h2 : B ≫ (ihom Δ[1]).map f = S ≫ (pre (SSet.stdSimplex.δ 0)).app O := by
    apply hinj
    rw [diagramOf_map, hB, SSet.yonedaEquiv_symm_comp, diagramOf_pre, hS,
      stdSimplex.δ_comp_yonedaEquiv_symm, hf]
  have h3 : B ≫ evalAt C (stdSimplex.obj₀Equiv.symm 1) = const c := by
    rw [← δ_zero_comp_diagramOf, hB, stdSimplex.δ_comp_yonedaEquiv_symm, hβ, hy]
  let P : Δ[0] ⟶ pullback t cv := pullback.lift S (𝟙 _) h1
  have hcond : B ≫ g₁ = P ≫ g₂ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [g₁, g₂, P, Category.assoc, lift_fst, pullback.lift_fst_assoc]
      exact h2
    · simp only [g₁, g₂, Category.assoc, lift_snd, comp_const]
      exact h3
  let Z : Δ[0] ⟶ pullback g₁ g₂ := pullback.lift B P hcond
  have hγ' : edgeOfArrowVertex (SSet.yonedaEquiv (S ≫ (pre (SSet.stdSimplex.δ 2)).app O)) =
      O.δ 2 σ := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← hS, ← diagramOf_pre]
    simp only [edgeOfArrowVertex, Equiv.symm_apply_apply, diagramOf]
  refine ⟨⟨SSet.yonedaEquiv Z, ?_⟩⟩
  rw [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion]
  refine ⟨_, ⟨Subcomplex.ofSimplex (SSet.yonedaEquiv Z), ?_, rfl⟩,
    Subcomplex.mem_ofSimplex_obj _⟩
  intro y hy'
  obtain ⟨g, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hy'
  obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
  rw [op_id, Functor.map_id_apply]
  change IsInertOver p (edgeOfArrowVertex (SSet.yonedaEquiv
    (((Z ≫ pullback.snd g₁ g₂) ≫ pullback.fst t cv) ≫ (pre (SSet.stdSimplex.δ 2)).app O)))
  rw [pullback.lift_snd, pullback.lift_fst, hγ']
  exact hγ

theorem quasicategoryOfWCat_vertex_bijective :
    Function.Bijective fun x : quasicategoryOfWCat.{u} _⦋0⦌ =>
      (⟨(quasicategoryOfWCat.forget.app _ x).obj ⟨⟨0⟩⟩, (x.obj ⟨⟨0⟩⟩).system⟩ :
        Σ C : QCat.{u}, System C.obj) := by
  have hpt : ∀ a : SimplicialThickening (ULift.{u} (Fin 1)), a = ⟨⟨0⟩⟩ := by
    rintro ⟨⟨a⟩⟩
    rw [Subsingleton.elim a 0]
  let a₀ : SimplicialThickening (ULift.{u} (Fin 1)) := ⟨⟨0⟩⟩
  have hpath : Subsingleton (a₀ ⟶ a₀) := ⟨fun p q => SimplicialThickening.Path.ext
    (Set.ext fun k => by rw [Subsingleton.elim k a₀.as]; exact iff_of_true p.left q.left)⟩
  have hs : ∀ n, Subsingleton ((EnrichedCategory.Hom (V := SSet.{u}) a₀ a₀).obj n) := fun _ =>
    ⟨fun _ _ => CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := a₀ ⟶ a₀) _ _)
      fun _ _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
  have key : toUnit _ ≫ eId SSet.{u} a₀ = 𝟙 _ := by
    ext n s
    exact (hs n).elim _ _
  let v : WCat.KanCore.{u} → quasicategoryOfWCat.{u} _⦋0⦌ := fun X =>
    ({ obj _ := X
       map _ _ := toUnit _ ≫ eId SSet.{u} X
       map_id _ := by
         rw [← Category.assoc, comp_toUnit, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
       map_comp _ _ _ := by
         rw [comp_toUnit_assoc, ← tensorHom_comp_tensorHom,
           show toUnit _ ⊗ₘ toUnit _ = toUnit _ ≫ (λ_ (𝟙_ SSet.{u})).inv from
             CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _) (toUnit_unique _ _),
           Category.assoc, Category.assoc, MonoidalCategory.tensorHom_def', Category.assoc,
           ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id] } :
      (SimplicialNerve WCat.KanCore.{u}) _⦋0⦌)
  have hv : ∀ x : quasicategoryOfWCat.{u} _⦋0⦌, x = v (x.obj a₀) := by
    intro x
    refine EnrichedFunctor.ext _ (fun a => by rw [hpt a]) fun a b => ?_
    obtain rfl := hpt a
    obtain rfl := hpt b
    rw [eqToHom_refl, Category.comp_id]
    change x.map a₀ a₀ = toUnit _ ≫ eId SSet.{u} (x.obj a₀)
    rw [← Category.id_comp (x.map a₀ a₀), ← key, Category.assoc, x.map_id]
  constructor
  · intro x y hxy
    change (⟨(x.obj a₀).carrier, (x.obj a₀).system⟩ : Σ C : QCat.{u}, System C.obj) =
      ⟨(y.obj a₀).carrier, (y.obj a₀).system⟩ at hxy
    have hobj : x.obj a₀ = y.obj a₀ := by
      generalize x.obj a₀ = X at hxy
      generalize y.obj a₀ = Y at hxy
      obtain ⟨C, W⟩ := X
      obtain ⟨C', W'⟩ := Y
      obtain ⟨rfl, h⟩ := Sigma.mk.inj hxy
      cases eq_of_heq h
      rfl
    calc x = v (x.obj a₀) := hv x
      _ = v (y.obj a₀) := by rw [hobj]
      _ = y := (hv y).symm
  · rintro ⟨C, W⟩
    exact ⟨v ⟨C, W⟩, rfl⟩

end ApproximationSanity
end
