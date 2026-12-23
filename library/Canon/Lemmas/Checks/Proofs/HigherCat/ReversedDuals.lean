import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Reversed
import Canon.Lemmas.HigherCat.AdjunctionNamed
import Canon.Lemmas.HigherCat.CutIndex

/-!
# Duals on either side

The bar construction of a functor from Segal's category `Γ` is unchanged when its first direction is
read backwards, since `Γ` does not order the factors of a product. An adjunction between
1-morphisms, read backwards, is one with the two adjoints exchanged. So an object of a symmetric
monoidal higher category is a dual of each of its duals, by the same coevaluation and evaluation up
to invertible 2-morphisms.

## Main results

* `Checks.DualizableDegrees.exists_unitCounitCellOf_reverseFirst`: adjunctions read backwards.
* `Checks.DualizableDegrees.exists_reverseFirst_hom`: the bar construction read backwards.
* `Checks.DualizableDegrees.exists_unitCounitCellOf_swap`: duals on either side.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace Checks.DualizableDegrees

section Inverse

variable {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z) {a b v w : HoArrow Z}
  (hab : HoArrow.IsComposite a b (HoArrow.id a.src))
  (hba : HoArrow.IsComposite b a (HoArrow.id a.tgt))
include hZ hab hba

/-- An invertible first factor is moved to the other side of a composition. -/
theorem isComposite_of_inverse (h : HoArrow.IsComposite a v w) : HoArrow.IsComposite b w v := by
  obtain ⟨h₁, h₂, h₃⟩ := h.endpoints
  obtain ⟨k₁, -, k₃⟩ := hab.endpoints
  obtain ⟨x, y, f⟩ := a
  obtain ⟨y₁, x₁, g⟩ := b
  obtain ⟨y₂, z, s⟩ := v
  obtain ⟨x₂, z₁, t⟩ := w
  obtain rfl : y = y₁ := k₁
  obtain rfl : x = x₁ := k₃
  obtain rfl : y = y₂ := h₁
  obtain rfl : x₂ = x := h₂
  obtain rfl : z₁ = z := h₃
  let f' : (⟨x₂⟩ : HoPoint hZ) ⟶ ⟨y⟩ := f
  let g' : (⟨y⟩ : HoPoint hZ) ⟶ ⟨x₂⟩ := g
  let s' : (⟨y⟩ : HoPoint hZ) ⟶ ⟨z₁⟩ := s
  let t' : (⟨x₂⟩ : HoPoint hZ) ⟶ ⟨z₁⟩ := t
  have e₁ : g' ≫ f' = 𝟙 _ := (HoPoint.isComposite_arrow_iff g' f' (𝟙 _)).1 hba
  have e₂ : f' ≫ s' = t' := (HoPoint.isComposite_arrow_iff f' s' t').1 h
  exact (HoPoint.isComposite_arrow_iff g' t' s').2 (by rw [← e₂, reassoc_of% e₁])

/-- A left inverse of an invertible arrow is a right inverse. -/
theorem isComposite_of_left_inverse (h : HoArrow.IsComposite v a (HoArrow.id a.tgt)) :
    HoArrow.IsComposite a v (HoArrow.id a.src) := by
  obtain ⟨h₁, h₂, h₃⟩ := h.endpoints
  obtain ⟨k₁, -, k₃⟩ := hab.endpoints
  obtain ⟨x, y, f⟩ := a
  obtain ⟨y₁, x₁, g⟩ := b
  obtain ⟨y₂, x₂, s⟩ := v
  obtain rfl : y = y₁ := k₁
  obtain rfl : x = x₁ := k₃
  obtain rfl : x₂ = x := h₁
  obtain rfl : y = y₂ := h₂
  let f' : (⟨x₂⟩ : HoPoint hZ) ⟶ ⟨y⟩ := f
  let g' : (⟨y⟩ : HoPoint hZ) ⟶ ⟨x₂⟩ := g
  let s' : (⟨y⟩ : HoPoint hZ) ⟶ ⟨x₂⟩ := s
  have e₁ : f' ≫ g' = 𝟙 _ := (HoPoint.isComposite_arrow_iff f' g' (𝟙 _)).1 hab
  have e₂ : s' ≫ f' = 𝟙 _ := (HoPoint.isComposite_arrow_iff s' f' (𝟙 _)).1 h
  exact (HoPoint.isComposite_arrow_iff f' s' (𝟙 _)).2 (by
    rw [← e₁, ← Category.comp_id s', ← e₁, reassoc_of% e₂])

/-- A right inverse of an invertible arrow is a left inverse. -/
theorem isComposite_of_right_inverse (h : HoArrow.IsComposite a v (HoArrow.id a.src)) :
    HoArrow.IsComposite v a (HoArrow.id a.tgt) := by
  have e := isComposite_of_inverse hZ hab hba h
  obtain ⟨h₁, h₂, h₃⟩ := h.endpoints
  obtain ⟨k₁, -, k₃⟩ := hab.endpoints
  obtain ⟨x, y, f⟩ := a
  obtain ⟨y₁, x₁, g⟩ := b
  obtain ⟨y₂, x₂, s⟩ := v
  obtain rfl : y = y₁ := k₁
  obtain rfl : x = x₁ := k₃
  obtain rfl : y = y₂ := h₁
  obtain rfl : x = x₂ := h₃
  let g' : (⟨y⟩ : HoPoint hZ) ⟶ ⟨x⟩ := g
  let s' : (⟨y⟩ : HoPoint hZ) ⟶ ⟨x⟩ := s
  have e' : g' ≫ 𝟙 _ = s' := (HoPoint.isComposite_arrow_iff g' (𝟙 _) s').1 e
  obtain rfl : g = s := (Category.comp_id g').symm.trans e'
  exact hba

end Inverse

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- **Adjunctions read backwards.** With the first direction reversed an adjunction presents the
one with the two adjoints exchanged; its unit and its counit are the old ones after invertible
2-morphisms. -/
theorem exists_unitCounitCellOf_reverseFirst (hY : IsSegalSpace (Y _⦋1⦌))
    {ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌} {η ε : HoArrow (Y _⦋1⦌)} (h : UnitCounitCellOf Y ω η ε) :
    ∃ η' ε' i j : HoArrow (Y _⦋1⦌), UnitCounitCellOf (reverseFirst.obj Y) ω η' ε' ∧
      i.IsIso ∧ HoArrow.IsComposite i η η' ∧ j.IsIso ∧ HoArrow.IsComposite j ε ε' := by
  obtain ⟨T, T', η', ε', lη, εl, ηr, rε, hTs, hTt, hT, hT', hηs, hηt, hεs, hεt, hη, hε,
    ⟨C, hCs, hCt, hC2, hC0, hC1⟩, ⟨D, hDs, hDt, hD2, hD0, hD1⟩, ⟨A, hAs, hAt, hA2, hA0, hA1⟩,
    ⟨B, hBs, hBt, hB2, hB0, hB1⟩, ⟨z, hz, hz'⟩, ⟨w, hw, hw'⟩⟩ := h
  have hTs' : T'.src = triangleOf Y ω 2 3 4 := hT.endpoints.1.symm.trans hTt
  have hTt' : T'.tgt = triangleOf Y ω 0 1 2 := hT'.endpoints.1.trans hTs
  have hTT : HoArrow.IsComposite T' T (HoArrow.id T'.src) := by rwa [hTs', ← hTt]
  have hTT' : HoArrow.IsComposite T T' (HoArrow.id T'.tgt) := by rwa [hTt', ← hTs]
  have map₁ : ∀ φ : Y _⦋2⦌ ⟶ Y _⦋1⦌, HoArrow.IsComposite (T'.map φ) (T.map φ)
      (HoArrow.id (T'.map φ).src) := fun φ => by
    have := hTT.map φ
    rwa [HoArrow.map_id_arrow] at this
  have map₂ : ∀ φ : Y _⦋2⦌ ⟶ Y _⦋1⦌, HoArrow.IsComposite (T.map φ) (T'.map φ)
      (HoArrow.id (T'.map φ).tgt) := fun φ => by
    have := hTT'.map φ
    rwa [HoArrow.map_id_arrow] at this
  have iso : ∀ φ : Y _⦋2⦌ ⟶ Y _⦋1⦌, (T'.map φ).IsIso := fun φ =>
    ⟨⟨_, map₁ φ⟩, _, map₂ φ⟩
  have r₂ : ∀ i : Fin 3, (reverseFirst.obj Y).δ i = Y.δ i.rev := fun i =>
    congrArg (fun θ => Y.map (Quiver.Hom.op θ)) (SimplexCategory.rev_map_δ i)
  have r₁ : (reverseFirst.obj Y).δ (1 : Fin 2) = Y.δ (0 : Fin 2) :=
    congrArg (fun θ => Y.map (Quiver.Hom.op θ)) (SimplexCategory.rev_map_δ (1 : Fin 2))
  have r₀ : (reverseFirst.obj Y).σ (0 : Fin 1) = Y.σ (0 : Fin 1) :=
    congrArg (fun θ => Y.map (Quiver.Hom.op θ)) (SimplexCategory.rev_map_σ (0 : Fin 1))
  have vertex : Y.δ (2 : Fin 3) ≫ Y.δ (0 : Fin 2) = Y.δ (0 : Fin 3) ≫ Y.δ (1 : Fin 2) := by
    simp only [SimplicialObject.δ]
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
      show SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) by decide]
  have e : ∀ a b : Fin 5, a ≤ b →
      edgeOf Y ω b.rev a.rev = edgeOf (reverseFirst.obj Y) ω a b :=
    fun a b h => (edgeOf_reverseFirst ω h).symm
  have t : ∀ a b c : Fin 5, a ≤ b → b ≤ c →
      triangleOf Y ω c.rev b.rev a.rev = triangleOf (reverseFirst.obj Y) ω a b c :=
    fun a b c h h' => (triangleOf_reverseFirst ω h h').symm
  have f : ∀ (W : HoArrow (Y _⦋2⦌)) (i i' : Fin 3) (v : HoArrow (Y _⦋1⦌)), i.rev = i' →
      W.map (Y.δ i') = v → W.map ((reverseFirst.obj Y).δ i) = v := by
    rintro W i _ v rfl hv
    rw [r₂]
    exact hv
  refine ⟨η', ε', ((T'.map (Y.δ 0)).map (Y.δ 1)).map (Y.σ 0), T'.map (Y.δ 1), ?_, ?_, hη,
    iso _, hε⟩
  · refine ⟨T', T, η, ε, ηr, rε, lη, εl, hTs'.trans (t 0 1 2 (by decide) (by decide)),
      hTt'.trans (t 2 3 4 (by decide) (by decide)), hTT, hTT', ?_,
      hη.endpoints.2.2.trans (hηt.trans (e 1 3 (by decide))), ?_,
      hε.endpoints.2.2.trans (hεt.trans (e 2 2 (by decide))), ?_, ?_,
      ⟨A, hAs.trans (t 0 1 1 (by decide) (by decide)), hAt.trans (t 0 1 3 (by decide) (by decide)),
        f A 2 0 _ rfl (hA0.trans (congrArg HoArrow.id (e 0 1 (by decide)))), f A 0 2 _ rfl hA2,
        f A 1 1 _ rfl hA1⟩,
      ⟨B, hBs.trans (t 0 2 3 (by decide) (by decide)), hBt.trans (t 2 2 3 (by decide) (by decide)),
        f B 2 0 _ rfl hB0, f B 0 2 _ rfl (hB2.trans (congrArg HoArrow.id (e 2 3 (by decide)))),
        f B 1 1 _ rfl hB1⟩,
      ⟨C, hCs.trans (t 3 3 4 (by decide) (by decide)), hCt.trans (t 1 3 4 (by decide) (by decide)),
        f C 2 0 _ rfl hC0, f C 0 2 _ rfl (hC2.trans (congrArg HoArrow.id (e 3 4 (by decide)))),
        f C 1 1 _ rfl hC1⟩,
      ⟨D, hDs.trans (t 1 2 4 (by decide) (by decide)), hDt.trans (t 1 2 2 (by decide) (by decide)),
        f D 2 0 _ rfl (hD0.trans (congrArg HoArrow.id (e 1 2 (by decide)))), f D 0 2 _ rfl hD2,
        f D 1 1 _ rfl hD1⟩, ⟨w, hw, ?_⟩, ⟨z, hz, ?_⟩⟩
    · exact (congrArg HoArrow.src hA2).symm.trans
        ((congrArg (((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌)) hAs).trans
          ((δ_two_triangleOf ω 3 3 4).trans (e 1 1 (by decide))))
    · exact (congrArg HoArrow.src hB0).symm.trans
        ((congrArg (((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌)) hBs).trans
          ((δ_zero_triangleOf ω (by decide) (by decide)).trans (e 0 2 (by decide))))
    · have h₁ : ((T.map ((reverseFirst.obj Y).δ 0)).map ((reverseFirst.obj Y).δ 1)).map
          ((reverseFirst.obj Y).σ 0) = T.map (Y.δ 0 ≫ Y.δ 1 ≫ Y.σ 0) := by
        rw [f T 0 2 _ rfl rfl, r₁, r₀, ← Category.assoc (Y.δ (0 : Fin 3)), ← vertex]
        exact (HoArrow.map_map _ _ _).trans (HoArrow.map_map _ _ _)
      have h₂ : ((T'.map (Y.δ 0)).map (Y.δ 1)).map (Y.σ 0) =
          T'.map (Y.δ 0 ≫ Y.δ 1 ≫ Y.σ 0) := by
        rw [HoArrow.map_map, HoArrow.map_map]
      rw [h₂] at hη
      exact h₁ ▸ isComposite_of_inverse hY (map₁ _) (map₂ _) hη
    · exact (f T 1 1 _ rfl rfl).symm ▸ isComposite_of_inverse hY (map₁ _) (map₂ _) hε
    · have s₁ : (T'.map (Y.δ 2)).src = edgeOf (reverseFirst.obj Y) ω 1 2 :=
        (congrArg (((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌)) hTs').trans
          ((δ_two_triangleOf ω 2 3 4).trans (e 1 2 (by decide)))
      have s₂ : (T'.map (Y.δ 2)).tgt = edgeOf Y ω 0 1 :=
        (congrArg (((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌)) hTt').trans (δ_two_triangleOf ω 0 1 2)
      rw [f T' 0 2 _ rfl rfl, ← s₁]
      rw [← s₂] at hw'
      exact isComposite_of_left_inverse hY (map₁ (Y.δ 2)) (map₂ (Y.δ 2)) hw'
    · have s₁ : (T.map (Y.δ 0)).src = edgeOf Y ω 1 2 :=
        (congrArg (((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌)) hTs).trans
          (δ_zero_triangleOf ω (by decide) (by decide))
      have s₂ : (T.map (Y.δ 0)).tgt = edgeOf (reverseFirst.obj Y) ω 0 1 :=
        (congrArg (((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌)) hTt).trans
          ((δ_zero_triangleOf ω (by decide) (by decide)).trans (e 0 1 (by decide)))
      rw [f T 2 0 _ rfl rfl, ← s₂]
      rw [← s₁] at hz'
      have u₁ := hT.map (Y.δ 0)
      have u₂ := hT'.map (Y.δ 0)
      rw [HoArrow.map_id_arrow] at u₁ u₂
      exact isComposite_of_right_inverse hY u₁ u₂ hz'
  · rw [HoArrow.map_map, HoArrow.map_map]
    exact iso _

section Bar

/-- A monotone map read backwards induces the same pointed map up to the sign of the labels. -/
theorem cutIndex_rev {n m : ℕ} {f g : Fin (n + 1) →o Fin (m + 1)}
    (h : ∀ i, g i = (f i.rev).rev) (j : Fin (m + 1)) : cutIndex g (-j) = -cutIndex f j := by
  rcases eq_or_ne j 0 with rfl | hj
  · rw [neg_zero, cutIndex_zero, cutIndex_zero, neg_zero]
  have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
  have hn : ((-j : Fin (m + 1)) : ℕ) = m + 1 - j := by
    rw [Fin.val_neg', Nat.mod_eq_of_lt]
    omega
  rcases Fin.eq_zero_or_eq_succ (cutIndex f j) with e | ⟨d, e⟩
  · rw [e, neg_zero, cutIndex_eq_zero_iff, h, h, Fin.rev_zero, Fin.rev_last, Fin.le_def,
      Fin.lt_def, Fin.val_rev, Fin.val_rev, hn]
    have e' := (cutIndex_eq_zero_iff _ _).1 e
    rw [Fin.le_def, Fin.lt_def] at e'
    omega
  · have hd : -d.succ = d.rev.succ := Fin.ext (by
      rw [Fin.val_neg', Nat.mod_eq_of_lt] <;> simp only [Fin.val_succ, Fin.val_rev] <;> omega)
    rw [e, hd, cutIndex_eq_succ_iff, h, h, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev, Fin.le_def,
      Fin.lt_def, Fin.val_rev, Fin.val_rev, hn]
    have e' := (cutIndex_eq_succ_iff _ _ _).1 e
    rw [Fin.le_def, Fin.lt_def] at e'
    omega

/-- Reading the simplices backwards is, after Segal's functor, the sign of the labels. -/
def reversal : SimplexCategory.rev.op ⋙ SegalGamma.ofSimplex ⟶ SegalGamma.ofSimplex where
  app k := InducedCategory.homMk
    { toFun := fun j : Fin (k.unop.len + 1) => -j
      map_point := neg_zero }
  naturality k l f := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext (j : Fin (k.unop.len + 1))
    refine (cutIndex_rev (f := (SimplexCategory.rev.map f.unop).toOrderHom)
      (g := f.unop.toOrderHom) (fun i => ?_) j).symm
    exact (Fin.rev_rev _).symm.trans (congrArg Fin.rev
      ((SimplexCategory.rev_map_apply f.unop i.rev).trans
        (by rw [Fin.rev_rev])).symm)

/-- The sign does nothing to the labels `0` and `1`. -/
theorem reversal_app_one : reversal.app (op ⦋1⦌) = 𝟙 (SegalGamma.ofSimplex.obj (op ⦋1⦌)) := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  revert j
  show ∀ j : Fin 2, -j = j
  decide

variable (N : ℕ)

/-- The directions after the first of the multi-index of 1-morphisms and 2-morphisms. -/
def secondIndexFunctor : SimplexCategory ⥤ (Fin N → SimplexCategory) :=
  Functor.prod' ((Functor.const _).obj ⦋0⦌) (𝟭 _) ⋙ cellIndexFunctor 1 (N + 1) ⋙ unconsFunctor N ⋙
    CategoryTheory.Prod.snd _ _

/-- The multi-index of 1-morphisms and 2-morphisms, split into its first entry and the others. -/
theorem cellIndexFunctor_comp_unconsFunctor :
    cellIndexFunctor 1 (N + 1) ⋙ unconsFunctor N = (𝟭 _).prod (secondIndexFunctor N) := by
  refine congrArg (Functor.prod' (CategoryTheory.Prod.fst _ _)) (Functor.pi_ext
    (cellIndexFunctor 1 (N + 1) ⋙ unconsFunctor N ⋙ CategoryTheory.Prod.snd _ _)
    (CategoryTheory.Prod.snd _ _ ⋙ secondIndexFunctor N) fun i => ?_)
  have key : ∀ F : SimplexCategory × SimplexCategory ⥤ SimplexCategory,
      F = CategoryTheory.Prod.snd _ _ ∨ F = (Functor.const _).obj ⦋0⦌ →
      F = CategoryTheory.Prod.snd _ _ ⋙ Functor.prod' ((Functor.const _).obj ⦋0⦌) (𝟭 _) ⋙ F := by
    rintro _ (rfl | rfl) <;> rfl
  refine key (cellIndexFunctor 1 (N + 1) ⋙ Pi.eval _ i.succ) ?_
  rw [cellIndexFunctor, Functor.pi'_eval, if_neg (by simp), if_neg (by simp)]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

variable {N} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} N)

/-- The 1-morphisms and 2-morphisms of the bar construction are the objects and 1-morphisms of the
values of `A` at the simplices. -/
theorem cells_deloopingSpace :
    (deloopingSpace A).cells 1 = SegalGamma.ofSimplex ⋙ A ⋙
      (Functor.whiskeringLeft _ _ _).obj (secondIndexFunctor N).op := by
  refine Eq.trans ?_ (Functor.curry_obj_uncurry_obj _)
  show Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
    (cellIndexFunctor 1 (N + 1) ⋙ unconsFunctor N).op ⋙ (prodOpEquiv SimplexCategory).functor ⋙
      Functor.uncurry.obj (SegalGamma.ofSimplex ⋙ A)) = _
  rw [cellIndexFunctor_comp_unconsFunctor]
  rfl

/-- The bar construction read backwards in its first direction maps to itself, by the identity on
1-morphisms. -/
theorem exists_reverseFirst_hom :
    ∃ ρ : reverseFirst.obj ((deloopingSpace A).cells 1) ⟶ (deloopingSpace A).cells 1,
      ρ.app (op ⦋1⦌) = 𝟙 (((deloopingSpace A).cells 1) _⦋1⦌) := by
  rw [cells_deloopingSpace]
  refine ⟨Functor.whiskerRight reversal (A ⋙
    (Functor.whiskeringLeft _ _ _).obj (secondIndexFunctor N).op), ?_⟩
  exact (congrArg (A ⋙ (Functor.whiskeringLeft _ _ _).obj (secondIndexFunctor N).op).map
    reversal_app_one).trans (CategoryTheory.Functor.map_id _ _)

/-- **Duals on either side.** An adjunction between two objects, as 1-morphisms of the bar
construction, gives one with the two exchanged; its unit and its counit are the old ones after
invertible 2-morphisms. -/
theorem exists_unitCounitCellOf_swap (hA : IsSegalSpace (((deloopingSpace A).cells 1) _⦋1⦌))
    {ω : ((((deloopingSpace A).cells 1) _⦋4⦌) _⦋0⦌) _⦋0⦌}
    {η ε : HoArrow (((deloopingSpace A).cells 1) _⦋1⦌)}
    (h : UnitCounitCellOf ((deloopingSpace A).cells 1) ω η ε) :
    ∃ ω' η' ε', UnitCounitCellOf ((deloopingSpace A).cells 1) ω' η' ε' ∧
      edgeOf ((deloopingSpace A).cells 1) ω' 1 2 = edgeOf ((deloopingSpace A).cells 1) ω 2 3 ∧
      edgeOf ((deloopingSpace A).cells 1) ω' 2 3 = edgeOf ((deloopingSpace A).cells 1) ω 1 2 ∧
      (∃ i, i.IsIso ∧ HoArrow.IsComposite i η η') ∧ ∃ j, j.IsIso ∧ HoArrow.IsComposite j ε ε' := by
  obtain ⟨η', ε', i, j, h', hi, hη, hj, hε⟩ := exists_unitCounitCellOf_reverseFirst hA h
  obtain ⟨ρ, hρ⟩ := exists_reverseFirst_hom A
  have hid : ∀ a : HoArrow (((deloopingSpace A).cells 1) _⦋1⦌), a.map (ρ.app (op ⦋1⦌)) = a := by
    intro a
    rw [hρ]
    exact HoPoint.map_id_arrow_eq a
  have h₁ := h'.map ρ
  have edge : ∀ {a b : Fin 5}, a ≤ b → edgeOf ((deloopingSpace A).cells 1)
      (((ρ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) a b =
        edgeOf ((deloopingSpace A).cells 1) ω b.rev a.rev := fun {a b} hab =>
    (edgeOf_map ρ ω a b).trans ((congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌)
      (edgeOf (reverseFirst.obj ((deloopingSpace A).cells 1)) ω a b)) hρ).trans
        (edgeOf_reverseFirst ω hab))
  refine ⟨_, _, _, h₁, edge (by decide), edge (by decide), ⟨i, hi, ?_⟩, j, hj, ?_⟩
  · exact (hid η').symm ▸ hη
  · exact (hid ε').symm ▸ hε

end Bar

end Checks.DualizableDegrees
