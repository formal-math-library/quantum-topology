import Canon.AlgebraicTopology.Quasicategory.TangentCorrespondence

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite

noncomputable section

namespace SSet

/-- A simplex of `Δ¹ × Δ¹` lies in `K` iff its first coordinate is at most its second at
every vertex. -/
theorem mem_upperTriangle_iff {m : SimplexCategoryᵒᵖ} (x : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj m) :
    x ∈ upperTriangle.obj m ↔
      ∀ i, (stdSimplex.objEquiv x.1).toOrderHom i ≤ (stdSimplex.objEquiv x.2).toOrderHom i := by
  constructor
  · intro hx i
    simp only [upperTriangle, Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
      Set.mem_sUnion] at hx
    obtain ⟨_, ⟨B, hB, rfl⟩, hxB⟩ := hx
    exact hB _ (B.map (SimplexCategory.const ⦋0⦌ m.unop i).op hxB)
  · intro hx
    exact le_sSup (s := Set.ofPred fun B : (Δ[1] ⊗ Δ[1] : SSet.{u}).Subcomplex =>
        ∀ s ∈ B.obj (op ⦋0⦌), stdSimplex.obj₀Equiv s.1 ≤ stdSimplex.obj₀Equiv s.2)
      (a := { obj := fun m => {x | ∀ i, (stdSimplex.objEquiv x.1).toOrderHom i ≤
          (stdSimplex.objEquiv x.2).toOrderHom i}
              map := fun θ _ hx i => hx (θ.unop.toOrderHom i) })
      (fun s hs => hs 0) m hx

/-- Over `0`, `Ā` is `{0} × A`: `(t, a)` with `f a` at `0` lies in `Ā` iff `t` is at `0`. -/
theorem mem_deltaOneBar_iff_of_over_zero {A : SSet.{u}} (f : A ⟶ Δ[1]) {m : SimplexCategoryᵒᵖ}
    (x : (Δ[1] ⊗ A).obj m) (hf : ∀ i, (stdSimplex.objEquiv (f.app m x.2)).toOrderHom i = 0) :
    x ∈ (deltaOneBar f).obj m ↔ ∀ i, (stdSimplex.objEquiv x.1).toOrderHom i = 0 := by
  refine (mem_upperTriangle_iff (x := ((x.1, f.app m x.2) : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj m))).trans
    ?_
  constructor
  · intro h i
    exact Fin.le_zero_iff.1 ((h i).trans_eq (hf i))
  · intro h i
    exact (h i).trans_le (Fin.zero_le _)

/-- Over `1`, `Ā` is all of `Δ¹ × A`. -/
theorem mem_deltaOneBar_of_over_one {A : SSet.{u}} (f : A ⟶ Δ[1]) {m : SimplexCategoryᵒᵖ}
    (x : (Δ[1] ⊗ A).obj m) (hf : ∀ i, (stdSimplex.objEquiv (f.app m x.2)).toOrderHom i = 1) :
    x ∈ (deltaOneBar f).obj m := by
  refine (mem_upperTriangle_iff (x := ((x.1, f.app m x.2) : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj m))).2
    fun i => ?_
  exact (Fin.le_last _).trans_eq (hf i).symm

/-- `ψ_A` is the graph of `f`: it sends `a` to `(f a, a)`. -/
theorem deltaOneBarIncl_app_coe {A : SSet.{u}} (f : A ⟶ Δ[1]) {m : SimplexCategoryᵒᵖ}
    (a : A.obj m) : ((deltaOneBarIncl f).app m a).1 = (f.app m a, a) := rfl

/-- Over the vertex `0`, `ψ_A : A ⟶ Ā` is an isomorphism. -/
theorem isIso_deltaOneBarIncl_const_zero (A : SSet.{u}) :
    IsIso (deltaOneBarIncl (const (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[1])) := by
  refine ⟨⟨(deltaOneBar (const (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[1])).ι ≫ snd _ _, ?_, ?_⟩⟩
  · change lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ snd _ _ = 𝟙 A
    exact lift_snd _ _
  · apply SSet.hom_ext
    intro m
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨t, a⟩, h⟩
    have h' := (mem_upperTriangle_iff _).1 h
    exact Subtype.ext (Prod.ext (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => (Fin.le_zero_iff.1 (h' i)).symm)))) rfl)

/-- The fibre of `M₀(C)` over `0` is `C`: over the constant `n`-simplex at `0`, `q` is a bijection
from the `n`-simplices of `M₀(C)` onto `C_n`. -/
theorem existsUnique_toBase_over_zero (C : SSet.{u}) (n : ℕ) (c : C _⦋n⦌) :
    ∃! τ : (deltaOneBar (const (stdSimplex.obj₀Equiv.symm 0) : Δ[n] ⟶ Δ[1]) : SSet.{u}) ⟶ C,
      (fundamentalCorrespondence.toBase C).app (op ⦋n⦌)
        (Sigma.mk (const (stdSimplex.obj₀Equiv.symm 0) : Δ[n] ⟶ Δ[1]) τ) = c := by
  have := isIso_deltaOneBarIncl_const_zero (Δ[n] : SSet.{u})
  refine ⟨inv (deltaOneBarIncl (const (stdSimplex.obj₀Equiv.symm 0) : Δ[n] ⟶ Δ[1])) ≫
    yonedaEquiv.symm c, ?_, fun τ hτ => ?_⟩
  · change yonedaEquiv (deltaOneBarIncl (const (stdSimplex.obj₀Equiv.symm 0) : Δ[n] ⟶ Δ[1]) ≫
      inv (deltaOneBarIncl (const (stdSimplex.obj₀Equiv.symm 0) : Δ[n] ⟶ Δ[1])) ≫
        yonedaEquiv.symm c) = c
    rw [IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  · change yonedaEquiv (deltaOneBarIncl (const (stdSimplex.obj₀Equiv.symm 0) : Δ[n] ⟶ Δ[1]) ≫ τ) = c
      at hτ
    exact (IsIso.eq_inv_comp _).2
      (yonedaEquiv.injective (hτ.trans (yonedaEquiv.apply_symm_apply c).symm))

/-- The vertex of `M₀(C)` over `1` given by an arrow `e` of `C` (an object of
`Fun(Δ¹, C)`). -/
def tangentArrowVertex (C : SSet.{u}) (e : C _⦋1⦌) : (fundamentalCorrespondence C) _⦋0⦌ :=
  Sigma.mk (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1])
    ((deltaOneBar (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1])).ι ≫ fst _ _ ≫
      yonedaEquiv.symm e)

/-- Over `1`, `p` takes the arrow `e : A → B` of `C` to the vertex `1` and `q` takes it to its
target `B`: the fibre over `1` is `Fun(Δ¹, C)` with `q` evaluation at `1`. -/
theorem tangentArrowVertex_proj (C : SSet.{u}) (e : C _⦋1⦌) :
    (fundamentalCorrespondence.toDeltaOne C).app _ (tangentArrowVertex C e) =
        stdSimplex.obj₀Equiv.symm 1 ∧
      (fundamentalCorrespondence.toBase C).app _ (tangentArrowVertex C e) = C.δ 0 e := by
  refine ⟨yonedaEquiv_const _, ?_⟩
  change yonedaEquiv (lift (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) (𝟙 Δ[0]) ≫
    fst _ _ ≫ yonedaEquiv.symm e) = C.δ 0 e
  rw [lift_fst_assoc, ← stdSimplex.δ_zero_eq_const, stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.apply_symm_apply]

/-- Over the constant simplex at `0`, `MT(C)` and `M₀(C)` agree: each `τ : Ā ⟶ C` extends uniquely
to a section of the tangent-correspondence presheaf (`A₁` is empty). -/
theorem existsUnique_tangentCorrespondencePresheaf_over_zero (C T : SSet.{u})
    (G : T ⟶ (ihom Δ[1]).obj C) (n : ℕ)
    (τ : (deltaOneBar (const (stdSimplex.obj₀Equiv.symm 0) : Δ[n] ⟶ Δ[1]) : SSet.{u}) ⟶ C) :
    ∃! w : (tangentCorrespondencePresheaf C G).toFunctor.obj
      (op (Over.mk (const (stdSimplex.obj₀Equiv.symm 0) : Δ[n] ⟶ Δ[1]))), w.1.1 = τ := by
  have hempty : ∀ (m : SimplexCategoryᵒᵖ) (a : ((fiberOverOne
      (const (stdSimplex.obj₀Equiv.symm 0) : Δ[n] ⟶ Δ[1]) : SSet.{u}).obj m)), False :=
    fun m a => Fin.zero_ne_one' (Finset.mem_singleton.1
      (a.2 (Finset.mem_image_of_mem _ (Finset.mem_univ 0))))
  let y0 : (fiberOverOne (const (stdSimplex.obj₀Equiv.symm 0) : Δ[n] ⟶ Δ[1]) : SSet.{u}) ⟶ T :=
    { app := fun m => ↾fun a => (hempty m a).elim
      naturality := by
        intro m _ _
        exact ConcreteCategory.hom_ext _ _ fun a => (hempty m a).elim }
  have hcompat : fiberOverOneToBar (const (stdSimplex.obj₀Equiv.symm 0) : Δ[n] ⟶ Δ[1]) ≫ τ =
      uncurry (y0 ≫ G) :=
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => (hempty m x.2).elim
  refine ⟨Subtype.mk (τ, y0) hcompat, rfl, fun w hw => ?_⟩
  obtain ⟨⟨τ', y'⟩, h'⟩ := w
  obtain rfl : τ' = τ := hw
  obtain rfl : y' = y0 :=
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun a => (hempty m a).elim
  rfl

/-- Over the vertex `1`, a section of the tangent-correspondence presheaf is determined by its
`T_C`-component: the `C`-component is forced by the compatibility through `G`. -/
theorem tangentCorrespondencePresheaf_ext_over_one (C T : SSet.{u})
    (G : T ⟶ (ihom Δ[1]).obj C)
    (w w' : (tangentCorrespondencePresheaf C G).toFunctor.obj
      (op (Over.mk (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]))))
    (h : w.1.2 = w'.1.2) : w = w' := by
  obtain ⟨⟨τ, y⟩, hw⟩ := w
  obtain ⟨⟨τ', y'⟩, hw'⟩ := w'
  obtain rfl : y = y' := h
  have hall : ∀ (m : SimplexCategoryᵒᵖ) (a : (Δ[0] : SSet.{u}).obj m),
      a ∈ (fiberOverOne (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1])).obj m := by
    intro m a k hk
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
    exact Finset.mem_singleton_self _
  have key : τ = τ' := by
    apply SSet.hom_ext
    intro m
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨t, a⟩, hta⟩
    exact congrArg (fun φ => φ.app m (t, Subtype.mk a (hall m a)))
      ((hw : _ = uncurry (y ≫ G)).trans (hw' : _ = uncurry (y ≫ G)).symm)
  subst key
  rfl

end SSet
