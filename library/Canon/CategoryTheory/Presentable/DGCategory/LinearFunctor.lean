import Canon.CategoryTheory.Presentable.DGCategory

/-!
# Linear functors

Let an infinity-category `C` with a tensor product act on `M` and on `M'`.  A linear functor is a
functor `F : M ⟶ M'` with a natural equivalence `F(c · m) ⟶ c · F(m)` that respects the
associativity and the unit of the two actions.  The linearity can also be asked for the objects of
some `W ⟶ C` alone, for example for the compact ones.

The laws are equations between natural transformations up to homotopy.  The higher coherences are
left out: the full notion is `InfinityCat.linearFunctors`.

## Main definitions

* `ComplementaryLemmas.comparedFunctors`: functors with a natural transformation `F(w · m) ⟶ w · F(m)`.
* `ComplementaryLemmas.IsOplaxLinear`: the laws for the associativity and for the unit.
* `ComplementaryLemmas.linearFunctors`, `ComplementaryLemmas.linearFunctorsOver`: the linear functors.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SSet

namespace ComplementaryLemmas

variable {C W M M' : SSet.{u}}

theorem componentwiseInvertible_congr {X Y : SSet.{u}} {f g f' g' : X ⟶ Y} {H : Homotopy f g}
    {H' : Homotopy f' g'} (h : H.h = H'.h) (hH : H.ComponentwiseInvertible) :
    H'.ComponentwiseInvertible := by
  obtain rfl : f = f' := by rw [← H.h₀, ← H'.h₀, h]
  obtain rfl : g = g' := by rw [← H.h₁, ← H'.h₁, h]
  obtain rfl : H = H' := RelativeMorphism.Homotopy.ext h
  exact hH

/-- The simplicial set of functors `F : M ⟶ M'` with a natural transformation
`F(w · m) ⟶ w · F(m)`, for two maps `W × M ⟶ M` and `W × M' ⟶ M'` written `w · m`.  No law is
asked. -/
noncomputable def comparedFunctors (a : W ⊗ M ⟶ M) (a' : W ⊗ M' ⟶ M') : SSet.{u} :=
  pullback (yonedaBifibration ((ihom (W ⊗ M)).obj M')) (lift ((pre a).app M')
    (curry (lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ (ihom.ev M).app M') ≫
      a')))

namespace comparedFunctors

variable {a : W ⊗ M ⟶ M} {a' : W ⊗ M' ⟶ M'}

/-- The functor `F`. -/
noncomputable def functor (x : (comparedFunctors a a') _⦋0⦌) : M ⟶ M' :=
  homOfVertex ((pullback.snd _ _ : comparedFunctors a a' ⟶ _).app _ x)

theorem fst_comp_homOfVertex {K Y : SSet.{u}} (s : Δ[0] ⟶ (ihom K).obj Y) :
    fst K Δ[0] ≫ homOfVertex (yonedaEquiv s) = uncurry s := by
  rw [homOfVertex, Equiv.symm_apply_apply, ← Category.assoc, comp_lift, Category.comp_id,
    show fst K Δ[0] ≫ stdSimplex.isTerminalObj₀.from K = snd K Δ[0] from
      stdSimplex.isTerminalObj₀.hom_ext _ _, lift_fst_snd, Category.id_comp]

theorem lift_const_comp_ev {X : SSet.{u}} (s : Δ[0] ⟶ (ihom Δ[1]).obj X) (i : Fin 2) :
    s ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
      (const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ homOfVertex (yonedaEquiv s) := by
  have h : s ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) =
      lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ Δ[1] ◁ s := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, h, Category.assoc, ← uncurry_eq, ← fst_comp_homOfVertex, lift_fst_assoc]

theorem ι_comp_uncurry {X Y : SSet.{u}} (e : Δ[1] ⟶ (ihom X).obj Y) (i : Fin 2) (f : X ⟶ Y)
    (h : uncurry ((const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ e) = fst X Δ[0] ≫ f) :
    lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry e = f := by
  have h' := congrArg (lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X) ≫ ·) h
  simp only [uncurry_natural_left, lift_fst_assoc, Category.id_comp] at h'
  rw [← h', ← Category.assoc, lift_whiskerLeft]
  rfl

theorem const_comp_homOfVertex {X Y : SSet.{u}} (q : Y ⟶ X ⊗ X)
    (g : Δ[0] ⟶ pullback (yonedaBifibration X) q) :
    (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫
        homOfVertex (yonedaEquiv (g ≫ pullback.fst _ _)) = (g ≫ pullback.snd _ _) ≫ q ≫ fst X X ∧
      (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫
        homOfVertex (yonedaEquiv (g ≫ pullback.fst _ _)) =
          (g ≫ pullback.snd _ _) ≫ q ≫ snd X X := by
  have e₀ : yonedaBifibration X ≫ fst X X =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X := by
    rw [yonedaBifibration, lift_fst]
  have e₁ : yonedaBifibration X ≫ snd X X =
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X := by
    rw [yonedaBifibration, lift_snd]
  rw [← lift_const_comp_ev, ← lift_const_comp_ev, ← e₀, ← e₁]
  exact ⟨(Category.assoc _ _ _).trans ((g ≫= pullback.condition_assoc _).trans
      (Category.assoc _ _ _).symm), (Category.assoc _ _ _).trans
      ((g ≫= pullback.condition_assoc _).trans (Category.assoc _ _ _).symm)⟩

theorem whiskerLeft_comp_ev (s : Δ[0] ⟶ (ihom M).obj M') :
    (W ⊗ M) ◁ s ≫ lift (fst _ _ ≫ fst _ _)
        (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ (ihom.ev M).app M') =
      fst (W ⊗ M) Δ[0] ≫ W ◁ homOfVertex (yonedaEquiv s) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · have h : (W ⊗ M) ◁ s ≫ lift (fst _ _ ≫ snd _ _) (snd _ _) =
        lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ M ◁ s := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [Category.assoc, lift_snd, reassoc_of% h, ← uncurry_eq, ← fst_comp_homOfVertex,
      lift_fst_assoc, Category.assoc, Category.assoc, whiskerLeft_snd]

theorem ι₀_comp_uncurry (x : (comparedFunctors a a') _⦋0⦌) :
    ι₀ ≫ uncurry (homOfVertex ((pullback.fst _ _ : comparedFunctors a a' ⟶ _).app _ x)) =
      a ≫ functor x := by
  unfold functor comparedFunctors at *
  obtain ⟨g, rfl⟩ := yonedaEquiv.surjective x
  refine ι_comp_uncurry _ 0 _ ((congrArg uncurry (const_comp_homOfVertex _ g).1).trans ?_)
  rw [lift_fst, uncurry_pre_app, ← fst_comp_homOfVertex, whiskerRight_fst_assoc]
  rfl

theorem ι₁_comp_uncurry (x : (comparedFunctors a a') _⦋0⦌) :
    ι₁ ≫ uncurry (homOfVertex ((pullback.fst _ _ : comparedFunctors a a' ⟶ _).app _ x)) =
      W ◁ functor x ≫ a' := by
  unfold functor comparedFunctors at *
  obtain ⟨g, rfl⟩ := yonedaEquiv.surjective x
  refine ι_comp_uncurry _ 1 _ ((congrArg uncurry (const_comp_homOfVertex _ g).2).trans ?_)
  rw [lift_snd, uncurry_natural_left, uncurry_curry, reassoc_of% whiskerLeft_comp_ev]
  rfl

/-- The natural transformation `F(w · m) ⟶ w · F(m)`. -/
noncomputable def comparison (x : (comparedFunctors a a') _⦋0⦌) :
    Homotopy (a ≫ functor x) (W ◁ functor x ≫ a') where
  h := uncurry (homOfVertex ((pullback.fst _ _ : comparedFunctors a a' ⟶ _).app _ x))
  h₀ := ι₀_comp_uncurry x
  h₁ := ι₁_comp_uncurry x
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    exact hx.elim

theorem homOfVertex_curry {K Y : SSet.{u}} (f : K ⟶ Y) :
    homOfVertex (yonedaEquiv (curry (fst K Δ[0] ≫ f))) = f := by
  rw [homOfVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]

theorem whiskerLeft_const_eq {X : SSet.{u}} (i : Fin 2) :
    X ◁ (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      fst X Δ[0] ≫ lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm i)) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

theorem curry_comp_yonedaBifibration (F : M ⟶ M') (H : Homotopy (a ≫ F) (W ◁ F ≫ a')) :
    curry (fst Δ[1] Δ[0] ≫ curry H.h) ≫ yonedaBifibration ((ihom (W ⊗ M)).obj M') =
      curry (fst M Δ[0] ≫ F) ≫ lift ((pre a).app M') (curry (lift (fst _ _ ≫ fst _ _)
        (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ (ihom.ev M).app M') ≫ a')) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [yonedaBifibration, Category.assoc, lift_fst, lift_const_comp_ev, homOfVertex_curry,
      ← curry_natural_left, whiskerLeft_const_eq, Category.assoc, Category.assoc, lift_fst,
      curry_pre_app, whiskerRight_fst_assoc]
    exact congrArg (fun f => curry (fst _ _ ≫ f)) H.h₀
  · rw [yonedaBifibration, Category.assoc, lift_snd, lift_const_comp_ev, homOfVertex_curry,
      ← curry_natural_left, whiskerLeft_const_eq, Category.assoc, Category.assoc, lift_snd,
      ← curry_natural_left, reassoc_of% whiskerLeft_comp_ev, homOfVertex_curry]
    exact congrArg (fun f => curry (fst _ _ ≫ f)) H.h₁

/-- Every functor with a comparison is a vertex. -/
theorem exists_eq (F : M ⟶ M') (H : Homotopy (a ≫ F) (W ◁ F ≫ a')) :
    ∃ x : (comparedFunctors a a') _⦋0⦌, functor x = F ∧ (comparison x).h = H.h := by
  refine ⟨yonedaEquiv (pullback.lift _ _ (curry_comp_yonedaBifibration F H)), ?_, ?_⟩
  · exact (congrArg homOfVertex (congrArg yonedaEquiv (pullback.lift_snd _ _ _))).trans
      (homOfVertex_curry F)
  · have h : homOfVertex ((pullback.fst _ _ : comparedFunctors a a' ⟶ _).app _ (SSet.yonedaEquiv
        (pullback.lift _ _ (curry_comp_yonedaBifibration F H)))) = curry H.h :=
      (congrArg homOfVertex (congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _))).trans
        (homOfVertex_curry _)
    exact (congrArg uncurry h).trans (uncurry_curry _)

end comparedFunctors

variable {μ : MonoidalData C}

/-- **The laws of a linear functor.**  Let `η : F(w · m) ⟶ w · F(m)` be a natural transformation,
for `w` in `W`, which maps to `C` by `ι`.  Where `v ⊗ w` lies in `W`, the two ways from
`F((v ⊗ w) · m)` to `v · (w · F(m))` agree, and where the unit lies in `W`, the two ways from
`F(1 · m)` to `F(m)` agree.  The transformation need not be invertible. -/
structure IsOplaxLinear (ι : W ⟶ C) (A : μ.LeftAction M) (A' : μ.LeftAction M') (F : M ⟶ M')
    (η : (W ⊗ M) ⊗ Δ[1] ⟶ M') : Prop where
  associativity {K : SSet.{u}} (v w vw : K ⟶ W) (m : K ⟶ M)
    (h : lift (v ≫ ι) (w ≫ ι) ≫ μ.tensor = vw ≫ ι) : ∃ p q r : K ⊗ Δ[2] ⟶ M',
    K ◁ stdSimplex.δ 2 ≫ p = lift (v ≫ ι) (lift (w ≫ ι) m) ▷ Δ[1] ≫ A.associator.h ≫ F ∧
    K ◁ stdSimplex.δ 0 ≫ p = lift v (lift (w ≫ ι) m ≫ A.act) ▷ Δ[1] ≫ η ∧
    K ◁ stdSimplex.δ 2 ≫ q = K ◁ stdSimplex.δ 1 ≫ p ∧
    K ◁ stdSimplex.δ 0 ≫ q = lift (fst K Δ[1] ≫ v ≫ ι) (lift w m ▷ Δ[1] ≫ η) ≫ A'.act ∧
    K ◁ stdSimplex.δ 2 ≫ r = lift vw m ▷ Δ[1] ≫ η ∧
    K ◁ stdSimplex.δ 0 ≫ r = lift (v ≫ ι) (lift (w ≫ ι) (m ≫ F)) ▷ Δ[1] ≫ A'.associator.h ∧
    K ◁ stdSimplex.δ 1 ≫ r = K ◁ stdSimplex.δ 1 ≫ q
  unit {K : SSet.{u}} (e : K ⟶ W) (m : K ⟶ M) (h : e ≫ ι = const μ.unit) :
    ∃ p : K ⊗ Δ[2] ⟶ M',
    K ◁ stdSimplex.δ 2 ≫ p = lift e m ▷ Δ[1] ≫ η ∧
    K ◁ stdSimplex.δ 0 ≫ p = (m ≫ F) ▷ Δ[1] ≫ A'.unitor.h ∧
    K ◁ stdSimplex.δ 1 ≫ p = m ▷ Δ[1] ≫ A.unitor.h ≫ F

open comparedFunctors in
/-- The linear functors `M ⟶ M'` that satisfy `P`: functors `F` with a natural equivalence
`F(c · m) ⟶ c · F(m)` that respects the associativity and the unit. -/
noncomputable def linearFunctors (P : (M ⟶ M') → Prop) (A : μ.LeftAction M)
    (A' : μ.LeftAction M') : (comparedFunctors A.act A'.act).Subcomplex :=
  fullSubcomplex _ fun x => P (functor x) ∧ (comparison x).ComponentwiseInvertible ∧
    IsOplaxLinear (𝟙 C) A A' (functor x) (comparison x).h

open comparedFunctors in
theorem mem_linearFunctors {P : (M ⟶ M') → Prop} {A : μ.LeftAction M} {A' : μ.LeftAction M'}
    {x : (comparedFunctors A.act A'.act) _⦋0⦌} : x ∈ (linearFunctors P A A').obj (.op ⦋0⦌) ↔
      P (functor x) ∧ (comparison x).ComponentwiseInvertible ∧
        IsOplaxLinear (𝟙 C) A A' (functor x) (comparison x).h := by
  have e : (comparedFunctors A.act A'.act).map (𝟙 (.op ⦋0⦌)) x = x := by simp
  refine ⟨fun h => ?_, fun h f => ?_⟩
  · have := h (𝟙 _)
    rwa [op_id, e] at this
  · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rwa [op_id, e]

open comparedFunctors in
/-- The functors `M ⟶ M'` that satisfy `P` and are linear over `W`, which maps to `C` by `ι`: for
example the functors that commute with the action of the compact objects. -/
noncomputable def linearFunctorsOver (ι : W ⟶ C) (P : (M ⟶ M') → Prop) (A : μ.LeftAction M)
    (A' : μ.LeftAction M') :
    (comparedFunctors (ι ▷ M ≫ A.act) (ι ▷ M' ≫ A'.act)).Subcomplex :=
  fullSubcomplex _ fun x => P (functor x) ∧ (comparison x).ComponentwiseInvertible ∧
    IsOplaxLinear ι A A' (functor x) (comparison x).h

end ComplementaryLemmas
