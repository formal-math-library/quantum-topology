import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductExact
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.DerivedFree

/-!
# External products of free modules

The external product of the free modules on `(U, a)` and on `(V, b)` is the free module on
`(U × V, a + b)`: the sections of a free module over an open inside `U` are the functions there,
and a tensor of functions is a function on the product.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.externalFreeIso`: the isomorphism.
-/

open CategoryTheory CategoryTheory.Linear DirectSum TensorProduct LaurentCoaction LaurentPolynomial

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- A section of a free module as a function. -/
def freeValue (A : X.Site) (U : P) : Tot (RightModule.corep ℂ A) U →ₗ[ℂ] X.ring U :=
  DirectSum.toModule ℂ ℤ _ fun d => (Site.homSubmodule A (⟨U, d⟩ : X.Site)).subtype

theorem freeValue_totOf (A : X.Site) (U : P) (d : ℤ)
    (f : (RightModule.corep ℂ A).obj.obj (⟨U, d⟩ : X.Site)) :
    freeValue A U (totOf (RightModule.corep ℂ A) U d f) =
      (f : Site.homSubmodule A (⟨U, d⟩ : X.Site)).1 :=
  DirectSum.toModule_lof (R := ℂ) (M := fun d => Site.homSubmodule A (⟨U, d⟩ : X.Site)) d f

/-- The weight components of the function are the components of the section. -/
theorem coeff_freeValue (A : X.Site) (U : P) (z : Tot (RightModule.corep ℂ A) U) (d : ℤ) :
    (X.coaction U (freeValue A U z)).coeff (d - A.wt) =
      (z d : Site.homSubmodule A (⟨U, d⟩ : X.Site)).1 := by
  induction z using DirectSum.induction_on with
  | zero => simp; rfl
  | add z z' hz hz' =>
    rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hz, hz']
    rfl
  | of e f =>
    show (X.coaction U (freeValue A U (totOf (RightModule.corep ℂ A) U e f))).coeff (d - A.wt) = _
    rw [freeValue_totOf, (mem_piece _).1 f.2.1, coeff_C_mul_T]
    by_cases he : e = d
    · subst he
      rw [if_pos rfl]
      exact congrArg Subtype.val (DirectSum.of_eq_same
        (β := fun d : ℤ => (RightModule.corep ℂ A).obj.obj (⟨U, d⟩ : X.Site)) e f).symm
    · rw [if_neg (by show ¬d - A.wt = e - A.wt; omega)]
      exact congrArg Subtype.val
        (DirectSum.of_eq_of_ne (β := fun d : ℤ => (RightModule.corep ℂ A).obj.obj
          (⟨U, d⟩ : X.Site)) e d f (Ne.symm he)).symm

theorem freeValue_injective (A : X.Site) (U : P) : Function.Injective (freeValue A U) :=
  fun z z' h => DirectSum.ext_component ℂ fun d => Subtype.ext
    ((coeff_freeValue A U z d).symm.trans ((congrArg (fun f => (X.coaction U f).coeff (d - A.wt))
      h).trans (coeff_freeValue A U z' d)))

/-- Functions act on sections by multiplication. -/
theorem freeValue_smul (A : X.Site) (U : P) (a : X.ring U) (z : Tot (RightModule.corep ℂ A) U) :
    freeValue A U (a • z) = a * freeValue A U z := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z z' hz hz' => rw [smul_add, map_add, map_add, hz, hz', mul_add]
  | of d f =>
    show freeValue A U (a • totOf (RightModule.corep ℂ A) U d f) =
      a * freeValue A U (totOf (RightModule.corep ℂ A) U d f)
    induction a using piece_induction with
    | hadd a b ha hb => rw [add_smul, map_add, ha, hb, add_mul]
    | hpiece i a ha =>
      rw [smul_totOf rfl ha, freeValue_totOf, freeValue_totOf]
      refine (Site.compVal_eq f.2.2 _ (le_refl U)).trans ?_
      rw [X.res_self]
      exact mul_comm _ _

/-- Restriction of sections is restriction of functions. -/
theorem freeValue_totRes (A : X.Site) {U V : P} (h : U ≤ V)
    (z : Tot (RightModule.corep ℂ A) U) :
    freeValue A V (totRes _ h z) = X.res h (freeValue A U z) := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | of d f =>
    show freeValue A V (DirectSum.toModule ℂ ℤ _ _ (totOf (RightModule.corep ℂ A) U d f)) =
      X.res h (freeValue A U (totOf (RightModule.corep ℂ A) U d f))
    rw [DirectSum.toModule_lof, freeValue_totOf]
    refine (freeValue_totOf A V d _).trans ?_
    refine (Site.compVal_eq f.2.2 _ h).trans ?_
    rw [homComponent_coe h (by rw [sub_self]; exact one_mem_piece V), mul_one]

namespace External

variable (A : X.Site) (B : Y.Site)

/-- A tensor of sections of free modules as a function on the product. -/
def pairValue (U : P × Q) :
    PairTot (RightModule.corep ℂ A) (RightModule.corep ℂ B) U →ₗ[ℂ] (X.prod Y).ring U :=
  TensorProduct.map (freeValue A U.1) (freeValue B U.2)

theorem pairValue_tmul (U : P × Q) (x : Tot (RightModule.corep ℂ A) U.1)
    (y : Tot (RightModule.corep ℂ B) U.2) :
    pairValue A B U (x ⊗ₜ[ℂ] y) = freeValue A U.1 x ⊗ₜ[ℂ] freeValue B U.2 y :=
  TensorProduct.map_tmul _ _ _ _

theorem pairValue_injective (U : P × Q) : Function.Injective (pairValue A B U) :=
  TensorProduct.map_injective_of_flat_flat _ _ (freeValue_injective A U.1)
    (freeValue_injective B U.2)

theorem pairValue_pairAct (U : P × Q) (s : (X.prod Y).ring U)
    (z : PairTot (RightModule.corep ℂ A) (RightModule.corep ℂ B) U) :
    pairValue A B U (pairAct _ _ U s z) = s * pairValue A B U z := by
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero, LinearMap.zero_apply, map_zero]; exact (zero_mul _).symm
  | add s s' hs hs' =>
    rw [map_add, LinearMap.add_apply, map_add, hs, hs']
    exact (add_mul _ _ _).symm
  | tmul a b =>
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact (mul_zero _).symm
    | add z z' hz hz' =>
      rw [map_add, map_add, hz, hz', map_add]
      exact (mul_add _ _ _).symm
    | tmul x y =>
      rw [pairAct_tmul, TensorProduct.map_tmul]
      refine (pairValue_tmul A B U _ _).trans ?_
      refine Eq.trans ?_ (congrArg (fun z : (X.prod Y).ring U =>
        (show (X.prod Y).ring U from a ⊗ₜ[ℂ] b) * z) (pairValue_tmul A B U x y)).symm
      refine Eq.trans ?_ (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm
      exact congrArg₂ (· ⊗ₜ[ℂ] ·) (freeValue_smul A U.1 a x) (freeValue_smul B U.2 b y)

/-- The open and weight of the product of two generators. -/
abbrev pairSite : (X.prod Y).Site := ⟨(A.pos, B.pos), A.wt + B.wt⟩

/-- The tensor of the two generators. -/
def pairGenerator : weightPart (RightModule.corep ℂ A) (RightModule.corep ℂ B) (pairSite A B) :=
  ⟨totOf (RightModule.corep ℂ A) A.pos A.wt (𝟙 A) ⊗ₜ[ℂ]
      totOf (RightModule.corep ℂ B) B.pos B.wt (𝟙 B),
    Submodule.subset_span ⟨A.wt, B.wt, 𝟙 A, 𝟙 B, rfl, rfl⟩⟩

/-- The multiple of the tensor of the generators by a function. -/
def freeToPair (D : (X.prod Y).Site) :
    (pairSite A B ⟶ D) →ₗ[ℂ] weightPart (RightModule.corep ℂ A) (RightModule.corep ℂ B) D where
  toFun f := ⟨pairMap _ _ f (pairGenerator A B).1, pairMap_mem _ _ f (pairGenerator A B).2⟩
  map_add' f g := Subtype.ext <| by
    show pairMap _ _ (f + g) _ = pairMap _ _ f _ + pairMap _ _ g _
    unfold pairMap
    split_ifs with h
    · show pairAct _ _ D.pos (f.1 + g.1) _ = _
      erw [map_add]
      rfl
    · simp
  map_smul' c f := Subtype.ext <| by
    show pairMap _ _ (c • f) _ = c • pairMap _ _ f _
    unfold pairMap
    split_ifs with h
    · show pairAct _ _ D.pos (c • f.1) _ = _
      erw [map_smul]
      rfl
    · simp

theorem pairValue_freeToPair {D : (X.prod Y).Site} (h : (pairSite A B).pos ≤ D.pos)
    (f : pairSite A B ⟶ D) : pairValue A B D.pos (freeToPair A B D f).1 = f.1 := by
  show pairValue A B D.pos (pairMap _ _ f (pairGenerator A B).1) = f.1
  rw [pairMap_of_le _ _ f h]
  refine (pairValue_pairAct A B D.pos f.1 _).trans ?_
  rw [show pairValue A B D.pos (pairRes _ _ h (pairGenerator A B).1) = 1 by
    rw [pairGenerator, pairRes_tmul]
    refine (pairValue_tmul A B D.pos _ _).trans ?_
    rw [freeValue_totRes, freeValue_totRes]
    refine (congrArg₂ (fun a b => X.res h.1 a ⊗ₜ[ℂ] Y.res h.2 b)
      (freeValue_totOf A A.pos A.wt (𝟙 A)) (freeValue_totOf B B.pos B.wt (𝟙 B))).trans ?_
    show X.res h.1 1 ⊗ₜ[ℂ] Y.res h.2 1 = _
    rw [map_one, map_one]
    rfl]
  exact mul_one _

theorem freeToPair_bijective (D : (X.prod Y).Site) : Function.Bijective (freeToPair A B D) := by
  by_cases h : (pairSite A B).pos ≤ D.pos
  · refine ⟨fun f g e => Subtype.ext ((pairValue_freeToPair A B h f).symm.trans
      ((congrArg (fun z => pairValue A B D.pos z.1) e).trans (pairValue_freeToPair A B h g))),
      fun ⟨z, hz⟩ => ?_⟩
    suffices z ∈ (LinearMap.range (freeToPair A B D)).map (Submodule.subtype _) by
      obtain ⟨_, ⟨f, rfl⟩, hf⟩ := this
      exact ⟨f, Subtype.ext hf⟩
    refine Submodule.span_le.2 ?_ hz
    rintro _ ⟨i, j, x, y, hij, rfl⟩
    let s : (X.prod Y).ring D.pos := x.1 ⊗ₜ[ℂ] y.1
    have hs : s ∈ (X.prod Y).piece D.pos (D.wt - (pairSite A B).wt) := by
      refine (mem_piece _).2 ((prodCoaction_tmul x.2.1 y.2.1).trans ?_)
      exact congrArg (fun m => C (x.1 ⊗ₜ[ℂ] y.1) * T m)
        (show (i - A.wt) + (j - B.wt) = D.wt - (A.wt + B.wt) by omega)
    refine ⟨_, ⟨Site.homMk h hs, rfl⟩, pairValue_injective A B D.pos
      ((pairValue_freeToPair A B h _).trans ?_)⟩
    refine Eq.trans ?_ (pairValue_tmul A B D.pos _ _).symm
    rw [freeValue_totOf, freeValue_totOf]
    rfl
  · refine ⟨fun f g _ => Subtype.ext ((f.2.2 h).trans (g.2.2 h).symm), fun ⟨z, hz⟩ => ⟨0, ?_⟩⟩
    refine Subtype.ext ((congrArg Subtype.val (map_zero (freeToPair A B D))).trans ?_)
    show (0 : PairTot _ _ D.pos) = z
    suffices z ∈ (⊥ : Submodule ℂ (PairTot (RightModule.corep ℂ A) (RightModule.corep ℂ B)
        D.pos)) from ((Submodule.mem_bot ℂ).1 this).symm
    refine Submodule.span_le.2 ?_ hz
    rintro _ ⟨i, j, x, y, -, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot]
    by_cases h₁ : A.pos ≤ D.pos.1
    · rw [show y = 0 from Subtype.ext (y.2.2 fun h₂ => h ⟨h₁, h₂⟩), map_zero,
        TensorProduct.tmul_zero]
    · rw [show x = 0 from Subtype.ext (x.2.2 h₁), map_zero, TensorProduct.zero_tmul]

end External

open External

/-- **The external product of free modules is free**, the weights adding up. -/
def externalFreeIso (A : X.Site) (B : Y.Site) :
    RightModule.corep ℂ (pairSite A B) ≅
      ((externalProduct X Y).obj (RightModule.corep ℂ A)).obj (RightModule.corep ℂ B) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun D => (LinearEquiv.ofBijective (freeToPair A B D)
      (freeToPair_bijective A B D)).toModuleIso)
    fun {D D'} g => ModuleCat.hom_ext <| LinearMap.ext fun f => Subtype.ext <| by
      exact pairMap_comp _ _ f g (pairGenerator A B).1)

end AlgebraicGeometry.GradedRingDiagram

end
