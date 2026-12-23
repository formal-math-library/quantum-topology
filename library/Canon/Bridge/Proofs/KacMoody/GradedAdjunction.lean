/-
The left adjoint of `E` on graded modules.
-/
import Canon.Bridge.Proofs.KacMoody.GradedRepresentation
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The second duality on graded modules

When the relations of `KacMoody.U` act by zero on the graded modules of an action, the second
unit and counit make the shifted functor of `F i` left adjoint to that of `E i`, the two shifts
adding up to `d i * (⟨h i, x⟩ - 1)` for `x` the weight on which `F i` acts.

## Main definitions

* `KacMoody.ActionBridge.lowerUnit`, `KacMoody.ActionBridge.lowerCounit`: the unit and the
  counit.
* `KacMoody.ActionBridge.lowerAdjunction`: the adjunction.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace KacMoody.ActionBridge

open PresentedBicategory RouquierBridge
open Canon.TwoKacMoody (Action)

universe u v w v'

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {B : Type v'}
  [Ring B] [Algebra k B] {A : Action k (ModuleCat.{v'} B) I} {α : I → X} {h : I → X →+ ℤ}
  {D : QuantumGroup.CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  {S : (model A h).GradedLift (act α) (Gen.reg (invReg h)) (Gen.deg D h (invDeg D h))}
  (hkill : Kills S Q c) (hnat : IsNaturalOn S) {x y : X}

/-- The class of the second unit. -/
def lowerUnitClass (i : I) (x : X) :
    Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t) x []
      [(1, i), (-1, i)] :=
  Hom₂.mk _ (gen k α x [] (Gen.lunit i) []) (gen_lunit_mem_cells x [] i [])

/-- The class of the second counit. -/
def lowerCounitClass (i : I) (x : X) :
    Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t) x
      [(-1, i), (1, i)] [] :=
  Hom₂.mk _ (gen k α x [] (Gen.lcounit i) []) (gen_lcounit_mem_cells x [] i [])

/-- The degree of the second unit. -/
theorem lowerUnitClass_mem_degree (i : I) (x : X) :
    lowerUnitClass (k := k) (α := α) (h := h) (Q := Q) (c := c) i x ∈
      Hom₂.degree (Gen.deg D h (leftDeg D h)) _ x [] [(1, i), (-1, i)]
        ((D.d i : ℤ) * (1 - h i x)) :=
  Hom₂.mem_degree_iff.2 ⟨_, gen_lunit_mem_cells x [] i [],
    gen_lunit_mem_homogeneousPart x [] i [], rfl⟩

/-- The degree of the second counit. -/
theorem lowerCounitClass_mem_degree (i : I) (x : X) :
    lowerCounitClass (k := k) (α := α) (h := h) (Q := Q) (c := c) i x ∈
      Hom₂.degree (Gen.deg D h (leftDeg D h)) _ x [(-1, i), (1, i)] []
        ((D.d i : ℤ) * (1 + h i x)) :=
  Hom₂.mem_degree_iff.2 ⟨_, gen_lcounit_mem_cells x [] i [],
    gen_lcounit_mem_homogeneousPart x [] i [], rfl⟩

variable {i : I} (hF : wordAct (act α) [(-1, i)] x = y) (hE : wordAct (act α) [(1, i)] y = x)
  {s t : ℤ}

/-- The unit: the map of the second cup. -/
def lowerUnit (hst : s + t = (D.d i : ℤ) * (h i x - 1)) :
    𝟭 (S.Modules x) ⟶ S.wordFunctor [(-1, i)] hF s ⋙ S.wordFunctor [(1, i)] hE t where
  app M := ⟨evalHom hkill M [] [(1, i), (-1, i)] (lowerUnitClass i x), fun p m hm => by
    have h₁ := isHomogeneous_evalHom hkill M (lowerUnitClass_mem_degree (D := D) i x) p m hm
    subst hF
    show _ ∈ S.pieces [(1, i)] _ (fun q => S.pieces [(-1, i)] x M.grade (q - s)) (p + 0 - t)
    rw [S.pieces_sub]
    show _ ∈ S.pieces [(1, i), (-1, i)] x M.grade (p + 0 - t - s)
    rwa [show p + 0 - t - s = p + (D.d i : ℤ) * (1 - h i x) by linear_combination -hst]⟩
  naturality _ _ φ := FunctorModel.GradedLift.Modules.hom_ext
    (evalHom_natural hkill hnat φ (lowerUnitClass i x))

/-- The counit: the map of the second cap. -/
def lowerCounit (hst : s + t = (D.d i : ℤ) * (1 + h i y)) :
    S.wordFunctor [(1, i)] hE t ⋙ S.wordFunctor [(-1, i)] hF s ⟶ 𝟭 (S.Modules y) where
  app M := ⟨evalHom hkill M [(-1, i), (1, i)] [] (lowerCounitClass i y), fun p m hm => by
    subst hE
    change m ∈ S.pieces [(-1, i)] _ (fun q => S.pieces [(1, i)] y M.grade (q - t)) (p - s) at hm
    rw [S.pieces_sub] at hm
    have h₁ := isHomogeneous_evalHom hkill M (lowerCounitClass_mem_degree (D := D) i y)
      (p - s - t) m hm
    show _ ∈ M.grade (p + 0)
    rwa [show p + 0 = p - s - t + (D.d i : ℤ) * (1 + h i y) by linear_combination hst]⟩
  naturality _ _ φ := FunctorModel.GradedLift.Modules.hom_ext
    (evalHom_natural hkill hnat φ (lowerCounitClass i y))

variable (i) in
/-- The zigzag of the second duality on `E i`. -/
theorem evalHom_zigzag_raise (M : S.Modules y) :
    evalHom hkill M [(1, i)] [(1, i), (-1, i), (1, i)]
        (Hom₂.whisker [] [(1, i)] rfl rfl rfl (lowerUnitClass i _)) ≫
      evalHom hkill M [(1, i), (-1, i), (1, i)] [(1, i)]
        (Hom₂.whisker [(1, i)] [] (wordAct_nil y) (List.append_nil _) (List.append_nil _)
          (lowerCounitClass i y)) = 𝟙 _ := by
  rw [← evalHom_comp, ← evalHom_one hkill M [(1, i)]]
  refine congrArg _ ?_
  rw [lowerUnitClass, lowerCounitClass, Hom₂.whisker_mk, Hom₂.whisker_mk, Hom₂.comp_mk, Hom₂.one]
  refine Hom₂.mk_eq_mk_iff.2 ?_
  have e₁ : whisk k [] [(1, i)] (gen k α (wordAct (act α) [(1, i)] y) [] (Gen.lunit i) []) =
      gen k α y [] (Gen.lunit i) [(1, i)] := whisk_ι _ _ _
  have e₂ : whisk k [(1, i)] [] (gen k α y [] (Gen.lcounit i) []) =
      gen k α y [(1, i)] (Gen.lcounit i) [] := whisk_ι _ _ _
  rw [e₁, e₂]
  exact mem_ideal_of_mem (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
    (sub_mem (mul_mem_cells (gen_lunit_mem_cells y [] i [(1, i)])
      (gen_lcounit_mem_cells y [(1, i)] i [])) (one_mem_cells _ _))

variable (i) in
/-- The zigzag of the second duality on `F i`. -/
theorem evalHom_zigzag_lower (M : S.Modules x) :
    evalHom hkill M [(-1, i)] [(-1, i), (1, i), (-1, i)]
        (Hom₂.whisker [(-1, i)] [] (wordAct_nil x) (List.append_nil _) (List.append_nil _)
          (lowerUnitClass i x)) ≫
      evalHom hkill M [(-1, i), (1, i), (-1, i)] [(-1, i)]
        (Hom₂.whisker [] [(-1, i)] rfl rfl rfl (lowerCounitClass i _)) = 𝟙 _ := by
  rw [← evalHom_comp, ← evalHom_one hkill M [(-1, i)]]
  refine congrArg _ ?_
  rw [lowerUnitClass, lowerCounitClass, Hom₂.whisker_mk, Hom₂.whisker_mk, Hom₂.comp_mk, Hom₂.one]
  refine Hom₂.mk_eq_mk_iff.2 ?_
  have e₁ : whisk k [(-1, i)] [] (gen k α x [] (Gen.lunit i) []) =
      gen k α x [(-1, i)] (Gen.lunit i) [] := whisk_ι _ _ _
  have e₂ : whisk k [] [(-1, i)] (gen k α (wordAct (act α) [(-1, i)] x) [] (Gen.lcounit i) []) =
      gen k α x [] (Gen.lcounit i) [(-1, i)] := whisk_ι _ _ _
  rw [e₁, e₂]
  exact mem_ideal_of_mem (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    (sub_mem (mul_mem_cells (gen_lunit_mem_cells x [(-1, i)] i [])
      (gen_lcounit_mem_cells x [] i [(-1, i)])) (one_mem_cells _ _))

/-- `F i` is left adjoint to `E i` when their shifts add up to `d i * (⟨h i, x⟩ - 1)`. -/
def lowerAdjunction (hα : ∀ i j, h i (α j) = D.cartan i j)
    (hst : s + t = (D.d i : ℤ) * (h i x - 1)) :
    S.wordFunctor [(-1, i)] hF s ⊣ S.wordFunctor [(1, i)] hE t :=
  Adjunction.mkOfUnitCounit
    { unit := lowerUnit hkill hnat hF hE hst
      counit := lowerCounit hkill hnat hF hE (by
        rw [hst, ← hF]
        simp [wordAct, act_neg_one, hα, D.cartan_diag]
        exact Or.inl (by ring))
      left_triangle := NatTrans.ext (funext fun M => FunctorModel.GradedLift.Modules.hom_ext (by
        subst hF
        refine Eq.trans ?_ (evalHom_zigzag_lower hkill i M)
        erw [evalHom_whisker_left hkill M [(-1, i)] (lowerUnitClass i x),
          evalHom_whisker_right hkill M [(-1, i)] rfl s (lowerCounitClass i _)]
        show (model A h).wordMap [(-1, i)] ((lowerUnit hkill hnat rfl hE hst).app M).hom ≫
            𝟙 _ ≫ _ = (𝟙 _ ≫ _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ _ ≫ 𝟙 _)
        simp only [Category.id_comp]
        rfl))
      right_triangle := NatTrans.ext (funext fun M => FunctorModel.GradedLift.Modules.hom_ext (by
        subst hE
        refine Eq.trans ?_ (evalHom_zigzag_raise hkill i M)
        erw [evalHom_whisker_right hkill M [(1, i)] rfl t (lowerUnitClass i _),
          evalHom_whisker_left hkill M [(1, i)] (lowerCounitClass i y)]
        show ((lowerUnit hkill hnat hF rfl hst).app _).hom ≫
            𝟙 _ ≫ _ = (𝟙 _ ≫ _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ _ ≫ 𝟙 _)
        simp only [Category.id_comp]
        rfl)) }

end KacMoody.ActionBridge
