/-
Values of restrictions of symmetric monoidal functors and of transformations between them.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.ActionPairs
import Canon.ChainFactorization.DefectTriple.Proofs.FunTensorDetection
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.ChainFactorization.DefectTriple.Proofs.TransformationCurrying

/-!
# Values of restrictions

The value of a restriction at a vertex is the value at the image; the components of the
transformation of restrictions of a transformation `h` are the values at the components of `h`;
equal edges make equal triangles in the homotopy category.

## Main results

* `FieldTheoryResults.DefectTriple.exists_transformation_restriction`
* `FieldTheoryResults.DefectTriple.actionAtCube_restrict`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)
open ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {C D V : SSet.{u}} {p : C ⟶ NFin.{u}} {p' : D ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}

/-- A composite in the homotopy category depends only on the edges. -/
theorem homMk_comp_congr [Quasicategory V] {a b c a' b' c' : V _⦋0⦌} {f : Edge a b} {g : Edge b c}
    {h : Edge a c} (e : HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated =
      HomotopyCategory.homMk h.toTruncated) {f' : Edge a' b'} {g' : Edge b' c'} {h' : Edge a' c'}
    (hf : f.edge = f'.edge) (hg : g.edge = g'.edge) (hh : h.edge = h'.edge) :
    HomotopyCategory.homMk f'.toTruncated ≫ HomotopyCategory.homMk g'.toTruncated =
      HomotopyCategory.homMk h'.toTruncated := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff f g h).2 e
  obtain ⟨s'⟩ := nonempty_compStruct_of_edge_eq s hf hg hh
  exact (TwoCells.nonempty_compStruct_iff f' g' h').1 ⟨s'⟩

/-- The evaluation at a degenerate functor is the functor. -/
theorem app_evalFun_σ (x : (FunTensor p' q : SSet.{u}) _⦋0⦌) (z : D _⦋1⦌) :
    (evalFun p' q).app (op ⦋1⦌) (z, (FunTensor p' q : SSet.{u}).σ 0 x) =
      ((homVertexEquiv D V).symm x.1).app _ z := by
  rw [homVertexEquiv_symm_eq_lift_ev]
  refine (congrArg (fun ψ : D ⊗ (FunTensor p' q : SSet.{u}) ⟶ V =>
    ψ.app (op ⦋1⦌) (z, (FunTensor p' q : SSet.{u}).σ 0 x)) (MonoidalClosed.uncurry_eq _)).trans ?_
  exact congrArg (fun w => ((ihom.ev D).app V).app _ ((z, w) : (D ⊗ _ : SSet.{u}) _⦋1⦌))
    ((σ_naturality_apply (FunTensor p' q).ι 0 x).trans (const_app_one x.1 z).symm)

/-- The evaluation at a vertex is the evaluation of the inclusion. -/
theorem app_evalVertex_eq_valueEdge {x y : (FunTensor p q : SSet.{u}) _⦋0⦌} (ε : Edge x y)
    (c : C _⦋0⦌) :
    ((FunTensor p q).ι ≫ evalVertex V c).app _ ε.edge = (valueEdge ε c).edge := by
  refine Eq.trans ?_ (congrArg (fun φ : C ⊗ (FunTensor p q : SSet.{u}) ⟶ V =>
    φ.app (op ⦋1⦌) (C.σ 0 c, ε.edge)) (MonoidalClosed.uncurry_eq _)).symm
  exact congrArg (fun z => ((ihom.ev C).app V).app _
    ((z, (FunTensor p q).ι.app _ ε.edge) : (C ⊗ _ : SSet.{u}) _⦋1⦌))
    (const_app_one c ((FunTensor p q).ι.app _ ε.edge))

/-- The map at a vertex of a restriction is the restricted map. -/
theorem homVertexEquiv_symm_restrict {A : ((ihom D).obj V).Subcomplex}
    {B : ((ihom C).obj V).Subcomplex} {r : (A : SSet.{u}) ⟶ B} {f : C ⟶ D}
    (hr : r ≫ B.ι = A.ι ≫ (MonoidalClosed.pre f).app V) (x : (A : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv C V).symm (r.app _ x).1 = f ≫ (homVertexEquiv D V).symm x.1 :=
  (congrArg (fun φ : (A : SSet.{u}) ⟶ (ihom C).obj V => (homVertexEquiv C V).symm (φ.app _ x))
    hr).trans (HigherCat.homVertexEquiv_symm_pre_app f V x.1)

/-- **A transformation over pointed finite sets gives a transformation of restrictions**, with
components the values at its components. -/
theorem exists_transformation_restriction {f₀ f₁ : C ⟶ D} (h : C ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ h = f₀)
    (h₁ : ι₁ ≫ h = f₁) (hh : h ≫ p' = fst _ _ ≫ p)
    {r₀ r₁ : (FunTensor p' q : SSet.{u}) ⟶ (FunTensor p q : SSet.{u})}
    (hr₀ : r₀ ≫ (FunTensor p q).ι = (FunTensor p' q).ι ≫ (MonoidalClosed.pre f₀).app V)
    (hr₁ : r₁ ≫ (FunTensor p q).ι = (FunTensor p' q).ι ≫ (MonoidalClosed.pre f₁).app V) :
    ∃ (a : (FunTensor p' q : SSet.{u}) ⊗ Δ[1] ⟶ (FunTensor p q : SSet.{u}))
      (a₀ : ι₀ ≫ a = r₀) (a₁ : ι₁ ≫ a = r₁), ∀ x c,
      (valueEdge (component a a₀ a₁ x) c).edge =
        ((homVertexEquiv D V).symm x.1).app _ (component h h₀ h₁ c).edge := by
  let σ : (C ⊗ (FunTensor p' q : SSet.{u})) ⊗ Δ[1] ⟶ D ⊗ (FunTensor p' q : SSet.{u}) :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ h) (fst _ _ ≫ snd _ _)
  have e₀ : ι₀ ≫ σ = f₀ ▷ _ := by
    rw [← h₀]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [σ, Category.assoc, lift_fst, whiskerRight_fst]
      simp only [← Category.assoc]
      exact congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ (by simp) rfl)
    · simp [σ]
  have e₁ : ι₁ ≫ σ = f₁ ▷ _ := by
    rw [← h₁]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [σ, Category.assoc, lift_fst, whiskerRight_fst]
      simp only [← Category.assoc]
      exact congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ (by simp) rfl)
    · simp [σ]
  obtain ⟨a, a₀, a₁, ha⟩ := exists_transformation_of_family (f := r₀) (g := r₁)
    (σ ≫ evalFun p' q)
    (by rw [reassoc_of% e₀, hr₀, evalFun, ← SectionKan.uncurry_pre])
    (by rw [reassoc_of% e₁, hr₁, evalFun, ← SectionKan.uncurry_pre])
    (by
      rw [Category.assoc, evalFun, HomologyTheories.uncurry_funTensor_ι_comp]
      simp only [σ, lift_fst_assoc, Category.assoc, hh])
  refine ⟨a, a₀, a₁, fun x c => ?_⟩
  have key : ∀ {K X : SSet.{u}} (b : K ⊗ Δ[1] ⟶ X) (k : K _⦋0⦌),
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b) =
        b.app (op ⦋1⦌) (K.σ 0 k, stdSimplex.objMk₁ 1) := fun {K X} b k => by
    refine (SSet.yonedaEquiv_comp _ _).trans (congrArg (b.app _) (Prod.ext ?_ ?_))
    · exact const_app_one (A := (Δ[1] : SSet.{u})) k (SSet.yonedaEquiv (𝟙 _))
    · exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i => by fin_cases i <;> rfl)))
  rw [← app_evalFun_σ, show (component h h₀ h₁ c).edge = _ from key h c]
  refine (congrArg (fun t => (evalFun p q).app (op ⦋1⦌) (C.σ 0 c, t)) (key a x)).trans ?_
  refine Eq.trans ?_ (congrArg (fun φ : (C ⊗ (FunTensor p' q : SSet.{u})) ⊗ Δ[1] ⟶ V =>
    φ.app (op ⦋1⦌) ((C.σ 0 c, (FunTensor p' q : SSet.{u}).σ 0 x), stdSimplex.objMk₁ 1)) ha)
  rw [evalFun, MonoidalClosed.uncurry_natural_left]
  rfl

/-- The value at one cube of an action restricted from a functor on unions. -/
theorem actionAtCube_restrict {d : ℕ} {X : SSet.{u}} {A : ((ihom X).obj V).Subcomplex}
    {P : nerve ModuleFamily.{u} ⊗ (cubeFamilies.{u} d : SSet.{u}) ⟶ X}
    {EP : (A : SSet.{u}) ⟶ (FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u})}
    (hEP : EP ≫ (FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q).ι =
      A.ι ≫ (MonoidalClosed.pre P).app V) (f : (A : SSet.{u}) _⦋0⦌) (Y : ModuleFamily.{u}) :
    (actionAtCube d q Y).app _ (EP.app _ f) =
      ((homVertexEquiv X V).symm f.1).app _
        (P.app (op ⦋0⦌) (nerveEquiv.symm Y, (oneCube.{u} d).1)) :=
  (congrArg (fun φ : (A : SSet.{u}) ⟶ V => φ.app _ f)
    (restrict_comp_evalVertex EP hEP _ rfl)).trans (evalVertex_app_vertex _ _)

end FieldTheoryResults.DefectTriple

end
