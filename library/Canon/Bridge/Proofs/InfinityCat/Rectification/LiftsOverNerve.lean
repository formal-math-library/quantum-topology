/-
Lifts up to natural equivalence over the nerve of a category.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.Bridge.Proofs.InfinityCat.Rectification.RelativeLifts
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationHomotopy

/-!
# Lifts up to natural equivalence over the nerve of a category

A map of a cylinder to the nerve of a category is constant in time as soon as it is so at the
vertices, given its value at time `1`.  Hence along a map with lifts up to vertical homotopy every
map over the nerve of a category lifts up to a natural equivalence over that nerve, and along a
trivial fibration natural equivalences over a base lift.

## Main results

* `InfinityCat.nerve_cylinder_ext`
* `SSet.HasVerticalLifts.exists_lift`
* `InfinityCat.AreNaturallyEquivalentOver.of_comp_rlp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.Rectification (nerve_triangle_ext nerve_δ_two_eq_δ_one)

namespace InfinityCat

variable {B X Y : SSet.{u}} {C : Type u} [Category.{0} C]

/-- A map of a cylinder to a nerve is constant if it is so along the vertices and the map at time
`1` is given. -/
theorem nerve_cylinder_ext (k : B ⊗ Δ[1] ⟶ nerve C) (β : B ⟶ nerve C) (h₁ : ι₁ ≫ k = β)
    (hv : ∀ v : B _⦋0⦌, k.app (op ⦋1⦌) (B.σ 0 v, stdSimplex.objMk₁ (n := 1) 1) =
      (nerve C).σ 0 (β.app _ v)) :
    k = fst _ _ ≫ β := by
  refine Rectification.nerve_hom_ext (I := C) fun e => ?_
  obtain ⟨x, s⟩ := e
  obtain ⟨l, rfl⟩ := stdSimplex.objMk₁_surjective s
  show k.app _ (x, _) = β.app _ x
  have h₁' : ∀ y : B _⦋1⦌, k.app _ (y, stdSimplex.const 1 1 _) = β.app _ y := fun y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋1⦌)) y
  have hx : ∀ (i : Fin 3) (t : (Δ[1] : SSet.{u}) _⦋2⦌) (w : B _⦋2⦌) (x' : B _⦋1⦌)
      (s' : (Δ[1] : SSet.{u}) _⦋1⦌), B.δ i w = x' → (Δ[1] : SSet.{u}).δ i t = s' →
      (nerve C).δ i (k.app (op ⦋2⦌) ((w, t) : (B ⊗ Δ[1] : SSet.{u}) _⦋2⦌)) = k.app _ (x', s') := by
    rintro i t w _ _ rfl rfl
    exact (NatTrans.naturality_apply k (SimplexCategory.δ i).op
      ((w, t) : (B ⊗ Δ[1] : SSet.{u}) _⦋2⦌)).symm
  have key : k.app _ (x, stdSimplex.objMk₁ 1) = β.app _ x := by
    let t : (Δ[1] : SSet.{u}) _⦋2⦌ := (Δ[1] : SSet.{u}).σ 1 (stdSimplex.objMk₁ 1)
    have h : k.app _ ((B.σ 0 x, t) : (B ⊗ Δ[1] : SSet.{u}) _⦋2⦌) = (nerve C).σ 0 (β.app _ x) := by
      refine nerve_triangle_ext ?_ ?_
      · refine (hx 2 t (B.σ 0 x) (B.σ 0 (B.δ 1 x)) (stdSimplex.objMk₁ 1)
          (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) x)
          (δ_comp_σ_succ_apply (i := (1 : Fin 2)) _)).trans ((hv _).trans ?_)
        rw [δ_naturality_apply]
        exact (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).symm
      · refine (hx 0 t (B.σ 0 x) x (stdSimplex.const 1 1 _)
          (δ_comp_σ_self_apply (i := (0 : Fin 2)) x)
          (stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl)).trans ((h₁' x).trans ?_)
        exact (δ_comp_σ_self_apply (i := (0 : Fin 2)) _).symm
    exact (hx 1 t (B.σ 0 x) x (stdSimplex.objMk₁ 1) (δ_comp_σ_succ_apply (i := (0 : Fin 2)) x)
      (δ_comp_σ_self_apply (i := (1 : Fin 2)) _)).symm.trans ((congrArg ((nerve C).δ 1) h).trans
        (δ_comp_σ_succ_apply (i := (0 : Fin 2)) _))
  fin_cases l
  · exact (congrArg (fun s => k.app _ (x, s))
      (stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl)).trans (h₁' x)
  · exact key
  · let t : (Δ[1] : SSet.{u}) _⦋2⦌ := (Δ[1] : SSet.{u}).σ 0 (stdSimplex.objMk₁ 1)
    let w : (B ⊗ Δ[1] : SSet.{u}) _⦋2⦌ := (B.σ 1 x, t)
    have h₀ : (nerve C).δ 0 (k.app _ w) = (nerve C).σ 0 (β.app _ (B.δ 0 x)) :=
      (hx 0 t (B.σ 1 x) (B.σ 0 (B.δ 0 x)) (stdSimplex.objMk₁ 1)
        (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl x)
        (δ_comp_σ_self_apply (i := (0 : Fin 2)) _)).trans (hv _)
    have h := nerve_δ_two_eq_δ_one h₀
    exact (hx 2 t (B.σ 1 x) x (stdSimplex.objMk₁ 2) (δ_comp_σ_succ_apply (i := (1 : Fin 2)) x)
      (stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl)).symm.trans (h.trans
        ((hx 1 t (B.σ 1 x) x (stdSimplex.objMk₁ 1) (δ_comp_σ_self_apply (i := (1 : Fin 2)) x)
          (δ_comp_σ_succ_apply (i := (0 : Fin 2)) _)).trans key))

/-- Natural equivalences over a base lift along trivial fibrations. -/
theorem AreNaturallyEquivalentOver.of_comp_rlp [Quasicategory X] [Quasicategory Y] {S : SSet.{u}}
    {p : X ⟶ Y} (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) {q : Y ⟶ S} {a b : B ⟶ X}
    (h : AreNaturallyEquivalentOver q (a ≫ p) (b ≫ p)) :
    AreNaturallyEquivalentOver (p ≫ q) a b := by
  have := h.innerFibration
  have : InnerFibration p := (innerFibration_iff p).2 fun _ _ _ hι => by
    obtain ⟨i, -, -⟩ := hι
    exact hp _ inferInstance
  have : InnerFibration (p ≫ q) :=
    ⟨MorphismProperty.comp_mem _ p q (mem_innerFibrations p) (mem_innerFibrations q)⟩
  obtain ⟨H, h₀, h₁, hq, hH⟩ := h.exists_invertibleTransformation
  obtain ⟨L, hL⟩ := exists_homotopy_of_rlp hp (Homotopy.ofCylinder H h₀ h₁) rfl rfl
  refine areNaturallyEquivalentOver_of_transformation L.h L.h₀ L.h₁ ?_
    ((isInvertibleTransformation_iff_isInvertible L).2
      (Homotopy.IsInvertible.of_rlp hp hL
        ((isInvertibleTransformation_iff_isInvertible _).1 hH)))
  rw [← Category.assoc, hL]
  exact hq.trans (congrArg (fst _ _ ≫ ·) (Category.assoc _ _ _))

end InfinityCat

namespace SSet

variable {B X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] {C : Type u} [Category.{0} C]
  {f : X ⟶ Y} {q : Y ⟶ nerve C}

omit [Quasicategory X] in
/-- Along lifts up to vertical homotopy every map lifts up to natural equivalence over the
nerve. -/
theorem HasVerticalLifts.exists_lift (h : HasVerticalLifts f q) (y : B ⟶ Y) :
    ∃ x : B ⟶ X, InfinityCat.AreNaturallyEquivalentOver q (x ≫ f) y := by
  classical
  choose z hz using h.vertex
  let V : B.Subcomplex :=
    { obj := fun m => {x | ∃ v : B _⦋0⦌, x = B.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v}
      map := fun {m m'} g => by
        rintro _ ⟨v, rfl⟩
        exact ⟨v, ((B.map_comp_apply _ g v).symm.trans (congrArg (fun k => B.map k v)
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))))⟩ }
  let first : ∀ m : SimplexCategoryᵒᵖ, B.obj m → B _⦋0⦌ := fun m x =>
    B.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x
  have hfirst : ∀ (m : SimplexCategoryᵒᵖ) (v : B _⦋0⦌),
      first m (B.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v) = v := fun m v =>
    (B.map_comp_apply _ _ v).symm.trans ((congrArg (fun k => B.map k v)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans
        (B.map_id_apply _ v))
  let a : (V : SSet.{u}) ⟶ X :=
    { app := fun m => ↾fun x =>
        X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op (z (y.app _ (first m x.1)))
      naturality := fun m m' g => ConcreteCategory.hom_ext _ _ fun x => by
        obtain ⟨x, v, rfl⟩ := x
        show X.map _ (z (y.app _ (first m' (B.map g _)))) =
          X.map g (X.map _ (z (y.app _ (first m _))))
        rw [hfirst, ← B.map_comp_apply,
          show (SimplexCategory.const m.unop ⦋0⦌ 0).op ≫ g =
            (SimplexCategory.const m'.unop ⦋0⦌ 0).op from
            Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _), hfirst,
          ← X.map_comp_apply]
        exact congrArg (fun k => X.map k _)
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)) }
  have ha : a ≫ f = V.ι ≫ y := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨x, v, rfl⟩ := x
    show f.app m (X.map _ (z (y.app _ (first m _)))) = y.app m (B.map _ v)
    rw [hfirst, NatTrans.naturality_apply f, hz, NatTrans.naturality_apply y]
  have sq : CommSq (a ≫ constPath f) V.ι (pathEnd f) y :=
    ⟨by rw [Category.assoc, constPath_pathEnd, ha]⟩
  obtain ⟨⟨l, hl, hly⟩⟩ := (h.rlp_pathEnd V.ι (inferInstanceAs (Mono V.ι))).sq_hasLift sq
  obtain ⟨H, hH, hHw⟩ := exists_homotopy_pathSpace l
  let K : B ⊗ Δ[1] ⟶ Y := H.h
  have hK : K ≫ q = fst _ _ ≫ y ≫ q := by
    refine InfinityCat.nerve_cylinder_ext _ _ ?_ fun v => ?_
    · rw [← Category.assoc, show ι₁ ≫ K = y from H.h₁.trans hly]
    · have hσ : B.σ 0 v ∈ V.obj (op ⦋1⦌) := ⟨v, congrArg (fun k => B.map k v)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))⟩
      have e₁ : (SSet.yonedaEquiv.symm (B.σ 0 v)).app (op ⦋1⦌)
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = B.σ 0 v :=
        (yonedaEquiv_symm_app_objEquiv_symm _ _).trans (B.map_id_apply _ _)
      have e₂ : l.app _ (B.σ 0 v) = (constPath f).app _ (a.app _ ⟨_, hσ⟩) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hl _) ⟨_, hσ⟩
      have e₃ : K.app _ (B.σ 0 v, stdSimplex.objMk₁ 1) = f.app _ (a.app _ ⟨_, hσ⟩) := by
        refine (congrArg (fun w => K.app _ (w, stdSimplex.objMk₁ 1)) e₁.symm).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hHw _ (B.σ 0 v)) (op ⦋1⦌))
          ((stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), stdSimplex.objMk₁ 1) :
            ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋1⦌)).trans ?_
        rw [e₂]
        refine congrArg (f.app _) ?_
        refine (yonedaEquiv_symm_app_objEquiv_symm _ _).trans ?_
        exact X.map_id_apply _ _
      show q.app _ (K.app _ _) = _
      rw [e₃]
      refine (congrArg (q.app _) (ConcreteCategory.congr_hom (NatTrans.congr_app ha _)
        ⟨_, hσ⟩)).trans ?_
      exact σ_naturality_apply (y ≫ q) 0 v
  have := InfinityCat.innerFibration_of_quasicategory_nerve q
  refine ⟨l ≫ pathStart f, InfinityCat.areNaturallyEquivalentOver_of_transformation K
    (H.h₀.trans (Category.assoc _ _ _).symm) (H.h₁.trans hly) ?_
    ((InfinityCat.isInvertibleTransformation_iff_isInvertible H).2 hH)⟩
  rw [hK, show (l ≫ pathStart f) ≫ f = ι₀ ≫ K from (Category.assoc _ _ _).trans H.h₀.symm,
    Category.assoc, hK, ι₀_fst_assoc]

end SSet
