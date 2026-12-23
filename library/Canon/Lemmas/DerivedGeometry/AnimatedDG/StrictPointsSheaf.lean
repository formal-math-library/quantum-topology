import Canon.Lemmas.DerivedGeometry.AnimatedDG.PrismCocone
import Canon.Lemmas.InfinityCat.CatLimits.SimplexSheafOver

/-!
# Strict families of points are glued on simplices

A family of points is a value at each simplex, so a compatible system of families on the simplices
of a shape is one family on the shape, and maps into the spaces of strict families of the shapes
over `K` are glued from their restrictions to simplices.

## Main results

* `DerivedGeometry.isSheafOnSimplicesOver_strictPointsFunctor`
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K : SSet.{u}} {p : K ⟶ nerve (PolynomialAlgebraCat k)}
  {B : SimplicialObject (CommAlgCat.{u} k)}

/-- Equal pairs of an algebra and a point differ by the identification of the algebras. -/
theorem comp_eqToHom_of_sigma_eq {a b : PolynomialAlgebraCat k} {l : SimplexCategoryᵒᵖ}
    {f : a.Ring →ₐ[k] B.obj l} {g : b.Ring →ₐ[k] B.obj l}
    (h : (⟨a, f⟩ : Σ a : PolynomialAlgebraCat k, a.Ring →ₐ[k] B.obj l) = ⟨b, g⟩) :
    f = g.comp (eqToHom (congrArg Sigma.fst h) : a ⟶ b) := by
  obtain rfl : a = b := congrArg Sigma.fst h
  exact eq_of_heq (Sigma.mk.inj_iff.1 h).2

section Glue

variable (x : ∀ (n : ℕ), ((Δ[n] : SSet.{u}) ⟶ K) → ∀ (l : SimplexCategoryᵒᵖ),
    (Δ[n] : SSet.{u}).obj l → Σ a : PolynomialAlgebraCat k, a.Ring →ₐ[k] B.obj l)
  (hsrc : ∀ n t l s, (x n t l s).1 = diagramSource p (t.app l s))

theorem app_classifying {l : SimplexCategoryᵒᵖ} (σ : K.obj l) :
    (SSet.yonedaEquiv.symm σ : (Δ[l.unop.len] : SSet.{u}) ⟶ K).app l
      (SSet.yonedaEquiv (𝟙 (Δ[l.unop.len] : SSet.{u}))) = σ :=
  SSet.app_top σ

/-- The point of a simplex in a system of points on the simplices of a shape. -/
def glueValue {l : SimplexCategoryᵒᵖ} (σ : K.obj l) :
    (diagramSource p σ).Ring →ₐ[k] B.obj l :=
  (x _ _ l (SSet.yonedaEquiv (𝟙 (Δ[l.unop.len] : SSet.{u})))).2.comp
    (eqToHom (((hsrc _ (SSet.yonedaEquiv.symm σ) l _).trans
      (congrArg (diagramSource p) (app_classifying σ))).symm) : diagramSource p σ ⟶ _)

theorem sigma_glueValue {l : SimplexCategoryᵒᵖ} (σ : K.obj l) :
    (⟨diagramSource p σ, glueValue x hsrc σ⟩ :
      Σ a : PolynomialAlgebraCat k, a.Ring →ₐ[k] B.obj l) =
      x _ (SSet.yonedaEquiv.symm σ) l (SSet.yonedaEquiv (𝟙 (Δ[l.unop.len] : SSet.{u}))) := by
  have key : ∀ (z : Σ a : PolynomialAlgebraCat k, a.Ring →ₐ[k] B.obj l)
      (a : PolynomialAlgebraCat k) (e : a = z.1),
      (⟨a, z.2.comp (eqToHom e : a ⟶ z.1)⟩ :
        Σ a : PolynomialAlgebraCat k, a.Ring →ₐ[k] B.obj l) = z := by
    rintro z _ rfl
    rfl
  exact key _ _ _

end Glue

variable {C : Over K}
  (x : ∀ (n : ℕ) (t : (Δ[n] : SSet.{u}) ⟶ C.left), PointsFamily ((t ≫ C.hom) ≫ p) B)
  (hx : ∀ (m n : ℕ) (θ : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (t : Δ[n] ⟶ C.left) (l : SimplexCategoryᵒᵖ)
    (s : (Δ[m] : SSet.{u}).obj l),
    (⟨diagramSource ((t ≫ C.hom) ≫ p) (θ.app l s), (x n t).point (θ.app l s)⟩ :
      Σ a : PolynomialAlgebraCat k, a.Ring →ₐ[k] B.obj l) =
      ⟨diagramSource (((θ ≫ t) ≫ C.hom) ≫ p) s, (x m (θ ≫ t)).point s⟩)

include hx in
/-- Compatible families of points on simplices come from a family on the shape. -/
theorem existsUnique_pointsFamily :
    ∃! c : PointsFamily (C.hom ≫ p) B, ∀ (n : ℕ) (t : (Δ[n] : SSet.{u}) ⟶ C.left)
      (l : SimplexCategoryᵒᵖ) (s : (Δ[n] : SSet.{u}).obj l),
      (⟨diagramSource (C.hom ≫ p) (t.app l s), c.point (t.app l s)⟩ :
        Σ a : PolynomialAlgebraCat k, a.Ring →ₐ[k] B.obj l) =
        ⟨diagramSource ((t ≫ C.hom) ≫ p) s, (x n t).point s⟩ := by
  let v : ∀ (n : ℕ), ((Δ[n] : SSet.{u}) ⟶ C.left) → ∀ (l : SimplexCategoryᵒᵖ),
      (Δ[n] : SSet.{u}).obj l → Σ a : PolynomialAlgebraCat k, a.Ring →ₐ[k] B.obj l :=
    fun n t l s => ⟨_, (x n t).point s⟩
  let pt {l : SimplexCategoryᵒᵖ} (σ : C.left.obj l) :
      (diagramSource (C.hom ≫ p) σ).Ring →ₐ[k] B.obj l :=
    glueValue v (fun _ _ _ _ => rfl) σ
  have hpt : ∀ (n : ℕ) (t : (Δ[n] : SSet.{u}) ⟶ C.left) (l : SimplexCategoryᵒᵖ)
      (s : (Δ[n] : SSet.{u}).obj l),
      (⟨diagramSource (C.hom ≫ p) (t.app l s), pt (t.app l s)⟩ :
        Σ a : PolynomialAlgebraCat k, a.Ring →ₐ[k] B.obj l) =
        ⟨diagramSource ((t ≫ C.hom) ≫ p) s, (x n t).point s⟩ := by
    intro n t l s
    refine (sigma_glueValue v (fun _ _ _ _ => rfl) (t.app l s)).trans ?_
    have hu : (SSet.yonedaEquiv.symm s : (Δ[l.unop.len] : SSet.{u}) ⟶ Δ[n]) ≫ t =
        SSet.yonedaEquiv.symm (t.app l s) :=
      SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ t).trans
        ((congrArg (t.app l) (Equiv.apply_symm_apply _ s)).trans
          (Equiv.apply_symm_apply _ _).symm))
    rw [← hu]
    refine (hx _ n _ t l _).symm.trans ?_
    exact congrArg (fun r => (⟨_, (x n t).point r⟩ :
      Σ a : PolynomialAlgebraCat k, a.Ring →ₐ[k] B.obj l)) (SSet.app_top s)
  refine ⟨⟨pt, ?_⟩, hpt, fun c hc => sigma_pointsFamily_ext fun l σ => ?_⟩
  · intro n l θ σ
    obtain ⟨m, t, s, rfl⟩ : ∃ (m : ℕ) (t : (Δ[m] : SSet.{u}) ⟶ C.left)
        (s : (Δ[m] : SSet.{u}).obj n), t.app n s = σ :=
      ⟨_, SSet.yonedaEquiv.symm σ, _, SSet.app_top σ⟩
    have h₀ : pt (t.app n s) = (x m t).point s := eq_of_heq (Sigma.mk.inj_iff.1 (hpt m t n s)).2
    have h₁ : ∀ (σ' : C.left.obj l) (e : t.app l ((Δ[m] : SSet.{u}).map θ s) = σ'),
        pt σ' = ((x m t).point ((Δ[m] : SSet.{u}).map θ s)).comp
          (eqToHom (congrArg (diagramSource (C.hom ≫ p)) e.symm) :
            diagramSource (C.hom ≫ p) σ' ⟶ _) := by
      rintro _ rfl
      exact comp_eqToHom_of_sigma_eq (hpt m t l _)
    rw [h₀, h₁ _ (NatTrans.naturality_apply t θ s)]
    refine ((x m t).map_point θ s).trans ?_
    refine (congrArg ((x m t).point ((Δ[m] : SSet.{u}).map θ s)).comp ?_).trans
      (AlgHom.comp_assoc _ _ _).symm
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))).symm
  · have e := hc _ (SSet.yonedaEquiv.symm σ) l (SSet.yonedaEquiv (𝟙 (Δ[l.unop.len] : SSet.{u})))
    rw [SSet.app_top] at e
    exact e.trans (sigma_glueValue v (fun _ _ _ _ => rfl) σ).symm

variable (p) (T : CommDGAlgCat.{u} k)

/-- Maps into the lifted spaces of strict families are glued on simplices. -/
theorem isSheafOnSimplicesOver_strictPointsFunctor (W : SSet.{u + 1}) :
    SSet.IsSheafOnSimplicesOver
      ((strictPointsFunctor p T ⋙ SSet.uliftFunctor.{u + 1, u}) ⋙ coyoneda.obj (op W)) := by
  intro C f hf
  let fam (d : SimplexCategoryᵒᵖ) (w : W.obj d) (n : ℕ) (t : (Δ[n] : SSet.{u}) ⟶ C.left) :
      PointsFamily ((t ≫ C.hom) ≫ p) (cycleAlgebra ((tensorForms T).obj d)) :=
    ((f n t).app d w).down
  have hfam : ∀ d w (m n : ℕ) (θ : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (t : Δ[n] ⟶ C.left)
      (l : SimplexCategoryᵒᵖ) (s : (Δ[m] : SSet.{u}).obj l),
      (⟨diagramSource ((t ≫ C.hom) ≫ p) (θ.app l s), (fam d w n t).point (θ.app l s)⟩ :
        Σ a : PolynomialAlgebraCat k, a.Ring →ₐ[k] _) =
        ⟨diagramSource (((θ ≫ t) ≫ C.hom) ≫ p) s, (fam d w m (θ ≫ t)).point s⟩ := by
    intro d w m n θ t l s
    have e : (strictPointsMap p T (Over.homMk θ : Over.mk ((θ ≫ t) ≫ C.hom) ⟶
        Over.mk (t ≫ C.hom))).app d (fam d w n t) = fam d w m (θ ≫ t) :=
      congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (hf m n θ t) d) w)
    rw [← e]
    exact (strictPointsMap_point p T (Over.homMk θ : Over.mk ((θ ≫ t) ≫ C.hom) ⟶
      Over.mk (t ≫ C.hom)) (fam d w n t) s).symm
  choose g hg hg' using fun d w => existsUnique_pointsFamily (fam d w) (hfam d w)
  let G : W ⟶ SSet.uliftFunctor.{u + 1, u}.obj (strictPoints (C.hom ≫ p) T) :=
    { app := fun d => ↾fun (w : W.obj d) => (ULift.up.{u + 1} (g d w) :
        (SSet.uliftFunctor.{u + 1, u}.obj (strictPoints (C.hom ≫ p) T)).obj d)
      naturality := fun d d' φ => by
        apply ConcreteCategory.hom_ext
        intro (w : W.obj d)
        apply ULift.ext
        refine (hg' d' (W.map φ w)
          (PointsFamily.postcomp (cycleAlgebraMap ((tensorForms T).map φ)) (g d w))
          fun n t l s => ?_).symm
        have e : fam d' (W.map φ w) n t =
            PointsFamily.postcomp (cycleAlgebraMap ((tensorForms T).map φ)) (fam d w n t) :=
          congrArg ULift.down (NatTrans.naturality_apply (f n t) φ w)
        rw [e]
        exact congrArg (fun z : Σ a : PolynomialAlgebraCat k,
            a.Ring →ₐ[k] (cycleAlgebra ((tensorForms T).obj d)).obj l =>
          (⟨z.1, ((cycleAlgebraMap ((tensorForms T).map φ)).app l).hom.comp z.2⟩ :
            Σ a : PolynomialAlgebraCat k, a.Ring →ₐ[k] (cycleAlgebra ((tensorForms T).obj d')).obj l))
          (hg d w n t l s) }
  refine ⟨G, fun n t => ?_, fun G' hG' => ?_⟩
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro (w : W.obj d)
    apply ULift.ext
    refine sigma_pointsFamily_ext fun l s => ?_
    exact (strictPointsMap_point p T (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C) (g d w) s).trans
      (hg d w n t l s)
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro (w : W.obj d)
    apply ULift.ext
    refine hg' d w _ fun n t l s => ?_
    refine (strictPointsMap_point p T (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C)
      (G'.app d w).down s).symm.trans ?_
    exact congrArg (fun z : PointsFamily ((t ≫ C.hom) ≫ p)
        (cycleAlgebra ((tensorForms T).obj d)) =>
      (⟨_, z.point s⟩ : Σ a : PolynomialAlgebraCat k,
        a.Ring →ₐ[k] (cycleAlgebra ((tensorForms T).obj d)).obj l))
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (hG' n t) d) w))

end DerivedGeometry
