/-
Direct images along affine morphisms.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TotalisationNatural
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.UnitSheaf

/-!
# Direct images along affine morphisms

An affine morphism `A ⟶ W` between diagrams of graded rings carries every open `U` of `W` to its
preimage `ρ.base U` with the map of functions `W.ring U ⟶ A.ring (ρ.base U)`.  It makes opens and
weights of `W` a linear functor to those of `A`, and restriction along it is the direct image,
which is exact.

## Main definitions

* `AlgebraicGeometry.GradedRingDiagram.Comorphism`: the preimages and the maps of functions.
* `AlgebraicGeometry.GradedRingDiagram.Comorphism.directImage`: the direct image.
-/

open CategoryTheory CategoryTheory.Linear LaurentCoaction

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q]

/-- The preimages of the opens of `W` under an affine morphism `A ⟶ W` and the maps of functions
to them. -/
structure Comorphism (W : GradedRingDiagram P) (A : GradedRingDiagram Q) where
  /-- The preimage of an open. -/
  base : P → Q
  base_monotone : Monotone base
  /-- The map of functions. -/
  app : ∀ U, W.ring U →ₐ[ℂ] A.ring (base U)
  natural : ∀ {U V : P} (h : U ≤ V) (f : W.ring U),
    A.res (base_monotone h) (app U f) = app V (W.res h f)
  app_mem_piece : ∀ {U : P} {f : W.ring U} {d : ℤ},
    f ∈ W.piece U d → app U f ∈ A.piece (base U) d

namespace Comorphism

variable {W : GradedRingDiagram P} {A : GradedRingDiagram Q} (ρ : Comorphism W A)

/-- Opens and weights of `W` as those of `A`. -/
def siteFunctor : W.Site ⥤ A.Site where
  obj B := ⟨ρ.base B.pos, B.wt⟩
  map {B B'} f := ⟨ρ.app B'.pos f.1, ρ.app_mem_piece f.2.1, fun h => by
    rw [f.2.2 fun h' => h (ρ.base_monotone h'), map_zero]⟩
  map_id B := Subtype.ext (map_one (ρ.app B.pos))
  map_comp {B B' D} f g := Subtype.ext <| by
    show ρ.app D.pos (Site.compVal B f.1 g.1) =
      Site.compVal (X := A) ⟨ρ.base B.pos, B.wt⟩ (B := ⟨ρ.base B'.pos, B'.wt⟩)
        (D := ⟨ρ.base D.pos, D.wt⟩) (ρ.app B'.pos f.1) (ρ.app D.pos g.1)
    by_cases h : B'.pos ≤ D.pos
    · rw [Site.compVal_eq f.2.2 _ h, Site.compVal_eq (X := A) (A := ⟨ρ.base B.pos, B.wt⟩)
        (fun hn => by rw [f.2.2 fun h' => hn (ρ.base_monotone h'), map_zero]) _
        (ρ.base_monotone h), map_mul, ρ.natural h]
    · rw [show g = 0 from Subtype.ext (g.2.2 h)]
      show ρ.app D.pos (Site.compVal B f.1 (0 : W.ring D.pos)) = _
      simp [Site.compVal]

theorem siteFunctor_map_coe {B B' : W.Site} (f : B ⟶ B') :
    (ρ.siteFunctor.map f).1 = ρ.app B'.pos f.1 :=
  rfl

instance : ρ.siteFunctor.Additive where
  map_add := Subtype.ext (map_add _ _ _)

instance : ρ.siteFunctor.Linear ℂ where
  map_smul _ _ := Subtype.ext (map_smul _ _ _)

/-- **The direct image.** -/
abbrev directImage : A.Modules ⥤ W.Modules :=
  RightModule.restrict (k := ℂ) ρ.siteFunctor

variable {M : A.Modules} {U V : P}

variable (M U) in
/-- The sums of weights of the direct image are those of the module. -/
def totEquiv : Tot (ρ.directImage.obj M) U ≃ₗ[ℂ] Tot M (ρ.base U) :=
  LinearEquiv.refl ℂ (Tot M (ρ.base U))

theorem totEquiv_totOf (d : ℤ) (x : (ρ.directImage.obj M).obj.obj (⟨U, d⟩ : W.Site)) :
    ρ.totEquiv M U (totOf (ρ.directImage.obj M) U d x) = totOf M (ρ.base U) d x :=
  rfl

theorem totEquiv_smul (f : W.ring U) (z : Tot (ρ.directImage.obj M) U) :
    ρ.totEquiv M U (f • z) = ρ.app U f • ρ.totEquiv M U z := by
  induction f using piece_induction with
  | hadd a b ha hb => rw [add_smul, map_add, ha, hb, map_add, add_smul]
  | hpiece i a ha =>
    induction z using DirectSum.induction_on with
    | zero => simp
    | add z z' hz hz' => rw [smul_add, map_add, map_add, smul_add, hz, hz']
    | of d x =>
      show ρ.totEquiv M U (a • totOf _ U d x) = ρ.app U a • totOf M (ρ.base U) d x
      rw [smul_totOf rfl ha, totEquiv_totOf]
      exact (smul_totOf rfl (ρ.app_mem_piece ha) _).symm

theorem totEquiv_totRes (h : U ≤ V) (z : Tot (ρ.directImage.obj M) U) :
    ρ.totEquiv M V (totRes (ρ.directImage.obj M) h z) =
      totRes M (ρ.base_monotone h) (ρ.totEquiv M U z) := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | of d x =>
    refine (congrArg (ρ.totEquiv M V) (DirectSum.toModule_lof ℂ
      (M := fun d : ℤ => (ρ.directImage.obj M).obj.obj (⟨U, d⟩ : W.Site)) d x)).trans
      (Eq.trans ?_ (DirectSum.toModule_lof ℂ
        (M := fun d : ℤ => M.obj.obj (⟨ρ.base U, d⟩ : A.Site)) d x).symm)
    refine congrArg (totOf M (ρ.base V) d) (congrArg (fun g => M.obj.map g x) (Subtype.ext ?_))
    show ρ.app V (homComponent h d d (1 : W.ring V)).1 =
      (homComponent (ρ.base_monotone h) d d (1 : A.ring (ρ.base V))).1
    rw [homComponent_coe h (by rw [sub_self]; exact one_mem_piece V),
      homComponent_coe (ρ.base_monotone h) (by rw [sub_self]; exact one_mem_piece _), map_one]

theorem totEquiv_totMap {N : A.Modules} (φ : M ⟶ N) (z : Tot (ρ.directImage.obj M) U) :
    ρ.totEquiv N U (totMap U (ρ.directImage.map φ) z) =
      totMap (ρ.base U) φ (ρ.totEquiv M U z) := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | of d x =>
    exact (congrArg (ρ.totEquiv N U) (totMapLin_totOf (ρ.directImage.map φ) d x)).trans
      (totMapLin_totOf φ d x).symm

end Comorphism

end AlgebraicGeometry.GradedRingDiagram

end
