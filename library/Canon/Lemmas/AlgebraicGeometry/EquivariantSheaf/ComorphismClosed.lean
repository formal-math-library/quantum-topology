/-
Direct images along closed immersions.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.FreeValues
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ComorphismPairing
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CompositePairing
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientPullback
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.StructureSheaf

/-!
# Direct images along closed immersions

An affine morphism whose maps of functions are surjective has the structure sheaf of its kernels
as the direct image of the structure sheaf, so pullbacks along free functions carry such a direct
image to the one of the base change.  A morphism of diagrams composed with a monotone choice of
opens is an affine morphism, and a section of each morphism that it is a right inverse of.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.Comorphism.ofMap`, `isSectionOf_ofMap`
* `AlgebraicGeometry.GradedRingDiagram.Comorphism.subquotientImageIso`
* `AlgebraicGeometry.GradedRingDiagram.Comorphism.nonempty_derivedPullback_image_iso`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Linear.RightModule LaurentCoaction
open LaurentPolynomial

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {W : GradedRingDiagram P}
  {A : GradedRingDiagram Q}

/-- A morphism equal to the identity only restricts. -/
theorem Map.app_res_of_eq_id {m : Map A A} (hm : m = Map.id A) {a b : Q} (h : b ≤ m.base a)
    (h' : b ≤ a) (f : A.ring b) : m.app a (A.res h f) = A.res h' f := by
  subst hm
  rfl

namespace Comorphism

/-- **A morphism `A ⟶ W` with a choice of opens of `A` over those of `W`**, as an affine
morphism. -/
def ofMap (σ : Map A W) (g : P → Q) (hg : Monotone g) (h : ∀ U, U ≤ σ.base (g U)) :
    Comorphism W A where
  base := g
  base_monotone := hg
  app U := (σ.app (g U)).comp (W.res (h U))
  natural h' f := by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, σ.natural, W.res_trans, W.res_trans]
  app_mem_piece hf := σ.app_mem_piece (res_mem_piece _ hf)

/-- An affine morphism from a right inverse is a section. -/
theorem isSectionOf_ofMap {σ : Map A W} {g : P → Q} {hg : Monotone g}
    {h : ∀ U, U ≤ σ.base (g U)} {p : Map W A} (hσ : σ.comp p = Map.id A) :
    (ofMap σ g hg h).IsSectionOf p :=
  have hb : ∀ U, p.base U ≤ g U := fun U =>
    (p.base_monotone (h U)).trans (congrFun (congrArg Map.base hσ) (g U)).le
  { base_le := hb
    app_app := fun U f => (congrArg (σ.app (g U)) (p.natural (h U) f)).trans
      (Map.app_res_of_eq_id hσ _ (hb U) f) }

variable (ρ : Comorphism W A)

/-- The components of pure weight are carried to the components. -/
theorem app_coeff (U : P) (x : W.ring U) (d : ℤ) :
    ρ.app U ((W.coaction U x).coeff d) = (A.coaction (ρ.base U) (ρ.app U x)).coeff d := by
  induction x using piece_induction with
  | hpiece e x hx =>
    rw [(mem_piece _).1 hx, (mem_piece _).1 (ρ.app_mem_piece hx), coeff_C_mul_T, coeff_C_mul_T]
    split_ifs
    · rfl
    · exact map_zero _
  | hadd x y hx hy =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]

theorem hasComponents_ker (U : P) : HasComponents (RingHom.ker (ρ.app U)) := fun x hx d => by
  rw [RingHom.mem_ker] at hx ⊢
  rw [app_coeff, hx, map_zero]
  rfl

theorem res_mem_ker {U V : P} (h : U ≤ V) (x : W.ring U) (hx : x ∈ RingHom.ker (ρ.app U)) :
    W.res h x ∈ RingHom.ker (ρ.app V) := by
  rw [RingHom.mem_ker] at hx ⊢
  rw [← ρ.natural h, hx, map_zero]

/-- The function of a section of a subquotient with one coordinate, carried over. -/
def subquotientImageApp (S : W.Subquotient PUnit) (hexp : ∀ i, S.exp i = 0)
    (hden : ∀ U v, v ∈ S.den U → ρ.app U (v PUnit.unit) = 0) (B : W.Site) :
    S.toModule.obj.obj B →ₗ[ℂ] (ρ.directImage.obj (unitSheaf A)).obj.obj B :=
  Submodule.liftQ (S.weightZero B)
    ((unitSection (⟨ρ.base B.pos, B.wt⟩ : A.Site)).comp (LinearMap.codRestrict
      (A.piece (ρ.base B.pos) B.wt)
      ((ρ.app B.pos).toLinearMap ∘ₗ LinearMap.proj (R := ℂ) (φ := fun _ : PUnit => W.ring B.pos)
        PUnit.unit ∘ₗ (S.weightPart B).subtype)
      fun v => ρ.app_mem_piece (show v.1 PUnit.unit ∈ W.piece B.pos B.wt from
        (congrArg (B.wt - ·) (hexp PUnit.unit)).trans (sub_zero _) ▸ v.2.2 PUnit.unit)))
    fun v hv => unitValue_injective _ ((hden B.pos v.1 hv).trans (map_zero _).symm)

/-- The functions of a subquotient with one coordinate to the direct image. -/
def subquotientImageMap (S : W.Subquotient PUnit) (hexp : ∀ i, S.exp i = 0)
    (hden : ∀ U v, v ∈ S.den U → ρ.app U (v PUnit.unit) = 0) :
    S.toModule ⟶ ρ.directImage.obj (unitSheaf A) :=
  ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom (ρ.subquotientImageApp S hexp hden B)
      naturality := fun B B' t => ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
        LinearMap.ext fun v => by
          by_cases h : B.pos ≤ B'.pos
          · refine unitValue_injective _ ?_
            refine Eq.trans ?_ (unitValue_map (ρ.siteFunctor.map t) (ρ.base_monotone h)
              (unitSection (⟨ρ.base B.pos, B.wt⟩ : A.Site)
                ⟨ρ.app B.pos (v.1 PUnit.unit), _⟩)).symm
            refine (congrArg (ρ.app B'.pos)
              (congrFun (Subquotient.act_of_le t h v.1) PUnit.unit)).trans ?_
            refine (map_mul (ρ.app B'.pos) _ _).trans ((mul_comm _ _).trans ?_)
            exact congrArg (· * ρ.app B'.pos t.1) (ρ.natural h (v.1 PUnit.unit)).symm
          · obtain rfl : t = 0 := Subtype.ext (t.2.2 h)
            rw [Functor.map_zero, Functor.map_zero]
            exact map_zero (ρ.subquotientImageApp S hexp hden B') }

/-- **A subquotient cut out by the kernels of a surjection is the direct image.** -/
def subquotientImageIso (S : W.Subquotient PUnit) (hexp : ∀ i, S.exp i = 0)
    (hnum : ∀ U, S.num U = ⊤) (hden : ∀ U v, v ∈ S.den U ↔ ρ.app U (v PUnit.unit) = 0)
    (hρ : ∀ U, Function.Surjective (ρ.app U)) :
    S.toModule ≅ ρ.directImage.obj (unitSheaf A) :=
  let m := ρ.subquotientImageMap S hexp fun U v => (hden U v).1
  have : ∀ B : W.Site, IsIso ((RightModule.valueAt ℂ B).map m) := fun B => by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun y => ?_⟩
    · refine (injective_iff_map_eq_zero
        (ρ.subquotientImageApp S hexp (fun U v => (hden U v).1) B)).2 fun x hx => ?_
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero _).2 ((hden B.pos v.1).2
        ((congrArg (unitValue (⟨ρ.base B.pos, B.wt⟩ : A.Site)) hx).trans (map_zero _)))
    · obtain ⟨x, hx⟩ := hρ B.pos (unitValue (⟨ρ.base B.pos, B.wt⟩ : A.Site) y)
      refine ⟨Submodule.Quotient.mk ⟨fun _ => (W.coaction B.pos x).coeff B.wt,
        hnum B.pos ▸ Submodule.mem_top, fun i => ?_⟩, unitValue_injective _ ?_⟩
      · rw [hexp, sub_zero]
        exact (mem_piece _).2 ((W.isCoaction B.pos).2 x B.wt)
      · show ρ.app B.pos ((W.coaction B.pos x).coeff B.wt) = _
        refine ((ρ.app_coeff _ x B.wt).trans (congrArg
          (fun z => (A.coaction (ρ.base B.pos) z).coeff B.wt) hx)).trans ?_
        refine (congrArg (fun z => z.coeff B.wt) ((mem_piece _).1 (unitValue_mem _ y))).trans ?_
        exact (coeff_C_mul_T _ _ _).trans (if_pos rfl)
  have : IsIso m := (jointlyReflectIsomorphisms_valueAt (k := ℂ) (D := W.Site)).isIso m
  asIso m

/-- **The structure sheaf of the kernels of a surjection is the direct image.** -/
def structureSheafImageIso (I : ∀ U, Ideal (W.ring U))
    (hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, W.res h x ∈ I V)
    (hI' : ∀ U x, x ∈ I U ↔ ρ.app U x = 0) (hρ : ∀ U, Function.Surjective (ρ.app U)) :
    structureSheaf I hI ≅ ρ.directImage.obj (unitSheaf A) :=
  ρ.subquotientImageIso _ (fun _ => rfl) (fun _ => rfl)
    (fun U v => (mem_den_iff v).trans (hI' U _)) hρ

section Pullback

variable {P' Q' : Type} [Preorder P'] [Preorder Q'] {X : GradedRingDiagram P'}
  {A' : GradedRingDiagram Q'} (δ : Comorphism X A') (p : Map W X)

/-- A span of pulled back functions with one coordinate is the pulled back ideal. -/
theorem mem_span_image_iff {U : P} (M : Submodule (X.ring (p.base U)) (PUnit → X.ring (p.base U)))
    (I : Ideal (X.ring (p.base U))) (hM : ∀ v, v ∈ M ↔ v PUnit.unit ∈ I)
    (v : PUnit → W.ring U) :
    v ∈ Submodule.span (W.ring U) ((p.app U ∘ ·) '' (M : Set _)) ↔
      v PUnit.unit ∈ I.map (p.app U) := by
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨w, hw, rfl⟩ := hu
      exact Ideal.mem_map_of_mem _ ((hM w).1 hw)
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha => exact Ideal.mul_mem_left _ r ha
  · rw [show v = fun _ => v PUnit.unit from funext fun _ => rfl]
    generalize v PUnit.unit = z at hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨w, hw, rfl⟩ := hu
      exact Submodule.subset_span ⟨fun _ => w, (hM _).2 hw, rfl⟩
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha => exact Submodule.smul_mem _ r ha

/-- **Pullback along free functions of a direct image along a closed immersion** is the direct
image along its base change, in degree zero. -/
theorem nonempty_derivedPullback_image_iso [p.HasFreeFunctions]
    (hδ : ∀ U, Function.Surjective (δ.app U)) (hρ : ∀ U, Function.Surjective (ρ.app U))
    (hker : ∀ U, RingHom.ker (ρ.app U) = (RingHom.ker (δ.app (p.base U))).map (p.app U)) :
    Nonempty ((derivedPullback p).obj ((DerivedCategory.singleFunctor X.Modules 0).obj
        (δ.directImage.obj (unitSheaf A'))) ≅
      (DerivedCategory.singleFunctor W.Modules 0).obj (ρ.directImage.obj (unitSheaf A))) := by
  let I := fun U => RingHom.ker (δ.app U)
  let S := (Subquotient.unit X).restrictTo I fun h => δ.res_mem_ker h
  let eD : S.toModule ≅ δ.directImage.obj (unitSheaf A') :=
    δ.structureSheafImageIso I (fun h => δ.res_mem_ker h) (fun _ _ => Iff.rfl) hδ
  have hnum (U : P) : (S.pullbackSpan p).num U = ⊤ := eq_top_iff.2 fun v _ => by
    rw [show v = v PUnit.unit • (p.app U ∘ fun _ => (1 : X.ring (p.base U))) from
      funext fun _ => (congrArg (v PUnit.unit * ·) (map_one (p.app U))).trans (mul_one _) |>.symm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Submodule.mem_top, rfl⟩)
  let eR : (S.pullbackSpan p).toModule ≅ ρ.directImage.obj (unitSheaf A) :=
    ρ.subquotientImageIso _ (fun _ => rfl) hnum (fun U v =>
      (mem_span_image_iff p _ (I (p.base U)) (fun w => mem_den_iff w) v).trans
        (by rw [← hker U]; rfl)) hρ
  obtain ⟨e⟩ := S.nonempty_derivedPullback_iso p fun U => ⟨_, _, _, _,
    (Subquotient.isTrivialisedBy_unit (p.base U)).isCyclicBy_restrictTo I
      (fun h => δ.res_mem_ker h) (δ.hasComponents_ker _)⟩
  exact ⟨(derivedPullback p).mapIso
    ((DerivedCategory.singleFunctor X.Modules 0).mapIso eD.symm) ≪≫ e ≪≫
      (DerivedCategory.singleFunctor W.Modules 0).mapIso eR⟩

end Pullback

end Comorphism

end AlgebraicGeometry.GradedRingDiagram

end
