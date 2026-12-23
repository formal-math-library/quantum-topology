/-
Base change of the pullback tensored with a module along closed morphisms.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.ReindexTensor
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ComorphismClosed
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensor

/-!
# Base change of the pullback tensored with a module along closed morphisms

Let `φ : Z ⟶ X` and `φt : Zt ⟶ Xt` be morphisms and `ρ`, `σ` affine morphisms of `X` to `Xt` and
of `Z` to `Zt` over which they commute, with `ρ` bijective on opens and onto on functions.  If a
module `Pt` on `Zt` maps onto the direct image of `P` with kernel the multiples of the pullback of
functions `ε` killed by `ρ`, then `φt⁺ (ρ₊ M) ⊗ Pt` is the direct image of `φ⁺ M ⊗ P`.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.Comorphism.full_siteFunctor`
* `AlgebraicGeometry.GradedRingDiagram.tensorBimoduleImage`
* `AlgebraicGeometry.GradedRingDiagram.pullTensorImageIso`
-/

open CategoryTheory CategoryTheory.Linear Opposite LaurentCoaction LaurentPolynomial

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P₁ P₂ Q₁ Q₂ : Type} [Preorder P₁] [Preorder P₂] [Preorder Q₁] [Preorder Q₂]
  {X : GradedRingDiagram Q₁} {Xt : GradedRingDiagram Q₂} {Z : GradedRingDiagram P₁}
  {Zt : GradedRingDiagram P₂}

namespace Comorphism

variable (ρ : Comorphism Xt X)

/-- If the maps of functions are onto and preimages detect inclusions, every morphism between
preimages of opens and weights is an image. -/
theorem full_siteFunctor (hsurj : ∀ U, Function.Surjective (ρ.app U))
    (hle : ∀ U V, ρ.base U ≤ ρ.base V → U ≤ V) : ρ.siteFunctor.Full where
  map_surjective {A B} f := by
    by_cases h : A.pos ≤ B.pos
    · obtain ⟨g, hg⟩ := hsurj B.pos f.1
      refine ⟨Site.homMk h (coeff_mem_piece (Xt.isCoaction B.pos) g (B.wt - A.wt)),
        Subtype.ext ?_⟩
      show ρ.app B.pos ((Xt.coaction B.pos g).coeff (B.wt - A.wt)) = f.1
      rw [ρ.app_coeff, hg]
      exact (congrArg (fun z => z.coeff (B.wt - A.wt)) ((mem_piece _).1 f.2.1)).trans
        ((coeff_C_mul_T _ _ _).trans (if_pos rfl))
    · exact ⟨0, by
        rw [Functor.map_zero]
        exact Subtype.ext (f.2.2 fun h' => h (hle _ _ h')).symm⟩

theorem siteFunctor_obj_bijective (h : Function.Bijective ρ.base) :
    Function.Bijective ρ.siteFunctor.obj := by
  refine ⟨fun A B hAB => ?_, fun B => ?_⟩
  · obtain ⟨a, i⟩ := A
    obtain ⟨b, j⟩ := B
    obtain rfl : i = j := congrArg Site.wt hAB
    obtain rfl : a = b := h.1 (congrArg Site.pos hAB)
    rfl
  · obtain ⟨a, ha⟩ := h.2 B.pos
    refine ⟨⟨a, B.wt⟩, ?_⟩
    show (⟨ρ.base a, B.wt⟩ : X.Site) = B
    rw [ha]

/-- Lowering the weights commutes with the functor of opens and weights. -/
theorem siteFunctor_map_shiftWeight (m : ℤ) {B B' : Xt.Site} (g : B ⟶ B') :
    ρ.siteFunctor.map ((Site.shiftWeight m).map g) =
      ((Site.shiftWeight m).map (ρ.siteFunctor.map g) :
        ρ.siteFunctor.obj ((Site.shiftWeight m).obj B) ⟶
          ρ.siteFunctor.obj ((Site.shiftWeight m).obj B')) :=
  Subtype.ext ((congrArg (ρ.app B'.pos) (Site.shiftWeight_map_val m g)).trans
    (Site.shiftWeight_map_val m (ρ.siteFunctor.map g)).symm)

end Comorphism

variable (φ : Map Z X) (φt : Map Zt Xt) (ρ : Comorphism Xt X) (σ : Comorphism Zt Z)
  {P : Z.Modules} {Pt : Zt.Modules} (p : Pt ⟶ σ.directImage.obj P)
  (hle : ∀ A U, A ≤ φt.base U ↔ ρ.base A ≤ φ.base (σ.base U))
  (hcomm : ∀ (A : Q₂) (U : P₂) (h : A ≤ φt.base U) (f : Xt.ring A),
    σ.app U (φt.app U (Xt.res h f)) = φ.app (σ.base U) (X.res ((hle A U).1 h) (ρ.app A f)))

include hle in
theorem app_mem_tensorSections {A : Xt.Site} {B : Zt.Site}
    {x : Pt.obj.obj ((Site.shiftWeight A.wt).obj B)} (hx : x ∈ φt.tensorSections Pt A B) :
    p.hom.app ((Site.shiftWeight A.wt).obj B) x ∈
      φ.tensorSections P (ρ.siteFunctor.obj A) (σ.siteFunctor.obj B) := fun hn => by
  rw [hx fun h => hn ((hle _ _).1 h), map_zero]
  rfl

include hle in
/-- The sections of `Pt` read in `P`. -/
def tensorBimoduleImageApp (A : Xt.Site) :
    φt.tensorBimoduleObj Pt A ⟶
      σ.directImage.obj (φ.tensorBimoduleObj P (ρ.siteFunctor.obj A)) :=
  ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom
        ((p.hom.app ((Site.shiftWeight A.wt).obj B)).hom.restrict
          fun _ hx => app_mem_tensorSections φ φt ρ σ p hle hx)
      naturality := fun B B' g => ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext <| by
        show p.hom.app ((Site.shiftWeight A.wt).obj B')
            (Pt.obj.map ((Site.shiftWeight A.wt).map g) x.1) =
          P.obj.map ((Site.shiftWeight A.wt).map (σ.siteFunctor.map g))
            (p.hom.app ((Site.shiftWeight A.wt).obj B) x.1)
        exact (app_map p ((Site.shiftWeight A.wt).map g) x.1).trans (congrArg
          (fun a => P.obj.map a (p.hom.app ((Site.shiftWeight A.wt).obj B) x.1))
          (σ.siteFunctor_map_shiftWeight A.wt g)) }

include hle hcomm in
/-- **The map of bimodules of the two pullbacks tensored with the modules.** -/
def tensorBimoduleImage :
    φt.tensorBimodule Pt ⟶ ρ.siteFunctor.op ⋙ φ.tensorBimodule P ⋙
      RightModule.restrict (k := ℂ) σ.siteFunctor where
  app A := tensorBimoduleImageApp φ φt ρ σ p hle A.unop
  naturality A A' h := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext <| by
      show p.hom.app ((Site.shiftWeight A'.unop.wt).obj B)
          (Pt.obj.map (φt.pullArrow h.unop B) x.1) =
        P.obj.map (φ.pullArrow (ρ.siteFunctor.map h.unop) (σ.siteFunctor.obj B))
          (p.hom.app ((Site.shiftWeight A.unop.wt).obj B) x.1)
      refine (app_map p _ x.1).trans ?_
      by_cases hA : A.unop.pos ≤ φt.base B.pos
      · refine congrArg (fun a => P.obj.map a
          (p.hom.app ((Site.shiftWeight A.unop.wt).obj B) x.1)) (Subtype.ext ?_)
        show σ.app B.pos (φt.pullFun h.unop B.pos) =
          φ.pullFun (ρ.siteFunctor.map h.unop) (σ.base B.pos)
        refine Eq.trans ?_ (φ.pullFun_of_le (ρ.siteFunctor.map h.unop) ((hle _ _).1 hA)).symm
        rw [φt.pullFun_of_le _ hA, hcomm]
        rfl
      · rw [x.2 hA, map_zero, map_zero]
        exact (map_zero _).symm

variable (hbase : Function.Bijective ρ.base) (hemb : ∀ U V, ρ.base U ≤ ρ.base V → U ≤ V)
  (hsurj : ∀ U, Function.Surjective (ρ.app U))
  (hp : ∀ B, Function.Surjective (p.hom.app B))
  (e : ℤ) (eps : ∀ A, Xt.ring A) (heps : ∀ A, eps A ∈ Xt.piece A e)
  (hres : ∀ {A A' : Q₂} (h : A ≤ A'), Xt.res h (eps A) = eps A')
  (heps₀ : ∀ A, ρ.app A (eps A) = 0)
  (hker : ∀ (U : P₂) (j j' : ℤ) (hj : j' + e = j) (x : Pt.obj.obj (⟨U, j⟩ : Zt.Site)),
    p.hom.app ⟨U, j⟩ x = 0 → ∃ y : Pt.obj.obj (⟨U, j'⟩ : Zt.Site),
      Pt.obj.map (Site.homMk le_rfl (show φt.app U (eps (φt.base U)) ∈ Zt.piece U (j - j') by
        rw [← hj, add_sub_cancel_left]; exact φt.app_mem_piece (heps _))) y = x)

include hbase hemb hsurj hp e eps heps hres heps₀ hker hcomm in
/-- The comparison is invertible. -/
theorem isIso_tensorReindex_image :
    IsIso (RightModule.tensorReindex ρ.siteFunctor σ.siteFunctor
      (tensorBimoduleImage φ φt ρ σ p hle hcomm)) := by
  have := ρ.full_siteFunctor hsurj hemb
  refine RightModule.isIso_tensorReindex _ _ _ (ρ.siteFunctor_obj_bijective hbase)
    (fun A B y => ?_) fun A B x hx => ?_
  · by_cases hA : A.pos ≤ φt.base B.pos
    · obtain ⟨x, hx⟩ := hp ((Site.shiftWeight A.wt).obj B) y.1
      exact ⟨⟨x, fun hn => absurd hA hn⟩, Subtype.ext hx⟩
    · obtain rfl : y = 0 := Subtype.ext (y.2 fun h => hA ((hle _ _).2 h))
      exact ⟨0, map_zero _⟩
  · let A' : Xt.Site := ⟨A.pos, A.wt + e⟩
    let h : A ⟶ A' := Site.homMk le_rfl
      (show eps A.pos ∈ Xt.piece A.pos (A.wt + e - A.wt) by
        rw [add_sub_cancel_left]; exact heps _)
    have hh : ρ.siteFunctor.map h = 0 := Subtype.ext (heps₀ A.pos)
    by_cases hA : A.pos ≤ φt.base B.pos
    · obtain ⟨y, hy⟩ := hker B.pos (B.wt - A.wt) (B.wt - A'.wt)
        (show B.wt - (A.wt + e) + e = B.wt - A.wt by ring) x.1 (congrArg Subtype.val hx)
      refine ⟨A', h, ⟨y, fun hn => absurd hA hn⟩, hh, Subtype.ext ?_⟩
      refine Eq.trans (congrArg (fun a => Pt.obj.map a y) (Subtype.ext ?_)) hy
      show φt.pullFun h B.pos = φt.app B.pos (eps (φt.base B.pos))
      rw [φt.pullFun_of_le h hA, ← hres hA]
      rfl
    · refine ⟨A', h, 0, hh, ?_⟩
      rw [map_zero]
      exact (Subtype.ext (x.2 hA)).symm

include hbase hemb hsurj hp e eps heps hres heps₀ hker hcomm in
/-- **Base change**: `φt⁺ (ρ₊ M) ⊗ Pt` is the direct image of `φ⁺ M ⊗ P`, naturally in `M`. -/
def pullTensorImageIso :
    ρ.directImage ⋙ φt.pullTensor Pt ≅ φ.pullTensor P ⋙ σ.directImage :=
  have := isIso_tensorReindex_image φ φt ρ σ p hle hcomm hbase hemb hsurj hp e eps heps hres heps₀
    hker
  asIso (RightModule.tensorReindex ρ.siteFunctor σ.siteFunctor
    (tensorBimoduleImage φ φt ρ σ p hle hcomm))

end AlgebraicGeometry.GradedRingDiagram

end
