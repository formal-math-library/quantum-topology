/-
Representability of a sheaf on schemes over a base is tested on affine schemes.
-/
import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.Local
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Testing representability on affine schemes

A section `w` of a Zariski sheaf over `W` represents it as soon as restriction of `w` is bijective
on every affine test scheme.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.RepresentableLocal

variable {T : Scheme.{u}} {F : (Over T)ᵒᵖ ⥤ Type u}

/-- A section that is universal for affine test schemes is universal. -/
theorem representableBy_of_affine (hF : Presieve.IsSheaf (Scheme.zariskiTopology.over T) F)
    {W : Over T} (w : F.obj (op W))
    (h : ∀ Y : Over T, IsAffine Y.left → Function.Bijective fun g : Y ⟶ W ↦ F.map g.op w) :
    Nonempty (F.RepresentableBy W) := by
  have hsep (Y : Over T) (𝒰 : Y.left.OpenCover) :
      Presieve.IsSheafFor F
        ((Sieve.overEquiv Y).symm (Sieve.ofArrows 𝒰.X 𝒰.f)).arrows :=
    hF _ (GrothendieckTopology.overEquiv_symm_mem_over _ _ _
      (Scheme.Cover.mem_grothendieckTopology 𝒰))
  have hinj (Y : Over T) : Function.Injective fun g : Y ⟶ W ↦ F.map g.op w := by
    intro g g' e
    refine Over.OverMorphism.ext (Scheme.Cover.hom_ext Y.left.affineCover _ _ fun i ↦ ?_)
    let ι : Over.mk (Y.left.affineCover.f i ≫ Y.hom) ⟶ Y := Over.homMk (Y.left.affineCover.f i) rfl
    have hι : ι ≫ g = ι ≫ g' := (h _ (inferInstanceAs (IsAffine (Y.left.affineCover.X i)))).1 <| by
      simpa [Functor.map_comp_apply] using congrArg (F.map ι.op) e
    exact congrArg (fun φ ↦ φ.left) hι
  have hsurj (Y : Over T) : Function.Surjective fun g : Y ⟶ W ↦ F.map g.op w := by
    intro s
    let 𝒰 := Y.left.affineCover
    let Yi (i : 𝒰.I₀) : Over T := Over.mk (𝒰.f i ≫ Y.hom)
    let ι (i : 𝒰.I₀) : Yi i ⟶ Y := Over.homMk (𝒰.f i) rfl
    choose g hg using fun i ↦ (h (Yi i) (inferInstanceAs (IsAffine (𝒰.X i)))).2 (F.map (ι i).op s)
    have hover (i j : 𝒰.I₀) :
        pullback.fst (𝒰.f i) (𝒰.f j) ≫ (g i).left = pullback.snd (𝒰.f i) (𝒰.f j) ≫ (g j).left := by
      let Z : Over T := Over.mk (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i ≫ Y.hom)
      let a : Z ⟶ Yi i := Over.homMk (pullback.fst _ _) rfl
      let b : Z ⟶ Yi j := Over.homMk (pullback.snd _ _) (pullback.condition_assoc Y.hom).symm
      refine congrArg (fun φ ↦ φ.left) (hinj Z (a₁ := a ≫ g i) (a₂ := b ≫ g j) ?_)
      simp only [op_comp, Functor.map_comp_apply]
      rw [show F.map (g i).op w = _ from hg i, show F.map (g j).op w = _ from hg j,
        ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
        show a ≫ ι i = b ≫ ι j from Over.OverMorphism.ext pullback.condition]
    let φ : Y.left ⟶ W.left := Scheme.Cover.glueMorphisms 𝒰 (fun i ↦ (g i).left) hover
    have hφ (i : 𝒰.I₀) : 𝒰.f i ≫ φ = (g i).left := Scheme.Cover.ι_glueMorphisms 𝒰 _ hover i
    let G : Y ⟶ W := Over.homMk φ (Scheme.Cover.hom_ext 𝒰 _ _ fun i ↦ by
      rw [reassoc_of% hφ i]; exact Over.w (g i))
    refine ⟨G, (hsep Y 𝒰).isSeparatedFor.ext fun Z f hf ↦ ?_⟩
    obtain ⟨V, a, b, ⟨i⟩, hab⟩ := hf
    let a' : Z ⟶ Yi i := Over.homMk a (by
      rw [← Over.w f]
      exact (Category.assoc _ _ _).symm.trans (hab =≫ _))
    have hf' : f = a' ≫ ι i := Over.OverMorphism.ext hab.symm
    have hιG : ι i ≫ G = g i := Over.OverMorphism.ext (hφ i)
    change F.map f.op (F.map G.op w) = F.map f.op s
    rw [hf', op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ← hg i,
      ← Functor.map_comp_apply F G.op (ι i).op, ← op_comp, hιG]
  exact ⟨{ homEquiv := fun {Y} ↦ Equiv.ofBijective _ ⟨hinj Y, hsurj Y⟩
           homEquiv_comp := fun a b ↦ by
            change F.map (a ≫ b).op w = F.map a.op (F.map b.op w)
            rw [op_comp, Functor.map_comp_apply] }⟩

end AlgebraicGeometry.RepresentableLocal
