import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Comparing functorial left resolutions along a functor

Let `G : A' ⥤ A` preserve kernels and let functorial epimorphisms `π : F ⟶ 𝟭` on `A` and
`π' : F' ⟶ 𝟭` on `A'` be compared by `γ : F G ⟶ G F'` over `G`. The resolutions built from them
are then compared by a natural map `resolution (G M) ⟶ G (resolution M)`, which is `γ` in degree
`0`.

## Main results

* `CategoryTheory.Abelian.LeftResolution.resolutionComparison`
-/

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Abelian.LeftResolution

variable {A A' : Type*} [Category* A] [Abelian A] [Category* A'] [Abelian A']
  {Λ : LeftResolution (𝟭 A)} {Λ' : LeftResolution (𝟭 A')} {G : A' ⥤ A}
  [G.PreservesZeroMorphisms] [∀ {X Y : A'} (g : X ⟶ Y), PreservesLimit (parallelPair g 0) G]

section Kernel

variable {X Y : A} {g : X ⟶ Y} {X' Y' : A'} {g' : X' ⟶ Y'} (a : X ⟶ G.obj X') (b : Y ⟶ G.obj Y')
  (w : g ≫ b = a ≫ G.map g')

/-- The map from a kernel to the image of a kernel induced by a square over `G`. -/
def kernelToImage : kernel g ⟶ G.obj (kernel g') :=
  kernel.map g (G.map g') a b w ≫ (PreservesKernel.iso G g').inv

@[reassoc (attr := simp)]
lemma kernelToImage_ι : kernelToImage a b w ≫ G.map (kernel.ι g') = kernel.ι g ≫ a := by
  rw [kernelToImage, Category.assoc, PreservesKernel.iso_inv_ι, kernel.lift_ι]

end Kernel

lemma mono_map_kernel_ι {X Y : A'} (g : X ⟶ Y) : Mono (G.map (kernel.ι g)) := by
  rw [show G.map (kernel.ι g) = (PreservesKernel.iso G g).hom ≫ kernel.ι (G.map g) by
    rw [← PreservesKernel.iso_inv_ι G g, Iso.hom_inv_id_assoc]]
  infer_instance

variable (γ : G ⋙ Λ.F ⟶ Λ'.F ⋙ G)
  (hγ : ∀ M, γ.app M ≫ G.map (Λ'.π.app M) = Λ.π.app (G.obj M))

include hγ

/-- One step of the comparison commutes with the differentials. -/
lemma comparisonStep_comm {X Y : A} {g : X ⟶ Y} {X' Y' : A'} {g' : X' ⟶ Y'} (a : X ⟶ G.obj X')
    (b : Y ⟶ G.obj Y') (w : g ≫ b = a ≫ G.map g')
    {P : A} (e : P ≅ Λ.F.obj (kernel g)) {P' : A'} (e' : P' ≅ Λ'.F.obj (kernel g'))
    {X₀ : A} (z : X₀ ≅ X) {X₀' : A'} (z' : X₀' ≅ X') (d : P ⟶ X₀) (d' : P' ⟶ X₀')
    (hd : d = e.hom ≫ Λ.π.app (kernel g) ≫ kernel.ι g ≫ z.inv)
    (hd' : d' = e'.hom ≫ Λ'.π.app (kernel g') ≫ kernel.ι g' ≫ z'.inv) :
    (e.hom ≫ Λ.F.map (kernelToImage a b w) ≫ γ.app (kernel g') ≫ G.map e'.inv) ≫ G.map d' =
      d ≫ z.hom ≫ a ≫ G.map z'.inv := by
  have h : Λ.F.map (kernelToImage a b w) ≫ Λ.π.app (G.obj (kernel g')) =
      Λ.π.app (kernel g) ≫ kernelToImage a b w := Λ.π.naturality (kernelToImage a b w)
  have hx := hγ (kernel g')
  dsimp at h hx
  subst hd hd'
  simp only [Category.assoc, ← G.map_comp, Iso.inv_hom_id_assoc]
  simp only [G.map_comp, reassoc_of% hx, reassoc_of% h, kernelToImage_ι_assoc]

omit hγ in
/-- One step of the comparison is natural. -/
lemma comparisonStep_naturality {X₁ Y₁ X₂ Y₂ : A} {g₁ : X₁ ⟶ Y₁} {g₂ : X₂ ⟶ Y₂}
    {X₁' Y₁' X₂' Y₂' : A'} {g₁' : X₁' ⟶ Y₁'} {g₂' : X₂' ⟶ Y₂'}
    {a₁ : X₁ ⟶ G.obj X₁'} {b₁ : Y₁ ⟶ G.obj Y₁'} (w₁ : g₁ ≫ b₁ = a₁ ≫ G.map g₁')
    {a₂ : X₂ ⟶ G.obj X₂'} {b₂ : Y₂ ⟶ G.obj Y₂'} (w₂ : g₂ ≫ b₂ = a₂ ≫ G.map g₂')
    (p : X₁ ⟶ X₂) (q : Y₁ ⟶ Y₂) (hpq : g₁ ≫ q = p ≫ g₂)
    (p' : X₁' ⟶ X₂') (q' : Y₁' ⟶ Y₂') (hpq' : g₁' ≫ q' = p' ≫ g₂')
    (h : p ≫ a₂ = a₁ ≫ G.map p') :
    Λ.F.map (kernel.map g₁ g₂ p q hpq) ≫ Λ.F.map (kernelToImage a₂ b₂ w₂) ≫ γ.app _ =
      (Λ.F.map (kernelToImage a₁ b₁ w₁) ≫ γ.app _) ≫
        G.map (Λ'.F.map (kernel.map g₁' g₂' p' q' hpq')) := by
  have e : kernel.map g₁ g₂ p q hpq ≫ kernelToImage a₂ b₂ w₂ =
      kernelToImage a₁ b₁ w₁ ≫ G.map (kernel.map g₁' g₂' p' q' hpq') :=
    (mono_map_kernel_ι g₂').right_cancellation _ _ (by
      rw [Category.assoc, Category.assoc, kernelToImage_ι, kernel.lift_ι_assoc, Category.assoc, h,
        ← G.map_comp, kernel.lift_ι, G.map_comp, kernelToImage_ι_assoc])
  rw [← Category.assoc, ← Λ.F.map_comp, e, Λ.F.map_comp, Category.assoc, Category.assoc]
  exact congrArg _ (γ.naturality (kernel.map g₁' g₂' p' q' hpq'))

omit hγ in
/-- `comparisonStep_naturality` conjugated by identifications of the terms. -/
lemma comparisonStep_naturality_iso {X₁ Y₁ X₂ Y₂ : A} {g₁ : X₁ ⟶ Y₁} {g₂ : X₂ ⟶ Y₂}
    {X₁' Y₁' X₂' Y₂' : A'} {g₁' : X₁' ⟶ Y₁'} {g₂' : X₂' ⟶ Y₂'}
    {a₁ : X₁ ⟶ G.obj X₁'} {b₁ : Y₁ ⟶ G.obj Y₁'} (w₁ : g₁ ≫ b₁ = a₁ ≫ G.map g₁')
    {a₂ : X₂ ⟶ G.obj X₂'} {b₂ : Y₂ ⟶ G.obj Y₂'} (w₂ : g₂ ≫ b₂ = a₂ ≫ G.map g₂')
    (p : X₁ ⟶ X₂) (q : Y₁ ⟶ Y₂) (hpq : g₁ ≫ q = p ≫ g₂)
    (p' : X₁' ⟶ X₂') (q' : Y₁' ⟶ Y₂') (hpq' : g₁' ≫ q' = p' ≫ g₂')
    (h : p ≫ a₂ = a₁ ≫ G.map p')
    {P₁ P₂ : A} (e₁ : P₁ ≅ Λ.F.obj (kernel g₁)) (e₂ : P₂ ≅ Λ.F.obj (kernel g₂))
    {P₁' P₂' : A'} (e₁' : P₁' ≅ Λ'.F.obj (kernel g₁')) (e₂' : P₂' ≅ Λ'.F.obj (kernel g₂')) :
    (e₁.hom ≫ Λ.F.map (kernel.map g₁ g₂ p q hpq) ≫ e₂.inv) ≫
        (e₂.hom ≫ Λ.F.map (kernelToImage a₂ b₂ w₂) ≫ γ.app (kernel g₂') ≫ G.map e₂'.inv) =
      (e₁.hom ≫ Λ.F.map (kernelToImage a₁ b₁ w₁) ≫ γ.app (kernel g₁') ≫ G.map e₁'.inv) ≫
        G.map (e₁'.hom ≫ Λ'.F.map (kernel.map g₁' g₂' p' q' hpq') ≫ e₂'.inv) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← G.map_comp]
  rw [G.map_comp, reassoc_of% (comparisonStep_naturality γ w₁ w₂ p q hpq p' q' hpq' h)]

/-- The comparison of the resolutions at one object. -/
def resolutionComparisonApp (M : A') :
    Λ.chainComplex (G.obj M) ⟶ (G.mapHomologicalComplex _).obj (Λ'.chainComplex M) :=
  ChainComplex.mkHom _ _
    ((Λ.chainComplexXZeroIso _).hom ≫ γ.app M ≫ G.map (Λ'.chainComplexXZeroIso M).inv)
    ((Λ.chainComplexXOneIso _).hom ≫
      Λ.F.map (kernelToImage (g := Λ.π.app (G.obj M)) (g' := Λ'.π.app M) (γ.app M) (𝟙 _)
        ((Category.comp_id _).trans (hγ M).symm)) ≫
      γ.app _ ≫ G.map (Λ'.chainComplexXOneIso M).inv)
    (comparisonStep_comm γ hγ (γ.app M) (𝟙 _) ((Category.comp_id _).trans (hγ M).symm)
      (Λ.chainComplexXOneIso _) (Λ'.chainComplexXOneIso M) (Λ.chainComplexXZeroIso _)
      (Λ'.chainComplexXZeroIso M) _ _ (Λ.map_chainComplex_d_1_0 _) (Λ'.map_chainComplex_d_1_0 M))
    fun n p =>
      ⟨(Λ.chainComplexXIso _ n).hom ≫
        Λ.F.map (kernelToImage (g := (Λ.chainComplex (G.obj M)).d (n + 1) n)
          (g' := (Λ'.chainComplex M).d (n + 1) n) p.2.1 p.1 p.2.2.symm) ≫
        γ.app _ ≫ G.map (Λ'.chainComplexXIso M n).inv,
        (comparisonStep_comm γ hγ p.2.1 p.1 p.2.2.symm (Λ.chainComplexXIso _ n)
          (Λ'.chainComplexXIso M n) (Iso.refl _) (Iso.refl _) _ _
          ((Λ.map_chainComplex_d _ n).trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
            (Category.comp_id _).symm)))
          ((Λ'.map_chainComplex_d M n).trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
            (Category.comp_id _).symm)))).trans
          (congrArg (_ ≫ ·) ((Category.id_comp _).trans
            ((congrArg (p.2.1 ≫ ·) (G.map_id _)).trans (Category.comp_id _))))⟩

lemma resolutionComparisonApp_f_zero (M : A') :
    (resolutionComparisonApp γ hγ M).f 0 =
      (Λ.chainComplexXZeroIso _).hom ≫ γ.app M ≫ G.map (Λ'.chainComplexXZeroIso M).inv := rfl

lemma resolutionComparisonApp_f_succ_succ (M : A') (n : ℕ) :
    (resolutionComparisonApp γ hγ M).f (n + 2) =
      (Λ.chainComplexXIso _ n).hom ≫
        Λ.F.map (kernelToImage (g := (Λ.chainComplex (G.obj M)).d (n + 1) n)
          (g' := (Λ'.chainComplex M).d (n + 1) n) ((resolutionComparisonApp γ hγ M).f (n + 1))
          ((resolutionComparisonApp γ hγ M).f n)
          ((resolutionComparisonApp γ hγ M).comm (n + 1) n).symm) ≫
        γ.app _ ≫ G.map (Λ'.chainComplexXIso M n).inv := by
  apply ChainComplex.mkHom_f_succ_succ

/-- The comparison `resolution (G M) ⟶ G (resolution M)`, natural in `M`. -/
def resolutionComparison :
    G ⋙ Λ.chainComplexFunctor ⟶ Λ'.chainComplexFunctor ⋙ G.mapHomologicalComplex _ where
  app M := resolutionComparisonApp γ hγ M
  naturality M N f := by
    change Λ.chainComplexMap (G.map f) ≫ resolutionComparisonApp γ hγ N =
      resolutionComparisonApp γ hγ M ≫
        (G.mapHomologicalComplex _).map (Λ'.chainComplexMap f)
    ext n
    induction n with
    | zero =>
      change (Λ.chainComplexMap (G.map f)).f 0 ≫ (resolutionComparisonApp γ hγ N).f 0 =
        (resolutionComparisonApp γ hγ M).f 0 ≫ G.map ((Λ'.chainComplexMap f).f 0)
      refine (congrArg₂ (· ≫ ·) (Λ.chainComplexMap_f_0 _)
        (resolutionComparisonApp_f_zero γ hγ N)).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·)
          (resolutionComparisonApp_f_zero γ hγ M)
          (congrArg G.map (Λ'.chainComplexMap_f_0 f))).symm)
      have key : ∀ {P Q : A} {P' Q' : A'} (e : P ≅ Λ.F.obj (G.obj M))
          (z : Q ≅ Λ.F.obj (G.obj N)) (e' : P' ≅ Λ'.F.obj M) (z' : Q' ≅ Λ'.F.obj N),
          (e.hom ≫ Λ.F.map (G.map f) ≫ z.inv) ≫ (z.hom ≫ γ.app N ≫ G.map z'.inv) =
            (e.hom ≫ γ.app M ≫ G.map e'.inv) ≫ G.map (e'.hom ≫ Λ'.F.map f ≫ z'.inv) :=
        fun e z e' z' => by
          have hn := γ.naturality f
          dsimp at hn
          simp only [Category.assoc, Iso.inv_hom_id_assoc, ← G.map_comp]
          rw [G.map_comp, reassoc_of% hn]
      exact key _ _ _ _
    | succ n hn =>
      obtain _ | n := n
      · change (Λ.chainComplexMap (G.map f)).f 1 ≫ (resolutionComparisonApp γ hγ N).f 1 =
          (resolutionComparisonApp γ hγ M).f 1 ≫ G.map ((Λ'.chainComplexMap f).f 1)
        refine (congrArg₂ (· ≫ ·) (Λ.chainComplexMap_f_1 _) (ChainComplex.mkHom_f_1 ..)).trans
          (Eq.trans ?_ (congrArg₂ (· ≫ ·) (ChainComplex.mkHom_f_1 ..)
            (congrArg G.map (Λ'.chainComplexMap_f_1 f))).symm)
        exact comparisonStep_naturality_iso γ _ _ _ _ _ _ _ _ (γ.naturality f) _ _ _ _
      · change (Λ.chainComplexMap (G.map f)).f (n + 2) ≫
            (resolutionComparisonApp γ hγ N).f (n + 2) =
          (resolutionComparisonApp γ hγ M).f (n + 2) ≫ G.map ((Λ'.chainComplexMap f).f (n + 2))
        refine (congrArg₂ (· ≫ ·) (Λ.chainComplexMap_f_succ_succ _ n)
          (resolutionComparisonApp_f_succ_succ γ hγ N n)).trans
          (Eq.trans ?_ (congrArg₂ (· ≫ ·) (resolutionComparisonApp_f_succ_succ γ hγ M n)
            (congrArg G.map (Λ'.chainComplexMap_f_succ_succ f n))).symm)
        exact comparisonStep_naturality_iso γ _ _ _ _ _ _ _ _ hn _ _ _ _

end CategoryTheory.Abelian.LeftResolution
