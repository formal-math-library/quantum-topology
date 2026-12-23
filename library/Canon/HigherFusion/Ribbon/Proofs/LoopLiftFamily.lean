import Canon.HigherFusion.Ribbon.Proofs.LoopLiftClosure
import Canon.HigherFusion.Ribbon.Proofs.StagedLoops

/-!
# Lifts along homotopies of loops

A lift of the loop at the beginning of a family over the interval, followed by the morphism of the
homotopy, lifts the loop at the end.  So lifts of every loop exist as soon as the loop of one turn
has lifts.

## Main results

* `HigherFusion.isLoopLift_family`: the lift at the end of a family.
* `HigherFusion.hasLoopLift_of_turn`: lifts of all loops from those of one turn.
-/

universe v u

open scoped Real

open CategoryTheory MonoidalCategory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

namespace ParamElement

variable {e : BoxCell} {X Y : FramedPictureCell} {n : ℕ}

/-- A framed picture carries stages to stages. -/
theorem staged_mapAlong (g : Y ⟶ X) (a : FramedElement e Y) (H : FramePath 1) (hH : H.rot = 1)
    (ρ : Fin (n + 1) →o Fin (a.dim + 1)) (ε : Fin (n + 1) →o Fin 2) :
    (a.staged H hH ρ ε).mapAlong (framedMap g) = (a.mapAlong (framedMap g)).staged H hH ρ ε :=
  congrArg (fun q => (⟨n, a.param.comp ρ, q⟩ : FramedElement e X))
    (ULift.ext _ _ (congrArg Quiver.Hom.op ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))

end ParamElement

namespace PseudoSection

open ParamElement

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} {e : BoxCell}

/-- Transports at equal elements along the same path are conjugate. -/
theorem transport_conjugate_congr {Z : PictureCell} (φ : PseudoSection (pictureSet Z) (indexed M))
    {n : ℕ} {α α' : Fin (n + 1) →o Fin (e.cell.dim + 1)}
    {q : (pictureSet Z).obj (op (e.param α))} {q' : (pictureSet Z).obj (op (e.param α'))}
    (h : (⟨n, α, q⟩ : ParamPicture e Z) = ⟨n, α', q'⟩) (r : FramePath n) (i : Fin (n + 1)) :
    Conjugate (φ.transport (⟨n, α, q⟩ : ParamPicture e Z) r i).hom
      (φ.transport (⟨n, α', q'⟩ : ParamPicture e Z) r i).hom := by
  simp only [ParamElement.mk.injEq, heq_eq_eq, true_and] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  exact Conjugate.refl _

/-- The components of a morphism read at equal elements over points are conjugate. -/
theorem readHom_conjugate {P : BoxCellᵒᵖ ⥤ Type} {φ ψ : PseudoSection P (indexed M)} (f : φ ⟶ ψ)
    {k : Fin (e.cell.dim + 1)} {b : ParamElement e P}
    {y : P.obj (op (e.param (OrderHom.const (Fin 1) k)))}
    (h : b = ⟨0, OrderHom.const (Fin 1) k, y⟩) :
    Conjugate ((readHom f).app b) (f.app (d := op (e.param (OrderHom.const (Fin 1) k))) y) := by
  subst h
  exact Conjugate.refl _

variable {X : FramedPictureCell} (H : FramePath 1) (hH : H.rot = 1)

/-- The morphism of a homotopy at a picture over a point is the component given. -/
theorem homotopyHom_app (σ : PseudoSection (framedSet X) (indexed M)) (k : Fin (e.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    Hom.app (σ.homotopyVertexHom H hH).toHom (d := op (e.param (OrderHom.const (Fin 1) k))) x =
      σ.homotopyApp H hH k x :=
  (σ.homotopyVertexHom H hH).readHom_toHom x

/-- The morphism of a homotopy is natural in morphisms of sections. -/
theorem homotopyApp_naturality {σ τ : PseudoSection (framedSet X) (indexed M)} (f : σ ⟶ τ)
    (k : Fin (e.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    σ.homotopyApp H hH k x ≫ f.app ((framedLoopMap (H.comap (OrderHom.const (Fin 1) (1 : Fin 2)))
        (FramePath.comap_rot hH _) X).app _ x) =
      f.app ((framedLoopMap (H.comap (OrderHom.const (Fin 1) (0 : Fin 2)))
        (FramePath.comap_rot hH _) X).app _ x) ≫ τ.homotopyApp H hH k x := by
  let a : FramedElement e X := ⟨0, OrderHom.const (Fin 1) k, x⟩
  let ρ : Fin (1 + 1) →o Fin 1 := OrderHom.const _ 0
  let ε : Fin (1 + 1) →o Fin 2 := pairHom (show (0 : Fin 2) ≤ 1 by decide)
  exact Conjugate.eq (((σ.homotopyApp_conjugate H hH k x).comp
      (readHom_conjugate f ((staged_vertex a H hH ρ ε 1).trans (vertex_self _))).symm).trans
    ((Conjugate.of_eq (edge_naturality f (a.staged H hH ρ ε) 0 1)).trans
      ((readHom_conjugate f ((staged_vertex a H hH ρ ε 0).trans (vertex_self _))).comp
        (τ.homotopyApp_conjugate H hH k x).symm)))

/-- The morphism of a homotopy of a restriction is that at the image. -/
theorem homotopyApp_precomp {Y : FramedPictureCell} (g : Y ⟶ X)
    (σ : PseudoSection (framedSet X) (indexed M)) (k : Fin (e.cell.dim + 1))
    (x : (framedSet Y).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    Conjugate (((precomp (framedMap g)).obj σ).homotopyApp H hH k x)
      (σ.homotopyApp H hH k ((framedMap g).app _ x)) := by
  let a : FramedElement e Y := ⟨0, OrderHom.const (Fin 1) k, x⟩
  let ρ : Fin (1 + 1) →o Fin 1 := OrderHom.const _ 0
  let ε : Fin (1 + 1) →o Fin 2 := pairHom (show (0 : Fin 2) ≤ 1 by decide)
  have h₁ := (((precomp (framedMap g)).obj σ).homotopyApp_conjugate H hH k x)
  have h₂ := σ.edge_precomp (framedMap g) (a.staged H hH ρ ε) 0 1
  have h₃ : Conjugate (σ.edge ((a.staged H hH ρ ε).mapAlong (framedMap g)) (0 : Fin 2) 1).hom
      (σ.edge ((a.mapAlong (framedMap g)).staged H hH ρ ε) (0 : Fin 2) 1).hom :=
    σ.edge_conjugate_congr (staged_mapAlong g a H hH ρ ε) rfl rfl
  exact (h₁.trans h₂).trans
    (h₃.trans (σ.homotopyApp_conjugate H hH k ((framedMap g).app _ x)).symm)

/-- The transport at the beginning, then the homotopy, is the transport at the end. -/
theorem transport_comp_homotopyApp
    (ψ : PseudoSection (pictureSet (FramedPictureCell.incl.obj X)) (indexed M))
    (k : Fin (e.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    Conjugate
      (Hom.app (ψ.transportHom (H.comap (OrderHom.const (Fin 1) (0 : Fin 2))))
          ((framedInclusion X).app _ x) ≫ ((framedShift X).obj ψ).homotopyApp H hH k x)
      (Hom.app (ψ.transportHom (H.comap (OrderHom.const (Fin 1) (1 : Fin 2))))
        ((framedInclusion X).app _ x)) := by
  let b : ParamPicture e (FramedPictureCell.incl.obj X) :=
    ⟨0, OrderHom.const (Fin 1) k, (framedInclusion X).app _ x⟩
  let ρ : Fin (1 + 1) →o Fin 1 := OrderHom.const _ 0
  let ε : Fin (1 + 1) →o Fin 2 := pairHom (show (0 : Fin 2) ≤ 1 by decide)
  let a := b.restrict ρ
  let K : FramePath 1 := H.comap ε
  have hT : ∀ v : Fin 2, Conjugate
      (Hom.app (ψ.transportHom (H.comap (OrderHom.const (Fin 1) (ε v))))
        ((framedInclusion X).app _ x)) (ψ.transport a K v).hom := fun v => by
    refine (ψ.transportHom_app _ k _).trans (Conjugate.trans ?_ (ψ.transport_vertex a K v
      (r := (H.comap (OrderHom.const (Fin 1) (ε v))).constFamily 0)
      ((FramePath.comap_comap (OrderHom.const (Fin 1) v) ε H).trans (FramePath.comap_comap
        (OrderHom.const (Fin 1) (0 : Fin 1)) (OrderHom.const (Fin 1) (ε v)) H).symm)))
    exact (ψ.transport_conjugate_congr ((restrict_restrict' b ρ (OrderHom.const (Fin 1) v)).trans
      (vertex_self ((framedInclusion X).app _ x))) _ _).symm
  have hE : Conjugate (((framedShift X).obj ψ).homotopyApp H hH k x)
      (ψ.edge (a.rotate K) 0 1).hom := by
    refine (((framedShift X).obj ψ).homotopyApp_conjugate H hH k x).trans
      ((ψ.edge_precomp (framedInclusion X) _ 0 1).trans (ψ.edge_conjugate_congr ?_ rfl rfl))
    exact congrArg (fun q => (⟨1, (OrderHom.const (Fin 1) k).comp ρ,
      q⟩ : ParamPicture e (FramedPictureCell.incl.obj X))) (ULift.ext _ _ rfl)
  have he : Conjugate (ψ.edge a 0 1).hom (𝟙 (ψ.read.obj (b.vertex (0 : Fin 1)))) :=
    (ψ.edge_conjugate_of_hom (b.restrictHom ρ) 0 1).trans
      (Conjugate.of_eq (ψ.edge_self b (0 : Fin 1)))
  exact (((hT 0).comp hE).trans ((Conjugate.of_eq (ψ.edge_rotate a K 0 1)).trans
    (he.id_comp _))).trans (hT 1).symm

end PseudoSection

open PseudoSection

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] {θ : 𝟭 E ≅ 𝟭 E}
  {X : FramedPictureCell} {σ : PseudoSection (framedSet X) (cellGroupoids E)}

/-- **The lift at the end of a family.** -/
theorem isLoopLift_family (H : FramePath 1) (hH : H.rot = 1)
    {F : σ ⟶ (precomp (framedLoopMap (H.comap (OrderHom.const (Fin 1) (0 : Fin 2)))
      (FramePath.comap_rot hH _) X)).obj σ}
    (hF : IsLoopLift θ σ _ (FramePath.comap_rot hH _) F) :
    IsLoopLift θ σ (H.comap (OrderHom.const (Fin 1) (1 : Fin 2))) (FramePath.comap_rot hH _)
      (F ≫ (σ.homotopyVertexHom H hH).toHom) := fun Y g ψ β e k x => by
  refine ((ψ.obj.transport_comp_homotopyApp H hH k x).symm.comp (Conjugate.refl _)).trans
    ((Conjugate.of_eq (Category.assoc _ _ _)).trans ?_)
  refine ((Conjugate.refl _).comp (Conjugate.of_eq (homotopyApp_naturality H hH β k x))).trans
    ((Conjugate.of_eq (Category.assoc _ _ _).symm).trans ?_)
  refine ((hF g ψ β k x).comp (homotopyApp_precomp H hH g σ k x)).trans
    ((Conjugate.of_eq (Category.assoc _ _ _)).trans ?_)
  exact (Conjugate.refl _).comp ((Conjugate.refl _).comp
    (Conjugate.of_eq (σ.homotopyHom_app H hH k _).symm))

/-- **Lifts of all loops exist as soon as the loop of one turn has them.** -/
theorem hasLoopLift_of_turn
    (h : HasLoopLift θ σ (axisPath (ContinuousMap.const (ExtSimplex 0) (2 * π))))
    (η : FramePath 0) : HasLoopLift θ σ η := fun hη =>
  FramePath.loop_induction (P := HasLoopLift θ σ) (hasLoopLift_one θ σ) h
    (fun _ _ hp hq h₁ h₂ => hasLoopLift_mul hp hq h₁ h₂)
    (fun H hH h₀ _ => by
      obtain ⟨F, hF⟩ := h₀ (FramePath.comap_rot hH _)
      exact ⟨_, isLoopLift_family H hH hF⟩) η hη hη

end HigherFusion

end
