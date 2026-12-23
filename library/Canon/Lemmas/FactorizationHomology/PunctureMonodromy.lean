/-
Existence and uniqueness of the monodromy around a puncture.
-/
import Canon.FactorizationHomology.PunctureLoop
import Canon.Lemmas.FactorizationHomology.PunctureTurn
import Canon.Lemmas.InfinityCat.OperadicNerveDegenerate
import Canon.Lemmas.InfinityCat.OperadicNervePaths
import Canon.Lemmas.PrOperad.CellMap.Sides
import Canon.Lemmas.PrOperad.Cells
import Canon.Lemmas.PrOperad.Simplices

/-!
# The monodromy around a puncture exists and is unique

Factorization homology with the module category of a punctured surface at the collar has exactly
one monodromy around the puncture.

* `exists_isPunctureMonodromyOf`: existence.
* `isPunctureMonodromyOf_unique`: uniqueness.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalRightAction Simplicial Opposite InfinityCat
open InfinityCat.OperadicNerve PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology

variable {k : Type w} [CommRing k] {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
  {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  {c : Surface.plane.{w + 1} false ⟶ S'} {A M : CategoryTheory.Pr.{w, w, w+1} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier]

/-- The module category `M` of a punctured surface has a monodromy around the puncture. -/
theorem exists_isPunctureMonodromyOf {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    (hI : IsIntervalModuleOf 𝔽 c A θ M) (h : Surface.IsPlaneBesidePuncture e j c) :
    ∃ Γ, IsPunctureMonodromyOf 𝔽 e j c A M Γ := by
  obtain ⟨hc, ⟨_, hM, ⟨_, _, -, _, _, _, hT, -, -⟩, -⟩, -⟩ := hI.2.1
  have hf : 𝔽.app _ (OperadicNerve.edge (Mfld2Op.attachHom c hc)) =
      PrOp.edge (PrOp.Fam.actionHom A M hM) :=
    (congrArg (𝔽.app (op ⦋1⦌)) (OperadicNerve.δ_zero_triangle _ _ (Path.refl _)).symm).trans
      ((SSet.δ_naturality_apply 𝔽 (0 : Fin 3) _).trans
        ((congrArg ((PrOp.{w} k).δ 0) hT).trans (PrOp.δ_zero_triangle _ _ _)))
  obtain ⟨γ, hγ⟩ := Mfld2Op.exists_isPunctureTurn h hc
  have hv : 𝔽.app _ (OperadicNerve.vertex (Mfld2Op.single S')) =
      PrOp.vertex (PrOp.Fam.single M) :=
    (congrArg (𝔽.app (op ⦋0⦌)) (OperadicNerve.δ_zero_edge _).symm).trans
      ((SSet.δ_naturality_apply 𝔽 (0 : Fin 2) _).trans
        ((congrArg ((PrOp.{w} k).δ 0) hf).trans (PrOp.δ_zero_edge _)))
  have hid : 𝔽.app _ (OperadicNerve.edge (𝟙 (Mfld2Op.single S'))) =
      PrOp.edge (𝟙 (PrOp.Fam.single M)) :=
    (congrArg (𝔽.app (op ⦋1⦌)) (OperadicNerve.σ_zero_vertex _).symm).trans
      ((SSet.σ_naturality_apply 𝔽 (0 : Fin 1) _).trans
        ((congrArg ((PrOp.{w} k).σ 0) hv).trans (PrOp.σ_zero_vertex _)))
  obtain ⟨f, p, hp, hf'⟩ := Bridge.CellMap.exists_app_triangle 𝔽
    (SSet.Edge.CompStruct.mk (e₀₁ := SSet.Edge.mk (OperadicNerve.edge (Mfld2Op.attachHom c hc))
        (OperadicNerve.δ_one_edge _) (OperadicNerve.δ_zero_edge _))
      (e₁₂ := SSet.Edge.mk (OperadicNerve.edge (𝟙 (Mfld2Op.single S')))
        (OperadicNerve.δ_one_edge _) (OperadicNerve.δ_zero_edge _))
      (e₀₂ := SSet.Edge.mk (OperadicNerve.edge (Mfld2Op.attachHom c hc))
        (OperadicNerve.δ_one_edge _) (OperadicNerve.δ_zero_edge _))
      (OperadicNerve.homotopy γ) (OperadicNerve.δ_two_homotopy γ)
      (OperadicNerve.δ_zero_homotopy γ) (OperadicNerve.δ_one_homotopy γ)) hf hid
  obtain rfl : f = PrOp.Fam.actionHom A M hM := PrOp.edge_injective (hf'.symm.trans hf)
  let q : PrOp.Fam.actionHom A M hM ⟶ PrOp.Fam.actionHom A M hM := p
  let Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a := fun m a =>
    (Hom.multiIso q).app ((pairFunctor M A).obj (m, a))
  have hΓ : ∀ {m m' : M.carrier} {a a' : A.carrier} (f : m ⟶ m') (g : a ⟶ a'),
      (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g) := by
    intro m m' a a' f g
    have key : (f ⊵ᵣ a ≫ m' ⊴ᵣ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊵ᵣ a ≫ m' ⊴ᵣ g) :=
      (Hom.multiIso q).hom.naturality (X := (pairFunctor M A).obj (m, a))
        (Y := (pairFunctor M A).obj (m', a')) fun i => match i with
          | ⟨0, _⟩ => f
          | ⟨1, _⟩ => g
    simpa only [actionHom_def] using key
  have hq : actionAutomorphism A M hM Γ hΓ = q :=
    Hom.multiIso_injective (Iso.ext (NatTrans.ext (funext fun x => by
      obtain ⟨⟨m, a⟩, rfl⟩ : ∃ y : M.carrier × A.carrier, (pairFunctor M A).obj y = x :=
        ⟨(x (0 : Fin 2), x (1 : Fin 2)), funext fun i => by fin_cases i <;> rfl⟩
      rfl)))
  exact ⟨Γ, ⟨θ, hI⟩, h, _, ⟨hc, γ, hγ, rfl⟩, hM, hΓ, hp.trans (congrArg PrOp.homotopy hq.symm)⟩

/-- An algebra has at most one monodromy around a puncture. -/
theorem isPunctureMonodromyOf_unique {Γ Γ' : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a}
    (h : IsPunctureMonodromyOf 𝔽 e j c A M Γ) (h' : IsPunctureMonodromyOf 𝔽 e j c A M Γ') :
    Γ = Γ' := by
  obtain ⟨-, -, _, ⟨hc, γ, hγ, rfl⟩, hM, hΓ, e₁⟩ := h
  obtain ⟨-, -, _, ⟨_, γ', hγ', rfl⟩, _, hΓ', e₂⟩ := h'
  obtain rfl := Mfld2Op.isPunctureTurn_unique hγ hγ'
  have e₃ : actionAutomorphism A M hM Γ hΓ = actionAutomorphism A M hM Γ' hΓ' :=
    PrOp.homotopy_injective (e₁.symm.trans e₂)
  exact funext fun m => funext fun a => Iso.ext
    (congrArg (fun q => (Hom.multiIso q).hom.app ((pairFunctor M A).obj (m, a))) e₃)

end FactorizationHomology
