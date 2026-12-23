import Canon.AlgebraicTopology.KTheory.StableCategory.Spectral
import Canon.AlgebraicTopology.KTheory.Waldhausen.SConstruction
import Canon.AlgebraicTopology.Quasicategory.Shape
import Canon.AlgebraicTopology.Quasicategory.TwoCategory


universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section
namespace SSet

local notation "𝒞" => quasicategoryOfQuasicategories

def quasicategoryOfQuasicategories.edgeFunctor (s : 𝒞 _⦋1⦌) :
    (s.obj ⟨⟨0⟩⟩).obj ⟶ (s.obj ⟨⟨1⟩⟩).obj :=
  ((SimplicialCategory.homEquiv' _ _).symm ((s.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app _
    (SimplicialCategory.homEquiv' _ _
      { I := Set.univ, left := trivial, right := trivial
        left_le := fun k _ => show (0 : Fin 2) ≤ k.down from Fin.zero_le _
        le_right := fun k _ => show k.down ≤ 1 from Fin.le_last _ }))).hom

def catPerf : (𝒞).Subcomplex where
  obj n := {σ | (∀ i : ⦋0⦌ ⟶ n.unop, IsStableCategory (((𝒞).map i.op σ).obj ⟨⟨0⟩⟩).obj ∧
      IsIdempotentComplete (((𝒞).map i.op σ).obj ⟨⟨0⟩⟩).obj) ∧
    ∀ e : ⦋1⦌ ⟶ n.unop,
      IsExactFunctor (quasicategoryOfQuasicategories.edgeFunctor ((𝒞).map e.op σ))}
  map f σ hσ := by
    obtain ⟨h₀, h₁⟩ := hσ
    refine (show _ ∧ _ from ⟨fun i => ?_, fun e => ?_⟩)
    · have h := h₀ (i ≫ f.unop)
      rwa [show (i ≫ f.unop).op = f ≫ i.op from rfl, Functor.map_comp_apply] at h
    · have h := h₁ (e ≫ f.unop)
      rwa [show (e ≫ f.unop).op = f ≫ e.op from rfl, Functor.map_comp_apply] at h

abbrev catPerfCompact : (catPerf.{u} : SSet.{u + 1}).Subcomplex := compactObjects.{u} _

def kanComplexNerve.pointVertex : kanComplexNerve.{u} _⦋0⦌ where
  obj _ := ⟨Δ[0], by
    have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    infer_instance⟩
  map _ _ := toUnit _ ≫ eId SSet.{u} _
  map_id _ := by
    rw [← Category.assoc, comp_toUnit, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  map_comp _ _ _ := by
    rw [comp_toUnit_assoc, ← tensorHom_comp_tensorHom,
      show toUnit _ ⊗ₘ toUnit _ = toUnit _ ≫ (λ_ (𝟙_ SSet.{u})).inv from
        CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _) (toUnit_unique _ _),
      Category.assoc, Category.assoc, MonoidalCategory.tensorHom_def', Category.assoc,
      ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]

abbrev terminalPresheaf (C : SSet.{u + 1}) : (presheaves.{u} C) _⦋0⦌ :=
  diagramVertex (const kanComplexNerve.pointVertex : C.op ⟶ kanComplexNerve.{u})

abbrev pointedPresheaves (C : SSet.{u + 1}) : SSet.{u + 1} :=
  pointedObjects (presheaves.{u} C) (terminalPresheaf C)

abbrev pointedPresheaves.forget (C : SSet.{u + 1}) : pointedPresheaves C ⟶ presheaves.{u} C :=
  pointedObjects.forget _ _

abbrev compactPerfPointedPresheaves : SSet.{u + 1} :=
  pointedPresheaves (catPerfCompact.{u} : SSet.{u + 1})

abbrev spectralPresheaves (C : SSet.{u + 1}) : SSet.{u + 1} :=
  (ihom C.op).obj infinityCategoryOfSpectra.{u}

def ihomSwap (A B Y : SSet.{u}) :
    (ihom A).obj ((ihom B).obj Y) ⟶ (ihom B).obj ((ihom A).obj Y) :=
  curry (curry (lift (snd _ _ ≫ fst _ _) (A ◁ snd _ _) ≫ B ◁ (ihom.ev A).app _ ≫
    (ihom.ev B).app Y))

def catPerfCardinalCompact (κ : Cardinal.{u}) : (catPerf.{u} : SSet.{u + 1}).Subcomplex :=
  fullSubcomplex (catPerf.{u} : SSet.{u + 1}) fun A => IsCatExCompact.{u, u} κ (A.1.obj ⟨⟨0⟩⟩).obj

abbrev presheafValue {C : SSet.{u + 1}} (F : (presheaves.{u} C) _⦋0⦌) (B : C _⦋0⦌) : SSet.{u} :=
  ((((evalAt kanComplexNerve.{u} (opObjEquiv.symm B)).app _ F).obj ⟨⟨0⟩⟩).obj)

abbrev spectrumSpace (E : infinityCategoryOfSpectra.{u} _⦋0⦌) (n : ℤ) : SSet.{u} :=
  (((stabilizationEval infinityCategoryOfPointedSpaces.{u} n ≫
    pointedObjectCategory.forget _).app (Opposite.op ⦋0⦌) E).obj ⟨⟨0⟩⟩).obj

end SSet
