import Canon.ClassicalLanglands.StackLineBundle
import Canon.Lemmas.ClassicalLanglands.Picard.CubicWitness
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackConst
import Canon.Lemmas.FurtherNotions.StackCharacter
import Canon.Lemmas.StatementNotions.RankOne

/-!
# Tests for constant modules and line bundles on stacks

A constant module has its value on the base, keeps it along maps of stacks, and maps of values give
morphisms. A morphism is an isomorphism at the source of an arrow if it is one at the target.

On the points of a scheme `X` the line bundles are the invertible modules on `X`, so they need not
be free. On the trivial torsors of a constant group each character gives a line bundle, which is a
constant module, and then trivial, only for the trivial character. A line bundle has rank one and no
other rank, and tensor products, duals and inverse images of line bundles are line bundles.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory Limits

namespace AlgebraicGeometry.StackModuleSanity

open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}

/-! ### Constant modules and morphisms -/

/-- At a point lying over the identity of the base a constant module has its value. -/
theorem const_value (M : B.Modules) [M.IsQuasicoherent] :
    Nonempty ((StackModule.const (𝟭 (Over B)) M).obj (Over.mk (𝟙 B)) ≅ M) :=
  ⟨(pullbackId B).app M⟩

/-- The constant module with value the structure sheaf is the structure sheaf. -/
theorem nonempty_const_structureModule_iso :
    Nonempty (StackModule.const π (structureModule B) ≅ StackModule.unit π) :=
  ⟨FurtherNotions.StackTensor.constUnit π⟩

/-- A map of modules on the base gives a morphism of the constant modules, equal to its inverse
image at each point. -/
def constHom {M N : B.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N) :
    StackModule.const π M ⟶ StackModule.const π N where
  app y := (Scheme.Modules.pullback (π.obj y).hom).map φ
  naturality {_ b} f :=
    ((pullbackComp (π.map f).left (π.obj b).hom).hom ≫
      (pullbackCongr (Over.w (π.map f))).hom).naturality φ

/-- A morphism is an isomorphism at the source of an arrow if it is one at the target. -/
theorem isIso_app {L M : StackModule π} (φ : L ⟶ M) {a b : Y} (f : a ⟶ b) [IsIso (φ.app b)] :
    IsIso (φ.app a) := by
  have : IsIso (L.map f ≫ φ.app a) := φ.naturality f ▸ inferInstance
  exact IsIso.of_isIso_comp_left (L.map f) (φ.app a)

/-- No family of maps that is the identity at the target of an arrow and zero at its source is a
morphism, unless the module is zero at the source. -/
theorem not_exists_hom_zero_id (L : StackModule π) {a b : Y} (f : a ⟶ b)
    (hL : ¬ IsZero (L.obj a)) :
    ¬ ∃ φ : StackModule.Hom L L, φ.app b = 𝟙 _ ∧ φ.app a = 0 := by
  rintro ⟨φ, hb, ha⟩
  have : IsIso (φ.app b) := by rw [hb]; infer_instance
  have h := isIso_app φ f
  rw [ha] at h
  exact hL ((IsZero.iff_id_eq_zero _).mpr (isIsoZeroSelfEquiv _ h))

variable {Z : Type w'} [Category.{v'} Z]

/-- The inverse image of a constant module is constant. -/
theorem nonempty_pullback_const_iso (M : B.Modules) [M.IsQuasicoherent] (F : Z ⥤ Y) :
    Nonempty ((StackModule.const π M).pullback F ≅ StackModule.const (F ⋙ π) M) :=
  ⟨StackModule.pullbackConstIso M F⟩

/-! ### Line bundles -/

/-- The line bundles are the modules that are invertible at each point. -/
theorem isLineBundle_iff_isInvertible {L : StackModule π} :
    L.IsLineBundle ↔ ∀ y, (L.obj y).IsInvertible :=
  ⟨fun h y => StatementNotions.isInvertible_of_rank_one (h.isLocallyFree y),
    fun h => ⟨fun y => StatementNotions.isLocallyFreeOfRank_one (h y)⟩⟩

/-- On a stack with a universal point, such as the stack of points of a scheme, a module is a line
bundle if it is invertible there. -/
theorem isLineBundle_iff_of_isTerminal {L : StackModule π} {t : Y} (ht : IsTerminal t) :
    L.IsLineBundle ↔ (L.obj t).IsInvertible :=
  isLineBundle_iff_isInvertible.trans ⟨fun h => h t, fun h y =>
    (h.pullback (π.map (ht.from y)).left).of_iso (asIso (L.map (ht.from y)))⟩

/-- Over some scheme there is a line bundle that is not free at a point. -/
theorem exists_isLineBundle_not_free :
    ∃ (X : Scheme.{0}) (L : StackModule (𝟭 (Over X))), L.IsLineBundle ∧
      IsEmpty (L.obj (Over.mk (𝟙 X)) ≅ SheafOfModules.unit X.ringCatSheaf) := by
  obtain ⟨X, -, M, -, hM, -⟩ := exists_nontrivial_lineBundle_rat
  have := M.2.isQuasicoherent
  exact ⟨X.left, StackModule.const _ M.1,
    isLineBundle_iff_isInvertible.2 fun y => M.2.pullback y.hom,
    ⟨fun e => hM.false (((pullbackId _).app M.1).symm ≪≫ e)⟩⟩

open FurtherNotions.StackCharacter in
/-- A character of a group `G` gives a line bundle on the trivial torsors of the constant group `G`,
which is trivial exactly if the character is. -/
theorem isLineBundle_character {G : Type v} [Group G] (χ : G →* Γ(B, ⊤)ˣ) :
    (character χ).IsLineBundle ∧
      (Nonempty (character χ ≅ StackModule.unit (torsors B G)) ↔ χ = 1) :=
  ⟨FurtherNotions.StackCharacter.isLineBundle_character χ,
    ⟨fun ⟨e⟩ => eq_of_iso (e ≪≫ (characterOne B G).symm), fun h => h ▸ ⟨characterOne B G⟩⟩⟩

open FurtherNotions.StackCharacter FurtherNotions.StackTensor in
/-- The line bundle of a character is a constant module only for the trivial character, as the
automorphisms of a point act trivially on the value of a constant module. -/
theorem exists_iso_const_character_iff {G : Type v} [Group G] (χ : G →* Γ(B, ⊤)ˣ) :
    (∃ (M : B.Modules) (_ : M.IsQuasicoherent),
      Nonempty (character χ ≅ StackModule.const (torsors B G) M)) ↔ χ = 1 := by
  constructor
  · rintro ⟨M, _, ⟨e⟩⟩
    have i : structureModule B ≅ M :=
      StackModule.isoApp e (trivialTorsor B G) ≪≫ (pullbackId B).app M
    have e' := StackModule.constIso (π := torsors B G) i
    exact eq_of_iso (e ≪≫ e'.symm ≪≫ constUnit _ ≪≫ (characterOne B G).symm)
  · rintro rfl
    exact ⟨_, inferInstance, ⟨characterOne B G ≪≫ (constUnit _).symm⟩⟩

open ClassicalLanglands.CurveBridge in
/-- At a point on a non-empty scheme a line bundle has rank one and no other rank. -/
theorem eq_one_of_isLocallyFreeOfRank {L : StackModule π} (hL : L.IsLineBundle) (y : Y)
    [Nonempty (π.obj y).left] {n : ℕ} (h : IsLocallyFreeOfRank n (L.obj y)) : n = 1 := by
  obtain ⟨x⟩ := ‹Nonempty (π.obj y).left›
  obtain ⟨U, hU, e, he⟩ := exists_frame_fin h x
  obtain ⟨V, hV, e', he'⟩ := exists_frame_fin (hL.isLocallyFree y) x
  have : Nonempty (U ⊓ V : (π.obj y).left.Opens) := ⟨⟨x, hU, hV⟩⟩
  exact Fin.equiv_iff_eq.1
    ⟨(he.basis (V := U ⊓ V) inf_le_left).indexEquiv (he'.basis (V := U ⊓ V) inf_le_right)⟩

/-- The free module of rank `n` is a line bundle only for `n = 1`. -/
theorem isLineBundle_const_free_iff (y : Y) [Nonempty (π.obj y).left] (n : ℕ) :
    (StackModule.const π (SheafOfModules.free (ULift.{u} (Fin n)) : B.Modules)).IsLineBundle ↔
      n = 1 := by
  have hF : IsLocallyFreeOfRank n (SheafOfModules.free (ULift.{u} (Fin n)) : B.Modules) :=
    ⟨(SheafOfModules.free.generatingSections (ULift.{u} (Fin n))).localGeneratorsData,
      inferInstance, fun _ => ⟨Equiv.ulift⟩⟩
  have h (y : Y) : IsLocallyFreeOfRank n ((StackModule.const π _).obj y) :=
    isLocallyFreeOfRank_of_frames fun x => by
      have := hF.isVectorBundle.isQuasicoherent
      obtain ⟨U, hx, e, he⟩ :=
        ClassicalLanglands.CurveBridge.exists_frame_fin hF ((π.obj y).hom.base x)
      exact ⟨_, _, hx, ClassicalLanglands.CurveBridge.IsFrame.pullback (π.obj y).hom he⟩
  exact ⟨fun hL => eq_one_of_isLocallyFreeOfRank hL y (h y), fun hn => ⟨fun y => hn ▸ h y⟩⟩

/-- The zero module is no line bundle if some point lies on a non-empty scheme. -/
theorem not_isLineBundle_zero (L : StackModule π) (hL : ∀ y, IsZero (L.obj y)) (y : Y)
    [Nonempty (π.obj y).left] : ¬ L.IsLineBundle := fun h => by
  have h0 : IsLocallyFreeOfRank 0 (L.obj y) := isLocallyFreeOfRank_of_frames fun x =>
    ⟨⊤, isEmptyElim, trivial, fun W hW => ⟨Function.injective_of_subsingleton _, fun s => ⟨0, ?_⟩⟩⟩
  · exact zero_ne_one (eq_one_of_isLocallyFreeOfRank h y h0)
  · exact (congrArg (fun φ : L.obj y ⟶ L.obj y => φ.app W s)
      ((IsZero.iff_id_eq_zero _).mp (hL y))).symm

/-- The tensor product of line bundles is a line bundle. -/
theorem isLineBundle_tensor {L M : StackModule π} (hL : L.IsLineBundle) (hM : M.IsLineBundle) :
    (L.tensor M).IsLineBundle :=
  hL.tensor hM

/-- The dual of a line bundle is a line bundle, and inverse to it. -/
theorem isLineBundle_dual {L : StackModule π} (hL : L.IsLineBundle) :
    hL.dual.IsLineBundle ∧ Nonempty (L.tensor hL.dual ≅ StackModule.unit π) :=
  ⟨⟨fun y => isLocallyFreeOfRank_one_dual (hL.isLocallyFree y)⟩, ⟨hL.tensorDual⟩⟩

/-- The inverse image of a line bundle is a line bundle. -/
theorem isLineBundle_pullback {L : StackModule π} (hL : L.IsLineBundle) (F : Z ⥤ Y) :
    (L.pullback F).IsLineBundle :=
  hL.pullback_coherent F

end AlgebraicGeometry.StackModuleSanity

end
