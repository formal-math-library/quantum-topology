/-
Exactness of vertical composition in a componentwise-signature bordism bicategory.
-/
import Canon.Lemmas.Bordism.CellLaws
import Canon.Lemmas.Bordism.Oriented.TwoGluingUnique
import Canon.Lemmas.BordismPresentation.Signature.ShiftSplit

/-!
# Exact shifts: classes and vertical composition

In a componentwise-signature bordism bicategory, for a model of a presentation, lying over one
class is a congruence for the three compositions, and vertical composition is exact: every cell
over the class of a composite is a composite of cells over the classes of the factors, and over
a tame class two such factorisations differ by a shift of the seam, provided that every function
of the components of a surface is realised by a shift.

## Main definitions

* `BordismPresentation.Signature.RealisesShifts π L`.

## Main results

* `sameClass_comp`, `sameClass_hcomp`, `sameClass_tensor`: a congruence.
* `tameClass_of_comp`, `tameClass_of_hcomp`, `tameClass_over`: the factors of a tame class.
* `comp_split_sameClass`, `comp_unique_sameClass`: exactness.
-/

open scoped CategoryTheory.Prod
open CategoryTheory Bicategory Set

noncomputable section

universe w v u₁ u

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

variable {P : SymmetricMonoidalPresentation.{u}}
  {B : Bordism.ComponentwiseSignatureBordismBicategory} {ψ : P.Model B.toSymMonBicat}

/-- Lying over one class is an equivalence relation. -/
theorem sameClass_equivalence ⦃a b : FreeMonoidalCategory P.gen₀⦄
    ⦃f g : BinarySentence P.gen₁ a b⦄ : Equivalence (@SameClass P B ψ a b f g) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩

/-- Vertical composites of cells over one class lie over one class. -/
theorem sameClass_comp ⦃a b : FreeMonoidalCategory P.gen₀⦄
    ⦃f g h : BinarySentence P.gen₁ a b⦄ {α α' : ψ.sentence f ⟶ ψ.sentence g}
    {β β' : ψ.sentence g ⟶ ψ.sentence h} (hα : SameClass ψ α α') (hβ : SameClass ψ β β') :
    SameClass ψ (α ≫ β) (α' ≫ β') := by
  have h₁ := B.cells.isVComp α β
  have h₂ := B.cells.isVComp α' β'
  unfold SameClass at *
  rw [hα, hβ] at h₁
  exact h₁.unique h₂

/-- Horizontal composites of cells over one class lie over one class. -/
theorem sameClass_hcomp ⦃a b c : FreeMonoidalCategory P.gen₀⦄
    ⦃f g : BinarySentence P.gen₁ b c⦄ ⦃f' g' : BinarySentence P.gen₁ a b⦄
    {α α' : ψ.sentence f' ⟶ ψ.sentence g'} {β β' : ψ.sentence f ⟶ ψ.sentence g}
    (hα : SameClass ψ α α') (hβ : SameClass ψ β β') :
    @SameClass P B ψ a c (f.comp f') (g.comp g') (α ▷ ψ.sentence f ≫ ψ.sentence g' ◁ β)
      (α' ▷ ψ.sentence f ≫ ψ.sentence g' ◁ β') := by
  have h₁ := B.cells.isHComp α β
  have h₂ := B.cells.isHComp α' β'
  unfold SameClass at *
  rw [hα, hβ] at h₁
  exact h₁.unique h₂

/-- Tensor products of cells over one class lie over one class. -/
theorem sameClass_tensor ⦃a b a' b' : FreeMonoidalCategory P.gen₀⦄
    ⦃f g : BinarySentence P.gen₁ a b⦄ ⦃f' g' : BinarySentence P.gen₁ a' b'⦄
    {α α' : ψ.sentence f ⟶ ψ.sentence g} {β β' : ψ.sentence f' ⟶ ψ.sentence g'}
    (hα : SameClass ψ α α') (hβ : SameClass ψ β β') :
    @SameClass P B ψ _ _ (f.tensor f') (g.tensor g')
      (tensorMap₂ B.toSymMonBicat.monoidal.tensor α β)
      (tensorMap₂ B.toSymMonBicat.monoidal.tensor α' β') := by
  unfold SameClass at *
  obtain ⟨W, hW⟩ := TwoBordism.Class.exists_rep (B.hom₂ α).bordismClass
  obtain ⟨W', hW'⟩ := TwoBordism.Class.exists_rep (B.hom₂ β).bordismClass
  exact eq_of_heq ((B.cells.hom₂_tensor α β W W' hW.symm hW'.symm).trans
    (B.cells.hom₂_tensor α' β' W W' (hα.symm.trans hW.symm) (hβ.symm.trans hW'.symm)).symm)

/-- A cell over the class of a tame one is tame. -/
theorem tameClass_over ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
    {α α' : ψ.sentence f ⟶ ψ.sentence g} (h : SameClass ψ α α') (hα : TameClass ψ α) :
    TameClass ψ α' :=
  hα.imp fun _ hX => ⟨hX.1.trans h, hX.2⟩

/-- The factors of a tame vertical composite are tame. -/
theorem tameClass_of_comp ⦃a b : FreeMonoidalCategory P.gen₀⦄
    ⦃f g h : BinarySentence P.gen₁ a b⦄ (α : ψ.sentence f ⟶ ψ.sentence g)
    (β : ψ.sentence g ⟶ ψ.sentence h) (hT : TameClass ψ (α ≫ β)) :
    TameClass ψ α ∧ TameClass ψ β := by
  obtain ⟨X, hX, hX'⟩ := hT
  obtain ⟨W₁, W₂, Z, j₁, j₂, h₁, h₂, hZ, hg⟩ := B.cells.isVComp α β
  have htame := hX'.of_equiv (TwoBordism.Class.mk_eq_mk_iff.1 (hX.trans hZ.symm))
  exact ⟨⟨W₁, h₁, htame.of_vertical_left hg⟩, ⟨W₂, h₂, htame.of_vertical_right hg⟩⟩

/-- The factors of a tame horizontal composite are tame. -/
theorem tameClass_of_hcomp ⦃a b c : FreeMonoidalCategory P.gen₀⦄
    ⦃f g : BinarySentence P.gen₁ b c⦄ ⦃f' g' : BinarySentence P.gen₁ a b⦄
    (α : ψ.sentence f' ⟶ ψ.sentence g') (β : ψ.sentence f ⟶ ψ.sentence g)
    (hT : @TameClass P B ψ a c (f.comp f') (g.comp g')
      (α ▷ ψ.sentence f ≫ ψ.sentence g' ◁ β)) :
    TameClass ψ α ∧ TameClass ψ β := by
  obtain ⟨X, hX, hX'⟩ := hT
  obtain ⟨W, W', Z, j, j', h₁, h₂, hZ, hg⟩ := B.cells.isHComp α β
  have htame := hX'.of_equiv (TwoBordism.Class.mk_eq_mk_iff.1 (hX.trans hZ.symm))
  exact ⟨⟨W, h₁, htame.of_horizontal_left hg⟩, ⟨W', h₂, htame.of_horizontal_right hg⟩⟩

/-- Where signatures determine the classes, every representative of weight zero of the class of
a cylinder is a representative of an identity 2-cell. -/
theorem mk_eq_hom₂_id (hdet : ∀ A A', WeightsDetermine A A') {a b : B.toSymMonBicat.carrier}
    (f : a ⟶ b) {e : TwoHom (B.hom f) (B.hom f)} (he : e.bounding.HasZeroSignature)
    (hcl : TwoBordism.Class.mk e.bordism = TwoBordism.Class.id (B.hom f).bordism) :
    TwoClass.mk e = B.hom₂ (𝟙 f) :=
  WeightsDetermine.eq_of_hasZeroSignature (hdet _ _) ⟨e, rfl, he⟩ (B.bicategoryCells.hom₂_id f)
    (hcl.trans (B.cells.hom₂_id f).symm)

variable {N : SymMonBicat.{w, v, u₁}} {φ : P.Model N}

/-- Every function of the components of the surface of a sentence is the shift of the image of
a shift of the sentence. -/
def RealisesShifts (π : ModelComparison φ ψ)
    (L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x))) : Prop :=
  ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ (f : BinarySentence P.gen₁ a b)
    (u : ConnectedComponents (B.hom (ψ.sentence f)).bordism.carrier →₀ ℤ),
    ∃ K ∈ sentenceShifts φ L f, IsSeamShift (B.hom₂ (π.map K)) u

/-- **Totality of vertical composition.** -/
theorem comp_split_sameClass (hdet : ∀ A A', WeightsDetermine A A')
    (hloc : ∀ A A', GluingLocality A A') (hall : ∀ A A', HasAllShifts A A')
    ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g h : BinarySentence P.gen₁ a b⦄
    (α : ψ.sentence f ⟶ ψ.sentence g) (β : ψ.sentence g ⟶ ψ.sentence h)
    (γ : ψ.sentence f ⟶ ψ.sentence h) (hγ : SameClass ψ (α ≫ β) γ) :
    ∃ α' β', SameClass ψ α α' ∧ SameClass ψ β β' ∧ α' ≫ β' = γ := by
  obtain ⟨a', b', ha, hb, hd⟩ := exists_factors (hdet _ _) (hloc _ _) (hall _ _)
    (B.bicategoryCells.isVComp α β) hγ.symm
  refine ⟨B.hom₂.symm a', B.hom₂.symm b', ?_, ?_, B.hom₂.injective (hd _ ?_)⟩
  · show (B.hom₂ α).bordismClass = (B.hom₂ (B.hom₂.symm a')).bordismClass
    rw [B.hom₂.apply_symm_apply, ha]
  · show (B.hom₂ β).bordismClass = (B.hom₂ (B.hom₂.symm b')).bordismClass
    rw [B.hom₂.apply_symm_apply, hb]
  · have h := B.bicategoryCells.isVComp (B.hom₂.symm a') (B.hom₂.symm b')
    rwa [B.hom₂.apply_symm_apply, B.hom₂.apply_symm_apply] at h

/-- **Uniqueness of vertical composition over tame classes.** -/
theorem comp_unique_sameClass (hdet : ∀ A A', WeightsDetermine A A')
    (hloc : ∀ A A', GluingLocality A A') {π : ModelComparison φ ψ}
    {L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x))} (hreal : RealisesShifts π L)
    ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g h : BinarySentence P.gen₁ a b⦄
    (α α' : ψ.sentence f ⟶ ψ.sentence g) (β β' : ψ.sentence g ⟶ ψ.sentence h)
    (hT : TameClass ψ (α ≫ β)) (hα : SameClass ψ α α') (hβ : SameClass ψ β β')
    (he : α ≫ β = α' ≫ β') :
    ∃ K ∈ sentenceShifts φ L g, α' = α ≫ π.map K ∧ β = π.map K ≫ β' := by
  obtain ⟨x, y, z, hx, hy, hz, hg⟩ := B.bicategoryCells.isVComp α β
  obtain ⟨x', y', z', hx', hy', hz', hg'⟩ := B.bicategoryCells.isVComp α' β'
  obtain ⟨X, hX, hXt⟩ := hT
  have htame : IsTame z.bordism := hXt.of_equiv
    (TwoBordism.Class.mk_eq_mk_iff.1 (hX.trans (congrArg TwoClass.bordismClass hz).symm))
  unfold SameClass at hα hβ
  rw [← hx, ← hx'] at hα
  rw [← hy, ← hy'] at hβ
  obtain ⟨ψ₁, hψ₁⟩ := TwoBordism.Class.mk_eq_mk_iff.1 hα
  obtain ⟨ψ₂, hψ₂⟩ := TwoBordism.Class.mk_eq_mk_iff.1 hβ
  obtain ⟨s, hs⟩ := exists_shiftsBy x x' ψ₁ hψ₁
  obtain ⟨t, ht⟩ := exists_shiftsBy y y' ψ₂ hψ₂
  obtain ⟨u, hu₁, hu₂⟩ := exists_seam (hloc _ _) hg hg' htame
    (hz.trans ((congrArg B.hom₂ he).trans hz'.symm)) hs ht
  obtain ⟨K, hK, hKu⟩ := hreal g u
  refine ⟨K, hK, B.hom₂.injective ?_, B.hom₂.injective ?_⟩
  · refine hx'.symm.trans (eq_of_isVComp_seamShift_right (hdet _ _) (hloc _ _) hKu
      (fun e he0 hcl => ?_) hu₁ (hx.symm ▸ B.bicategoryCells.isVComp α (π.map K))).symm
    rw [mk_eq_hom₂_id hdet _ he0 hcl, hx]
    simpa using B.bicategoryCells.isVComp α (𝟙 (ψ.sentence g))
  · refine hy.symm.trans (eq_of_isVComp_seamShift_left (hdet _ _) (hloc _ _) hKu
      (fun e he0 hcl => ?_) (hu₂.symm.congr fun V hV => ?_)
      (hy'.symm ▸ B.bicategoryCells.isVComp (π.map K) β')).symm
    · rw [mk_eq_hom₂_id hdet _ he0 hcl, hy']
      simpa using B.bicategoryCells.isVComp (𝟙 (ψ.sentence g)) β'
    · have hV' := (isClopen_trace y' hV).preimage ψ₂.continuous
      rw [componentSum_pushComponents (continuous_sourcePoint y') (isClopen_trace y' hV),
        componentSum_neg, componentSum_pushComponents ψ₂.continuous (isClopen_trace y' hV),
        componentSum_neg, componentSum_pushComponents (continuous_sourcePoint y) hV', neg_neg]
      refine congrArg (componentSum u) (Set.ext fun p => ?_)
      exact iff_of_eq (congrArg (· ∈ boundingTrace y' V) (hu₂.1.apply_endPoints.1 p).symm)

end BordismPresentation.Signature
