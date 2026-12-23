/-
The extension to all families of surfaces is symmetric monoidal.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.CoverUniversal
import Canon.Bridge.Proofs.FactorizationHomology.Families.Extension

/-!
# The extension is symmetric monoidal

* `FamPseudoOn.Pick.exists_comparison`, `exists_inverse_comparison`: two cocones at a family with
  the same values differ by a morphism with universal coordinates.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam OperadicNerve Surface

namespace FamPseudoOn.Pick

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {Q : FamClass U hC}
  {P : C → Prop} {V : FamPseudoOn k Q P} {Large : C → Prop} {X : Q.Wide}
  {value : Fin X.fam.1 → Pr.{w, w, w + 1} k} (p q : V.Pick Large X value)

include p in
theorem isAdmissible_some : IsAdmissible Large X (Y := PrOp.Fam.of value) some :=
  fun _ j h hl => p.isZeroCat j (Option.some_injective _ h ▸ hl)

/-- Two cocones with the same values are compared by a morphism of families. -/
theorem exists_comparison : ∃ h : PrOp.Fam.of value ⟶ PrOp.Fam.of value,
    PrOp.Fam.Hom.index h = some ∧
      Nonempty (p.col.postcomp (PrOp.Fam.Hom.functor h) ≅ q.col) :=
  let f := p.out (PrOp.Fam.of value) some (isAdmissible_some p) q.col q.hasMultiLegs
  ⟨f.hom, f.index_hom, ⟨f.iso⟩⟩

/-- The comparisons in the two directions are inverse up to isomorphism. -/
theorem exists_inverse_cell {h h' : PrOp.Fam.of value ⟶ PrOp.Fam.of value}
    (hi : PrOp.Fam.Hom.index h = some) (hi' : PrOp.Fam.Hom.index h' = some)
    (e : p.col.postcomp (PrOp.Fam.Hom.functor h) ≅ q.col)
    (e' : q.col.postcomp (PrOp.Fam.Hom.functor h') ≅ p.col) :
    Nonempty (𝟙 (PrOp.Fam.of value) ⟶ h ≫ h') := by
  have hc : PrOp.Fam.Hom.index (h ≫ h') = some := funext fun i =>
    (PrOp.Fam.Hom.index_comp h h' i).trans (by rw [hi, hi']; rfl)
  obtain ⟨θ, -⟩ := (p.existsUnique _ some (isAdmissible_some p) (𝟙 _) (h ≫ h') rfl hc
    (DiskFunctor.PathCocone.postcompId p.col ≪≫ e'.symm ≪≫
      DiskFunctor.PathCocone.postcompMapIso e.symm (PrOp.Fam.Hom.functor h') ≪≫
      DiskFunctor.PathCocone.postcompComp p.col (PrOp.Fam.Hom.functor h)
        (PrOp.Fam.Hom.functor h'))).exists
  exact ⟨cellOf θ hc.symm⟩

/-- Two cocones with the same values differ by a morphism with universal coordinates. -/
theorem exists_inverse_comparison : ∃ h h' : PrOp.Fam.of value ⟶ PrOp.Fam.of value,
    (PrOp.Fam.Hom.index h = some ∧ IsUniversalHom h ∧
      Nonempty (p.col.postcomp (PrOp.Fam.Hom.functor h) ≅ q.col)) ∧
    (PrOp.Fam.Hom.index h' = some ∧ IsUniversalHom h' ∧
      Nonempty (q.col.postcomp (PrOp.Fam.Hom.functor h') ≅ p.col)) ∧
    Nonempty (𝟙 (PrOp.Fam.of value) ⟶ h ≫ h') := by
  obtain ⟨h, hi, ⟨e⟩⟩ := p.exists_comparison q
  obtain ⟨h', hi', ⟨e'⟩⟩ := q.exists_comparison p
  obtain ⟨a⟩ := p.exists_inverse_cell q hi hi' e e'
  obtain ⟨b⟩ := q.exists_inverse_cell p hi' hi e' e
  exact ⟨h, h', ⟨hi, isUniversalHom_of_inverse h' a b, ⟨e⟩⟩,
    ⟨hi', isUniversalHom_of_inverse h b a, ⟨e'⟩⟩, ⟨a⟩⟩

end FamPseudoOn.Pick

namespace FamPseudo

open DiskFunctor.PathCocone

variable {k : Type w} [CommRing k] {V : DiskPseudo.{w} k}

/-- Over a morphism that covers, the value of the extension has universal coordinates. -/
theorem isUniversalHom_extension (hV : V.HasProjections) (hF : V.IsFusing) {X Y : SurfFam.{w}}
    (F : X ⟶ Y) (hc : IsCoverHom F) :
    IsUniversalHom (((extension hV).val ⟨⟨X⟩, fun _ => trivial⟩ ⟨⟨Y⟩, fun _ => trivial⟩).obj
      ⟨⟨F, trivial⟩⟩) := by
  let mX := fun l => extMember V (X.2 l)
  let mY := fun l => extMember V (Y.2 l)
  obtain ⟨pX, ⟨iX⟩⟩ := exists_pick hV mX
  obtain ⟨pY, ⟨iY⟩⟩ := exists_pick hV mY
  let qX := extPick hV ⟨X⟩
  let qY := extPick hV ⟨Y⟩
  let f := FamPseudoOn.step (V := V.toOn) (Large := IsLargeSurface.{w + 1, w})
    isLargeSurface_of_hom (i := FamPseudoOn.pickIndex (extValue V) (extPick hV) ⟨X⟩)
    (j := FamPseudoOn.pickIndex (extValue V) (extPick hV) ⟨Y⟩) ⟨F, trivial⟩
  change IsUniversalHom f.hom
  obtain ⟨hX, hX', ⟨hXi, hXu, ⟨eX⟩⟩, -, -⟩ :=
    FamPseudoOn.Pick.exists_inverse_comparison pX qX
  obtain ⟨hY, hY', ⟨hYi, hYu, ⟨eY⟩⟩, ⟨hYi', hYu', -⟩, ⟨aY⟩⟩ :=
    FamPseudoOn.Pick.exists_inverse_comparison qY pY
  let g := hX ≫ f.hom ≫ hY
  have hg : PrOp.Fam.Hom.index g = OperadicNerve.Fam.Hom.index F := funext fun i => by
    refine (PrOp.Fam.Hom.index_comp hX (f.hom ≫ hY) i).trans ?_
    rw [hXi, Option.bind_some]
    refine (PrOp.Fam.Hom.index_comp f.hom hY i).trans ?_
    rw [hYi, Option.bind_fun_some]
    exact congrFun f.index_hom i
  let e₁ : pX.col.postcomp (PrOp.Fam.Hom.functor g) ≅ pY.col.precomp (FamPseudo.wideHom F) :=
    (postcompComp pX.col (PrOp.Fam.Hom.functor hX)
      (PrOp.Fam.Hom.functor f.hom ⋙ PrOp.Fam.Hom.functor hY)).symm ≪≫
    postcompMapIso eX _ ≪≫ (postcompComp qX.col _ _).symm ≪≫ postcompMapIso f.iso _ ≪≫
    (postcompPrecomp qY.col _ _).symm ≪≫ precompMapIso eY _
  have hgu : IsUniversalHom g := isUniversalHom_of_isCoverHom hV hF mX mY hg
    (postcompMapIso iX.symm _ ≪≫ famIso e₁ ≪≫ precompMapIso iY F) hc
  have hfY : IsUniversalHom (f.hom ≫ hY) := isUniversalHom_of_cancel hXu hgu (𝟙 g)
  refine isUniversalHom_comp hfY hYu' (cellOf
    (Functor.isoWhiskerLeft (PrOp.Fam.Hom.functor f.hom) aY.1) (funext fun i => ?_))
  rw [PrOp.Fam.Hom.index_comp, PrOp.Fam.Hom.index_comp, hYi, hYi', Option.bind_fun_some,
    Option.bind_fun_some]

end FamPseudo

end FactorizationHomology.Bridge

end
