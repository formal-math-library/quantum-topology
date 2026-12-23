/-
Squares of the companion system of the oriented bordism bicategory.
-/
import Canon.Lemmas.Bordism.Oriented.TensorCompanions
import Canon.Lemmas.Bordism.Oriented.NaturalCells
import Canon.Lemmas.Bicategory.Companions.Squares

/-!
# Squares of the bordism bicategory

Criteria with which natural families of squares of bordisms are built: mapping cylinders are
globular squares, squares are natural in corresponding classes, and squares between bordisms
which are canonically cylinders are canonical.

## Main results

* `Oriented.CobBicat.isTwoCell_of_hom`: a mapping cylinder is a globular square on its map.
* `Oriented.CobBicat.natural_of_related`: squares are natural in corresponding classes.
* `Oriented.CobBicat.isCanonical_cell`: a criterion for a square to be canonical.
-/

open scoped ContDiff
open CategoryTheory Bicategory
open Set Function
open scoped CategoryTheory.Prod

namespace Oriented

noncomputable section

open BordismB BordismB.TwoBordism

namespace CobBicat

variable {m : ℕ} {X X' Y Y' Z Z' : CobBicat m}


theorem isCellMap_diffeo {f : X ⟶ Y} {g : X ⟶ Y} (p : CollarDiffeo f g) :
    IsCellMap (Tight.refl X) (Tight.refl Y) (p : BordismB.carrier f → BordismB.carrier g) :=
  isCellMap_collarDiffeo (φ := Tight.refl X) (ψ := Tight.refl Y) (f := f) (g := g) p fun _ => rfl

/-- A 2-isomorphism given by a mapping cylinder is the globular square on its map. -/
theorem isTwoCell_of_hom {f g : X ⟶ Y} {e : f ≅ g} (p : CollarDiffeo f g)
    (h : e.hom = (mapCyl p).hom) :
    (companions m).IsTwoCell e (p : BordismB.carrier f → BordismB.carrier g) := by
  refine ⟨isCellMap_diffeo p, ?_⟩
  have h₁ : outUnit (Tight.refl Y) f = ρ_ f :=
    Iso.ext ((outUnit_hom _ _).trans (relOut_refl (ρ_ f).hom))
  have h₂ : inUnit (Tight.refl X) g = λ_ g := by
    refine Iso.ext ?_
    have hJ : companionCylinder (Tight.refl X) = Iso.refl (𝟙 X) :=
      (mapCyl_congr fun _ => rfl).trans (mapCyl_refl _)
    refine (inUnit_hom _ _).trans ?_
    exact (congrArg₂ (fun a b => a ≫ b) (congrArg (fun (t : 𝟙 X ≅ 𝟙 X) => t.hom ▷ g) hJ)
      (relIn_refl (λ_ g).hom)).trans
      ((congrArg (· ≫ (λ_ g).hom) (id_whiskerRight (𝟙 X) g)).trans (Category.id_comp _))
  have e' : (cell (Tight.refl X) (Tight.refl Y) (squareDiffeo (isCellMap_diffeo p))).hom =
      (ρ_ f).hom ≫ e.hom ≫ (λ_ g).inv := by
    refine (congrArg Iso.hom (cell_squareDiffeo (isCellMap_diffeo p) p fun _ => rfl)).trans ?_
    exact congrArg₂ (fun a b => a ≫ b) (congrArg Iso.hom h₁)
      (congrArg₂ (fun a b => a ≫ b) h.symm (congrArg Iso.inv h₂))
  exact ((congrArg (fun t => _ ≫ t) (id_whiskerRight (𝟙 X) g)).trans (Category.comp_id _)).trans
    (e'.symm.trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (whiskerLeft_id f (𝟙 Y)).symm)))

theorem mapGlue_glueL {φ : Tight X X'} {ψ : Tight Y Y'} {χ : Tight Z Z'} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    {p : BordismB.carrier f → BordismB.carrier f'} {q : BordismB.carrier g → BordismB.carrier g'}
    (hp : IsCellMap φ ψ p) (hq : IsCellMap ψ χ q) (w : BordismB.carrier f) :
    mapGlue p q (glueL f g w) = glueL f' g' (p w) :=
  ((glueSquare_apply hp hq _).symm.trans (glueSquare_glueL _ _ w)).trans
    (congrArg _ (squareDiffeo_apply hp w))

theorem mapGlue_glueR {φ : Tight X X'} {ψ : Tight Y Y'} {χ : Tight Z Z'} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    {p : BordismB.carrier f → BordismB.carrier f'} {q : BordismB.carrier g → BordismB.carrier g'}
    (hp : IsCellMap φ ψ p) (hq : IsCellMap ψ χ q) (w : BordismB.carrier g) :
    mapGlue p q (glueR f g w) = glueR f' g' (q w) :=
  ((glueSquare_apply hp hq _).symm.trans (glueSquare_glueR _ _ w)).trans
    (congrArg _ (squareDiffeo_apply hq w))

open scoped Manifold in
/-- The inverse of a diffeomorphism over two diffeomorphisms lies over their inverses. -/
theorem isCellMap_symm {f : X ⟶ Y} {g : X' ⟶ Y'} {φ : Tight X X'} {ψ : Tight Y Y'}
    {e : (BordismB.carrier f) ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ (BordismB.carrier g)}
    (h : BordismB.IsOver φ.1 ψ.1 e) : BordismB.IsOver φ.symm.1 ψ.symm.1 e.symm := by
  obtain ⟨hpres, ε, hε, hi, ho⟩ := h
  refine ⟨hpres.diffeomorph_symm, ε, hε, fun q hq => (e.symm_apply_eq).2 ?_, fun q hq =>
      (e.symm_apply_eq).2 ?_⟩
  · exact ((hi (q.1, φ.symm.1 q.2) hq).trans
      (congrArg (fun y => g.inCollar (q.1, y)) (φ.apply_symm_apply q.2))).symm
  · exact ((ho (q.1, ψ.symm.1 q.2) hq).trans
      (congrArg (fun y => g.outCollar (q.1, y)) (ψ.apply_symm_apply q.2))).symm

open scoped Manifold in
/-- The inverse of a correspondence of bordisms between bordisms lies over the inverses. -/
theorem isOver_symm {M N M' N' : ClosedOrientedManifold m} {S T : BordismB M N}
    {S' T' : BordismB M' N'}
    {φ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M'.carrier} {ψ : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier}
    {p : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S'.carrier}
    {q : T.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T'.carrier} {W : TwoBordism S T}
    {W' : TwoBordism S' T'}
    {e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier}
    (h : TwoBordism.IsOver φ ψ p q e) :
    TwoBordism.IsOver φ.symm ψ.symm p.symm q.symm e.symm := by
  obtain ⟨hpres, ε, hε, hs, ht, hi, ho⟩ := h
  refine ⟨hpres.of_inverse e.apply_symm_apply (e.mdifferentiable (by simp))
      (e.symm.mdifferentiable (by simp)), ε, hε, fun z hz => (e.symm_apply_eq).2 ?_, fun z hz =>
          (e.symm_apply_eq).2 ?_,
    fun z hz => (e.symm_apply_eq).2 ?_, fun z hz => (e.symm_apply_eq).2 ?_⟩
  · exact ((hs (z.1, p.symm z.2) hz).trans
      (congrArg (fun y => W'.sourceCollar (z.1, y)) (p.apply_symm_apply z.2))).symm
  · exact ((ht (z.1, q.symm z.2) hz).trans
      (congrArg (fun y => W'.targetCollar (z.1, y)) (q.apply_symm_apply z.2))).symm
  · refine ((hi (z.1, cylinderCongrDiffeomorph φ.symm z.2) hz).trans
      (congrArg (fun y => W'.inCollar (z.1, y)) ?_)).symm
    obtain ⟨⟨u, x⟩, e'⟩ := (cylinderDiffeomorph M').symm.surjective z.2
    rw [← e']
    exact congrArg (fun y => (cylinderDiffeomorph M').symm (u, y)) (φ.apply_symm_apply x)
  · refine ((ho (z.1, cylinderCongrDiffeomorph ψ.symm z.2) hz).trans
      (congrArg (fun y => W'.outCollar (z.1, y)) ?_)).symm
    obtain ⟨⟨u, x⟩, e'⟩ := (cylinderDiffeomorph N').symm.surjective z.2
    rw [← e']
    exact congrArg (fun y => (cylinderDiffeomorph N').symm (u, y)) (ψ.apply_symm_apply x)

open scoped Manifold in
/-- Squares are natural in classes which correspond over them. -/
theorem natural_of_related {φ : Tight X X'} {ψ : Tight Y Y'} {f f₂ : X ⟶ Y} {g g₂ : X' ⟶ Y'}
    {p : BordismB.carrier f ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ BordismB.carrier g}
    {q : BordismB.carrier f₂ ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ BordismB.carrier g₂}
    (hp : BordismB.IsOver φ.1 ψ.1 p) (hq : BordismB.IsOver φ.1 ψ.1 q) {η : f ⟶ f₂} {θ : g ⟶ g₂}
    (he : ∃ (W : TwoBordism f f₂) (W' : TwoBordism g g₂)
      (e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier),
      Class.mk W = η ∧ Class.mk W' = θ ∧ TwoBordism.IsOver φ.1 ψ.1 p q e) :
    CategoryStruct.comp (η ▷ companion ψ)
        (cell φ ψ (squareDiffeo (isCellMap_of_isOver hq))).hom =
      CategoryStruct.comp (cell φ ψ (squareDiffeo (isCellMap_of_isOver hp))).hom
        (companion φ ◁ θ) := by
  rw [cell_squareDiffeo (isCellMap_of_isOver hq) (squareOfIsOver hq) fun _ => rfl,
    cell_squareDiffeo (isCellMap_of_isOver hp) (squareOfIsOver hp) fun _ => rfl]
  exact cell_natural_mk hp hq he

open scoped Manifold in
/-- The reversed form of `natural_of_related`. -/
theorem natural_of_related_symm {φ : Tight X X'} {ψ : Tight Y Y'} {f f₂ : X ⟶ Y}
    {g g₂ : X' ⟶ Y'} {p : BordismB.carrier f ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ BordismB.carrier g}
    {q : BordismB.carrier f₂ ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ BordismB.carrier g₂}
    (hp : BordismB.IsOver φ.1 ψ.1 p) (hq : BordismB.IsOver φ.1 ψ.1 q) {η : f ⟶ f₂} {θ : g ⟶ g₂}
    (he : ∃ (W : TwoBordism f f₂) (W' : TwoBordism g g₂)
      (e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier),
      Class.mk W = η ∧ Class.mk W' = θ ∧ TwoBordism.IsOver φ.1 ψ.1 p q e) :
    CategoryStruct.comp (θ ▷ companion ψ.symm)
        (cell φ.symm ψ.symm (squareDiffeo (isCellMap_of_isOver (isCellMap_symm hq)))).hom =
      CategoryStruct.comp (cell φ.symm ψ.symm
        (squareDiffeo (isCellMap_of_isOver (isCellMap_symm hp)))).hom
        (companion φ.symm ◁ η) := by
  obtain ⟨W, W', e, h₁, h₂, h⟩ := he
  exact natural_of_related (isCellMap_symm hp) (isCellMap_symm hq)
    ⟨W', W, e.symm, h₂, h₁, isOver_symm h⟩

/-- A square between bordisms which are canonically cylinders is canonical, when its map is the
product of the segment with the diffeomorphism of the incoming ends. -/
theorem isCanonical_cell {f : X ⟶ Y} {g : X' ⟶ Y'} [mf : (companions m).Marked f]
    [mg : (companions m).Marked g]
    {φ : (companions m).Tight X X'} {ψ : (companions m).Tight Y Y'} {p : (companions m).Core f g}
        (hp : (companions m).IsOver φ ψ p)
    {c : (companions m).Core f ((companions m).companion mf.tight)}
        {c' : (companions m).Core g ((companions m).companion mg.tight)}
    (hc : (companions m).IsTwoCell mf.iso c) (hc' : (companions m).IsTwoCell mg.iso c')
    (h : (companions m).trans mf.tight ψ = (companions m).trans φ mg.tight)
    (hcore : (companions m).transCore p c' = cylinderCongrDiffeomorph φ.1 ∘ c) :
    (companions m).IsCanonical ((companions m).cell φ ψ p hp).hom := by
  refine ⟨⟨h, ?_⟩⟩
  have hq : IsCellMap (f := companion mf.tight) (g := companion mg.tight) φ ψ
      (cylinderCongrDiffeomorph φ.1) :=
    isCellMap_collarDiffeo (φ := φ) (ψ := ψ) (f := companion mf.tight) (g := companion mg.tight)
      (companionSquare h) fun _ => rfl
  have e := Companions.IsTwoCell.comm hc hc' hp hq hcore
  have e₂ : ((companions m).cell (f := (companions m).companion mf.tight)
      (g := (companions m).companion mg.tight) φ ψ
      (fun x => cylinderCongrDiffeomorph φ.1 x) hq).hom =
      ((companions m).compIso mf.tight ψ).hom ≫ eqToHom (congrArg (companions m).companion h) ≫
        ((companions m).compIso φ mg.tight).inv :=
    (congrArg Iso.hom (cell_squareDiffeo hq (companionSquare h) fun _ => rfl)).trans
      (cell_companion h)
  simp only [Companions.iso_comp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Companions.iso_companion, Iso.refl_hom, Bicategory.whiskerLeft_id, id_whiskerRight,
    Category.id_comp, Category.assoc]
  change _ ≫ (companions m).companion φ ◁ mg.iso.hom ≫ ((companions m).compIso φ mg.tight).hom =
    mf.iso.hom ▷ (companions m).companion ψ ≫ ((companions m).compIso mf.tight ψ).hom ≫ _
  rw [reassoc_of% e, e₂]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end CobBicat

end

end Oriented
