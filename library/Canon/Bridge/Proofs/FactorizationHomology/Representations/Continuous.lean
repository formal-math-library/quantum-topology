/-
Linear presheaves on finite-dimensional representations which respect quotients are representable.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Representations.Generators
import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.LinearNerve
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Representing linear presheaves on finite-dimensional representations

A linear presheaf of modules on a small category of all finite-dimensional representations, whose
sections equalized by a parallel pair descend to its coequalizer, is the presheaf of maps into the
colimit of its elements.
-/

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace FactorizationHomology.Bridge

open Canon

variable {k : Type u} [Field k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {U : CommAlgCat.{u} k} {w : G.obj U} (hw : AlgebraicRep.IsUniversalPoint U w)
  {ℬ : Type u} [SmallCategory ℬ] (j : ℬ ⥤ AlgebraicRep G) [j.Full] [j.Faithful]
  [∀ b, Module.Finite k (j.obj b).module]
  (hj : ∀ V : AlgebraicRep G, Module.Finite k V.module → ∃ b, Nonempty (j.obj b ≅ V))

/-- A presheaf of modules which is linear along a full functor and whose equalized sections
descend to coequalizers. -/
structure IsContinuousPresheaf (M : ℬᵒᵖ ⥤ ModuleCat.{u} k) : Prop where
  map_add : ∀ {b b' : ℬ} (f g h : b ⟶ b'), j.map h = j.map f + j.map g →
    M.map h.op = M.map f.op + M.map g.op
  map_smul : ∀ {b b' : ℬ} (c : k) (f h : b ⟶ b'), j.map h = c • j.map f →
    M.map h.op = c • M.map f.op
  lift : ∀ {b b' b'' : ℬ} (f g : b ⟶ b') (q : b' ⟶ b'')
    (w : j.map f ≫ j.map q = j.map g ≫ j.map q),
    Nonempty (IsColimit (Cofork.ofπ (j.map q) w)) →
    ∀ x : M.obj (op b'), (M.map f.op).hom x = (M.map g.op).hom x →
      ∃ y : M.obj (op b''), (M.map q.op).hom y = x

variable {j} {M : ℬᵒᵖ ⥤ ModuleCat.{u} k} (hM : IsContinuousPresheaf j M)

/-- The sections of a presheaf of modules, as sets. -/
abbrev sections (M : ℬᵒᵖ ⥤ ModuleCat.{u} k) : ℬᵒᵖ ⥤ Type u :=
  M ⋙ forget (ModuleCat.{u} k)

omit [j.Full] [j.Faithful] [∀ b, Module.Finite k (j.obj b).module] in
include hM in
theorem IsContinuousPresheaf.map_zero {b b' : ℬ} (h : b ⟶ b') (h0 : j.map h = 0) :
    M.map h.op = 0 := by
  have := hM.map_add h h h (by rw [h0, add_zero])
  simpa using this

include hj hM in
theorem isFiltered_elements : IsFiltered (sections M).Elementsᵒᵖ := by
  have : HasColimitsOfSize.{0, 0} (AlgebraicRep G) := hasColimitsOfSizeShrink.{0, 0, u, u} _
  have : HasBinaryBiproducts (AlgebraicRep G) := HasBinaryBiproducts.of_hasBinaryCoproducts
  refine @IsFiltered.mk _ _ ⟨?_, ?_⟩ ?_
  · rintro ⟨⟨⟨b⟩, (x : M.obj (op b))⟩⟩ ⟨⟨⟨b'⟩, (x' : M.obj (op b'))⟩⟩
    obtain ⟨c, ⟨e⟩⟩ := hj _ (finite_biprod (j.obj b) (j.obj b'))
    obtain ⟨i₁, hi₁⟩ := j.map_surjective (biprod.inl ≫ e.inv)
    obtain ⟨i₂, hi₂⟩ := j.map_surjective (biprod.inr ≫ e.inv)
    obtain ⟨p₁, hp₁⟩ := j.map_surjective (e.hom ≫ biprod.fst)
    obtain ⟨p₂, hp₂⟩ := j.map_surjective (e.hom ≫ biprod.snd)
    let z : M.obj (op c) := (M.map p₁.op).hom x + (M.map p₂.op).hom x'
    have comp : ∀ {b₁ b₂ b₃ : ℬ} (f : b₁ ⟶ b₂) (g : b₂ ⟶ b₃) (y : M.obj (op b₃)),
        (M.map f.op).hom ((M.map g.op).hom y) = (M.map (f ≫ g).op).hom y := fun f g y ↦ by
      rw [op_comp, M.map_comp]
      rfl
    have one : ∀ {b₁ : ℬ} (f : b₁ ⟶ b₁), j.map f = 𝟙 _ →
        ∀ y : M.obj (op b₁), (M.map f.op).hom y = y := fun {b₁} f hf y ↦ by
      rw [j.map_injective (hf.trans (j.map_id b₁).symm), op_id, M.map_id]
      rfl
    have zero : ∀ {b₁ b₂ : ℬ} (f : b₁ ⟶ b₂), j.map f = 0 →
        ∀ y : M.obj (op b₂), (M.map f.op).hom y = 0 := fun f hf y ↦ by
      rw [hM.map_zero f hf]
      rfl
    refine ⟨op ⟨op c, z⟩, Quiver.Hom.op ⟨i₁.op, ?_⟩, Quiver.Hom.op ⟨i₂.op, ?_⟩, trivial⟩
    · show (M.map i₁.op).hom z = x
      rw [map_add, comp, comp, one _ (by simp [hi₁, hp₁]), zero _ (by simp [hi₁, hp₂]), add_zero]
    · show (M.map i₂.op).hom z = x'
      rw [map_add, comp, comp, zero _ (by simp [hi₂, hp₁]), one _ (by simp [hi₂, hp₂]), zero_add]
  · rintro ⟨⟨⟨b⟩, (x : M.obj (op b))⟩⟩ ⟨⟨⟨b'⟩, (x' : M.obj (op b'))⟩⟩ f g
    let f' : b ⟶ b' := f.unop.val.unop
    let g' : b ⟶ b' := g.unop.val.unop
    have hf : (M.map f'.op).hom x' = x := f.unop.property
    have hg : (M.map g'.op).hom x' = x := g.unop.property
    have := finite_of_epi (coequalizer.π (j.map f') (j.map g'))
    obtain ⟨c, ⟨e⟩⟩ := hj (coequalizer (j.map f') (j.map g')) inferInstance
    obtain ⟨q, hq⟩ := j.map_surjective (coequalizer.π (j.map f') (j.map g') ≫ e.inv)
    have hfq : j.map f' ≫ j.map q = j.map g' ≫ j.map q := by
      rw [hq, coequalizer.condition_assoc]
    obtain ⟨z, hz⟩ := hM.lift f' g' q hfq
      ⟨IsColimit.ofIsoColimit (coequalizerIsCoequalizer (j.map f') (j.map g'))
        (Cofork.ext e.symm (by simp [hq]))⟩ x' (hf.trans hg.symm)
    refine ⟨op ⟨op c, z⟩, Quiver.Hom.op ⟨q.op, hz⟩, Quiver.Hom.unop_inj (Subtype.ext ?_)⟩
    refine Quiver.Hom.unop_inj (?_ : f' ≫ q = g' ≫ q)
    exact j.map_injective (by rw [j.map_comp, j.map_comp, hfq])
  · obtain ⟨c, -⟩ := hj (AlgebraicRep.trivial G (ModuleCat.of k PUnit.{u + 1}))
      (inferInstanceAs (Module.Finite k PUnit.{u + 1}))
    exact ⟨op ⟨op c, (0 : M.obj (op c))⟩⟩

include hw hj hM in
/-- A continuous linear presheaf is the presheaf of maps into a representation, which is generated
by the sections. -/
theorem exists_representing :
    ∃ (C : AlgebraicRep G) (γ : ∀ b, M.obj (op b) ≃ₗ[k] (j.obj b ⟶ C)),
      (∀ {b b' : ℬ} (g : b ⟶ b') (x : M.obj (op b')),
        γ b ((M.map g.op).hom x) = j.map g ≫ γ b' x) ∧
      (∀ (Z : AlgebraicRep G) (f f' : C ⟶ Z),
        (∀ (b : ℬ) (x : M.obj (op b)), γ b x ≫ f = γ b x ≫ f') → f = f') ∧
      ∀ (Z : AlgebraicRep G) (s : ∀ b, M.obj (op b) → (j.obj b ⟶ Z)),
        (∀ {b b' : ℬ} (g : b ⟶ b') (x : M.obj (op b')),
          s b ((M.map g.op).hom x) = j.map g ≫ s b' x) →
        ∃ f : C ⟶ Z, ∀ (b : ℬ) (x : M.obj (op b)), γ b x ≫ f = s b x := by
  have := isFiltered_elements hj hM
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have : IsCardinalFiltered (sections M).Elementsᵒᵖ Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff _).2 inferInstance
  let D : (sections M).Elementsᵒᵖ ⥤ AlgebraicRep G :=
    (CategoryOfElements.π (sections M)).leftOp ⋙ j
  let c := colimit.cocone D
  have hc : IsColimit c := colimit.isColimit D
  let ι (b : ℬ) (x : M.obj (op b)) : j.obj b ⟶ c.pt := c.ι.app (op ⟨op b, x⟩)
  have hι {b b' : ℬ} (g : b ⟶ b') (x : M.obj (op b')) :
      ι b ((M.map g.op).hom x) = j.map g ≫ ι b' x :=
    (c.w (Quiver.Hom.op (CategoryOfElements.homMk (F := sections M) ⟨op b', x⟩
      ⟨op b, (M.map g.op).hom x⟩ g.op rfl))).symm
  have hbij (b : ℬ) : Function.Bijective (ι b) := by
    have hp : IsCardinalPresentable (j.obj b) Cardinal.aleph0.{u} :=
      AlgebraicRep.isFinitelyPresentable_of_finite hw (j.obj b)
    refine ⟨fun x x' e ↦ ?_, fun χ ↦ ?_⟩
    · obtain ⟨i, u, v, huv⟩ := IsCardinalPresentable.exists_eq_of_isColimit Cardinal.aleph0.{u} hc
        (i₁ := op ⟨op b, x⟩) (i₂ := op ⟨op b, x'⟩) (𝟙 (j.obj b)) (𝟙 (j.obj b))
        ((congrArg (𝟙 (j.obj b) ≫ ·) e))
      have huv' : u.unop.val.unop = v.unop.val.unop :=
        j.map_injective ((Category.id_comp _).symm.trans (huv.trans (Category.id_comp _)))
      have hu : (M.map u.unop.val.unop.op).hom i.unop.snd = x := u.unop.property
      have hv : (M.map v.unop.val.unop.op).hom i.unop.snd = x' := v.unop.property
      rw [← hu, ← hv, huv']
    · obtain ⟨⟨⟨⟨b'⟩, (x : M.obj (op b'))⟩⟩, χ', hχ⟩ :=
        IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{u} hc χ
      obtain ⟨g, rfl⟩ := j.map_surjective χ'
      exact ⟨(M.map g.op).hom x, (hι g x).trans hχ⟩
  have hlin (b : ℬ) : IsLinearMap k (ι b) := by
    refine ⟨fun x x' ↦ ?_, fun r x ↦ ?_⟩
    · let o : (sections M).Elementsᵒᵖ := op ⟨op b, x⟩
      let o' : (sections M).Elementsᵒᵖ := op ⟨op b, x'⟩
      obtain ⟨⟨⟨⟨b'⟩, (z : M.obj (op b'))⟩⟩, u, v, -⟩ := IsFilteredOrEmpty.cocone_objs o o'
      let f : b ⟶ b' := u.unop.val.unop
      let g : b ⟶ b' := v.unop.val.unop
      have hf : (M.map f.op).hom z = x := u.unop.property
      have hg : (M.map g.op).hom z = x' := v.unop.property
      obtain ⟨h, hh⟩ := j.map_surjective (j.map f + j.map g)
      rw [← hf, ← hg, hι f z, hι g z, ← Preadditive.add_comp, ← hh, ← hι,
        hM.map_add f g h hh]
      rfl
    · obtain ⟨h, hh⟩ := j.map_surjective (r • j.map (𝟙 b))
      have e : (M.map h.op).hom x = r • x := by
        rw [hM.map_smul r (𝟙 b) h hh, op_id, M.map_id]
        rfl
      rw [← e, hι, hh, j.map_id, Linear.smul_comp, Category.id_comp]
  refine ⟨c.pt, fun b ↦ LinearEquiv.ofBijective (IsLinearMap.mk' _ (hlin b)) (hbij b),
    fun g x ↦ hι g x, fun Z f f' e ↦ hc.hom_ext fun o ↦ e o.unop.fst.unop o.unop.snd,
    fun Z s hs ↦ ⟨hc.desc ⟨Z, ⟨fun o ↦ s o.unop.fst.unop o.unop.snd, fun o o' u ↦ ?_⟩⟩,
      fun b x ↦ hc.fac _ (op ⟨op b, x⟩)⟩⟩
  refine Eq.trans ?_ (Category.comp_id _).symm
  refine (hs u.unop.val.unop o'.unop.snd).symm.trans ?_
  exact congrArg (s o.unop.fst.unop) u.unop.property

end FactorizationHomology.Bridge

end
