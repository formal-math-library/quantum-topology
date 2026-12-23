import Canon.Lemmas.BordismPresentation.StringNet.Normal.Invariant
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realisation
import Canon.Lemmas.BordismPresentation.StringNet.Planar.Space
import Canon.Lemmas.BordismPresentation.StringNet.Planar.SphereCells
import Canon.Lemmas.StringNet.ListMap
import Canon.Lemmas.TensorCat.CStar.Decomposition
import Canon.TensorCat.SphericalFusion
import Mathlib.LinearAlgebra.Trace

/-!
# Filling a puncture in is not injective in general

On the sphere without its two poles the string nets are the normal forms on the graph dual to the
meridian, a loop round the equator: a colour and a morphism that closes the loop with an
endomorphism.  The trace of that endomorphism on the morphisms out of a given object respects
the relations, so two objects without morphisms between them give two independent string nets,
while without the southern point alone the string nets are the field.

## Main results

* `BordismPresentation.StringNets.not_injective_inclusion_pole`: filling the northern point in.
* `BordismPresentation.StringNets.not_injective_inclusion_poles`: filling both poles in.
* `BordismPresentation.StringNets.not_injective_inclusion_pole_of_ne`: in a fusion category with
  two simple classes.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous TensorCat
open Set hiding inclusion
open _root_.BordismPresentation.StringNet Octahedron

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The orientation of the meridian: the dart that runs south is positive. -/
def meridianOrientation : _root_.StringNet.Orientation meridianMap :=
  ⟨![true, false], by decide⟩

section Trace

variable [RightRigidCategory C]

variable (k) in
/-- A morphism from the unit to `X ⊗ Yᘁ` closed to a morphism from `Y` to `X`. -/
def loopHom (X Y : C) : (𝟙_ C ⟶ X ⊗ ((Yᘁ : C) ⊗ 𝟙_ C)) →ₗ[k] (Y ⟶ X) where
  toFun ψ := (λ_ Y).inv ≫ ψ ▷ Y ≫ (α_ _ _ _).hom ≫
    X ◁ ((ρ_ (Yᘁ : C)).hom ▷ Y ≫ ε_ Y (Yᘁ : C)) ≫ (ρ_ X).hom
  map_add' ψ ψ' := by
    simp [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c ψ := by
    simp [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The coevaluation closes to the identity. -/
theorem loopHom_coevaluation [MonoidalPreadditive C] [MonoidalLinear k C] (X : C) :
    loopHom k X X (η_ X (Xᘁ : C) ≫ X ◁ (ρ_ (Xᘁ : C)).inv) = 𝟙 X := by
  show (λ_ X).inv ≫ (η_ X (Xᘁ : C) ≫ X ◁ (ρ_ (Xᘁ : C)).inv) ▷ X ≫ (α_ _ _ _).hom ≫
    X ◁ ((ρ_ (Xᘁ : C)).hom ▷ X ≫ ε_ X (Xᘁ : C)) ≫ (ρ_ X).hom = 𝟙 X
  calc _ = (λ_ X).inv ≫ (η_ X (Xᘁ : C) ▷ X ≫ (α_ X (Xᘁ : C) X).hom ≫ X ◁ ε_ X (Xᘁ : C)) ≫
        (ρ_ X).hom := by monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation]; simp

/-- A morphism absorbed at the far end follows. -/
theorem loopHom_target {X Y : C} (g : X ⟶ Y) (ψ : 𝟙_ C ⟶ X ⊗ ((Yᘁ : C) ⊗ 𝟙_ C)) :
    loopHom k Y Y (ψ ≫ g ▷ ((Yᘁ : C) ⊗ 𝟙_ C)) = loopHom k X Y ψ ≫ g := by
  show (λ_ Y).inv ≫ (ψ ≫ g ▷ ((Yᘁ : C) ⊗ 𝟙_ C)) ▷ Y ≫ (α_ _ _ _).hom ≫
    Y ◁ ((ρ_ (Yᘁ : C)).hom ▷ Y ≫ ε_ Y (Yᘁ : C)) ≫ (ρ_ Y).hom =
    ((λ_ Y).inv ≫ ψ ▷ Y ≫ (α_ _ _ _).hom ≫
      X ◁ ((ρ_ (Yᘁ : C)).hom ▷ Y ≫ ε_ Y (Yᘁ : C)) ≫ (ρ_ X).hom) ≫ g
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality]

/-- A morphism absorbed at the near end comes first. -/
theorem loopHom_source {X Y : C} (g : X ⟶ Y) (ψ : 𝟙_ C ⟶ X ⊗ ((Yᘁ : C) ⊗ 𝟙_ C)) :
    loopHom k X X (ψ ≫ X ◁ ((gᘁ) ▷ 𝟙_ C)) = g ≫ loopHom k X Y ψ := by
  show (λ_ X).inv ≫ (ψ ≫ X ◁ ((gᘁ) ▷ 𝟙_ C)) ▷ X ≫ (α_ _ _ _).hom ≫
    X ◁ ((ρ_ (Xᘁ : C)).hom ▷ X ≫ ε_ X (Xᘁ : C)) ≫ (ρ_ X).hom =
    g ≫ (λ_ Y).inv ≫ ψ ▷ Y ≫ (α_ _ _ _).hom ≫
      X ◁ ((ρ_ (Yᘁ : C)).hom ▷ Y ≫ ε_ Y (Yᘁ : C)) ≫ (ρ_ X).hom
  calc _ = (λ_ X).inv ≫ ψ ▷ X ≫ (α_ _ _ _).hom ≫
        X ◁ ((ρ_ (Yᘁ : C)).hom ▷ X ≫ (gᘁ) ▷ X ≫ ε_ X (Xᘁ : C)) ≫ (ρ_ X).hom := by monoidal
    _ = (λ_ X).inv ≫ (ψ ▷ X ≫ (X ⊗ ((Yᘁ : C) ⊗ 𝟙_ C)) ◁ g) ≫ (α_ _ _ _).hom ≫
        X ◁ ((ρ_ (Yᘁ : C)).hom ▷ Y ≫ ε_ Y (Yᘁ : C)) ≫ (ρ_ X).hom := by
      rw [rightAdjointMate_comp_evaluation]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

/-- Postcomposition with an endomorphism on the morphisms out of an object, traced. -/
noncomputable def homTrace (k : Type w) [Field k] [Linear k C] (a X : C) : (X ⟶ X) →ₗ[k] k where
  toFun f := LinearMap.trace k (a ⟶ X) (Linear.rightComp k a f)
  map_add' f f' := by
    rw [← map_add]
    congr 1
    ext
    simp
  map_smul' c f := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext
    simp

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] in
/-- The trace is cyclic. -/
theorem homTrace_comm (hfin : ∀ Z Z' : C, Module.Finite k (Z ⟶ Z')) {a X Y : C} (g : X ⟶ Y)
    (h : Y ⟶ X) : homTrace k a X (g ≫ h) = homTrace k a Y (h ≫ g) := by
  have := hfin a X
  have := hfin a Y
  show LinearMap.trace k _ (Linear.rightComp k a (g ≫ h)) =
    LinearMap.trace k _ (Linear.rightComp k a (h ≫ g))
  rw [show Linear.rightComp k a (g ≫ h) = Linear.rightComp k a h ∘ₗ Linear.rightComp k a g from
      LinearMap.ext fun x => (Category.assoc x g h).symm,
    show Linear.rightComp k a (h ≫ g) = Linear.rightComp k a g ∘ₗ Linear.rightComp k a h from
      LinearMap.ext fun x => (Category.assoc x h g).symm]
  exact LinearMap.trace_comp_comm' _ _

omit [Preadditive C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] in
/-- Casts along equal lists commute with morphisms on the letters. -/
theorem listMap_eqToHom {L : Type*} {o o' : L → C} (g : ∀ x, o x ⟶ o' x) {l l' : List L}
    (h : l = l') :
    listMap g l ≫ eqToHom (congrArg (listObj o') h) =
      eqToHom (congrArg (listObj o) h) ≫ listMap g l' := by
  subst h
  simp

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The word round the loop. -/
theorem boundaryWord_meridian (X : Fin 1 → C) (f : Fin 1) :
    _root_.StringNet.boundaryWord meridianMap meridianOrientation meridianBase.1 X f =
      X 0 ⊗ (((X 0)ᘁ : C) ⊗ 𝟙_ C) :=
  congrArg (listObj _) walk_meridianBase

/-- The trace of the endomorphism of a coloured loop, on the morphisms out of an object. -/
noncomputable def loopTrace (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C] (a : C)
    (X : Fin 1 → C) :
    (𝟙_ C ⟶ _root_.StringNet.boundaryWord meridianMap meridianOrientation meridianBase.1 X 0)
      →ₗ[k] k :=
  homTrace k a (X 0) ∘ₗ loopHom k (X 0) (X 0) ∘ₗ
    Linear.rightComp k (𝟙_ C) (eqToHom (boundaryWord_meridian X 0))

/-- The coloured loop. -/
noncomputable def loopNet (b : C) [PivotalCategoryB C] :
    _root_.StringNet.space k C meridianMap meridianOrientation meridianBase.1 :=
  _root_.StringNet.mk k meridianMap meridianOrientation meridianBase.1 (fun _ => b) fun f =>
    (η_ b (bᘁ : C) ≫ b ◁ (ρ_ (bᘁ : C)).inv) ≫ eqToHom (boundaryWord_meridian (fun _ => b) f).symm

variable [PivotalCategoryB C]

/-- **The trace of the loop respects the relations.** -/
theorem exists_loopInvariant (hfin : ∀ Z Z' : C, Module.Finite k (Z ⟶ Z')) (a : C) :
    ∃ τ : _root_.StringNet.space k C meridianMap meridianOrientation meridianBase.1 →ₗ[k] k,
      ∀ X ψ, τ (_root_.StringNet.mk k meridianMap meridianOrientation meridianBase.1 X ψ) =
        loopTrace k a X (ψ 0) := by
  let T : _root_.StringNet.Graph C meridianMap meridianOrientation meridianBase.1 → k :=
    fun G => loopTrace k a G.1 (G.2 0)
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination k T) (sup_le ?_ ?_), fun X ψ => ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro x ⟨X, f, n, c, ψ, -, hsum, rfl⟩
    obtain rfl := Subsingleton.elim f 0
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum]
    simp only [map_smul, Finsupp.linearCombination_single, one_smul, T]
    simp only [← map_smul]
    refine (map_sum (loopTrace k a X) (fun i => c i • ψ i 0) _).symm.trans ?_
    erw [hsum]
    exact map_zero _
  · refine Submodule.span_le.2 ?_
    rintro x ⟨X, Y, g, ψ, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, sub_eq_zero]
    set φ : 𝟙_ C ⟶ X 0 ⊗ (((Y 0)ᘁ : C) ⊗ 𝟙_ C) :=
      ψ 0 ≫ eqToHom (congrArg (listObj _) walk_meridianBase) with hφ
    have hs : (ψ 0 ≫ listMap (fun d => _root_.StringNet.toSource (meridianOrientation.1 d)
        (g (meridianMap.edge d))) _) ≫ eqToHom (boundaryWord_meridian X 0) =
        φ ≫ X 0 ◁ (((g 0)ᘁ) ▷ 𝟙_ C) := by
      rw [Category.assoc, hφ, Category.assoc]
      refine congrArg (ψ 0 ≫ ·) ((listMap_eqToHom _ walk_meridianBase).trans ?_)
      refine congrArg (eqToHom _ ≫ ·) ?_
      show 𝟙 (X 0) ⊗ₘ (((g 0)ᘁ) ⊗ₘ 𝟙 (𝟙_ C)) = _
      rw [id_tensorHom, tensorHom_id]
    have ht : (ψ 0 ≫ listMap (fun d => _root_.StringNet.toTarget (meridianOrientation.1 d)
        (g (meridianMap.edge d))) _) ≫ eqToHom (boundaryWord_meridian Y 0) =
        φ ≫ g 0 ▷ (((Y 0)ᘁ : C) ⊗ 𝟙_ C) := by
      rw [Category.assoc, hφ, Category.assoc]
      refine congrArg (ψ 0 ≫ ·) ((listMap_eqToHom _ walk_meridianBase).trans ?_)
      refine congrArg (eqToHom _ ≫ ·) ?_
      show g 0 ⊗ₘ (𝟙 ((Y 0)ᘁ : C) ⊗ₘ 𝟙 (𝟙_ C)) = _
      rw [id_tensorHom_id, tensorHom_id]
    refine (congrArg (fun z => homTrace k a (X 0) (loopHom k (X 0) (X 0) z)) hs).trans
      (Eq.trans ?_ (congrArg (fun z => homTrace k a (Y 0) (loopHom k (Y 0) (Y 0) z)) ht).symm)
    rw [loopHom_source, loopHom_target]
    exact homTrace_comm hfin _ _
  · show Finsupp.linearCombination k T (Finsupp.single ⟨X, ψ⟩ 1) = _
    rw [Finsupp.linearCombination_single, one_smul]

/-- The trace of a coloured loop counts the morphisms into its colour. -/
theorem loopInvariant_loopNet (hfin : ∀ Z Z' : C, Module.Finite k (Z ⟶ Z')) {a b : C}
    {τ : _root_.StringNet.space k C meridianMap meridianOrientation meridianBase.1 →ₗ[k] k}
    (hτ : ∀ X ψ, τ (_root_.StringNet.mk k meridianMap meridianOrientation meridianBase.1 X ψ) =
      loopTrace k a X (ψ 0)) :
    τ (loopNet (k := k) b) = Module.finrank k (a ⟶ b) := by
  have := hfin a b
  rw [loopNet, hτ]
  show homTrace k a b (loopHom k b b (((η_ b (bᘁ : C) ≫ b ◁ (ρ_ (bᘁ : C)).inv) ≫
    eqToHom _) ≫ eqToHom _)) = _
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, loopHom_coevaluation]
  show LinearMap.trace k (a ⟶ b) (Linear.rightComp k a (𝟙 b)) = _
  rw [show Linear.rightComp k a (𝟙 b) = LinearMap.id from LinearMap.ext fun x => Category.comp_id x,
    LinearMap.trace_id]

end Trace

variable [RigidCategory C] [PivotalCategoryB C] [CharZero k]

/-- **Filling one of two punctures of the sphere in is not injective** when two objects that are
not zero have no morphisms between them. -/
theorem not_injective_inclusion_pole (hk : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hfin : ∀ Z Z' : C, Module.Finite k (Z ⟶ Z')) {a b : C} [Nontrivial (a ⟶ a)]
    [Nontrivial (b ⟶ b)] [Subsingleton (a ⟶ b)] [Subsingleton (b ⟶ a)] :
    ¬ Function.Injective (inclusion k (C := C) orientation (U := {north, south}ᶜ)
      (compl_subset_compl.2 (singleton_subset_iff.2 (Or.inr rfl) :
        ({south} : Set Octahedron) ⊆ {north, south}))) := by
  suffices H : ∀ (P : Set Octahedron) (hP : ({south} : Set Octahedron) ⊆ P),
      P = range meridianCells.point →
      ¬ Function.Injective (inclusion k (C := C) orientation (compl_subset_compl.2 hP)) from
    H _ (singleton_subset_iff.2 (Or.inr rfl)) range_meridianCells_point.symm
  rintro P hP rfl hinj
  have hC : IsUnitCentral C := isUnitCentral_of_surjective k hk.surjective
  obtain ⟨χ, hχ⟩ := exists_invariant (k := k) hC meridianCells meridianOrientation
  obtain ⟨Φ, -⟩ := exists_isRealisation_equiv hC χ hχ
  obtain ⟨τa, hτa⟩ := exists_loopInvariant hfin a
  obtain ⟨τb, hτb⟩ := exists_loopInvariant hfin b
  obtain ⟨e, -, -⟩ := exists_netSpace_equiv (k := k) (C := C) (σ := orientation) hk
    exists_disc_compl_south
  have := hfin a a
  have := hfin b b
  have hz : ∀ {Z Z' : C} [Subsingleton (Z ⟶ Z')], (Module.finrank k (Z ⟶ Z') : k) = 0 :=
    fun {Z Z'} _ => by simp [Module.finrank_zero_of_subsingleton]
  have hne : ∀ {Z : C} [Nontrivial (Z ⟶ Z)] [Module.Finite k (Z ⟶ Z)],
      (Module.finrank k (Z ⟶ Z) : k) ≠ 0 :=
    fun {Z} _ _ => Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  set F := e.toLinearMap ∘ₗ inclusion k (C := C) orientation (compl_subset_compl.2 hP) ∘ₗ
    Φ.toLinearMap with hF
  have hFinj : Function.Injective F := e.injective.comp (hinj.comp Φ.injective)
  have key := hFinj (a₁ := F (loopNet b) • loopNet a) (a₂ := F (loopNet a) • loopNet b)
    (by simp only [map_smul, smul_eq_mul]; ring)
  have hb := congrArg τb key
  simp only [map_smul, smul_eq_mul, loopInvariant_loopNet hfin hτb, hz, mul_zero] at hb
  have hFa : F (loopNet a) = 0 := (mul_eq_zero.1 hb.symm).resolve_right hne
  have ha := congrArg τa (hFinj (hFa.trans (map_zero F).symm))
  rw [loopInvariant_loopNet hfin hτa, map_zero] at ha
  exact hne ha

/-- **Filling two punctures of the sphere in is not injective** under the same hypotheses. -/
theorem not_injective_inclusion_poles (hk : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hfin : ∀ Z Z' : C, Module.Finite k (Z ⟶ Z')) {a b : C} [Nontrivial (a ⟶ a)]
    [Nontrivial (b ⟶ b)] [Subsingleton (a ⟶ b)] [Subsingleton (b ⟶ a)] :
    ¬ Function.Injective (inclusion k (C := C) orientation (U := {north, south}ᶜ)
      (subset_univ _)) := by
  intro hinj
  refine not_injective_inclusion_pole hk hfin (a := a) (b := b) fun x y h => hinj ?_
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨d, rfl⟩ := Submodule.mkQ_surjective _ y
  have hc : inclusion k (C := C) orientation (U := ({north, south}ᶜ : Set Octahedron))
      (subset_univ _) = inclusion k orientation (subset_univ ({south}ᶜ : Set Octahedron)) ∘ₗ
        inclusion k orientation (compl_subset_compl.2 (singleton_subset_iff.2 (Or.inr rfl) :
          ({south} : Set Octahedron) ⊆ {north, south})) := by
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun G => LinearMap.ext_ring ?_)
    change inclusion k orientation _ (netClass k orientation (Finsupp.single G 1)) =
      inclusion k orientation _ (inclusion k orientation _
          (netClass k orientation (Finsupp.single G 1)))
    rw [inclusion_netClass, inclusion_netClass, inclusion_netClass]
    exact congrArg (fun L => netClass k orientation (Finsupp.single L 1))
      (colouredGraph_ext rfl)
  simp only [hc, LinearMap.comp_apply]
  rw [h]

/-- **Filling a puncture in is not injective in general**: not for a fusion category in
characteristic zero with two classes of simple objects. -/
theorem not_injective_inclusion_pole_of_ne [IsFusion k C] {i j : SimpleClass C} (hij : i ≠ j) :
    ¬ Function.Injective (inclusion k (C := C) orientation (U := {north, south}ᶜ)
      (compl_subset_compl.2 (singleton_subset_iff.2 (Or.inr rfl) :
        ({south} : Set Octahedron) ⊆ {north, south}))) := by
  have : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  have h0 : ∀ {i j : SimpleClass C}, i ≠ j → Subsingleton (i.out ⟶ j.out) := fun {i j} h => by
    refine subsingleton_of_forall_eq 0 fun f => by_contra fun hf => ?_
    have := SimpleClass.simple_out i
    have := SimpleClass.simple_out j
    have := isIso_of_hom_simple hf
    exact h (SimpleClass.eq_of_nonempty_out_iso ⟨asIso f⟩)
  have h1 : ∀ i : SimpleClass C, Nontrivial (i.out ⟶ i.out) := fun i =>
    have := SimpleClass.simple_out i
    ⟨𝟙 i.out, 0, id_nonzero i.out⟩
  have := h0 hij
  have := h0 hij.symm
  have := h1 i
  have := h1 j
  exact not_injective_inclusion_pole (a := i.out) (b := j.out) IsFusion.unit_end
    IsLocallyFinite.finite_hom

end BordismPresentation.StringNets
