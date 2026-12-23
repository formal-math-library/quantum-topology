import Canon.AlgebraicGeometry.DModule.DirectImageAffine
import Mathlib.Algebra.Homology.Additive

noncomputable section

open CategoryTheory MulOpposite TensorProduct

universe u

namespace ModuleCat

variable {D E : Type u} [Ring D] [Ring E] (T : Type u) [AddCommGroup T] [Module E T]
  [Module Dᵐᵒᵖ T] [SMulCommClass E Dᵐᵒᵖ T]

/-- `Hom_E(T, M)` is a left `D`-module through the right `D`-action on `T`: `(d • h)(t) = h(t · d)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §8, unnumbered, proof of
Proposition 8.1 and following paragraph.
Catalogue: rt-con-exceptional-inverse-image-functor. -/
abbrev balancedHomModule (M : Type u) [AddCommGroup M] [Module E M] : Module D (T →ₗ[E] M) where
  smul d h :=
    { toFun := fun t => h (op d • t)
      map_add' := fun t t' => by rw [smul_add, map_add]
      map_smul' := fun e t => by rw [RingHom.id_apply, ← h.map_smul, smul_comm e (op d) t] }
  one_smul h := LinearMap.ext fun t => congrArg h (one_smul _ t)
  mul_smul d d' h := LinearMap.ext fun t => congrArg h (by rw [MulOpposite.op_mul, mul_smul])
  smul_zero _ := LinearMap.ext fun _ => rfl
  smul_add _ _ _ := LinearMap.ext fun _ => rfl
  add_smul d d' h := LinearMap.ext fun t => by
    change h (op (d + d') • t) = h (op d • t) + h (op d' • t)
    rw [MulOpposite.op_add, add_smul, map_add]
  zero_smul h := LinearMap.ext fun t => by
    change h (op (0 : D) • t) = 0
    rw [MulOpposite.op_zero, zero_smul, map_zero]
attribute [local instance] balancedHomModule

/-- The functor `M ↦ Hom_E(T, M)` from left `E`-modules to left `D`-modules, for an
`(E, D)`-bimodule `T`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §8, unnumbered, proof of
Proposition 8.1 and following paragraph.
Catalogue: rt-con-exceptional-inverse-image-functor. -/
def balancedHom : ModuleCat.{u} E ⥤ ModuleCat.{u} D where
  obj M := of D (T →ₗ[E] M)
  map {M N} g := ofHom (X := T →ₗ[E] M) (Y := T →ₗ[E] N)
    { toFun := fun h => g.hom ∘ₗ h
      map_add' := fun h h' => LinearMap.comp_add h h' g.hom
      map_smul' := fun _ _ => rfl }

/-- The tensor–hom unit `V → Hom_E(T, T ⊗_D V)`, `v ↦ (t ↦ t ⊗ v)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §8, unnumbered, before Lemma 8.4.
Catalogue: rt-con-unit-i-i-adjunction-v-v-i. -/
def balancedTensorHomUnit :
    𝟭 (ModuleCat.{u} D) ⟶ balancedTensor (D := D) (E := E) T ⋙ balancedHom T where
  app V := ofHom
    { toFun := fun v =>
        { toFun := fun t => (Submodule.Quotient.mk (t ⊗ₜ[ℤ] v) :
            T ⊗[ℤ] V ⧸ balancedRel (D := D) (E := E) T V)
          map_add' := fun t t' => by rw [add_tmul, Submodule.Quotient.mk_add]; exact rfl
          map_smul' := fun _ _ => rfl }
      map_add' := fun v v' => LinearMap.ext fun t => by
        change (Submodule.Quotient.mk (t ⊗ₜ[ℤ] (v + v')) :
          T ⊗[ℤ] V ⧸ balancedRel (D := D) (E := E) T V) = Submodule.Quotient.mk (t ⊗ₜ[ℤ] v) +
            Submodule.Quotient.mk (t ⊗ₜ[ℤ] v')
        rw [tmul_add, Submodule.Quotient.mk_add]
      map_smul' := fun d v => LinearMap.ext fun t =>
        ((Submodule.Quotient.eq (balancedRel (D := D) (E := E) T V)).2
          (Submodule.subset_span ⟨⟨d, t, v⟩, rfl⟩)).symm }
  naturality _ _ _ := rfl

/-- The tensor–hom counit `T ⊗_D Hom_E(T, W) → W`, `t ⊗ h ↦ h(t)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §8, unnumbered, before Lemma 8.7.
Catalogue: rt-con-counit-i-i-adjunction-w-i-w. -/
def balancedTensorHomCounit :
    balancedHom (D := D) T ⋙ balancedTensor (D := D) (E := E) T ⟶ 𝟭 (ModuleCat.{u} E) where
  app W := ofHom <| (balancedRel (D := D) (E := E) T (T →ₗ[E] W)).liftQ
    (AlgebraTensorModule.lift
      { toFun := fun t => AddMonoidHom.toIntLinearMap
          { toFun := fun h => h t, map_zero' := rfl, map_add' := fun _ _ => rfl }
        map_add' := fun t t' => LinearMap.ext fun h => h.map_add t t'
        map_smul' := fun e t => LinearMap.ext fun h => h.map_smul e t })
    (Submodule.span_le.2 <| by
      rintro _ ⟨⟨d, t, h⟩, rfl⟩
      exact LinearMap.mem_ker.2 (by rw [map_sub]; exact sub_self _))
  naturality _ _ _ := ModuleCat.hom_ext <|
    Submodule.linearMap_qext _ (AlgebraTensorModule.ext fun _ _ => rfl)

end ModuleCat

namespace Algebra

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  (f : B →ₐ[k] A)

/-- For a closed immersion `i : Y → X` (`f` surjective), the exact functor
`i_+ V = i_•(V ⊗_{D_Y} D_{Y→X})` on right `D_Y`-modules (`i_•` is global sections on affines).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, unnumbered, after Cor. 6.6.
Catalogue: rt-con-direct-image-functor-i-closed-immersion-overloading-earlier-. -/
abbrev closedImmersionDirectImage (_hf : Function.Surjective f) :
    ModuleCat.{u} (diffOp k A)ᵐᵒᵖ ⥤ ModuleCat.{u} (diffOp k B)ᵐᵒᵖ :=
  rightDirectImage f

/-- `i_+` on cochain complexes of right `D_Y`-modules, degreewise: `(i_+ V·)^p = i_+(V^p)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, unnumbered, after Cor. 6.6.
Catalogue: rt-con-direct-image-functor-i-closed-immersion-overloading-earlier-. -/
abbrev closedImmersionDirectImageComplex (hf : Function.Surjective f) :
    CochainComplex (ModuleCat.{u} (diffOp k A)ᵐᵒᵖ) ℤ ⥤
      CochainComplex (ModuleCat.{u} (diffOp k B)ᵐᵒᵖ) ℤ :=
  (closedImmersionDirectImage f hf).mapHomologicalComplex _

/-- The exceptional inverse image `i^! W = Hom_{D_X}(D_{Y→X}, W)` of a right `D_X`-module along a
closed immersion, a right `D_Y`-module by `(h · R)(P) = h(R ∘ P)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §8, unnumbered, proof of
Proposition 8.1 and following paragraph.
Catalogue: rt-con-exceptional-inverse-image-functor. -/
abbrev closedImmersionExceptionalInverseImage (_hf : Function.Surjective f) :
    ModuleCat.{u} (diffOp k B)ᵐᵒᵖ ⥤ ModuleCat.{u} (diffOp k A)ᵐᵒᵖ :=
  ModuleCat.balancedHom (diffOpAlong f)

/-- Bernstein's `i^+ F = Hom_{D_X}(D_{X←Y}, F)` for a closed immersion, on left modules, a left
`D_Y`-module by `(R · h)(P) = h(P · R)`; `i_+ H = D_{X←Y} ⊗_{D_Y} H` is `Algebra.directImage`. The
transfer bimodule is written with volume forms on `Y` and `X`, which give `sA` and `sB`; other forms
give an isomorphic functor.
See more: Bernstein, *Algebraic theory of D-modules*, §1.8, unnumbered.
Catalogue: rt-con-direct-inverse-image-closed-immersion-d-modules. -/
abbrev closedImmersionInverseImage (sA : SideChange k A) (sB : SideChange k B)
    (_hf : Function.Surjective f) : ModuleCat.{u} (diffOp k B) ⥤ ModuleCat.{u} (diffOp k A) :=
  ModuleCat.balancedHom (TransferLeft sA sB f)

variable (k B) in
/-- Multiplication by a function `b ∈ O_X = B`, a differential operator of order `0` on `X`: the
structure map `O_X → D_X`. The ideal `J = ker f` acts on `D_{Y→X}`, `i^! W` and `i^+ F` through it
(`W_0 = {w ∈ W : w · b = 0 for b ∈ J}`).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §8, unnumbered, proof of
Proposition 8.1 and following paragraph.
Catalogue: rt-con-exceptional-inverse-image-functor. -/
def orderZeroMulDiffOp : B →ₐ[k] diffOp k B :=
  (Algebra.lmul k B).codRestrict (diffOp k B) fun b => by
    change _ ∈ diffOpAlong (AlgHom.id k B)
    refine Submodule.mem_iSup_of_mem 1 <| (mem_diffOpOrderLT_succ _ _ _).2 fun c => ?_
    rw [diffOpOrderLT_zero, Submodule.mem_bot]; ext x
    simp only [diffOpCommutator, coe_lmul_eq_mul, AlgHom.coe_id, id_eq, LinearMap.sub_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, LinearMap.mul_apply_apply,
      mul_left_comm, sub_self, LinearMap.zero_apply]

/-- The section `1 ⊗ 1` of `D_{Y→X}`: `f` itself, of order `0`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §8, unnumbered, before Lemma 8.4.
Catalogue: rt-con-unit-i-i-adjunction-v-v-i. -/
private def diffOpAlongSelf : diffOpAlong f :=
  ⟨f.toLinearMap, Submodule.mem_iSup_of_mem 1 <| (mem_diffOpOrderLT_succ _ _ _).2 fun b => by
    rw [diffOpOrderLT_zero, Submodule.mem_bot]
    ext x
    simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_mul, sub_self,
      LinearMap.zero_apply]⟩

/-- The canonical map `D_Y → D_{Y→X}`, `T ↦ T(1 ⊗ 1) = T ∘ f`, of left `D_Y`-modules.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §8, unnumbered, before Lemma 8.4.
Catalogue: rt-con-unit-i-i-adjunction-v-v-i. -/
def diffOpToDiffOpAlong (_hf : Function.Surjective f) : diffOp k A →ₗ[diffOp k A] diffOpAlong f :=
  LinearMap.toSpanSingleton (diffOp k A) (diffOpAlong f) (diffOpAlongSelf f)

/-- The unit `α_V : V → i^!(i_+ V)`, `v ↦ (P ↦ v ⊗ P)`, of `i_+ ⊣ i^!` (`i^! = balancedHom`);
`α_V(v)(1 ⊗ 1) = v ⊗ (1 ⊗ 1)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §8, unnumbered, before Lemma 8.4.
Catalogue: rt-con-unit-i-i-adjunction-v-v-i. -/
def closedImmersionUnit (_hf : Function.Surjective f) :
    𝟭 (ModuleCat.{u} (diffOp k A)ᵐᵒᵖ) ⟶
      rightDirectImage f ⋙ ModuleCat.balancedHom (diffOpAlong f) :=
  ModuleCat.balancedTensorHomUnit (diffOpAlong f)

/-- The counit `β_W : i_+(i^! W) → W`, `h ⊗ P ↦ h(P)`, of `i_+ ⊣ i^!`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §8, unnumbered, before Lemma 8.7.
Catalogue: rt-con-counit-i-i-adjunction-w-i-w. -/
def closedImmersionCounit (_hf : Function.Surjective f) :
    ModuleCat.balancedHom (diffOpAlong f) ⋙ rightDirectImage f ⟶
      𝟭 (ModuleCat.{u} (diffOp k B)ᵐᵒᵖ) :=
  ModuleCat.balancedTensorHomCounit (diffOpAlong f)

end Algebra

namespace CategoryTheory.Adjunction

variable {C D E : Type*} [Category C] [Category D] [Category E] {F : C ⥤ D} {G : D ⥤ C}

/-- The functoriality map `H(Q) → H(G F Q)` of a cohomological functor `H` from the unit of
`F ⊣ G` (for `f^* ⊣ f_*`: `H^*(Y, Q_Y) → H^*(Y, f_* Q_X)`).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.4, unnumbered (prose, ⸢Functoriality⸣).
Catalogue: rt-con-functoriality-maps-homology-unit-counit-adjunction. -/
def unitCohomologyMap (adj : F ⊣ G) (H : C ⥤ E) (Q : C) : H.obj Q ⟶ H.obj (G.obj (F.obj Q)) :=
  H.map (adj.unit.app Q)

/-- The functoriality map `H(F G ω) → H(ω)` from the counit of `F ⊣ G` (for `f_! ⊣ f^!`:
`H^*(Y, f_! ω_X) → H^*(Y, ω_Y)`).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.4, unnumbered (prose, ⸢Functoriality⸣).
Catalogue: rt-con-functoriality-maps-homology-unit-counit-adjunction. -/
def counitCohomologyMap (adj : F ⊣ G) (H : D ⥤ E) (ω : D) : H.obj (F.obj (G.obj ω)) ⟶ H.obj ω :=
  H.map (adj.counit.app ω)

end CategoryTheory.Adjunction
