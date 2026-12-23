import Canon.AlgebraicTopology.KTheory.Equivariant
import Mathlib.GroupTheory.FreeAbelianGroup

open CategoryTheory Limits

noncomputable section

variable (G : Type) [Group G] [TopologicalSpace G]

abbrev RepresentationRing : Type 1 :=
  FreeAbelianGroup (ContinuousFDRep G) ⧸ AddSubgroup.closure {a | ∃ V V₁ V₂ : ContinuousFDRep G,
    Nonempty (V ≅ V₁ ⊞ V₂) ∧ a = .of V - .of V₁ - .of V₂}

namespace RepresentationRing

open MonoidalCategory

variable {G}

def mulLeft (V : ContinuousFDRep G) : RepresentationRing G →+ RepresentationRing G :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun W => QuotientAddGroup.mk (.of (V ⊗ W))) <| by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨W, W₁, W₂, ⟨e⟩, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub, FreeAbelianGroup.lift_apply_of,
      FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, ← QuotientAddGroup.mk_sub,
      ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
    have := preservesBinaryBiproducts_of_preservesBiproducts (tensorLeft V)
    exact AddSubgroup.subset_closure
      ⟨_, _, _, ⟨whiskerLeftIso V e ≪≫ (tensorLeft V).mapBiprod W₁ W₂⟩, rfl⟩

def mul : RepresentationRing G →+ RepresentationRing G →+ RepresentationRing G :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift mulLeft) <| by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨V, V₁, V₂, ⟨e⟩, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub, FreeAbelianGroup.lift_apply_of,
      FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of]
    refine QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ fun W => ?_)
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.sub_apply,
      QuotientAddGroup.coe_mk', mulLeft, QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of,
      AddMonoidHom.zero_apply]
    rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
    have := preservesBinaryBiproducts_of_preservesBiproducts (tensorRight W)
    exact AddSubgroup.subset_closure
      ⟨_, _, _, ⟨whiskerRightIso e W ≪≫ (tensorRight W).mapBiprod V₁ V₂⟩, rfl⟩

instance : CommRing (RepresentationRing G) :=
  have hmk : ∀ V W : ContinuousFDRep G,
      mul (QuotientAddGroup.mk (FreeAbelianGroup.of V) : RepresentationRing G)
        (QuotientAddGroup.mk (.of W)) = QuotientAddGroup.mk (.of (V ⊗ W)) := fun V W => by
    simp only [mul, mulLeft, QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of]
  have hrel : ∀ V V₁ V₂ : ContinuousFDRep G, Nonempty (V ≅ V₁ ⊞ V₂) →
      (QuotientAddGroup.mk (FreeAbelianGroup.of V) : RepresentationRing G) =
        QuotientAddGroup.mk (.of V₁) + QuotientAddGroup.mk (.of V₂) := by
    rintro V V₁ V₂ ⟨e⟩
    have h : (QuotientAddGroup.mk (FreeAbelianGroup.of V - .of V₁ - .of V₂) :
        RepresentationRing G) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨V, V₁, V₂, ⟨e⟩, rfl⟩)
    rwa [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at h
  have hiso : ∀ V W : ContinuousFDRep G, Nonempty (V ≅ W) →
      (QuotientAddGroup.mk (FreeAbelianGroup.of V) : RepresentationRing G) =
        QuotientAddGroup.mk (.of W) := by
    rintro V W ⟨e⟩
    have h₁ := hrel (V ⊞ V) W V ⟨biprod.mapIso e (Iso.refl V)⟩
    have h₂ := hrel (V ⊞ V) V V ⟨Iso.refl _⟩
    exact add_right_cancel (h₂.symm.trans h₁)
  have hext : ∀ f g : RepresentationRing G →+ RepresentationRing G,
      (∀ V : ContinuousFDRep G, f (QuotientAddGroup.mk (.of V)) = g (QuotientAddGroup.mk (.of V))) →
        f = g := fun f g h =>
    QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h)
  have hassoc : ∀ a b c : RepresentationRing G, mul (mul a b) c = mul a (mul b c) := by
    have h₁ : ∀ (U V : ContinuousFDRep G) (c : RepresentationRing G),
        mul (mul (QuotientAddGroup.mk (.of U)) (QuotientAddGroup.mk (.of V))) c =
          mul (QuotientAddGroup.mk (.of U)) (mul (QuotientAddGroup.mk (.of V)) c) := fun U V =>
      DFunLike.congr_fun (hext (mul (mul (QuotientAddGroup.mk (.of U))
        (QuotientAddGroup.mk (.of V)))) ((mul (QuotientAddGroup.mk (.of U))).comp
          (mul (QuotientAddGroup.mk (.of V)))) fun W => by
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, hmk]
        exact hiso _ _ ⟨α_ U V W⟩)
    have h₂ : ∀ (U : ContinuousFDRep G) (b c : RepresentationRing G),
        mul (mul (QuotientAddGroup.mk (.of U)) b) c =
          mul (QuotientAddGroup.mk (.of U)) (mul b c) := fun U b c =>
      DFunLike.congr_fun (hext ((mul.flip c).comp (mul (QuotientAddGroup.mk (.of U))))
        ((mul (QuotientAddGroup.mk (.of U))).comp (mul.flip c)) fun V => h₁ U V c) b
    exact fun a b c => DFunLike.congr_fun (hext ((mul.flip c).comp (mul.flip b))
      (mul.flip (mul b c)) fun U => h₂ U b c) a
  have hcomm : ∀ a b : RepresentationRing G, mul a b = mul b a := by
    have h₁ : ∀ (U : ContinuousFDRep G) (b : RepresentationRing G),
        mul (QuotientAddGroup.mk (.of U)) b = mul b (QuotientAddGroup.mk (.of U)) := fun U =>
      DFunLike.congr_fun (hext (mul (QuotientAddGroup.mk (.of U)))
        (mul.flip (QuotientAddGroup.mk (.of U))) fun V => by
          simp only [AddMonoidHom.flip_apply, hmk]
          exact hiso _ _ ⟨β_ U V⟩)
    exact fun a b => DFunLike.congr_fun (hext (mul.flip b) (mul b) fun U => h₁ U b) a
  have hone : ∀ a : RepresentationRing G,
      mul (QuotientAddGroup.mk (.of (𝟙_ (ContinuousFDRep G)))) a = a := fun a =>
    DFunLike.congr_fun (hext (mul (QuotientAddGroup.mk (.of (𝟙_ (ContinuousFDRep G)))))
      (AddMonoidHom.id _) fun V => by
        simp only [hmk, AddMonoidHom.id_apply]
        exact hiso _ _ ⟨λ_ V⟩) a
  { (inferInstance : AddCommGroup (RepresentationRing G)) with
    mul a b := mul a b
    one := QuotientAddGroup.mk (.of (𝟙_ (ContinuousFDRep G)))
    left_distrib a b c := map_add (mul a) b c
    right_distrib a b c := by
      show mul (a + b) c = mul a c + mul b c
      rw [map_add, AddMonoidHom.add_apply]
    zero_mul a := by
      show mul 0 a = 0
      rw [map_zero, AddMonoidHom.zero_apply]
    mul_zero a := map_zero (mul a)
    mul_assoc := hassoc
    one_mul := hone
    mul_one a := (hcomm a _).trans (hone a)
    mul_comm := hcomm }

end RepresentationRing

def InducedSpace (K : Subgroup G) (Z : Type) [MulAction K Z] : Type :=
  Quot fun p q : G × Z => ∃ k : K, q = (p.1 * (k : G)⁻¹, k • p.2)

namespace InducedSpace

variable {G} (K : Subgroup G) (Z : Type) [TopologicalSpace Z] [MulAction K Z]

instance : TopologicalSpace (InducedSpace G K Z) := inferInstanceAs (TopologicalSpace (Quot _))

instance : MulAction G (InducedSpace G K Z) where
  smul g := Quot.map (fun p => (g * p.1, p.2)) fun a b ⟨k, hk⟩ =>
    ⟨k, by subst hk; exact Prod.ext (mul_assoc _ _ _).symm rfl⟩
  one_smul := Quot.ind fun p => congrArg (Quot.mk _) (Prod.ext (one_mul p.1) rfl)
  mul_smul g g' := Quot.ind fun p => congrArg (Quot.mk _) (Prod.ext (mul_assoc g g' p.1) rfl)

instance [ContinuousMul G] [LocallyCompactSpace G] : ContinuousSMul G (InducedSpace G K Z) where
  continuous_smul := isQuotientMap_quot_mk.continuous_lift_prod_right <| continuous_quot_mk.comp <|
    (continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)

def incl (z : Z) : InducedSpace G K Z := Quot.mk _ (1, z)

end InducedSpace

/-- A based `G`-space: a topological space with a continuous action of `G` and a basepoint that `G`
fixes. -/
structure BasedGSpace where
  /-- The underlying space. -/
  carrier : Type
  [topology : TopologicalSpace carrier]
  [mulAction : MulAction G carrier]
  [continuousSMul : ContinuousSMul G carrier]
  /-- The basepoint. -/
  base : carrier
  smul_base : ∀ g : G, g • base = base

attribute [instance] BasedGSpace.topology BasedGSpace.mulAction

instance (X : BasedGSpace G) : ContinuousSMul G X.carrier := X.continuousSMul
