import Canon.CategoryTheory.Presentable.DGCategory.ModuleCategory.Induction
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic

universe w v v' u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

/-- The discrete monoidal category of `ℤ`, written multiplicatively. -/
abbrev DZ : Type := Discrete (Multiplicative ℤ)

/-- Inversion `x ↦ x⁻¹` (negation of `ℤ`) as a monoidal automorphism of `DZ`. -/
abbrev invAut : DZ ≌ DZ := Discrete.equivalence (MulEquiv.inv (Multiplicative ℤ)).toEquiv

/-- The monoidal structure of `invAut`, that of `Discrete.monoidalFunctor`. -/
instance : invAut.functor.Monoidal :=
  inferInstanceAs
    (Discrete.monoidalFunctor (MulEquiv.inv (Multiplicative ℤ)).toMonoidHom).Monoidal

/-- Computation: restricting the regular `DZ`-module along the doubling
`x ↦ x²` (`n ↦ 2n`), the generator `1` acts on `0` by `2`, not by `1` (no restriction) nor `0`
(trivial action).
Catalogue: rt-con-induction-restriction-coinduction-2-functors. -/
theorem restriction_double_actionObj :
    letI := restriction (Discrete.monoidalFunctor (powMonoidHom 2 : Multiplicative ℤ →* _)) DZ
    (⟨Multiplicative.ofAdd 1⟩ : DZ) ⊙ₗ (⟨Multiplicative.ofAdd 0⟩ : DZ) =
      ⟨Multiplicative.ofAdd 2⟩ :=
  rfl

/-- Degenerate case: restriction along the identity functor keeps the associativity and unit
constraints of the action.
Catalogue: rt-con-induction-restriction-coinduction-2-functors. -/
theorem restriction_id_constraints {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {D : Type u} [Category.{v} D] [MonoidalLeftAction C D] (c c' : C) (d : D) :
    αₗ c c' d = MonoidalLeftActionStruct.actionAssocIso
        (self := (restriction (𝟭 C) D).toMonoidalLeftActionStruct) c c' d ∧
      λₗ[C] d = MonoidalLeftActionStruct.actionUnitIso
        (self := (restriction (𝟭 C) D).toMonoidalLeftActionStruct) d := by
  constructor <;> ext <;> simp <;> rfl

/-- `Res_Ψ` on 1-morphisms: the lineators of a `C`-linear functor `F`, for the restricted actions
at `c'`, are those of `F` at `Ψ c'`.
Catalogue: rt-con-induction-restriction-coinduction-2-functors. -/
theorem leftLinear_restriction_lineators {C' : Type u₁} [Category.{v₁} C'] [MonoidalCategory C']
    {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] (Ψ : C' ⥤ C) [Ψ.Monoidal]
    {N : Type u₃} [Category.{v₃} N] {P : Type u₄} [Category.{v₄} P] [MonoidalLeftAction C N]
    [MonoidalLeftAction C P] (F : N ⥤ P) [F.LeftLinear C] (c' : C') (d : N) :
    letI := restriction Ψ N
    letI := restriction Ψ P
    letI := Functor.LeftLinear.restriction Ψ F
    Functor.LaxLeftLinear.μₗ (C := C') F c' d = Functor.LaxLeftLinear.μₗ F (Ψ.obj c') d ∧
      Functor.OplaxLeftLinear.δₗ (C := C') F c' d = Functor.OplaxLeftLinear.δₗ F (Ψ.obj c') d :=
  ⟨rfl, rfl⟩

/-- Twisting by the identity automorphism recovers the module category unchanged (same
action on objects and maps, same constraints).
Catalogue: rt-def-twist-module-category-monoidal-automorphism. -/
theorem twist_refl {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u}
    [Category.{v} D] [MonoidalLeftAction C D] (c c' : C) (d : D) {c₁ c₂ : C} (f : c₁ ⟶ c₂)
    {d₁ d₂ : D} (g : d₁ ⟶ d₂) :
    let T := (twistOfAutoequivalence (Equivalence.refl (C := C)) D).toMonoidalLeftActionStruct
    c ⊙ₗ d = MonoidalLeftActionStruct.actionObj (self := T) c d ∧
      f ⊵ₗ d = MonoidalLeftActionStruct.actionHomLeft (self := T) f d ∧
      c ⊴ₗ g = MonoidalLeftActionStruct.actionHomRight (self := T) c g ∧
      αₗ c c' d = MonoidalLeftActionStruct.actionAssocIso (self := T) c c' d ∧
      λₗ[C] d = MonoidalLeftActionStruct.actionUnitIso (self := T) d :=
  by refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> ext <;> simp

/-- A non-identity twist: twisting the regular `DZ`-module by inversion, `1` acts on `0` by
`φ(1) = -1` (not by `1`, untwisted, nor by `φ²(1) = 1`).
Catalogue: rt-def-twist-module-category-monoidal-automorphism. -/
theorem twist_inv_actionObj :
    letI := twistOfAutoequivalence invAut DZ
    (⟨Multiplicative.ofAdd 1⟩ : DZ) ⊙ₗ (⟨Multiplicative.ofAdd 0⟩ : DZ) =
      ⟨Multiplicative.ofAdd (-1)⟩ :=
  rfl

end CategoryTheory.MonoidalCategory.MonoidalLeftAction

namespace LieHom

attribute [local instance 100] LieRing.ofAssociativeRing

section

variable {R : Type u} {L : Type v} {L' : Type v'} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- Characterisation: `U(f)` extends `f`, `U(f)(ι x) = ι (f x)`.
Catalogue: rt-def-restriction-modules-along-lie-algebra-homomorphism. -/
theorem envelopingAlgHom_ι (f : L →ₗ⁅R⁆ L') (x : L) :
    f.envelopingAlgHom (UniversalEnvelopingAlgebra.ι R x) =
      UniversalEnvelopingAlgebra.ι R (f x) := by
  rw [envelopingAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- Degenerate case: `U(id) = id`.
Catalogue: rt-def-restriction-modules-along-lie-algebra-homomorphism. -/
theorem envelopingAlgHom_id :
    (LieHom.id : L →ₗ⁅R⁆ L).envelopingAlgHom = AlgHom.id R (UniversalEnvelopingAlgebra R L) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  ext x
  exact envelopingAlgHom_ι _ x

/-- Characterisation: in the restriction of a `𝔨'`-module `M` along `f`, `x ∈ 𝔨` acts by
`⁅f x, -⁆`.
Catalogue: rt-def-restriction-modules-along-lie-algebra-homomorphism. -/
theorem restriction_ι_smul (f : L →ₗ⁅R⁆ L') (M : Type w) [AddCommGroup M] [Module R M]
    [LieRingModule L' M] [LieModule R L' M] (x : L) (m : M) :
    (UniversalEnvelopingAlgebra.ι R x •
        (show (restriction f).obj (LieModuleCat.of R L' M) from m)) = (⁅f x, m⁆ : M) := by
  change UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L' M)
    (f.envelopingAlgHom (UniversalEnvelopingAlgebra.ι R x)) m = _
  rw [envelopingAlgHom_ι, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- Non-instance: restriction along the zero morphism makes every `x ∈ 𝔨` act by `0`, so
restriction depends on `f` (a trivial-action restriction is wrong for `f ≠ 0`).
Catalogue: rt-def-restriction-modules-along-lie-algebra-homomorphism. -/
theorem restriction_zero_ι_smul (M : Type w) [AddCommGroup M] [Module R M]
    [LieRingModule L' M] [LieModule R L' M] (x : L) (m : M) :
    (UniversalEnvelopingAlgebra.ι R x •
        (show (restriction (0 : L →ₗ⁅R⁆ L')).obj (LieModuleCat.of R L' M) from m)) =
      (0 : M) := by
  rw [restriction_ι_smul, LieHom.zero_apply, zero_lie]

end

variable {R : Type u} {L : Type u} {L' : Type u} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- Characterisation: `c_l` is left adjoint to restriction.
Catalogue: rt-con-left-right-adjoints-c-l-c-r-forgetful-functor-c. -/
theorem induction_adjunction (f : L →ₗ⁅R⁆ L') : Nonempty (induction f ⊣ restriction f) :=
  ⟨Adjunction.ofIsRightAdjoint _⟩

/-- Characterisation: `c_l` sends the regular `U(𝔨)`-module to the regular `U(𝔨')`-module,
`U(𝔨') ⊗_{U(𝔨)} U(𝔨) ≅ U(𝔨')` (both corepresent the underlying set of a `U(𝔨')`-module).
Catalogue: rt-con-left-right-adjoints-c-l-c-r-forgetful-functor-c. -/
theorem induction_obj_regular (f : L →ₗ⁅R⁆ L') :
    Nonempty ((induction f).obj (ModuleCat.of _ (UniversalEnvelopingAlgebra R L)) ≅
      ModuleCat.of _ (UniversalEnvelopingAlgebra R L')) := by
  let e : ModuleCat.restrictScalars.{u} f.envelopingAlgHom.toRingHom ⋙
      forget (ModuleCat.{u} (UniversalEnvelopingAlgebra R L)) ≅ forget _ :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
  let a : ModuleCat.free.{u} (UniversalEnvelopingAlgebra R L) ⋙ induction f ⊣ forget _ :=
    ((ModuleCat.adj _).comp (Adjunction.ofIsRightAdjoint _)).ofNatIsoRight e
  let g (S : Type u) [Ring S] : (ModuleCat.free S).obj PUnit ≅ ModuleCat.of S S :=
    (Finsupp.uniqueLinearEquiv S S PUnit.unit).toModuleIso
  exact ⟨(induction f).mapIso (g _).symm ≪≫
    (a.leftAdjointUniq (ModuleCat.adj _)).app PUnit ≪≫ g _⟩

/-- Degenerate case: induction along the identity is the identity functor.
Catalogue: rt-con-left-right-adjoints-c-l-c-r-forgetful-functor-c. -/
theorem induction_id : Nonempty (induction (LieHom.id : L →ₗ⁅R⁆ L) ≅ 𝟭 _) := by
  have e : ModuleCat.restrictScalars.{u} (LieHom.id : L →ₗ⁅R⁆ L).envelopingAlgHom.toRingHom ≅
      𝟭 _ := ModuleCat.restrictScalarsId' _ (by rw [envelopingAlgHom_id]; rfl)
  exact ⟨(Adjunction.ofIsRightAdjoint _).leftAdjointUniq (Adjunction.id.ofNatIsoRight e.symm)⟩

/-- Characterisation: `c_r` is right adjoint to restriction.
Catalogue: rt-con-left-right-adjoints-c-l-c-r-forgetful-functor-c. -/
theorem coinduction_adjunction (f : L →ₗ⁅R⁆ L') : Nonempty (restriction f ⊣ coinduction f) :=
  ⟨ModuleCat.restrictCoextendScalarsAdj _⟩

/-- Degenerate case: coinduction along the identity is the identity functor.
Catalogue: rt-con-left-right-adjoints-c-l-c-r-forgetful-functor-c. -/
theorem coinduction_id : Nonempty (coinduction (LieHom.id : L →ₗ⁅R⁆ L) ≅ 𝟭 _) := by
  have e : ModuleCat.restrictScalars.{u} (LieHom.id : L →ₗ⁅R⁆ L).envelopingAlgHom.toRingHom ≅
      𝟭 _ := ModuleCat.restrictScalarsId' _ (by rw [envelopingAlgHom_id]; rfl)
  exact ⟨(ModuleCat.restrictCoextendScalarsAdj _).rightAdjointUniq
    (Adjunction.id.ofNatIsoLeft e.symm)⟩

end LieHom

namespace CategoryTheory.GradedObject

open scoped Pointwise

/-- Supports `Set (ZMod 2)`, ordered by inclusion, with `⊗` the pointwise sum and unit
`{0}` (the supports of super vector spaces under `⊗`). -/
instance : MonoidalCategory (Set (ZMod 2)) where
  tensorObj S T := S + T
  whiskerLeft _ _ _ f := homOfLE (Set.add_subset_add_left f.le)
  whiskerRight f _ := homOfLE (Set.add_subset_add_right f.le)
  tensorUnit := 0
  associator S T U := eqToIso (add_assoc S T U)
  leftUnitor S := eqToIso (zero_add S)
  rightUnitor S := eqToIso (add_zero S)
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- The parity grading of supports, `S` of parity `j` iff `S ⊆ {j}`: not all objects are
even (`{1}` is odd), every support is `(S ∩ {0}) ∪ (S ∩ {1})`, only `∅` (initial) has both
parities, `S ⊆ T` with `S` and `T` of different parities forces `S = ∅`, and
`{i} + {j} = {i + j}`.
Catalogue: rt-con-removing-super-vector-space-signs-subcategory-p-equivalence-. -/
def supportParity : ParityGrading (Set (ZMod 2)) where
  parity j S := S ⊆ {j}
  isClosedUnderIsomorphisms_parity _ := ⟨fun e h => e.inv.le.trans h⟩
  isClosedUnderColimitsOfShape_parity j J _ := ⟨fun _ ⟨h⟩ =>
    (h.isColimit.desc ⟨{j}, { app i := homOfLE (h.prop_diag_obj i) }⟩).le⟩
  exists_isColimit S := ⟨S ∩ {0}, S ∩ {1}, homOfLE Set.inter_subset_left,
    homOfLE Set.inter_subset_left, Set.inter_subset_right, Set.inter_subset_right,
    ⟨BinaryCofan.IsColimit.mk _
      (fun f g => homOfLE fun x hx => by
        fin_cases x
        · exact f.le ⟨hx, rfl⟩
        · exact g.le ⟨hx, rfl⟩)
      (fun _ _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)
      (fun _ _ _ _ _ => Subsingleton.elim _ _)⟩⟩
  nonempty_isInitial_of_parity S h₀ h₁ := ⟨IsInitial.ofUniqueHom
    (fun _ => homOfLE fun _ hx =>
      absurd ((Set.mem_singleton_iff.mp (h₀ hx)).symm.trans (Set.mem_singleton_iff.mp (h₁ hx)))
        (by decide))
    (fun _ _ => Subsingleton.elim _ _)⟩
  exists_factorization_of_parity_ne i j hij S T f hS hT :=
    have hS' (x : ZMod 2) (hx : x ∈ S) : False :=
      hij ((Set.mem_singleton_iff.mp (hS hx)).symm.trans
        (Set.mem_singleton_iff.mp (hT (f.le hx))))
    ⟨S, 𝟙 S, f, fun x hx => (hS' x hx).elim, fun x hx => (hS' x hx).elim, Category.id_comp f⟩
  existsUnique_lift_of_parity i S Y c hc f hS hY :=
    ⟨homOfLE fun x hx => by
      have hx' : x ∈ Y 0 ∪ Y 1 := (hc.desc (Cofan.mk (Y 0 ∪ Y 1) fun j => homOfLE (by
        fin_cases j
        · exact Set.subset_union_left
        · exact Set.subset_union_right))).le (f.le hx)
      obtain rfl : x = i := hS hx
      rcases hx' with h | h
      · obtain rfl : x = 0 := hY 0 h
        exact h
      · obtain rfl : x = 1 := hY 1 h
        exact h,
      Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  parity_tensor i j S T hS hT := (Set.add_subset_add hS hT).trans
    (by rw [Set.singleton_add_singleton])
  parity_unit := subset_rfl

/-- For the grading of supports, only `∅` has both parities.
Catalogue: rt-con-removing-super-vector-space-signs-subcategory-p-equivalence-. -/
theorem supportParity_parity_zero_and_one_iff (S : Set (ZMod 2)) :
    supportParity.parity 0 S ∧ supportParity.parity 1 S ↔ S = ∅ :=
  ⟨fun ⟨h₀, h₁⟩ => Set.eq_empty_of_forall_notMem fun _ hx =>
      absurd ((Set.mem_singleton_iff.mp (h₀ hx)).symm.trans (Set.mem_singleton_iff.mp (h₁ hx)))
        (by decide),
    fun h => h ▸ ⟨Set.empty_subset _, Set.empty_subset _⟩⟩

/-- Non-instance: the all-`⊤` grading of `Type` (every type both even and odd) is not a parity
grading, since `PUnit` would be of both parities but is not initial.
Catalogue: rt-con-removing-super-vector-space-signs-subcategory-p-equivalence-. -/
theorem not_exists_parityGrading_top : ¬ ∃ ε : ParityGrading Type, ∀ j, ε.parity j = ⊤ :=
  fun ⟨ε, h⟩ =>
    have ⟨i⟩ := ε.nonempty_isInitial_of_parity PUnit (by rw [h 0]; trivial) (by rw [h 1]; trivial)
    (i.to PEmpty PUnit.unit).elim

/-- The five-element non-distributive lattice `⊥ < 1 < a < ⊤`, `⊥ < o < ⊤`
(`1 ⊔ o = a ⊔ o = ⊤`). -/
inductive Pent | bot | one | a | o | top
  deriving DecidableEq

namespace Pent

instance : Fintype Pent := ⟨{bot, one, a, o, top}, fun x => by cases x <;> decide⟩

/-- The order of `Pent`. -/
def leB : Pent → Pent → Bool
  | bot, _ => true
  | one, one | one, a | one, top => true
  | a, a | a, top => true
  | o, o | o, top => true
  | top, top => true
  | _, _ => false

instance : PartialOrder Pent where
  le x y := leB x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableRel (α := Pent) (· ≤ ·) := fun _ _ => inferInstanceAs (Decidable (_ = _))

/-- The tensor table of `Pent`: commutative with unit `1`, `⊥` absorbing, `⊤` absorbing
on non-`⊥`, `a ⊗ a = a`, `a ⊗ o = o`, `o ⊗ o = a`. -/
def t : Pent → Pent → Pent
  | bot, _ | _, bot => bot
  | top, _ | _, top => top
  | one, x | x, one => x
  | a, a => a
  | a, o | o, a => o
  | o, o => a

theorem t_mono_left : ∀ x x' y : Pent, x ≤ x' → t x y ≤ t x' y := by decide
theorem t_mono_right : ∀ x y y' : Pent, y ≤ y' → t x y ≤ t x y' := by decide
theorem t_assoc : ∀ x y z : Pent, t (t x y) z = t x (t y z) := by decide
theorem t_one_left : ∀ x : Pent, t one x = x := by decide
theorem t_one_right : ∀ x : Pent, t x one = x := by decide

/-- `Pent` as a thin monoidal category with tensor `t` and unit `1`. -/
instance : MonoidalCategory Pent where
  tensorObj := t
  whiskerLeft x _ _ f := homOfLE (t_mono_right x _ _ f.le)
  whiskerRight f y := homOfLE (t_mono_left _ _ y f.le)
  tensorUnit := one
  associator x y z := eqToIso (t_assoc x y z)
  leftUnitor x := eqToIso (t_one_left x)
  rightUnitor x := eqToIso (t_one_right x)
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- The largest element of each parity, `a` (even) and `o` (odd). -/
def topOf (j : ZMod 2) : Pent := if j = 0 then a else o

/-- The pair `(Y₀, Y₁) = (1, o)`, with `Y₀ ⨿ Y₁ = ⊤`. -/
def oneO (j : ZMod 2) : Pent := if j = 0 then one else o

end Pent

/-- Non-instance: on the non-distributive lattice `Pent`, the grading even `= (≤ a)`, odd
`= (≤ o)` is not a parity grading. It satisfies every other law, but `a ≤ ⊤ = 1 ⨿ o` with `a`
even does not factor through `1` (`a ≰ 1`); under it `P^♮ → P` would not be full.
Catalogue: rt-con-removing-super-vector-space-signs-subcategory-p-equivalence-. -/
theorem not_exists_parityGrading_pent :
    ¬ ∃ ε : ParityGrading Pent, ∀ j x, ε.parity j x ↔ x ≤ Pent.topOf j := by
  rintro ⟨ε, h⟩
  let c : Cofan Pent.oneO := Cofan.mk Pent.top fun j => homOfLE (by fin_cases j <;> decide)
  have key : ∀ z : Pent, Pent.oneO 0 ≤ z → Pent.oneO 1 ≤ z → Pent.top ≤ z := by decide
  have hc : IsColimit c := Cofan.IsColimit.mk c
    (fun s => homOfLE (key s.pt (s.inj 0).le (s.inj 1).le))
    (fun _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
  have hY (j : ZMod 2) : ε.parity j (Pent.oneO j) := by
    rw [h]
    fin_cases j <;> decide
  obtain ⟨g, -, -⟩ := ε.existsUnique_lift_of_parity 0 Pent.oneO c hc
    (homOfLE (by decide : Pent.a ≤ Pent.top)) ((h 0 Pent.a).2 (by decide)) hY
  exact absurd g.le (by decide)

/-- A parity grading with odd unit is degenerate: the unit is then of both parities, hence so is
every pure object (`𝟙 ⊗ X ≅ X`), and every object is initial.
Catalogue: rt-con-removing-super-vector-space-signs-subcategory-p-equivalence-. -/
theorem _root_.CategoryTheory.ParityGrading.nonempty_isInitial_of_parity_one_unit {P : Type u}
    [Category.{v} P] [MonoidalCategory P] (ε : ParityGrading P) (hu : ε.parity 1 (𝟙_ P)) (X : P) :
    Nonempty (IsInitial X) := by
  have hiso (j : ZMod 2) := ε.isClosedUnderIsomorphisms_parity j
  have pure (j : ZMod 2) (Y : P) (hY : ε.parity j Y) : Nonempty (IsInitial Y) := by
    have h₁ := (ε.parity (1 + j)).prop_of_iso (λ_ Y) (ε.parity_tensor 1 j hu hY)
    fin_cases j
    · exact ε.nonempty_isInitial_of_parity Y hY h₁
    · exact ε.nonempty_isInitial_of_parity Y h₁ hY
  obtain ⟨X₀, X₁, ι₀, ι₁, h₀, h₁, ⟨hc⟩⟩ := ε.exists_isColimit X
  obtain ⟨i₀⟩ := pure 0 X₀ h₀
  obtain ⟨i₁⟩ := pure 1 X₁ h₁
  exact ⟨IsInitial.ofUniqueHom (fun Z => hc.desc (BinaryCofan.mk (i₀.to Z) (i₁.to Z)))
    (fun _ _ => BinaryCofan.IsColimit.hom_ext hc (i₀.hom_ext _ _) (i₁.hom_ext _ _))⟩

/-- The graded support `(∅, {1})`: an odd support placed in odd degree. -/
abbrev supportOddInOdd : GradedObject (ZMod 2) (Set (ZMod 2)) := fun j => {j} ∩ {1}

/-- An odd object in odd degree has total parity `0`: it lies in `P^♮` (whose components need
not all be even).
Catalogue: rt-con-removing-super-vector-space-signs-subcategory-p-equivalence-. -/
theorem evenTotalParity_oddInOdd : evenTotalParity supportParity supportOddInOdd :=
  fun _ => Set.inter_subset_left

/-- Non-instance: an odd object (`{1}`) placed in even degree has odd total parity.
Catalogue: rt-con-removing-super-vector-space-signs-subcategory-p-equivalence-. -/
theorem not_evenTotalParity_const :
    ¬ evenTotalParity supportParity (fun _ => ({1} : Set (ZMod 2))) := fun h =>
  absurd (h 0 (Set.mem_singleton 1)) (by decide)

/-- The graded type `(∅, pt)`, a point in degree `1`. -/
abbrev oddInOdd : GradedObject (ZMod 2) Type := fun j => PLift (j = 1)

/-- The graded object `(pt, ∅)`. -/
abbrev ptInEven : GradedObject (ZMod 2) Type := fun j => PLift (j = 0)

/-- `o^ε` keeps the odd-degree part: `o^ε(∅, pt) = ∅ ⨿ pt` is nonempty.
Catalogue: rt-con-removing-super-vector-space-signs-subcategory-p-equivalence-. -/
theorem forgetParity_oddInOdd_nonempty : Nonempty (forgetParity.obj oddInOdd) :=
  ⟨(coprod.inr : oddInOdd 1 ⟶ oddInOdd 0 ⨿ oddInOdd 1) (PLift.up rfl)⟩

/-- `o^ε` keeps the even-degree part: `o^ε(pt, ∅) = pt ⨿ ∅` is nonempty.
Catalogue: rt-con-removing-super-vector-space-signs-subcategory-p-equivalence-. -/
theorem forgetParity_ptInEven_nonempty : Nonempty (forgetParity.obj ptInEven) :=
  ⟨(coprod.inl : ptInEven 0 ⟶ ptInEven 0 ⨿ ptInEven 1) (PLift.up rfl)⟩

end CategoryTheory.GradedObject
