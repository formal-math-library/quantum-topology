import Canon.CategoryTheory.Idempotents.SplitGrothendieck
import Canon.KTheory.SplitK0
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

universe v u w

open CategoryTheory Limits

namespace CategoryTheory.Idempotents.PartialIdempotentCompletion

variable {C : Type u} [Category.{v} C] {J : Type w} (P : J → Karoubi C)

/-- Relation `ι_β π_β = e_β`: the composite `M_β → X_β → M_β` is the idempotent `e_β`. -/
theorem π_comp_ι (β : J) : π P β ≫ ι P β = (incl P).map (P β).p :=
  InducedCategory.hom_ext (P β).decomp_p.symm

/-- Relation `π_β ι_β = 1_{X_β}`: the composite `X_β → M_β → X_β` is the identity. -/
theorem ι_comp_π (β : J) : ι P β ≫ π P β = 𝟙 (summand P β) :=
  InducedCategory.hom_ext (P β).decompId.symm

/-- Adjoining the image of the zero idempotent adjoins a zero object. -/
theorem isZero_summand_of_p_eq_zero [Preadditive C] (β : J) (h : (P β).p = 0) :
    IsZero (summand P β) :=
  IsZero.of_full_of_faithful_of_isZero (inclKaroubi P) _
    ((IsZero.iff_id_eq_zero _).2 (Karoubi.hom_ext _ _ h))

/-- Adjoining the image of the identity idempotent adjoins a copy of `M`. -/
theorem summand_iso_of_p_eq_id (β : J) (h : (P β).p = 𝟙 _) :
    Nonempty (summand P β ≅ (incl P).obj (P β).X) :=
  ⟨{ hom := ι P β, inv := π P β, hom_inv_id := ι_comp_π P β,
     inv_hom_id := by rw [π_comp_ι, h, Functor.map_id] }⟩

end CategoryTheory.Idempotents.PartialIdempotentCompletion

namespace CategoryTheory.SplitGrothendieckGroup

section General

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

/-- `⟨M⟩ = ⟨N⟩ + ⟨P⟩` whenever `M ≅ N ⊞ P`. -/
theorem of_eq_add_of_iso {M N P : C} (e : M ≅ N ⊞ P) : of M = of N + of P := by
  have h : FreeAbelianGroup.of M - (FreeAbelianGroup.of N + FreeAbelianGroup.of P) ∈
      relations C :=
    AddSubgroup.subset_closure ⟨M, N, P, ⟨e⟩, rfl⟩
  have h' := (QuotientAddGroup.eq_zero_iff _).2 h
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, sub_eq_zero] at h'
  exact h'

/-- `⟨N ⊞ P⟩ = ⟨N⟩ + ⟨P⟩`. -/
theorem of_biprod (N P : C) : of (N ⊞ P) = of N + of P :=
  of_eq_add_of_iso (Iso.refl _)

/-- Isomorphic objects have the same class. -/
theorem of_eq_of_iso {M N : C} (e : M ≅ N) : of M = of N := by
  have h : of M + of M = of N + of M :=
    (of_biprod M M).symm.trans (of_eq_add_of_iso (biprod.mapIso e (Iso.refl M)))
  exact add_right_cancel h

/-- A zero object has class `0`. -/
theorem of_eq_zero_of_isZero {Z : C} (hZ : IsZero Z) : of Z = 0 := by
  have h := of_eq_add_of_iso (hZ.iso ((biprod_isZero_iff Z Z).2 ⟨hZ, hZ⟩))
  simpa using h

/-- Each defining relation lies in the subgroup of relations. -/
theorem sub_mem_relations {M N P : C} (e : M ≅ N ⊞ P) :
    FreeAbelianGroup.of M - (FreeAbelianGroup.of N + FreeAbelianGroup.of P) ∈ relations C :=
  AddSubgroup.subset_closure ⟨M, N, P, ⟨e⟩, rfl⟩

/-- The subgroup of relations is the least one that contains the defining relations. -/
theorem relations_le {K : AddSubgroup (FreeAbelianGroup C)}
    (hK : ∀ M N P : C, (M ≅ N ⊞ P) →
      FreeAbelianGroup.of M - (FreeAbelianGroup.of N + FreeAbelianGroup.of P) ∈ K) :
    relations C ≤ K :=
  (AddSubgroup.closure_le K).2 (by
    rintro _ ⟨M, N, P, ⟨e⟩, rfl⟩
    exact hK M N P e)

/-- A combination of objects is a relation exactly when its class in the split Grothendieck group
vanishes. -/
theorem mem_relations_iff (x : FreeAbelianGroup C) :
    x ∈ relations C ↔ (QuotientAddGroup.mk x : SplitGrothendieckGroup C) = 0 :=
  (QuotientAddGroup.eq_zero_iff x).symm

/-- The difference of two isomorphic objects is a relation. -/
theorem sub_mem_relations_of_iso {M N : C} (e : M ≅ N) :
    FreeAbelianGroup.of M - FreeAbelianGroup.of N ∈ relations C := by
  rw [mem_relations_iff, QuotientAddGroup.mk_sub, sub_eq_zero]
  exact of_eq_of_iso e

universe w'

variable {A : Type w'} [AddCommGroup A]

/-- The induced homomorphism sends the class of `X` to `f X`. -/
theorem lift_apply_of (f : C → A) (hf : ∀ M N P : C, (M ≅ N ⊞ P) → f M = f N + f P) (X : C) :
    lift f hf (of X) = f X :=
  lift_of f hf X

/-- It is the only homomorphism that does so: the classes generate the group. -/
theorem eq_lift (f : C → A) (hf : ∀ M N P : C, (M ≅ N ⊞ P) → f M = f N + f P)
    (g : SplitGrothendieckGroup C →+ A) (hg : ∀ X : C, g (of X) = f X) : g = lift f hf :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ fun X =>
    (hg X).trans (lift_of f hf X).symm)

/-- The identity of the group is induced by the classes themselves. -/
theorem lift_of_eq_id :
    lift (of : C → SplitGrothendieckGroup C) (fun _ _ _ e => of_eq_add_of_iso e) =
      AddMonoidHom.id _ :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ fun X =>
    lift_of (of : C → SplitGrothendieckGroup C) (fun _ _ _ e => of_eq_add_of_iso e) X)

/-- The relations are the common kernel of all functions on objects that are additive on direct
sums: `x` is a relation exactly when every such function, extended linearly, kills it. -/
theorem mem_relations_iff_forall_lift (x : FreeAbelianGroup C) :
    x ∈ relations C ↔ ∀ (f : C → SplitGrothendieckGroup C)
      (_ : ∀ M N P : C, (M ≅ N ⊞ P) → f M = f N + f P), FreeAbelianGroup.lift f x = 0 := by
  constructor
  · intro hx f hf
    have h : lift f hf (QuotientAddGroup.mk x) = lift f hf 0 :=
      congrArg (lift f hf) ((mem_relations_iff x).1 hx)
    exact h.trans (map_zero _)
  · intro h
    have key : FreeAbelianGroup.lift (of : C → SplitGrothendieckGroup C) =
        QuotientAddGroup.mk' (relations C) :=
      FreeAbelianGroup.lift_ext _ _ fun X => FreeAbelianGroup.lift_apply_of _ X
    have h1 := h of fun _ _ _ e => of_eq_add_of_iso e
    rw [key] at h1
    exact (mem_relations_iff x).2 h1

end General

section Link

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- For an additive category this group is the split Grothendieck group `KTheory.SplitK0` of
the library, class for class. -/
theorem exists_addEquiv_splitK0 :
    ∃ e : SplitGrothendieckGroup C ≃+ KTheory.SplitK0 C,
      ∀ X : C, e (of X) = KTheory.SplitK0.of X :=
  ⟨AddEquiv.refl _, fun _ => rfl⟩

end Link

section FGModuleCat

variable (k : Type u) [Field k]

/-- The dimension of a biproduct of finite-dimensional spaces is the sum of the dimensions. -/
lemma finrank_biprod (N P : FGModuleCat.{u} k) :
    Module.finrank k (N ⊞ P : FGModuleCat.{u} k) = Module.finrank k N + Module.finrank k P := by
  have := preservesBinaryBiproducts_of_preservesBiproducts
    (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k))
  have : Module.Finite k ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).obj N) :=
    inferInstanceAs (Module.Finite k N)
  have : Module.Finite k ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).obj P) :=
    inferInstanceAs (Module.Finite k P)
  have e := ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).mapBiprod N P ≪≫
    ModuleCat.biprodIsoProd _ _).toLinearEquiv
  exact e.finrank_eq.trans (Module.finrank_prod ..)

/-- The class of `A × B` is the sum of the classes of `A` and `B`. -/
lemma of_fgModuleCat_prod (A B : Type u) [AddCommGroup A] [Module k A] [Module.Finite k A]
    [AddCommGroup B] [Module k B] [Module.Finite k B] :
    of (FGModuleCat.of k (A × B)) = of (FGModuleCat.of k A) + of (FGModuleCat.of k B) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts
    (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k))
  have e : FGModuleCat.of k (A × B) ≅ FGModuleCat.of k A ⊞ FGModuleCat.of k B :=
    (Functor.FullyFaithful.ofFullyFaithful
        (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k))).preimageIso
      ((ModuleCat.biprodIsoProd ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).obj
          (FGModuleCat.of k A)) ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).obj
          (FGModuleCat.of k B))).symm ≪≫
        ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).mapBiprod _ _).symm)
  exact (of_eq_of_iso e).trans (of_biprod _ _)

/-- A space of dimension `n` has class `n • ⟨k⟩`. -/
lemma of_fgModuleCat_eq (n : ℕ) : ∀ V : FGModuleCat.{u} k, Module.finrank k V = n →
    of V = (n : ℤ) • of (FGModuleCat.of k k) := by
  induction n with
  | zero =>
    intro V hV
    have e : V ≃ₗ[k] (V × V) := LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod, hV])
    have h : of V = of V + of V :=
      (of_eq_of_iso e.toFGModuleCatIso).trans (of_fgModuleCat_prod k V V)
    simpa using h
  | succ n ih =>
    intro V hV
    have e : V ≃ₗ[k] (k × (Fin n → k)) := LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, hV]; omega)
    have h := ih (FGModuleCat.of k (Fin n → k)) (Module.finrank_fin_fun k)
    have h' : of V = of (FGModuleCat.of k k) + of (FGModuleCat.of k (Fin n → k)) :=
      (of_eq_of_iso e.toFGModuleCatIso).trans (of_fgModuleCat_prod k k (Fin n → k))
    rw [h', h]
    push_cast
    rw [add_smul, one_smul, add_comm]

/-- The split Grothendieck group of finite-dimensional `k`-vector spaces is `ℤ`, the class
of `V` going to `dim V` (so it is generated by `⟨k⟩ ↦ 1`). -/
theorem fgModuleCat_addEquiv_int :
    ∃ e : SplitGrothendieckGroup (FGModuleCat.{u} k) ≃+ ℤ,
      ∀ V : FGModuleCat.{u} k, e (of V) = Module.finrank k V := by
  let f : SplitGrothendieckGroup (FGModuleCat.{u} k) →+ ℤ :=
    lift (fun V => (Module.finrank k V : ℤ)) (fun M N P e => by
      rw [(FGModuleCat.isoToLinearEquiv e).finrank_eq, finrank_biprod]; push_cast; rfl)
  let g : ℤ →+ SplitGrothendieckGroup (FGModuleCat.{u} k) :=
    zmultiplesHom _ (of (FGModuleCat.of k k))
  have hf : ∀ V, f (of V) = Module.finrank k V := fun V => lift_of _ _ V
  have h1 : g.comp f = AddMonoidHom.id _ :=
    QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ fun V => by
      change g (f (of V)) = of V
      rw [hf, zmultiplesHom_apply, of_fgModuleCat_eq k _ V rfl])
  have h2 : f.comp g = AddMonoidHom.id ℤ :=
    AddMonoidHom.ext_int (by simp [g, hf])
  exact ⟨AddMonoidHom.toAddEquiv f g h1 h2, hf⟩

/-- The dimension induces a homomorphism to `ℤ` with value `dim V` on the class of `V`, whatever
proof of its additivity is used. -/
theorem lift_finrank_of
    (hf : ∀ M N P : FGModuleCat.{u} k, (M ≅ N ⊞ P) →
      (Module.finrank k M : ℤ) = Module.finrank k N + Module.finrank k P)
    (V : FGModuleCat.{u} k) :
    lift (fun V : FGModuleCat.{u} k => (Module.finrank k V : ℤ)) hf (of V) =
      Module.finrank k V :=
  lift_of _ hf V

/-- For finite-dimensional spaces, the difference of two objects is a relation exactly when they
have the same dimension. -/
theorem sub_mem_relations_fgModuleCat_iff (V W : FGModuleCat.{u} k) :
    FreeAbelianGroup.of V - FreeAbelianGroup.of W ∈ relations (FGModuleCat.{u} k) ↔
      Module.finrank k V = Module.finrank k W := by
  obtain ⟨e, he⟩ := fgModuleCat_addEquiv_int k
  rw [mem_relations_iff, QuotientAddGroup.mk_sub, sub_eq_zero]
  change of V = of W ↔ _
  rw [← e.injective.eq_iff, he, he, Nat.cast_inj]

/-- A single object of positive dimension is not a relation. -/
theorem of_notMem_relations_fgModuleCat :
    FreeAbelianGroup.of (FGModuleCat.of k k) ∉ relations (FGModuleCat.{u} k) := by
  obtain ⟨e, he⟩ := fgModuleCat_addEquiv_int k
  rw [mem_relations_iff]
  change ¬ of (FGModuleCat.of k k) = 0
  rw [← e.injective.eq_iff, he, map_zero]
  have h : Module.finrank k (FGModuleCat.of k k) = 1 := Module.finrank_self k
  rw [h]
  exact one_ne_zero

end FGModuleCat

section Rat

/-- Over the rationals: the homomorphism induced by the dimension sends the class of the line to
`1`. -/
theorem lift_finrank_rat_line
    (hf : ∀ M N P : FGModuleCat.{0} ℚ, (M ≅ N ⊞ P) →
      (Module.finrank ℚ M : ℤ) = Module.finrank ℚ N + Module.finrank ℚ P) :
    lift (fun V : FGModuleCat.{0} ℚ => (Module.finrank ℚ V : ℤ)) hf
      (of (FGModuleCat.of ℚ ℚ)) = 1 := by
  rw [lift_finrank_of]
  have h : Module.finrank ℚ (FGModuleCat.of ℚ ℚ) = 1 := Module.finrank_self ℚ
  rw [h, Nat.cast_one]

end Rat

end CategoryTheory.SplitGrothendieckGroup

namespace CategoryTheory.Idempotents.SplitGrothendieckSanity

/-- In an additive category, given as `[Preadditive C] [HasFiniteBiproducts C]`, there is a zero
object, and for all objects `X`, `Y` the direct sum `X ⊞ Y` satisfies
`fst ≫ inl + snd ≫ inr = 𝟙 (X ⊞ Y)`: the sum of morphisms and the direct sum together.
Catalogue: rt-def-additive-category-2. -/
theorem additive_hasZeroObject_and_biprod_total (C : Type u) [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] :
    HasZeroObject C ∧ (letI := hasBinaryBiproducts_of_finite_biproducts C;
      ∀ X Y : C, biprod.fst (X := X) (Y := Y) ≫ biprod.inl +
        biprod.snd (X := X) (Y := Y) ≫ biprod.inr = 𝟙 (X ⊞ Y)) := by
  refine ⟨inferInstance, ?_⟩
  intro _ _
  have := hasBinaryBiproducts_of_finite_biproducts C
  exact biprod.total

/-- The full subcategory of `ModuleCat ℤ` on the nontrivial modules is preadditive and has no
finite biproducts: its empty biproduct would be a zero object, whose identity is `0`, while each
of its objects is a nontrivial module. So a preadditive category need not be additive.
Catalogue: rt-def-additive-category-2. -/
theorem nontrivial_intModules_preadditive_not_hasFiniteBiproducts :
    Nonempty (Preadditive
        (ObjectProperty.FullSubcategory fun M : ModuleCat.{u} ℤ => Nontrivial M)) ∧
      ¬ HasFiniteBiproducts
        (ObjectProperty.FullSubcategory fun M : ModuleCat.{u} ℤ => Nontrivial M) := by
  refine ⟨⟨inferInstance⟩, fun h => ?_⟩
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero
    (C := ObjectProperty.FullSubcategory fun M : ModuleCat.{u} ℤ => Nontrivial M)
  have h1 : (𝟙 Z : Z ⟶ Z) = 0 := hZ.eq_of_src _ _
  have h2 : (𝟙 Z.obj : Z.obj ⟶ Z.obj) = 0 := congrArg InducedCategory.Hom.hom h1
  have := Z.property
  exact not_subsingleton Z.obj
    (ModuleCat.isZero_iff_subsingleton.1 ((IsZero.iff_id_eq_zero _).2 h2))

/-- In the Karoubi envelope of the category of nontrivial `ℤ`-modules, the summand `(ℤ, 0)` cut
out of `ℤ` by the idempotent `0` has exactly one endomorphism, the identity `0`: a morphism
`(M, e) ⟶ (N, f)` is a `g : M ⟶ N` with `e ≫ g ≫ f = g`, not any `g`; and this summand is not
isomorphic to `ℤ` itself, whose identity is not `0`.
Catalogue: rt-def-karoubi-envelope-2. -/
theorem karoubi_nontrivial_intModules_summand_zero :
    (∀ g : (Karoubi.mk (⟨ModuleCat.of ℤ (ULift.{u} ℤ), inferInstanceAs (Nontrivial (ULift.{u} ℤ))⟩ :
          ObjectProperty.FullSubcategory fun M : ModuleCat.{u} ℤ => Nontrivial M) 0 comp_zero) ⟶
        Karoubi.mk ⟨ModuleCat.of ℤ (ULift.{u} ℤ), inferInstanceAs (Nontrivial (ULift.{u} ℤ))⟩
          0 comp_zero,
      g = 𝟙 _) ∧
    IsEmpty ((Karoubi.mk (⟨ModuleCat.of ℤ (ULift.{u} ℤ),
          inferInstanceAs (Nontrivial (ULift.{u} ℤ))⟩ :
          ObjectProperty.FullSubcategory fun M : ModuleCat.{u} ℤ => Nontrivial M) 0 comp_zero) ≅
        (toKaroubi _).obj
          ⟨ModuleCat.of ℤ (ULift.{u} ℤ), inferInstanceAs (Nontrivial (ULift.{u} ℤ))⟩) := by
  refine ⟨fun g => Karoubi.hom_ext _ _ ?_, ⟨fun φ => ?_⟩⟩
  · rw [Karoubi.id_f, ← g.comm, zero_comp]
  · have h1 : (φ.inv ≫ φ.hom).f = (𝟙 _ : (toKaroubi _).obj _ ⟶ _).f := by rw [φ.inv_hom_id]
    rw [Karoubi.comp_f, Karoubi.id_f, ← φ.hom.comm, zero_comp, comp_zero] at h1
    have h2 : (𝟙 (ModuleCat.of ℤ (ULift.{u} ℤ)) : _ ⟶ _) = 0 :=
      (congrArg InducedCategory.Hom.hom h1).symm
    exact not_subsingleton (ULift.{u} ℤ)
      (ModuleCat.isZero_iff_subsingleton.1 ((IsZero.iff_id_eq_zero _).2 h2))

/-- The category of nontrivial `ℤ`-modules is not idempotent complete (the idempotent `0` on `ℤ`
does not split: it would split through an object whose identity is `0`), while its Karoubi
envelope is: the envelope adds the missing summands.
Catalogue: rt-def-karoubi-envelope-2. -/
theorem nontrivial_intModules_not_idempotentComplete_karoubi_idempotentComplete :
    ¬ IsIdempotentComplete
        (ObjectProperty.FullSubcategory fun M : ModuleCat.{u} ℤ => Nontrivial M) ∧
      IsIdempotentComplete
        (Karoubi (ObjectProperty.FullSubcategory fun M : ModuleCat.{u} ℤ => Nontrivial M)) := by
  refine ⟨fun h => ?_, inferInstance⟩
  obtain ⟨Y, i, e, h1, h2⟩ := h.idempotents_split
    ⟨ModuleCat.of ℤ (ULift.{u} ℤ), inferInstanceAs (Nontrivial (ULift.{u} ℤ))⟩ 0 comp_zero
  have h3 : (𝟙 Y : Y ⟶ Y) = 0 :=
    calc 𝟙 Y = (i ≫ e) ≫ (i ≫ e) := by rw [h1, Category.id_comp]
      _ = i ≫ (e ≫ i) ≫ e := by simp only [Category.assoc]
      _ = 0 := by rw [h2, zero_comp, comp_zero]
  have h4 : (𝟙 Y.obj : Y.obj ⟶ Y.obj) = 0 := congrArg InducedCategory.Hom.hom h3
  have := Y.property
  exact not_subsingleton Y.obj
    (ModuleCat.isZero_iff_subsingleton.1 ((IsZero.iff_id_eq_zero _).2 h4))

end CategoryTheory.Idempotents.SplitGrothendieckSanity
