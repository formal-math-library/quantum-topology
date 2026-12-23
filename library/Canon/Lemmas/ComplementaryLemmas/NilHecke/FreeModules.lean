import Canon.CategoryTheory.Idempotents.SplitGrothendieck
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The split Grothendieck group of the free modules of finite rank

Over a ring for which free modules have a rank, the split Grothendieck group of the category of free
modules of finite rank is the group of integers, and the class of a module is its rank.
-/

noncomputable section

open CategoryTheory Limits

namespace ComplementaryLemmas.FreeModules

universe v u

section Biproducts

variable {R : Type u} [Ring R] {P : ObjectProperty (ModuleCat.{v} R)}

/-- An isomorphism of modules `M ≃ X × Y` makes `M` a biproduct of `X` and `Y`. -/
def bicone {M X Y : P.FullSubcategory} (e : M.obj ≃ₗ[R] X.obj × Y.obj) : BinaryBicone X Y where
  pt := M
  fst := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.fst R X.obj Y.obj ∘ₗ e.toLinearMap))
  snd := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.snd R X.obj Y.obj ∘ₗ e.toLinearMap))
  inl := ObjectProperty.homMk (ModuleCat.ofHom (e.symm.toLinearMap ∘ₗ LinearMap.inl R X.obj Y.obj))
  inr := ObjectProperty.homMk (ModuleCat.ofHom (e.symm.toLinearMap ∘ₗ LinearMap.inr R X.obj Y.obj))
  inl_fst := by ext x; simp
  inl_snd := by ext x; simp
  inr_fst := by ext x; simp
  inr_snd := by ext x; simp

/-- The bicone of an isomorphism `M ≃ X × Y` is a biproduct. -/
def isBilimitBicone {M X Y : P.FullSubcategory} (e : M.obj ≃ₗ[R] X.obj × Y.obj) :
    (bicone e).IsBilimit :=
  isBinaryBilimitOfTotal _ (by
    ext x
    change e.symm ((e x).1, 0) + e.symm (0, (e x).2) = x
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]
    exact e.symm_apply_apply x)

/-- A full subcategory of modules that contains the products of its objects has biproducts. -/
theorem hasBinaryBiproducts
    (hP : ∀ M N : ModuleCat.{v} R, P M → P N → P (ModuleCat.of R (M × N))) :
    HasBinaryBiproducts P.FullSubcategory where
  has_binary_biproduct X Y := HasBinaryBiproduct.mk
    { bicone := bicone (M := ⟨ModuleCat.of R (X.obj × Y.obj), hP _ _ X.2 Y.2⟩)
        (LinearEquiv.refl R (X.obj × Y.obj))
      isBilimit := isBilimitBicone _ }

variable [HasBinaryBiproducts P.FullSubcategory]

/-- An isomorphism of modules `M ≃ X × Y` gives `[M] = [X] + [Y]` in the split Grothendieck
group. -/
theorem of_eq_add {M X Y : P.FullSubcategory} (e : M.obj ≃ₗ[R] X.obj × Y.obj) :
    SplitGrothendieckGroup.of M = SplitGrothendieckGroup.of X + SplitGrothendieckGroup.of Y := by
  rw [← sub_eq_zero]
  exact (QuotientAddGroup.eq_zero_iff _).2
    (AddSubgroup.subset_closure ⟨M, X, Y, ⟨biprod.uniqueUpToIso X Y (isBilimitBicone e)⟩, rfl⟩)

/-- A module that is a biproduct of `X` and `Y` is isomorphic to `X × Y`. -/
theorem nonempty_linearEquiv
    (hP : ∀ M N : ModuleCat.{v} R, P M → P N → P (ModuleCat.of R (M × N)))
    {M X Y : P.FullSubcategory} (e : M ≅ X ⊞ Y) : Nonempty (M.obj ≃ₗ[R] X.obj × Y.obj) := by
  let T : P.FullSubcategory := ⟨ModuleCat.of R (X.obj × Y.obj), hP _ _ X.2 Y.2⟩
  have e' : T ≅ X ⊞ Y :=
    biprod.uniqueUpToIso X Y (isBilimitBicone (M := T) (LinearEquiv.refl R (X.obj × Y.obj)))
  exact ⟨(P.ι.mapIso (e ≪≫ e'.symm)).toLinearEquiv⟩

end Biproducts

section Rank

variable {R : Type u} [Ring R] {P : ObjectProperty (ModuleCat.{u} R)}

/-- Over a ring for which free modules have a rank, the category of the free modules of finite rank
has biproducts, its split Grothendieck group is the group of integers, and the class of a module is
its rank. -/
theorem exists_addEquiv_int [InvariantBasisNumber R]
    (hP : ∀ M : ModuleCat.{u} R, P M ↔ Module.Free R M ∧ Module.Finite R M) :
    ∃ (_ : HasBinaryBiproducts P.FullSubcategory)
      (e : SplitGrothendieckGroup P.FullSubcategory ≃+ ℤ),
      ∀ (M : P.FullSubcategory) (r : ℕ), Nonempty (Module.Basis (Fin r) R M.obj) →
        e (SplitGrothendieckGroup.of M) = r := by
  have hprod (M N : ModuleCat.{u} R) (hM : P M) (hN : P N) : P (ModuleCat.of R (M × N)) := by
    obtain ⟨_, _⟩ := (hP M).1 hM
    obtain ⟨_, _⟩ := (hP N).1 hN
    exact (hP _).2
      ⟨inferInstanceAs (Module.Free R (M × N)), inferInstanceAs (Module.Finite R (M × N))⟩
  have := hasBinaryBiproducts hprod
  -- the rank of a module
  have hb (M : P.FullSubcategory) : ∃ r : ℕ, Nonempty (Module.Basis (Fin r) R M.obj) := by
    obtain ⟨_, _⟩ := (hP _).1 M.2
    exact ⟨_, ⟨(Module.Free.chooseBasis R M.obj).reindex (Fintype.equivFin _)⟩⟩
  choose rk b using hb
  have hrk (M : P.FullSubcategory) (r : ℕ) (h : Nonempty (Module.Basis (Fin r) R M.obj)) :
      rk M = r := by
    obtain ⟨c⟩ := h
    obtain ⟨d⟩ := b M
    simpa using Fintype.card_congr (d.indexEquiv c)
  let f : SplitGrothendieckGroup P.FullSubcategory →+ ℤ :=
    SplitGrothendieckGroup.lift (fun M => (rk M : ℤ)) fun M X Y e => by
      obtain ⟨e⟩ := nonempty_linearEquiv hprod e
      obtain ⟨c⟩ := b X
      obtain ⟨d⟩ := b Y
      rw [hrk M (rk X + rk Y) ⟨((c.prod d).map e.symm).reindex finSumFinEquiv⟩, Nat.cast_add]
  let R₁ : P.FullSubcategory :=
    ⟨ModuleCat.of R R, (hP _).2
      ⟨inferInstanceAs (Module.Free R R), inferInstanceAs (Module.Finite R R)⟩⟩
  let g : ℤ →+ SplitGrothendieckGroup P.FullSubcategory :=
    zmultiplesHom _ (SplitGrothendieckGroup.of R₁)
  -- the class of a module is a multiple of the class of the ring
  have hg (r : ℕ) : ∀ M : P.FullSubcategory, Nonempty (Module.Basis (Fin r) R M.obj) →
      SplitGrothendieckGroup.of M = r • SplitGrothendieckGroup.of R₁ := by
    induction r with
    | zero =>
      rintro M ⟨c⟩
      have : Subsingleton M.obj := c.repr.toEquiv.subsingleton
      have h := of_eq_add (M := M) (X := M) (Y := M)
        { toFun := fun _ => 0, invFun := fun _ => 0, map_add' := by simp, map_smul' := by simp
          left_inv := fun x => Subsingleton.elim _ _, right_inv := fun x => Subsingleton.elim _ _ }
      rw [zero_smul]
      exact left_eq_add.mp h
    | succ r ih =>
      rintro M ⟨c⟩
      let T : P.FullSubcategory := ⟨ModuleCat.of R (Fin r → R), (hP _).2
        ⟨inferInstanceAs (Module.Free R (Fin r → R)),
          inferInstanceAs (Module.Finite R (Fin r → R))⟩⟩
      rw [of_eq_add (M := M) (X := R₁) (Y := T)
          (c.equivFun ≪≫ₗ (Fin.consLinearEquiv R fun _ => R).symm),
        ih T ⟨Pi.basisFun R (Fin r)⟩, succ_nsmul']
  have hf (M : P.FullSubcategory) : f (SplitGrothendieckGroup.of M) = rk M :=
    SplitGrothendieckGroup.lift_of _ _ M
  have hfR : f (SplitGrothendieckGroup.of R₁) = 1 := by
    rw [hf, hrk R₁ 1 ⟨Module.Basis.singleton (Fin 1) R⟩, Nat.cast_one]
  refine ⟨this, AddMonoidHom.toAddEquiv f g ?_ ?_, fun M r h => ?_⟩
  · refine QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ fun M => ?_)
    change g (f (SplitGrothendieckGroup.of M)) = SplitGrothendieckGroup.of M
    rw [hf, hg _ M (b M), zmultiplesHom_apply, natCast_zsmul]
  · refine AddMonoidHom.ext_int ?_
    change f (g 1) = 1
    rw [zmultiplesHom_apply, one_zsmul, hfR]
  · exact (hf M).trans (congrArg _ (hrk M r h))

end Rank

end ComplementaryLemmas.FreeModules
