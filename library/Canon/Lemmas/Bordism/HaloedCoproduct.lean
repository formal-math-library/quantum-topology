import Canon.Lemmas.Bordism.HaloedSum
import Canon.Lemmas.Bordism.EmptyHalation
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts

/-!
# Disjoint unions of haloed manifolds are coproducts

The category of haloed manifolds has finite coproducts: the empty haloed manifold and disjoint
unions.
-/

open CategoryTheory Limits Set Topology Manifold Module TopologicalSpace SmoothManifoldCat
open HaloedBordism.EmptyBordism
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.HaloCat

variable {n : ℕ}

/-- The disjoint union of two haloed manifolds. -/
def sum (A B : HaloCat n) : HaloCat n := sumObj A B

/-- The inclusion of the first summand. -/
def inl (A B : HaloCat n) : A ⟶ sum A B := Quotient.mk _ (HaloMap.inl A B)

/-- The inclusion of the second summand. -/
def inr (A B : HaloCat n) : B ⟶ sum A B := Quotient.mk _ (HaloMap.inr A B)

/-- Maps of the summands extend to the disjoint union. -/
theorem exists_desc {A B C : HaloCat n} (f : A ⟶ C) (g : B ⟶ C) :
    ∃ m : sum A B ⟶ C, inl A B ≫ m = f ∧ inr A B ≫ m = g := by
  induction f using Quotient.inductionOn with | _ f
  induction g using Quotient.inductionOn with | _ g
  refine ⟨Quotient.mk _ (HaloMap.desc f g), Quotient.sound ⟨rfl, fun x => ?_, fun x => ?_⟩,
    Quotient.sound ⟨rfl, fun x => ?_, fun x => ?_⟩⟩
  · exact (eventually_mem_nbhd _ x).mono fun y hy => elimHalo_inl (Z := openObj A) _ _ _ _ hy
  · exact (eventually_mem_nbhd _ x).mono fun y hy => elimHalo_inl (Z := openObj A) _ _ _ _ hy
  · exact (eventually_mem_nbhd _ x).mono fun y hy => elimHalo_inr (Z' := openObj B) _ _ _ _ hy
  · exact (eventually_mem_nbhd _ x).mono fun y hy => elimHalo_inr (Z' := openObj B) _ _ _ _ hy

/-- A map out of a disjoint union is determined by its restrictions to the summands. -/
theorem hom_ext {A B C : HaloCat n} {m m' : sum A B ⟶ C} (h : inl A B ≫ m = inl A B ≫ m')
    (h' : inr A B ≫ m = inr A B ≫ m') : m = m' := by
  induction m using Quotient.inductionOn with | _ m
  induction m' using Quotient.inductionOn with | _ m'
  obtain ⟨h, hl, ht⟩ := Quotient.exact h
  obtain ⟨h', hl', ht'⟩ := Quotient.exact h'
  refine Quotient.sound ⟨funext fun p => ?_, fun p => ?_, fun p => ?_⟩ <;>
    obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := OpenManifold.exists_eq (Z := openObj A) (Z' := openObj B) p
  · exact congrFun h z
  · exact congrFun h' z
  · exact ((HaloMap.inl A B).isHaloMapAt_low z).eventually_of_forall
      ((hl z).mono fun y hy w hw => hw ▸ hy)
  · exact ((HaloMap.inr A B).isHaloMapAt_low z).eventually_of_forall
      ((hl' z).mono fun y hy w hw => hw ▸ hy)
  · exact ((HaloMap.inl A B).isHaloMapAt_top z).eventually_of_forall
      ((ht z).mono fun y hy w hw => hw ▸ hy)
  · exact ((HaloMap.inr A B).isHaloMapAt_top z).eventually_of_forall
      ((ht' z).mono fun y hy w hw => hw ▸ hy)

/-- Disjoint unions are coproducts. -/
def isColimitSum (A B : HaloCat n) : IsColimit (BinaryCofan.mk (inl A B) (inr A B)) :=
  BinaryCofan.isColimitMk (fun s => (exists_desc s.inl s.inr).choose)
    (fun s => (exists_desc s.inl s.inr).choose_spec.1)
    (fun s => (exists_desc s.inl s.inr).choose_spec.2)
    fun s _ h h' => hom_ext (h.trans (exists_desc s.inl s.inr).choose_spec.1.symm)
      (h'.trans (exists_desc s.inl s.inr).choose_spec.2.symm)

instance : HasBinaryCoproducts (HaloCat n) :=
  have (A B : HaloCat n) : HasColimit (pair A B) := ⟨⟨⟨_, isColimitSum A B⟩⟩⟩
  hasBinaryCoproducts_of_hasColimit_pair _

/-- The empty haloed manifold. -/
def empty (n : ℕ) : HaloCat n := emptyHaloed n

/-- There is at most one map out of an empty haloed manifold. -/
theorem eq_of_isEmpty {A B : HaloCat n} (hA : IsEmpty A.X.M) (f g : A ⟶ B) : f = g := by
  induction f using Quotient.inductionOn with | _ f
  induction g using Quotient.inductionOn with | _ g
  exact Quotient.sound ⟨funext isEmptyElim, isEmptyElim, isEmptyElim⟩

instance : HasInitial (HaloCat n) :=
  have hE : IsEmpty (empty n).X.M := inferInstanceAs (IsEmpty Empty)
  (IsInitial.ofUniqueHom (X := empty n) (fun _ => Quotient.mk _
    { base := isEmptyElim
      low := fun _ => none
      top := fun _ => none
      contMDiff := isEmptyElim
      isHaloMapAt_low := isEmptyElim
      isHaloMapAt_top := isEmptyElim
      incl_comm := isEmptyElim }) fun _ _ => eq_of_isEmpty hE _ _).hasInitial

end AdditionalLemmas.HaloCat
