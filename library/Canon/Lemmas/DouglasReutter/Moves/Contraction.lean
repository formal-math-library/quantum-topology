/-
Contraction of spaces of 2-morphisms, and changes of complete families.
-/
import Canon.Lemmas.Bicategory.SimpleClassCount
import Canon.Lemmas.DouglasReutter.Moves.Basic

/-!
# Contraction and complete families

The contraction of a bilinear form over a space of 2-morphisms and the opposite one is the form
on the canonical element of the trace pairing: it can be formed with any basis and its dual family,
read in either direction, and carried along every pair of linear equivalences that keep the
pairing.  Complete families exist, and weighted sums over them of functions that are constant on
classes do not depend on the family.

## Main results

* `DouglasReutter.Moves.contraction_eq_sum`: any basis with a dual family.
* `DouglasReutter.Moves.contraction_flip`: the opposite direction.
* `DouglasReutter.Moves.contraction_congr`, `DouglasReutter.Moves.contraction_iso`: transport.
* `DouglasReutter.Moves.nonempty_objectFamily`, `DouglasReutter.Moves.nonempty_homFamily`:
  existence of complete families.
* `DouglasReutter.Moves.ObjectFamily.sum_eq`, `DouglasReutter.Moves.HomFamily.sum_eq`: change of
  family.
-/

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal}
  (S : Pivotal P)

section Contraction

variable {A X : B} (f g : A ⟶ X)

/-- The contraction is the sum over every basis and every family dual to it. -/
theorem contraction_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι k (f ⟶ g))
    (d : ι → (g ⟶ f)) (hd : ∀ i a, h.tracePairing S g f (d i) a = b.repr a i)
    (Φ : (f ⟶ g) →ₗ[k] (g ⟶ f) →ₗ[k] k) :
    contraction h S f g (fun a c => Φ a c) = ∑ i, Φ (b i) (d i) := by
  have := h.isPerfPair_tracePairing S g f
  have hD : ∀ j a, h.tracePairing S g f (homDual h S f g j) a = (homBasis h f g).repr a j :=
    fun j a => (LinearMap.congr_fun
      ((h.tracePairing S g f).apply_symm_toPerfPair_self ((homBasis h f g).coord j)) a).trans
        ((homBasis h f g).coord_apply j a)
  have hd' : ∀ i, d i = ∑ j, b.repr (homBasis h f g j) i • homDual h S f g j := fun i => by
    refine sub_eq_zero.1 (h.eq_zero_of_tracePairing_left S g f _ fun a => ?_)
    simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, hd, hD, smul_eq_mul]
    conv_lhs => enter [1]; rw [← (homBasis h f g).sum_repr a]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp only [contraction, hd', map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← b.sum_repr (homBasis h f g j)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- The contraction in the opposite direction, of the flipped form, is the same. -/
theorem contraction_flip (Φ : (f ⟶ g) →ₗ[k] (g ⟶ f) →ₗ[k] k) :
    contraction h S g f (fun c a => Φ a c) = contraction h S f g (fun a c => Φ a c) := by
  have := h.isPerfPair_tracePairing S g f
  let b := ((homBasis h f g).dualBasis).map (h.tracePairing S g f).toPerfPair.symm
  have hb : ∀ i, b i = homDual h S f g i := fun i => by
    simp [b, homDual, Module.Basis.coe_dualBasis]
  refine (contraction_eq_sum h S g f b (fun i => homBasis h f g i) (fun i c => ?_) Φ.flip).trans
    (Finset.sum_congr rfl fun i _ => by rw [hb]; rfl)
  rw [h.tracePairing_comm S, Module.Basis.map_repr, LinearEquiv.trans_apply,
    Module.Basis.dualBasis_repr]
  rfl

/-- The contraction expands a linear form of the second variable. -/
theorem contraction_mul_tracePairing (φ : (g ⟶ f) →ₗ[k] k) (c : g ⟶ f) :
    contraction h S f g (fun a d => φ d * h.tracePairing S g f c a) = φ c := by
  have := h.isPerfPair_tracePairing S g f
  have hc : c = ∑ i, h.tracePairing S g f c (homBasis h f g i) • homDual h S f g i := by
    refine sub_eq_zero.1 (h.eq_zero_of_tracePairing_left S g f _ fun a => ?_)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    conv_lhs => rw [← (homBasis h f g).sum_repr a]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    exact congrArg (_ * ·) (LinearMap.congr_fun
      ((h.tracePairing S g f).apply_symm_toPerfPair_self ((homBasis h f g).coord i)) a).symm
  conv_rhs => rw [hc]
  simp only [contraction, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Two contractions commute. -/
theorem contraction_comm {A' X' : B} (f' g' : A' ⟶ X')
    (Φ : (f ⟶ g) → (g ⟶ f) → (f' ⟶ g') → (g' ⟶ f') → k) :
    contraction h S f g (fun a c => contraction h S f' g' (Φ a c)) =
      contraction h S f' g' (fun a' c' => contraction h S f g fun a c => Φ a c a' c') :=
  Finset.sum_comm

variable {A' X' : B} {f' g' : A' ⟶ X'}

/-- The contraction follows linear equivalences that keep the trace pairing. -/
theorem contraction_congr (u : (f ⟶ g) ≃ₗ[k] (f' ⟶ g')) (v : (g ⟶ f) ≃ₗ[k] (g' ⟶ f'))
    (huv : ∀ a c, h.tracePairing S g' f' (v c) (u a) = h.tracePairing S g f c a)
    (Φ : (f' ⟶ g') →ₗ[k] (g' ⟶ f') →ₗ[k] k) :
    contraction h S f' g' (fun a c => Φ a c) =
      contraction h S f g (fun a c => Φ (u a) (v c)) := by
  have := h.isPerfPair_tracePairing S g f
  refine contraction_eq_sum h S f' g' ((homBasis h f g).map u)
    (fun i => v (homDual h S f g i)) (fun i a => ?_) Φ
  rw [← u.apply_symm_apply a, huv, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun
    ((h.tracePairing S g f).apply_symm_toPerfPair_self ((homBasis h f g).coord i)) _

variable {f₁ g₁ : A ⟶ X}

/-- The contraction follows isomorphisms of the two 1-morphisms. -/
theorem contraction_iso (i : f ≅ f₁) (j : g ≅ g₁) (Φ : (f₁ ⟶ g₁) →ₗ[k] (g₁ ⟶ f₁) →ₗ[k] k) :
    contraction h S f₁ g₁ (fun a c => Φ a c) =
      contraction h S f g (fun a c => Φ (i.inv ≫ a ≫ j.hom) (j.inv ≫ c ≫ i.hom)) := by
  refine contraction_congr h S f g (Linear.homCongr k i j) (Linear.homCongr k j i)
    (fun a c => ?_) Φ |>.trans ?_
  · simp only [Linear.homCongr_apply]
    change h.endUnitEquiv (S.backTrace (((i.inv ≫ a) ≫ j.hom) ≫ (j.inv ≫ c) ≫ i.hom)) =
      h.endUnitEquiv (S.backTrace (a ≫ c))
    have e : ∀ u : f ⟶ f, S.backTrace (i.inv ≫ u ≫ i.hom) = S.backTrace u := fun u =>
      (S.backTrace_comp_comm i.inv (u ≫ i.hom)).trans (by simp)
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact congrArg h.endUnitEquiv ((congrArg S.backTrace (by simp only [Category.assoc])).trans
      (e (a ≫ c)))
  · simp [Linear.homCongr_apply]

end Contraction

omit [IsAlgClosed k] in
include h in
/-- Complete families of simple objects exist. -/
theorem nonempty_objectFamily : Nonempty (ObjectFamily B) := by
  have := h.finite_simple
  let r := fun X Y : {X : B // IsSimple X} => Nonempty (Bicategory.Equivalence X.1 Y.1)
  have hr : ∀ q : Quot r, Quot.mk r q.out = q := Quot.out_eq
  have hequiv : ∀ {X Y}, Quot.mk r X = Quot.mk r Y → r X Y := fun e =>
    (equivalence_nonempty_equivalence (fun X : {X : B // IsSimple X} => X.1)).eqvGen_iff.1
      (Quot.eqvGen_exact e)
  let e := (Finite.equivFin (Quot r)).symm
  refine ⟨⟨_, fun i => (e i).out.1, fun i => (e i).out.2, fun i j hij => e.injective ?_,
    fun A hA => ⟨e.symm (Quot.mk r ⟨A, hA⟩), ?_⟩⟩⟩
  · rw [← hr (e i), ← hr (e j)]
    exact Quot.sound hij
  · simp only [Equiv.apply_symm_apply]
    exact hequiv (X := ⟨A, hA⟩) (hr _).symm

omit [IsAlgClosed k] in
include h in
/-- Complete families of simple 1-morphisms exist. -/
theorem nonempty_homFamily (A X : B) : Nonempty (HomFamily A X) := by
  have := (h.isFiniteSemisimpleCategory A X).finite_simpleClasses
  let e := (Finite.equivFin {x : Quotient (isIsomorphicSetoid (A ⟶ X)) // Simple x.out}).symm
  refine ⟨⟨_, fun i => (e i).1.out, fun i => (e i).2, fun i j hij => e.injective ?_,
    fun f hf => ?_⟩⟩
  · refine Subtype.ext ?_
    rw [← Quotient.out_eq (e i).1, ← Quotient.out_eq (e j).1]
    exact Quotient.sound hij
  · obtain ⟨a⟩ : Nonempty ((Quotient.mk (isIsomorphicSetoid (A ⟶ X)) f).out ≅ f) :=
      Quotient.mk_out (s := isIsomorphicSetoid (A ⟶ X)) f
    refine ⟨e.symm ⟨_, Simple.of_iso a⟩, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact ⟨a.symm⟩

omit [IsAlgClosed k] in
include h in
/-- A simple 1-morphism is a member of some complete family. -/
theorem exists_homFamily_hom_eq {A X : B} (f : A ⟶ X) [Simple f] :
    ∃ (R : HomFamily A X) (i : Fin R.card), R.hom i = f := by
  obtain ⟨R⟩ := nonempty_homFamily h A X
  obtain ⟨i, ⟨e⟩⟩ := R.exists_iso f inferInstance
  classical
  have hR : ∀ j, Nonempty (R.hom j ≅ Function.update R.hom i f j) := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      exact ⟨e.symm⟩
    · rw [Function.update_of_ne hj]
      exact ⟨Iso.refl _⟩
  refine ⟨⟨R.card, Function.update R.hom i f, fun j => ?_, fun j l hjl => ?_,
    fun g hg => ?_⟩, i, Function.update_self ..⟩
  · have := R.simple j
    exact Simple.of_iso (hR j).some.symm
  · exact R.eq_of_iso j l ⟨(hR j).some ≪≫ hjl.some ≪≫ (hR l).some.symm⟩
  · obtain ⟨j, ⟨a⟩⟩ := R.exists_iso g hg
    exact ⟨j, ⟨a ≪≫ (hR j).some⟩⟩

omit [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)] in
/-- Sums over two complete families of objects of summands that agree on equivalent members. -/
theorem ObjectFamily.sum_eq {R : Type*} [AddCommMonoid R] (E E' : ObjectFamily B)
    (F : Fin E.card → R) (F' : Fin E'.card → R)
    (hF : ∀ i j, Nonempty (Bicategory.Equivalence (E.obj i) (E'.obj j)) → F i = F' j) :
    ∑ i, F i = ∑ j, F' j := by
  choose σ hσ using fun i => E'.exists_equivalence (E.obj i) (E.isSimple i)
  refine Fintype.sum_bijective σ ⟨fun i j hij => E.eq_of_equivalence i j ?_, fun j => ?_⟩ F F'
    fun i => hF i _ (hσ i)
  · exact nonempty_equivalence_trans (hσ i) (hij ▸ nonempty_equivalence_symm (hσ j))
  · obtain ⟨i, hi⟩ := E.exists_equivalence (E'.obj j) (E'.isSimple j)
    exact ⟨i, (E'.eq_of_equivalence _ _ (nonempty_equivalence_trans hi (hσ i))).symm⟩

omit [Bicategory.Strict B] in
/-- Sums over two complete families of 1-morphisms of summands that agree on isomorphic
members. -/
theorem HomFamily.sum_eq {R : Type*} [AddCommMonoid R] {A X : B} (E E' : HomFamily A X)
    (F : Fin E.card → R) (F' : Fin E'.card → R)
    (hF : ∀ i j, Nonempty (E.hom i ≅ E'.hom j) → F i = F' j) : ∑ i, F i = ∑ j, F' j := by
  choose σ hσ using fun i => E'.exists_iso (E.hom i) (E.simple i)
  refine Fintype.sum_bijective σ ⟨fun i j hij => E.eq_of_iso i j ?_, fun j => ?_⟩ F F'
    fun i => hF i _ (hσ i)
  · exact ⟨(hσ i).some ≪≫ eqToIso (by rw [hij]) ≪≫ (hσ j).some.symm⟩
  · obtain ⟨i, ⟨hi⟩⟩ := E.exists_iso (E'.hom j) (E'.simple j)
    exact ⟨i, (E'.eq_of_iso _ _ ⟨hi ≪≫ (hσ i).some⟩).symm⟩

end DouglasReutter.Moves
