/-
Tests for associated bundles.
-/
import Canon.ClassicalLanglands.AssociatedBundle
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.Invariant
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedTrivial
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorExact
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.LanglandsStatement.RhoTorsor.TrivialTorsor
import Canon.Lemmas.FurtherNotions.AssociatedBundle.Tensor
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for associated bundles

The group `G` acting on itself by right translation is the trivial torsor over a point. For a
character `h` of `G` with inverse `h'` the function `h'` is a section of the associated line
bundle and `h` is one only if `h * h = 1`. For any representation `V` of an affine group the
sections over the point are the functions `x ↦ x⁻¹ v`, so the fibre is `V`, and the functor is
faithful there. Over any base, a representation with the trivial action gives `O ⊗ V` on every
torsor, and sections restrict and are multiplied as functions on the torsor.

For a torsor over any base the functor takes a representation to a vector bundle of the same rank,
short exact sequences to short exact sequences and, by the product of functions on the torsor,
tensor products to tensor products.
-/

namespace ClassicalLanglands.AssociatedBundleSanity

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct AlgebraicGeometry Coalgebra

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [Bialgebra k H]

/-- The structure morphism of the group. -/
abbrev groupStr : Spec (CommRingCat.of H) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k H))

/-- The product of the group with itself, as the spectrum of `H ⊗ H`. -/
def squareIso : pullback (groupStr k H ≫ 𝟙 _) (groupStr k H) ≅ Spec (.of (H ⊗[k] H)) :=
  pullback.congrHom (Category.comp_id _) rfl ≪≫ pullbackSpecIso k H H

/-- The group acting on itself by multiplication on the right. -/
def mulAct : pullback (groupStr k H ≫ 𝟙 _) (groupStr k H) ⟶ Spec (CommRingCat.of H) :=
  (squareIso k H).hom ≫ Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom k H).toRingHom)

lemma squareIso_inv_fst : (squareIso k H).inv ≫ pullback.fst _ _ =
    Spec.map (CommRingCat.ofHom (algebraMap H (H ⊗[k] H))) := by
  simp only [squareIso, Iso.trans_inv, pullback.congrHom_inv, Category.assoc, pullback.lift_fst]
  simp

lemma squareIso_inv_snd : (squareIso k H).inv ≫ pullback.snd _ _ =
    Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) := by
  simp only [squareIso, Iso.trans_inv, pullback.congrHom_inv, Category.assoc, pullback.lift_snd]
  simp

/-- Multiplication commutes with the projections to the point. -/
theorem mulAct_str : mulAct k H ≫ groupStr k H = pullback.fst _ _ ≫ groupStr k H := by
  rw [← cancel_epi (squareIso k H).inv, mulAct, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, squareIso_inv_fst, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext r
  exact (AlgHom.commutes (Bialgebra.comulAlgHom k H) r).trans rfl

/-- The sections over the point of the bundle of a representation on the group itself. -/
abbrev pointSections (V : FDComod.{u, u} k H) :=
  equivariantSections (𝟙 _) (groupStr k H) (mulAct k H) (mulAct_str k H) V ⊤

/-- A function on the group. -/
def fn (a : H) : totalSections (𝟙 _) (groupStr k H) ⊤ :=
  (Scheme.ΓSpecIso (CommRingCat.of H)).inv.hom a

/-- A function on the square of the group, in `H ⊗ H`. -/
def squareFn : productSections (H := H) (𝟙 _) (groupStr k H) ⊤ →+* H ⊗[k] H :=
  ((squareIso k H).inv.appTop ≫ (Scheme.ΓSpecIso (.of (H ⊗[k] H))).hom).hom

lemma squareFn_apply (g : pullback (groupStr k H ≫ 𝟙 _) (groupStr k H) ⟶ Spec (.of H))
    (φ : H →+* H ⊗[k] H) (hφ : (squareIso k H).inv ≫ g = Spec.map (CommRingCat.ofHom φ)) (a : H) :
    squareFn k H ((g.appTop).hom ((Scheme.ΓSpecIso (.of H)).inv.hom a)) = φ a := by
  have e : (Scheme.ΓSpecIso (.of H)).inv ≫ g.appTop ≫ (squareIso k H).inv.appTop ≫
      (Scheme.ΓSpecIso (.of (H ⊗[k] H))).hom = CommRingCat.ofHom φ := by
    rw [← Category.assoc g.appTop, ← Scheme.Hom.comp_appTop, hφ, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
  exact congrArg (fun t => t.hom a) e

lemma squareFn_projMap (a : H) :
    squareFn k H (projMap (𝟙 _) (groupStr k H) ⊤ (fn k H a)) = a ⊗ₜ 1 := by
  refine Eq.trans ?_ (squareFn_apply k H (pullback.fst _ _) _ (squareIso_inv_fst k H) a)
  refine congrArg (squareFn k H) ?_
  exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.Hom.app_eq_appLE (U := ⊤) _))
    ((Scheme.ΓSpecIso (.of H)).inv.hom a)).symm

lemma squareFn_actMap (a : H) :
    squareFn k H (actMap (𝟙 _) (groupStr k H) (mulAct k H) (mulAct_str k H) ⊤ (fn k H a)) =
      comul a := by
  refine Eq.trans ?_ (squareFn_apply k H (mulAct k H) (Bialgebra.comulAlgHom k H).toRingHom
    (by simp [mulAct]) a)
  refine congrArg (squareFn k H) ?_
  exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.Hom.app_eq_appLE (U := ⊤) _))
    ((Scheme.ΓSpecIso (.of H)).inv.hom a)).symm

lemma squareFn_groupMap (a : H) :
    squareFn k H (groupMap (𝟙 _) (groupStr k H) ⊤ a) = 1 ⊗ₜ a := by
  refine Eq.trans ?_ (squareFn_apply k H (pullback.snd _ _) _ (squareIso_inv_snd k H) a)
  refine congrArg (squareFn k H) ?_
  exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.Hom.app_eq_appLE (U := ⊤)
    (pullback.snd (groupStr k H ≫ 𝟙 _) (groupStr k H))))
    ((Scheme.ΓSpecIso (.of H)).inv.hom a)).symm

lemma squareFn_injective : Function.Injective (squareFn k H) := by
  have : IsIso (squareIso k H).inv.appTop :=
    inferInstanceAs (IsIso (Scheme.Γ.map (squareIso k H).inv.op))
  exact (ConcreteCategory.bijective_of_isIso
    ((squareIso k H).inv.appTop ≫ (Scheme.ΓSpecIso (.of (H ⊗[k] H))).hom)).1

variable {k H}

/-- The representation on a line through a group-like element `h`. -/
def line (h : H) (hh : IsGroupLikeElem k h) : FDComod.{u, u} k H where
  carrier := k
  coact := (TensorProduct.mk k k H).flip h
  coassoc := by
    apply LinearMap.ext_ring
    simp [hh.comul_eq_tmul_self]
  counit := by
    apply LinearMap.ext_ring
    simp [hh.counit_eq_one]

/-- The basis vector of the line. -/
def lineOne (h : H) (hh : IsGroupLikeElem k h) : (line h hh).carrier := (1 : k)

/-- The coordinate on the line. -/
def lineCoord (h : H) (hh : IsGroupLikeElem k h) (M : Type u) [AddCommGroup M] [Module k M] :
    M ⊗[k] (line h hh).carrier ≃ₗ[k] M :=
  TensorProduct.rid k M

lemma lineCoord_tmul (h : H) (hh : IsGroupLikeElem k h) (M : Type u) [AddCommGroup M]
    [Module k M] (m : M) : lineCoord h hh M (m ⊗ₜ lineOne h hh) = m :=
  (TensorProduct.rid_tmul m (1 : k)).trans (one_smul k m)

lemma line_mem_iff (h a : H) (hh : IsGroupLikeElem k h) :
    fn k H a ⊗ₜ lineOne h hh ∈ pointSections k H (line h hh) ↔
      a ⊗ₜ[k] (1 : H) = comul a * (1 ⊗ₜ[k] h) := by
  change constTwist (𝟙 _) (groupStr k H) (line h hh) ⊤ _ =
    actTwist (𝟙 _) (groupStr k H) (mulAct k H) (mulAct_str k H) (line h hh) ⊤ _ ↔ _
  have e : evalCoact (𝟙 _) (groupStr k H) (line h hh) ⊤ (lineOne h hh) =
      groupMap (𝟙 _) (groupStr k H) ⊤ h ⊗ₜ lineOne h hh := rfl
  rw [actTwist_tmul, e, TensorProduct.smul_tmul', smul_eq_mul, constTwist,
    LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
    ← (lineCoord h hh _).injective.eq_iff, lineCoord_tmul, lineCoord_tmul,
    ← (squareFn_injective k H).eq_iff, map_mul, squareFn_projMap, squareFn_actMap,
    squareFn_groupMap]

/-- The inverse character is a section of the line bundle of a character. -/
theorem inverse_mem (h h' : H) (hh : IsGroupLikeElem k h) (hh' : IsGroupLikeElem k h')
    (e : h' * h = 1) : fn k H h' ⊗ₜ lineOne h hh ∈ pointSections k H (line h hh) := by
  rw [line_mem_iff, hh'.comul_eq_tmul_self, Algebra.TensorProduct.tmul_mul_tmul, e, mul_one]

/-- A character is a section of its own line bundle only if its square is one. -/
theorem sq_eq_one_of_mem (h : H) (hh : IsGroupLikeElem k h)
    (hm : fn k H h ⊗ₜ lineOne h hh ∈ pointSections k H (line h hh)) : h * h = 1 := by
  rw [line_mem_iff, hh.comul_eq_tmul_self, Algebra.TensorProduct.tmul_mul_tmul, mul_one] at hm
  have := congrArg (fun x => TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H x)) hm
  simpa [hh.counit_eq_one] using this.symm

/-- The sections of the line bundle of a character on the trivial torsor over a point form the
line through the inverse character, as the fibre `{p} × k` of `G ×ᴳ k` over the point is. -/
theorem line_sections_eq (h h' a : H) (hh : IsGroupLikeElem k h) (hh' : IsGroupLikeElem k h')
    (e : h' * h = 1) :
    fn k H a ⊗ₜ lineOne h hh ∈ pointSections k H (line h hh) ↔ ∃ c : k, a = c • h' := by
  refine ⟨fun hm => ⟨counit a, ?_⟩, ?_⟩
  · rw [line_mem_iff] at hm
    have h1 := congrArg ((TensorProduct.lid k H).toLinearMap ∘ₗ (Coalgebra.counit (R := k)).rTensor H) hm
    have key : ∀ z : H ⊗[k] H,
        TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H (z * (1 ⊗ₜ[k] h))) =
          TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H z) * h := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [Algebra.smul_mul_assoc]
      | add x y hx hy => simp [add_mul, map_add, hx, hy]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul, key, Coalgebra.rTensor_counit_comul, one_smul] at h1
    calc a = h' * (a * h) := by rw [mul_comm a, ← mul_assoc, e, one_mul]
      _ = counit a • h' := by rw [← h1, Algebra.mul_smul_comm, mul_one]
  · rintro ⟨c, rfl⟩
    rw [line_mem_iff, map_smul, hh'.comul_eq_tmul_self, Algebra.smul_mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, e, mul_one, TensorProduct.smul_tmul']

/-- The characters of the multiplicative group are group-like. -/
theorem isGroupLikeElem_T (n : ℤ) :
    IsGroupLikeElem k (LaurentPolynomial.T n : LaurentPolynomial k) :=
  AddMonoidAlgebra.isGroupLikeElem_single_one n

/-- The bundle of the standard character of the multiplicative group on the trivial torsor over a
point has the inverse character among its sections and not the character itself. -/
theorem multiplicativeGroup :
    (¬ ∃ s : Γ(associatedBundle (𝟙 _) (groupStr k (LaurentPolynomial k)) (mulAct k _)
        (mulAct_str k _) (line _ (isGroupLikeElem_T 1)), ⊤),
      Subtype.val (p := fun x => x ∈ pointSections k _ (line _ (isGroupLikeElem_T 1))) s =
        fn k _ (LaurentPolynomial.T 1) ⊗ₜ lineOne _ (isGroupLikeElem_T 1)) ∧
    ∃ s : Γ(associatedBundle (𝟙 _) (groupStr k (LaurentPolynomial k)) (mulAct k _)
        (mulAct_str k _) (line _ (isGroupLikeElem_T 1)), ⊤),
      Subtype.val (p := fun x => x ∈ pointSections k _ (line _ (isGroupLikeElem_T 1))) s =
        fn k _ (LaurentPolynomial.T (-1)) ⊗ₜ lineOne _ (isGroupLikeElem_T 1) := by
  refine ⟨?_, ⟨⟨_, inverse_mem _ _ _ (isGroupLikeElem_T (-1)) (by
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero])⟩, rfl⟩⟩
  rintro ⟨s, hs⟩
  have h := sq_eq_one_of_mem _ (isGroupLikeElem_T 1)
    ((congrArg (· ∈ pointSections k _ (line _ (isGroupLikeElem_T 1))) hs).mp s.2)
  rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_zero] at h
  exact absurd (AddMonoidAlgebra.single_left_injective (one_ne_zero (α := k)) h) (by norm_num)

/-- The bundle of the standard character of the multiplicative group on the trivial torsor over a
point has a non-zero section. -/
theorem multiplicativeGroup_nontrivial :
    Nontrivial Γ(associatedBundle (𝟙 _) (groupStr k (LaurentPolynomial k)) (mulAct k _)
      (mulAct_str k _) (line _ (isGroupLikeElem_T 1)), ⊤) := by
  obtain ⟨s, hs⟩ := (multiplicativeGroup (k := k)).2
  refine ⟨s, 0, fun h => ?_⟩
  rw [h] at hs
  have e := (congrArg (lineCoord _ (isGroupLikeElem_T 1) _) hs).trans (lineCoord_tmul _ _ _ _)
  have e' := ((map_zero (lineCoord _ (isGroupLikeElem_T 1) _)).symm.trans e).trans rfl
  have e'' := congrArg (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial k))).hom.hom e'
  refine (LaurentPolynomial.isUnit_T (R := k) (-1)).ne_zero ?_
  refine Eq.trans ?_ ((e''.symm).trans (map_zero _))
  simp [fn]

/-- The associated line bundle of a character on the trivial torsor over a point has the inverse
character among its global sections, and its sections of that form are its multiples. -/
theorem associatedBundle_line (h h' : H) (hh : IsGroupLikeElem k h) (hh' : IsGroupLikeElem k h')
    (e : h' * h = 1) :
    (∃ s : Γ(associatedBundle (𝟙 _) (groupStr k H) (mulAct k H) (mulAct_str k H) (line h hh), ⊤),
      Subtype.val (p := fun x => x ∈ pointSections k H (line h hh)) s =
        fn k H h' ⊗ₜ lineOne h hh) ∧
    ∀ (s : Γ(associatedBundle (𝟙 _) (groupStr k H) (mulAct k H) (mulAct_str k H) (line h hh), ⊤))
      (a : H), Subtype.val (p := fun x => x ∈ pointSections k H (line h hh)) s =
        fn k H a ⊗ₜ lineOne h hh → ∃ c : k, a = c • h' :=
  ⟨⟨⟨_, inverse_mem h h' hh hh' e⟩, rfl⟩, fun s a hs =>
    (line_sections_eq h h' a hh hh' e).1
      ((congrArg (· ∈ pointSections k H (line h hh)) hs).mp s.2)⟩

/-- The functor sends a multiple of the identity of a representation to the same multiple of
each equivariant section. -/
theorem associatedBundleFunctor_map_smul (c : k) (V : FDComod.{u, u} k H)
    (s : Γ(associatedBundle (𝟙 _) (groupStr k H) (mulAct k H) (mulAct_str k H) V, ⊤)) :
    Subtype.val (p := fun x => x ∈ pointSections k H V)
      (((associatedBundleFunctor (𝟙 _) (groupStr k H) (mulAct k H) (mulAct_str k H)).map
        (c • 𝟙 V)).app ⊤ s) =
      c • Subtype.val (p := fun x => x ∈ pointSections k H V) s := by
  change (FDComod.Hom.toLinearMap (c • 𝟙 V)).lTensor _ s.1 = _
  rw [FDComod.toLinearMap_smul, FDComod.toLinearMap_id, LinearMap.lTensor_smul,
    LinearMap.lTensor_id]
  rfl

section Base

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π) (V : FDComod.{u, u} k H)

/-- On a torsor over any base the bundle of a representation with the trivial action is `O ⊗ V`:
one copy of the structure sheaf for each vector of a basis. -/
theorem associatedBundle_trivialRepresentation [Flat π] [Surjective π]
    [LocallyOfFinitePresentation π] (hpb : IsPullback α (pullback.fst _ _) π π)
    (htriv : ∀ v : V, V.coact v = v ⊗ₜ[k] (1 : H)) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k V) :
    Nonempty ((⨁ fun _ : ι => Scheme.Modules.structureModule Y) ≅
      associatedBundle f π α hα V) :=
  ⟨SquareRoot.trivialIso f π α hα htriv
    (fun _ _ ha => existsUnique_app_eq_of_projMap_eq_actMap f π α hα hpb ha) b⟩

/-- A function on the base multiplies a section by its pullback to the torsor. -/
theorem associatedBundle_smul_val (U : Y.Opens) (r : Γ(Y, U))
    (s : Γ(associatedBundle f π α hα V, U)) :
    Subtype.val (p := fun x => x ∈ equivariantSections f π α hα V U) (r • s) =
      (show totalSections f π U from (π.app U).hom r) •
        Subtype.val (p := fun x => x ∈ equivariantSections f π α hα V U) s :=
  rfl

/-- A section restricts to a smaller open by restricting its functions on the torsor. -/
theorem associatedBundle_map_val {U U' : Y.Opens} (i : U' ⟶ U) (a : totalSections f π U) (v : V)
    (s : Γ(associatedBundle f π α hα V, U))
    (hs : Subtype.val (p := fun x => x ∈ equivariantSections f π α hα V U) s = a ⊗ₜ v) :
    Subtype.val (p := fun x => x ∈ equivariantSections f π α hα V U')
        ((associatedBundle f π α hα V).presheaf.map i.op s) =
      (show totalSections f π U' from (P.presheaf.map ((Opens.map π.base).map i).op).hom a) ⊗ₜ v := by
  refine (congrArg ((totalRes f π i.le).toLinearMap.rTensor V) hs).trans ?_
  rw [LinearMap.rTensor_tmul]
  exact congrArg (· ⊗ₜ[k] v) (totalRes_eq_map f π i.le a)

/-- On the trivial torsor `Y × T` of a torus over any base the bundle of a character, trivial or
not, is the structure sheaf `O ⊗ k`. -/
theorem associatedBundle_character_trivialTorsor {k : Type u} [Field k] {M : Type u}
    [AddCommGroup M] [Module.Finite ℤ M] (Y : Over (Spec (CommRingCat.of k))) (χ : M) :
    Nonempty (associatedBundle Y.hom (SchemeTorsor.trivial (SplitTorus.scheme k M) Y).proj.left
        (SchemeTorsor.trivial (SplitTorus.scheme k M) Y).schemeAct
        (SchemeTorsor.trivial (SplitTorus.scheme k M) Y).schemeAct_proj
        (FDComod.character k χ) ≅
      Scheme.Modules.structureModule Y.left) :=
  SplitTorus.nonempty_trivial_line_iso Y χ

end Base

section Fibre

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {d : ℕ}

lemma fn_surjective (z : totalSections (𝟙 _) (groupStr k H) ⊤) : ∃ a, fn k H a = z :=
  (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of H)).inv).2 z

lemma fn_smul (r : k) (a : H) : fn k H (r • a) = r • fn k H a := by
  have h : fn k H (algebraMap k H r) =
      algebraMap k (totalSections (𝟙 _) (groupStr k H) ⊤) r := by
    refine Eq.trans ((toSpecSections (k := k) H).commutes r) ?_
    exact (AlgHom.commutes (overMap (z := groupStr k H)
      (z' := groupStr k H ≫ 𝟙 (Spec (CommRingCat.of k))) (𝟙 _) (by simp) (W := ⊤)
      (W' := groupStr k H ⁻¹ᵁ ⊤) le_top) r).symm.trans (by rfl)
  rw [Algebra.smul_def, Algebra.smul_def, ← h]
  exact map_mul (Scheme.ΓSpecIso (CommRingCat.of H)).inv.hom _ _

lemma exists_coords (V : FDComod.{u, u} k H) (b : Module.Basis (Fin d) k V)
    (t : totalSections (𝟙 _) (groupStr k H) ⊤ ⊗[k] V) :
    ∃ a : Fin d → H, t = ∑ l, fn k H (a l) ⊗ₜ b l := by
  classical
  choose a ha using fn_surjective (k := k) (H := H)
  refine ⟨fun l => a (TensorProduct.equivFinsuppOfBasisRight b t l), ?_⟩
  simp only [ha]
  refine (LinearEquiv.symm_apply_apply (TensorProduct.equivFinsuppOfBasisRight b) t).symm.trans ?_
  rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum_fintype _ _ (by simp)]

lemma sum_mem_iff (V : FDComod.{u, u} k H) (b : Module.Basis (Fin d) k V) (a : Fin d → H) :
    ∑ l, fn k H (a l) ⊗ₜ b l ∈ pointSections k H V ↔
      ∀ l, a l ⊗ₜ[k] (1 : H) = ∑ j, comul (a j) * (1 ⊗ₜ[k] FDComod.coeff V b l j) := by
  classical
  change constTwist (𝟙 _) (groupStr k H) V ⊤ _ =
    actTwist (𝟙 _) (groupStr k H) (mulAct k H) (mulAct_str k H) V ⊤ _ ↔ _
  have e : ∀ j, evalCoact (𝟙 _) (groupStr k H) V ⊤ (b j) =
      ∑ l, groupMap (𝟙 _) (groupStr k H) ⊤ (FDComod.coeff V b l j) ⊗ₜ b l := fun j => by
    simp [evalCoact, FDComod.coact_basis V b j]
  rw [← (TensorProduct.equivFinsuppOfBasisRight b).injective.eq_iff, DFunLike.ext_iff]
  refine forall_congr' fun l => ?_
  simp only [constTwist, map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, actTwist_tmul,
    e, Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul, Finsupp.coe_finsetSum,
    Finset.sum_apply, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← (squareFn_injective k H).eq_iff]
  simp only [map_sum, map_mul, squareFn_projMap, squareFn_actMap, squareFn_groupMap]

/-- The sections over the point of the bundle of a representation `V` on the trivial torsor are
the functions `x ↦ x⁻¹ v`: in a basis of `V` with matrix of coefficients `g`, the combinations of
the columns of the antipode of `g`. -/
theorem associatedBundle_fibre (V : FDComod.{u, u} k H) (b : Module.Basis (Fin d) k V)
    (a : Fin d → H) :
    (∃ s : Γ(associatedBundle (𝟙 _) (groupStr k H) (mulAct k H) (mulAct_str k H) V, ⊤),
      Subtype.val (p := fun x => x ∈ pointSections k H V) s = ∑ l, fn k H (a l) ⊗ₜ b l) ↔
    ∃ v : Fin d → k,
      ∀ l, a l = ∑ j, v j • HopfAlgebra.antipode k (FDComod.coeff V b l j) := by
  classical
  have hc := FDComod.isComatrix_coeff V b
  refine Iff.trans ⟨fun ⟨s, hs⟩ => (congrArg (· ∈ pointSections k H V) hs).mp s.2,
    fun hm => ⟨⟨_, hm⟩, rfl⟩⟩ ?_
  refine (sum_mem_iff V b a).trans ?_
  constructor
  · intro hm
    refine ⟨fun j => counit (R := k) (a j), fun i => ?_⟩
    let E : H ⊗[k] H →ₐ[k] H := (Algebra.TensorProduct.lid k H).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H))
    have hE : ∀ x, E (comul x) = x := fun x => by
      have : ∀ z : H ⊗[k] H, E z = TensorProduct.lid k H ((counit (R := k)).rTensor H z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => simp [E]
        | add x y hx hy => simp only [map_add, hx, hy]
      rw [this, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
    have h1 : ∀ l, counit (R := k) (a l) • (1 : H) = ∑ j, a j * FDComod.coeff V b l j := by
      intro l
      have h := congrArg E (hm l)
      simp only [map_sum, map_mul, hE] at h
      simpa [E] using h
    calc a i = ∑ j, a j * ∑ l, HopfAlgebra.antipode k (FDComod.coeff V b i l) *
          FDComod.coeff V b l j := by simp [hc.sum_antipode_mul]
      _ = ∑ l, HopfAlgebra.antipode k (FDComod.coeff V b i l) *
          ∑ j, a j * FDComod.coeff V b l j := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
      _ = _ := Finset.sum_congr rfl fun l _ => by rw [← h1, mul_smul_comm, mul_one]
  · rintro ⟨v, hv⟩ l
    simp only [hv, map_sum, map_smul, hc.transpose_antipode.1, Finset.sum_mul,
      Algebra.smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.sum_tmul,
      Finset.smul_sum, ← TensorProduct.smul_tmul']
    rw [Finset.sum_comm (γ := Fin d)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (γ := Fin d)]
    simp only [← Finset.smul_sum, ← TensorProduct.tmul_sum,
      mul_comm _ (FDComod.coeff V b l _), hc.sum_mul_antipode]
    simp [TensorProduct.tmul_ite]

/-- The fibre of the bundle at the point is `V`: every section over the point is `x ↦ x⁻¹ v` for
exactly one vector `v`, given here by its coordinates. -/
theorem associatedBundle_existsUnique (V : FDComod.{u, u} k H) (b : Module.Basis (Fin d) k V)
    (s : Γ(associatedBundle (𝟙 _) (groupStr k H) (mulAct k H) (mulAct_str k H) V, ⊤)) :
    ∃! v : Fin d → k, Subtype.val (p := fun x => x ∈ pointSections k H V) s =
      ∑ l, fn k H (∑ j, v j • HopfAlgebra.antipode k (FDComod.coeff V b l j)) ⊗ₜ b l := by
  classical
  obtain ⟨a, ha⟩ := exists_coords V b (Subtype.val (p := fun x => x ∈ pointSections k H V) s)
  obtain ⟨v, hv⟩ := (associatedBundle_fibre V b a).1 ⟨s, ha⟩
  refine ⟨v, by simp only [← hv]; exact ha, fun w hw => ?_⟩
  have e : ∀ l, ∑ j, w j • HopfAlgebra.antipode k (FDComod.coeff V b l j) = a l := by
    intro l
    have h := congrArg (fun t => TensorProduct.equivFinsuppOfBasisRight b t l) (hw.symm.trans ha)
    simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at h
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of H)).inv).1 h
  funext j
  have h := congrArg (counit (R := k)) ((e j).trans (hv j))
  simpa [map_sum, (FDComod.isComatrix_coeff V b).2, HopfAlgebra.counit_antipode] using h

/-- On the trivial torsor over a point the functor is faithful. -/
theorem associatedBundleFunctor_faithful :
    (associatedBundleFunctor (𝟙 _) (groupStr k H) (mulAct k H) (mulAct_str k H)).Faithful := by
  classical
  refine ⟨fun {V W} φ ψ h => Subtype.ext ((Module.finBasis k V).ext fun i => ?_)⟩
  let b := Module.finBasis k V
  let c := Module.finBasis k W
  obtain ⟨s, hs⟩ := (associatedBundle_fibre V b
    fun l => HopfAlgebra.antipode k (FDComod.coeff V b l i)).2
      ⟨Pi.single i 1, fun l => by simp [Pi.single_apply]⟩
  have key : ∀ χ : V ⟶ W,
      (Subtype.val (p := fun x => x ∈ pointSections k H W)
        (((associatedBundleFunctor (𝟙 _) (groupStr k H) (mulAct k H) (mulAct_str k H)).map χ).app ⊤
          s)) = ∑ l, fn k H (HopfAlgebra.antipode k (FDComod.coeff V b l i)) ⊗ₜ χ.1 (b l) := by
    intro χ
    change (FDComod.Hom.toLinearMap χ).lTensor _ s.1 = _
    refine (congrArg ((FDComod.Hom.toLinearMap χ).lTensor _) hs).trans ?_
    simp [FDComod.Hom.toLinearMap]
  have h2 := (key φ).symm.trans ((congrArg (fun t => Subtype.val
    (p := fun x => x ∈ pointSections k H W) (t.app ⊤ s)) h).trans (key ψ))
  classical
  refine c.repr.injective (Finsupp.ext fun m => ?_)
  have e : ∀ χ : V ⟶ W, TensorProduct.equivFinsuppOfBasisRight c
      (∑ l, fn k H (HopfAlgebra.antipode k (FDComod.coeff V b l i)) ⊗ₜ χ.1 (b l)) m =
      fn k H (∑ l, c.repr (χ.1 (b l)) m • HopfAlgebra.antipode k (FDComod.coeff V b l i)) := by
    intro χ
    simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, ← fn_smul]
    exact (map_sum (Scheme.ΓSpecIso (CommRingCat.of H)).inv.hom _ _).symm
  have h3 := congrArg (counit (R := k)) ((ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of H)).inv).1 ((e φ).symm.trans ((congrArg (fun t =>
      TensorProduct.equivFinsuppOfBasisRight c t m) h2).trans (e ψ))))
  simpa [(FDComod.isComatrix_coeff V b).2, HopfAlgebra.counit_antipode, map_sum] using h3

end Fibre

section Tensor

open FurtherNotions.AssociatedBundle

/-- Maps of representations take products of sections to products: if `r` is the product of `s` and
`t`, then its image under `φ ⊗ ψ` is the product of the images of `s` and `t`. -/
theorem associatedBundleFunctor_map_product {k : Type u} [Field k] {H : Type u} [CommRing H]
    [Bialgebra k H] {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
    (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
    (hα : α ≫ π = pullback.fst _ _ ≫ π) {V V' W W' : FDComod.{u, u} k H} (φ : V ⟶ V') (ψ : W ⟶ W')
    (U : Y.Opens) (s : Γ(associatedBundle f π α hα V, U)) (t : Γ(associatedBundle f π α hα W, U))
    (r : Γ(associatedBundle f π α hα (V.tensorObj W), U))
    (hr : Subtype.val (p := fun x => x ∈ equivariantSections f π α hα (V.tensorObj W) U) r =
      productValue k (totalSections f π U) V W
        (Subtype.val (p := fun x => x ∈ equivariantSections f π α hα V U) s)
        (Subtype.val (p := fun x => x ∈ equivariantSections f π α hα W U) t)) :
    Subtype.val (p := fun x => x ∈ equivariantSections f π α hα (V'.tensorObj W') U)
        (((associatedBundleFunctor f π α hα).map (FDComod.tensorHom φ ψ)).app U r) =
      productValue k (totalSections f π U) V' W'
        (Subtype.val (p := fun x => x ∈ equivariantSections f π α hα V' U)
          (((associatedBundleFunctor f π α hα).map φ).app U s))
        (Subtype.val (p := fun x => x ∈ equivariantSections f π α hα W' U)
          (((associatedBundleFunctor f π α hα).map ψ).app U t)) := by
  refine (congrArg ((TensorProduct.map (FDComod.Hom.toLinearMap φ)
    (FDComod.Hom.toLinearMap ψ)).lTensor (totalSections f π U)) hr).trans ?_
  exact lTensor_productValue _ _ _ _

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)

lemma torsorAction : IsTorsorAction Y.hom P.proj.left P.schemeAct P.schemeAct_proj :=
  isTorsorAction_of_schemeTorsor P P.schemeAct rfl P.schemeAct_proj

/-- The associated bundle functor of a torsor. -/
abbrev torsorFunctor : FDComod.{u, u} k H ⥤ Y.left.Modules :=
  associatedBundleFunctor Y.hom P.proj.left P.schemeAct P.schemeAct_proj

/-- The function on a torsor that underlies a section of a bundle. -/
abbrev torsorValue {V : FDComod.{u, u} k H} {U : Y.left.Opens}
    (s : Γ((torsorFunctor P).obj V, U)) : totalSections Y.hom P.proj.left U ⊗[k] V :=
  Subtype.val (p := fun x => x ∈ equivariantSections Y.hom P.proj.left P.schemeAct
    P.schemeAct_proj V U) s

/-- **The functor of a torsor is a tensor functor**: the product of functions on the torsor is an
isomorphism of the tensor product of the bundles of `V` and `W` with the bundle of `V ⊗ W`, natural
in `V` and `W`. -/
theorem associatedBundleFunctor_tensor :
    ∃ μ : ∀ V W : FDComod.{u, u} k H, Scheme.Modules.tensorObj ((torsorFunctor P).obj V)
        ((torsorFunctor P).obj W) ≅ (torsorFunctor P).obj (V.tensorObj W),
      (∀ V W (U : Y.left.Opens) (s : Γ((torsorFunctor P).obj V, U))
        (t : Γ((torsorFunctor P).obj W, U)),
        torsorValue P ((μ V W).hom.app U (Scheme.Modules.tmul s t)) =
          productValue k _ V W (torsorValue P s) (torsorValue P t)) ∧
      ∀ {V V' W W' : FDComod.{u, u} k H} (φ : V ⟶ V') (ψ : W ⟶ W'),
        Scheme.Modules.tensorMap ((torsorFunctor P).map φ) ((torsorFunctor P).map ψ) ≫
            (μ V' W').hom =
          (μ V W).hom ≫ (torsorFunctor P).map (FDComod.tensorHom φ ψ) := by
  have h := isIso_tensorComparison (torsorAction P)
  refine ⟨fun V W => @asIso _ _ _ _ _ (h V W), fun V W U s t => ?_, fun φ ψ => ?_⟩
  · exact congrArg (torsorValue P)
      (tensorComparison_app_tmul Y.hom P.proj.left P.schemeAct P.schemeAct_proj V W s t)
  · exact tensorComparison_naturality _ _ _ _ φ ψ

/-- The sections over `U` of the bundle that a torsor associates with a representation. -/
abbrev TorsorSections (V : FDComod.{u, u} k H) (U : Y.left.Opens) : Type u :=
  Γ((torsorFunctor P).obj V, U)

/-- The product of the functions on a torsor that underlie two sections. -/
abbrev torsorProduct {V W : FDComod.{u, u} k H} {U : Y.left.Opens} (s : TorsorSections P V U)
    (t : TorsorSections P W U) : totalSections Y.hom P.proj.left U ⊗[k] (V ⊗[k] W) :=
  productValue k _ V W (torsorValue P s) (torsorValue P t)

/-- For a torsor, in short: if `r` is the product of `s` and `t`, then its image under `φ ⊗ ψ` is
the product of the images of `s` and `t`. -/
theorem torsorProduct_map {V V' W W' : FDComod.{u, u} k H} (φ : V ⟶ V') (ψ : W ⟶ W')
    {U : Y.left.Opens} (s : TorsorSections P V U) (t : TorsorSections P W U)
    (r : TorsorSections P (V.tensorObj W) U) (hr : torsorValue P r = torsorProduct P s t) :
    torsorValue P (((torsorFunctor P).map (FDComod.tensorHom φ ψ)).app U r) =
      torsorProduct P (((torsorFunctor P).map φ).app U s) (((torsorFunctor P).map ψ).app U t) :=
  associatedBundleFunctor_map_product _ _ _ _ φ ψ U s t r hr

/-- The isomorphisms of the tensor functor in short: they take products to products, and they are
natural. -/
theorem exists_natural_tensorIso :
    ∃ μ : ∀ V W : FDComod.{u, u} k H, Scheme.Modules.tensorObj ((torsorFunctor P).obj V)
        ((torsorFunctor P).obj W) ≅ (torsorFunctor P).obj (V.tensorObj W),
      (∀ V W (U : Y.left.Opens) (s : TorsorSections P V U) (t : TorsorSections P W U),
        torsorValue P ((μ V W).hom.app U (Scheme.Modules.tmul s t)) = torsorProduct P s t) ∧
      ∀ {V V' W W' : FDComod.{u, u} k H} (φ : V ⟶ V') (ψ : W ⟶ W'),
        Scheme.Modules.tensorMap ((torsorFunctor P).map φ) ((torsorFunctor P).map ψ) ≫
            (μ V' W').hom =
          (μ V W).hom ≫ (torsorFunctor P).map (FDComod.tensorHom φ ψ) :=
  associatedBundleFunctor_tensor P

/-- The functor of a torsor is exact. -/
theorem associatedBundleFunctor_shortExact (S : ShortComplex (FDComod.{u, u} k H))
    (hS : S.ShortExact) : (S.map (torsorFunctor P)).ShortExact :=
  (torsorAction P).shortExact_associatedBundle S hS

/-- The functor of a torsor takes a representation to a vector bundle of the same rank. -/
theorem associatedBundleFunctor_rank (V : FDComod.{u, u} k H) :
    Scheme.Modules.IsLocallyFreeOfRank (Module.finrank k V) ((torsorFunctor P).obj V) :=
  (torsorAction P).isLocallyFreeOfRank_associatedBundle V

end Tensor

end

end ClassicalLanglands.AssociatedBundleSanity
