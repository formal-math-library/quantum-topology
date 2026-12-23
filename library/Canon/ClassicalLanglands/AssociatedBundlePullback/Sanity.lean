/-
Tests for pullback of associated bundles.
-/
import Canon.ClassicalLanglands.AssociatedBundlePullback
import Canon.ClassicalLanglands.AssociatedBundle.Sanity
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorBaseChange

/-!
# Tests for the comparison of associated bundles

Along the identity it keeps every section, and along a composite it is the composite of the two
comparisons.  For trivial actions it is the pullback of functions along the map of bases, and along
the left translation of a group by a point `φ` it multiplies the section `h⁻¹` of the line bundle
of a character `h` by `φ (h⁻¹)`; on the multiplicative group translation by `c` gives `c⁻¹`.

It takes products of sections to products. For a map of torsors its adjoint is an isomorphism of the
inverse image of the bundle with the bundle of the inverse image.
-/

namespace ClassicalLanglands.AssociatedBundlePullbackSanity

noncomputable section

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry Coalgebra AssociatedBundleSanity

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
variable {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)

lemma productMap_id : productMap (H := H) f f π π (𝟙 Y) (Category.id_comp f) (𝟙 P)
    (by rw [Category.id_comp, Category.comp_id]) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

/-- Along the identity the comparison keeps every section. -/
theorem associatedBundleComparison_id (V : FDComod.{u, u} k H) (U : Y.Opens)
    (s : equivariantSections f π α hα V U) :
    Subtype.val (p := fun x => x ∈ equivariantSections f π α hα V ((𝟙 Y : Y ⟶ Y) ⁻¹ᵁ U))
      (((associatedBundleComparison f f π π α hα α hα (𝟙 Y) (Category.id_comp f) (𝟙 P)
        (by rw [Category.id_comp, Category.comp_id])
        (by rw [productMap_id, Category.id_comp, Category.comp_id])).app V).app U s) = s.1 := by
  change (totalPullback f f π π (𝟙 Y) (Category.id_comp f) (𝟙 P) _ U).toLinearMap.rTensor V s.1
    = s.1
  generalize s.1 = x
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero ((totalPullback f f π π (𝟙 Y) (Category.id_comp f) (𝟙 P) _ U).toLinearMap.rTensor V)
  | tmul a v =>
    exact congrArg (fun t : totalSections f π U => t ⊗ₜ[k] v) (overMap_id a)
  | add x y hx hy => simp only [map_add, hx, hy]; rfl

variable {Y₁ Y₂ P₁ P₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k)) (f₂ : Y₂ ⟶ Spec (.of k))
  (π₁ : P₁ ⟶ Y₁) (π₂ : P₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Y) (hg₁ : g₁ ≫ f = f₁) (q₁ : P₁ ⟶ P)
  (hq₁ : q₁ ≫ π = π₁ ≫ g₁) (g₂ : Y₂ ⟶ Y₁) (hg₂ : g₂ ≫ f₁ = f₂) (q₂ : P₂ ⟶ P₁)
  (hq₂ : q₂ ≫ π₁ = π₂ ≫ g₂)

/-- Pulling a function back along two maps is pulling it back along the composite. -/
theorem totalPullback_comp (U : Y.Opens) (a : totalSections f π U) :
    totalPullback f₁ f₂ π₁ π₂ g₂ hg₂ q₂ hq₂ (g₁ ⁻¹ᵁ U)
        (totalPullback f f₁ π π₁ g₁ hg₁ q₁ hq₁ U a) =
      totalPullback f f₂ π π₂ (g₂ ≫ g₁) (by rw [Category.assoc, hg₁, hg₂]) (q₂ ≫ q₁)
        (by rw [Category.assoc, hq₁, ← Category.assoc, hq₂, Category.assoc]) U a :=
  overMap_comp _ _ _ _ _ _ a


variable (α₁ : pullback (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P₁)
  (hα₁ : α₁ ≫ π₁ = pullback.fst _ _ ≫ π₁)
  (α₂ : pullback (π₂ ≫ f₂) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P₂)
  (hα₂ : α₂ ≫ π₂ = pullback.fst _ _ ≫ π₂)

/-- Along a composite the comparison is the composite of the two comparisons. -/
theorem associatedBundleComparison_comp
    (he₁ : α₁ ≫ q₁ = productMap f f₁ π π₁ g₁ hg₁ q₁ hq₁ ≫ α)
    (he₂ : α₂ ≫ q₂ = productMap f₁ f₂ π₁ π₂ g₂ hg₂ q₂ hq₂ ≫ α₁)
    (he : α₂ ≫ q₂ ≫ q₁ = productMap f f₂ π π₂ (g₂ ≫ g₁) (by rw [Category.assoc, hg₁, hg₂])
      (q₂ ≫ q₁) (by rw [Category.assoc, hq₁, ← Category.assoc, hq₂, Category.assoc]) ≫ α)
    (V : FDComod.{u, u} k H) (U : Y.Opens) (s : equivariantSections f π α hα V U) :
    Subtype.val (p := fun x => x ∈ equivariantSections f₂ π₂ α₂ hα₂ V (g₂ ⁻¹ᵁ (g₁ ⁻¹ᵁ U)))
        (((associatedBundleComparison f₁ f₂ π₁ π₂ α₁ hα₁ α₂ hα₂ g₂ hg₂ q₂ hq₂ he₂).app V).app
          (g₁ ⁻¹ᵁ U) (((associatedBundleComparison f f₁ π π₁ α hα α₁ hα₁ g₁ hg₁ q₁ hq₁ he₁).app
            V).app U s)) =
      Subtype.val (p := fun x => x ∈ equivariantSections f₂ π₂ α₂ hα₂ V ((g₂ ≫ g₁) ⁻¹ᵁ U))
        (((associatedBundleComparison f f₂ π π₂ α hα α₂ hα₂ (g₂ ≫ g₁)
          (by rw [Category.assoc, hg₁, hg₂]) (q₂ ≫ q₁)
          (by rw [Category.assoc, hq₁, ← Category.assoc, hq₂, Category.assoc]) he).app V).app U
          s) := by
  change (totalPullback f₁ f₂ π₁ π₂ g₂ hg₂ q₂ hq₂ (g₁ ⁻¹ᵁ U)).toLinearMap.rTensor V
      ((totalPullback f f₁ π π₁ g₁ hg₁ q₁ hq₁ U).toLinearMap.rTensor V s.1) =
    (totalPullback f f₂ π π₂ (g₂ ≫ g₁) _ (q₂ ≫ q₁) _ U).toLinearMap.rTensor V s.1
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  congr 2
  exact LinearMap.ext fun a => totalPullback_comp f π f₁ f₂ π₁ π₂ g₁ hg₁ q₁ hq₁ g₂ hg₂ q₂ hq₂ U a

/-- For the trivial action of a group on a scheme the functions, times a fixed vector, are
equivariant. -/
theorem trivialAction_mem (U : Y.Opens) (a : totalSections f (𝟙 Y) U) :
    a ⊗ₜ lineOne (1 : H) IsGroupLikeElem.one ∈ equivariantSections f (𝟙 Y)
      (pullback.fst _ _) rfl (line (1 : H) IsGroupLikeElem.one) U := by
  change constTwist f (𝟙 Y) (line (1 : H) IsGroupLikeElem.one) U _ =
    actTwist f (𝟙 Y) (pullback.fst _ _) rfl (line (1 : H) IsGroupLikeElem.one) U _
  have e : evalCoact f (𝟙 Y) (line (1 : H) IsGroupLikeElem.one) U
      (lineOne (1 : H) IsGroupLikeElem.one) =
      groupMap f (𝟙 Y) U 1 ⊗ₜ lineOne (1 : H) IsGroupLikeElem.one := rfl
  rw [actTwist_tmul, e, map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one, constTwist,
    LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
  rfl

/-- For trivial actions the comparison along a map of bases is the pullback of functions. -/
theorem associatedBundleComparison_trivialAction (g : Y₁ ⟶ Y) (hg : g ≫ f = f₁) (U : Y.Opens)
    (a : totalSections f (𝟙 Y) U) :
    Subtype.val (p := fun x => x ∈ equivariantSections f₁ (𝟙 Y₁) (pullback.fst _ _) rfl
        (line (1 : H) IsGroupLikeElem.one) (g ⁻¹ᵁ U))
      (((associatedBundleComparison f f₁ (𝟙 Y) (𝟙 Y₁) (pullback.fst _ _) rfl (pullback.fst _ _) rfl
        g hg g (by rw [Category.comp_id, Category.id_comp]) (productMap_fst _ _ _ _ _ _ _ _).symm
        ).app (line (1 : H) IsGroupLikeElem.one)).app U ⟨_, trivialAction_mem f U a⟩) =
      (show totalSections f₁ (𝟙 Y₁) (g ⁻¹ᵁ U) from (g.app U).hom a) ⊗ₜ
        lineOne (1 : H) IsGroupLikeElem.one :=
  congrArg (fun t : totalSections f₁ (𝟙 Y₁) (g ⁻¹ᵁ U) =>
      t ⊗ₜ[k] lineOne (1 : H) IsGroupLikeElem.one)
    (totalPullback_app f f₁ (𝟙 Y) (𝟙 Y₁) g hg g (by rw [Category.comp_id, Category.id_comp]) U a)

/-- Left translation of functions by a point `φ` of the group: `a` goes to `p ↦ a (φ · p)`. -/
def translate (φ : H →ₐ[k] k) : H →ₐ[k] H :=
  (Algebra.TensorProduct.lid k H).toAlgHom.comp
    ((Algebra.TensorProduct.map φ (AlgHom.id k H)).comp (Bialgebra.comulAlgHom k H))

lemma comul_translate (φ : H →ₐ[k] k) (a : H) :
    comul (R := k) (translate φ a) =
      Algebra.TensorProduct.map (translate φ) (AlgHom.id k H) (comul a) := by
  have key : ∀ w : (H ⊗[k] H) ⊗[k] H,
      (Algebra.TensorProduct.map ((Algebra.TensorProduct.lid k H).toAlgHom.comp
        (Algebra.TensorProduct.map φ (AlgHom.id k H))) (AlgHom.id k H)) w =
      TensorProduct.lid k (H ⊗[k] H) (φ.toLinearMap.rTensor (H ⊗[k] H)
        (TensorProduct.assoc k H H H w)) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x z =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul x y => simp [TensorProduct.smul_tmul']
  have key' : ∀ z : H ⊗[k] H,
      comul (R := k) (Algebra.TensorProduct.lid k H
        (Algebra.TensorProduct.map φ (AlgHom.id k H) z)) =
      TensorProduct.lid k (H ⊗[k] H) (φ.toLinearMap.rTensor (H ⊗[k] H)
        ((comul (R := k) (A := H)).lTensor H z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp
  have hr : ∀ z : H ⊗[k] H,
      Algebra.TensorProduct.map (translate φ) (AlgHom.id k H) z =
      Algebra.TensorProduct.map ((Algebra.TensorProduct.lid k H).toAlgHom.comp
        (Algebra.TensorProduct.map φ (AlgHom.id k H))) (AlgHom.id k H)
          ((comul (R := k) (A := H)).rTensor H z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [translate]
  rw [hr, key, Coalgebra.coassoc_apply, ← key']
  rfl

/-- Left translation by a point of the group, as a map of schemes. -/
def translation (φ : H →ₐ[k] k) : Spec (CommRingCat.of H) ⟶ Spec (CommRingCat.of H) :=
  Spec.map (CommRingCat.ofHom (translate φ).toRingHom)

lemma translation_str (φ : H →ₐ[k] k) :
    translation φ ≫ groupStr k H = groupStr k H ≫ 𝟙 _ := by
  rw [Category.comp_id, translation, ← Spec.map_comp]
  congr 1
  ext r
  exact (translate φ).commutes r

/-- Left translation commutes with the right action. -/
lemma mulAct_translation (φ : H →ₐ[k] k) :
    mulAct k H ≫ translation φ = productMap (H := H) (𝟙 _) (𝟙 _) (groupStr k H) (groupStr k H)
      (𝟙 _) (Category.id_comp _) (translation φ) (translation_str φ) ≫ mulAct k H := by
  have e : (squareIso k H).inv ≫ productMap (H := H) (𝟙 _) (𝟙 _) (groupStr k H) (groupStr k H)
      (𝟙 _) (Category.id_comp _) (translation φ) (translation_str φ) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map (translate φ) (AlgHom.id k H)).toRingHom) ≫
        (squareIso k H).inv := by
    apply pullback.hom_ext
    · rw [Category.assoc, productMap_fst, ← Category.assoc, squareIso_inv_fst, Category.assoc,
        squareIso_inv_fst, translation, ← Spec.map_comp, ← Spec.map_comp]
      rfl
    · rw [Category.assoc, productMap_snd, squareIso_inv_snd, Category.assoc, squareIso_inv_snd,
        ← Spec.map_comp]
      congr 1
      ext x
      simp
  rw [← cancel_epi (squareIso k H).inv, ← Category.assoc _ (productMap _ _ _ _ _ _ _ _), e,
    Category.assoc, mulAct, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc,
    translation, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a
  exact comul_translate φ a

lemma translate_groupLike (φ : H →ₐ[k] k) (h : H) (hh : IsGroupLikeElem k h) :
    translate φ h = φ h • h := by
  simp [translate, hh.comul_eq_tmul_self]

/-- Along left translation by `φ` the comparison sends the section `h'` of the line bundle of a
character with inverse `h'` to `φ h' • h'`. -/
theorem associatedBundleComparison_translation (φ : H →ₐ[k] k) (h h' : H)
    (hh : IsGroupLikeElem k h) (hh' : IsGroupLikeElem k h') (e : h' * h = 1) :
    Subtype.val (p := fun x => x ∈ pointSections k H (line h hh))
      (((associatedBundleComparison (𝟙 _) (𝟙 _) (groupStr k H) (groupStr k H) (mulAct k H)
        (mulAct_str k H) (mulAct k H) (mulAct_str k H) (𝟙 _) (Category.id_comp _) (translation φ)
        (translation_str φ) (mulAct_translation φ)).app (line h hh)).app ⊤
          ⟨_, inverse_mem h h' hh hh' e⟩) =
      fn k H (φ h' • h') ⊗ₜ lineOne h hh := by
  rw [← translate_groupLike φ h' hh']
  refine congrArg (fun t : totalSections (𝟙 _) (groupStr k H) ⊤ => t ⊗ₜ[k] lineOne h hh) ?_
  have n := congrArg (fun t => t.hom h')
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (translate φ).toRingHom))
  refine Eq.trans ?_ n.symm
  exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.Hom.app_eq_appLE (translation φ) (U := ⊤))) _).symm

/-- On the multiplicative group translation by `c` multiplies the section `T⁻¹` by `c⁻¹`. -/
theorem multiplicativeGroup_translation (c : kˣ) :
    Subtype.val (p := fun x => x ∈ pointSections k (LaurentPolynomial k)
        (line _ (isGroupLikeElem_T 1)))
      (((associatedBundleComparison (𝟙 _) (𝟙 _) (groupStr k _) (groupStr k _) (mulAct k _)
        (mulAct_str k _) (mulAct k _) (mulAct_str k _) (𝟙 _) (Category.id_comp _)
        (translation (AddMonoidAlgebra.lift k k ℤ ((Units.coeHom k).comp (zpowersHom kˣ c))))
        (translation_str _) (mulAct_translation _)).app (line _ (isGroupLikeElem_T 1))).app ⊤
          ⟨_, inverse_mem _ (LaurentPolynomial.T (-1)) (isGroupLikeElem_T 1) (isGroupLikeElem_T (-1))
            (by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero])⟩) =
      fn k _ ((↑c⁻¹ : k) • LaurentPolynomial.T (-1)) ⊗ₜ lineOne _ (isGroupLikeElem_T 1) := by
  refine (associatedBundleComparison_translation _ _ (LaurentPolynomial.T (-1))
    (isGroupLikeElem_T 1) (isGroupLikeElem_T (-1))
    (by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero])).trans ?_
  congr 3
  rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul]
  simp

section BaseChange

open FurtherNotions.AssociatedBundle

/-- The comparison takes products of sections to products: if `r` is the product of `s` and `t`,
then `r ∘ q` is the product of `s ∘ q` and `t ∘ q`. -/
theorem associatedBundleComparison_product {k : Type u} [Field k] {H : Type u} [CommRing H]
    [Bialgebra k H] {Y Y₁ P P₁ : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (f₁ : Y₁ ⟶ Spec (.of k))
    (π : P ⟶ Y) (π₁ : P₁ ⟶ Y₁)
    (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
    (hα : α ≫ π = pullback.fst _ _ ≫ π)
    (α₁ : pullback (π₁ ≫ f₁) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P₁)
    (hα₁ : α₁ ≫ π₁ = pullback.fst _ _ ≫ π₁) (g : Y₁ ⟶ Y) (hg : g ≫ f = f₁) (q : P₁ ⟶ P)
    (hq : q ≫ π = π₁ ≫ g) (he : α₁ ≫ q = productMap f f₁ π π₁ g hg q hq ≫ α)
    (V W : FDComod.{u, u} k H) (U : Y.Opens) (s : equivariantSections f π α hα V U)
    (t : equivariantSections f π α hα W U) (r : equivariantSections f π α hα (V.tensorObj W) U)
    (hr : r.1 = productValue k (totalSections f π U) V W s.1 t.1) :
    Subtype.val (p := fun x => x ∈ equivariantSections f₁ π₁ α₁ hα₁ (V.tensorObj W) (g ⁻¹ᵁ U))
        (((associatedBundleComparison f f₁ π π₁ α hα α₁ hα₁ g hg q hq he).app
          (V.tensorObj W)).app U r) =
      productValue k (totalSections f₁ π₁ (g ⁻¹ᵁ U)) V W
        (Subtype.val (p := fun x => x ∈ equivariantSections f₁ π₁ α₁ hα₁ V (g ⁻¹ᵁ U))
          (((associatedBundleComparison f f₁ π π₁ α hα α₁ hα₁ g hg q hq he).app V).app U s))
        (Subtype.val (p := fun x => x ∈ equivariantSections f₁ π₁ α₁ hα₁ W (g ⁻¹ᵁ U))
          (((associatedBundleComparison f f₁ π π₁ α hα α₁ hα₁ g hg q hq he).app W).app U t)) := by
  refine (congrArg ((totalPullback f f₁ π π₁ g hg q hq U).toLinearMap.rTensor _) hr).trans ?_
  exact rTensor_productValue _ _ _

/-- **Base change**: for a map of torsors `q : Q ⟶ P` over `g` the adjoint of the comparison is an
isomorphism of the inverse image of the bundle on `P` with the bundle on `Q`. -/
theorem isIso_associatedBundleComparison {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {Y Y₁ : Over (Spec (CommRingCat.of k))}
    (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)
    (Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y₁)
    (g : Y₁ ⟶ Y) (q : Q.tot.left ⟶ P.tot.left) (hq : q ≫ P.proj.left = Q.proj.left ≫ g.left)
    (he : Q.schemeAct ≫ q = productMap Y.hom Y₁.hom P.proj.left Q.proj.left g.left (Over.w g) q hq ≫
      P.schemeAct) (V : FDComod.{u, u} k H) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction g.left).homEquiv _ _).symm
      ((associatedBundleComparison Y.hom Y₁.hom P.proj.left Q.proj.left P.schemeAct P.schemeAct_proj
        Q.schemeAct Q.schemeAct_proj g.left (Over.w g) q hq he).app V)) :=
  isIso_comparison _ _ _ _ _ V (isTorsorAction_of_schemeTorsor P P.schemeAct rfl P.schemeAct_proj)
    (isTorsorAction_of_schemeTorsor Q Q.schemeAct rfl Q.schemeAct_proj)

end BaseChange

end

end ClassicalLanglands.AssociatedBundlePullbackSanity
