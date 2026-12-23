/-
Sections of external products and isomorphisms given on sections.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductCoherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackIso

/-!
# Sections of external products, and isomorphisms given on sections

The sums over the weights of the sections of an external product are spanned by the products of
sections, and functions, restrictions and morphisms act on these factor by factor.  A family of
linear isomorphisms of these sums, compatible with weights, functions and restrictions along a
morphism that identifies rings of functions, is an isomorphism with a restricted module.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.External.sectionTmul`: the product of two sections.
* `AlgebraicGeometry.GradedRingDiagram.restrictIsoOfSections`
-/

open CategoryTheory CategoryTheory.Linear TensorProduct DirectSum

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

namespace External

variable (M : X.Modules) (N : Y.Modules)

/-- The product of a section of each factor. -/
def sectionTmul (U : P × Q) : Tot M U.1 →ₗ[ℂ] Tot N U.2 →ₗ[ℂ] Tot (obj M N) U :=
  (TensorProduct.mk ℂ (Tot M U.1) (Tot N U.2)).compr₂
    (totEquivPairTot M N U).symm.toLinearMap

theorem totToPairTot_sectionTmul (U : P × Q) (x : Tot M U.1) (y : Tot N U.2) :
    totToPairTot M N U (sectionTmul M N U x y) = x ⊗ₜ[ℂ] y :=
  (totEquivPairTot M N U).apply_symm_apply _

theorem totEquivPairTot_sectionTmul (U : P × Q) (x : Tot M U.1) (y : Tot N U.2) :
    totEquivPairTot M N U (sectionTmul M N U x y) = x ⊗ₜ[ℂ] y :=
  (totEquivPairTot M N U).apply_symm_apply _

/-- The product of homogeneous sections is their tensor, in the sum of the weights. -/
theorem sectionTmul_totOf {U : P × Q} {i j k : ℤ} (h : i + j = k)
    (x : M.obj.obj (⟨U.1, i⟩ : X.Site)) (y : N.obj.obj (⟨U.2, j⟩ : Y.Site)) :
    sectionTmul M N U (totOf M U.1 i x) (totOf N U.2 j y) = totOf (obj M N) U k
      (show weightPart M N (⟨U, k⟩ : (X.prod Y).Site) from
        ⟨totOf M U.1 i x ⊗ₜ[ℂ] totOf N U.2 j y,
          Submodule.subset_span ⟨i, j, x, y, h, rfl⟩⟩) := by
  refine (totToPairTot_bijective M N U).1 ?_
  rw [totToPairTot_sectionTmul]
  exact (totToPairTot_totOf M N U k (show weightPart M N (⟨U, k⟩ : (X.prod Y).Site) from
    ⟨totOf M U.1 i x ⊗ₜ[ℂ] totOf N U.2 j y,
      Submodule.subset_span ⟨i, j, x, y, h, rfl⟩⟩)).symm

/-- The product of homogeneous sections is homogeneous. -/
theorem exists_sectionTmul_totOf {U : P × Q} {i j k : ℤ} (h : i + j = k)
    (x : M.obj.obj (⟨U.1, i⟩ : X.Site)) (y : N.obj.obj (⟨U.2, j⟩ : Y.Site)) :
    ∃ z, sectionTmul M N U (totOf M U.1 i x) (totOf N U.2 j y) = totOf (obj M N) U k z :=
  ⟨_, sectionTmul_totOf M N h x y⟩

/-- A property closed under sums holds for all sections if it does for products of sections. -/
theorem sections_induction {U : P × Q} {motive : Tot (obj M N) U → Prop}
    (htmul : ∀ x y, motive (sectionTmul M N U x y))
    (hadd : ∀ t t', motive t → motive t' → motive (t + t')) (t : Tot (obj M N) U) : motive t := by
  obtain ⟨z, rfl⟩ := (totEquivPairTot M N U).symm.surjective t
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, ← map_zero (sectionTmul M N U 0)]
    exact htmul _ _
  | tmul x y => exact htmul x y
  | add z z' hz hz' => rw [map_add]; exact hadd _ _ hz hz'

/-- A linear map sends the sections of weight `k` into a submodule if it sends there the products
of homogeneous sections with weights adding up to `k`. -/
theorem apply_totOf_mem {W : Type*} [AddCommGroup W] [Module ℂ W] {U : P × Q}
    (f : Tot (obj M N) U →ₗ[ℂ] W) (S : Submodule ℂ W) {k : ℤ}
    (h : ∀ i j, i + j = k → ∀ x y,
      f (sectionTmul M N U (totOf M U.1 i x) (totOf N U.2 j y)) ∈ S)
    (z : (obj M N).obj.obj (⟨U, k⟩ : (X.prod Y).Site)) : f (totOf (obj M N) U k z) ∈ S := by
  obtain ⟨w, hw⟩ := z
  let g : weightPart M N (⟨U, k⟩ : (X.prod Y).Site) →ₗ[ℂ] W := f ∘ₗ totOf (obj M N) U k
  show g ⟨w, hw⟩ ∈ S
  induction hw using Submodule.span_induction with
  | zero => exact (map_zero g).symm ▸ zero_mem S
  | add a b ha hb ha' hb' => exact (map_add g ⟨a, ha⟩ ⟨b, hb⟩).symm ▸ add_mem ha' hb'
  | smul c a ha ha' => exact (map_smul g c ⟨a, ha⟩).symm ▸ Submodule.smul_mem S c ha'
  | mem a ha =>
    obtain ⟨i, j, x, y, hij, rfl⟩ := ha
    have he := sectionTmul_totOf M N hij x y
    exact (congrArg f he) ▸ h i j hij x y

/-- Functions act factor by factor. -/
theorem smul_sectionTmul {U : P × Q} (a : X.ring U.1) (b : Y.ring U.2) (x : Tot M U.1)
    (y : Tot N U.2) :
    (show (X.prod Y).ring U from a ⊗ₜ[ℂ] b) • sectionTmul M N U x y =
      sectionTmul M N U (a • x) (b • y) := by
  refine (totToPairTot_bijective M N U).1 ?_
  rw [totToPairTot_smul, totToPairTot_sectionTmul, totToPairTot_sectionTmul]
  erw [pairAct_tmul, TensorProduct.map_tmul]
  rfl

/-- Restriction acts factor by factor. -/
theorem totRes_sectionTmul {U V : P × Q} (h : U ≤ V) (x : Tot M U.1) (y : Tot N U.2) :
    totRes (obj M N) h (sectionTmul M N U x y) =
      sectionTmul M N V (totRes M h.1 x) (totRes N h.2 y) := by
  refine (totToPairTot_bijective M N V).1 ?_
  rw [totToPairTot_totRes, totToPairTot_sectionTmul, totToPairTot_sectionTmul, pairRes_tmul]

variable {M N} {M' : X.Modules} {N' : Y.Modules}

/-- Morphisms act factor by factor. -/
theorem totMapLin_map_sectionTmul (φ : M ⟶ M') (ψ : N ⟶ N') (U : P × Q) (x : Tot M U.1)
    (y : Tot N U.2) :
    totMapLin U (map φ ψ) (sectionTmul M N U x y) =
      sectionTmul M' N' U (totMapLin U.1 φ x) (totMapLin U.2 ψ y) := by
  have key : ∀ t : Tot (obj M N) U, totToPairTot M' N' U (totMapLin U (map φ ψ) t) =
      pairTotMap φ ψ U (totToPairTot M N U t) := fun t => by
    induction t using DirectSum.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | of k z =>
      show totToPairTot M' N' U (totMapLin U (map φ ψ) (totOf (obj M N) U k z)) =
        pairTotMap φ ψ U (totToPairTot M N U (totOf (obj M N) U k z))
      rw [totMapLin_totOf, totToPairTot_totOf, totToPairTot_totOf]
      rfl
  refine (totToPairTot_bijective M' N' U).1 ?_
  rw [key, totToPairTot_sectionTmul, totToPairTot_sectionTmul]
  exact TensorProduct.map_tmul _ _ _ _

end External

section Iso

variable (φ : Map X Y) (hφ : ∀ U, Function.Bijective (φ.app U)) {M : X.Modules} {N : Y.Modules}
  (e : ∀ U, Tot M U ≃ₗ[ℂ] Tot N (φ.base U))
  (hwt : ∀ U d (x : M.obj.obj (⟨U, d⟩ : X.Site)),
    e U (totOf M U d x) ∈ LinearMap.range (totOf N (φ.base U) d))

/-- The part of weight `d` of an isomorphism of sections. -/
def sectionsPart (U : P) (d : ℤ) :
    M.obj.obj (⟨U, d⟩ : X.Site) →ₗ[ℂ] N.obj.obj (⟨φ.base U, d⟩ : Y.Site) :=
  DirectSum.component ℂ ℤ _ d ∘ₗ (e U).toLinearMap ∘ₗ totOf M U d

include hwt in
theorem totOf_sectionsPart (U : P) (d : ℤ) (x : M.obj.obj (⟨U, d⟩ : X.Site)) :
    totOf N (φ.base U) d (sectionsPart φ e U d x) = e U (totOf M U d x) := by
  obtain ⟨y, hy⟩ := hwt U d x
  show totOf N (φ.base U) d (DirectSum.component ℂ ℤ _ d (e U (totOf M U d x))) = _
  rw [← hy, DirectSum.component.lof_self]

include hwt in
theorem bijective_sectionsPart (U : P) (d : ℤ) : Function.Bijective (sectionsPart φ e U d) := by
  refine ⟨fun x x' h => DFinsupp.single_injective (β := fun d : ℤ => M.obj.obj (⟨U, d⟩ : X.Site))
    ((e U).injective ((totOf_sectionsPart φ e hwt U d x).symm.trans
      ((congrArg (totOf N (φ.base U) d) h).trans (totOf_sectionsPart φ e hwt U d x')))),
    fun y => ?_⟩
  have key : ∀ t : Tot M U, sectionsPart φ e U d (t d) = DirectSum.component ℂ ℤ _ d (e U t) := by
    intro t
    induction t using DirectSum.induction_on with
    | zero => simp
    | add t t' ht ht' =>
      rw [DirectSum.add_apply, map_add, map_add, map_add, ht, ht']
    | of i x =>
      show sectionsPart φ e U d ((totOf M U i x) d) =
        DirectSum.component ℂ ℤ _ d (e U (totOf M U i x))
      by_cases hi : i = d
      · subst hi
        rw [DirectSum.lof_apply]
        rfl
      · rw [← totOf_sectionsPart φ e hwt U i x, DirectSum.component.of, dif_neg hi,
          show (totOf M U i x) d = 0 from DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi), map_zero]
  refine ⟨(e U).symm (totOf N (φ.base U) d y) d, ?_⟩
  rw [key, LinearEquiv.apply_symm_apply, DirectSum.component.lof_self]

variable (hsmul : ∀ U (g : Y.ring (φ.base U)) (t : Tot M U), e U (φ.app U g • t) = g • e U t)
  (hres : ∀ {U V : P} (h : U ≤ V) (t : Tot M U),
    e V (totRes M h t) = totRes N (φ.base_monotone h) (e U t))

include hwt hsmul hres in
theorem sectionsPart_map {A B : X.Site} (f : A ⟶ B) (x : M.obj.obj A) :
    sectionsPart φ e B.pos B.wt (M.obj.map f x) =
      N.obj.map ((φ.siteFunctor hφ).map f) (sectionsPart φ e A.pos A.wt x) := by
  obtain ⟨U, d⟩ := A
  obtain ⟨V, d'⟩ := B
  by_cases h : U ≤ V
  · refine DFinsupp.single_injective (β := fun d : ℤ => N.obj.obj (⟨φ.base V, d⟩ : Y.Site))
      (i := d') ?_
    show totOf N (φ.base V) d' (sectionsPart φ e V d' (M.obj.map f x)) =
      totOf N (φ.base V) d'
        (N.obj.map ((φ.siteFunctor hφ).map f) (sectionsPart φ e U d x))
    rw [totOf_sectionsPart φ e hwt]
    refine Eq.trans ?_ (smul_totRes_totOf (M := N) (φ.base_monotone h)
      ((φ.siteFunctor hφ).map f) _)
    rw [totOf_sectionsPart φ e hwt, ← smul_totRes_totOf h f x, ← hres h, ← hsmul]
    refine congrArg (fun a => e V (a • totRes M h (totOf M U d x))) ?_
    exact (φ.siteFunctor_map_app hφ f).symm
  · rw [show f = 0 from Subtype.ext (f.2.2 h), Functor.map_zero, Functor.map_zero, Functor.map_zero]
    exact map_zero _

/-- **An isomorphism with a restricted module from isomorphisms of sections.** -/
def restrictIsoOfSections :
    M ≅ (RightModule.restrict (k := ℂ) (φ.siteFunctor hφ)).obj N :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun A => (LinearEquiv.ofBijective (sectionsPart φ e A.pos A.wt)
      (bijective_sectionsPart φ e hwt A.pos A.wt)).toModuleIso)
    fun f => ModuleCat.hom_ext <| LinearMap.ext fun x =>
      sectionsPart_map φ hφ e hwt hsmul hres f x)

theorem restrictIsoOfSections_hom_app (A : X.Site) (x : M.obj.obj A) :
    (restrictIsoOfSections φ hφ e hwt hsmul hres).hom.hom.app A x =
      sectionsPart φ e A.pos A.wt x :=
  rfl

/-- These isomorphisms are natural as soon as the isomorphisms of sections are. -/
theorem restrictIsoOfSections_naturality {M' : X.Modules} {N' : Y.Modules}
    (e' : ∀ U, Tot M' U ≃ₗ[ℂ] Tot N' (φ.base U))
    (hwt' : ∀ U d (x : M'.obj.obj (⟨U, d⟩ : X.Site)),
      e' U (totOf M' U d x) ∈ LinearMap.range (totOf N' (φ.base U) d))
    (hsmul' : ∀ U (g : Y.ring (φ.base U)) (t : Tot M' U), e' U (φ.app U g • t) = g • e' U t)
    (hres' : ∀ {U V : P} (h : U ≤ V) (t : Tot M' U),
      e' V (totRes M' h t) = totRes N' (φ.base_monotone h) (e' U t))
    (α : M ⟶ M') (β : N ⟶ N')
    (hnat : ∀ U (t : Tot M U), e' U (totMapLin U α t) = totMapLin (φ.base U) β (e U t)) :
    α ≫ (restrictIsoOfSections φ hφ e' hwt' hsmul' hres').hom =
      (restrictIsoOfSections φ hφ e hwt hsmul hres).hom ≫
        (RightModule.restrict (k := ℂ) (φ.siteFunctor hφ)).map β := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A => ModuleCat.hom_ext
    (LinearMap.ext fun x => ?_)))
  obtain ⟨U, d⟩ := A
  refine DFinsupp.single_injective (β := fun d : ℤ => N'.obj.obj (⟨φ.base U, d⟩ : Y.Site))
    (i := d) ?_
  show totOf N' (φ.base U) d (sectionsPart φ e' U d (α.hom.app _ x)) =
    totOf N' (φ.base U) d (β.hom.app _ (sectionsPart φ e U d x))
  rw [totOf_sectionsPart φ e' hwt', ← totMapLin_totOf, ← totMapLin_totOf, hnat,
    totOf_sectionsPart φ e hwt]

end Iso

end AlgebraicGeometry.GradedRingDiagram

end
