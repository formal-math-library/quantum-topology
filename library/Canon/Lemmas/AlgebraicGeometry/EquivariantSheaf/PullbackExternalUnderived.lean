/-
Underived pullback of external products.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Pairing
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductFree
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductSections
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductColimit
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackSections
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ProductMap
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackTot

/-!
# Underived pullback of external products

Pullback along a product of equivariant morphisms takes external products to external products of
pullbacks.  On sums of weights this is the exchange of tensor products
`(A ⊗ B) ⊗ (M ⊗ N) ≅ (A ⊗ M) ⊗ (B ⊗ N)`.

## Main definitions

* `AlgebraicGeometry.GradedRingDiagram.tensorExternalIso`: the natural isomorphism.
-/

open CategoryTheory CategoryTheory.Linear DirectSum TensorProduct LaurentCoaction LaurentPolynomial

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

open CategoryTheory.Linear.RightModule External

variable {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P'] [Preorder Q']
  {X : GradedRingDiagram P} {Y : GradedRingDiagram Q} {X' : GradedRingDiagram P'}
  {Y' : GradedRingDiagram Q'}

variable (φ : Map X X') (ψ : Map Y Y')

namespace PullbackExternal

/-- A product of functions, as a function on the product. -/
abbrev tmulFn {U : P × Q} (a : X.ring U.1) (b : Y.ring U.2) : (X.prod Y).ring U :=
  a ⊗ₜ[ℂ] b

variable (M : X'.Modules) (N : Y'.Modules)

/-- The external product of the pullbacks. -/
abbrev pulled : (X.prod Y).Modules :=
  obj (pullModule φ M) (pullModule ψ N)

/-- The pullback of the external product. -/
abbrev source : (X.prod Y).Modules :=
  pullModule (Map.prodMap φ ψ) (obj M N)

/-- Sections pulled back factor by factor. -/
def pullPair (U : P × Q) :
    Tot (obj M N) (φ.base U.1, ψ.base U.2) →ₗ[ℂ] Tot (pulled φ ψ M N) U :=
  (totEquivPairTot (pullModule φ M) (pullModule ψ N) U).symm.toLinearMap ∘ₗ
    TensorProduct.map (pullTot φ M U.1) (pullTot ψ N U.2) ∘ₗ
      (totEquivPairTot M N (φ.base U.1, ψ.base U.2)).toLinearMap

theorem pullPair_sectionTmul (U : P × Q) (x : Tot M (φ.base U.1)) (y : Tot N (ψ.base U.2)) :
    pullPair φ ψ M N U (sectionTmul M N (φ.base U.1, ψ.base U.2) x y) =
      sectionTmul (pullModule φ M) (pullModule ψ N) U (pullTot φ M U.1 x) (pullTot ψ N U.2 y) := by
  show (totEquivPairTot (pullModule φ M) (pullModule ψ N) U).symm
    (TensorProduct.map (pullTot φ M U.1) (pullTot ψ N U.2)
      (totEquivPairTot M N (φ.base U.1, ψ.base U.2)
        (sectionTmul M N (φ.base U.1, ψ.base U.2) x y))) = _
  rw [totEquivPairTot_sectionTmul, TensorProduct.map_tmul]
  rfl

theorem pullPair_smul (U : P × Q) (f : (X'.prod Y').ring (φ.base U.1, ψ.base U.2))
    (t : Tot (obj M N) (φ.base U.1, ψ.base U.2)) :
    pullPair φ ψ M N U (f • t) = (Map.prodMap φ ψ).app U f • pullPair φ ψ M N U t := by
  induction t using sections_induction with
  | hadd t t' ht ht' => simp only [smul_add, map_add, ht, ht']
  | htmul x y =>
    induction f using prod_induction with
    | hadd a b ha hb =>
      refine (congrArg (pullPair φ ψ M N U)
        (add_smul (R := (X'.prod Y').ring (φ.base U.1, ψ.base U.2)) a b _)).trans ?_
      rw [map_add, ha, hb]
      exact (add_smul _ _ _).symm.trans
        (congrArg (· • _) (map_add ((Map.prodMap φ ψ).app U) a b).symm)
    | htmul i j a _ b _ =>
      rw [smul_sectionTmul, pullPair_sectionTmul, pullPair_sectionTmul, pullTot_smul,
        pullTot_smul, ← smul_sectionTmul]
      exact congrArg (· • _) (Map.prodMap_app_tmul φ ψ U a b).symm

theorem pullPair_totRes {U U' : P × Q} (h : U ≤ U')
    (t : Tot (obj M N) (φ.base U.1, ψ.base U.2)) :
    pullPair φ ψ M N U' (totRes (obj M N)
      (show (φ.base U.1, ψ.base U.2) ≤ (φ.base U'.1, ψ.base U'.2)
        from ⟨φ.base_monotone h.1, ψ.base_monotone h.2⟩) t) =
      totRes (pulled φ ψ M N) h (pullPair φ ψ M N U t) := by
  induction t using sections_induction with
  | hadd t t' ht ht' => simp only [map_add, ht, ht']
  | htmul x y =>
    rw [totRes_sectionTmul, pullPair_sectionTmul, pullPair_sectionTmul, totRes_sectionTmul,
      pullTot_totRes, pullTot_totRes]

theorem exists_pullPair_totOf (U : P × Q) (d : ℤ)
    (z : (obj M N).obj.obj (⟨(φ.base U.1, ψ.base U.2), d⟩ : (X'.prod Y').Site)) :
    ∃ w, pullPair φ ψ M N U (totOf (obj M N) _ d z) = totOf (pulled φ ψ M N) U d w := by
  obtain ⟨w, hw⟩ := LinearMap.mem_range.1 (apply_totOf_mem M N (pullPair φ ψ M N U)
    (LinearMap.range (totOf (pulled φ ψ M N) U d)) (fun i j hij x y => by
      rw [pullPair_sectionTmul, pullTot_totOf, pullTot_totOf]
      obtain ⟨w, hw⟩ := exists_sectionTmul_totOf (pullModule φ M) (pullModule ψ N) hij
        (tensorMk φ.bimodule M _ _ (x ⊗ₜ BarOpen.one φ U.1 i))
        (tensorMk ψ.bimodule N _ _ (y ⊗ₜ BarOpen.one ψ U.2 j))
      exact ⟨w, hw.symm⟩) z)
  exact ⟨w, hw.symm⟩

variable (A : (X'.prod Y').Site) (B : (X.prod Y).Site)

open scoped Classical in
/-- A function times a pulled back section, on the sum of the weights. -/
def pullVal : (X.prod Y).ring B.pos →ₗ[ℂ] (obj M N).obj.obj A →ₗ[ℂ]
    Tot (pulled φ ψ M N) B.pos :=
  if h : A.pos ≤ (φ.base B.pos.1, ψ.base B.pos.2) then
    LinearMap.mk₂ ℂ (fun s z => s • pullPair φ ψ M N B.pos
        (totRes (obj M N) h (totOf (obj M N) A.pos A.wt z)))
      (fun s s' z => add_smul s s' _) (fun c s z => smul_assoc c s _)
      (fun s z z' => by rw [map_add, map_add, map_add, smul_add])
      (fun c s z => by
        rw [map_smul, show totRes (obj M N) h (c • totOf (obj M N) A.pos A.wt z) =
          c • totRes (obj M N) h (totOf (obj M N) A.pos A.wt z) from
            (totResLin (obj M N) h).map_smul c _, map_smul, smul_comm])
  else 0

theorem pullVal_of_le (h : A.pos ≤ (φ.base B.pos.1, ψ.base B.pos.2))
    (s : (X.prod Y).ring B.pos) (z : (obj M N).obj.obj A) :
    pullVal φ ψ M N A B s z =
      s • pullPair φ ψ M N B.pos (totRes (obj M N) h (totOf (obj M N) A.pos A.wt z)) := by
  rw [pullVal, dif_pos h]
  rfl

theorem pullVal_of_not_le (h : ¬A.pos ≤ (φ.base B.pos.1, ψ.base B.pos.2)) :
    pullVal φ ψ M N A B = 0 :=
  dif_neg h

/-- The value of the pairing of the external product with the bimodule. -/
def pullApp : (obj M N).obj.obj A →ₗ[ℂ]
    ((Map.prodMap φ ψ).bimodule.obj (Opposite.op A)).obj.obj B →ₗ[ℂ]
      (pulled φ ψ M N).obj.obj B :=
  ((pullVal φ ψ M N A B).flip.compl₂ ((Map.prodMap φ ψ).homTo A B).subtype).compr₂
    (DirectSum.component ℂ ℤ (fun d => (pulled φ ψ M N).obj.obj (⟨B.pos, d⟩ : (X.prod Y).Site))
      B.wt)

theorem totOf_pullApp (z : (obj M N).obj.obj A) (k : (Map.prodMap φ ψ).homTo A B) :
    totOf (pulled φ ψ M N) B.pos B.wt (pullApp φ ψ M N A B z k) =
      pullVal φ ψ M N A B k.1 z := by
  suffices ∃ w, pullVal φ ψ M N A B k.1 z = totOf (pulled φ ψ M N) B.pos B.wt w by
    obtain ⟨w, hw⟩ := this
    show totOf (pulled φ ψ M N) B.pos B.wt
      (DirectSum.component ℂ ℤ _ B.wt (pullVal φ ψ M N A B k.1 z)) = _
    rw [hw, DirectSum.component.lof_self]
  by_cases h : A.pos ≤ (φ.base B.pos.1, ψ.base B.pos.2)
  · obtain ⟨w, hw⟩ := exists_pullPair_totOf φ ψ M N B.pos A.wt
      ((obj M N).obj.map (homComponent h A.wt A.wt 1) z)
    rw [pullVal_of_le φ ψ M N A B h]
    refine ⟨(pulled φ ψ M N).obj.map
      (Site.homMk le_rfl (show k.1 ∈ (X.prod Y).piece B.pos (B.wt - A.wt) from k.2.1)) w, ?_⟩
    refine (congrArg (fun t => k.1 • pullPair φ ψ M N B.pos t)
      (BarOpen.totRes_totOf (obj M N) h A.wt z)).trans ((congrArg (k.1 • ·) hw).trans ?_)
    exact smul_totOf (show A.wt + (B.wt - A.wt) = B.wt by ring) k.2.1 w
  · exact ⟨0, by rw [pullVal_of_not_le φ ψ M N A B h, LinearMap.zero_apply, LinearMap.zero_apply,
      map_zero]⟩

/-- The pairing of the external product with the bimodule of the product. -/
def pairing : RightModule.Pairing (Map.prodMap φ ψ).bimodule (obj M N) (pulled φ ψ M N) where
  app := pullApp φ ψ M N
  naturality A {B B'} g z k := by
    change (Map.prodMap φ ψ).homTo A B at k
    by_cases hB : B.pos ≤ B'.pos
    · refine DFinsupp.single_injective
        (β := fun d : ℤ => (pulled φ ψ M N).obj.obj (⟨B'.pos, d⟩ : (X.prod Y).Site)) (i := B'.wt) ?_
      show totOf (pulled φ ψ M N) B'.pos B'.wt _ = totOf (pulled φ ψ M N) B'.pos B'.wt _
      refine (totOf_pullApp φ ψ M N A B' z _).trans (Eq.trans ?_
        (smul_totRes_totOf (M := pulled φ ψ M N) hB g (pullApp φ ψ M N A B z k)))
      rw [totOf_pullApp]
      show pullVal φ ψ M N A B' (Map.resMul g k.1) z = _
      rw [Map.resMul_apply g hB]
      by_cases h : A.pos ≤ (φ.base B.pos.1, ψ.base B.pos.2)
      · have h' : A.pos ≤ (φ.base B'.pos.1, ψ.base B'.pos.2) :=
          h.trans ⟨φ.base_monotone hB.1, ψ.base_monotone hB.2⟩
        rw [pullVal_of_le φ ψ M N A B' h', pullVal_of_le φ ψ M N A B h, LinearMap.map_smulₛₗ,
          ← pullPair_totRes, totRes_trans, mul_comm, mul_smul]
        rfl
      · rw [show k.1 = 0 from k.2.2 h]
        simp only [map_zero, smul_zero, LinearMap.zero_apply]
        erw [zero_mul, map_zero, LinearMap.zero_apply]
    · obtain rfl : g = 0 := Subtype.ext (g.2.2 hB)
      rw [Functor.map_zero, Functor.map_zero]
      exact map_zero _
  balanced {A' A} f B z k := by
    change (Map.prodMap φ ψ).homTo A B at k
    refine DFinsupp.single_injective
      (β := fun d : ℤ => (pulled φ ψ M N).obj.obj (⟨B.pos, d⟩ : (X.prod Y).Site)) (i := B.wt) ?_
    show totOf (pulled φ ψ M N) B.pos B.wt _ = totOf (pulled φ ψ M N) B.pos B.wt _
    refine (totOf_pullApp φ ψ M N A B _ k).trans (Eq.trans ?_ (totOf_pullApp φ ψ M N A' B z _).symm)
    show pullVal φ ψ M N A B k.1 _ =
      pullVal φ ψ M N A' B ((Map.prodMap φ ψ).pullFun f B.pos * k.1) z
    by_cases h : A.pos ≤ (φ.base B.pos.1, ψ.base B.pos.2)
    swap
    · rw [show k.1 = 0 from k.2.2 h]
      simp
    by_cases hA : A'.pos ≤ A.pos
    · rw [pullVal_of_le φ ψ M N A B h, pullVal_of_le φ ψ M N A' B (hA.trans h),
        ← smul_totRes_totOf hA f z, LinearMap.map_smulₛₗ, pullPair_smul, totRes_trans,
        (Map.prodMap φ ψ).pullFun_of_le f h, ← mul_smul, mul_comm]
      rfl
    · obtain rfl : f = 0 := Subtype.ext (f.2.2 hA)
      have e : (Map.prodMap φ ψ).pullFun (0 : A' ⟶ A) B.pos = 0 := by
        rw [(Map.prodMap φ ψ).pullFun_of_le _ h]
        exact (congrArg _ (map_zero _)).trans (map_zero _)
      rw [e, zero_mul, map_zero, Functor.map_zero]
      exact map_zero _

/-- The comparison. -/
def externalHom : source φ ψ M N ⟶ pulled φ ψ M N :=
  (pairing φ ψ M N).descTensor

theorem externalHom_tensorMk (z : (obj M N).obj.obj A) (k : (Map.prodMap φ ψ).homTo A B) :
    (externalHom φ ψ M N).hom.app B
        (tensorMk (Map.prodMap φ ψ).bimodule (obj M N) A B (z ⊗ₜ k)) =
      pullApp φ ψ M N A B z k :=
  (ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app B)
    (pairing φ ψ M N).tensorProj_descTensor) _).trans ((pairing φ ψ M N).desc_app_incl A B z k)

variable (A₁ : X'.Site) (A₂ : Y'.Site)

/-- The product of a section of each factor at the product of their opens. -/
def pairElem : M.obj.obj A₁ ⊗[ℂ] N.obj.obj A₂ →ₗ[ℂ] (obj M N).obj.obj (pairSite A₁ A₂) :=
  (TensorProduct.map (totOf M A₁.pos A₁.wt) (totOf N A₂.pos A₂.wt)).codRestrict
    (weightPart M N (pairSite A₁ A₂)) fun t => by
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | add t t' ht ht' => rw [map_add]; exact add_mem ht ht'
      | tmul x y => exact Submodule.subset_span ⟨A₁.wt, A₂.wt, x, y, rfl, rfl⟩

theorem totOf_pairElem (x : M.obj.obj A₁) (y : N.obj.obj A₂) :
    totOf (obj M N) (A₁.pos, A₂.pos) (A₁.wt + A₂.wt) (pairElem M N A₁ A₂ (x ⊗ₜ y)) =
      sectionTmul M N (A₁.pos, A₂.pos) (totOf M A₁.pos A₁.wt x) (totOf N A₂.pos A₂.wt y) :=
  (sectionTmul_totOf M N (U := (A₁.pos, A₂.pos)) rfl x y).symm

variable (U : P × Q) (i j : ℤ)

/-- The product of functions of the two bimodules. -/
def pairFun : (φ.bimodule.obj (Opposite.op A₁)).obj.obj (⟨U.1, i⟩ : X.Site) ⊗[ℂ]
    (ψ.bimodule.obj (Opposite.op A₂)).obj.obj (⟨U.2, j⟩ : Y.Site) →ₗ[ℂ]
      ((Map.prodMap φ ψ).bimodule.obj (Opposite.op (pairSite A₁ A₂))).obj.obj
        (⟨U, i + j⟩ : (X.prod Y).Site) :=
  show φ.homTo A₁ (⟨U.1, i⟩ : X.Site) ⊗[ℂ] ψ.homTo A₂ (⟨U.2, j⟩ : Y.Site) →ₗ[ℂ]
    (Map.prodMap φ ψ).homTo (pairSite A₁ A₂) (⟨U, i + j⟩ : (X.prod Y).Site) from
  (TensorProduct.map (φ.homTo A₁ (⟨U.1, i⟩ : X.Site)).subtype
    (ψ.homTo A₂ (⟨U.2, j⟩ : Y.Site)).subtype).codRestrict _ fun t => by
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | add t t' ht ht' => rw [map_add]; exact add_mem ht ht'
      | tmul a b =>
        refine ⟨?_, fun hn => ?_⟩
        · show tmulFn (U := U) a.1 b.1 ∈ (X.prod Y).piece U (i + j - (A₁.wt + A₂.wt))
          rw [show i + j - (A₁.wt + A₂.wt) = (i - A₁.wt) + (j - A₂.wt) by ring]
          exact (mem_piece _).2 (prodCoaction_tmul a.2.1 b.2.1)
        · show tmulFn (U := U) a.1 b.1 = 0
          by_cases h : A₁.pos ≤ φ.base U.1
          · rw [b.2.2 fun h' => hn ⟨h, h'⟩]
            exact TensorProduct.tmul_zero _ _
          · rw [a.2.2 h]
            exact TensorProduct.zero_tmul _ _

/-- **The pairing at products**: a function `a ⊗ b` times the product of two sections. -/
theorem pullVal_pairElem (x : M.obj.obj A₁) (y : N.obj.obj A₂)
    (a : φ.homTo A₁ (⟨U.1, i⟩ : X.Site)) (b : ψ.homTo A₂ (⟨U.2, j⟩ : Y.Site)) (n : ℤ) :
    pullVal φ ψ M N (pairSite A₁ A₂) (⟨U, n⟩ : (X.prod Y).Site) (tmulFn (U := U) a.1 b.1)
        (pairElem M N A₁ A₂ (x ⊗ₜ y)) =
      sectionTmul (pullModule φ M) (pullModule ψ N) U
        (totOf (pullModule φ M) U.1 i (tensorMk φ.bimodule M A₁ ⟨U.1, i⟩ (x ⊗ₜ a)))
        (totOf (pullModule ψ N) U.2 j (tensorMk ψ.bimodule N A₂ ⟨U.2, j⟩ (y ⊗ₜ b))) := by
  by_cases h : (A₁.pos, A₂.pos) ≤ (φ.base U.1, ψ.base U.2)
  · refine (pullVal_of_le φ ψ M N (pairSite A₁ A₂) ⟨U, n⟩ h _ _).trans ?_
    rw [totOf_pairElem, totRes_sectionTmul, pullPair_sectionTmul]
    refine (smul_sectionTmul _ _ a.1 b.1 _ _).trans ?_
    rw [smul_pullTot_totRes φ M h.1 a x, smul_pullTot_totRes ψ N h.2 b y]
  · rw [pullVal_of_not_le φ ψ M N (pairSite A₁ A₂) ⟨U, n⟩ h, LinearMap.zero_apply,
      LinearMap.zero_apply]
    by_cases h₁ : A₁.pos ≤ φ.base U.1
    · obtain rfl : b = 0 := Subtype.ext (b.2.2 fun h₂ => h ⟨h₁, h₂⟩)
      refine (Eq.trans (congrArg _ ((congrArg _ ((congrArg _ (TensorProduct.tmul_zero _ y)).trans
        (map_zero _))).trans (map_zero _))) (map_zero _)).symm
    · obtain rfl : a = 0 := Subtype.ext (a.2.2 h₁)
      exact ((congrArg (fun z => sectionTmul (pullModule φ M) (pullModule ψ N) U z _)
        ((congrArg _ ((congrArg _ (TensorProduct.tmul_zero _ x)).trans (map_zero _))).trans
          (map_zero _))).trans (by rw [map_zero, LinearMap.zero_apply])).symm

/-- The value of the inverse on a pair of tensors. -/
def backTmul :
    M.obj.obj A₁ ⊗[ℂ] (φ.bimodule.obj (Opposite.op A₁)).obj.obj (⟨U.1, i⟩ : X.Site) →ₗ[ℂ]
      N.obj.obj A₂ ⊗[ℂ] (ψ.bimodule.obj (Opposite.op A₂)).obj.obj (⟨U.2, j⟩ : Y.Site) →ₗ[ℂ]
        Tot (source φ ψ M N) U :=
  TensorProduct.curry
    (totOf (source φ ψ M N) U (i + j) ∘ₗ
      tensorMk (Map.prodMap φ ψ).bimodule (obj M N) (pairSite A₁ A₂) ⟨U, i + j⟩ ∘ₗ
        TensorProduct.map (pairElem M N A₁ A₂) (pairFun φ ψ A₁ A₂ U i j) ∘ₗ
          (TensorProduct.tensorTensorTensorComm ℂ _ _ _ _).toLinearMap)

theorem backTmul_tmul (x : M.obj.obj A₁)
    (a : (φ.bimodule.obj (Opposite.op A₁)).obj.obj (⟨U.1, i⟩ : X.Site))
    (y : N.obj.obj A₂) (b : (ψ.bimodule.obj (Opposite.op A₂)).obj.obj (⟨U.2, j⟩ : Y.Site)) :
    backTmul φ ψ M N A₁ A₂ U i j (x ⊗ₜ a) (y ⊗ₜ b) = totOf (source φ ψ M N) U (i + j)
      (tensorMk (Map.prodMap φ ψ).bimodule (obj M N) (pairSite A₁ A₂) ⟨U, i + j⟩
        (pairElem M N A₁ A₂ (x ⊗ₜ y) ⊗ₜ pairFun φ ψ A₁ A₂ U i j (a ⊗ₜ b))) :=
  rfl

variable {A₁ A₂} {A₁' : X'.Site} {A₂' : Y'.Site}

/-- The product of two morphisms of sites. -/
def pairHom (f : A₁' ⟶ A₁) (g : A₂' ⟶ A₂) :
    (pairSite A₁' A₂' : (X'.prod Y').Site) ⟶ pairSite A₁ A₂ :=
  ⟨tmulFn (U := (A₁.pos, A₂.pos)) f.1 g.1, by
    show tmulFn (U := (A₁.pos, A₂.pos)) f.1 g.1 ∈ (X'.prod Y').piece (A₁.pos, A₂.pos)
      ((A₁.wt + A₂.wt) - (A₁'.wt + A₂'.wt))
    rw [show (A₁.wt + A₂.wt) - (A₁'.wt + A₂'.wt) = (A₁.wt - A₁'.wt) + (A₂.wt - A₂'.wt) by ring]
    exact (mem_piece _).2 (prodCoaction_tmul f.2.1 g.2.1), fun hn => by
      by_cases h : A₁'.pos ≤ A₁.pos
      · rw [g.2.2 fun h' => hn ⟨h, h'⟩]
        exact TensorProduct.tmul_zero _ _
      · rw [f.2.2 h]
        exact TensorProduct.zero_tmul _ _⟩

theorem map_pairElem (f : A₁' ⟶ A₁) (g : A₂' ⟶ A₂) (x : M.obj.obj A₁') (y : N.obj.obj A₂') :
    (obj M N).obj.map (pairHom f g) (pairElem M N A₁' A₂' (x ⊗ₜ y)) =
      pairElem M N A₁ A₂ (M.obj.map f x ⊗ₜ N.obj.map g y) := by
  by_cases h₁ : A₁'.pos ≤ A₁.pos
  swap
  · obtain rfl : f = 0 := Subtype.ext (f.2.2 h₁)
    rw [show pairHom (0 : A₁' ⟶ A₁) g = 0 from Subtype.ext (TensorProduct.zero_tmul _ _),
      Functor.map_zero, Functor.map_zero]
    exact (map_zero (pairElem M N A₁ A₂)).symm.trans
      (congrArg _ (TensorProduct.zero_tmul _ _).symm)
  by_cases h₂ : A₂'.pos ≤ A₂.pos
  swap
  · obtain rfl : g = 0 := Subtype.ext (g.2.2 h₂)
    rw [show pairHom f (0 : A₂' ⟶ A₂) = 0 from Subtype.ext (TensorProduct.tmul_zero _ _),
      Functor.map_zero, Functor.map_zero]
    exact (map_zero (pairElem M N A₁ A₂)).symm.trans
      (congrArg _ (TensorProduct.tmul_zero _ _).symm)
  refine DFinsupp.single_injective
    (β := fun d : ℤ => (obj M N).obj.obj (⟨(A₁.pos, A₂.pos), d⟩ : (X'.prod Y').Site))
    (i := A₁.wt + A₂.wt) ?_
  show totOf (obj M N) (A₁.pos, A₂.pos) (A₁.wt + A₂.wt) _ =
    totOf (obj M N) (A₁.pos, A₂.pos) (A₁.wt + A₂.wt) _
  refine (smul_totRes_totOf (M := obj M N)
    (show (A₁'.pos, A₂'.pos) ≤ (A₁.pos, A₂.pos) from ⟨h₁, h₂⟩) (pairHom f g) _).symm.trans ?_
  rw [totOf_pairElem, totOf_pairElem, totRes_sectionTmul, ← smul_totRes_totOf h₁ f x,
    ← smul_totRes_totOf h₂ g y]
  exact smul_sectionTmul (U := (A₁.pos, A₂.pos)) M N f.1 g.1
    (totRes M h₁ (totOf M A₁'.pos A₁'.wt x))
    (totRes N h₂ (totOf N A₂'.pos A₂'.wt y))

theorem backTmul_map (f : A₁' ⟶ A₁) (g : A₂' ⟶ A₂) (x : M.obj.obj A₁') (y : N.obj.obj A₂')
    (a : (φ.bimodule.obj (Opposite.op A₁)).obj.obj (⟨U.1, i⟩ : X.Site))
    (b : (ψ.bimodule.obj (Opposite.op A₂)).obj.obj (⟨U.2, j⟩ : Y.Site)) :
    backTmul φ ψ M N A₁ A₂ U i j (M.obj.map f x ⊗ₜ a) (N.obj.map g y ⊗ₜ b) =
      backTmul φ ψ M N A₁' A₂' U i j
        (x ⊗ₜ (φ.bimodule.map f.op).hom.app (⟨U.1, i⟩ : X.Site) a)
        (y ⊗ₜ (ψ.bimodule.map g.op).hom.app (⟨U.2, j⟩ : Y.Site) b) := by
  refine (backTmul_tmul φ ψ M N A₁ A₂ U i j _ a _ b).trans (Eq.trans ?_
    (backTmul_tmul φ ψ M N A₁' A₂' U i j x _ y _).symm)
  rw [← map_pairElem]
  refine congrArg (totOf (source φ ψ M N) U (i + j))
    ((tensorMk_balanced (Map.prodMap φ ψ).bimodule (obj M N) (pairHom f g) _ _ _).symm.trans ?_)
  refine congrArg (fun k : (Map.prodMap φ ψ).homTo (pairSite A₁' A₂')
      (⟨U, i + j⟩ : (X.prod Y).Site) =>
    tensorMk (Map.prodMap φ ψ).bimodule (obj M N) (pairSite A₁' A₂') ⟨U, i + j⟩
      (pairElem M N A₁' A₂' (x ⊗ₜ y) ⊗ₜ k)) (Subtype.ext ?_)
  change φ.homTo A₁ (⟨U.1, i⟩ : X.Site) at a
  change ψ.homTo A₂ (⟨U.2, j⟩ : Y.Site) at b
  show (Map.prodMap φ ψ).pullFun (pairHom f g) U * tmulFn (U := U) a.1 b.1 =
    tmulFn (U := U) (φ.pullFun f U.1 * a.1) (ψ.pullFun g U.2 * b.1)
  by_cases h₁ : A₁.pos ≤ φ.base U.1
  swap
  · rw [a.2.2 h₁, mul_zero]
    exact ((congrArg (fun w : (X.prod Y).ring U => (Map.prodMap φ ψ).pullFun (pairHom f g) U * w)
      (TensorProduct.zero_tmul _ _)).trans (mul_zero _)).trans
      (TensorProduct.zero_tmul _ _).symm
  by_cases h₂ : A₂.pos ≤ ψ.base U.2
  swap
  · rw [b.2.2 h₂, mul_zero]
    exact ((congrArg (fun w : (X.prod Y).ring U => (Map.prodMap φ ψ).pullFun (pairHom f g) U * w)
      (TensorProduct.tmul_zero _ _)).trans (mul_zero _)).trans
      (TensorProduct.tmul_zero _ _).symm
  rw [φ.pullFun_of_le f h₁, ψ.pullFun_of_le g h₂,
    (Map.prodMap φ ψ).pullFun_of_le (pairHom f g) (A := pairSite A₁ A₂) ⟨h₁, h₂⟩]
  show (Map.prodMap φ ψ).app U (Algebra.TensorProduct.map (X'.res h₁) (Y'.res h₂)
    (tmulFn (U := (A₁.pos, A₂.pos)) f.1 g.1)) * tmulFn (U := U) a.1 b.1 = _
  refine (congrArg (· * tmulFn (U := U) a.1 b.1)
    ((congrArg ((Map.prodMap φ ψ).app U)
      (Algebra.TensorProduct.map_tmul (X'.res h₁) (Y'.res h₂) f.1 g.1)).trans
      (Map.prodMap_app_tmul φ ψ U _ _))).trans ?_
  exact Algebra.TensorProduct.tmul_mul_tmul _ _ _ _

variable (A₂)

theorem backTmul_balanced {B₁' B₁ : X'.Site} (f : B₁' ⟶ B₁) (x : M.obj.obj B₁')
    (a : (φ.bimodule.obj (Opposite.op B₁)).obj.obj (⟨U.1, i⟩ : X.Site)) :
    TensorProduct.curry (backTmul φ ψ M N B₁ A₂ U i j) (M.obj.map f x) a =
      TensorProduct.curry (backTmul φ ψ M N B₁' A₂ U i j) x
        ((φ.bimodule.map f.op).hom.app (⟨U.1, i⟩ : X.Site) a) :=
  TensorProduct.ext' fun y b => by
    have h := backTmul_map φ ψ M N U i j f (𝟙 A₂) x y a b
    rw [op_id, ψ.bimodule.map_id, N.obj.map_id] at h
    exact h

/-- The inverse, descended in the first factor. -/
def backFst : (pullModule φ M).obj.obj (⟨U.1, i⟩ : X.Site) →ₗ[ℂ]
    N.obj.obj A₂ ⊗[ℂ] (ψ.bimodule.obj (Opposite.op A₂)).obj.obj (⟨U.2, j⟩ : Y.Site) →ₗ[ℂ]
      Tot (source φ ψ M N) U :=
  descValue φ.bimodule (fun A₁ => TensorProduct.curry (backTmul φ ψ M N A₁ A₂ U i j))
    (backTmul_balanced φ ψ M N A₂ U i j)

theorem backFst_tensorMk (A₁ : X'.Site) (x : M.obj.obj A₁)
    (a : (φ.bimodule.obj (Opposite.op A₁)).obj.obj (⟨U.1, i⟩ : X.Site)) :
    backFst φ ψ M N A₂ U i j (tensorMk φ.bimodule M A₁ ⟨U.1, i⟩ (x ⊗ₜ a)) =
      backTmul φ ψ M N A₁ A₂ U i j (x ⊗ₜ a) :=
  descValue_tensorMk φ.bimodule (fun A₁ => TensorProduct.curry (backTmul φ ψ M N A₁ A₂ U i j))
    (backTmul_balanced φ ψ M N A₂ U i j) A₁ x a

variable {A₂}

theorem backFst_balanced (t : (pullModule φ M).obj.obj (⟨U.1, i⟩ : X.Site)) {B₂' B₂ : Y'.Site}
    (g : B₂' ⟶ B₂) (y : N.obj.obj B₂')
    (b : (ψ.bimodule.obj (Opposite.op B₂)).obj.obj (⟨U.2, j⟩ : Y.Site)) :
    TensorProduct.curry (backFst φ ψ M N B₂ U i j t) (N.obj.map g y) b =
      TensorProduct.curry (backFst φ ψ M N B₂' U i j t) y
        ((ψ.bimodule.map g.op).hom.app (⟨U.2, j⟩ : Y.Site) b) := by
  refine LinearMap.congr_fun (f := (backFst φ ψ M N B₂ U i j).flip (N.obj.map g y ⊗ₜ b))
    (g := (backFst φ ψ M N B₂' U i j).flip
      (y ⊗ₜ (ψ.bimodule.map g.op).hom.app (⟨U.2, j⟩ : Y.Site) b))
    (tensorValue_ext φ.bimodule fun A₁ x a => ?_) t
  refine (LinearMap.congr_fun (backFst_tensorMk φ ψ M N B₂ U i j A₁ x a) _).trans (Eq.trans ?_
    (LinearMap.congr_fun (backFst_tensorMk φ ψ M N B₂' U i j A₁ x a) _).symm)
  have h := backTmul_map φ ψ M N U i j (𝟙 A₁) g x y a b
  rw [op_id, φ.bimodule.map_id, M.obj.map_id] at h
  exact h

/-- The inverse on two homogeneous sections. -/
def backPart : (pullModule φ M).obj.obj (⟨U.1, i⟩ : X.Site) →ₗ[ℂ]
    (pullModule ψ N).obj.obj (⟨U.2, j⟩ : Y.Site) →ₗ[ℂ] Tot (source φ ψ M N) U where
  toFun t := descValue ψ.bimodule (fun A₂ => TensorProduct.curry (backFst φ ψ M N A₂ U i j t))
    (backFst_balanced φ ψ M N U i j t)
  map_add' t t' := tensorValue_ext ψ.bimodule fun A₂ y b =>
    (descValue_tensorMk ψ.bimodule _ (backFst_balanced φ ψ M N U i j (t + t')) A₂ y b).trans
      ((LinearMap.congr_fun (map_add (backFst φ ψ M N A₂ U i j) t t') _).trans
        (congrArg₂ (· + ·)
          (descValue_tensorMk ψ.bimodule _ (backFst_balanced φ ψ M N U i j t) A₂ y b).symm
          (descValue_tensorMk ψ.bimodule _ (backFst_balanced φ ψ M N U i j t') A₂ y b).symm))
  map_smul' c t := tensorValue_ext ψ.bimodule fun A₂ y b =>
    (descValue_tensorMk ψ.bimodule _ (backFst_balanced φ ψ M N U i j (c • t)) A₂ y b).trans
      ((LinearMap.congr_fun (map_smul (backFst φ ψ M N A₂ U i j) c t) _).trans
        (congrArg (c • ·)
          (descValue_tensorMk ψ.bimodule _ (backFst_balanced φ ψ M N U i j t) A₂ y b).symm))

theorem backPart_tensorMk (A₁ : X'.Site) (A₂ : Y'.Site) (x : M.obj.obj A₁)
    (a : (φ.bimodule.obj (Opposite.op A₁)).obj.obj (⟨U.1, i⟩ : X.Site)) (y : N.obj.obj A₂)
    (b : (ψ.bimodule.obj (Opposite.op A₂)).obj.obj (⟨U.2, j⟩ : Y.Site)) :
    backPart φ ψ M N U i j (tensorMk φ.bimodule M A₁ ⟨U.1, i⟩ (x ⊗ₜ a))
        (tensorMk ψ.bimodule N A₂ ⟨U.2, j⟩ (y ⊗ₜ b)) =
      backTmul φ ψ M N A₁ A₂ U i j (x ⊗ₜ a) (y ⊗ₜ b) :=
  Eq.trans (descValue_tensorMk ψ.bimodule
      (fun A₂ => TensorProduct.curry (backFst φ ψ M N A₂ U i j
        (tensorMk φ.bimodule M A₁ ⟨U.1, i⟩ (x ⊗ₜ a))))
      (backFst_balanced φ ψ M N U i j _) A₂ y b)
    (LinearMap.congr_fun (backFst_tensorMk φ ψ M N A₂ U i j A₁ x a) (y ⊗ₜ b))

open scoped Classical in
/-- The inverse on the sum of the weights. -/
def backTot : Tot (pulled φ ψ M N) U →ₗ[ℂ] Tot (source φ ψ M N) U :=
  TensorProduct.lift (DirectSum.toModule ℂ ℤ _ fun i =>
      (DirectSum.toModule ℂ ℤ ((pullModule φ M).obj.obj (⟨U.1, i⟩ : X.Site) →ₗ[ℂ]
        Tot (source φ ψ M N) U) fun j => (backPart φ ψ M N U i j).flip).flip) ∘ₗ
    (totEquivPairTot (pullModule φ M) (pullModule ψ N) U).toLinearMap

theorem backTot_sectionTmul (t : (pullModule φ M).obj.obj (⟨U.1, i⟩ : X.Site))
    (s : (pullModule ψ N).obj.obj (⟨U.2, j⟩ : Y.Site)) :
    backTot φ ψ M N U (sectionTmul (pullModule φ M) (pullModule ψ N) U
        (totOf (pullModule φ M) U.1 i t) (totOf (pullModule ψ N) U.2 j s)) =
      backPart φ ψ M N U i j t s := by
  classical
  show TensorProduct.lift _ (totEquivPairTot _ _ U (sectionTmul _ _ U _ _)) = _
  rw [totEquivPairTot_sectionTmul, TensorProduct.lift.tmul, DirectSum.toModule_lof,
    LinearMap.flip_apply, DirectSum.toModule_lof]
  rfl

theorem totMapLin_externalHom_tensorMk (n : ℤ) (A : (X'.prod Y').Site)
    (z : (obj M N).obj.obj A)
    (k : (Map.prodMap φ ψ).homTo A (⟨U, n⟩ : (X.prod Y).Site)) :
    totMapLin U (externalHom φ ψ M N) (totOf (source φ ψ M N) U n
        (tensorMk (Map.prodMap φ ψ).bimodule (obj M N) A ⟨U, n⟩ (z ⊗ₜ k))) =
      pullVal φ ψ M N A ⟨U, n⟩ k.1 z := by
  rw [totMapLin_totOf]
  refine Eq.trans ?_ (totOf_pullApp φ ψ M N A ⟨U, n⟩ z k)
  exact congrArg (totOf (pulled φ ψ M N) U n) (externalHom_tensorMk φ ψ M N A ⟨U, n⟩ z k)

theorem backTot_externalHom :
    backTot φ ψ M N U ∘ₗ totMapLin U (externalHom φ ψ M N) = LinearMap.id := by
  classical
  refine DirectSum.linearMap_ext ℂ fun n => tensorValue_ext (Map.prodMap φ ψ).bimodule
    fun A z k => ?_
  change (Map.prodMap φ ψ).homTo A (⟨U, n⟩ : (X.prod Y).Site) at k
  show backTot φ ψ M N U (totMapLin U (externalHom φ ψ M N) (totOf (source φ ψ M N) U n _)) =
    totOf (source φ ψ M N) U n _
  rw [totMapLin_externalHom_tensorMk]
  by_cases h : A.pos ≤ (φ.base U.1, ψ.base U.2)
  swap
  · obtain rfl : k = 0 := Subtype.ext (k.2.2 h)
    rw [show ((0 : (Map.prodMap φ ψ).homTo A (⟨U, n⟩ : (X.prod Y).Site)).1) = 0 from rfl,
      map_zero, LinearMap.zero_apply, map_zero]
    exact ((congrArg _ ((congrArg _ (TensorProduct.tmul_zero _ z)).trans (map_zero _))).trans
      (map_zero _)).symm
  obtain ⟨⟨p, q⟩, w⟩ := A
  let d : ℤ := n - w
  let π : (X.prod Y).ring U →ₗ[ℂ]
      (Map.prodMap φ ψ).homTo (⟨(p, q), w⟩ : (X'.prod Y').Site) (⟨U, n⟩ : (X.prod Y).Site) :=
    { toFun := fun s => ⟨((X.prod Y).coaction U s).coeff d,
        coeff_mem_piece ((X.prod Y).isCoaction U) s d, fun hn => absurd h hn⟩
      map_add' := fun s s' => Subtype.ext (by
        show ((X.prod Y).coaction U (s + s')).coeff d = _
        rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        rfl)
      map_smul' := fun c s => Subtype.ext (by
        show ((X.prod Y).coaction U (c • s)).coeff d = _
        rw [map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
        rfl) }
  have hπ : π k.1 = k := Subtype.ext (by
    show ((X.prod Y).coaction U k.1).coeff d = k.1
    rw [(mem_piece _).1 k.2.1, coeff_C_mul_T, if_pos rfl])
  refine LinearMap.congr_fun (f := (backTot φ ψ M N U) ∘ₗ
    pullVal φ ψ M N ⟨(p, q), w⟩ ⟨U, n⟩ k.1)
    (g := totOf (source φ ψ M N) U n ∘ₗ tensorMk (Map.prodMap φ ψ).bimodule (obj M N)
      ⟨(p, q), w⟩ ⟨U, n⟩ ∘ₗ (TensorProduct.mk ℂ _ _).flip k)
    (weightPart_ext M N fun i j hij x y => ?_) z
  dsimp only at hij
  subst hij
  let A₁ : X'.Site := ⟨p, i⟩
  let A₂ : Y'.Site := ⟨q, j⟩
  let z₀ : (obj M N).obj.obj (⟨(p, q), i + j⟩ : (X'.prod Y').Site) :=
    pairElem M N A₁ A₂ (x ⊗ₜ y)
  let L : (X.prod Y).ring U →ₗ[ℂ] Tot (source φ ψ M N) U :=
    backTot φ ψ M N U ∘ₗ (pullVal φ ψ M N ⟨(p, q), i + j⟩ ⟨U, n⟩).flip z₀ -
      totOf (source φ ψ M N) U n ∘ₗ tensorMk (Map.prodMap φ ψ).bimodule (obj M N)
        ⟨(p, q), i + j⟩ ⟨U, n⟩ ∘ₗ TensorProduct.mk ℂ _ _ z₀ ∘ₗ π
  have hL : L k.1 ∈ (⊥ : Submodule ℂ (Tot (source φ ψ M N) U)) := by
    refine apply_mem_of_mem_prodPiece L ⊥ (fun c e hce a ha b hb => ?_) k.2.1
    rw [Submodule.mem_bot]
    change c + e = n - (i + j) at hce
    obtain rfl : n = (i + c) + (j + e) := by omega
    let a' : φ.homTo A₁ (⟨U.1, i + c⟩ : X.Site) :=
      ⟨a, by show a ∈ X.piece U.1 (i + c - i); rwa [add_sub_cancel_left],
        fun hn => absurd h.1 hn⟩
    let b' : ψ.homTo A₂ (⟨U.2, j + e⟩ : Y.Site) :=
      ⟨b, by show b ∈ Y.piece U.2 (j + e - j); rwa [add_sub_cancel_left],
        fun hn => absurd h.2 hn⟩
    show backTot φ ψ M N U (pullVal φ ψ M N _ ⟨U, i + c + (j + e)⟩ (tmulFn (U := U) a b) z₀) -
      totOf (source φ ψ M N) U _ (tensorMk (Map.prodMap φ ψ).bimodule (obj M N)
        (⟨(p, q), i + j⟩ : (X'.prod Y').Site) ⟨U, i + c + (j + e)⟩
          (z₀ ⊗ₜ π (tmulFn (U := U) a b))) = 0
    refine sub_eq_zero.2 ?_
    refine (congrArg (backTot φ ψ M N U)
      (pullVal_pairElem φ ψ M N A₁ A₂ U (i + c) (j + e) x y a' b' _)).trans ?_
    refine (backTot_sectionTmul φ ψ M N U (i + c) (j + e) _ _).trans ?_
    refine (backPart_tensorMk φ ψ M N U (i + c) (j + e) A₁ A₂ x a' y b').trans ?_
    refine congrArg (fun w : (Map.prodMap φ ψ).homTo (pairSite A₁ A₂)
        (⟨U, i + c + (j + e)⟩ : (X.prod Y).Site) => totOf (source φ ψ M N) U (i + c + (j + e))
      (tensorMk (Map.prodMap φ ψ).bimodule (obj M N) (pairSite A₁ A₂) ⟨U, i + c + (j + e)⟩
        (z₀ ⊗ₜ w))) (Subtype.ext ?_)
    show tmulFn (U := U) a b = ((X.prod Y).coaction U (tmulFn (U := U) a b)).coeff d
    rw [show (X.prod Y).coaction U (tmulFn (U := U) a b) = C (tmulFn (U := U) a b) * T (c + e) from
      prodCoaction_tmul ha hb, coeff_C_mul_T, if_pos (by omega)]
  have := sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 hL)
  refine this.trans ?_
  exact congrArg (fun w : (Map.prodMap φ ψ).homTo (⟨(p, q), i + j⟩ : (X'.prod Y').Site)
      (⟨U, n⟩ : (X.prod Y).Site) => totOf (source φ ψ M N) U n (tensorMk (Map.prodMap φ ψ).bimodule
        (obj M N) (⟨(p, q), i + j⟩ : (X'.prod Y').Site) ⟨U, n⟩ (z₀ ⊗ₜ w))) hπ

theorem externalHom_backTot :
    totMapLin U (externalHom φ ψ M N) ∘ₗ backTot φ ψ M N U = LinearMap.id := by
  classical
  suffices h : ∀ t : Tot (pulled φ ψ M N) U,
      totMapLin U (externalHom φ ψ M N) (backTot φ ψ M N U t) = t from LinearMap.ext h
  intro t
  induction t using sections_induction with
  | hadd t t' ht ht' => rw [map_add, map_add, ht, ht']
  | htmul s r =>
    let T := sectionTmul (pullModule φ M) (pullModule ψ N) U
    refine LinearMap.congr_fun (f := (totMapLin U (externalHom φ ψ M N) ∘ₗ backTot φ ψ M N U) ∘ₗ
      T.flip r) (g := T.flip r) (DirectSum.linearMap_ext ℂ fun i =>
        tensorValue_ext φ.bimodule fun A₁ x a => ?_) s
    refine LinearMap.congr_fun (f := (totMapLin U (externalHom φ ψ M N) ∘ₗ backTot φ ψ M N U) ∘ₗ
      T (totOf _ U.1 i (tensorMk φ.bimodule M A₁ ⟨U.1, i⟩ (x ⊗ₜ a))))
      (g := T (totOf _ U.1 i (tensorMk φ.bimodule M A₁ ⟨U.1, i⟩ (x ⊗ₜ a))))
      (DirectSum.linearMap_ext ℂ fun j => tensorValue_ext ψ.bimodule fun A₂ y b => ?_) r
    show totMapLin U (externalHom φ ψ M N) (backTot φ ψ M N U (T (totOf _ U.1 i _)
      (totOf _ U.2 j _))) = T (totOf _ U.1 i _) (totOf _ U.2 j _)
    rw [backTot_sectionTmul]
    refine (congrArg (totMapLin U (externalHom φ ψ M N))
      (backPart_tensorMk φ ψ M N U i j A₁ A₂ x a y b)).trans ?_
    refine (totMapLin_externalHom_tensorMk φ ψ M N U (i + j) (pairSite A₁ A₂)
      (pairElem M N A₁ A₂ (x ⊗ₜ y)) (pairFun φ ψ A₁ A₂ U i j (a ⊗ₜ b))).trans ?_
    exact pullVal_pairElem φ ψ M N A₁ A₂ U i j x y a b (i + j)

instance isIso_externalHom : IsIso (externalHom φ ψ M N) :=
  isIso_of_bijective_totMap _ fun U =>
    ⟨Function.LeftInverse.injective (g := backTot φ ψ M N U)
        (LinearMap.congr_fun (backTot_externalHom φ ψ M N U)),
      Function.RightInverse.surjective (g := backTot φ ψ M N U)
        (LinearMap.congr_fun (externalHom_backTot φ ψ M N U))⟩

variable {M N} {M₁ : X'.Modules} {N₁ : Y'.Modules} (χ : M ⟶ M₁) (η : N ⟶ N₁)

theorem totMapLin_pullPair (t : Tot (obj M N) (φ.base U.1, ψ.base U.2)) :
    totMapLin U (External.map ((tensorWith φ.bimodule).map χ) ((tensorWith ψ.bimodule).map η))
        (pullPair φ ψ M N U t) =
      pullPair φ ψ M₁ N₁ U (totMapLin _ (External.map χ η) t) := by
  induction t using sections_induction with
  | hadd t t' ht ht' => simp only [map_add, ht, ht']
  | htmul x y =>
    rw [pullPair_sectionTmul, totMapLin_map_sectionTmul, totMapLin_pullTot, totMapLin_pullTot,
      totMapLin_map_sectionTmul, pullPair_sectionTmul]

theorem externalHom_naturality :
    (tensorWith (Map.prodMap φ ψ).bimodule).map (External.map χ η) ≫ externalHom φ ψ M₁ N₁ =
      externalHom φ ψ M N ≫
        External.map ((tensorWith φ.bimodule).map χ) ((tensorWith ψ.bimodule).map η) := by
  refine (pairing φ ψ M N).map_comp_descTensor (pairing φ ψ M₁ N₁) _ _ fun A B z k => ?_
  change (Map.prodMap φ ψ).homTo A B at k
  refine DFinsupp.single_injective
    (β := fun d : ℤ => (pulled φ ψ M₁ N₁).obj.obj (⟨B.pos, d⟩ : (X.prod Y).Site)) (i := B.wt) ?_
  show totOf (pulled φ ψ M₁ N₁) B.pos B.wt _ = totOf (pulled φ ψ M₁ N₁) B.pos B.wt _
  refine (totOf_pullApp φ ψ M₁ N₁ A B _ k).trans (Eq.trans ?_ (totMapLin_totOf _ _ _))
  rw [show totOf (pulled φ ψ M N) B.pos B.wt ((pairing φ ψ M N).app A B z k) =
    pullVal φ ψ M N A B k.1 z from totOf_pullApp φ ψ M N A B z k]
  by_cases h : A.pos ≤ (φ.base B.pos.1, ψ.base B.pos.2)
  · rw [pullVal_of_le φ ψ M₁ N₁ A B h, pullVal_of_le φ ψ M N A B h]
    refine Eq.trans ?_ ((totMap B.pos _).map_smul k.1 _).symm
    show _ = k.1 • totMapLin B.pos _ _
    rw [totMapLin_pullPair]
    refine congrArg (fun t => k.1 • pullPair φ ψ M₁ N₁ B.pos t) ?_
    refine (congrArg (totRes (obj M₁ N₁) h) (totMapLin_totOf _ _ _).symm).trans ?_
    exact (totRes_totMap h _ _).symm
  · rw [show k.1 = 0 from k.2.2 h, map_zero, map_zero]
    simp

omit χ in
theorem externalHom_naturality_right :
    (tensorWith (Map.prodMap φ ψ).bimodule).map (External.map (𝟙 M) η) ≫ externalHom φ ψ M N₁ =
      externalHom φ ψ M N ≫
        External.map (𝟙 (pullModule φ M)) ((tensorWith ψ.bimodule).map η) :=
  (externalHom_naturality φ ψ (𝟙 M) η).trans (congrArg
    (fun f : pullModule φ M ⟶ pullModule φ M =>
      externalHom φ ψ M N ≫ External.map f ((tensorWith ψ.bimodule).map η))
    ((tensorWith φ.bimodule).map_id M))

omit η in
theorem externalHom_naturality_left :
    (tensorWith (Map.prodMap φ ψ).bimodule).map (External.map χ (𝟙 N)) ≫ externalHom φ ψ M₁ N =
      externalHom φ ψ M N ≫
        External.map ((tensorWith φ.bimodule).map χ) (𝟙 (pullModule ψ N)) :=
  (externalHom_naturality φ ψ χ (𝟙 N)).trans (congrArg
    (fun f : pullModule ψ N ⟶ pullModule ψ N =>
      externalHom φ ψ M N ≫ External.map ((tensorWith φ.bimodule).map χ) f)
    ((tensorWith ψ.bimodule).map_id N))

set_option maxHeartbeats 1600000 in
/-- The comparison, natural in the second factor. -/
def externalRightIso (M : X'.Modules) :
    (externalProduct X' Y').obj M ⋙ tensorWith (Map.prodMap φ ψ).bimodule ≅
      tensorWith ψ.bimodule ⋙ (externalProduct X Y).obj (pullModule φ M) :=
  NatIso.ofComponents (fun N => @asIso _ _ _ _ (externalHom φ ψ M N) (isIso_externalHom φ ψ M N))
    fun η => externalHom_naturality_right φ ψ η

end PullbackExternal

open PullbackExternal

set_option maxHeartbeats 1600000 in
/-- **Pullback along a product takes external products to external products**, naturally. -/
def tensorExternalIso :
    externalProduct X' Y' ⋙
        (Functor.whiskeringRight _ _ _).obj (tensorWith (Map.prodMap φ ψ).bimodule) ≅
      tensorWith φ.bimodule ⋙ externalProduct X Y ⋙
        (Functor.whiskeringLeft _ _ _).obj (tensorWith ψ.bimodule) :=
  NatIso.ofComponents (externalRightIso φ ψ)
    fun χ => NatTrans.ext <| funext fun N => externalHom_naturality_left φ ψ χ (N := N)

end AlgebraicGeometry.GradedRingDiagram

end
