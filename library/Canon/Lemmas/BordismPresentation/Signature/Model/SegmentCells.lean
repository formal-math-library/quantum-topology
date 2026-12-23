/-
The structure cells along the segments of products are good.
-/
import Canon.Lemmas.Bordism.SignatureClosed
import Canon.Lemmas.BordismPresentation.Signature.Model.SegmentTensor
import Canon.Lemmas.BordismPresentation.Signature.Model.StructureGood

/-!
# The segment cells are good

The units and counits of the associator and of the braiding, the comparison of the identity
with a tensor product of identities, the pentagonator, the 2-unitors, the hexagonators and the
syllepsis are mapping cylinders of diffeomorphisms along the segments of products.  The bounding
3-manifolds of their ends are products of a segment with bounding surfaces, matched summand by
summand, so these 2-cells and their inverses are good at both ends.

## Main results

* `BordismPresentation.Signature.isGoodCell_of_isLineClass`: cells along segments.
* `isGoodCell_tensorId`, `isGoodCell_assocUnit`, `isGoodCell_pentagonator`,
  `isGoodCell_twoUnitors`,
  `isGoodCell_braidingUnit`, `isGoodCell_hexagonators`, `isGoodCell_syllepsis`.
-/

open CategoryTheory Bicategory
open scoped Manifold ContDiff CategoryTheory.Prod Pseudofunctor.StrongTrans
open Set Function Topology BordismB BordismB.CSig Bordism

noncomputable section

namespace BordismPresentation.Signature

variable {B : ComponentwiseSignatureBordismBicategory}


/-- The mapping cylinder of a diffeomorphism along the lines of two segment charts over one
matching of the ends is good at both ends, and so is its inverse. -/
theorem isGoodCell_of_isLineClass {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (η : f ≅ g)
    {L : (B.hom f).bordism.carrier → (B.obj a).manifold.carrier ⊕ (B.obj b).manifold.carrier → Prop}
    {L' : (B.hom g).bordism.carrier → (B.obj a).manifold.carrier ⊕ (B.obj b).manifold.carrier →
        Prop}
    (h : (B.hom₂ η.hom).bordismClass.IsLineClass L L')
    {φ : (B.obj a).bounding.carrier → (B.obj b).bounding.carrier}
    (hf : HasSegments (B.hom f) φ L) (hg : HasSegments (B.hom g) φ L') :
    IsGoodCell η.hom ∧ IsGoodCell η.inv := by
  obtain ⟨ψ, hψ, hL⟩ := h
  refine isGoodCell_of_extends η hψ ?_
  obtain ⟨Ψ, -, ⟨δ, hδ, hin⟩, ⟨δ', hδ', hout⟩, hΨ, -⟩ := hψ
  obtain rfl : ⇑Ψ = ψ := funext hΨ
  exact hf.extendsOverBounding hg Ψ.continuous Ψ.bijective
    (fun y => hin (Manifold.halfLineMk 0, y)
      (Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hδ y))
    (fun y => hout (Manifold.halfLineMk 0, y)
      (Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hδ' y)) hL

/-- Maps out of the bounding surface of a tensor product agree when they agree on the
summands. -/
theorem boundingTensor_ext {a b : B.toSymMonBicat.carrier} {T : Type*}
    {F G : (B.obj (B.toSymMonBicat.monoidal.tensorObj a b)).bounding.carrier → T}
    (h₁ : ∀ p, F (B.boundSumInl a b p) = G (B.boundSumInl a b p))
    (h₂ : ∀ p, F (B.boundSumInr a b p) = G (B.boundSumInr a b p)) : F = G :=
  funext fun q => by
    rcases (B.obj_tensor a b).1.2.1.sup_eq_top.ge (mem_univ q) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    exacts [h₁ p, h₂ p]

/-- The identity has segments, over the identity of the bounding surface. -/
theorem hasSegments_id (a : B.toSymMonBicat.carrier) :
    HasSegments (B.hom (𝟙 a)) id (productLines (S := (B.hom (𝟙 a)).bordism)) ∧
      ∃ k c, IsProduct (B.hom (𝟙 a)).bordism k c := by
  refine ⟨hasSegments_of_isProductOver (B.bicategoryCells.hom_id a) surjective_id, ?_⟩
  obtain ⟨k, c, e, hc, -⟩ := B.bicategoryCells.hom_id a
  exact ⟨k, c, hc⟩

/-- A product 1-morphism whose matching is surjective has segments. -/
theorem hasSegments_product {a b : B.toSymMonBicat.carrier} {f : a ⟶ b}
    {φ : (B.obj a).bounding.carrier → (B.obj b).bounding.carrier}
    (h : (B.hom f).IsProductOver φ) (hφ : Surjective φ) :
    HasSegments (B.hom f) φ (productLines (S := (B.hom f).bordism)) ∧
      ∃ k c, IsProduct (B.hom f).bordism k c := by
  refine ⟨hasSegments_of_isProductOver h hφ, ?_⟩
  obtain ⟨k, c, e, hc, -⟩ := h
  exact ⟨k, c, hc⟩

/-- The associator has segments, over the matching of the three summands. -/
theorem hasSegments_assocApp (a b c : B.toSymMonBicat.carrier) :
    ∃ Φ, IsSummandMatch (B.boundSumInl _ c ∘ B.boundSumInl a b)
        (B.boundSumInl _ c ∘ B.boundSumInr a b) (B.boundSumInr _ c) (B.boundSumInl a _)
        (B.boundSumInr a _ ∘ B.boundSumInl b c) (B.boundSumInr a _ ∘ B.boundSumInr b c) Φ ∧
      HasSegments (B.hom (B.toSymMonBicat.monoidal.assocApp a b c)) Φ
          (productLines (S := (B.hom (B.toSymMonBicat.monoidal.assocApp a b c)).bordism)) ∧
        ∃ k d, IsProduct (B.hom (B.toSymMonBicat.monoidal.assocApp a b c)).bordism k d := by
  obtain ⟨Φ, hΦ, hp⟩ := (B.productCells.1 a b c).1
  refine ⟨Φ, hΦ, hasSegments_product hp fun q => ?_⟩
  rcases (B.obj_tensor a _).1.2.1.sup_eq_top.ge (mem_univ q) with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨_, hΦ.1 p⟩
  · rcases (B.obj_tensor b c).1.2.1.sup_eq_top.ge (mem_univ p) with ⟨r, rfl⟩ | ⟨r, rfl⟩
    exacts [⟨_, hΦ.2.1 r⟩, ⟨_, hΦ.2.2 r⟩]

/-- The inverse associator has segments, over the matching of the three summands. -/
theorem hasSegments_assocInvApp (a b c : B.toSymMonBicat.carrier) :
    ∃ Ψ, IsSummandMatch (B.boundSumInl a _) (B.boundSumInr a _ ∘ B.boundSumInl b c)
        (B.boundSumInr a _ ∘ B.boundSumInr b c) (B.boundSumInl _ c ∘ B.boundSumInl a b)
        (B.boundSumInl _ c ∘ B.boundSumInr a b) (B.boundSumInr _ c) Ψ ∧
      HasSegments (B.hom (B.toSymMonBicat.monoidal.assocInvApp a b c)) Ψ
          (productLines (S := (B.hom (B.toSymMonBicat.monoidal.assocInvApp a b c)).bordism)) ∧
        ∃ k d, IsProduct (B.hom (B.toSymMonBicat.monoidal.assocInvApp a b c)).bordism k d := by
  obtain ⟨Ψ, hΨ, hp⟩ := (B.productCells.1 a b c).2
  refine ⟨Ψ, hΨ, hasSegments_product hp fun q => ?_⟩
  rcases (B.obj_tensor _ c).1.2.1.sup_eq_top.ge (mem_univ q) with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rcases (B.obj_tensor a b).1.2.1.sup_eq_top.ge (mem_univ p) with ⟨r, rfl⟩ | ⟨r, rfl⟩
    exacts [⟨_, hΨ.1 r⟩, ⟨_, hΨ.2.1 r⟩]
  · exact ⟨_, hΨ.2.2 p⟩

/-- The left unit constraint has segments. -/
theorem hasSegments_lApp (a : B.toSymMonBicat.carrier) :
    ∃ Φ, (∀ p, Φ (B.boundSumInr B.toSymMonBicat.monoidal.tensorUnit.unit a p) = p) ∧
      HasSegments (B.hom (B.toSymMonBicat.monoidal.tensorUnit.lApp a)) Φ
          (productLines (S := (B.hom (B.toSymMonBicat.monoidal.tensorUnit.lApp a)).bordism)) ∧
        ∃ k c, IsProduct (B.hom (B.toSymMonBicat.monoidal.tensorUnit.lApp a)).bordism k c := by
  obtain ⟨Φ, hΦ, hp⟩ := (B.productCells.2.1 a).1
  exact ⟨Φ, hΦ, hasSegments_product hp fun q => ⟨_, hΦ q⟩⟩

/-- The right unit constraint has segments. -/
theorem hasSegments_rApp (a : B.toSymMonBicat.carrier) :
    ∃ Φ, (∀ p, Φ (B.boundSumInl a B.toSymMonBicat.monoidal.tensorUnit.unit p) = p) ∧
      HasSegments (B.hom (B.toSymMonBicat.monoidal.tensorUnit.rApp a)) Φ
          (productLines (S := (B.hom (B.toSymMonBicat.monoidal.tensorUnit.rApp a)).bordism)) ∧
        ∃ k c, IsProduct (B.hom (B.toSymMonBicat.monoidal.tensorUnit.rApp a)).bordism k c := by
  obtain ⟨Φ, hΦ, hp⟩ := (B.productCells.2.2.1 a).1
  exact ⟨Φ, hΦ, hasSegments_product hp fun q => ⟨_, hΦ q⟩⟩

/-- The symmetry has segments, over the exchange of the summands. -/
theorem hasSegments_bApp (a b : B.toSymMonBicat.carrier) :
    ∃ Φ, IsSummandSwap (B.boundSumInl a b) (B.boundSumInr a b) (B.boundSumInl b a)
        (B.boundSumInr b a) Φ ∧
      HasSegments (B.hom (B.toSymMonBicat.symmetric.braiding.bApp a b)) Φ
          (productLines (S := (B.hom (B.toSymMonBicat.symmetric.braiding.bApp a b)).bordism)) ∧
        ∃ k c, IsProduct (B.hom (B.toSymMonBicat.symmetric.braiding.bApp a b)).bordism k c := by
  obtain ⟨Φ, hΦ, hp⟩ := (B.productCells.2.2.2 a b).1
  refine ⟨Φ, hΦ, hasSegments_product hp fun q => ?_⟩
  rcases (B.obj_tensor b a).1.2.1.sup_eq_top.ge (mem_univ q) with ⟨p, rfl⟩ | ⟨p, rfl⟩
  exacts [⟨_, hΦ.2 p⟩, ⟨_, hΦ.1 p⟩]

/-- The inverse symmetry has segments, over the exchange of the summands. -/
theorem hasSegments_bInvApp (a b : B.toSymMonBicat.carrier) :
    ∃ Ψ, IsSummandSwap (B.boundSumInl b a) (B.boundSumInr b a) (B.boundSumInl a b)
        (B.boundSumInr a b) Ψ ∧
      HasSegments (B.hom (B.toSymMonBicat.symmetric.braiding.bInvApp a b)) Ψ
          (productLines (S := (B.hom (B.toSymMonBicat.symmetric.braiding.bInvApp a b)).bordism)) ∧
        ∃ k c, IsProduct (B.hom (B.toSymMonBicat.symmetric.braiding.bInvApp a b)).bordism k c := by
  obtain ⟨Ψ, hΨ, hp⟩ := (B.productCells.2.2.2 a b).2
  refine ⟨Ψ, hΨ, hasSegments_product hp fun q => ?_⟩
  rcases (B.obj_tensor a b).1.2.1.sup_eq_top.ge (mem_univ q) with ⟨p, rfl⟩ | ⟨p, rfl⟩
  exacts [⟨_, hΨ.2 p⟩, ⟨_, hΨ.1 p⟩]

/-- A tensor product of two segment charts has segments, over a matching made summand by
summand. -/
theorem hasSegments_tensorHom {a a' b b' : B.toSymMonBicat.carrier} {f : a ⟶ a'} {g : b ⟶ b'}
    {φ : (B.obj a).bounding.carrier → (B.obj a').bounding.carrier}
    {φ' : (B.obj b).bounding.carrier → (B.obj b').bounding.carrier}
    (hf : HasSegments (B.hom f) φ (productLines (S := (B.hom f).bordism)) ∧
      ∃ k c, IsProduct (B.hom f).bordism k c)
    (hg : HasSegments (B.hom g) φ' (productLines (S := (B.hom g).bordism)) ∧
      ∃ k c, IsProduct (B.hom g).bordism k c) :
    ∃ Φ, (∀ p, Φ (B.boundSumInl a b p) = B.boundSumInl a' b' (φ p)) ∧
      (∀ p, Φ (B.boundSumInr a b p) = B.boundSumInr a' b' (φ' p)) ∧
      HasSegments (B.hom (B.toSymMonBicat.monoidal.tensorHom f g)) Φ
          (productLines (S := (B.hom (B.toSymMonBicat.monoidal.tensorHom f g)).bordism)) ∧
        ∃ k c, IsProduct (B.hom (B.toSymMonBicat.monoidal.tensorHom f g)).bordism k c := by
  obtain ⟨⟨⟨i₁, i₂⟩, hc, -⟩, -⟩ := B.obj_tensor a b
  have h : ∀ q, ∃ q', (∀ p, B.boundSumInl a b p = q → q' = B.boundSumInl a' b' (φ p)) ∧
      ∀ p, B.boundSumInr a b p = q → q' = B.boundSumInr a' b' (φ' p) := fun q => by
    rcases hc.sup_eq_top.ge (mem_univ q) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨_, fun r hr => by rw [i₁ hr],
        fun r hr => (Set.disjoint_left.1 hc.disjoint ⟨p, rfl⟩ ⟨r, hr⟩).elim⟩
    · exact ⟨_, fun r hr => (Set.disjoint_left.1 hc.disjoint ⟨r, hr⟩ ⟨p, rfl⟩).elim,
        fun r hr => by rw [i₂ hr]⟩
  choose Φ hΦ₁ hΦ₂ using h
  exact ⟨Φ, fun p => hΦ₁ _ p rfl, fun p => hΦ₂ _ p rfl,
    HasSegments.tensor f g hf.1 hg.1 hf.2 hg.2 (fun p => hΦ₁ _ p rfl) fun p => hΦ₂ _ p rfl⟩

/-- A composite has segments, over the composite matching. -/
theorem hasSegments_comp {a b c : B.toSymMonBicat.carrier} {f : a ⟶ b} {g : b ⟶ c}
    {φ : (B.obj a).bounding.carrier → (B.obj b).bounding.carrier}
    {φ' : (B.obj b).bounding.carrier → (B.obj c).bounding.carrier}
    {L : (B.hom f).bordism.carrier → (B.obj a).manifold.carrier ⊕ (B.obj b).manifold.carrier → Prop}
    {L' : (B.hom g).bordism.carrier → (B.obj b).manifold.carrier ⊕ (B.obj c).manifold.carrier →
        Prop}
    (hf : HasSegments (B.hom f) φ L) (hg : HasSegments (B.hom g) φ' L') :
    HasSegments (B.hom (f ≫ g)) (φ' ∘ φ)
      (B.cells.toBicategoryCells.compLines (f := f) (g := g) L L') :=
  hf.comp hg (B.bicategoryCells.isGluing f g) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl

/-- **The comparison of the identity with a tensor product of identities is good.** -/
theorem isGoodCell_tensorId (a b : B.toSymMonBicat.carrier) :
    IsGoodCell (B.toSymMonBicat.monoidal.tensorIdIso a b).hom ∧ IsGoodCell
        (B.toSymMonBicat.monoidal.tensorIdIso a b).inv := by
  obtain ⟨Φ, h₁, h₂, hs, -⟩ := hasSegments_tensorHom (hasSegments_id a) (hasSegments_id b)
  obtain rfl : Φ = id := boundingTensor_ext h₁ h₂
  exact isGoodCell_of_isLineClass _ (B.cells.tensorId a b) hs (hasSegments_id _).1

/-- **The unit and the counit of the associator are good.** -/
theorem isGoodCell_assocUnit (a b c : B.toSymMonBicat.carrier) :
    (IsGoodCell (B.toSymMonBicat.monoidal.assocUnitIso a b c).hom ∧ IsGoodCell
        (B.toSymMonBicat.monoidal.assocUnitIso a b c).inv) ∧
      IsGoodCell (B.toSymMonBicat.monoidal.assocCounitIso a b c).hom ∧ IsGoodCell
          (B.toSymMonBicat.monoidal.assocCounitIso a b c).inv := by
  obtain ⟨Φ, hΦ, hA, -⟩ := hasSegments_assocApp a b c
  obtain ⟨Ψ, hΨ, hI, -⟩ := hasSegments_assocInvApp a b c
  simp only [IsSummandMatch, Function.comp_apply] at hΦ hΨ
  obtain ⟨Φ₁, Φ₂, Φ₃⟩ := hΦ
  obtain ⟨Ψ₁, Ψ₂, Ψ₃⟩ := hΨ
  have e₁ : Ψ ∘ Φ = id := boundingTensor_ext
    (congrFun (boundingTensor_ext (fun p => by simp [Φ₁, Ψ₁]) fun p => by simp [Φ₂, Ψ₂]))
    fun p => by simp [Φ₃, Ψ₃]
  have e₂ : Φ ∘ Ψ = id := boundingTensor_ext (fun p => by simp [Φ₁, Ψ₁])
    (congrFun (boundingTensor_ext (fun p => by simp [Φ₂, Ψ₂]) fun p => by simp [Φ₃, Ψ₃]))
  exact ⟨isGoodCell_of_isLineClass _ (B.cells.assocUnit a b c).1 (hasSegments_id _).1
      (e₁ ▸ hasSegments_comp hA hI),
    isGoodCell_of_isLineClass _ (B.cells.assocUnit a b c).2 (e₂ ▸ hasSegments_comp hI hA)
      (hasSegments_id _).1⟩

/-- **The pentagonator is good.** -/
theorem isGoodCell_pentagonator (a b c d : B.toSymMonBicat.carrier) :
    IsGoodCell (B.toSymMonBicat.monoidal.pentagonator.app a b c d).hom ∧ IsGoodCell
        (B.toSymMonBicat.monoidal.pentagonator.app a b c d).inv := by
  obtain ⟨Φ₁, h₁, p₁⟩ := hasSegments_assocApp a b c
  obtain ⟨Φ₂, h₂, p₂, -⟩ := hasSegments_assocApp a (B.toSymMonBicat.monoidal.tensorObj b c) d
  obtain ⟨Φ₃, h₃, p₃⟩ := hasSegments_assocApp b c d
  obtain ⟨Φ₄, h₄, p₄, -⟩ := hasSegments_assocApp (B.toSymMonBicat.monoidal.tensorObj a b) c d
  obtain ⟨Φ₅, h₅, p₅, -⟩ := hasSegments_assocApp a b (B.toSymMonBicat.monoidal.tensorObj c d)
  obtain ⟨T₁, t₁, t₁', q₁, -⟩ := hasSegments_tensorHom p₁ (hasSegments_id d)
  obtain ⟨T₃, t₃, t₃', q₃, -⟩ := hasSegments_tensorHom (hasSegments_id a) p₃
  simp only [IsSummandMatch, Function.comp_apply, id_eq] at h₁ h₂ h₃ h₄ h₅ t₁ t₁' t₃ t₃'
  have e : (T₃ ∘ Φ₂) ∘ T₁ = Φ₅ ∘ Φ₄ :=
    boundingTensor_ext (congrFun (boundingTensor_ext (congrFun (boundingTensor_ext
      (fun p => by simp [h₁, h₂, h₄, h₅, t₁, t₃])
      fun p => by simp [h₁, h₂, h₃, h₄, h₅, t₁, t₃']))
      fun p => by simp [h₁, h₂, h₃, h₄, h₅, t₁, t₃']))
      fun p => by simp [h₂, h₃, h₄, h₅, t₁', t₃']
  exact isGoodCell_of_isLineClass _ (B.cells.pentagonator a b c d)
    (e ▸ hasSegments_comp q₁ (hasSegments_comp p₂ q₃)) (hasSegments_comp p₄ p₅)

/-- **The three 2-unitors are good.** -/
theorem isGoodCell_twoUnitors (a b : B.toSymMonBicat.carrier) :
    (IsGoodCell (B.toSymMonBicat.monoidal.twoUnitors.leftApp a b).hom ∧ IsGoodCell
        (B.toSymMonBicat.monoidal.twoUnitors.leftApp a b).inv) ∧
      (IsGoodCell (B.toSymMonBicat.monoidal.twoUnitors.middleApp a b).hom ∧ IsGoodCell
          (B.toSymMonBicat.monoidal.twoUnitors.middleApp a b).inv) ∧
      IsGoodCell (B.toSymMonBicat.monoidal.twoUnitors.rightApp a b).hom ∧ IsGoodCell
          (B.toSymMonBicat.monoidal.twoUnitors.rightApp a b).inv := by
  obtain ⟨hl, hm, hr⟩ := B.cells.twoUnitors a b
  have hI : IsEmpty (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit).manifold.carrier :=
    B.cells.obj_unit ▸ (inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier))
  have := (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit).isEmpty_bounding
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨A, hA, pA, -⟩ := hasSegments_assocApp B.toSymMonBicat.monoidal.tensorUnit.unit a b
    obtain ⟨L, hL, pL⟩ := hasSegments_lApp a
    obtain ⟨L', hL', pL', -⟩ := hasSegments_lApp (B.toSymMonBicat.monoidal.tensorObj a b)
    obtain ⟨T, t, t', q, -⟩ := hasSegments_tensorHom pL (hasSegments_id b)
    simp only [IsSummandMatch, Function.comp_apply, id_eq] at hA t t'
    have e : L' ∘ A = T := boundingTensor_ext (congrFun (boundingTensor_ext
      (fun p => isEmptyElim p) fun p => by simp [hA, hL, hL', t]))
      fun p => by simp [hA, hL', t']
    exact isGoodCell_of_isLineClass (B.toSymMonBicat.monoidal.twoUnitors.leftApp a b) hl (e ▸
        hasSegments_comp pA pL') q
  · obtain ⟨A, hA, pA, -⟩ := hasSegments_assocApp a B.toSymMonBicat.monoidal.tensorUnit.unit b
    obtain ⟨R, hR, pR⟩ := hasSegments_rApp a
    obtain ⟨L, hL, pL⟩ := hasSegments_lApp b
    obtain ⟨T, t, t', q, -⟩ := hasSegments_tensorHom pR (hasSegments_id b)
    obtain ⟨U, u, u', r, -⟩ := hasSegments_tensorHom (hasSegments_id a) pL
    simp only [IsSummandMatch, Function.comp_apply, id_eq] at hA t t' u u'
    have e : U ∘ A = T := boundingTensor_ext (congrFun (boundingTensor_ext
      (fun p => by simp [hA, hR, t, u]) fun p => isEmptyElim p))
      fun p => by simp [hA, hL, t', u']
    exact isGoodCell_of_isLineClass (B.toSymMonBicat.monoidal.twoUnitors.middleApp a b) hm (e ▸
        hasSegments_comp pA r) q
  · obtain ⟨A, hA, pA, -⟩ := hasSegments_assocApp a b B.toSymMonBicat.monoidal.tensorUnit.unit
    obtain ⟨R, hR, pR⟩ := hasSegments_rApp b
    obtain ⟨R', hR', pR', -⟩ := hasSegments_rApp (B.toSymMonBicat.monoidal.tensorObj a b)
    obtain ⟨U, u, u', r, -⟩ := hasSegments_tensorHom (hasSegments_id a) pR
    simp only [IsSummandMatch, Function.comp_apply, id_eq] at hA u u'
    have e : U ∘ A = R' := boundingTensor_ext (congrFun (boundingTensor_ext
      (fun p => by simp [hA, hR', u]) fun p => by simp [hA, hR, hR', u']))
      fun p => isEmptyElim p
    exact isGoodCell_of_isLineClass (B.toSymMonBicat.monoidal.twoUnitors.rightApp a b) hr (e ▸
        hasSegments_comp pA r) pR'

/-- **The unit and the counit of the symmetry are good.** -/
theorem isGoodCell_braidingUnit (a b : B.toSymMonBicat.carrier) :
    (IsGoodCell (B := B) (B.toSymMonBicat.symmetric.braiding.unit.hom.as.app (a, b)) ∧
        IsGoodCell (B := B) (B.toSymMonBicat.symmetric.braiding.unit.inv.as.app (a, b))) ∧
      IsGoodCell (B.toSymMonBicat.symmetric.braiding.bCounitIso a b).hom ∧
        IsGoodCell (B.toSymMonBicat.symmetric.braiding.bCounitIso a b).inv := by
  obtain ⟨Φ, hΦ, hA, -⟩ := hasSegments_bApp a b
  obtain ⟨Ψ, hΨ, hV, -⟩ := hasSegments_bInvApp a b
  obtain ⟨Φ₁, Φ₂⟩ := hΦ
  obtain ⟨Ψ₁, Ψ₂⟩ := hΨ
  have e₁ : Ψ ∘ Φ = id := boundingTensor_ext (fun p => by simp [Φ₁, Ψ₂]) fun p => by simp [Φ₂, Ψ₁]
  have e₂ : Φ ∘ Ψ = id := boundingTensor_ext (fun p => by simp [Φ₂, Ψ₁]) fun p => by simp [Φ₁, Ψ₂]
  exact ⟨isGoodCell_of_isLineClass
      ⟨B.toSymMonBicat.symmetric.braiding.unit.hom.as.app (a, b),
        B.toSymMonBicat.symmetric.braiding.unit.inv.as.app (a, b),
        congrArg (fun m => m.as.app (a, b)) B.toSymMonBicat.symmetric.braiding.unit.hom_inv_id,
        congrArg (fun m => m.as.app (a, b)) B.toSymMonBicat.symmetric.braiding.unit.inv_hom_id⟩
      (B.cells.braidingUnit a b).1 (hasSegments_id _).1 (e₁ ▸ hasSegments_comp hA hV),
    isGoodCell_of_isLineClass _ (B.cells.braidingUnit a b).2 (e₂ ▸ hasSegments_comp hV hA)
      (hasSegments_id _).1⟩

/-- **The two hexagonators are good.** -/
theorem isGoodCell_hexagonators (a b c : B.toSymMonBicat.carrier) :
    (IsGoodCell (B.toSymMonBicat.symmetric.hexagonators.hexR a b c).hom ∧
        IsGoodCell (B.toSymMonBicat.symmetric.hexagonators.hexR a b c).inv) ∧
      IsGoodCell (B.toSymMonBicat.symmetric.hexagonators.hexS a b c).hom ∧
        IsGoodCell (B.toSymMonBicat.symmetric.hexagonators.hexS a b c).inv := by
  obtain ⟨hR, hS⟩ := B.cells.hexagonators a b c
  constructor
  · obtain ⟨A₁, hA₁, pA₁, -⟩ := hasSegments_assocApp a b c
    obtain ⟨S₁, hS₁, pS₁, -⟩ := hasSegments_bApp a (B.toSymMonBicat.monoidal.tensorObj b c)
    obtain ⟨A₂, hA₂, pA₂, -⟩ := hasSegments_assocApp b c a
    obtain ⟨S₂, hS₂, pS₂⟩ := hasSegments_bApp a b
    obtain ⟨T, t, t', q, -⟩ := hasSegments_tensorHom pS₂ (hasSegments_id c)
    obtain ⟨A₃, hA₃, pA₃, -⟩ := hasSegments_assocApp b a c
    obtain ⟨S₃, hS₃, pS₃⟩ := hasSegments_bApp a c
    obtain ⟨U, u, u', r, -⟩ := hasSegments_tensorHom (hasSegments_id b) pS₃
    simp only [IsSummandMatch, IsSummandSwap, Function.comp_apply, id_eq]
      at hA₁ hA₂ hA₃ hS₁ hS₂ hS₃ t t' u u'
    have e : (A₂ ∘ S₁) ∘ A₁ = (U ∘ A₃) ∘ T := boundingTensor_ext (congrFun (boundingTensor_ext
      (fun p => by simp [hA₁, hA₂, hA₃, hS₁, hS₂, hS₃, t, u'])
      fun p => by simp [hA₁, hA₂, hA₃, hS₁, hS₂, t, u]))
      fun p => by simp [hA₁, hA₂, hA₃, hS₁, hS₃, t', u']
    exact isGoodCell_of_isLineClass _ hR (hasSegments_comp pA₁ (hasSegments_comp pS₁ pA₂))
      (e ▸ hasSegments_comp q (hasSegments_comp pA₃ r))
  · obtain ⟨A₁, hA₁, pA₁, -⟩ := hasSegments_assocInvApp a b c
    obtain ⟨S₁, hS₁, pS₁, -⟩ := hasSegments_bApp (B.toSymMonBicat.monoidal.tensorObj a b) c
    obtain ⟨A₂, hA₂, pA₂, -⟩ := hasSegments_assocInvApp c a b
    obtain ⟨S₂, hS₂, pS₂⟩ := hasSegments_bApp b c
    obtain ⟨T, t, t', q, -⟩ := hasSegments_tensorHom (hasSegments_id a) pS₂
    obtain ⟨A₃, hA₃, pA₃, -⟩ := hasSegments_assocInvApp a c b
    obtain ⟨S₃, hS₃, pS₃⟩ := hasSegments_bApp a c
    obtain ⟨U, u, u', r, -⟩ := hasSegments_tensorHom pS₃ (hasSegments_id b)
    simp only [IsSummandMatch, IsSummandSwap, Function.comp_apply, id_eq]
      at hA₁ hA₂ hA₃ hS₁ hS₂ hS₃ t t' u u'
    have e : (A₂ ∘ S₁) ∘ A₁ = (U ∘ A₃) ∘ T := boundingTensor_ext
      (fun p => by simp [hA₁, hA₂, hA₃, hS₁, hS₃, t, u])
      (congrFun (boundingTensor_ext (fun p => by simp [hA₁, hA₂, hA₃, hS₁, hS₂, t', u'])
        fun p => by simp [hA₁, hA₂, hA₃, hS₁, hS₂, hS₃, t', u]))
    exact isGoodCell_of_isLineClass _ hS (hasSegments_comp pA₁ (hasSegments_comp pS₁ pA₂))
      (e ▸ hasSegments_comp q (hasSegments_comp pA₃ r))

/-- **The syllepsis is good.** -/
theorem isGoodCell_syllepsis (a b : B.toSymMonBicat.carrier) :
    IsGoodCell (B.toSymMonBicat.symmetric.syllepsis.app a b).hom ∧
      IsGoodCell (B.toSymMonBicat.symmetric.syllepsis.app a b).inv := by
  obtain ⟨Φ, ⟨Φ₁, Φ₂⟩, hA, -⟩ := hasSegments_bApp a b
  obtain ⟨Ψ, ⟨Ψ₁, Ψ₂⟩, hV, -⟩ := hasSegments_bInvApp b a
  obtain rfl : Φ = Ψ := boundingTensor_ext (fun p => (Φ₁ p).trans (Ψ₁ p).symm)
    fun p => (Φ₂ p).trans (Ψ₂ p).symm
  exact isGoodCell_of_isLineClass _ (B.cells.syllepsis a b) hA hV

end BordismPresentation.Signature

end
