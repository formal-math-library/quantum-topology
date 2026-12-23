import Canon.InfinityCat.EquivalentOver.Sanity
import Canon.InfinityCat.Equivalence.Sanity
import Canon.InfinityCat.PrL
import Canon.InfinityCat.ProjectionMap.Sanity
import Canon.InfinityCat.Rigid
import Canon.InfinityCat.StableTensorProduct.Sanity
import Canon.InfinityCat.SymmetricMonoidalFunctor.Sanity
import Canon.Lemmas.InfinityCat.CoCartesianComposition
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.CompactAdjoint
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.JoinFamiliesSquare
import Canon.Lemmas.InfinityCat.Monadicity.Precomposition
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.UnderlyingEquivalence
import Canon.Lemmas.SSet.ConeSpaceInitial

/-!
# Tests for rigid symmetric monoidal infinity-categories

An idempotent category with compact unit, as spectra are, is rigid, and so is the zero category;
in a rigid category the dualisable objects are compact.  For
join-semilattices, leaving stability aside, the identity is
continuous and linear, the codiagonal of the truth values is only laxly linear and the constant at
truth is not continuous.  Every join-semilattice has it as tensor square among presentable
stable infinity-categories; for the two truth values the functor back is no multiplication, and
they are not rigid.
-/

namespace InfinityCat.RigidSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SymmetricMonoidalInfinityCategory JoinFam

universe v w

variable {A B : SymmetricMonoidalInfinityCategory.{w}}

/-! ### Properties -/

/-- The universal functor carries `(a, b)` to the exterior product of `a` and `b`: in any tensor
triple on `i 0 a` and `i 1 b` the product is equivalent to its value. -/
theorem exists_isStableTensorProduct_exteriorProduct {i : Fin 2 → (A.total ⟶ B.total)}
    (h : A.IsSelfTensorSquare.{v} B i) :
    ∃ (h' : ∀ k, i k ≫ B.proj = A.proj)
      (P : (underlying A.proj : SSet.{w}) ⊗ (underlying A.proj : SSet.{w}) ⟶
        (underlying B.proj : SSet.{w})),
      IsStableTensorProduct.{v} P ∧
      ∀ (a b : (underlying A.proj : SSet.{w}) _⦋0⦌) (x : B.total _⦋0⦌)
        (p : (underlying B.proj : SSet.{w}) _⦋0⦌)
        (r₀ : Edge x ((underlyingMap (i 0) (h' 0)).app _ a).1)
        (r₁ : Edge x ((underlyingMap (i 1) (h' 1)).app _ b).1) (t : Edge x p.1),
        B.IsTensorTriple r₀ r₁ t → ∃ e : Edge p (P.app _ (a, b)), IsInvertibleEdge e := by
  obtain ⟨-, h₀, T, hT, hP⟩ := h
  refine ⟨fun k => (h₀ k).1, _, hP, fun a b x p r₀ r₁ t ht => ?_⟩
  obtain ⟨-, θ, -⟩ := Operators.exists_iso_of_isTensorTriple (C := B) ht
  let z : ((underlying A.proj : SSet.{w}) ⊗ (underlying A.proj : SSet.{w})) _⦋0⦌ := (a, b)
  obtain ⟨j⟩ := Operators.nonempty_tensor_objColour_iso hT
    (fst _ _ ≫ underlyingMap (i 0) (h₀ 0).1) (snd _ _ ≫ underlyingMap (i 1) (h₀ 1).1) z
  have : SSet.Quasicategory (underlying B.proj : SSet.{w}) := (underlyingQCat B).property
  let k := (Operators.underlyingToColours B).preimageIso (θ.symm ≪≫ j)
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq k.hom
  exact ⟨g, (isInvertibleEdge_iff_isIso_class g).2 (hg ▸ k.isIso_hom)⟩

/-- Colimit-preserving endofunctors of the square that agree on exterior products are naturally
equivalent. -/
theorem areNaturallyEquivalent_of_isSelfTensorSquare {i : Fin 2 → (A.total ⟶ B.total)}
    (h : A.IsSelfTensorSquare.{v} B i) :
    ∃ P : (underlying A.proj : SSet.{w}) ⊗ (underlying A.proj : SSet.{w}) ⟶
        (underlying B.proj : SSet.{w}),
      ∀ f g : (underlying B.proj : SSet.{w}) ⟶ (underlying B.proj : SSet.{w}),
        PreservesSmallColimits.{v} f → PreservesSmallColimits.{v} g → P ≫ f = P ≫ g →
          AreNaturallyEquivalent f g := by
  obtain ⟨-, h₀, T, -, hT⟩ := h
  exact ⟨_, fun f g hf hg e =>
    StableTensorProductSanity.areNaturallyEquivalent_of_comp_eq hT hf hg e⟩

/-- **Tensor squares are unique.**  Two tensor squares of `A` have equivalent underlying
infinity-categories, by a colimit-preserving functor that respects exterior products. -/
theorem exists_isEquivalence_of_isSelfTensorSquare {B' : SymmetricMonoidalInfinityCategory.{w}}
    {i : Fin 2 → (A.total ⟶ B.total)} {i' : Fin 2 → (A.total ⟶ B'.total)}
    (h : A.IsSelfTensorSquare.{v} B i) (h' : A.IsSelfTensorSquare.{v} B' i') :
    ∃ (P : (underlying A.proj : SSet.{w}) ⊗ (underlying A.proj : SSet.{w}) ⟶
        (underlying B.proj : SSet.{w}))
      (P' : (underlying A.proj : SSet.{w}) ⊗ (underlying A.proj : SSet.{w}) ⟶
        (underlying B'.proj : SSet.{w}))
      (f : (underlying B.proj : SSet.{w}) ⟶ (underlying B'.proj : SSet.{w})),
      IsStableTensorProduct.{v} P ∧ IsStableTensorProduct.{v} P' ∧
        PreservesSmallColimits.{v} f ∧ IsEquivalence f ∧ AreNaturallyEquivalent (P ≫ f) P' := by
  have := A.isSymmetricMonoidal.isCoCartesianFibration.1
  have := quasicategory_fibre A.proj (NFin.pt 1)
  obtain ⟨-, h₀, T, -, hT⟩ := h
  obtain ⟨-, h₀', T', -, hT'⟩ := h'
  obtain ⟨f, hf⟩ := StableTensorProductSanity.exists_isEquivalence_of_isStableTensorProduct hT hT'
  exact ⟨_, _, f, hT, hT', hf⟩

/-- The multiplication carries tensor products of the square to tensor products, in particular
the exterior product of two objects to their tensor product. -/
theorem isTensorTriple_map_of_isMultiplication {i : Fin 2 → (A.total ⟶ B.total)}
    {m : B.total ⟶ A.total} (h : A.IsMultiplication.{v} i m) {x a b w : B.total _⦋0⦌}
    {r₀ : Edge x a} {r₁ : Edge x b} {t : Edge x w} (ht : B.IsTensorTriple r₀ r₁ t) :
    A.IsTensorTriple (r₀.map m) (r₁.map m) (t.map m) := by
  obtain ⟨-, hm, -⟩ := h
  have e : ∀ {y z : B.total _⦋0⦌} (f : Edge y z),
      A.proj.app _ (f.map m).edge = B.proj.app _ f.edge := fun f =>
    ConcreteCategory.congr_hom (congr_app hm.1 (op ⦋1⦌)) f.edge
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩ := ht
  exact ⟨⟨(e r₀).trans h₁, hm.2 _ h₂⟩, ⟨(e r₁).trans h₃, hm.2 _ h₄⟩, (e t).trans h₅, hm.2 _ h₆⟩

/-- Both composites of the multiplication with the inclusions fix every object up to an
invertible edge. -/
theorem exists_isInvertibleEdge_of_isMultiplication {i : Fin 2 → (A.total ⟶ B.total)}
    {m : B.total ⟶ A.total} (h : A.IsMultiplication.{v} i m) (k : Fin 2) (a : A.total _⦋0⦌) :
    ∃ e : Edge ((i k ≫ m).app _ a) a, IsInvertibleEdge e := by
  obtain ⟨-, -, -, he⟩ := h
  obtain ⟨H, h₀, h₁, -, hinv⟩ := (he k).exists_invertibleTransformation
  obtain ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩ := hinv a
  have hs : A.total.δ 1 (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ H)) =
      (i k ≫ m).app _ a := by rw [δ_one_component, h₀]
  have ht : A.total.δ 0 (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ H)) = a := by
    rw [δ_zero_component, h₁]
    rfl
  exact ⟨Edge.mk _ hs ht, isInvertibleEdge_of_edge_eq
    (f := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ H))) rfl
    ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩⟩

private theorem edge_eq_of_compStruct {D : Type w} [Category.{0} D] {x y z : (nerve D) _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (c : Edge.CompStruct f g h)
    (hg : g.edge = (nerve D).σ 0 y) : h.edge = f.edge := by
  obtain rfl : y = z := by
    rw [← g.tgt_eq, hg]
    exact (δ_comp_σ_self_apply (S := nerve D) (i := (0 : Fin 1)) y).symm
  obtain rfl : g = Edge.id y := Edge.ext hg
  have e := (nerve.homEquiv_comp c).symm.trans
    ((congrArg (_ ≫ ·) (nerve.homEquiv_id y)).trans (Category.comp_id _))
  exact congrArg Edge.edge (nerve.homEquiv.injective e)

/-- A coCartesian edge into the image of `c` under a composite of the multiplication with an
inclusion gives one into `c` over the same map of pointed finite sets. -/
private theorem exists_coCartesianEdge_of_isMultiplication {i : Fin 2 → (A.total ⟶ B.total)}
    {m : B.total ⟶ A.total} (h : A.IsMultiplication.{v} i m) (k : Fin 2) {y c : A.total _⦋0⦌}
    (r : Edge y ((i k ≫ m).app _ c)) {φ : (NFin.{w}) _⦋1⦌} (hφ : A.proj.app _ r.edge = φ)
    (hr : IsCoCartesianEdge A.proj r.edge) :
    ∃ r' : Edge y c, A.proj.app _ r'.edge = φ ∧ IsCoCartesianEdge A.proj r'.edge := by
  have hp := A.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have := quasicategory_of_innerFibration A.proj
  obtain ⟨-, -, -, he⟩ := h
  obtain ⟨H, e₀, e₁, hq, hinv⟩ := (he k).exists_invertibleTransformation
  let u := SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ H)
  have hs : A.total.δ 1 u = (i k ≫ m).app _ c := by rw [δ_one_component, e₀]
  have ht : A.total.δ 0 u = c := by
    rw [δ_zero_component, e₁]
    rfl
  let e : Edge ((i k ≫ m).app _ c) c := Edge.mk u hs ht
  have hi : IsInvertibleEdge e :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' u) rfl (hinv c)
  obtain ⟨r', ⟨C⟩⟩ := exists_compStruct r e
  have hr' : A.proj.app _ r'.edge = A.proj.app _ r.edge :=
    edge_eq_of_compStruct (C.map A.proj) (app_component_eq hq c)
  refine ⟨r', hr'.trans hφ, ?_⟩
  exact C.d₁ ▸ IsCoCartesianEdge.comp_triangle hp C.simplex (C.d₂.symm ▸ hr)
    (C.d₀.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hp e
      ((isInvertibleEdge_iff_edge e).1 hi))

/-- On exterior products the multiplication is the tensor product: the tensor product in the
square of `a ⊠ 1` and `1 ⊠ b` goes to a tensor product of `a` and `b`. -/
theorem exists_isTensorTriple_of_isMultiplication {i : Fin 2 → (A.total ⟶ B.total)}
    {m : B.total ⟶ A.total} (h : A.IsMultiplication.{v} i m) {x w : B.total _⦋0⦌}
    {a b : A.total _⦋0⦌} {r₀ : Edge x ((i 0).app _ a)} {r₁ : Edge x ((i 1).app _ b)}
    {t : Edge x w} (ht : B.IsTensorTriple r₀ r₁ t) :
    ∃ (s₀ : Edge (m.app _ x) a) (s₁ : Edge (m.app _ x) b),
      A.IsTensorTriple s₀ s₁ (t.map m) := by
  obtain ⟨h₀, h₁, h₂⟩ := isTensorTriple_map_of_isMultiplication h ht
  obtain ⟨s₀, hs₀⟩ := exists_coCartesianEdge_of_isMultiplication h 0 (r₀.map m) h₀.1 h₀.2
  obtain ⟨s₁, hs₁⟩ := exists_coCartesianEdge_of_isMultiplication h 1 (r₁.map m) h₁.1 h₁.2
  exact ⟨s₀, s₁, hs₀, hs₁, h₂⟩

/-- In a rigid category some multiplication carries compact objects to compact objects, as its
right adjoint preserves filtered colimits. -/
theorem exists_isMultiplication_isCardinalCompact_app (h : A.IsRigid.{v}) :
    ∃ (B : SymmetricMonoidalInfinityCategory.{w}) (i : Fin 2 → (A.total ⟶ B.total))
      (m : B.total ⟶ A.total) (hm : IsSymmetricMonoidalFunctor B A m),
      A.IsMultiplication.{v} i m ∧ ∀ x : (underlyingQCat B).obj _⦋0⦌,
        SSet.IsCardinalCompact.{v} Cardinal.aleph0 x →
          SSet.IsCardinalCompact.{v} Cardinal.aleph0 ((underlyingFunctor hm).hom.app _ x) := by
  obtain ⟨-, -, B, i, -, m, hm, R, adj, hmul, hR, -⟩ := h
  exact ⟨B, i, m, hm, hmul, fun x hx =>
    adj.isCardinalCompact_app (fun K hK p c _ hc => hR K hK p c hc) hx⟩

/-- In a rigid category every dualisable object is compact, as its unit is. -/
theorem isCardinalCompact_of_isDualisable (h : A.IsRigid.{v})
    {x : (underlying A.proj : SSet.{w}) _⦋0⦌} (hx : IsDualisable A.proj x) :
    SSet.IsCardinalCompact.{v} Cardinal.aleph0 x :=
  Operators.isCardinalCompact_of_isDualisable h.1.1 h.2.1 hx

/-- In a rigid category the right adjoint of some multiplication is linear: for all objects `a`
and `b`, and `a` put in either factor, it carries a tensor product of `b` and `a` to one of its
value at `b` and the exterior product of `a` with the unit, up to an invertible edge. -/
theorem exists_isInvertibleEdge_rightAdjoint (h : A.IsRigid.{v}) :
    ∃ (B : SymmetricMonoidalInfinityCategory.{w}) (i : Fin 2 → (A.total ⟶ B.total))
      (m : B.total ⟶ A.total) (hm : IsSymmetricMonoidalFunctor B A m)
      (R : underlyingQCat A ⟶ underlyingQCat B) (_ : Adjunction (underlyingFunctor hm) R),
      A.IsMultiplication.{v} i m ∧
        ∀ (k : Fin 2) (a b : (underlyingQCat A).obj _⦋0⦌),
          ∃ (P : (underlyingQCat B).obj _⦋0⦌) (Q : (underlyingQCat A).obj _⦋0⦌)
            (y : A.total _⦋0⦌) (s₀ : Edge y b.1) (s₁ : Edge y a.1) (t : Edge y Q.1)
            (x : B.total _⦋0⦌) (r₀ : Edge x (R.hom.app _ b).1)
            (r₁ : Edge x ((i k).app _ a.1)) (t' : Edge x P.1) (d : Edge P (R.hom.app _ Q)),
            A.IsTensorTriple s₀ s₁ t ∧ B.IsTensorTriple r₀ r₁ t' ∧ IsInvertibleEdge d := by
  obtain ⟨-, -, B, i, hi, m, hm, R, adj, hmul, -, hd⟩ := h
  refine ⟨B, i, m, hm, R, adj, hmul, fun k a b => ?_⟩
  obtain ⟨P, Q, d, ⟨x, r₀, r₁, t', y, s₀, s₁, t, -, -, -, -, hB, hA, -⟩, hdi⟩ := hd k a b
  obtain ⟨s, hs⟩ := exists_coCartesianEdge_of_isMultiplication hmul k (c := a.1) s₁
    hA.2.1.1 hA.2.1.2
  exact ⟨P, Q, y, s₀, s, t, x, r₀, r₁, t', d, ⟨hA.1, hs, hA.2.2⟩, hB, hdi⟩

/-- An idempotent category with compact unit is rigid, as the infinity-category of spectra is:
if `A` is its own tensor square by two identities then the multiplication and its right adjoint
are identities. -/
theorem isRigid_of_isSelfTensorSquare_id
    (hA : A.IsPresentablyStableSymmetricMonoidal.{v})
    (hu : ∀ x, A.IsUnitObject x → SSet.IsCardinalCompact.{v} Cardinal.aleph0 x)
    (h : A.IsSelfTensorSquare.{v} A fun _ => 𝟙 A.total) : A.IsRigid.{v} := by
  have hid := isSymmetricMonoidalFunctor_id A
  have := A.isSymmetricMonoidal.isCoCartesianFibration.1
  have : SSet.Quasicategory (underlying A.proj : SSet.{w}) := (underlyingQCat A).property
  have hq : IsEquivalence (underlyingMap (𝟙 A.total) hid.1) :=
    EquivalenceSanity.isEquivalence_id (underlying A.proj : SSet.{w})
  refine ⟨hA, hu, A, fun _ => 𝟙 A.total, fun _ => Category.id_comp _, 𝟙 A.total, hid,
    underlyingFunctor hid, ?_⟩
  have e : underlyingFunctor hid = 𝟙 (underlyingQCat A) := ObjectProperty.hom_ext _ rfl
  obtain ⟨adj⟩ : Nonempty (Adjunction (underlyingFunctor hid) (underlyingFunctor hid)) := by
    rw [e]; exact ⟨Adjunction.identity _⟩
  have hp : SSet.PreservesSmallColimits.{v} (underlyingMap (𝟙 A.total) hid.1) :=
    PresentableObj.preservesSmallColimits_id (underlying A.proj : SSet.{w})
  refine ⟨adj, ⟨h, hid, hp, fun _ => ?_⟩, hp, fun k a b => ?_⟩
  · rw [Category.comp_id]
    exact EquivalentOverSanity.areNaturallyEquivalentOver_refl _ _
  · obtain ⟨P, Q, d, hd⟩ := Operators.exists_isProjectionMap hid adj b
      ((underlyingMap (𝟙 A.total) (Category.id_comp _)).app _ a)
    refine ⟨P, Q, d, hd, ?_⟩
    obtain ⟨θ, θ', hθ⟩ := Operators.exists_class_of_isProjectionMap hid adj hd
    have hΦ := Operators.isEquivalence_colourMap hid hq
    let Φ := Operators.colourMap hid
    have : (HoCat.functor (underlyingFunctor hid)).IsEquivalence := isEquivalence_hoFunctor_map hq
    let H := Adjunction.homotopyCategoryAdjunction adj
    have := H.isEquivalence_right_of_isEquivalence_left
    have hc : ∀ M, IsIso (Operators.colourCounit hid adj M) := fun M => by
      have : IsIso (H.counit.app (Truncated.HomotopyCategory.mk M)) := inferInstance
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (@Functor.map_isIso _ _ _ _ _ _ _ _ this)
    have := hc b
    have := hc Q
    have : IsIso (Φ.map (θ.hom ≫ (Operators.underlyingToColours A).map
        (Truncated.HomotopyCategory.homMk d.toTruncated))) := by
      refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ (Operators.colourCounit hid adj Q ≫ θ'.inv)
        inferInstance ?_
      exact (congrArg IsIso hθ).mpr IsIso.comp_isIso
    have := isIso_of_reflects_iso (θ.hom ≫ (Operators.underlyingToColours A).map
        (Truncated.HomotopyCategory.homMk d.toTruncated)) Φ
    have := IsIso.of_isIso_comp_left θ.hom ((Operators.underlyingToColours A).map
        (Truncated.HomotopyCategory.homMk d.toTruncated))
    exact (isInvertibleEdge_iff_isIso_class d).2
      (isIso_of_reflects_iso _ (Operators.underlyingToColours A))

/-! ### Join-semilattices -/

variable {L : Type w} [SemilatticeSup L] [OrderBot L]

/-- The map of families of a monotone map. -/
noncomputable abbrev mapOf {L' : Type w} [SemilatticeSup L'] [OrderBot L'] (φ : L →o L') :
    (joinCat L).total ⟶ (joinCat L').total :=
  nerveMap (mapMonotone φ)

/-- **The zero category is the tensor square of every join-semilattice.** -/
theorem isSelfTensorSquare_zero [Small.{v} PUnit.{w + 1}] :
    (joinCat L).IsSelfTensorSquare.{v} (joinCat PUnit.{w + 1})
      fun _ => mapOf (OrderHom.const L PUnit.unit) := by
  refine ⟨isPresentablyStableSymmetricMonoidal_of_unique,
    fun _ => isSymmetricMonoidalFunctor_mapMonotone _ rfl fun _ _ => rfl, ?_⟩
  exact exists_isTensorProduct_isStableTensorProduct _ _

/-- The identity is naturally equivalent to itself over pointed finite sets. -/
theorem areNaturallyEquivalentOver_id :
    AreNaturallyEquivalentOver (joinCat L).proj (𝟙 (joinCat L).total) (𝟙 (joinCat L).total) := by
  have := (joinCat L).isSymmetricMonoidal.isCoCartesianFibration.1
  obtain ⟨H, h₀, h₁, hH⟩ : AreNaturallyEquivalent (𝟙 (joinCat L).total) (𝟙 _) :=
    areNaturallyEquivalent_refl _
  exact areNaturallyEquivalentOver_of_transformation (fst _ _) (ι₀_fst _) (ι₁_fst _)
    (by rw [Category.id_comp]) fun k => isInvertibleEdge_of_edge_eq (f := Edge.id k)
      (by rw [lift_fst]
          change (joinCat L).total.σ 0 k = SSet.yonedaEquiv (SSet.const k)
          rw [← SSet.yonedaEquiv.apply_symm_apply ((joinCat L).total.σ 0 k),
            ← stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero, comp_const])
      (isInvertibleEdge_id k)

/-- **The zero category is rigid**, with identities as inclusions and as multiplication. -/
theorem isRigid_zero [Small.{v} PUnit.{w + 1}] : (joinCat PUnit.{w + 1}).IsRigid.{v} := by
  have hA := isPresentablyStableSymmetricMonoidal_of_unique.{v} (L := PUnit.{w + 1})
  let φ : PUnit.{w + 1} →o PUnit.{w + 1} := OrderHom.id
  have := hA.2.quasicategory
  have hpres : ∀ f : (underlying (proj PUnit.{w + 1}) : SSet.{w}) ⟶
      (underlying (proj PUnit.{w + 1}) : SSet.{w}), PreservesSmallColimits.{v} f := fun f => by
    rw [hom_ext_underlying PUnit.{w + 1} f (𝟙 _)]
    exact PresentableObj.preservesSmallColimits_id _
  refine ⟨hA, fun x _ => ?_, joinCat PUnit.{w + 1}, fun _ => mapOf φ,
    fun _ => nerveMap_mapMonotone_comp_proj φ, mapOf φ,
    isSymmetricMonoidalFunctor_mapMonotone φ rfl fun _ _ => rfl, upperMap φ, ?_⟩
  · have h₁ : (nerveIso PUnit.{w + 1}).hom.app (op ⦋0⦌) x = nerveEquiv.symm PUnit.unit :=
      nerveEquiv.injective (Subsingleton.elim _ _)
    have h₂ : (nerveIso PUnit.{w + 1}).inv.app (op ⦋0⦌) (nerveEquiv.symm PUnit.unit.{w + 1}) =
        x := by
      rw [← h₁]
      exact ConcreteCategory.congr_hom (congr_app (nerveIso PUnit.{w + 1}).hom_inv_id (op ⦋0⦌)) x
    exact h₂ ▸ (isCardinalCompact_nerve_of_exists_le PUnit.unit
      (fun S b ⟨y, hy⟩ _ _ => ⟨y, hy, le_rfl⟩) le_rfl).app_of_iso (nerveIso _).symm
  obtain ⟨adj⟩ := nonempty_adjunction (φ := φ) (ψ := φ) (fun _ _ => Iff.rfl) rfl fun _ _ => rfl
  refine ⟨adj, ⟨⟨hA, fun _ => isSymmetricMonoidalFunctor_mapMonotone _ rfl fun _ _ => rfl, ?_⟩,
    isSymmetricMonoidalFunctor_mapMonotone φ rfl fun _ _ => rfl, hpres _,
      fun _ => ?_⟩, hpres _, fun k a b => ?_⟩
  · exact exists_isTensorProduct_isStableTensorProduct _ _
  · exact areNaturallyEquivalentOver_id
  · obtain ⟨M, rfl⟩ := ProjectionMapSanity.exists_eq_pt b
    obtain ⟨N, hN⟩ := ProjectionMapSanity.exists_eq_pt
      ((underlyingMap (mapOf φ) (nerveMap_mapMonotone_comp_proj φ)).app (op ⦋0⦌) a)
    rw [hN]
    obtain ⟨d, hd⟩ := ProjectionMapSanity.exists_isProjectionMap (φ := φ) (ψ := φ)
      (fun _ _ => Iff.rfl) rfl (fun _ _ => rfl) adj M N
    exact ⟨_, _, d, hd,
      (ProjectionMapSanity.isInvertibleEdge_projectionMap_iff rfl (fun _ _ => rfl) adj hd).2 rfl⟩

/-! ### Continuity and linearity, leaving stability aside -/

/-- **The identity is continuous and linear.** -/
theorem isContinuousLinearAdjoint_id :
    ∃ adj : Adjunction
      (underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone
        (OrderHom.id : Bool →o Bool) rfl fun _ _ => rfl))
      (upperMap (OrderHom.id : Bool →o Bool)),
      IsRigid.IsContinuousLinearAdjoint.{1} (joinCat Bool)
        (i := fun _ => mapOf OrderHom.id) (fun _ => nerveMap_mapMonotone_comp_proj _)
        (isSymmetricMonoidalFunctor_mapMonotone OrderHom.id rfl fun _ _ => rfl) adj := by
  obtain ⟨adj⟩ := nonempty_adjunction (φ := (OrderHom.id : Bool →o Bool)) (ψ := OrderHom.id)
    (fun _ _ => Iff.rfl) rfl fun _ _ => rfl
  refine ⟨adj, ?_, fun k a b => ?_⟩
  · have : (upperMap (OrderHom.id : Bool →o Bool)).hom = 𝟙 _ := by
      change ((fibreIso (L := Bool) 1).inv ≫ nerveMap (memberMap OrderHom.id)) ≫
        (fibreIso (L := Bool) 1).hom = _
      rw [show nerveMap (memberMap (OrderHom.id : Bool →o Bool)) = 𝟙 _ from rfl]
      simp
    rw [this]
    exact fun _ _ _ _ hc => mapsToColimit_of_isIso _ hc
  · obtain ⟨M, rfl⟩ := ProjectionMapSanity.exists_eq_pt b
    obtain ⟨N, hN⟩ := ProjectionMapSanity.exists_eq_pt
      ((underlyingMap (mapOf OrderHom.id) (nerveMap_mapMonotone_comp_proj _)).app (op ⦋0⦌) a)
    rw [hN]
    obtain ⟨d, hd⟩ := ProjectionMapSanity.exists_isProjectionMap (φ := OrderHom.id)
      (ψ := OrderHom.id) (fun _ _ => Iff.rfl) rfl (fun _ _ => rfl) adj M N
    exact ⟨_, _, d, hd,
      (ProjectionMapSanity.isInvertibleEdge_projectionMap_iff rfl (fun _ _ => rfl) adj hd).2 rfl⟩

/-- **The codiagonal of the truth values is only laxly linear.**  The inclusions of the truth
values in their square restrict it to the identity, and its right adjoint, the diagonal, takes
`false` and `(true, false)` to `(true, true)` where linearity asks for `(true, false)`. -/
theorem not_isContinuousLinearAdjoint_or :
    ∃ adj : Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone
        (OrderHom.fst ⊔ OrderHom.snd : Bool × Bool →o Bool) rfl
          fun _ _ => sup_sup_sup_comm _ _ _ _))
        (upperMap (OrderHom.id.prod OrderHom.id : Bool →o Bool × Bool)),
      ¬ IsRigid.IsContinuousLinearAdjoint.{1} (joinCat Bool)
        (i := fun k => nerveMap (mapMonotone (![OrderHom.id.prod (OrderHom.const Bool false),
          (OrderHom.const Bool false).prod OrderHom.id] k)))
        (fun _ => nerveMap_mapMonotone_comp_proj _)
        (isSymmetricMonoidalFunctor_mapMonotone
          (OrderHom.fst ⊔ OrderHom.snd : Bool × Bool →o Bool) rfl
            fun _ _ => sup_sup_sup_comm _ _ _ _) adj := by
  have gc : GaloisConnection (OrderHom.fst ⊔ OrderHom.snd : Bool × Bool →o Bool)
      (OrderHom.id.prod OrderHom.id : Bool →o Bool × Bool) := fun x y =>
    sup_le_iff (a := x.1) (b := x.2) (c := y)
  obtain ⟨adj⟩ := nonempty_adjunction gc rfl fun _ _ => sup_sup_sup_comm _ _ _ _
  refine ⟨adj, fun h => ?_⟩
  obtain ⟨P, Q, d, hd, hinv⟩ :=
    h.2 0 (ProjectionMapSanity.pt true) (ProjectionMapSanity.pt false)
  have hx : (underlyingMap (nerveMap (mapMonotone
      (OrderHom.id.prod (OrderHom.const Bool false) : Bool →o Bool × Bool)))
        (nerveMap_mapMonotone_comp_proj _)).app (op ⦋0⦌) (ProjectionMapSanity.pt true) =
      ProjectionMapSanity.pt (true, false) :=
    Subtype.ext (nerveMap_app_mk₀ (mapMonotone _) (JoinFam.point true))
  change IsProjectionMap _ adj _ ((underlyingMap (nerveMap (mapMonotone
    (OrderHom.id.prod (OrderHom.const Bool false) : Bool →o Bool × Bool)))
      (nerveMap_mapMonotone_comp_proj _)).app (op ⦋0⦌) (ProjectionMapSanity.pt true)) d at hd
  rw [hx] at hd
  exact Bool.false_ne_true (congrArg Prod.snd
    ((ProjectionMapSanity.isInvertibleEdge_projectionMap_iff rfl
      (fun _ _ => sup_sup_sup_comm _ _ _ _) adj hd).1 hinv))

/-- **A right adjoint that is not continuous.**  The zero map of the truth values has the constant
at `true` as right adjoint, which moves the initial object. -/
theorem not_isContinuousLinearAdjoint_const :
    ∃ adj : Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone
        (OrderHom.const Bool false) rfl fun _ _ => rfl)) (upperMap (OrderHom.const Bool true)),
      ¬ IsRigid.IsContinuousLinearAdjoint.{1} (joinCat Bool)
        (i := fun _ => mapOf (OrderHom.const Bool false))
        (fun _ => nerveMap_mapMonotone_comp_proj _)
        (isSymmetricMonoidalFunctor_mapMonotone
          (OrderHom.const Bool false) rfl fun _ _ => rfl) adj := by
  obtain ⟨adj⟩ := nonempty_adjunction (φ := OrderHom.const Bool false)
    (ψ := OrderHom.const Bool true)
    (fun x y => iff_of_true (Bool.false_le y) (Bool.le_true x)) rfl fun _ _ => rfl
  refine ⟨adj, fun h => ?_⟩
  have := ((joinCat Bool).isSymmetricMonoidal.isCoCartesianFibration.1)
  have := quasicategory_fibre (JoinFam.proj Bool) (NFin.pt 1)
  have hi : ∀ c : Bool, (nerveIso Bool).hom.app (op ⦋0⦌) (ProjectionMapSanity.pt c) =
      nerveEquiv.symm c := fun c => by
    refine Eq.trans (congrArg (fibreOneIso.hom.app (op ⦋0⦌)) ?_)
      (fibreOneIso_hom_app (L := Bool) ⟨fun _ => c⟩)
    exact (congrArg ((fibreIso (L := Bool) 1).inv.app (op ⦋0⦌)) (Subtype.ext rfl)).trans
      (ConcreteCategory.congr_hom (congr_app (fibreIso (L := Bool) 1).hom_inv_id (op ⦋0⦌))
        (ComposableArrows.mk₀ (⟨fun _ => c⟩ : Fibre Bool 1)))
  have h₀ : IsHomInitial (underlying (JoinFam.proj Bool) : SSet.{0})
      (ProjectionMapSanity.pt false) := by
    refine (isHomInitial_iff_of_iso (nerveIso Bool) _).1 ((hi false).symm ▸ ?_)
    exact (isHomInitial_nerve_iff_isInitial _).2
      ⟨Limits.IsInitial.ofUniqueHom (fun b => homOfLE (Bool.false_le b))
        fun _ _ => Subsingleton.elim _ _⟩
  have h₁ := isHomInitial_app_of_preservesSmallColimits h.1 h₀
  rw [ProjectionMapSanity.upperMap_pt] at h₁
  have h₂ := (isHomInitial_iff_of_iso (nerveIso Bool) _).2 h₁
  erw [hi] at h₂
  exact absurd (leOfHom (((isHomInitial_nerve_iff_isInitial true).1 h₂).some.to false))
    (by decide)

/-- The underlying infinity-category of the truth values is not stable. -/
theorem not_isStableCategory_underlying_truth :
    ¬ IsStableCategory (underlying (proj Bool) : SSet.{0}) := fun h => by
  obtain ⟨z, hz⟩ := h.exists_zero
  obtain ⟨x, hx⟩ := nerveEquiv.symm.surjective ((nerveIso Bool).hom.app (op ⦋0⦌) z)
  have h' : IsZeroVertex (nerve Bool) (nerveEquiv.symm x) :=
    hx ▸ ⟨(isHomInitial_iff_of_iso (nerveIso Bool) z).2 hz.1,
      (isHomTerminal_iff_of_iso (nerveIso Bool) z).2 hz.2⟩
  have := (isZeroVertex_nerve_iff_isZero x).1 h'
  exact absurd (leOfHom (this.from_ true ≫ this.to_ false)) (by decide)

/-- **The truth values are not their own tensor square**: a tensor square is stable. -/
theorem not_isSelfTensorSquare_truth :
    ¬ (joinCat Bool).IsSelfTensorSquare.{1} (joinCat Bool) fun _ => mapOf OrderHom.id :=
  fun h => not_isStableCategory_underlying_truth h.1.2

/-- **The truth values with disjunction are not rigid.** -/
theorem not_isRigid_truth : ¬ (joinCat Bool).IsRigid.{1} :=
  fun h => not_isStableCategory_underlying_truth h.1.2

/-- **The way back is no multiplication.**  From the square zero the only functor to the truth
values sends everything to falsity, so it does not restrict to the identity. -/
theorem not_isMultiplication_bot :
    ¬ (joinCat Bool).IsMultiplication.{1} (B := joinCat PUnit.{1})
      (fun _ => mapOf (OrderHom.const Bool PUnit.unit))
      (mapOf (OrderHom.const PUnit.{1} false)) := by
  intro h
  obtain ⟨e, g, -, ⟨σ⟩, -⟩ :=
    exists_isInvertibleEdge_of_isMultiplication h 0 (nerveEquiv.symm (JoinFam.point true))
  have hc := congrFun
    (congrArg Subtype.val ((nerve.homEquiv_comp σ).trans (nerve.homEquiv_id _))) (0 : Fin 1)
  obtain ⟨b, -, hb⟩ := Option.bind_eq_some_iff.1 hc
  exact absurd (show true ≤ false from (nerve.homEquiv g).2 b (0 : Fin 1) hb) (by decide)

end InfinityCat.RigidSanity
