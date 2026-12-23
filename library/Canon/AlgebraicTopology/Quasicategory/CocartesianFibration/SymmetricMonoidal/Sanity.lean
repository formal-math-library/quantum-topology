import Canon.AlgebraicTopology.Quasicategory.CocartesianFibration
import Canon.AlgebraicTopology.Quasicategory.CocartesianFibration.SymmetricMonoidal
import Canon.Lemmas.AdditionalLemmas.OrderedMonoidFibration
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianOfComposite
import Canon.Lemmas.InfinityCat.CoCartesianSameSource
import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.Lemmas.InfinityCat.Operators.TensorFunctorial
import Canon.Lemmas.InfinityCat.RelativeLocalization.CoherentIso
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.UnitObjects
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Data.ENat.Basic

/-!
# Tests of symmetric monoidal coCartesian fibrations

* Every choice of the tensor product gives the same notion.
* The identity is a symmetric monoidal coCartesian fibration, and so are composites and the map of
  every symmetric monoidal infinity-category to the trivial one.
* Between ordered commutative monoids the notion is explicit.  The projection of a product to a
  factor is a symmetric monoidal coCartesian fibration.
* None of the three conditions can be left out.  On the natural numbers under multiplication,
  positivity is a symmetric monoidal functor to the truth values and a coCartesian fibration, but
  coCartesian edges are not closed under tensor products; squaring is a symmetric monoidal functor
  and no coCartesian fibration; the constant map to infinity satisfies the other two conditions and
  is no symmetric monoidal functor.
-/

namespace AdditionalLemmas

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

section General

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {F : C.total ⟶ D.total}

/-- Every choice of the tensor product takes the same pairs of edges to coCartesian ones. -/
theorem isCoCartesianEdge_tensor_of_isTensorProduct (h : C.IsSymmetricMonoidalFunctor D F)
    (hF : InnerFibration (underlyingMap F h.1)) {T T' : (underlying C.proj : SSet.{u}) ⊗
      (underlying C.proj : SSet.{u}) ⟶ (underlying C.proj : SSet.{u})}
    (hT : C.IsTensorProduct T) (hT' : C.IsTensorProduct T')
    (e e' : (underlying C.proj : SSet.{u}) _⦋1⦌)
    (he : IsCoCartesianEdge (underlyingMap F h.1) (T.app (op ⦋1⦌) (e, e'))) :
    IsCoCartesianEdge (underlyingMap F h.1) (T'.app (op ⦋1⦌) (e, e')) := by
  have := FoundationalLemmas.quasicategory_underlying C
  have := FoundationalLemmas.quasicategory_underlying D
  obtain ⟨H, rfl, rfl, hH⟩ := FoundationalLemmas.areNaturallyEquivalent_of_isTensorProduct hT hT'
  exact isCoCartesianEdge_app_end hF H (e, e') he fun k =>
    isCoCartesianEdge_of_invStruct _ (hH k).nonempty_invStruct

/-- The identity is a symmetric monoidal coCartesian fibration. -/
theorem isSymmetricMonoidalCoCartesianFibration_id (C : SymmetricMonoidalInfinityCategory.{u}) :
    IsSymmetricMonoidalCoCartesianFibration C C (𝟙 _) := by
  have h : underlyingMap (𝟙 C.total) (Category.id_comp C.proj) = 𝟙 _ :=
    (cancel_mono (underlying C.proj).ι).1 (by simp [underlyingMap_ι])
  refine ⟨⟨Category.id_comp _, fun e he => he⟩, ?_, fun T _ e e' _ _ => ?_⟩
  · exact h ▸ isCoCartesianFibration_id _
  · exact h ▸ isCoCartesianEdge_id _

/-- Every symmetric monoidal infinity-category is a symmetric monoidal coCartesian fibration over
the trivial one. -/
theorem isSymmetricMonoidalCoCartesianFibration_proj
    (C : SymmetricMonoidalInfinityCategory.{u}) :
    IsSymmetricMonoidalCoCartesianFibration C ⟨NFin.{u}, 𝟙 _, inferInstance⟩ C.proj := by
  have := FoundationalLemmas.quasicategory_underlying C
  have := FoundationalLemmas.quasicategory_underlying ⟨NFin.{u}, 𝟙 _, inferInstance⟩
  have hpt {Δ : SimplexCategoryᵒᵖ} (a b : (underlying (𝟙 NFin.{u}) : SSet.{u}).obj Δ) : a = b :=
    Subtype.ext (eq_of_mem_ofSimplex_vertex _ a.2 b.2)
  let z : (underlying (𝟙 NFin.{u}) : SSet.{u}) _⦋0⦌ :=
    ⟨NFin.pt 1, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  have h : C.IsSymmetricMonoidalFunctor ⟨NFin.{u}, 𝟙 _, inferInstance⟩ C.proj :=
    ⟨Category.comp_id _, fun _ _ => isCoCartesianEdge_id _⟩
  have : InnerFibration (underlyingMap (q := 𝟙 NFin.{u}) C.proj h.1) :=
    (quasicategory_iff_of_isTerminal _ (Limits.IsTerminal.ofUniqueHom (fun _ => SSet.const z)
      fun _ _ => hom_ext_ofSimplex_vertex _ _ _)).1 ‹_›
  refine ⟨h, ⟨this, fun x f _ => ⟨_, (Edge.id x).src_eq, hpt _ _,
    isCoCartesianEdge_of_invStruct _ ⟨(Edge.InvStruct.invStructId x).ofEq rfl⟩⟩⟩,
    fun T _ e e' he he' => ?_⟩
  obtain ⟨I⟩ := he.invStruct_of_degenerate (s := z) (hpt _ _)
  obtain ⟨I'⟩ := he'.invStruct_of_degenerate (s := z) (hpt _ _)
  let J : (LocalizationExistence.pairEdge (Edge.mk' e) (Edge.mk' e')).InvStruct :=
    ⟨LocalizationExistence.pairEdge I.inv I'.inv,
      (LocalizationExistence.pairCompStruct I.homInvId I'.homInvId).ofEq rfl rfl rfl,
      (LocalizationExistence.pairCompStruct I.invHomId I'.invHomId).ofEq rfl rfl rfl⟩
  exact isCoCartesianEdge_of_invStruct _ ⟨(J.map T).ofEq rfl⟩

/-- Symmetric monoidal coCartesian fibrations are closed under composition. -/
theorem isSymmetricMonoidalCoCartesianFibration_comp {E : SymmetricMonoidalInfinityCategory.{u}}
    {G : D.total ⟶ E.total} (hF : IsSymmetricMonoidalCoCartesianFibration C D F)
    (hG : IsSymmetricMonoidalCoCartesianFibration D E G) :
    IsSymmetricMonoidalCoCartesianFibration C E (F ≫ G) := by
  have := FoundationalLemmas.quasicategory_underlying D
  have := FoundationalLemmas.quasicategory_underlying E
  let p := underlyingMap F hF.1.1
  let q := underlyingMap G hG.1.1
  have hp : IsCoCartesianFibration p := hF.2
  have hq : IsCoCartesianFibration q := hG.2
  have h : C.IsSymmetricMonoidalFunctor E (F ≫ G) :=
    ⟨by rw [Category.assoc, hG.1.1, hF.1.1], fun e he => hG.1.2 _ (hF.1.2 e he)⟩
  have hpq : underlyingMap (F ≫ G) h.1 = p ≫ q :=
    (cancel_mono (underlying E.proj).ι).1 (by simp [p, q, underlyingMap_ι, underlyingMap_ι_assoc])
  have hin : InnerFibration (p ≫ q) :=
    ⟨innerFibrations.comp_mem p q hp.1.mem hq.1.mem⟩
  have hlift (x : (underlying C.proj : SSet.{u}) _⦋0⦌) (f : (underlying E.proj : SSet.{u}) _⦋1⦌)
      (hf : (underlying E.proj : SSet.{u}).δ 1 f = (p ≫ q).app _ x) :
      ∃ e, (underlying C.proj : SSet.{u}).δ 1 e = x ∧ (p ≫ q).app _ e = f ∧
        IsCoCartesianEdge p e ∧ IsCoCartesianEdge q (p.app _ e) := by
    obtain ⟨e₁, hs₁, he₁, hc₁⟩ := hq.2 (p.app _ x) f hf
    obtain ⟨e, hs, he, hc⟩ := hp.2 x e₁ hs₁
    exact ⟨e, hs, (congrArg (q.app _) he).trans he₁, hc, he ▸ hc₁⟩
  have hedge (e : (underlying C.proj : SSet.{u}) _⦋1⦌) (he : IsCoCartesianEdge (p ≫ q) e) :
      IsCoCartesianEdge p e ∧ IsCoCartesianEdge q (p.app _ e) := by
    obtain ⟨w, hs, hw, hc, hc'⟩ := hlift _ ((p ≫ q).app _ e) (δ_naturality_apply (p ≫ q) 1 e).symm
    have h₁ := he.app_of_same_source hin hq.1 p (hc.comp_of_app hc') hs.symm hw hc'
    exact ⟨he.of_comp hp.1 h₁, h₁⟩
  refine ⟨h, hpq ▸ ⟨hin, fun x f hf => ?_⟩, fun T hT e e' he he' => ?_⟩
  · obtain ⟨e, hs, he, hc, hc'⟩ := hlift x f hf
    exact ⟨e, hs, he, hc.comp_of_app hc'⟩
  · rw [hpq] at he he' ⊢
    obtain ⟨T', hT'⟩ := FoundationalLemmas.exists_isTensorProduct D
    refine (hF.3 T hT e e' (hedge e he).1 (hedge e' he').1).comp_of_app ?_
    obtain ⟨H, h₀, h₁, hH⟩ :=
      Operators.areNaturallyEquivalent_lift_comp_tensor hF.1 hT hT' (fst _ _) (snd _ _)
    have hstart : IsCoCartesianEdge q ((ι₀ ≫ H).app (op ⦋1⦌) (e, e')) :=
      h₀ ▸ hG.3 T' hT' _ _ (hedge e he).2 (hedge e' he').2
    have := hq.1
    have hend := isCoCartesianEdge_app_end hq.1 H (e, e') hstart fun k =>
      isCoCartesianEdge_of_invStruct q (hH k).nonempty_invStruct
    rw [h₁] at hend
    exact hend

/-- The two definitions of coCartesian edges in the library agree. -/
theorem isCocartesianEdge_iff {X Y : SSet.{u}} (p : X ⟶ Y) (e : X _⦋1⦌) :
    SSet.IsCocartesianEdge p e ↔ IsCoCartesianEdge p e :=
  ⟨isCoCartesianEdge_of_iso (.refl X) (.refl Y) rfl,
    isCocartesianEdge_of_iso (.refl X) (.refl Y) rfl⟩

/-- A natural equivalence between maps to an infinity-category extends along the coherent
isomorphism. -/
theorem exists_coherentIso_of_areNaturallyEquivalent {K E : SSet.{u}} [Quasicategory E]
    {f g : K ⟶ E} (h : AreNaturallyEquivalent f g) :
    ∃ H : K ⊗ coherentIso.{u} ⟶ E, lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = f ∧
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = g := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  obtain ⟨G, -, hG⟩ := exists_extension_coherentIso (⊥ : K.Subcomplex)
    { app := fun d => ↾fun x => x.2.2.elim
      naturality := fun d d' g => by ext x; exact x.2.2.elim } ((β_ _ _).hom ≫ H)
    (by ext d x; exact x.2.2.elim) fun k => by
      have hk := (hH k).nonempty_invStruct
      refine (congrArg E.IsInvertibleEdge (congrArg SSet.yonedaEquiv ?_)).mp hk
      change _ = lift (𝟙 Δ[1]) (SSet.const k) ≫ (β_ _ _).hom ≫ H
      rw [lift_braiding_hom_assoc]
  have key (i : Fin 2) :
      lift (𝟙 K) (SSet.const (forwardEdge.app _ (stdSimplex.obj₀Equiv.symm i))) ≫ (β_ _ _).hom ≫ G =
        lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H := by
    have h := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) ≫ ·) hG
    simpa [lift_whiskerRight_assoc, SSet.const_comp, lift_braiding_hom_assoc] using h
  have hx₀ : forwardEdge.{u}.app _ (stdSimplex.obj₀Equiv.symm 0) = coherentIso.x₀ :=
    ComposableArrows.ext₀ rfl
  have hx₁ : forwardEdge.{u}.app _ (stdSimplex.obj₀Equiv.symm 1) = coherentIso.x₁ :=
    ComposableArrows.ext₀ rfl
  exact ⟨(β_ _ _).hom ≫ G, hx₀ ▸ (key 0).trans h₀, hx₁ ▸ (key 1).trans h₁⟩

end General

/-! ### Ordered commutative monoids -/

open OrderedMonoid

/-- A monotone map `φ` between ordered commutative monoids, with `1 ≤ φ 1` and
`φ x * φ y ≤ φ (x * y)`, is a symmetric monoidal coCartesian fibration exactly if it is a
homomorphism, for each `x` and each `y ≥ φ x` there is a least `x' ≥ x` with `y ≤ φ x'`, with
`φ x' = y`, and the products of such pairs `x ≤ x'` are such pairs. -/
theorem isSymmetricMonoidalCoCartesianFibration_familyMap_iff {G H : Type u} [CommMonoid G]
    [PartialOrder G] [MulLeftMono G] [CommMonoid H] [PartialOrder H] [MulLeftMono H] (φ : G →o H)
    (h₁ : 1 ≤ φ 1) (hφ : ∀ x y, φ x * φ y ≤ φ (x * y)) :
    IsSymmetricMonoidalCoCartesianFibration (category G) (category H) (familyMap φ h₁ hφ) ↔
      (φ 1 = 1 ∧ ∀ x y, φ (x * y) = φ x * φ y) ∧
      (∀ x y, φ x ≤ y → ∃ x', φ x' = y ∧ IsLeast {z | x ≤ z ∧ y ≤ φ z} x') ∧
      ∀ x x' y y', IsLeast {z | x ≤ z ∧ φ x' ≤ φ z} x' → IsLeast {z | y ≤ z ∧ φ y' ≤ φ z} y' →
        IsLeast {z | x * y ≤ z ∧ φ (x' * y') ≤ φ z} (x' * y') :=
  ⟨fun h => ⟨(isSymmetricMonoidalFunctor_familyMap_iff φ h₁ hφ).1 h.1,
    (isCoCartesianFibration_underlyingMap_iff φ h₁ hφ).1 h.2,
    (isCoCartesianEdge_tensor_iff φ h₁ hφ).1 h.3⟩,
    fun h => ⟨(isSymmetricMonoidalFunctor_familyMap_iff φ h₁ hφ).2 h.1,
      (isCoCartesianFibration_underlyingMap_iff φ h₁ hφ).2 h.2.1,
      (isCoCartesianEdge_tensor_iff φ h₁ hφ).2 h.2.2⟩⟩

/-- The projection of a product of two ordered commutative monoids to one of them is a symmetric
monoidal coCartesian fibration. -/
theorem isSymmetricMonoidalCoCartesianFibration_snd (G H : Type u) [CommMonoid G]
    [PartialOrder G] [IsOrderedMonoid G] [CommMonoid H] [PartialOrder H] [IsOrderedMonoid H] :
    IsSymmetricMonoidalCoCartesianFibration (category (G × H)) (category H)
      (familyMap (OrderHom.snd : G × H →o H) le_rfl fun x y => (Prod.snd_mul x y).ge) := by
  refine (isSymmetricMonoidalCoCartesianFibration_familyMap_iff _ _ _).2
    ⟨⟨rfl, fun _ _ => rfl⟩, fun x y hxy => ⟨(x.1, y), rfl, ⟨⟨le_rfl, hxy⟩, le_rfl⟩,
      fun z hz => ⟨hz.1.1, hz.2⟩⟩, fun x x' y y' hx hy => ?_⟩
  have key {x x' : G × H} (h : IsLeast {z | x ≤ z ∧ x'.2 ≤ z.2} x') : x'.1 = x.1 :=
    le_antisymm (h.2 (show (x.1, x'.2) ∈ _ from ⟨⟨le_rfl, h.1.1.2⟩, le_rfl⟩)).1 h.1.1.1
  have h₁ : (x' * y').1 = (x * y).1 := congrArg₂ (· * ·) (key hx) (key hy)
  exact ⟨⟨mul_le_mul' hx.1.1 hy.1.1, le_rfl⟩, fun z hz => ⟨h₁.le.trans hz.1.1, hz.2⟩⟩

/-- Positivity, from the natural numbers under multiplication to the truth values under
conjunction, is no symmetric monoidal coCartesian fibration: the edge from `0` to `1` is
coCartesian and its tensor product with the object `2`, the edge from `0` to `2`, is not. -/
theorem not_isSymmetricMonoidalCoCartesianFibration_positive :
    ¬ IsSymmetricMonoidalCoCartesianFibration (category ℕ) (category Bool)
      (familyMap positive le_rfl fun m n => (positive_mul m n).ge) := by
  intro h
  have h' := ((isCoCartesianEdge_tensor_iff _ _ _).1 h.3 0 1 2 2
    ⟨⟨zero_le_one, le_rfl⟩, fun n hn => ?_⟩ ⟨⟨le_rfl, le_rfl⟩, fun n hn => hn.1⟩).2
    (show 1 ∈ _ from ⟨by simp, by decide⟩)
  · simp at h'
  · by_contra hn'
    obtain rfl : n = 0 := by omega
    exact absurd hn.2 (by decide)

/-- Squaring, from the natural numbers under multiplication to themselves, is no symmetric
monoidal coCartesian fibration: the edge from `1` to `2` has no lift. -/
theorem not_isSymmetricMonoidalCoCartesianFibration_square :
    ¬ IsSymmetricMonoidalCoCartesianFibration (category ℕ) (category ℕ)
      (familyMap square le_rfl fun m n => (square_mul m n).ge) := by
  intro h
  obtain ⟨n, hn, -⟩ := (isCoCartesianFibration_underlyingMap_iff _ _ _).1 h.2 1 2 (by decide)
  change n ^ 2 = 2 at hn
  have : n < 2 := by nlinarith
  interval_cases n <;> simp at hn

/-- The constant map to infinity, from the natural numbers to the extended natural numbers under
multiplication, is no symmetric monoidal coCartesian fibration: infinity is not the unit. -/
theorem not_isSymmetricMonoidalCoCartesianFibration_top :
    ¬ IsSymmetricMonoidalCoCartesianFibration (category ℕ) (category ℕ∞)
      (familyMap (OrderHom.const ℕ ⊤) le_top fun _ _ => le_top) := by
  intro h
  have := ((isSymmetricMonoidalFunctor_familyMap_iff _ _ _).1 h.1).1
  simp at this

end AdditionalLemmas
