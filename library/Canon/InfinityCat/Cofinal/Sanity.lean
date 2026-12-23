import Canon.InfinityCat.Cofinal
import Canon.InfinityCat.Models.FreeNatSet
import Canon.Lemmas.FurtherTheory.InfinityCat.CofinalAnodyne
import Canon.Lemmas.FoundationalLemmas.Cofinal.WeakEquivalence
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.CofinalFinal
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.SiftedConnected
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.Data.Sum.Order

/-!
# Tests for right fibrations, cofinal maps and sifted simplicial sets

## Right fibrations

* `isRightFibration_of_nerve`: a criterion for maps out of the nerve of a preorder.
* `isRightFibration_nerveMap_iff`: the map of nerves induced by a monotone map `f : Q → P` is a
  right fibration exactly when `f` lifts every `p ≤ f b` to some `a ≤ b` and detects the order
  between elements below a common element.
* `isRightFibration_nerveMap_iff_isLowerSet_range`: for an order embedding this says that the
  image is a lower set; so the inclusion of `Fin n` into `ℕ` is a right fibration and the
  successor map of `ℕ` is not.
* `isRightFibration_nerve_iff`: the nerve of a preorder is a right fibration over the point
  exactly when the order is symmetric; the nerve of `ℕ` is not.

## Cofinal maps

* `isCofinal_of_deformation`: a map with a section that is a deformation retraction over the
  target is cofinal; so isomorphisms are cofinal, and the nerve of a preorder with a least
  element, such as `ℕ`, is cofinal over the point.
* `exists_section_of_isCofinal`: a right fibration through which a cofinal map factors has a
  section.
* `exists_le_of_isCofinal`: a cofinal map to the nerve of a preorder is cofinal in the sense of
  order theory; the inclusion of `Fin n` into `ℕ` is not cofinal.
* `not_isCofinal_nerve_sum`: the nerve of a disjoint union of two nonempty preorders is not
  cofinal over the point.

## Sifted simplicial sets

* `nonempty_of_isSifted`: a sifted simplicial set has a vertex.
* `isSifted_stdSimplex_zero`: the point is sifted.
* `exists_upper_bound_of_isSifted_nerve`: a preorder whose nerve is sifted is directed; so the
  nerve of a disjoint union of two nonempty preorders is not sifted.
* `not_isSifted_nerve_withBot_sum`: the nerve of the preorder with a least element and two
  incomparable elements above it is cofinal over the point but not sifted.

## Homotopy lifting, deformation retracts and sifted nerves

* `exists_homotopy_lift_of_isRightFibration`: right fibrations lift homotopies from their
  end at the vertex `1`, relative to a monomorphism.
* `isCofinal_of_retraction_homotopy`: a map with a retraction `r` and a homotopy from the
  identity to `r ≫ p` that is stationary on the source is cofinal; so the inclusion of a
  greatest element is cofinal.
* `isSifted_nerve_of_semilatticeSup`: the nerve of a nonempty join-semilattice is sifted; so
  are the nerve of `ℕ` and the nerve of every nonempty linear order.

## Right adjoints and categories with coproducts

* `isCofinal_nerveMap_of_leftAdjoint`: the nerve of a functor that has a left adjoint is
  cofinal; so is the nerve of the upper adjoint of a Galois connection.
* `isSifted_nerve_of_hasBinaryCoproducts`: the nerve of a nonempty category with binary
  coproducts is sifted.
* `isSifted_nerve_freeNatSet`: the nerve of the category of free `ℕ`-sets is sifted, and this
  category is not filtered.

## Presheaves, final functors and sifted categories

* `isRightFibration_nerveMap_presheafElements`: the nerve of the category of elements of a
  presheaf is a right fibration over the nerve of the base.
* `final_of_isCofinal_nerveMap`: a functor between small categories whose nerve is cofinal is
  a final functor.
* `isSifted_of_isSifted_nerve`: a small category whose nerve is sifted is a sifted category.

## Connected components

* `section_ext_of_isCofinal`: two sections of the projection from a product with a constant
  simplicial set that agree along a cofinal map are equal.
* `isConnected_of_isSifted`: a sifted simplicial set has exactly one connected component; so
  a constant simplicial set with two distinct points is not sifted.

## Right anodyne maps, composites, products and weak equivalences

* `isCofinal_iff_rightAnodyne`: a monomorphism is cofinal exactly when it is right anodyne.
* `isCofinal_comp_iff`: a composite `p ≫ p'` with `p` cofinal is cofinal exactly when `p'` is;
  `not_isCofinal_of_comp`: with `p'` and the composite cofinal, `p` need not be.
* `isCofinal_tensorHom`: a product of cofinal maps is cofinal.
* `isWeakEquivalence_of_isCofinal`: a cofinal map is a weak homotopy equivalence.
-/

namespace InfinityCat.CofinalSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

section RightFibration

variable {P Q : Type u} [Preorder P] [Preorder Q] {T : SSet.{u}}

/-- A criterion for a map `q` from the nerve of a preorder `Q` to be a right fibration, when
the simplices of the target are determined by their vertices: every edge of the target ending
at the image of `b` lifts to an edge `a ≤ b`, and `a ≤ b` holds as soon as `a` and `b` lie
below a common element and their images are joined by an edge. -/
theorem isRightFibration_of_nerve (q : nerve Q ⟶ T)
    (hT : ∀ (n : ℕ) (τ τ' : Δ[n] ⟶ T),
      (∀ v : (Δ[n] : SSet.{u}) _⦋0⦌, τ.app _ v = τ'.app _ v) → τ = τ')
    (h₁ : ∀ (e : T _⦋1⦌) (b : Q), T.δ 0 e = q.app (op ⦋0⦌) (nerveEquiv.symm b) →
      ∃ a, a ≤ b ∧ q.app (op ⦋0⦌) (nerveEquiv.symm a) = T.δ 1 e)
    (h₂ : ∀ (e : T _⦋1⦌) (a b c : Q), a ≤ c → b ≤ c → T.δ 1 e = q.app (op ⦋0⦌) (nerveEquiv.symm a) →
      T.δ 0 e = q.app (op ⦋0⦌) (nerveEquiv.symm b) → a ≤ b) :
    IsRightFibration q := by
  intro n i hi σ₀ τ hcomm
  obtain _ | n := n
  · have hi1 : i = 1 := by
      have : ∀ j : Fin (0 + 2), 0 < j → j = 1 := by decide
      exact this i hi
    subst hi1
    have hv : q.app _ (σ₀.app _ hornOneVertex) = τ.app _ (stdSimplex.obj₀Equiv.symm 1) :=
      congrFun (congrArg (fun f : (Λ[1, 1] : SSet.{u}) ⟶ T ↦ (f.app (op ⦋0⦌) : _ → _)) hcomm)
        hornOneVertex
    obtain ⟨a, hab, ha⟩ := h₁ (yonedaEquiv τ) (nerveEquiv (σ₀.app _ hornOneVertex))
      ((δ_zero_yonedaEquiv τ).trans (hv.symm.trans
        (congrArg (q.app _) (nerveEquiv.symm_apply_apply _).symm)))
    obtain ⟨σ, hσ, hσ0⟩ := exists_horn_one_extension_nerve σ₀ a hab
    refine ⟨σ, hσ, hT 1 _ _ fun v ↦ ?_⟩
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases j
    · refine (congrArg (q.app _) hσ0).trans (ha.trans ?_)
      exact δ_one_yonedaEquiv τ
    · have h1 : σ.app _ (stdSimplex.obj₀Equiv.symm 1) = σ₀.app _ hornOneVertex :=
        congrFun (congrArg (fun f : (Λ[1, 1] : SSet.{u}) ⟶ nerve Q ↦
          (f.app (op ⦋0⦌) : _ → _)) hσ) hornOneVertex
      exact (congrArg (q.app _) h1).trans hv
  · have hv : ∀ a, q.app _ (σ₀.app _ (hornVertex n i a)) =
        τ.app _ (stdSimplex.obj₀Equiv.symm a) := fun a ↦
      congrFun (congrArg (fun f : (Λ[n + 2, i] : SSet.{u}) ⟶ T ↦ (f.app (op ⦋0⦌) : _ → _))
        hcomm) (hornVertex n i a)
    have key : ∀ a b : Fin (n + 3), a ≤ b → Finset.card {i, a, b} ≤ n + 2 →
        nerveEquiv (σ₀.app _ (hornVertex n i a)) ≤ nerveEquiv (σ₀.app _ (hornVertex n i b)) := by
      intro a b hab H
      obtain ⟨e, he₁, he₀⟩ := exists_horn_edge n i a b hab H
      rw [← he₁, ← he₀]
      exact nerve_le_of_edge σ₀ e
    have mono : ∀ a b : Fin (n + 3), a ≤ b →
        nerveEquiv (σ₀.app _ (hornVertex n i a)) ≤ nerveEquiv (σ₀.app _ (hornVertex n i b)) := by
      obtain _ | n := n
      · have cases : ∀ i a b : Fin (0 + 3), 0 < i → a ≤ b →
            Finset.card {i, a, b} ≤ 0 + 2 ∨ (i = 1 ∧ a = 0 ∧ b = 2) ∨ (i = 2 ∧ a = 0 ∧ b = 1) := by
          decide
        intro a b hab
        obtain h | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := cases i a b hi hab
        · exact key a b hab h
        · exact (key 0 1 (by decide) (by decide)).trans (key 1 2 (by decide) (by decide))
        · refine h₂ (τ.app _ (stdSimplex.edge 2 0 1 (by decide))) _ _ _
            (key 0 2 (by decide) (by decide)) (key 1 2 (by decide) (by decide)) ?_ ?_
          · refine ((NatTrans.naturality_apply τ _ _).symm.trans (congrArg _ ?_)).trans
              ((hv 0).symm.trans (congrArg (q.app _) (nerveEquiv.symm_apply_apply _).symm))
            refine SSet.stdSimplex.ext _ _ fun j ↦ ?_
            fin_cases j
            rfl
          · refine ((NatTrans.naturality_apply τ _ _).symm.trans (congrArg _ ?_)).trans
              ((hv 1).symm.trans (congrArg (q.app _) (nerveEquiv.symm_apply_apply _).symm))
            refine SSet.stdSimplex.ext _ _ fun j ↦ ?_
            fin_cases j
            rfl
      · intro a b hab
        exact key a b hab (Finset.card_le_three.trans (by omega))
    obtain ⟨σ, hσ⟩ := exists_horn_extension_nerve n i σ₀ mono
    refine ⟨σ, hσ, hT _ _ _ fun v ↦ ?_⟩
    obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have h1 : σ.app _ (stdSimplex.obj₀Equiv.symm a) = σ₀.app _ (hornVertex n i a) :=
      congrFun (congrArg (fun f : (Λ[n + 2, i] : SSet.{u}) ⟶ nerve Q ↦
        (f.app (op ⦋0⦌) : _ → _)) hσ) (hornVertex n i a)
    exact (congrArg (q.app _) h1).trans (hv a)

/-- The map of nerves induced by a monotone map `f : Q → P` of preorders is a right fibration
exactly when every `p ≤ f b` is the image of some `a ≤ b`, and `a ≤ b` holds as soon as `a` and
`b` lie below a common element and `f a ≤ f b`. -/
theorem isRightFibration_nerveMap_iff (f : Q → P) (hf : Monotone f) :
    IsRightFibration (nerveMap hf.functor) ↔
      (∀ b p, p ≤ f b → ∃ a, a ≤ b ∧ f a = p) ∧
        ∀ a b c, a ≤ c → b ≤ c → f a ≤ f b → a ≤ b := by
  have hF : ∀ x : (nerve Q) _⦋0⦌, nerveEquiv ((nerveMap hf.functor).app _ x) = f (nerveEquiv x) :=
    fun x ↦ rfl
  constructor
  · intro hq
    constructor
    · intro b p hp
      have hc : nerveEquiv ((const (nerveEquiv.symm (f b)) : (Λ[1, 1] : SSet.{u}) ⟶ nerve P).app _
          hornOneVertex) = f b :=
        (congrArg nerveEquiv (const_app_zero (Y := nerve P) (nerveEquiv.symm (f b))
          hornOneVertex)).trans (nerveEquiv.apply_symm_apply _)
      obtain ⟨τ, hτ, hτ0⟩ := exists_horn_one_extension_nerve
        (const (nerveEquiv.symm (f b)) : (Λ[1, 1] : SSet.{u}) ⟶ nerve P) p (hp.trans_eq hc.symm)
      have hcomm : (const (nerveEquiv.symm b) : (Λ[1, 1] : SSet.{u}) ⟶ nerve Q) ≫
          nerveMap hf.functor = Λ[1, 1].ι ≫ τ := by
        rw [hτ]
        refine nerve_hom_ext fun x ↦ ?_
        refine (congrArg ((nerveMap hf.functor).app _)
          (const_app_zero (Y := nerve Q) (nerveEquiv.symm b) x)).trans ?_
        exact (nerveMap_app_mk₀ hf.functor b).trans
          (const_app_zero (Y := nerve P) (nerveEquiv.symm (f b)) x).symm
      obtain ⟨σ, hσ, hσq⟩ := hq 0 1 (by decide) _ τ hcomm
      have h1 : σ.app _ (stdSimplex.obj₀Equiv.symm 1) = nerveEquiv.symm b :=
        (congrFun (congrArg (fun g : (Λ[1, 1] : SSet.{u}) ⟶ nerve Q ↦
          (g.app (op ⦋0⦌) : _ → _)) hσ) hornOneVertex).trans
          (const_app_zero (Y := nerve Q) (nerveEquiv.symm b) hornOneVertex)
      have h0 : (nerveMap hf.functor).app _ (σ.app _ (stdSimplex.obj₀Equiv.symm 0)) =
          nerveEquiv.symm p :=
        (congrFun (congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ nerve P ↦
          (g.app (op ⦋0⦌) : _ → _)) hσq) (stdSimplex.obj₀Equiv.symm 0)).trans hτ0
      refine ⟨nerveEquiv (σ.app _ (stdSimplex.obj₀Equiv.symm 0)), ?_, ?_⟩
      · exact (nerve_le_of_vertex_le σ (show (0 : Fin 2) ≤ 1 by decide)).trans_eq
          ((congrArg nerveEquiv h1).trans (nerveEquiv.apply_symm_apply _))
      · exact (hF _).symm.trans ((congrArg nerveEquiv h0).trans (nerveEquiv.apply_symm_apply _))
    · intro a b c hac hbc hab
      obtain ⟨σ₀, hσ₀⟩ := exists_horn_two_two_nerve a b c hac hbc
      have hg : Monotone ![f a, f b, f c] := by
        have cases : ∀ x y : Fin 3, x ≤ y →
            x = y ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) := by
          decide
        intro x y hxy
        obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := cases x y hxy
        · exact le_refl _
        · exact hab.trans (hf hbc)
        · exact hf hbc
        · exact hab
        · exact hab.trans (hf hbc)
      obtain ⟨τ, hτ⟩ := exists_simplex_nerve (P := P) ![f a, f b, f c] hg
      have hcomm : σ₀ ≫ nerveMap hf.functor = Λ[2, 2].ι ≫ τ := by
        refine nerve_hom_ext fun x ↦ ?_
        rw [eq_hornVertex 0 2 x]
        refine (congrArg ((nerveMap hf.functor).app _) (hσ₀ _)).trans ?_
        refine (nerveMap_app_mk₀ hf.functor _).trans ((congrArg nerveEquiv.symm ?_).trans
          (hτ (stdSimplex.obj₀Equiv x.1)).symm)
        generalize stdSimplex.obj₀Equiv x.1 = k
        fin_cases k <;> rfl
      obtain ⟨σ, hσ, -⟩ := hq 1 2 (by decide) σ₀ τ hcomm
      have hk : ∀ k : Fin 3, nerveEquiv (σ.app _ (stdSimplex.obj₀Equiv.symm k)) = ![a, b, c] k :=
        fun k ↦ (congrArg nerveEquiv ((congrFun (congrArg (fun g : (Λ[2, 2] : SSet.{u}) ⟶ nerve Q ↦
          (g.app (op ⦋0⦌) : _ → _)) hσ) (hornVertex 0 2 k)).trans (hσ₀ k))).trans
          (nerveEquiv.apply_symm_apply _)
      have := nerve_le_of_vertex_le σ (show (0 : Fin 3) ≤ 1 by decide)
      rw [hk 0, hk 1] at this
      exact this
  · rintro ⟨h₁, h₂⟩
    refine isRightFibration_of_nerve _ (fun n τ τ' h ↦ nerve_hom_ext h) ?_ ?_
    · intro e b he
      have hle : nerveEquiv ((nerve P).δ 1 e) ≤ f b := by
        have h := leOfHom (e.map' 0 1)
        have he' : nerveEquiv ((nerve P).δ 0 e) = f b :=
          (congrArg nerveEquiv he).trans (hF _)
        exact le_of_le_of_eq h he'
      obtain ⟨a, hab, ha⟩ := h₁ b _ hle
      refine ⟨a, hab, ?_⟩
      apply nerveEquiv.injective
      exact (hF _).trans ha
    · intro e a b c hac hbc he₁ he₀
      refine h₂ a b c hac hbc ?_
      have h := leOfHom (e.map' 0 1)
      have he₁' : nerveEquiv ((nerve P).δ 1 e) = f a := (congrArg nerveEquiv he₁).trans (hF _)
      have he₀' : nerveEquiv ((nerve P).δ 0 e) = f b := (congrArg nerveEquiv he₀).trans (hF _)
      exact le_of_eq_of_le he₁'.symm (le_of_le_of_eq h he₀')

/-- The map of nerves induced by a monotone map `f` that reflects the order is a right
fibration exactly when the image of `f` is a lower set. -/
theorem isRightFibration_nerveMap_iff_isLowerSet_range (f : Q → P) (hf : Monotone f)
    (hf' : ∀ a b, f a ≤ f b → a ≤ b) :
    IsRightFibration (nerveMap hf.functor) ↔ IsLowerSet (Set.range f) := by
  rw [isRightFibration_nerveMap_iff]
  constructor
  · rintro ⟨h₁, -⟩ _ p hpb ⟨b, rfl⟩
    obtain ⟨a, -, rfl⟩ := h₁ b p hpb
    exact ⟨a, rfl⟩
  · intro hs
    refine ⟨fun b p hpb ↦ ?_, fun a b c _ _ hab ↦ hf' a b hab⟩
    obtain ⟨a, rfl⟩ := hs hpb ⟨b, rfl⟩
    exact ⟨a, hf' a b hpb, rfl⟩

/-- The inclusion of the nerve of an initial segment `Fin n` of the natural numbers is a right
fibration. -/
theorem isRightFibration_nerveMap_finVal (n : ℕ) (hf : Monotone (Fin.val : Fin n → ℕ)) :
    IsRightFibration (nerveMap hf.functor) := by
  rw [isRightFibration_nerveMap_iff_isLowerSet_range _ hf fun a b hab ↦ hab]
  rintro _ p hpb ⟨b, rfl⟩
  exact ⟨⟨p, lt_of_le_of_lt hpb b.2⟩, rfl⟩

/-- The map of nerves induced by the successor map of the natural numbers, the inclusion of a
subset that is not a lower set, is not a right fibration. -/
theorem not_isRightFibration_nerveMap_succ (hf : Monotone Nat.succ) :
    ¬ IsRightFibration (nerveMap hf.functor) := by
  rw [isRightFibration_nerveMap_iff_isLowerSet_range _ hf fun a b hab ↦ Nat.le_of_succ_le_succ hab]
  intro hs
  obtain ⟨a, ha⟩ := hs (Nat.zero_le 1) ⟨0, rfl⟩
  exact absurd ha (Nat.succ_ne_zero a)

/-- The map from the nerve of a preorder to the point is a right fibration exactly when the
order relation is symmetric. -/
theorem isRightFibration_nerve_iff (q : nerve Q ⟶ Δ[0]) :
    IsRightFibration q ↔ ∀ a b : Q, a ≤ b → b ≤ a := by
  have hΔ : ∀ x y : (Δ[0] : SSet.{u}) _⦋0⦌, x = y := fun x y ↦
    stdSimplex.obj₀Equiv.injective (Fin.subsingleton_one.elim _ _)
  constructor
  · intro hq a b hab
    obtain ⟨σ₀, hσ₀⟩ := exists_horn_two_two_nerve b a b (le_refl b) hab
    obtain ⟨σ, hσ, -⟩ := hq 1 2 (by decide) σ₀ (stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hk : ∀ k : Fin 3, nerveEquiv (σ.app _ (stdSimplex.obj₀Equiv.symm k)) = ![b, a, b] k :=
      fun k ↦ (congrArg nerveEquiv ((congrFun (congrArg (fun g : (Λ[2, 2] : SSet.{u}) ⟶ nerve Q ↦
        (g.app (op ⦋0⦌) : _ → _)) hσ) (hornVertex 0 2 k)).trans (hσ₀ k))).trans
        (nerveEquiv.apply_symm_apply _)
    have := nerve_le_of_vertex_le σ (show (0 : Fin 3) ≤ 1 by decide)
    rw [hk 0, hk 1] at this
    exact this
  · intro hQ
    refine isRightFibration_of_nerve q (fun n τ τ' _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
      (fun e b _ ↦ ⟨b, le_refl b, hΔ _ _⟩) (fun e a b c hac hbc _ _ ↦ hac.trans (hQ b c hbc))

/-- The map from the nerve of the natural numbers to the point is not a right fibration. -/
theorem not_isRightFibration_nerve_nat (q : nerve ℕ ⟶ Δ[0]) : ¬ IsRightFibration q := fun hq ↦
  absurd ((isRightFibration_nerve_iff q).1 hq 0 1 (Nat.zero_le 1)) (by decide)

end RightFibration

section Cofinal

variable {S T X : SSet.{u}}

/-- If a cofinal map `p : S ⟶ T` factors through a right fibration `q : X ⟶ T`, then `q` has
a section. -/
theorem exists_section_of_isCofinal {p : S ⟶ T} (hp : IsCofinal p) {q : X ⟶ T}
    (hq : IsRightFibration q) (l : S ⟶ X) (hl : l ≫ q = p) : ∃ k : T ⟶ X, k ≫ q = 𝟙 T := by
  obtain ⟨g, -, -⟩ := hp X q hq
  let b : (mapOver p q) _⦋0⦌ := ⟨fst _ _ ≫ l, by rw [Category.assoc, hl]⟩
  refine ⟨lift (𝟙 T) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ (g.app _ b).1, ?_⟩
  rw [Category.assoc, (g.app _ b).2, Category.comp_id, lift_fst]

/-- A map `p : S ⟶ T` with a section `s` such that `p ≫ s` is homotopic to the identity of `S`
by a homotopy over `T` is cofinal. -/
theorem isCofinal_of_deformation (p : S ⟶ T) (s : T ⟶ S) (hs : s ≫ p = 𝟙 T)
    (H : S ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ H = p ≫ s) (h₁ : ι₁ ≫ H = 𝟙 S) (hH : H ≫ p = fst _ _ ≫ p) :
    IsCofinal p := by
  intro X q _
  let g : mapOver p q ⟶ mapOver (𝟙 T) q :=
    { app := fun n ↦ ↾fun h ↦ ⟨(s ▷ _) ≫ h.1, by
        rw [Category.assoc, h.2, ← Category.assoc, whiskerRight_fst, Category.assoc, hs]⟩
      naturality := fun n m φ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
        change (s ▷ _) ≫ (S ◁ SSet.stdSimplex.map φ.unop) ≫ x.1 =
          (T ◁ SSet.stdSimplex.map φ.unop) ≫ (s ▷ _) ≫ x.1
        rw [← Category.assoc, ← Category.assoc, whisker_exchange] }
  have hfg : mapOver.restrict p q ≫ g = 𝟙 _ := by
    apply NatTrans.ext
    funext n
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    change (s ▷ _) ≫ (p ▷ _) ≫ x.1 = x.1
    rw [← Category.assoc, ← comp_whiskerRight, hs, id_whiskerRight, Category.id_comp]
  let K : mapOver p q ⊗ Δ[1] ⟶ mapOver p q :=
    { app := fun n ↦ ↾fun ht ↦
        ⟨lift ((S ◁ SSet.stdSimplex.map (stdSimplex.objEquiv ht.2)) ≫ H) (snd _ _) ≫ ht.1.1, by
          rw [Category.assoc, ht.1.2, lift_fst_assoc, Category.assoc, hH, whiskerLeft_fst_assoc]⟩
      naturality := fun n m φ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
        change lift ((S ◁ SSet.stdSimplex.map
            (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ x.2))) ≫ H) (snd _ _) ≫
              (S ◁ SSet.stdSimplex.map φ.unop) ≫ x.1.1 =
          (S ◁ SSet.stdSimplex.map φ.unop) ≫
            lift ((S ◁ SSet.stdSimplex.map (stdSimplex.objEquiv x.2)) ≫ H) (snd _ _) ≫ x.1.1
        have hφ : SSet.stdSimplex.{u}.map (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ x.2)) =
            SSet.stdSimplex.map φ.unop ≫ SSet.stdSimplex.map (stdSimplex.objEquiv x.2) :=
          CategoryTheory.Functor.map_comp _ _ _
        rw [hφ, ← Category.assoc, ← Category.assoc]
        congr 1 }
  refine ⟨g, ⟨homotopyMk (fst _ _ ≫ 𝟙 _) ?_ ?_⟩, ⟨homotopyMk K ?_ ?_⟩⟩
  · rw [hfg, Category.comp_id, ι₀_fst]
  · rw [Category.comp_id, ι₁_fst]
  · apply NatTrans.ext
    funext n
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    change lift ((S ◁ SSet.stdSimplex.map (stdSimplex.objEquiv
      ((const (stdSimplex.obj₀Equiv.symm 0) : mapOver p q ⟶ Δ[1]).app n x))) ≫ H) (snd _ _) ≫ x.1 =
        (p ▷ _) ≫ (s ▷ _) ≫ x.1
    rw [map_objEquiv_const_app, whiskerLeft_const_zero, Category.assoc, h₀,
      ← Category.assoc (p ▷ _), ← comp_whiskerRight]
    congr 1
  · apply NatTrans.ext
    funext n
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    change lift ((S ◁ SSet.stdSimplex.map (stdSimplex.objEquiv
      ((const (stdSimplex.obj₀Equiv.symm 1) : mapOver p q ⟶ Δ[1]).app n x))) ≫ H) (snd _ _) ≫ x.1 =
        x.1
    rw [map_objEquiv_const_app, whiskerLeft_const_one, Category.assoc, h₁, Category.comp_id,
      lift_fst_snd, Category.id_comp]

/-- An isomorphism is cofinal. -/
theorem isCofinal_of_isIso (p : S ⟶ T) [IsIso p] : IsCofinal p :=
  isCofinal_of_deformation p (inv p) (IsIso.inv_hom_id p) (fst _ _)
    (by rw [ι₀_fst, IsIso.hom_inv_id]) (ι₁_fst S) rfl

variable {P : Type u} [Preorder P]

/-- The nerve of a preorder with a least element is cofinal over the point. -/
theorem isCofinal_nerve_of_orderBot [OrderBot P] (p : nerve P ⟶ Δ[0]) : IsCofinal p := by
  obtain ⟨H, h₀, h₁⟩ := exists_nerve_homotopy (p ≫ const (nerveEquiv.symm (⊥ : P))) (𝟙 (nerve P))
    (fun x ↦ le_of_eq_of_le ((congrArg nerveEquiv (const_app_zero (Y := nerve P)
      (nerveEquiv.symm (⊥ : P)) x)).trans (nerveEquiv.apply_symm_apply _)) bot_le)
  exact isCofinal_of_deformation p (const (nerveEquiv.symm (⊥ : P)))
    (stdSimplex.isTerminalObj₀.hom_ext _ _) H h₀ h₁ (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The nerve of the natural numbers is cofinal over the point. -/
theorem isCofinal_nerve_nat (p : nerve ℕ ⟶ Δ[0]) : IsCofinal p :=
  isCofinal_nerve_of_orderBot p

/-- A cofinal map to the nerve of a preorder is cofinal in the sense of order theory: every
element lies below the image of some vertex. -/
theorem exists_le_of_isCofinal {p : S ⟶ nerve P} (hp : IsCofinal p) (x : P) :
    ∃ s : S _⦋0⦌, x ≤ nerveEquiv (p.app _ s) := by
  let L : Type u := {y : P // ∃ s : S _⦋0⦌, y ≤ nerveEquiv (p.app _ s)}
  have hval : Monotone (Subtype.val : L → P) := fun a b h ↦ h
  have hq : IsRightFibration (nerveMap hval.functor) := by
    rw [isRightFibration_nerveMap_iff_isLowerSet_range _ hval fun a b hab ↦ hab]
    rintro _ y hy ⟨b, rfl⟩
    obtain ⟨s, hs⟩ := b.2
    exact ⟨⟨y, s, hy.trans hs⟩, rfl⟩
  let f : S _⦋0⦌ → L := fun v ↦ ⟨nerveEquiv (p.app _ v), v, le_refl _⟩
  have hf : ∀ e : S _⦋1⦌, f (S.δ 1 e) ≤ f (S.δ 0 e) := fun e ↦ nerve_le_of_edge p e
  have hl : nerveHomMk f hf ≫ nerveMap hval.functor = p := by
    refine nerve_hom_ext fun v ↦ ?_
    refine (congrArg ((nerveMap hval.functor).app _) (nerveHomMk_app_zero f hf v)).trans ?_
    exact (nerveMap_app_mk₀ hval.functor (f v)).trans (nerveEquiv.symm_apply_apply _)
  obtain ⟨k, hk⟩ := exists_section_of_isCofinal hp hq _ hl
  have hx : (nerveEquiv (k.app (op ⦋0⦌) (nerveEquiv.symm x))).1 = x :=
    (congrArg nerveEquiv (congrFun (congrArg (fun g : nerve P ⟶ nerve P ↦
      (g.app (op ⦋0⦌) : _ → _)) hk) (nerveEquiv.symm x))).trans (nerveEquiv.apply_symm_apply _)
  obtain ⟨s, hs⟩ := (nerveEquiv (k.app (op ⦋0⦌) (nerveEquiv.symm x))).2
  exact ⟨s, le_of_eq_of_le hx.symm hs⟩

/-- The inclusion of the nerve of an initial segment `Fin n` of the natural numbers is not
cofinal. -/
theorem not_isCofinal_nerveMap_finVal (n : ℕ) (hf : Monotone (Fin.val : Fin n → ℕ)) :
    ¬ IsCofinal (nerveMap hf.functor) := by
  intro hp
  obtain ⟨s, hs⟩ := exists_le_of_isCofinal hp n
  exact absurd (lt_of_le_of_lt hs (nerveEquiv s).2) (lt_irrefl n)

/-- The two faces of an edge `e` of `Map_T(S, X)`, evaluated at a vertex of `S`, are the
values of `e` over the two vertices of `Δ[1]`. -/
theorem mapOver_δ_app (p : S ⟶ T) (q : X ⟶ T) (e : (mapOver p q) _⦋1⦌) (s : S _⦋0⦌)
    (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    ((mapOver p q).δ 1 e).1.app _ (s, v) = (ι₀ ≫ e.1).app _ s ∧
      ((mapOver p q).δ 0 e).1.app _ (s, v) = (ι₁ ≫ e.1).app _ s := by
  constructor
  · change e.1.app _ (s, (stdSimplex.δ (1 : Fin 2)).app _ v) = e.1.app _ (ι₀.app _ s)
    rw [ι₀_app_zero, stdSimplex.δ_one_eq_const, const_app_zero]
  · change e.1.app _ (s, (stdSimplex.δ (0 : Fin 2)).app _ v) = e.1.app _ (ι₁.app _ s)
    rw [ι₁_app_zero, stdSimplex.δ_zero_eq_const, const_app_zero]

/-- The nerve of a disjoint union of two nonempty preorders is not cofinal over the point. -/
theorem not_isCofinal_nerve_sum {α β : Type u} [Preorder α] [Preorder β] [Nonempty α]
    [Nonempty β] (p : nerve (α ⊕ β) ⟶ Δ[0]) : ¬ IsCofinal p := by
  intro hp
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨b₀⟩ := ‹Nonempty β›
  have hD : ∀ x y : PUnit.{u + 1} ⊕ PUnit.{u + 1}, x ≤ y → x = y := by
    intro x y h
    cases h <;> rfl
  let c : α ⊕ β → PUnit.{u + 1} ⊕ PUnit.{u + 1} :=
    Sum.map (fun _ ↦ PUnit.unit) (fun _ ↦ PUnit.unit)
  have hc : Monotone c := by
    intro x y h
    cases h with
    | inl h => exact Sum.LiftRel.inl (le_refl _)
    | inr h => exact Sum.LiftRel.inr (le_refl _)
  let q : nerve (PUnit.{u + 1} ⊕ PUnit.{u + 1}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have hq : IsRightFibration q :=
    (isRightFibration_nerve_iff q).2 fun a b h ↦ le_of_eq (hD a b h).symm
  obtain ⟨g, -, ⟨Hs⟩⟩ := hp _ q hq
  let b : (mapOver p q) _⦋0⦌ :=
    ⟨fst _ _ ≫ nerveMap hc.functor, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let e := homotopyEdge Hs.h b
  have hsrc : (mapOver p q).δ 1 e.edge = (g ≫ mapOver.restrict p q).app _ b :=
    e.src_eq.trans (congrFun (congrArg (fun f : mapOver p q ⟶ mapOver p q ↦
      (f.app (op ⦋0⦌) : _ → _)) Hs.h₀) b)
  have htgt : (mapOver p q).δ 0 e.edge = b :=
    e.tgt_eq.trans (congrFun (congrArg (fun f : mapOver p q ⟶ mapOver p q ↦
      (f.app (op ⦋0⦌) : _ → _)) Hs.h₁) b)
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have key : ∀ s : (nerve (α ⊕ β)) _⦋0⦌,
      (g.app _ b).1.app (op ⦋0⦌) (p.app _ s, v) = nerveEquiv.symm (c (nerveEquiv s)) := by
    intro s
    obtain ⟨h1, h0⟩ := mapOver_δ_app p q e.edge s v
    have hle := hD _ _ (nerve_homotopy_le e.edge.1 s)
    rw [← h1, ← h0, hsrc, htgt] at hle
    exact nerveEquiv.injective (hle.trans (nerveEquiv.apply_symm_apply _).symm)
  have h₁ := key (nerveEquiv.symm (Sum.inl a₀))
  have h₂ := key (nerveEquiv.symm (Sum.inr b₀))
  have hp' : p.app (op ⦋0⦌) (nerveEquiv.symm (Sum.inl a₀)) =
      p.app (op ⦋0⦌) (nerveEquiv.symm (Sum.inr b₀)) :=
    stdSimplex.obj₀Equiv.injective (Fin.subsingleton_one.elim _ _)
  rw [hp'] at h₁
  have := nerveEquiv.symm.injective (h₁.symm.trans h₂)
  exact absurd this (by simp [c])

end Cofinal

section Sifted

/-- A sifted simplicial set has a vertex. -/
theorem nonempty_of_isSifted {K : SSet.{u}} (hK : IsSifted K) : Nonempty (K _⦋0⦌) :=
  hK.1

/-- The point is sifted. -/
theorem isSifted_stdSimplex_zero : IsSifted (Δ[0] : SSet.{u}) := by
  refine ⟨⟨stdSimplex.obj₀Equiv.symm 0⟩, isCofinal_of_deformation _ (fst _ _) ?_ (fst _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl⟩
  apply CartesianMonoidalCategory.hom_ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- If the diagonal of the nerve of a preorder `P` is cofinal, then a lower set of `P × P`
that contains every pair `(x, x)` contains every pair. -/
theorem mem_of_isCofinal_diagonal_nerve {P : Type u} [Preorder P]
    (hp : IsCofinal (lift (𝟙 (nerve P)) (𝟙 (nerve P)))) (s : Set (P × P)) (hs : IsLowerSet s)
    (hdiag : ∀ x : P, (x, x) ∈ s) (w : P × P) : w ∈ s := by
  let L : Type u := {w : P × P // w ∈ s}
  have h₁ : Monotone (fun w : L ↦ w.1.1) := fun a b h ↦ h.1
  have h₂ : Monotone (fun w : L ↦ w.1.2) := fun a b h ↦ h.2
  let q : nerve L ⟶ nerve P ⊗ nerve P := lift (nerveMap h₁.functor) (nerveMap h₂.functor)
  have hqa : ∀ a : L, q.app (op ⦋0⦌) (nerveEquiv.symm a) =
      (nerveEquiv.symm a.1.1, nerveEquiv.symm a.1.2) := fun a ↦ rfl
  have hq : IsRightFibration q := by
    refine isRightFibration_of_nerve q ?_ ?_ ?_
    · intro n τ τ' h
      apply CartesianMonoidalCategory.hom_ext
      · exact nerve_hom_ext fun v ↦ congrArg Prod.fst (h v)
      · exact nerve_hom_ext fun v ↦ congrArg Prod.snd (h v)
    · rintro ⟨e₁, e₂⟩ b he
      rw [hqa] at he
      have he₁ : nerveEquiv ((nerve P).δ 0 e₁) = b.1.1 :=
        (congrArg nerveEquiv (congrArg Prod.fst he)).trans (nerveEquiv.apply_symm_apply _)
      have he₂ : nerveEquiv ((nerve P).δ 0 e₂) = b.1.2 :=
        (congrArg nerveEquiv (congrArg Prod.snd he)).trans (nerveEquiv.apply_symm_apply _)
      have hle₁ : nerveEquiv ((nerve P).δ 1 e₁) ≤ b.1.1 :=
        le_of_le_of_eq (leOfHom (e₁.map' 0 1)) he₁
      have hle₂ : nerveEquiv ((nerve P).δ 1 e₂) ≤ b.1.2 :=
        le_of_le_of_eq (leOfHom (e₂.map' 0 1)) he₂
      refine ⟨⟨(nerveEquiv ((nerve P).δ 1 e₁), nerveEquiv ((nerve P).δ 1 e₂)),
        hs (show (_, _) ≤ b.1 from ⟨hle₁, hle₂⟩) b.2⟩, ⟨hle₁, hle₂⟩, ?_⟩
      rw [hqa]
      exact Prod.ext (nerveEquiv.symm_apply_apply _) (nerveEquiv.symm_apply_apply _)
    · rintro ⟨e₁, e₂⟩ a b c - - he₁ he₀
      rw [hqa] at he₁ he₀
      constructor
      · have h := leOfHom (e₁.map' 0 1)
        exact le_of_eq_of_le ((congrArg nerveEquiv (congrArg Prod.fst he₁)).trans
          (nerveEquiv.apply_symm_apply _)).symm (le_of_le_of_eq h
            ((congrArg nerveEquiv (congrArg Prod.fst he₀)).trans (nerveEquiv.apply_symm_apply _)))
      · have h := leOfHom (e₂.map' 0 1)
        exact le_of_eq_of_le ((congrArg nerveEquiv (congrArg Prod.snd he₁)).trans
          (nerveEquiv.apply_symm_apply _)).symm (le_of_le_of_eq h
            ((congrArg nerveEquiv (congrArg Prod.snd he₀)).trans (nerveEquiv.apply_symm_apply _)))
  have hd : Monotone (fun x : P ↦ (⟨(x, x), hdiag x⟩ : L)) := fun a b h ↦ ⟨h, h⟩
  have hl : nerveMap hd.functor ≫ q = lift (𝟙 _) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact nerve_hom_ext fun v ↦ rfl
    · exact nerve_hom_ext fun v ↦ rfl
  obtain ⟨k, hk⟩ := exists_section_of_isCofinal hp hq _ hl
  have hw : q.app (op ⦋0⦌) (k.app (op ⦋0⦌) (nerveEquiv.symm w.1, nerveEquiv.symm w.2)) =
      (nerveEquiv.symm w.1, nerveEquiv.symm w.2) :=
    congrFun (congrArg (fun g : nerve P ⊗ nerve P ⟶ _ ↦ (g.app (op ⦋0⦌) : _ → _)) hk)
      (nerveEquiv.symm w.1, nerveEquiv.symm w.2)
  have h1 : (nerveEquiv (k.app (op ⦋0⦌) (nerveEquiv.symm w.1, nerveEquiv.symm w.2))).1.1 = w.1 :=
    congrArg nerveEquiv (congrArg Prod.fst hw)
  have h2 : (nerveEquiv (k.app (op ⦋0⦌) (nerveEquiv.symm w.1, nerveEquiv.symm w.2))).1.2 = w.2 :=
    congrArg nerveEquiv (congrArg Prod.snd hw)
  have hy := (nerveEquiv (k.app (op ⦋0⦌) (nerveEquiv.symm w.1, nerveEquiv.symm w.2))).2
  rwa [show (nerveEquiv (k.app (op ⦋0⦌) (nerveEquiv.symm w.1, nerveEquiv.symm w.2))).1 = w from
    Prod.ext h1 h2] at hy

/-- A preorder whose nerve is sifted is directed: any two elements have an upper bound. -/
theorem exists_upper_bound_of_isSifted_nerve {P : Type u} [Preorder P]
    (hP : IsSifted (nerve P)) (x y : P) : ∃ z, x ≤ z ∧ y ≤ z :=
  mem_of_isCofinal_diagonal_nerve hP.2 {w | ∃ z, w.1 ≤ z ∧ w.2 ≤ z}
    (fun _ _ hba ⟨z, h₁, h₂⟩ ↦ ⟨z, hba.1.trans h₁, hba.2.trans h₂⟩)
    (fun x ↦ ⟨x, le_refl x, le_refl x⟩) (x, y)

/-- The nerve of a disjoint union of two nonempty preorders is not sifted. -/
theorem not_isSifted_nerve_sum {α β : Type u} [Preorder α] [Preorder β] [Nonempty α]
    [Nonempty β] : ¬ IsSifted (nerve (α ⊕ β)) := by
  intro hK
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨b₀⟩ := ‹Nonempty β›
  obtain ⟨z, h₁, h₂⟩ := exists_upper_bound_of_isSifted_nerve hK (Sum.inl a₀) (Sum.inr b₀)
  cases z with
  | inl a => exact Sum.not_inr_le_inl h₂
  | inr b => exact Sum.not_inl_le_inr h₁

/-- Weak contractibility does not suffice: the nerve of the preorder with a least element
and two incomparable elements above it is cofinal over the point, but it is not sifted,
because the two incomparable elements have no upper bound. -/
theorem not_isSifted_nerve_withBot_sum
    (p : nerve (WithBot (PUnit.{u + 1} ⊕ PUnit.{u + 1})) ⟶ Δ[0]) :
    IsCofinal p ∧ ¬ IsSifted (nerve (WithBot (PUnit.{u + 1} ⊕ PUnit.{u + 1}))) := by
  refine ⟨isCofinal_nerve_of_orderBot p, fun hK ↦ ?_⟩
  obtain ⟨z, h₁, h₂⟩ := exists_upper_bound_of_isSifted_nerve hK
    ((Sum.inl PUnit.unit : PUnit.{u + 1} ⊕ PUnit.{u + 1}) : WithBot _)
    ((Sum.inr PUnit.unit : PUnit.{u + 1} ⊕ PUnit.{u + 1}) : WithBot _)
  induction z with
  | bot => exact absurd h₁ (WithBot.not_coe_le_bot _)
  | coe z =>
    rw [WithBot.coe_le_coe] at h₁ h₂
    cases z with
    | inl a => exact Sum.not_inr_le_inl h₂
    | inr b => exact Sum.not_inl_le_inr h₁

end Sifted

section Lifting

variable {S T X : SSet.{u}}

/-- Right fibrations lift homotopies from their end at the vertex `1`: a homotopy `H` in the
base, a lift `v` of its restriction to the vertex `1`, and a lift `u` of `H` on the source of
a monomorphism `i` that agrees with `v` over the vertex `1`, extend to a lift of `H`. -/
theorem exists_homotopy_lift_of_isRightFibration {q : X ⟶ T} (hq : IsRightFibration q)
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (H : B ⊗ Δ[1] ⟶ T) (u : A ⊗ Δ[1] ⟶ X) (v : B ⟶ X)
    (hu : u ≫ q = (i ▷ Δ[1]) ≫ H) (hv : v ≫ q = ι₁ ≫ H) (huv : i ≫ v = ι₁ ≫ u) :
    ∃ L : B ⊗ Δ[1] ⟶ X, L ≫ q = H ∧ (i ▷ Δ[1]) ≫ L = u ∧ ι₁ ≫ L = v :=
  exists_homotopy_lift hq i H u v hu hv huv

/-- A map `p : S ⟶ T` with a retraction `r` and a homotopy from the identity of `T` to
`r ≫ p` that is stationary on `S` is cofinal. -/
theorem isCofinal_of_retraction_homotopy (p : S ⟶ T) (r : T ⟶ S) (hr : p ≫ r = 𝟙 S)
    (H : T ⊗ Δ[1] ⟶ T) (h₀ : ι₀ ≫ H = 𝟙 T) (h₁ : ι₁ ≫ H = r ≫ p)
    (hp : (p ▷ Δ[1]) ≫ H = fst _ _ ≫ p) : IsCofinal p :=
  isCofinal_of_retraction p r hr H h₀ h₁ hp

/-- The inclusion of the greatest element of a preorder is cofinal. -/
theorem isCofinal_const_top {P : Type u} [Preorder P] [OrderTop P] :
    IsCofinal (const (nerveEquiv.symm (⊤ : P)) : (Δ[0] : SSet.{u}) ⟶ nerve P) := by
  let p : (Δ[0] : SSet.{u}) ⟶ nerve P := const (nerveEquiv.symm (⊤ : P))
  let r : nerve P ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
  obtain ⟨H, h₀, h₁⟩ := exists_nerve_homotopy (𝟙 (nerve P)) (r ≫ p) (fun x ↦
    le_of_le_of_eq le_top ((nerveEquiv.apply_symm_apply (⊤ : P)).symm.trans
      (congrArg nerveEquiv (const_app_zero (Y := nerve P) (nerveEquiv.symm (⊤ : P))
        (r.app _ x)).symm)))
  have hr : p ≫ r = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  refine isCofinal_of_retraction p r hr H h₀ h₁ (nerve_homotopy_ext ?_ ?_)
  · rw [← Category.assoc, ι₀_comp, Category.assoc, h₀, Category.comp_id, ι₀_fst_assoc]
  · rw [← Category.assoc, ι₁_comp, Category.assoc, h₁, reassoc_of% hr, ι₁_fst_assoc]

/-- The nerve of a nonempty join-semilattice is sifted. -/
theorem isSifted_nerve_of_semilatticeSup (P : Type u) [SemilatticeSup P] [Nonempty P] :
    IsSifted (nerve P) :=
  InfinityCat.isSifted_nerve_of_semilatticeSup P

/-- The nerve of the natural numbers is sifted. -/
theorem isSifted_nerve_nat : IsSifted (nerve ℕ) :=
  InfinityCat.isSifted_nerve_of_semilatticeSup ℕ

/-- The nerve of a linear order is sifted exactly when the order is nonempty. -/
theorem isSifted_nerve_iff_nonempty_of_linearOrder (P : Type u) [LinearOrder P] :
    IsSifted (nerve P) ↔ Nonempty P :=
  ⟨fun h ↦ (nonempty_of_isSifted h).map nerveEquiv,
    fun _ ↦ InfinityCat.isSifted_nerve_of_semilatticeSup P⟩

end Lifting

section Adjoint

universe v

/-- The nerve of a functor that has a left adjoint is cofinal. -/
theorem isCofinal_nerveMap_of_leftAdjoint {C D : Type u} [Category.{v} C] [Category.{v} D]
    {L : D ⥤ C} {G : C ⥤ D} (adj : L ⊣ G) : IsCofinal (nerveMap G) :=
  isCofinal_nerveMap_of_adjunction adj

/-- The nerve of the upper adjoint of a Galois connection between preorders is cofinal. -/
theorem isCofinal_nerveMap_of_galoisConnection {P Q : Type u} [Preorder P] [Preorder Q]
    {l : P → Q} {r : Q → P} (gc : GaloisConnection l r) :
    IsCofinal (nerveMap gc.monotone_u.functor) :=
  isCofinal_nerveMap_of_adjunction gc.adjunction

/-- The nerve of a nonempty category with binary coproducts is sifted. -/
theorem isSifted_nerve_of_hasBinaryCoproducts (C : Type u) [Category.{v} C] [Nonempty C]
    [Limits.HasBinaryCoproducts C] : IsSifted (nerve C) :=
  InfinityCat.isSifted_nerve_of_hasBinaryCoproducts C

/-- The nerve of the category of free `ℕ`-sets, in which a morphism from `X` to `Y` is a
function `X → Y × ℕ`, is sifted, although this category is not filtered: the identity of the
free `ℕ`-set on one generator and its translation by `1` have no common coequalizing map. -/
theorem isSifted_nerve_freeNatSet : IsSifted (nerve FreeNatSet) ∧ ¬ IsFiltered FreeNatSet :=
  ⟨isSifted_nerve_of_adjunction_diag FreeNatSet.sumAdjunction, FreeNatSet.not_isFiltered⟩

end Adjoint

section Final

/-- The nerve of the projection from the category of elements of a presheaf to its base is a
right fibration. -/
theorem isRightFibration_nerveMap_presheafElements {D : Type u} [Category.{u} D]
    (P : Dᵒᵖ ⥤ Type u) : IsRightFibration (nerveMap (PresheafElements.proj P)) :=
  (isDiscreteRightFibration_nerveMap_proj P).isRightFibration

/-- A functor between small categories whose nerve is cofinal is a final functor in the sense
of ordinary category theory. -/
theorem final_of_isCofinal_nerveMap {C D : Type u} [Category.{u} C] [Category.{u} D]
    (G : C ⥤ D) (hG : IsCofinal (nerveMap G)) : G.Final :=
  InfinityCat.final_of_isCofinal_nerveMap G hG

/-- A small category whose nerve is sifted is a sifted category in the sense of ordinary
category theory. -/
theorem isSifted_of_isSifted_nerve {C : Type u} [Category.{u} C] (h : IsSifted (nerve C)) :
    CategoryTheory.IsSifted C :=
  InfinityCat.isSifted_of_isSifted_nerve h

end Final

section Connected

/-- Two sections of the projection from the product of `T` with a constant simplicial set
that agree along a cofinal map to `T` are equal: a cofinal map is surjective on connected
components. -/
theorem section_ext_of_isCofinal {S T : SSet.{u}} {p : S ⟶ T} (hp : IsCofinal p) (P : Type u)
    {k₁ k₂ : T ⟶ T ⊗ (SimplicialObject.const (Type u)).obj P} (hk₁ : k₁ ≫ fst _ _ = 𝟙 T)
    (hk₂ : k₂ ≫ fst _ _ = 𝟙 T) (h : p ≫ k₁ = p ≫ k₂) : k₁ = k₂ :=
  (isDiscreteRightFibration_fst_const T P).section_ext_of_isCofinal hp hk₁ hk₂ h

/-- A sifted simplicial set is connected: it has exactly one connected component. -/
theorem isConnected_of_isSifted {K : SSet.{u}} (hK : IsSifted K) : K.IsConnected :=
  InfinityCat.isConnected_of_isSifted hK

/-- A constant simplicial set with two distinct points has a vertex and is not sifted. -/
theorem not_isSifted_const {P : Type u} {a b : P} (h : a ≠ b) :
    ¬ IsSifted ((SimplicialObject.const (Type u)).obj P) :=
  InfinityCat.not_isSifted_const h

end Connected

section Anodyne

variable {S T U S' T' : SSet.{u}}

/-- A monomorphism of simplicial sets is cofinal exactly when it is right anodyne. -/
theorem isCofinal_iff_rightAnodyne (i : S ⟶ T) [Mono i] :
    IsCofinal i ↔ Export.rightAnodyne i :=
  FurtherTheory.isCofinal_iff_rightAnodyne i

/-- If `p` is cofinal, a composite `p ≫ p'` is cofinal exactly when `p'` is. -/
theorem isCofinal_comp_iff {p : S ⟶ T} (hp : IsCofinal p) (p' : T ⟶ U) :
    IsCofinal (p ≫ p') ↔ IsCofinal p' :=
  FoundationalLemmas.Cofinal.isCofinal_comp_iff hp p'

/-- If `p'` and `p ≫ p'` are cofinal, `p` need not be: the map from the edge to the point is
cofinal, and so is its composite with the inclusion of the vertex `0`, which is not. -/
theorem not_isCofinal_of_comp :
    IsCofinal (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) ∧
      IsCofinal ((stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.σ 0) ∧
        ¬ IsCofinal (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
  FurtherTheory.isCofinal_σ_and_not_isCofinal_δ

/-- A product of cofinal maps is cofinal. -/
theorem isCofinal_tensorHom {f : S ⟶ T} (hf : IsCofinal f) {g : S' ⟶ T'} (hg : IsCofinal g) :
    IsCofinal (f ⊗ₘ g) :=
  FurtherTheory.isCofinal_tensorHom hf hg

/-- A cofinal map is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_isCofinal {p : S ⟶ T} (hp : IsCofinal p) :
    HigherCat.IsWeakEquivalence p :=
  FoundationalLemmas.Cofinal.isWeakEquivalence_of_isCofinal hp

end Anodyne

end InfinityCat.CofinalSanity
