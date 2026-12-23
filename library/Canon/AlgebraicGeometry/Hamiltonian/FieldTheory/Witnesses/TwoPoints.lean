/-
The field theory of the group with two elements with values in symplectic varieties with scaling.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.SlTwoTheory
import Canon.Lemmas.Hamiltonian.ScalesTrivially
import Canon.Lemmas.Hamiltonian.TwoPointsTheory
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.FiniteSet

/-!
# Theories on which `ℂ^×` acts trivially

The values of the field theory of the group with two elements are finite sets of points.  Their
brackets vanish, so `ℂ^×` may act trivially on all of them.

## Main results

* `HamiltonianWitness.isReducedFieldTheory_of_scalesTrivially`: trivial scalings may be forgotten.
* `HamiltonianWitness.exists_symplecticTheory_two`: the theory.
-/

noncomputable section

open TensorProduct ComplexAlgebraicGroup GarsideBaxter.MooreTachikawa HamiltonianAlgebra
open CategoryTheory BordismB

namespace HamiltonianWitness

variable {G : ComplexAlgebraicGroup}

/-- An assignment of symplectic varieties with trivial scalings is a field theory when it is one
without the scalings. -/
theorem isReducedFieldTheory_of_scalesTrivially {Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
      HamiltonianAlgebra (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G)
        True} {dual : Prop}
    (ht : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), ScalesTrivially (Z f))
    (h : IsReducedFieldTheory (fun {_ _} f ↦ (Z f).underlying) dual) :
    IsReducedFieldTheory Z dual := by
  obtain ⟨⟨⟨e, he, -⟩, hp, hprod, hsymm, hdual⟩, hcomp⟩ := isReducedFieldTheory_iff.1 h
  refine ⟨⟨⟨e, he, fun _ t f ↦ ht _ t _⟩, hp, fun f g ↦ (ht f).isProduct (ht g) (ht _) (hprod f g),
    fun f hf g ↦ (ht _).isomorphic (ht g) (hsymm f hf g), fun hd ↦ ?_⟩,
    fun f g ↦ (ht f).isSymplecticComposite (ht g) (ht _) (hcomp f g)⟩
  obtain ⟨e', he', -⟩ := hdual hd
  exact ⟨e', he', fun _ t f ↦ ht _ t _⟩

section Bracket

variable {α β κ V : Type}

/-- The bracket of the Hamiltonian algebra vanishes. -/
def IsCommuting (X : HamiltonianAlgebra fun _ : α ↦ G) : Prop :=
  ∀ a b, X.poisson.bracket a b = 0

/-- An algebra isomorphic to one without bracket has none. -/
theorem IsCommuting.of_isomorphic {X Y : HamiltonianAlgebra fun _ : α ↦ G} (hX : IsCommuting X)
    (h : X.Isomorphic Y) : IsCommuting Y := fun a b ↦ by
  obtain ⟨e, he, -⟩ := isomorphic_iff.1 h
  rw [← e.apply_symm_apply a, ← e.apply_symm_apply b, ← he, hX, map_zero]

/-- A contraction of an algebra without bracket has none. -/
theorem IsCommuting.contraction {X : HamiltonianAlgebra fun _ : α ↦ G} (hX : IsCommuting X)
    {θ : GroupInvolution G} {i j : κ → α} {e : β → α} {Z : HamiltonianAlgebra fun _ : β ↦ G}
    (h : IsTwistedContraction θ X i j e Z) : IsCommuting Z := fun a b ↦ by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨x, rfl⟩ := hπ.isInvariantQuotient.1 a
  obtain ⟨y, rfl⟩ := hπ.isInvariantQuotient.1 b
  obtain ⟨r, hr, hr'⟩ := hπ.bracket x y
  rw [← hr', show r = 0 from Subtype.ext (hr.trans (hX _ _)), map_zero]

/-- The bracket of a product vanishes when those of the factors do. -/
theorem tensorProductBracket_eq_zero {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B]
    [Algebra ℂ B] {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B}
    (hP : ∀ a b, P.bracket a b = 0) (hQ : ∀ a b, Q.bracket a b = 0) (u v : A ⊗[ℂ] B) :
    PoissonAlgebra.tensorProductBracket P Q u v = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | tmul p p' =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add q r hq hr => simp [map_add, hq, hr]
    | tmul q q' => simp [PoissonAlgebra.tensorProductBracket_tmul, hP, hQ]

/-- A product of algebras without bracket has none. -/
theorem IsCommuting.prod {X : HamiltonianAlgebra fun _ : α ↦ G}
    {Y : HamiltonianAlgebra fun _ : β ↦ G} (hX : IsCommuting X) (hY : IsCommuting Y) :
    IsCommuting (GarsideBaxter.MooreTachikawa.prod X Y) :=
  tensorProductBracket_eq_zero hX hY

/-- The chains of a trinion without bracket have none. -/
theorem isCommuting_chain [Algebra.Smooth ℂ G.functions] {D : Trinion G}
    (hP : IsCommuting D.pants) (hC : IsCommuting D.cap) : ∀ n, IsCommuting (D.chain n)
  | 0 => (hC.prod hC).contraction D.isJoin_chain_zero
  | 1 => by rw [Trinion.chain]; exact hC
  | 2 => (hP.prod hC).contraction D.isJoin_chain_two
  | 3 => by rw [Trinion.chain]; exact hP
  | n + 4 => ((isCommuting_chain hP hC (n + 3)).prod hP).contraction (D.isJoin_chain_succ n)

/-- The members of the gluing family of a trinion without bracket have none. -/
theorem isCommuting_family [Algebra.Smooth ℂ G.functions] {D : Trinion G}
    (hP : IsCommuting D.pants) (hC : IsCommuting D.cap) {μ : G.functions →ₗ[ℂ] ℂ}
    (hμ : RightComodule.IsNormalizedIntegral μ) (α : Type) [Finite α] (g : ℕ) :
    IsCommuting ((D.family hμ).value α g) := by
  obtain ⟨δ, κ, hδ, hκ, P, i, j, e, ⟨σ, hσ⟩, -, -, hc⟩ := Trinion.isHandled_family (D := D) hμ α g
  have hP' : IsCommuting ((D.chain _).reindex σ) := isCommuting_chain hP hC _
  exact (hP'.of_isomorphic (isomorphic_symm hσ)).contraction hc

/-- The surface values of a gluing family without brackets have none. -/
theorem isCommuting_surfaceValue {F : GluingFamily G}
    (hF : ∀ (α : Type) [Finite α] (g : ℕ), IsCommuting (F.value α g)) [Finite α] {v : α → V}
    {g : V → ℕ} {T : HamiltonianAlgebra fun _ : α ↦ G} (hT : F.IsSurfaceValue v g T) :
    IsCommuting T := by
  obtain ⟨j, hj⟩ := hT
  refine fun x y ↦ (map_bracket_of_adjoin_eq_top T.poisson (PoissonPlane.zeroBracket ℂ T.carrier)
    (AlgHom.id ℂ _) hj.adjoin_eq_top ?_ x y).trans (PoissonPlane.zeroBracket_apply _ _)
  simp only [Set.mem_iUnion, Set.mem_range]
  rintro _ ⟨c, x, rfl⟩ _ ⟨d, y, rfl⟩
  refine Eq.trans ?_ (PoissonPlane.zeroBracket_apply _ _).symm
  show T.poisson.bracket (j c x) (j d y) = 0
  rcases eq_or_ne c d with rfl | hcd
  · rw [← hj.bracket_apply, hF, map_zero]
  · exact hj.bracket_ne c d hcd x y

end Bracket

/-- The two elements of the group with translations, as a symplectic variety with trivial
scaling. -/
def scaledTranslations (α : Type) : HamiltonianAlgebra (fun _ : α ↦ two) True :=
  withTrivialScaling (translations α)
    (FurtherTheorems.MooreTachikawa.isHolomorphicSymplecticVariety_set TwoElements)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- The group with two elements has a field theory in holomorphic symplectic varieties with scaling:
both discs and the three-holed sphere go to the two points. -/
theorem exists_symplecticTheory_two :
    ∃ Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ two) True,
      IsReducedFieldTheory Z ∧ IsCapValue Z (scaledTranslations Unit) ∧
        (scaledTranslations Unit).IsIsomorphicAlong (Z (Hom.mk disc)) discBoundary ∧
        IsPantsValue Z (scaledTranslations (Fin 3)) := by
  have : Algebra.Smooth ℂ two.functions := smooth_constantGroup _
  obtain ⟨μ, hμ⟩ := exists_integral_two
  obtain ⟨Z, hZ, hS, hval, hcap, hdisc, hpants⟩ := translationTrinion.exists_theory_values rfl hμ
  have hb : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), IsCommuting (Z f) := fun {M N} f ↦ by
    obtain ⟨V, rfl⟩ := Hom.exists_rep f
    exact isCommuting_surfaceValue (T := twist _ (Z (Hom.mk V)) Sum.isRight)
      (isCommuting_family (D := translationTrinion) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hμ) (hval V)
  let Z' : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
      (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ two) True :=
    fun f ↦ withTrivialScaling (Z f) (hS f) (hb f) fun i ξ ↦ by
      rw [Subsingleton.elim ξ 0, map_zero]
  have hZ' : (fun {M N : ClosedOrientedManifold 1} (f : M ⟶ N) ↦ (Z' f).underlying) = @Z :=
    funext fun _ ↦ funext fun _ ↦ funext fun f ↦ underlying_eq (Z f)
  have hiso : ∀ {α β : Type} {Y : HamiltonianAlgebra fun _ : β ↦ two} (e : α ≃ β) hY hb hm,
      (translations α).IsIsomorphicAlong Y e →
        (scaledTranslations α).IsIsomorphicAlong (withTrivialScaling Y hY hb hm) e :=
    fun _ _ hb _ ⟨f, h₁, h₂, h₃, _⟩ ↦ ⟨f, h₁, h₂, h₃, fun _ t a ↦
      (congrArg f (trivialScalingOf_act (fun _ _ ↦ rfl) t a)).trans
        (trivialScalingOf_act hb t (f a)).symm⟩
  exact ⟨Z', isReducedFieldTheory_of_scalesTrivially
    (fun f ↦ scalesTrivially_withTrivialScaling) (hZ' ▸ hZ), hiso _ _ _ _ hcap, hiso _ _ _ _ hdisc,
    hiso _ _ _ _ hpants⟩

end HamiltonianWitness

end
