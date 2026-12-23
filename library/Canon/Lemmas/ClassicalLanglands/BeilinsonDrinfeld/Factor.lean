import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.FactorBlocks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Factorisation of the Beilinson–Drinfeld Grassmannian

The diagonal maps exhibit `Gr_I` as base changes, there is exactly one factorisation isomorphism
over the locus of separated blocks, and both are compatible with the unit sections and with
composition.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace BeilinsonDrinfeldGrassmannian

open AlgebraicGeometry AlgebraicGeometry.BeilinsonDrinfeld

variable {k : CommRingCat.{u}} (X : Over (Spec k)) [IsSeparated X.hom] (G : Over (Spec k))
  [GrpObj G] {I J : Type u} [Finite J] {φ : J → I}

section Diagonal

omit [IsSeparated X.hom] in
/-- Inverse image along the identity is bijective for equal opens. -/
theorem pullbackOpen_id_bijective {Y : Over (Spec k)} {U U' : Y.left.Opens} (h : U' ≤ U)
    (h' : U ≤ U') :
    Function.Bijective fun c : TrivialisedTorsor.Class G (openInclusion U) =>
      c.pullbackOpen (𝟙 Y) (U' := U') h := by
  obtain rfl := le_antisymm h h'
  exact Function.bijective_iff_existsUnique _ |>.2 fun c =>
    ⟨c, TrivialisedTorsor.Class.pullbackOpen_id c _,
      fun d hd => (TrivialisedTorsor.Class.pullbackOpen_id d _).symm.trans hd⟩

variable [Finite I]

/-- **The diagonal is the base change along the diagonal of the powers.** -/
theorem isPullback_diagonal (hφ : Function.Surjective φ) :
    IsPullback (proj X G I) (diagonal X G I hφ)
      (Functor.whiskerRight ((Scheme.schemePoints k).map (powerMap X φ)) uliftFunctor.{u + 1})
      (proj X G J) := by
  refine IsPullback.of_forall_isPullback_app fun R => (Types.isPullback_iff _ _ _ _).2
    ⟨rfl, ?_, ?_⟩
  · rintro ⟨x, c⟩ ⟨x', c'⟩ ⟨h₁, h₂⟩
    obtain rfl : x = x' := congrArg ULift.down h₁
    refine congrArg (Point.mk x) ?_
    exact (pullbackOpen_id_bijective G (offGraphs_powerMap_le hφ x)
      (offGraphs_le_powerMap φ x)).1 (eq_of_heq (Point.mk.inj h₂).2)
  · rintro ⟨x⟩ ⟨y, c⟩ h
    obtain rfl : x ≫ powerMap X φ = y := congrArg ULift.down h
    refine ⟨⟨x, c.pullbackOpen (𝟙 _) (offGraphs_le_powerMap φ x)⟩, rfl, congrArg (Point.mk _) ?_⟩
    exact (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen c _ _ _ _).trans
      ((TrivialisedTorsor.Class.pullbackOpen_congr c (Category.id_comp _) _).trans
        (TrivialisedTorsor.Class.pullbackOpen_id c _))

/-- **Composites of diagonals are diagonals.** -/
theorem diagonal_comp_diagonal {K : Type u} [Finite K] {ψ : K → J}
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) :
    diagonal X G I hφ ≫ diagonal X G J hψ = diagonal X G I (hφ.comp hψ) := by
  ext R a
  refine Point.ext_of_pullbackOpen
    ((Category.assoc a.x _ _).trans (congrArg (a.x ≫ ·) (powerMap_comp φ ψ))) ?_
  refine (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans ?_
  refine (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans ?_
  exact TrivialisedTorsor.Class.pullbackOpen_congr _ (by simp) _

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- The trivial torsor is a section of the projection. -/
theorem unit_comp_proj : unit X G I ≫ proj X G I = 𝟙 _ :=
  rfl

/-- The diagonal respects the unit sections. -/
theorem unit_comp_diagonal (hφ : Function.Surjective φ) :
    unit X G I ≫ diagonal X G I hφ =
      Functor.whiskerRight ((Scheme.schemePoints k).map (powerMap X φ)) uliftFunctor.{u + 1} ≫
        unit X G J := by
  ext R x
  exact congrArg (Point.mk _) (TrivialisedTorsor.Class.pullbackOpen_trivial _ _)

end Diagonal

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- Two families of parts of one point agree. -/
theorem eq_of_isBlockPart_of_isBlockPart {T : Over (Spec k)} {a : Point X G J T}
    (h : IsBlockSeparated φ a.x) {i : I} {b b' : Point X G {j // φ j = i} T}
    (hb : IsBlockPart φ i a b) (hb' : IsBlockPart φ i a b') : b = b' :=
  (existsUnique_isBlockPart a h i).unique hb hb'

variable (φ) in
/-- **There is exactly one factorisation isomorphism.** -/
theorem existsUnique_isFactorisation [Finite I] [Nonempty I] :
    ∃! c : separatedGrassmannian X G φ ≅ blockProduct X G φ, IsFactorisation c := by
  choose b hb using fun (R : CommAlgCat.{u} k) (a : (separatedGrassmannian X G φ).obj R)
    (i : I) => (existsUnique_isBlockPart a.1 a.2 i).exists
  let F : ∀ R, (separatedGrassmannian X G φ).obj R → (blockProduct X G φ).obj R := fun R a =>
    ⟨b R a, (joinBlocks_eq_of_isBlockPart (hb R a)).symm ▸ a.2⟩
  have hF : ∀ R, Function.Bijective (F R) := fun R => by
    refine ⟨fun a a' e => Subtype.ext (eq_of_isBlockPart a.2 (hb R a) fun i => ?_), fun p => ?_⟩
    · rw [show b R a i = b R a' i from congrFun (congrArg Subtype.val e) i]
      exact hb R a' i
    · obtain ⟨a, ha, hp⟩ := exists_forall_isBlockPart p.1 p.2
      exact ⟨⟨a, ha⟩, Subtype.ext (funext fun i =>
        eq_of_isBlockPart_of_isBlockPart X G ha (hb R ⟨a, ha⟩ i) (hp i))⟩
  refine ⟨NatIso.ofComponents (fun R => (Equiv.ofBijective (F R) (hF R)).toIso) fun {R S} f => ?_,
    hb, fun c hc => ?_⟩
  · ext a
    apply Subtype.ext
    funext i
    exact eq_of_isBlockPart_of_isBlockPart X G (a := a.1.map ((algSpec k).rightOp.map f).unop)
      (a.2.comp ((algSpec k).rightOp.map f).unop)
      (hb S ⟨a.1.map ((algSpec k).rightOp.map f).unop, a.2.comp _⟩ i)
      (isBlockPart_map (hb R a i) ((algSpec k).rightOp.map f).unop)
  · ext R a
    exact Subtype.ext (funext fun i =>
      eq_of_isBlockPart_of_isBlockPart X G a.2 (hc R a i) (hb R a i))

/-- The factorisation isomorphism respects the unit sections. -/
theorem isFactorisation_unit [Finite I] {c : separatedGrassmannian X G φ ≅ blockProduct X G φ}
    (hc : IsFactorisation c) (R : CommAlgCat.{u} k)
    (x : ((algSpec k).rightOp.obj R).unop ⟶ power X J) (hx : IsBlockSeparated φ x) (i : I) :
    (c.hom.app R ⟨(unit X G J).app R ⟨x⟩, hx⟩).1 i =
      (unit X G {j // φ j = i}).app R ⟨x ≫ powerMap X Subtype.val⟩ :=
  eq_of_isBlockPart_of_isBlockPart X G
    (a := (⟨x, TrivialisedTorsor.Class.unit G _⟩ : Point X G J _)) hx
    (hc R ⟨⟨x, TrivialisedTorsor.Class.unit G _⟩, hx⟩ i) (isBlockPart_trivial x i)

/-- **The factorisation isomorphisms are compatible with the diagonals.** -/
theorem isFactorisation_diagonal [Finite I] {K : Type u} [Finite K] {ψ : K → J}
    (hψ : Function.Surjective ψ) {c : separatedGrassmannian X G φ ≅ blockProduct X G φ}
    {c' : separatedGrassmannian X G (φ ∘ ψ) ≅ blockProduct X G (φ ∘ ψ)}
    (hc : IsFactorisation c) (hc' : IsFactorisation c') (R : CommAlgCat.{u} k)
    (a : (separatedGrassmannian X G φ).obj R) :
    ∃ h : IsBlockSeparated (φ ∘ ψ) ((diagonal X G J hψ).app R a.1).x,
      ∀ i : I, (c'.hom.app R ⟨(diagonal X G J hψ).app R a.1, h⟩).1 i =
        (diagonal X G {j // φ j = i}
            (show Function.Surjective (Subtype.map ψ (fun _ hl => hl) :
                {l // (φ ∘ ψ) l = i} → {j // φ j = i}) from
              fun ⟨j, hj⟩ => by obtain ⟨l, rfl⟩ := hψ j; exact ⟨⟨l, hj⟩, rfl⟩)).app R
          ((c.hom.app R a).1 i) :=
  ⟨isBlockSeparated_powerMap ψ a.2, fun i => eq_of_isBlockPart_of_isBlockPart X G
    (a := a.1.repeatCoordinates hψ) (isBlockSeparated_powerMap ψ a.2)
    (hc' R ⟨a.1.repeatCoordinates hψ, isBlockSeparated_powerMap ψ a.2⟩ i)
    (isBlockPart_repeatCoordinates hψ (hc R a i)
      fun ⟨j, hj⟩ => by obtain ⟨l, rfl⟩ := hψ j; exact ⟨⟨l, hj⟩, rfl⟩)⟩

end BeilinsonDrinfeldGrassmannian
