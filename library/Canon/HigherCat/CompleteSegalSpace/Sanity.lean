import Canon.HigherCat.CompleteSegalSpace
import Canon.HigherCat.SegalSpace.Sanity
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.IsoNerveComplete
import Canon.Lemmas.HigherCat.ToInvSpace
import Canon.Lemmas.HigherCat.VertexPowerSegal
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests of complete Segal spaces

Completeness is tested first against its other forms. The degeneracy map `X_0 ⟶ X_1` factors
through the space of invertible arrows in exactly one way, so a Segal space is complete as soon
as some factorisation of the degeneracy map is a weak homotopy equivalence, and then every
factorisation is one. In a complete Segal space every invertible arrow lies in the path
component of an identity arrow, and so its source and its target lie in one path component of
the space of objects: isomorphic objects are joined by a path.

The nerve of a category, with discrete levels, is complete exactly when its only isomorphisms
are identity arrows, which is Example 1.13 of the source. So the nerve of a partially ordered
set is complete, and the nerve of a non-trivial group is a Segal space that is not complete.

Examples with levels that are not discrete are the constant simplicial space on a Kan complex,
every simplicial space with Kan levels whose structure maps are all weak homotopy equivalences,
and the classification diagram `N(C, Iso C)` of a category `C`, which is Example 1.23 of the
source: the functor sending an object to its identity arrow is an equivalence from the groupoid
of objects of `C` to the groupoid of the isomorphisms of `C`. For the category with two objects
and exactly one arrow between any two of them, the classification diagram is complete although
the map from its level `0` to its space of invertible arrows is no isomorphism: completeness
asks for a weak homotopy equivalence. The simplicial space whose level `n` is the `(n + 1)`-fold
power of the nerve of a non-trivial group shows that a bijection on path components is not
enough: all its levels are connected, and it is not complete.
-/

namespace HigherCat

universe v u

open CategoryTheory Simplicial Opposite

/-! ### Other forms of completeness -/

/-- A simplicial space is a complete Segal space exactly when it is a Segal space and the
degeneracy map `X_0 ⟶ X_1` factors through the space of invertible arrows by a weak homotopy
equivalence. -/
theorem isCompleteSegalSpace_iff_exists_comp_ι (X : SimplicialObject SSet.{u}) :
    IsCompleteSegalSpace X ↔ IsSegalSpace X ∧
      ∃ φ : X _⦋0⦌ ⟶ (invSpace X : SSet.{u}),
        φ ≫ (invSpace X).ι = X.σ 0 ∧ IsWeakEquivalence φ :=
  isCompleteSegalSpace_iff_exists X

/-- Completeness can be read off any factorisation of the degeneracy map `X_0 ⟶ X_1` through
the space of invertible arrows: there is only one. -/
theorem isCompleteSegalSpace_iff_of_comp_ι {X : SimplicialObject SSet.{u}}
    (φ : X _⦋0⦌ ⟶ (invSpace X : SSet.{u})) (hφ : φ ≫ (invSpace X).ι = X.σ 0) :
    IsCompleteSegalSpace X ↔ IsSegalSpace X ∧ IsWeakEquivalence φ := by
  rw [eq_toInvSpace_of_comp_ι hφ]
  exact Iff.rfl

/-- In a complete Segal space every invertible arrow lies in the path component, in the space
of arrows `X_1`, of an identity arrow. -/
theorem exists_π₀_mk_σ_zero_eq_of_isCompleteSegalSpace {X : SimplicialObject SSet.{u}}
    (h : IsCompleteSegalSpace X) {e : (X _⦋1⦌) _⦋0⦌} (he : IsInvertible X e) :
    ∃ x : (X _⦋0⦌) _⦋0⦌, SSet.π₀.mk ((X.σ 0).app (op ⦋0⦌) x) = SSet.π₀.mk e := by
  obtain ⟨c, hc⟩ := (IsWeakEquivalence.bijective_mapπ₀ h.2).2
    (SSet.π₀.mk (⟨e, (mem_invSpace_obj_zero_iff X e).2 he⟩ : (invSpace X : SSet.{u}) _⦋0⦌))
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨x, congrArg (SSet.mapπ₀ (invSpace X).ι) hc⟩

/-- In a complete Segal space the source and the target of an invertible arrow lie in the same
path component of the space of objects `X_0`: isomorphic objects are joined by a path. -/
theorem π₀_mk_edgeSource_eq_edgeTarget_of_isCompleteSegalSpace {X : SimplicialObject SSet.{u}}
    (h : IsCompleteSegalSpace X) {e : (X _⦋1⦌) _⦋0⦌} (he : IsInvertible X e) :
    SSet.π₀.mk (edgeSource X e) = SSet.π₀.mk (edgeTarget X e) := by
  obtain ⟨x, hx⟩ := exists_π₀_mk_σ_zero_eq_of_isCompleteSegalSpace h he
  have hv : ∀ j : Fin 2, (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌)
      ((X.σ 0).app (op ⦋0⦌) x) = x := by
    intro j
    have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ :=
      Subsingleton.elim _ _
    simp [SimplicialObject.σ, ← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, e]
  have h₀ := congrArg (SSet.mapπ₀ (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)) hx
  have h₁ := congrArg (SSet.mapπ₀ (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) hx
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hv] at h₀ h₁
  exact h₀.symm.trans h₁

/-! ### Nerves of categories -/

/-- The nerve of a category, viewed as a simplicial space with discrete levels, is a complete
Segal space exactly when every isomorphism of the category is an identity arrow. -/
theorem isCompleteSegalSpace_nerve_iff (C : Type u) [Category.{v} C] :
    IsCompleteSegalSpace (nerve C ⋙ SimplicialObject.const (Type (max u v))) ↔
      ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h :=
  (isCompleteSegalSpace_comp_discrete_iff (nerve C)).trans
    ((and_iff_right (inferInstance : (nerve C).IsStrictSegal)).trans
      ((forall_congr' fun e => iff_congr (isInvertible_nerve_iff_isIso_hom C e) Iff.rfl).trans
        (forall_isIso_hom_iff_exists_σ_eq_iff C)))

/-- The nerve of a partially ordered set is a complete Segal space. -/
theorem isCompleteSegalSpace_nerve_partialOrder (P : Type u) [PartialOrder P] :
    IsCompleteSegalSpace (nerve P ⋙ SimplicialObject.const (Type u)) :=
  (isCompleteSegalSpace_nerve_iff P).2 (forall_isIso_eq_eqToHom_of_partialOrder P)

/-- The nerve of a non-trivial group, viewed as a category with one object, is a Segal space
that is not complete: every element of the group is an isomorphism of that category, and only
the unit is an identity arrow. -/
theorem isSegalSpace_and_not_isCompleteSegalSpace_nerve_singleObj (G : Type u) [Group G]
    [Nontrivial G] :
    IsSegalSpace (nerve (SingleObj G) ⋙ SimplicialObject.const (Type u)) ∧
      ¬ IsCompleteSegalSpace (nerve (SingleObj G) ⋙ SimplicialObject.const (Type u)) := by
  refine ⟨isSegalSpace_nerve_comp_discrete _, fun h => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨h₁, h₂⟩ := (isCompleteSegalSpace_nerve_iff (SingleObj G)).1 h (SingleObj.star G)
    (SingleObj.star G) g inferInstance
  exact hg h₂

/-- Completeness is about the map that sends an object to its identity arrow, and not about the
existence of some weak homotopy equivalence: for the category with countably many objects and
exactly one arrow between any two of them both spaces are countably infinite and discrete, and
its nerve is not complete. -/
theorem not_isCompleteSegalSpace_nerve_codiscrete_nat :
    ¬ IsCompleteSegalSpace (nerve (Codiscrete ℕ) ⋙ SimplicialObject.const Type) := fun h => by
  have : IsIso (default : Codiscrete.mk 0 ⟶ Codiscrete.mk 1) :=
    ⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  obtain ⟨he, -⟩ := (isCompleteSegalSpace_nerve_iff (Codiscrete ℕ)).1 h _ _
    (default : Codiscrete.mk 0 ⟶ Codiscrete.mk 1) this
  exact absurd (congrArg Codiscrete.as he) (by simp)

/-! ### Examples with levels that are not discrete -/

/-- The constant simplicial space on a simplicial set `K` is a complete Segal space exactly when
`K` is a Kan complex: this is how a space is a complete Segal space. -/
theorem isCompleteSegalSpace_const_obj_iff (K : SSet.{u}) :
    IsCompleteSegalSpace ((Functor.const SimplexCategoryᵒᵖ).obj K) ↔ SSet.KanComplex K := by
  constructor
  · intro h
    exact h.1.1 0
  · intro h
    refine (isCompleteSegalSpace_iff_exists _).2 ⟨(isSegalSpace_const_obj_iff K).2 h, ?_⟩
    rw [invSpace_const_obj]
    exact ⟨(SSet.Subcomplex.topIso K).inv, rfl, isWeakEquivalence_of_isIso _⟩

/-- A simplicial space whose levels are Kan complexes and all of whose structure maps are weak
homotopy equivalences is a complete Segal space: it is a Segal space in which every arrow is
invertible, and the degeneracy map from `X_0` to `X_1` is a weak homotopy equivalence. -/
theorem isCompleteSegalSpace_of_isWeakEquivalence_map (X : SimplicialObject SSet.{u})
    (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌))
    (h : ∀ {m n : SimplexCategory} (θ : m ⟶ n), IsWeakEquivalence (X.map θ.op)) :
    IsCompleteSegalSpace X := by
  refine (isCompleteSegalSpace_iff_exists _).2 ⟨isSegalSpace_of_isWeakEquivalence_map X hX h, ?_⟩
  rw [invSpace_eq_top_of_isWeakEquivalence_σ X hX (h (SimplexCategory.σ 0))]
  exact ⟨X.σ 0 ≫ (SSet.Subcomplex.topIso _).inv, by simp,
    (h (SimplexCategory.σ 0)).comp (isWeakEquivalence_of_isIso _)⟩

/-- The classification diagram `N(C, Iso C)` of a category `C` is a complete Segal space, which
is Example 1.23 of the source. Its invertible arrows are the isomorphisms of `C`, so that its
space of invertible arrows is the nerve of the groupoid of the isomorphisms of `C`, and the
functor sending an object to its identity arrow is an equivalence from the groupoid of objects
of `C` to that groupoid. -/
theorem isCompleteSegalSpace_isoNerve (C : Type u) [Category.{v} C] :
    IsCompleteSegalSpace (isoNerve C) := by
  refine (isCompleteSegalSpace_iff_exists _).2 ⟨isSegalSpace_isoNerve C, ?_⟩
  obtain ⟨τ, hτ, hτι⟩ := exists_isIso_lift_nerveMap_ι (isoChain C) (invSpace (isoNerve C))
    (mem_invSpace_isoNerve_iff C)
  let ψ : (isoNerve C) _⦋0⦌ ⟶ nerve (isoChain C).FullSubcategory :=
    nerveMap ((isoChain C).lift (degenerateChain C) (isoChain_degenerateChain_obj C))
  have hψ : IsWeakEquivalence ψ := isWeakEquivalence_nerveMap_lift_degenerateChain C
  exact ⟨ψ ≫ τ, (Category.assoc ψ τ _).trans (congrArg (ψ ≫ ·) hτι),
    hψ.comp (isWeakEquivalence_of_isIso τ)⟩

/-- Completeness asks for a weak homotopy equivalence and not for an isomorphism. The
classification diagram of the category with two objects and exactly one arrow between any two
of them is a complete Segal space, although the map from its level `0` to its space of
invertible arrows is not an isomorphism: every arrow is invertible, and the arrow between the
two different objects is no identity arrow. -/
theorem isCompleteSegalSpace_and_not_isIso_toInvSpace_codiscreteSpace_bool :
    IsCompleteSegalSpace (codiscreteSpace (nerve (Codiscrete Bool))) ∧
      ¬ IsIso (toInvSpace (codiscreteSpace (nerve (Codiscrete Bool)))) :=
  ⟨isCompleteSegalSpace_codiscreteSpace_bool_and_not_isIso.1,
    isCompleteSegalSpace_codiscreteSpace_bool_and_not_isIso.2 _ (toInvSpace_ι _)⟩

/-- Completeness asks for more than a bijection on path components. For a non-trivial group `G`
the simplicial space whose level `n` is the `(n + 1)`-fold power of the nerve of `G`, with the
projections as face maps and the diagonals as degeneracy maps, is a Segal space with connected
levels in which every arrow is invertible. It is not complete, since the diagonal of the nerve
of `G` is no weak homotopy equivalence: an arrow between two points does not determine a path
between them. -/
theorem bijective_mapπ₀_toInvSpace_and_not_isCompleteSegalSpace_vertexPower (G : Type) [Group G]
    [Nontrivial G] :
    IsSegalSpace (vertexPower.flip.obj (nerve (SingleObj G))) ∧
      Function.Bijective (SSet.mapπ₀ (toInvSpace (vertexPower.flip.obj (nerve (SingleObj G))))) ∧
      ¬ IsCompleteSegalSpace (vertexPower.flip.obj (nerve (SingleObj G))) := by
  set K := nerve (SingleObj G) with hK
  have : SSet.KanComplex K := kanComplex_nerve_singleObj G
  let c : K _⦋0⦌ := nerveEquiv.symm (SingleObj.star G)
  have hK₀ : Subsingleton (K _⦋0⦌) := (nerveEquiv (C := SingleObj G)).subsingleton
  let X : SimplicialObject SSet.{0} := vertexPower.flip.obj K
  have h₁ : Subsingleton ((X _⦋1⦌) _⦋0⦌) := ⟨fun a b => funext fun _ => Subsingleton.elim _ _⟩
  have h₀ : Subsingleton ((X _⦋0⦌) _⦋0⦌) := ⟨fun a b => funext fun _ => Subsingleton.elim _ _⟩
  let x : (X _⦋0⦌) _⦋0⦌ := fun _ => c
  have hinv : invSpace X = ⊤ := top_unique fun n s _ i => by
    rw [Subsingleton.elim ((X _⦋1⦌).map (SimplexCategory.const ⦋0⦌ n.unop i).op s)
      ((X.σ 0).app (op ⦋0⦌) x)]
    exact isInvertible_σ_zero X x
  refine ⟨isSegalSpace_vertexPower_flip_obj K, ⟨fun a b _ => ?_, fun y => ?_⟩, fun h => ?_⟩
  · induction a with | _ a
    induction b with | _ b
    rw [Subsingleton.elim a b]
  · induction y with | _ y
    exact ⟨SSet.π₀.mk x, congrArg SSet.π₀.mk (Subtype.ext (Subsingleton.elim _ _))⟩
  · have hι : IsIso (invSpace X).ι := by
      rw [hinv]
      exact (SSet.Subcomplex.topIso _).isIso_hom
    have hσ : IsWeakEquivalence (X.σ (0 : Fin 1)) := by
      rw [← toInvSpace_ι]
      exact h.2.comp (isWeakEquivalence_of_isIso _)
    have hp : HomotopyClass.mk (vertexPower.π (op ⦋1⦌) K 0) =
        HomotopyClass.mk (vertexPower.π (op ⦋1⦌) K 1) := (hσ K).1 rfl
    have hc : HomotopyClass.mk (𝟙 K) = HomotopyClass.mk (SSet.const c : K ⟶ K) :=
      congrArg (HomotopyClass.precomp
        (vertexPower.lift (op ⦋1⦌) ![𝟙 K, SSet.const c]) K) hp
    have hu := (isWeakEquivalence_toUnit_iff_isWeakEquivalence_const c).2
      ((isWeakEquivalence_of_isIso (𝟙 K)).of_homotopyClass_eq hc)
    exact not_subsingleton G ((isWeakEquivalence_toUnit_nerve_singleObj_iff G).1 hu)

/-! ### Completeness without the Segal condition -/

/-- Completeness asks for the Segal condition and not only for levels that are Kan complexes. In
the inner horn `Λ[2, 1]`, viewed as a simplicial space with discrete levels, only the identity
arrows are invertible, so the map from level `0` to the space of invertible arrows is a weak
homotopy equivalence; but two composable arrows have no composite, so it is not complete. -/
theorem isWeakEquivalence_toInvSpace_and_not_isCompleteSegalSpace_horn :
    (∀ n : ℕ, SSet.KanComplex
        (((Λ[2, 1] : SSet.{u}) ⋙ SimplicialObject.const (Type u)) _⦋n⦌)) ∧
      IsWeakEquivalence (toInvSpace ((Λ[2, 1] : SSet.{u}) ⋙ SimplicialObject.const (Type u))) ∧
      ¬ IsCompleteSegalSpace ((Λ[2, 1] : SSet.{u}) ⋙ SimplicialObject.const (Type u)) := by
  refine ⟨fun _ => discrete_kanComplex _, ?_,
    fun h => not_isSegalSpace_horn_comp_discrete h.1⟩
  suffices key : ∀ e : (Λ[2, 1] : SSet.{u}) _⦋1⦌,
      e ∈ (invSpace ((Λ[2, 1] : SSet.{u}) ⋙ SimplicialObject.const (Type u))).obj (op ⦋0⦌) ↔
        ∃ v, (Λ[2, 1] : SSet.{u}).σ (0 : Fin 1) v = e by
    obtain ⟨φ, hφ, hw⟩ := (exists_isWeakEquivalence_σ_comp_discrete_iff (Λ[2, 1] : SSet.{u})
      (invSpace _)).2 key
    rwa [eq_toInvSpace_of_comp_ι hφ] at hw
  refine fun e => ⟨fun he => ?_, fun hv => ?_⟩
  · obtain ⟨g, -⟩ :=
      ((isInvertible_comp_discrete_iff_exists_compStruct _ e).1 (he 0)).1
    refine ⟨(Λ[2, 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e, ?_⟩
    have hs : g.edge.1 0 = e.1 1 := congrArg (fun v => v.1 0) g.src_eq
    have ht : g.edge.1 1 = e.1 0 := congrArg (fun v => v.1 0) g.tgt_eq
    have h1 : g.edge.1 0 ≤ g.edge.1 1 := SSet.stdSimplex.monotone_apply _ (Fin.zero_le _)
    have h2 : e.1 0 ≤ e.1 1 := SSet.stdSimplex.monotone_apply _ (Fin.zero_le _)
    rw [hs, ht] at h1
    have h : e.1 0 = e.1 1 := le_antisymm h2 h1
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    · rfl
    · exact h
  · obtain ⟨v, rfl⟩ := hv
    refine (mem_invSpace_obj_zero_iff _ _).2 ?_
    exact isInvertible_σ_zero ((Λ[2, 1] : SSet.{u}) ⋙ SimplicialObject.const (Type u)) v

end HigherCat
