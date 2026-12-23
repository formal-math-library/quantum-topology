import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.InfinityCat.SymmetricMonoidalFunctor
import Canon.InfinityCat.SymmetricMonoidalCategory.Sanity
import Canon.Lemmas.InfinityCat.JoinFamiliesMonotone
import Canon.Lemmas.InfinityCat.MeetToTruth
import Canon.Lemmas.InfinityCat.SymmetricMonoidalOf

/-!
# Tests of non-unital right-lax symmetric monoidal functors

* Inert pointed maps: a pointed map is inert exactly when it identifies its target with a
  subset of its source and sends the other points to the base point.  The identities, the
  maps of permutations and the maps `ρ^i` are inert, composites of inert maps are inert, and
  the map that sends all points of `{*, 1, …, n}` other than the base point to `1` is inert
  only for `n = 1`: neither the map from `{*}`, which gives the unit, nor the map from
  `{*, 1, 2}`, which gives the tensor product, is inert.
* Identities and composites are non-unital right-lax symmetric monoidal functors; these
  commute with the projections and preserve the underlying infinity-categories; every
  symmetric monoidal functor is one.
* For partial orders with finite joins as tensor products, the functor of every monotone map
  is one.  So the constant map `1` of the natural numbers with the maximum, which does not
  preserve the unit, and the conjunction of two propositions, which does not preserve the
  tensor products, give non-unital right-lax symmetric monoidal functors that are not
  symmetric monoidal.
* A map over the nerve of pointed finite sets need not be one: the functor that replaces every
  member of a family of propositions by the conjunction of all members, from conjunction to
  disjunction as tensor product, is not.
-/

namespace InfinityCat

universe u w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory

/-! ### Inert pointed maps -/

namespace FinPtd

/-- A pointed map is inert exactly when its target is identified with a subset of its source:
there is an injection `g` from the points of the target to the points of the source such that
a point `i` goes to `j` exactly when `i = g j`; all other points go to the base point. -/
theorem isInert_iff_exists_embedding {m n : FinPtd.{u}} (f : m ⟶ n) :
    IsInert f ↔ ∃ g : Fin n.card ↪ Fin m.card, ∀ i j, f i = some j ↔ g j = i := by
  constructor
  · intro h
    choose g hg huniq using h
    refine ⟨⟨g, fun j j' hjj' => ?_⟩, fun i j => ⟨fun hi => (huniq j i hi).symm, ?_⟩⟩
    · have h1 := hg j
      rw [hjj', hg j'] at h1
      exact (Option.some_injective _ h1).symm
    · rintro rfl
      exact hg j
  · rintro ⟨g, hg⟩ j
    exact ⟨g j, (hg _ j).2 rfl, fun i hi => ((hg i j).1 hi).symm⟩

/-- Identities are inert. -/
theorem isInert_id (m : FinPtd.{u}) : IsInert (𝟙 m) :=
  fun j => ⟨j, rfl, fun _ hi => Option.some_injective _ hi⟩

/-- The pointed map of a permutation is inert. -/
theorem isInert_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsInert (m := FinPtd.of.{u} n) (n := FinPtd.of n) fun i => some (σ i) :=
  fun j => ⟨σ.symm j, congrArg some (σ.apply_symm_apply j), fun i hi => by
    rw [← Option.some_injective _ hi, Equiv.symm_apply_apply]⟩

/-- The maps `ρ^i` are inert. -/
theorem isInert_rho (n : ℕ) (i : Fin n) : IsInert (FinPtd.rho.{u} n i) := by
  intro j
  refine ⟨i, ?_, fun i' hi' => ?_⟩
  · rw [Subsingleton.elim j 0]
    exact if_pos rfl
  · by_contra hne
    have h1 : FinPtd.rho.{u} n i i' = none := if_neg hne
    exact Option.some_ne_none _ ((show FinPtd.rho.{u} n i i' = some j from hi').symm.trans h1)

/-- The map that sends every point of `{*, 1, …, n}` other than the base point to `1` is
inert only for `n = 1`: not for `n = 0`, where it is the map from `{*}` that gives the unit,
and not for `n = 2`, where it gives the tensor product. -/
theorem isInert_fold_iff (n : ℕ) : IsInert (FinPtd.fold.{u} n) ↔ n = 1 := by
  constructor
  · intro h
    obtain ⟨i, -, huniq⟩ := h (0 : Fin 1)
    have h1 : ∀ i' : Fin n, i' = i := fun i' => huniq i' rfl
    have h2 : 0 < n := i.pos
    by_contra hn
    have h3 : 1 < n := by omega
    have h4 := (h1 ⟨0, h2⟩).trans (h1 ⟨1, h3⟩).symm
    exact absurd (congrArg Fin.val h4) (by simp)
  · rintro rfl
    exact fun j => ⟨0, by rw [Subsingleton.elim j 0]; rfl, fun i _ => Subsingleton.elim _ _⟩

/-- The composite of two inert maps is inert. -/
theorem isInert_comp {l m n : FinPtd.{u}} {f : l ⟶ m} {g : m ⟶ n} (hf : IsInert f)
    (hg : IsInert g) : IsInert (f ≫ g) := by
  intro k
  obtain ⟨j, hj, hjuniq⟩ := hg k
  obtain ⟨i, hi, hiuniq⟩ := hf j
  refine ⟨i, ?_, fun i' hi' => ?_⟩
  · change (f i).bind g = some k
    rw [hi]
    exact hj
  · obtain ⟨j', hj', hk⟩ := Option.bind_eq_some_iff.1 (show (f i').bind g = some k from hi')
    rw [hjuniq j' hk] at hj'
    exact hiuniq i' hj'

end FinPtd

namespace NFin

/-- The edge given by a pointed map is inert exactly when the map is. -/
theorem isInertEdge_mk₁_iff {m n : FinPtd.{u}} (f : m ⟶ n) :
    IsInertEdge (ComposableArrows.mk₁ f) ↔ FinPtd.IsInert f :=
  Iff.rfl

/-- The edges `ρ^i` are inert, and the edge from `{*, 1, 2}` to `{*, 1}` that gives the tensor
product is not. -/
theorem isInertEdge_rho_and_not_isInertEdge_fold (n : ℕ) (i : Fin n) :
    IsInertEdge (NFin.rho.{u} n i).edge ∧ ¬ IsInertEdge (NFin.fold.{u} 2).edge :=
  ⟨FinPtd.isInert_rho n i, fun h => absurd ((FinPtd.isInert_fold_iff 2).1 h) (by decide)⟩

end NFin

namespace SymmetricMonoidalInfinityCategory

/-! ### Formal properties -/

section General

variable {C₁ C₂ C₃ : SymmetricMonoidalInfinityCategory.{u}}

/-- The identity is a non-unital right-lax symmetric monoidal functor. -/
theorem isNonUnitalRightLaxFunctor_id (C : SymmetricMonoidalInfinityCategory.{u}) :
    C.IsNonUnitalRightLaxFunctor C (𝟙 C.total) :=
  ⟨Category.id_comp _, fun _ he _ => he⟩

/-- A non-unital right-lax symmetric monoidal functor commutes with the maps to the nerve of
pointed finite sets. -/
theorem comp_proj_of_isNonUnitalRightLaxFunctor {F : C₁.total ⟶ C₂.total}
    (hF : C₁.IsNonUnitalRightLaxFunctor C₂ F) : F ≫ C₂.proj = C₁.proj :=
  hF.1

/-- The composite of two non-unital right-lax symmetric monoidal functors is one. -/
theorem isNonUnitalRightLaxFunctor_comp {F : C₁.total ⟶ C₂.total} {G : C₂.total ⟶ C₃.total}
    (hF : C₁.IsNonUnitalRightLaxFunctor C₂ F) (hG : C₂.IsNonUnitalRightLaxFunctor C₃ G) :
    C₁.IsNonUnitalRightLaxFunctor C₃ (F ≫ G) := by
  refine ⟨by rw [Category.assoc, hG.1, hF.1], fun e he hin => hG.2 _ (hF.2 e he hin) ?_⟩
  have h1 : C₂.proj.app _ (F.app _ e) = C₁.proj.app _ e :=
    congrArg (fun φ : C₁.total ⟶ NFin.{u} => φ.app _ e) hF.1
  exact h1 ▸ hin

/-- Every symmetric monoidal functor is a non-unital right-lax symmetric monoidal functor. -/
theorem isNonUnitalRightLaxFunctor_of_isSymmetricMonoidalFunctor {F : C₁.total ⟶ C₂.total}
    (hF : C₁.IsSymmetricMonoidalFunctor C₂ F) : C₁.IsNonUnitalRightLaxFunctor C₂ F :=
  ⟨hF.1, fun e he _ => hF.2 e he⟩

/-- A non-unital right-lax symmetric monoidal functor sends the underlying infinity-category
of its source into the underlying infinity-category of its target. -/
theorem app_mem_underlying_of_isNonUnitalRightLaxFunctor {F : C₁.total ⟶ C₂.total}
    (hF : C₁.IsNonUnitalRightLaxFunctor C₂ F) {Δ : SimplexCategoryᵒᵖ} {x : C₁.total.obj Δ}
    (hx : x ∈ (underlying C₁.proj).obj Δ) : F.app Δ x ∈ (underlying C₂.proj).obj Δ := by
  change C₂.proj.app Δ (F.app Δ x) ∈ (Subcomplex.ofSimplex (NFin.pt 1)).obj Δ
  have h1 : C₂.proj.app Δ (F.app Δ x) = C₁.proj.app Δ x :=
    congrArg (fun φ : C₁.total ⟶ NFin.{u} => φ.app Δ x) hF.1
  rw [h1]
  exact hx

/-- A non-unital right-lax symmetric monoidal functor preserves the coCartesian edges over the
maps `ρ^i`, which send a family of objects to one of its members: it sends a family of
objects to the family of the images. -/
theorem isCoCartesianEdge_app_of_proj_eq_rho {F : C₁.total ⟶ C₂.total}
    (hF : C₁.IsNonUnitalRightLaxFunctor C₂ F) {e : C₁.total _⦋1⦌}
    (he : IsCoCartesianEdge C₁.proj e) {n : ℕ} {i : Fin n}
    (hi : C₁.proj.app _ e = (NFin.rho.{u} n i).edge) : IsCoCartesianEdge C₂.proj (F.app _ e) :=
  hF.2 e he (by rw [hi]; exact FinPtd.isInert_rho n i)

/-- The only non-unital right-lax symmetric monoidal functor from the unit symmetric monoidal
infinity-category to itself is the identity. -/
theorem isNonUnitalRightLaxFunctor_unit_iff (F : NFin.{u} ⟶ NFin.{u}) :
    SymmetricMonoidalInfinityCategorySanity.unit.{u}.IsNonUnitalRightLaxFunctor
        SymmetricMonoidalInfinityCategorySanity.unit F ↔ F = 𝟙 NFin.{u} :=
  ⟨fun h => (Category.comp_id F).symm.trans h.1, by
    rintro rfl
    exact isNonUnitalRightLaxFunctor_id _⟩

end General

/-! ### Partial orders with finite joins: every monotone map -/

section Join

variable {L L' : Type w} [SemilatticeSup L] [OrderBot L] [SemilatticeSup L'] [OrderBot L']

/-- Between partial orders with finite joins as tensor products, the functor of every monotone
map is a non-unital right-lax symmetric monoidal functor, whether or not the map preserves the
least element and the joins. -/
theorem isNonUnitalRightLaxFunctor_mapMonotone (φ : L →o L') :
    (of (JoinFam.proj L)).IsNonUnitalRightLaxFunctor (of (JoinFam.proj L'))
      (nerveMap (JoinFam.mapMonotone φ)) :=
  ⟨JoinFam.nerveMap_mapMonotone_comp_proj φ, fun e he hin =>
    JoinFam.isCoCartesianEdge_nerveMap_mapMonotone φ e he hin⟩

end Join

/-- The constant map `1` of the natural numbers, with the maximum as tensor product, gives a
non-unital right-lax symmetric monoidal functor, although it does not preserve the unit
`0`. -/
theorem isNonUnitalRightLaxFunctor_const_one :
    (of (JoinFam.proj ℕ)).IsNonUnitalRightLaxFunctor (of (JoinFam.proj ℕ))
      (nerveMap (JoinFam.mapMonotone (OrderHom.const ℕ (1 : ℕ)))) :=
  isNonUnitalRightLaxFunctor_mapMonotone _

/-- The conjunction of two propositions, from the pairs of propositions to the propositions
with disjunction as tensor products, gives a non-unital right-lax symmetric monoidal functor,
although it does not preserve the tensor products. -/
theorem isNonUnitalRightLaxFunctor_andHom :
    (of (JoinFam.proj (Prop × Prop))).IsNonUnitalRightLaxFunctor (of (JoinFam.proj Prop))
      (nerveMap (JoinFam.mapMonotone JoinFam.andHom)) :=
  isNonUnitalRightLaxFunctor_mapMonotone _

/-- Non-unital right-lax symmetric monoidal functors need not be symmetric monoidal: the
functor of the constant map `1` of the natural numbers is one and is not symmetric
monoidal. -/
theorem exists_isNonUnitalRightLaxFunctor_and_not_isSymmetricMonoidalFunctor :
    ∃ (C₁ C₂ : SymmetricMonoidalInfinityCategory.{0}) (F : C₁.total ⟶ C₂.total),
      C₁.IsNonUnitalRightLaxFunctor C₂ F ∧ ¬ C₁.IsSymmetricMonoidalFunctor C₂ F :=
  ⟨_, _, _, isNonUnitalRightLaxFunctor_const_one, fun h =>
    absurd ((JoinFam.isSymMonFunctor_nerveMap_mapMonotone_iff _).1 h).1 (by decide)⟩

/-! ### A map over the nerve of pointed finite sets that is not one -/

/-- The functor that replaces every member of a family of propositions by the conjunction of
all members, from the propositions with conjunction to the propositions with disjunction as
tensor product, commutes with the maps to the nerve of pointed finite sets and is not a
non-unital right-lax symmetric monoidal functor: it does not preserve the coCartesian edge
over `ρ^1` that forgets the false member of the family `(True, False)`. -/
theorem not_isNonUnitalRightLaxFunctor_allHold :
    nerveMap MeetFam.allHold ≫ PropFam.proj.{0} = MeetFam.proj Prop ∧
      ¬ (of (MeetFam.proj Prop)).IsNonUnitalRightLaxFunctor (of PropFam.proj.{0})
        (nerveMap MeetFam.allHold) :=
  ⟨rfl, fun h => MeetFam.not_isCoCartesianEdge_allHold
    (h.2 _ (MeetFam.isCoCartesianEdge_toPush _ _) MeetFam.existsUnique_forgetSecond)⟩

end SymmetricMonoidalInfinityCategory

end InfinityCat
