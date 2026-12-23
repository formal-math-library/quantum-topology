/-
Components and genera of the classes of two-dimensional bordisms.
-/
import Canon.Lemmas.Bordism.Handle
import Canon.Lemmas.Bordism.SurfaceTypeStep

/-!
# Components and genera of classes of two-dimensional bordisms

The number of components of a bordism and the sum of the genera of its components depend only on
its class in the bordism category.  This file computes them for disjoint unions, for composites
and for relabellings, and finds their values on the handled spiders and on the closed surfaces
of `Canon/Lemmas/Bordism/Handle.lean`.

## Main definitions

* `BordismB.Hom.compCount f`: the number of components of the bordisms of the class `f`.
* `BordismB.Hom.genusSum f`: the sum of the genera of their components.
* `BordismB.Hom.IsInSurjective f`: every component of the bordisms of the class `f` contains a
  circle of the incoming end.

## Main results

* `BordismB.Hom.genusSum_comp`: the sum of the genera of a composite, in terms of the two
  factors, of the numbers of components and of the number of circles of the middle manifold.
* `BordismB.Hom.compCount_comp_eq_one`: a connected class followed by a class all of whose
  components contain an incoming circle is connected.
* `BordismB.compCount_hspider`, `BordismB.genusSum_hspider`, `BordismB.compCount_closedSurface`,
  `BordismB.genusSum_closedSurface`: the handled spider `hspider h k` and the closed surface
  `closedSurface h` are connected of genus `h`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold

variable {M N L M' N' : ClosedOrientedManifold 1}

/-! ### Counting on bordisms -/

/-- Equivalent bordisms have the same number of components. -/
theorem card_connectedComponents_of_equiv {W W' : BordismB M N} (h : W.Equiv W') :
    Fintype.card (ConnectedComponents W.carrier) =
      Fintype.card (ConnectedComponents W'.carrier) := by
  obtain ⟨e, -⟩ := h.exists_connectedComponentsEquiv
  exact Fintype.card_congr e

/-- The sums of the genera of the components of two equivalent bordisms are equal. -/
theorem sum_genus_of_equiv {W W' : BordismB M N} (h : W.Equiv W') :
    ∑ c, genus W c = ∑ c, genus W' c := by
  obtain ⟨e, -, -, hg⟩ := h.exists_connectedComponentsEquiv
  exact Fintype.sum_equiv e _ _ fun c => (hg genusData c).symm

/-- A connected bordism has one component. -/
theorem card_connectedComponents_eq_one (W : BordismB M N) [ConnectedSpace W.carrier] :
    Fintype.card (ConnectedComponents W.carrier) = 1 := by
  obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
  exact Fintype.card_eq_one_iff.2 ⟨ConnectedComponents.mk x, fun c => Subsingleton.elim _ _⟩

/-- The components of a disjoint union of bordisms are the components of the two summands. -/
theorem card_connectedComponents_sum (W : BordismB M N) (W' : BordismB M' N') :
    Fintype.card (ConnectedComponents (W.sum W').carrier) =
      Fintype.card (ConnectedComponents W.carrier) +
        Fintype.card (ConnectedComponents W'.carrier) := by
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (sumCompEquiv W W').symm

/-- The sum of the genera of a disjoint union of bordisms. -/
theorem sum_genus_sum (W : BordismB M N) (W' : BordismB M' N') :
    ∑ c, genus (W.sum W') c = ∑ c, genus W c + ∑ c, genus W' c := by
  have e : ∑ v, Sum.elim (genus W) (genus W') v = ∑ c, genus (W.sum W') c := by
    refine Fintype.sum_equiv (sumCompEquiv W W') _ _ fun v => ?_
    rcases v with c | c
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      exact (genus_sum_inl W W' x).symm
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      exact (genus_sum_inr W W' x).symm
  rw [← e, Fintype.sum_sum_type]
  rfl

/-- If every component of each of two bordisms contains an incoming circle, the same holds for
their disjoint union. -/
theorem surjective_compIn_sum {W : BordismB M N} {W' : BordismB M' N'}
    (h : Function.Surjective W.compIn) (h' : Function.Surjective W'.compIn) :
    Function.Surjective (W.sum W').compIn := by
  intro c
  obtain ⟨v, rfl⟩ := (sumCompEquiv W W').surjective c
  rcases v with v | v
  · obtain ⟨a, rfl⟩ := h v
    refine ⟨(ConnectedComponents.equivSum M.carrier M'.carrier).symm (Sum.inl a), ?_⟩
    refine (ConnectedComponents.equivSum W.carrier W'.carrier).injective ?_
    rw [compIn_sum, _root_.Equiv.apply_symm_apply]
    exact ((ConnectedComponents.equivSum W.carrier W'.carrier).apply_symm_apply _).symm
  · obtain ⟨a, rfl⟩ := h' v
    refine ⟨(ConnectedComponents.equivSum M.carrier M'.carrier).symm (Sum.inr a), ?_⟩
    refine (ConnectedComponents.equivSum W.carrier W'.carrier).injective ?_
    rw [compIn_sum, _root_.Equiv.apply_symm_apply]
    exact ((ConnectedComponents.equivSum W.carrier W'.carrier).apply_symm_apply _).symm

section Glue

variable {W₁ : BordismB M N} {W₂ : BordismB N L} {X : BordismB M L} {j₁ : W₁.carrier → X.carrier}
  {j₂ : W₂.carrier → X.carrier}

/-- The fibres of a map between finite types have as many points as its source. -/
theorem sum_card_fiber {V P : Type*} [Fintype V] [Fintype P] [DecidableEq P] (κ : V → P) :
    ∑ c, Fintype.card {v // κ v = c} = Fintype.card V := by
  classical
  simp_rw [Fintype.card_subtype]
  exact (Finset.card_eq_sum_card_fiberwise fun v _ => Finset.mem_univ (κ v)).symm

/-- **The genera of a gluing.**  The sum of the genera of a gluing of two bordisms plus the
numbers of components of the two pieces is the sum of their genera plus the number of circles of
the middle manifold plus the number of components of the gluing. -/
theorem IsGluing.sum_genus_add (h : IsGluing W₁ W₂ X j₁ j₂) :
    ∑ c, genus X c + (Fintype.card (ConnectedComponents W₁.carrier) +
        Fintype.card (ConnectedComponents W₂.carrier)) =
      ∑ c, genus W₁ c + ∑ c, genus W₂ c + Fintype.card (ConnectedComponents N.carrier) +
        Fintype.card (ConnectedComponents X.carrier) := by
  classical
  have key := Finset.sum_congr (rfl : (Finset.univ : Finset (ConnectedComponents X.carrier)) = _)
    fun c _ => genus_glue h (hasGenus W₁) (hasGenus W₂) c
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_card_fiber,
    sum_card_fiber, Finset.sum_fiberwise, Fintype.sum_sum_type, Fintype.card_sum] at key
  simpa using key

/-- If every component of each of two bordisms contains an incoming circle, the same holds for
their gluing. -/
theorem IsGluing.surjective_compIn (h : IsGluing W₁ W₂ X j₁ j₂)
    (h₁ : Function.Surjective W₁.compIn) (h₂ : Function.Surjective W₂.compIn) :
    Function.Surjective X.compIn := by
  intro c
  obtain ⟨v, rfl⟩ := h.compMap_surjective c
  rcases v with v | v
  · obtain ⟨a, rfl⟩ := h₁ v
    exact ⟨a, (h.compMap_compIn a).symm⟩
  · obtain ⟨e, rfl⟩ := h₂ v
    obtain ⟨a, ha⟩ := h₁ (W₁.compOut e)
    exact ⟨a, by rw [← h.compMap_compIn, ha, h.compMap_edge]⟩

/-- A gluing of a connected bordism with a bordism all of whose components contain an incoming
circle is connected. -/
theorem IsGluing.card_connectedComponents_eq_one (h : IsGluing W₁ W₂ X j₁ j₂)
    (h₁ : Fintype.card (ConnectedComponents W₁.carrier) = 1)
    (h₂ : Function.Surjective W₂.compIn) :
    Fintype.card (ConnectedComponents X.carrier) = 1 := by
  obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.1 h₁
  refine Fintype.card_eq_one_iff.2 ⟨h.compMap (Sum.inl v₀), fun c => ?_⟩
  obtain ⟨v, rfl⟩ := h.compMap_surjective c
  rcases v with v | v
  · rw [hv₀ v]
  · obtain ⟨e, rfl⟩ := h₂ v
    rw [← h.compMap_edge, hv₀ (W₁.compOut e)]

end Glue

/-- Every component of a connected bordism with a nonempty incoming end contains an incoming
circle. -/
theorem surjective_compIn_of_connectedSpace (W : BordismB M N) [ConnectedSpace W.carrier]
    [Nonempty M.carrier] : Function.Surjective W.compIn := fun c => by
  obtain ⟨x⟩ : Nonempty M.carrier := inferInstance
  exact ⟨ConnectedComponents.mk x, Subsingleton.elim _ _⟩

/-! ### The circles of a one-manifold -/

/-- The circles of a disjoint union of one-manifolds are the circles of the two summands. -/
theorem card_circles_tensorObj (M N : ClosedOrientedManifold 1) :
    Fintype.card (ConnectedComponents (M ⊗ N).carrier) =
      Fintype.card (ConnectedComponents M.carrier) +
        Fintype.card (ConnectedComponents N.carrier) := by
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (ConnectedComponents.equivSum M.carrier N.carrier)

/-- The empty one-manifold has no circle. -/
theorem card_circles_unit :
    Fintype.card (ConnectedComponents (𝟙_ (ClosedOrientedManifold 1)).carrier) = 0 :=
  Nat.card_eq_fintype_card.symm.trans card_connectedComponents_empty

/-- The circle is one circle. -/
theorem card_circles_circle : Fintype.card (ConnectedComponents circle.carrier) = 1 :=
  Nat.card_eq_fintype_card.symm.trans card_connectedComponents_circle

/-- The disjoint union of `n` circles has `n` circles. -/
theorem card_circles_tensorPow_circle (n : ℕ) :
    Fintype.card (ConnectedComponents (BraidRep.tensorPow circle n).carrier) = n := by
  induction n with
  | zero => exact card_circles_unit
  | succ n ih =>
    have e := card_circles_tensorObj circle (BraidRep.tensorPow circle n)
    rw [card_circles_circle, ih] at e
    exact e.trans (Nat.add_comm 1 n)

/-- Diffeomorphic one-manifolds have the same number of circles. -/
theorem IsGeometric.card_circles_eq {φ : M ≅ N} (hφ : IsGeometric φ) :
    Fintype.card (ConnectedComponents M.carrier) =
      Fintype.card (ConnectedComponents N.carrier) := by
  obtain ⟨d, -, -⟩ := hφ
  exact Fintype.card_congr d.toHomeomorph.connectedComponentsEquiv

/-! ### Counting on classes -/

/-- The number of components of the bordisms of a class. -/
def Hom.compCount (f : M ⟶ N) : ℕ :=
  Quotient.liftOn f (fun W => Fintype.card (ConnectedComponents W.carrier))
    fun _ _ h => card_connectedComponents_of_equiv h

/-- The sum of the genera of the components of the bordisms of a class. -/
def Hom.genusSum (f : M ⟶ N) : ℕ :=
  Quotient.liftOn f (fun W => ∑ c, genus W c) fun _ _ h => sum_genus_of_equiv h

/-- Every component of the bordisms of the class contains a circle of the incoming end. -/
def Hom.IsInSurjective (f : M ⟶ N) : Prop :=
  ∃ W : BordismB M N, Hom.mk W = f ∧ Function.Surjective W.compIn

/-- The number of components of the class of a bordism. -/
theorem Hom.compCount_mk (W : BordismB M N) :
    Hom.compCount (Hom.mk W : M ⟶ N) = Fintype.card (ConnectedComponents W.carrier) :=
  rfl

/-- The sum of the genera of the class of a bordism. -/
theorem Hom.genusSum_mk (W : BordismB M N) :
    Hom.genusSum (Hom.mk W : M ⟶ N) = ∑ c, genus W c :=
  rfl

/-- The condition on the incoming circles does not depend on the representative of a class. -/
theorem Hom.isInSurjective_mk_iff {W : BordismB M N} :
    Hom.IsInSurjective (Hom.mk W : M ⟶ N) ↔ Function.Surjective W.compIn := by
  constructor
  · rintro ⟨W', hW', hs⟩
    obtain ⟨e, hin, -⟩ := (Hom.mk_eq_mk_iff.1 hW').exists_connectedComponentsEquiv
    intro c
    obtain ⟨a, ha⟩ := hs (e.symm c)
    exact ⟨a, by rw [hin, ha, e.apply_symm_apply]⟩
  · exact fun h => ⟨W, rfl, h⟩

/-- The components of a disjoint union of classes. -/
theorem Hom.compCount_tensorHom (f : M ⟶ N) (g : M' ⟶ N') :
    Hom.compCount (f ⊗ₘ g) = Hom.compCount f + Hom.compCount g := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  obtain ⟨W', rfl⟩ := Hom.exists_rep g
  exact card_connectedComponents_sum W W'

/-- The genera of a disjoint union of classes. -/
theorem Hom.genusSum_tensorHom (f : M ⟶ N) (g : M' ⟶ N') :
    Hom.genusSum (f ⊗ₘ g) = Hom.genusSum f + Hom.genusSum g := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  obtain ⟨W', rfl⟩ := Hom.exists_rep g
  exact sum_genus_sum W W'

/-- A disjoint union of classes whose components contain incoming circles has the same
property. -/
theorem Hom.IsInSurjective.tensorHom {f : M ⟶ N} {g : M' ⟶ N'} (hf : Hom.IsInSurjective f)
    (hg : Hom.IsInSurjective g) : Hom.IsInSurjective (f ⊗ₘ g) := by
  obtain ⟨W, rfl, hW⟩ := hf
  obtain ⟨W', rfl, hW'⟩ := hg
  exact ⟨W.sum W', rfl, surjective_compIn_sum hW hW'⟩

/-- **The genera of a composite.**  The sum of the genera of a composite of two classes plus
their numbers of components is the sum of their genera plus the number of circles of the middle
manifold plus the number of components of the composite. -/
theorem Hom.genusSum_comp (f : M ⟶ N) (g : N ⟶ L) :
    Hom.genusSum (f ≫ g) + (Hom.compCount f + Hom.compCount g) =
      Hom.genusSum f + Hom.genusSum g + Fintype.card (ConnectedComponents N.carrier) +
        Hom.compCount (f ≫ g) := by
  obtain ⟨W₁, rfl⟩ := Hom.exists_rep f
  obtain ⟨W₂, rfl⟩ := Hom.exists_rep g
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing W₁ W₂
  have hcomp : ((Hom.mk W₁ : M ⟶ N) ≫ (Hom.mk W₂ : N ⟶ L) : M ⟶ L) = (Hom.mk X : M ⟶ L) :=
    Hom.mk_comp_mk_eq_of_isGluing hX
  rw [hcomp]
  exact hX.sum_genus_add

/-- A connected class followed by a class all of whose components contain an incoming circle
is connected. -/
theorem Hom.compCount_comp_eq_one {f : M ⟶ N} {g : N ⟶ L} (hf : Hom.compCount f = 1)
    (hg : Hom.IsInSurjective g) : Hom.compCount (f ≫ g) = 1 := by
  obtain ⟨W₁, rfl⟩ := Hom.exists_rep f
  obtain ⟨W₂, rfl, hW₂⟩ := hg
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing W₁ W₂
  have hcomp : ((Hom.mk W₁ : M ⟶ N) ≫ (Hom.mk W₂ : N ⟶ L) : M ⟶ L) = (Hom.mk X : M ⟶ L) :=
    Hom.mk_comp_mk_eq_of_isGluing hX
  rw [hcomp]
  exact hX.card_connectedComponents_eq_one hf hW₂

/-- A composite of classes whose components contain incoming circles has the same property. -/
theorem Hom.IsInSurjective.comp {f : M ⟶ N} {g : N ⟶ L} (hf : Hom.IsInSurjective f)
    (hg : Hom.IsInSurjective g) : Hom.IsInSurjective (f ≫ g) := by
  obtain ⟨W₁, rfl, hW₁⟩ := hf
  obtain ⟨W₂, rfl, hW₂⟩ := hg
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing W₁ W₂
  exact ⟨X, (Hom.mk_comp_mk_eq_of_isGluing hX).symm, hX.surjective_compIn hW₁ hW₂⟩

/-! ### Relabellings -/

/-- The components of the class attached to a diffeomorphism are the circles of its source. -/
theorem Hom.compCount_ofDiffeo (d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hd : M.orientation.Preserves N.orientation d) :
    Hom.compCount (Hom.ofDiffeo d hd : M ⟶ N) = Fintype.card (ConnectedComponents M.carrier) :=
  (Fintype.card_congr (_root_.Equiv.ofBijective _ (bijective_compIn_ofDiffeo d hd))).symm

/-- The class attached to a diffeomorphism has genus zero. -/
theorem Hom.genusSum_ofDiffeo (d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hd : M.orientation.Preserves N.orientation d) :
    Hom.genusSum (Hom.ofDiffeo d hd : M ⟶ N) = 0 :=
  Finset.sum_eq_zero fun c _ => genus_ofDiffeo d hd c

/-- Every component of the class attached to a diffeomorphism contains an incoming circle. -/
theorem Hom.isInSurjective_ofDiffeo (d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hd : M.orientation.Preserves N.orientation d) :
    Hom.IsInSurjective (Hom.ofDiffeo d hd : M ⟶ N) :=
  ⟨BordismB.ofDiffeo d hd, rfl, (bijective_compIn_ofDiffeo d hd).2⟩

/-- The components of a geometric isomorphism are the circles of its source. -/
theorem IsGeometric.compCount_hom {φ : M ≅ N} (hφ : IsGeometric φ) :
    Hom.compCount φ.hom = Fintype.card (ConnectedComponents M.carrier) := by
  obtain ⟨d, hd, rfl⟩ := hφ
  exact Hom.compCount_ofDiffeo d hd

/-- A geometric isomorphism has genus zero. -/
theorem IsGeometric.genusSum_hom {φ : M ≅ N} (hφ : IsGeometric φ) : Hom.genusSum φ.hom = 0 := by
  obtain ⟨d, hd, rfl⟩ := hφ
  exact Hom.genusSum_ofDiffeo d hd

/-- Every component of a geometric isomorphism contains an incoming circle. -/
theorem IsGeometric.isInSurjective_hom {φ : M ≅ N} (hφ : IsGeometric φ) :
    Hom.IsInSurjective φ.hom := by
  obtain ⟨d, hd, rfl⟩ := hφ
  exact Hom.isInSurjective_ofDiffeo d hd

/-- Relabelling the outgoing end of a class does not change its number of components. -/
theorem IsGeometric.compCount_comp_hom {φ : N ≅ L} (hφ : IsGeometric φ) (f : M ⟶ N) :
    Hom.compCount (f ≫ φ.hom) = Hom.compCount f := by
  obtain ⟨d, hd, rfl⟩ := hφ
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  have e : ((Hom.mk W : M ⟶ N) ≫ (isoOfDiffeo d hd).hom : M ⟶ L) =
      Hom.mk (W.relabelOut d hd) := Hom.mk_comp_ofDiffeo W d hd
  rw [e]
  rfl

/-- Relabelling the outgoing end of a class does not change the sum of its genera. -/
theorem IsGeometric.genusSum_comp_hom {φ : N ≅ L} (hφ : IsGeometric φ) (f : M ⟶ N) :
    Hom.genusSum (f ≫ φ.hom) = Hom.genusSum f := by
  have key := Hom.genusSum_comp f φ.hom
  rw [hφ.compCount_comp_hom, hφ.genusSum_hom, hφ.compCount_hom] at key
  omega

/-- Relabelling the incoming end of a class does not change its number of components. -/
theorem IsGeometric.compCount_hom_comp {φ : M ≅ N} (hφ : IsGeometric φ) (f : N ⟶ L) :
    Hom.compCount (φ.hom ≫ f) = Hom.compCount f := by
  obtain ⟨d, hd, rfl⟩ := hφ
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  have e : ((isoOfDiffeo d hd).hom ≫ (Hom.mk W : N ⟶ L) : M ⟶ L) =
      Hom.mk (W.relabelIn d hd) := Hom.ofDiffeo_comp_mk W d hd
  rw [e]
  rfl

/-- Relabelling the incoming end of a class does not change the sum of its genera. -/
theorem IsGeometric.genusSum_hom_comp {φ : M ≅ N} (hφ : IsGeometric φ) (f : N ⟶ L) :
    Hom.genusSum (φ.hom ≫ f) = Hom.genusSum f := by
  have key := Hom.genusSum_comp φ.hom f
  rw [hφ.compCount_hom_comp, hφ.genusSum_hom, hφ.compCount_hom,
    hφ.card_circles_eq] at key
  omega

/-- The components of an identity are the circles of the manifold. -/
theorem Hom.compCount_id (M : ClosedOrientedManifold 1) :
    Hom.compCount (𝟙 M) = Fintype.card (ConnectedComponents M.carrier) :=
  (isGeometric_refl M).compCount_hom

/-- An identity has genus zero. -/
theorem Hom.genusSum_id (M : ClosedOrientedManifold 1) : Hom.genusSum (𝟙 M) = 0 :=
  (isGeometric_refl M).genusSum_hom

/-- Every component of an identity contains an incoming circle. -/
theorem Hom.isInSurjective_id (M : ClosedOrientedManifold 1) : Hom.IsInSurjective (𝟙 M) :=
  (isGeometric_refl M).isInSurjective_hom

/-! ### The generators -/

/-- The disc is connected. -/
theorem compCount_mk_disc :
    Hom.compCount (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) = 1 :=
  have := connectedSpace_disc
  card_connectedComponents_eq_one disc

/-- The disc has genus zero. -/
theorem genusSum_mk_disc :
    Hom.genusSum (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) = 0 :=
  Finset.sum_eq_zero fun c _ => genus_disc c

/-- The reversed disc has genus zero. -/
theorem genusSum_mk_cap :
    Hom.genusSum (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) = 0 :=
  Finset.sum_eq_zero fun c _ => isGenusZero_cap.1 genusData c

/-- The reversed disc is connected. -/
theorem compCount_mk_cap :
    Hom.compCount (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) = 1 :=
  have := connectedSpace_cap
  card_connectedComponents_eq_one cap

/-- The reversed disc contains its incoming circle. -/
theorem isInSurjective_mk_cap :
    Hom.IsInSurjective (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) :=
  have := connectedSpace_cap
  have : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  Hom.isInSurjective_mk_iff.2 (surjective_compIn_of_connectedSpace cap)

/-- The pair of pants is connected. -/
theorem compCount_mk_pants :
    Hom.compCount (Hom.mk pants : circle ⊗ circle ⟶ circle) = 1 :=
  have := connectedSpace_pants
  card_connectedComponents_eq_one pants

/-- The pair of pants has genus zero. -/
theorem genusSum_mk_pants :
    Hom.genusSum (Hom.mk pants : circle ⊗ circle ⟶ circle) = 0 :=
  Finset.sum_eq_zero fun c _ => genus_pants c

/-- The pair of pants contains its incoming circles. -/
theorem isInSurjective_mk_pants :
    Hom.IsInSurjective (Hom.mk pants : circle ⊗ circle ⟶ circle) :=
  have := connectedSpace_pants
  have : Nonempty (circle.sum circle).carrier := ⟨Sum.inl (1 : Circle)⟩
  Hom.isInSurjective_mk_iff.2 (surjective_compIn_of_connectedSpace pants)

/-- The reversed pair of pants is connected. -/
theorem compCount_mk_copants :
    Hom.compCount (Hom.mk copants : circle ⟶ circle ⊗ circle) = 1 :=
  have := connectedSpace_copants
  card_connectedComponents_eq_one copants

/-- The reversed pair of pants has genus zero. -/
theorem genusSum_mk_copants :
    Hom.genusSum (Hom.mk copants : circle ⟶ circle ⊗ circle) = 0 :=
  Finset.sum_eq_zero fun c _ => isGenusZero_copants.1 genusData c

/-- The reversed pair of pants contains its incoming circle. -/
theorem isInSurjective_mk_copants :
    Hom.IsInSurjective (Hom.mk copants : circle ⟶ circle ⊗ circle) :=
  have := connectedSpace_copants
  have : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  Hom.isInSurjective_mk_iff.2 (surjective_compIn_of_connectedSpace copants)

/-! ### Handles, spiders and closed surfaces -/

/-- The handle contains its incoming circle. -/
theorem isInSurjective_handle : Hom.IsInSurjective handle :=
  isInSurjective_mk_copants.comp isInSurjective_mk_pants

/-- The handle is connected. -/
theorem compCount_handle : Hom.compCount handle = 1 :=
  Hom.compCount_comp_eq_one compCount_mk_copants isInSurjective_mk_pants

/-- The handle has genus one. -/
theorem genusSum_handle : Hom.genusSum handle = 1 := by
  have key := Hom.genusSum_comp (Hom.mk copants : circle ⟶ circle ⊗ circle)
    (Hom.mk pants : circle ⊗ circle ⟶ circle)
  rw [show ((Hom.mk copants : circle ⟶ circle ⊗ circle) ≫
      (Hom.mk pants : circle ⊗ circle ⟶ circle)) = handle from rfl, compCount_handle,
    compCount_mk_copants, compCount_mk_pants, genusSum_mk_copants, genusSum_mk_pants,
    card_circles_tensorObj, card_circles_circle] at key
  omega

/-- The iterated handle contains its incoming circle. -/
theorem isInSurjective_handlePow (h : ℕ) : Hom.IsInSurjective (handlePow h) := by
  induction h with
  | zero => exact Hom.isInSurjective_id circle
  | succ h ih => exact ih.comp isInSurjective_handle

/-- The iterated handle is connected. -/
theorem compCount_handlePow (h : ℕ) : Hom.compCount (handlePow h) = 1 := by
  induction h with
  | zero => exact (Hom.compCount_id circle).trans card_circles_circle
  | succ h ih => exact Hom.compCount_comp_eq_one ih isInSurjective_handle

/-- The composite of `h` handles has genus `h`. -/
theorem genusSum_handlePow (h : ℕ) : Hom.genusSum (handlePow h) = h := by
  induction h with
  | zero => exact Hom.genusSum_id circle
  | succ h ih =>
    have key := Hom.genusSum_comp (handlePow h) handle
    rw [← handlePow_succ, compCount_handlePow, compCount_handlePow, compCount_handle, ih,
      genusSum_handle, card_circles_circle] at key
    omega

/-- The disc followed by handles is connected. -/
theorem compCount_mk_disc_comp_handlePow (h : ℕ) :
    Hom.compCount ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow h) = 1 :=
  Hom.compCount_comp_eq_one compCount_mk_disc (isInSurjective_handlePow h)

/-- The disc followed by `h` handles has genus `h`. -/
theorem genusSum_mk_disc_comp_handlePow (h : ℕ) :
    Hom.genusSum ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow h) = h := by
  have key := Hom.genusSum_comp (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle)
    (handlePow h)
  rw [compCount_mk_disc_comp_handlePow, compCount_mk_disc, compCount_handlePow,
    genusSum_mk_disc, genusSum_handlePow, card_circles_circle] at key
  omega

/-- The reversed pair of pants on the first circles of a one-manifold contains its incoming
circles. -/
theorem isInSurjective_mk_copants_whiskerRight (X : ClosedOrientedManifold 1) :
    Hom.IsInSurjective (((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X) ≫
      (α_ circle circle X).hom) := by
  rw [← tensorHom_id]
  exact (isInSurjective_mk_copants.tensorHom (Hom.isInSurjective_id X)).comp
    (isGeometric_associator circle circle X).isInSurjective_hom

/-- The components of the reversed pair of pants on the first circles of a one-manifold: one
more than the circles of the rest. -/
theorem compCount_mk_copants_whiskerRight (X : ClosedOrientedManifold 1) :
    Hom.compCount (((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X) ≫
      (α_ circle circle X).hom) = 1 + Fintype.card (ConnectedComponents X.carrier) := by
  rw [(isGeometric_associator circle circle X).compCount_comp_hom, ← tensorHom_id,
    Hom.compCount_tensorHom, compCount_mk_copants, Hom.compCount_id]

/-- The reversed pair of pants on the first circles of a one-manifold has genus zero. -/
theorem genusSum_mk_copants_whiskerRight (X : ClosedOrientedManifold 1) :
    Hom.genusSum (((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X) ≫
      (α_ circle circle X).hom) = 0 := by
  rw [(isGeometric_associator circle circle X).genusSum_comp_hom, ← tensorHom_id,
    Hom.genusSum_tensorHom, genusSum_mk_copants, Hom.genusSum_id]

/-- The iterated reversed pair of pants contains its incoming circle. -/
theorem isInSurjective_coprodIter (k : ℕ) : Hom.IsInSurjective (coprodIter k) := by
  induction k with
  | zero => exact (isGeometric_rightUnitor circle).symm.isInSurjective_hom
  | succ k ih => exact ih.comp (isInSurjective_mk_copants_whiskerRight _)

/-- The iterated reversed pair of pants is connected. -/
theorem compCount_coprodIter (k : ℕ) : Hom.compCount (coprodIter k) = 1 := by
  induction k with
  | zero =>
    exact (isGeometric_rightUnitor circle).symm.compCount_hom.trans card_circles_circle
  | succ k ih => exact Hom.compCount_comp_eq_one ih (isInSurjective_mk_copants_whiskerRight _)

/-- A reversed pair of pants on the first circle of the outgoing end of a connected class does
not change the sum of its genera. -/
theorem genusSum_comp_mk_copants_whiskerRight {A X : ClosedOrientedManifold 1}
    (s : A ⟶ circle ⊗ X) (hs : Hom.compCount s = 1) :
    Hom.genusSum (s ≫ ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X) ≫
      (α_ circle circle X).hom) = Hom.genusSum s := by
  have key := Hom.genusSum_comp s (((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X) ≫
    (α_ circle circle X).hom)
  rw [Hom.compCount_comp_eq_one hs (isInSurjective_mk_copants_whiskerRight X), hs,
    compCount_mk_copants_whiskerRight, genusSum_mk_copants_whiskerRight,
    card_circles_tensorObj, card_circles_circle] at key
  omega

/-- The iterated reversed pair of pants has genus zero. -/
theorem genusSum_coprodIter (k : ℕ) : Hom.genusSum (coprodIter k) = 0 := by
  induction k with
  | zero => exact (isGeometric_rightUnitor circle).symm.genusSum_hom
  | succ k ih =>
    exact (genusSum_comp_mk_copants_whiskerRight (X := BraidRep.tensorPow circle k)
      (coprodIter k) (compCount_coprodIter k)).trans ih

/-- The handled spider is connected. -/
theorem compCount_hspider (h k : ℕ) : Hom.compCount (hspider h k) = 1 :=
  Hom.compCount_comp_eq_one (compCount_mk_disc_comp_handlePow h) (isInSurjective_coprodIter k)

/-- The handled spider with `h` handles has genus `h`. -/
theorem genusSum_hspider (h k : ℕ) : Hom.genusSum (hspider h k) = h := by
  have key := Hom.genusSum_comp
    ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow h) (coprodIter k)
  rw [show ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow h) ≫
      coprodIter k = hspider h k from rfl, compCount_hspider,
    compCount_mk_disc_comp_handlePow, compCount_coprodIter, genusSum_mk_disc_comp_handlePow,
    genusSum_coprodIter, card_circles_circle] at key
  omega

/-- The closed surface is connected. -/
theorem compCount_closedSurface (h : ℕ) : Hom.compCount (closedSurface h) = 1 :=
  Hom.compCount_comp_eq_one (compCount_mk_disc_comp_handlePow h) isInSurjective_mk_cap

/-- The closed surface with `h` handles has genus `h`. -/
theorem genusSum_closedSurface (h : ℕ) : Hom.genusSum (closedSurface h) = h := by
  have key := Hom.genusSum_comp
    ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow h)
    (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1))
  rw [show ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow h) ≫
      (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) = closedSurface h from rfl,
    compCount_closedSurface, compCount_mk_disc_comp_handlePow, compCount_mk_cap,
    genusSum_mk_disc_comp_handlePow, genusSum_mk_cap, card_circles_circle] at key
  omega

end BordismB

end
