/-
The restricted category of cobordisms of degree zero, and its trace group.
-/
import Canon.BarNatan.Cob3
import Canon.BarNatan.CobordismDegree
import Canon.Lemmas.BarNatan.DegreeEuler
import Canon.Lemmas.BarNatan.KhovanovOver
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

/-!
# The restricted category `Cob³₀/l(k)` and the trace groups `Ξ_k`

For a set `B_k` of `k` points on the boundary circle, Bar-Natan restricts the category
`Cob³/l(B_k)` in three ways at once: the coefficients of the formal combinations of cobordisms
are taken in `ℤ[1/2]`, every cobordism with a component of genus greater than `1` is set to
zero, and, the objects being the smoothings with a formal degree shift `S{m}`, only the
morphisms of degree `0` between the shifted objects are kept.  The result is the category
`BarNatan.Cob3Zero k`.  Its trace group, the direct sum of the groups of endomorphisms of all
its objects modulo the relation `F ≫ G = G ≫ F`, is `BarNatan.traceGroup k`.

## Main definitions

* `BarNatan.Cobordism.HasHighGenus`: a cobordism has a component of genus greater than `1`.
* `BarNatan.Cob3Half k`: the quotient of the formal `ℤ[1/2]`-linear combinations of cobordisms
  by the local relations `S`, `T`, `4Tu` and by the cobordisms with a component of genus
  greater than `1`, a `ℤ[1/2]`-linear category.
* `BarNatan.Cob3Half.homogeneous`: its morphisms that are combinations of cobordisms of one
  degree.
* `BarNatan.RestrictedSmoothing k`: the smoothings with a degree shift and the morphisms of
  degree `0` between them, a preadditive category.
* `BarNatan.Cob3Zero k`: the category `Cob³₀/l(k)`; `BarNatan.Cob3Zero.forget k` is the functor
  to `Cob3Half k` that forgets the degree shifts.
* `BarNatan.traceGroup k`: the trace group `Ξ_k` of `Cob³₀/l(k)`; `BarNatan.traceGroup.of O`
  regards an endomorphism of the object `O` as a member of it.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

/-- The ring `ℤ[1/2]` of the integers with `2` inverted, the coefficients of the restricted
category of cobordisms. -/
abbrev ZInvTwo : Type := Localization.Away (2 : ℤ)

/-- The cobordism has a component of genus greater than `1`: a component that meets the boundary
curve, given by one of its ports, or a component without boundary. -/
def Cobordism.HasHighGenus {O O' : Smoothing k} (C : Cobordism O O') : Prop :=
  (∃ x, 1 < C.genus x) ∨ ∃ g ∈ C.closed, 1 < g

instance Cobordism.HasHighGenus.instDecidable {O O' : Smoothing k} (C : Cobordism O O') :
    Decidable C.HasHighGenus :=
  @instDecidableOr _ _ inferInstance Multiset.decidableExistsMultiset

/-- A smoothing as an object of the `ℤ[1/2]`-linear envelope of `Cob3 k`. -/
noncomputable def Cob3.halfOf (O : Smoothing k) : Free ZInvTwo (Cob3 k) :=
  (Free.embedding ZInvTwo (Cob3 k)).obj (Cob3.of O)

/-- A cobordism as a morphism of the `ℤ[1/2]`-linear envelope of `Cob3 k`. -/
noncomputable def Cob3.halfMk {O O' : Smoothing k} (C : Cobordism O O') :
    Cob3.halfOf O ⟶ Cob3.halfOf O' :=
  (Free.embedding ZInvTwo (Cob3 k)).map (Cob3.homMk C)

/-- The formal `ℤ[1/2]`-linear combinations of cobordisms from `O` to `O'` that are set to zero
in the restricted category: the integral combinations that the local relations `S`, `T` and
`4Tu` set to zero, read with coefficients in `ℤ[1/2]`, and every cobordism with a component of
genus greater than `1`. -/
def restrictedGen (O O' : Smoothing k) : Set (Cob3.halfOf O ⟶ Cob3.halfOf O') :=
  {x | (∃ y ∈ localGen O O', x = (Cob3.changeCoeff ZInvTwo k).map y) ∨
    ∃ C : Cobordism O O', C.HasHighGenus ∧ x = Cob3.halfMk C}

/-- Two formal `ℤ[1/2]`-linear combinations of cobordisms are related when their difference is
a sum of composites `a ≫ x ≫ b`, or their negatives, with `x` in `restrictedGen`. -/
def restrictedRel (k : ℕ) : HomRel (Free ZInvTwo (Cob3 k)) := fun X Y f g =>
  f - g ∈ AddSubgroup.closure {y : X ⟶ Y | ∃ (O O' : Smoothing k) (a : X ⟶ Cob3.halfOf O)
    (x : Cob3.halfOf O ⟶ Cob3.halfOf O') (b : Cob3.halfOf O' ⟶ Y),
    x ∈ restrictedGen O O' ∧ y = a ≫ x ≫ b}

instance restrictedRel.instCongruence : Congruence (restrictedRel k) where
  equivalence :=
    { refl := fun f => by
        simp only [restrictedRel, sub_self]
        exact zero_mem _
      symm := fun {f g} h => by
        have := neg_mem h
        rwa [neg_sub] at this
      trans := fun {f g h} h₁ h₂ => by
        have := add_mem h₁ h₂
        rwa [sub_add_sub_cancel] at this }
  comp_left := fun {X Y Z} f g g' h => by
    simp only [restrictedRel] at h ⊢
    rw [← Preadditive.comp_sub]
    refine AddSubgroup.closure_induction (p := fun y _ => f ≫ y ∈ AddSubgroup.closure _)
      ?_ ?_ ?_ ?_ h
    · rintro y ⟨O, O', a, x, b, hx, rfl⟩
      exact AddSubgroup.subset_closure ⟨O, O', f ≫ a, x, b, hx, by rw [Category.assoc]⟩
    · rw [Limits.comp_zero]
      exact zero_mem _
    · intro y z _ _ hy hz
      rw [Preadditive.comp_add]
      exact add_mem hy hz
    · intro y _ hy
      rw [Preadditive.comp_neg]
      exact neg_mem hy
  comp_right := fun {X Y Z} f f' g h => by
    simp only [restrictedRel] at h ⊢
    rw [← Preadditive.sub_comp]
    refine AddSubgroup.closure_induction (p := fun y _ => y ≫ g ∈ AddSubgroup.closure _)
      ?_ ?_ ?_ ?_ h
    · rintro y ⟨O, O', a, x, b, hx, rfl⟩
      exact AddSubgroup.subset_closure ⟨O, O', a, x, b ≫ g, hx, by simp only [Category.assoc]⟩
    · rw [Limits.zero_comp]
      exact zero_mem _
    · intro y z _ _ hy hz
      rw [Preadditive.add_comp]
      exact add_mem hy hz
    · intro y _ hy
      rw [Preadditive.neg_comp]
      exact neg_mem hy

theorem restrictedRel_add ⦃X Y : Free ZInvTwo (Cob3 k)⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y)
    (hf : restrictedRel k f₁ f₂) (hg : restrictedRel k g₁ g₂) :
    restrictedRel k (f₁ + g₁) (f₂ + g₂) := by
  have := add_mem hf hg
  rwa [sub_add_sub_comm] at this

theorem restrictedRel_smul (r : ZInvTwo) ⦃X Y : Free ZInvTwo (Cob3 k)⦄ (f₁ f₂ : X ⟶ Y)
    (h : restrictedRel k f₁ f₂) : restrictedRel k (r • f₁) (r • f₂) := by
  simp only [restrictedRel] at h ⊢
  rw [← smul_sub]
  refine AddSubgroup.closure_induction (p := fun y _ => r • y ∈ AddSubgroup.closure _)
    ?_ ?_ ?_ ?_ h
  · rintro y ⟨O, O', a, x, b, hx, rfl⟩
    exact AddSubgroup.subset_closure ⟨O, O', r • a, x, b, hx, (Linear.smul_comp _ _ _ r a _).symm⟩
  · rw [smul_zero]
    exact zero_mem _
  · intro y z _ _ hy hz
    rw [show r • (y + z) = r • y + r • z from smul_add r y z]
    exact add_mem hy hz
  · intro y _ hy
    rw [show r • -y = -(r • y) from smul_neg r y]
    exact neg_mem hy

noncomputable instance restrictedRel.instPreadditive :
    Preadditive (CategoryTheory.Quotient (restrictedRel k)) :=
  Quotient.preadditive (restrictedRel k) restrictedRel_add

instance restrictedRel.functor_additive :
    (CategoryTheory.Quotient.functor (restrictedRel k)).Additive :=
  CategoryTheory.Quotient.functor_additive (restrictedRel k) restrictedRel_add

noncomputable instance restrictedRel.instLinear :
    Linear ZInvTwo (CategoryTheory.Quotient (restrictedRel k)) :=
  Quotient.linear ZInvTwo (restrictedRel k) restrictedRel_smul

noncomputable section

/-- The category `Cob³/l(B)` for a set `B` of `k` boundary points, tensored with `ℤ[1/2]` and
taken modulo the cobordisms with a component of genus greater than `1`: the quotient of the
category of formal `ℤ[1/2]`-linear combinations of cobordisms between smoothings with `k`
boundary points by the local relations `S`, `T` and `4Tu` and by the relation that a cobordism
with a component of genus greater than `1` is zero. -/
def Cob3Half (k : ℕ) : Type 1 := CategoryTheory.Quotient (restrictedRel k)
deriving Category, Preadditive

instance Cob3Half.instLinear (k : ℕ) : Linear ZInvTwo (Cob3Half k) :=
  restrictedRel.instLinear

end

/-- A smoothing as an object of `Cob3Half k`. -/
noncomputable def Cob3Half.of (O : Smoothing k) : Cob3Half k :=
  (CategoryTheory.Quotient.functor (restrictedRel k)).obj (Cob3.halfOf O)

/-- A cobordism as a morphism of `Cob3Half k`. -/
noncomputable def Cob3Half.homMk {O O' : Smoothing k} (C : Cobordism O O') :
    Cob3Half.of O ⟶ Cob3Half.of O' :=
  (CategoryTheory.Quotient.functor (restrictedRel k)).map (Cob3.halfMk C)

theorem Cob3Half.homMk_id (O : Smoothing k) :
    Cob3Half.homMk (Cobordism.id O) = 𝟙 (Cob3Half.of O) :=
  (congrArg (fun f => (CategoryTheory.Quotient.functor (restrictedRel k)).map
      ((Free.embedding ZInvTwo (Cob3 k)).map f)) (Cob3.homMk_id O)).trans
    ((congrArg (CategoryTheory.Quotient.functor (restrictedRel k)).map
      ((Free.embedding ZInvTwo (Cob3 k)).map_id _)).trans
      ((CategoryTheory.Quotient.functor (restrictedRel k)).map_id _))

theorem Cob3Half.homMk_comp {O O' O'' : Smoothing k} (C : Cobordism O O')
    (C' : Cobordism O' O'') :
    Cob3Half.homMk C ≫ Cob3Half.homMk C' = Cob3Half.homMk (C.comp C') :=
  (((CategoryTheory.Quotient.functor (restrictedRel k)).map_comp _ _).symm.trans
    (congrArg (CategoryTheory.Quotient.functor (restrictedRel k)).map
      ((Free.embedding ZInvTwo (Cob3 k)).map_comp _ _).symm)).trans
    (congrArg (fun f => (CategoryTheory.Quotient.functor (restrictedRel k)).map
      ((Free.embedding ZInvTwo (Cob3 k)).map f)) (Cob3.homMk_comp C C'))

/-- The morphisms of `Cob3Half k` from `O` to `O'` that are homogeneous of degree `d`: the
`ℤ[1/2]`-linear combinations of the classes of the cobordisms from `O` to `O'` of degree `d`. -/
noncomputable def Cob3Half.homogeneous (O O' : Smoothing k) (d : ℤ) :
    Submodule ZInvTwo (Cob3Half.of O ⟶ Cob3Half.of O') :=
  Submodule.span ZInvTwo {f | ∃ C : Cobordism O O', C.deg = d ∧ f = Cob3Half.homMk C}

theorem Cob3Half.id_mem_homogeneous (O : Smoothing k) :
    𝟙 (Cob3Half.of O) ∈ Cob3Half.homogeneous O O 0 :=
  Submodule.subset_span ⟨Cobordism.id O,
    (Cobordism.degree_eq_sub _).symm.trans (Cobordism.degree_id O), (Cob3Half.homMk_id O).symm⟩

theorem Cob3Half.comp_mem_homogeneous {O O' O'' : Smoothing k} {d d' : ℤ}
    {f : Cob3Half.of O ⟶ Cob3Half.of O'} {g : Cob3Half.of O' ⟶ Cob3Half.of O''}
    (hf : f ∈ Cob3Half.homogeneous O O' d) (hg : g ∈ Cob3Half.homogeneous O' O'' d') :
    f ≫ g ∈ Cob3Half.homogeneous O O'' (d + d') := by
  refine Submodule.span_induction
    (p := fun f _ => f ≫ g ∈ Cob3Half.homogeneous O O'' (d + d')) ?_ ?_ ?_ ?_ hf
  · rintro f ⟨C, hC, rfl⟩
    refine Submodule.span_induction
      (p := fun g _ => Cob3Half.homMk C ≫ g ∈ Cob3Half.homogeneous O O'' (d + d')) ?_ ?_ ?_ ?_ hg
    · rintro g ⟨C', hC', rfl⟩
      rw [Cob3Half.homMk_comp]
      refine Submodule.subset_span ⟨C.comp C', ?_, rfl⟩
      have h1 : (C.comp C').deg = (C.comp C').degree := (Cobordism.degree_eq_sub _).symm
      have h2 : C.deg = C.degree := (Cobordism.degree_eq_sub _).symm
      have h3 : C'.deg = C'.degree := (Cobordism.degree_eq_sub _).symm
      rw [h1, Cobordism.degree_comp, ← h2, ← h3, hC, hC']
    · rw [Limits.comp_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      rw [Preadditive.comp_add]
      exact add_mem hx hy
    · intro r x _ hx
      rw [Linear.comp_smul]
      exact Submodule.smul_mem _ r hx
  · rw [Limits.zero_comp]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [Preadditive.add_comp]
    exact add_mem hx hy
  · intro r x _ hx
    rw [Linear.smul_comp]
    exact Submodule.smul_mem _ r hx

/-- The smoothings with `k` boundary points together with a formal degree shift: the pair
`(S, m)` stands for `S{m}`, the smoothing `S` with the integer `m`. -/
def RestrictedSmoothing (k : ℕ) : Type 1 :=
  Smoothing k × ℤ

namespace RestrictedSmoothing

/-- The shifted smoothing `S{m}`. -/
def mk (S : Smoothing k) (m : ℤ) : RestrictedSmoothing k :=
  (S, m)

/-- The smoothing `S` of the shifted smoothing `S{m}`. -/
def smoothing (X : RestrictedSmoothing k) : Smoothing k :=
  X.1

/-- The shift `m` of the shifted smoothing `S{m}`. -/
def shift (X : RestrictedSmoothing k) : ℤ :=
  X.2

/-- The morphisms from `S₁{m₁}` to `S₂{m₂}`: the `ℤ[1/2]`-linear combinations of cobordisms from
`S₁` to `S₂` of degree `m₁ - m₂`, modulo the local relations `S`, `T`, `4Tu` and the cobordisms
with a component of genus greater than `1`; they are composed as in `Cob3Half k`. -/
noncomputable instance category : Category.{0} (RestrictedSmoothing k) where
  Hom X Y := Cob3Half.homogeneous X.smoothing Y.smoothing (X.shift - Y.shift)
  id X := ⟨𝟙 _, by
    rw [sub_self]
    exact Cob3Half.id_mem_homogeneous _⟩
  comp f g := ⟨f.1 ≫ g.1, by
    have h := Cob3Half.comp_mem_homogeneous f.2 g.2
    convert h using 2
    ring⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc _ _ _)

/-- Morphisms between two shifted smoothings are added as morphisms of `Cob3Half k`. -/
noncomputable instance preadditive : Preadditive (RestrictedSmoothing k) where
  homGroup _ _ := Submodule.addCommGroup _
  add_comp _ _ _ f f' g := Subtype.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)

end RestrictedSmoothing

/-- The restricted category `Cob³₀/l(k)` of cobordisms of degree `0`, for a set `B_k` of `k`
points on the boundary circle.  Its objects are the pairs `S{m}` of a smoothing `S` with
boundary `B_k` and an integer `m`, the formal degree shift.  A morphism from `S₁{m₁}` to
`S₂{m₂}` is a `ℤ[1/2]`-linear combination of cobordisms from `S₁` to `S₂` of degree `m₁ - m₂`,
taken modulo the local relations `S`, `T` and `4Tu` and modulo the relation that a cobordism
with a component of genus greater than `1` is zero; morphisms are composed as the combinations
of cobordisms are, by placing cobordisms atop each other.

Convention: the cobordisms are the un-embedded ones of Section 11.3, known by components and genera; a morphism from `S₁{m₁}` to `S₂{m₂}` is made of cobordisms with source `S₁`, drawn at the bottom where the page draws it on top; `B_k` is recorded by `k`; genus above `1` is asked of a component, closed or not.

See more: bar-natan-tangles-cobordisms p.47
See more: bar-natan-tangles-cobordisms p.48
See more: bar-natan-tangles-cobordisms p.47
See more: bar-natan-tangles-cobordisms p.48 -/
noncomputable def Cob3Zero (k : ℕ) : Cat.{0, 1} :=
  Cat.of (RestrictedSmoothing k)

/-- The morphisms of `Cob³₀/l(k)` between two objects are added as combinations of
cobordisms. -/
noncomputable instance Cob3Zero.instPreadditive (k : ℕ) : Preadditive (Cob3Zero k) :=
  RestrictedSmoothing.preadditive

/-- The functor from `Cob³₀/l(k)` that forgets the degree shifts: it sends the object `S{m}` to
the smoothing `S`, an object of `Cob3Half k`, and a morphism to its combination of
cobordisms. -/
noncomputable def Cob3Zero.forget (k : ℕ) : Cob3Zero k ⥤ Cob3Half k where
  obj X := Cob3Half.of X.smoothing
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The subgroup that the trace relation generates in the direct sum of the groups of
endomorphisms of all the objects of `Cob³₀/l(k)`: it is generated by the differences of `F ≫ G`,
an endomorphism of `O₁`, and `G ≫ F`, an endomorphism of `O₂`, for all the morphisms
`F : O₁ ⟶ O₂` and `G : O₂ ⟶ O₁` of `Cob³₀/l(k)`. -/
noncomputable def traceRelation (k : ℕ) :
    AddSubgroup (DirectSum (Cob3Zero k) fun O => (O ⟶ O)) :=
  letI := Classical.decEq (Cob3Zero k)
  AddSubgroup.closure {z | ∃ (O₁ O₂ : Cob3Zero k) (F : O₁ ⟶ O₂) (G : O₂ ⟶ O₁),
    z = DirectSum.of (fun O : Cob3Zero k => (O ⟶ O)) O₁ (F ≫ G) -
      DirectSum.of (fun O : Cob3Zero k => (O ⟶ O)) O₂ (G ≫ F)}

/-- The trace group `Ξ_k` of the restricted category `Cob³₀/l(k)`: the direct sum, over all the
objects `O` of `Cob³₀/l(k)`, of the groups of endomorphisms of `O`, taken modulo the trace
relation `F ≫ G = G ≫ F` for every pair of morphisms `F : O₁ ⟶ O₂` and `G : O₂ ⟶ O₁` of
`Cob³₀/l(k)`.

Convention: the planar algebra structure that the family of these groups inherits from the cobordisms is not part of this declaration, which is the group `Ξ_k` for one `k`.

See more: bar-natan-tangles-cobordisms p.47
See more: bar-natan-tangles-cobordisms p.48
See more: bar-natan-tangles-cobordisms p.48
See more: bar-natan-tangles-cobordisms p.46 -/
def traceGroup (k : ℕ) : Type 1 :=
  (DirectSum (Cob3Zero k) fun O => (O ⟶ O)) ⧸ traceRelation k

noncomputable instance traceGroup.instAddCommGroup (k : ℕ) : AddCommGroup (traceGroup k) :=
  inferInstanceAs (AddCommGroup ((DirectSum (Cob3Zero k) fun O => (O ⟶ O)) ⧸ traceRelation k))

/-- An endomorphism of an object of `Cob³₀/l(k)`, viewed as an element of the trace group
`Ξ_k`. -/
noncomputable def traceGroup.of (O : Cob3Zero k) : (O ⟶ O) →+ traceGroup k :=
  letI := Classical.decEq (Cob3Zero k)
  (QuotientAddGroup.mk' (traceRelation k)).comp
    (DirectSum.of (fun O : Cob3Zero k => (O ⟶ O)) O)

end BarNatan
