/-
First properties of the commutator subgroup and the derived series of an affine group scheme.
-/
import Canon.AlgebraicGeometry.Group.Affine.DerivedSeries
import Canon.Lemmas.AlgebraicGroup.ClosedSubgroup
import Canon.Lemmas.AlgebraicGroup.Trivial
import Mathlib.GroupTheory.Solvable

/-!
# The commutator subgroup and the derived series: first properties

* `AlgebraicGeometry.AffineGroupScheme.IsCommutatorSubgroup.normal`, `.commutator_le`,
  `.range_eq`: the commutator subgroup is normal, its points contain the commutator subgroup of
  the group of points, and its points are determined by the group.
* `AlgebraicGeometry.AffineGroupScheme.isCommutatorSubgroup_unitHom`: the commutator subgroup
  of a commutative group is trivial.
* `AlgebraicGeometry.AffineGroupScheme.IsDerivedSeries.derivedSeries_le_range`,
  `AlgebraicGeometry.AffineGroupScheme.IsSolvable.isSolvable_points`: the points of the `n`-th
  term of the derived series contain the `n`-th derived subgroup of the group of points, so the
  groups of points of a solvable group are solvable.
* `AlgebraicGeometry.AffineGroupScheme.IsSolvable.isSmooth`: a solvable group is smooth.
* `AlgebraicGeometry.AffineGroupScheme.IsCommutatorSubgroup.comp_iso`,
  `AlgebraicGeometry.AffineGroupScheme.IsDerivedSeries.isClosedEmbedding`,
  `AlgebraicGeometry.AffineGroupScheme.IsDerivedSeries.range_eq`: isomorphisms preserve the
  commutator subgroup, the terms of a derived series are closed subgroups, and the derived
  series is unique.
* `AlgebraicGeometry.AffineGroupScheme.isSolvable_of_comm`: a smooth commutative group is
  solvable, with derived series `G ▷ 1 ▷ 1 ▷ ⋯`.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.AffineGroupScheme

open TrivialGroupScheme

variable {K : Type u} [Field K]

section Factor

variable {A B G : CommAlgCat.{u} K ⥤ GrpCat.{u}}

/-- Two morphisms of group functors that agree after a morphism that is injective on points are
equal. -/
theorem eq_of_comp_eq_of_injective {f g : A ⟶ B} (b : B ⟶ G)
    (hb : ∀ R, Function.Injective (b.app R).hom) (h : f ≫ b = g ≫ b) : f = g := by
  ext R x
  exact hb R (congrArg (fun t => (t.app R).hom x) h)

/-- A morphism `a : A → G` of group functors whose points lie in the image of a morphism
`b : B → G` that is injective on points factors through `b`. -/
theorem exists_comp_eq_of_range_le (a : A ⟶ G) (b : B ⟶ G)
    (hb : ∀ R, Function.Injective (b.app R).hom)
    (h : ∀ R, (a.app R).hom.range ≤ (b.app R).hom.range) : ∃ φ : A ⟶ B, φ ≫ b = a := by
  have hx : ∀ (R : CommAlgCat.{u} K) (x : A.obj R), ∃ y : B.obj R,
      (b.app R).hom y = (a.app R).hom x := fun R x => h R ⟨x, rfl⟩
  choose c hc using hx
  refine ⟨{ app := fun R => GrpCat.ofHom
              { toFun := c R
                map_one' := hb R ((hc R 1).trans ((map_one _).trans (map_one _).symm))
                map_mul' := fun x y => hb R (by
                  rw [hc, map_mul, map_mul, hc, hc]) }
            naturality := fun R S f => ?_ }, ?_⟩
  · ext x
    apply hb S
    change (b.app S).hom (c S ((A.map f).hom x)) = (b.app S).hom ((B.map f).hom (c R x))
    rw [hc]
    have h1 := congrArg (fun t => t.hom x) (a.naturality f)
    have h2 := congrArg (fun t => t.hom (c R x)) (b.naturality f)
    simp only [GrpCat.hom_comp, MonoidHom.comp_apply] at h1 h2
    rw [h1, h2, hc]
  · ext R x
    exact hc R x

/-- Two group functors with morphisms to `G` that are injective on points and have the same
images on points are isomorphic over `G`. -/
theorem exists_iso_of_range_eq (a : A ⟶ G) (b : B ⟶ G)
    (ha : ∀ R, Function.Injective (a.app R).hom) (hb : ∀ R, Function.Injective (b.app R).hom)
    (h : ∀ R, (a.app R).hom.range = (b.app R).hom.range) : ∃ e : A ≅ B, e.hom ≫ b = a := by
  obtain ⟨φ, hφ⟩ := exists_comp_eq_of_range_le a b hb fun R => (h R).le
  obtain ⟨ψ, hψ⟩ := exists_comp_eq_of_range_le b a ha fun R => (h R).ge
  refine ⟨⟨φ, ψ, eq_of_comp_eq_of_injective a ha ?_, eq_of_comp_eq_of_injective b hb ?_⟩, hφ⟩
  · rw [Category.assoc, hψ, hφ, Category.id_comp]
  · rw [Category.assoc, hφ, hψ, Category.id_comp]

end Factor

section CommutatorSubgroup

variable {D D' H : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(D ⋙ forget GrpCat).IsCorepresentable]
  [(D' ⋙ forget GrpCat).IsCorepresentable] [(H ⋙ forget GrpCat).IsCorepresentable]

/-- The points of the commutator subgroup form a normal subgroup of the group of points: a
conjugate `g x g⁻¹` is the commutator of `g` and `x`, times `x`. -/
theorem IsCommutatorSubgroup.normal {ι : D ⟶ H} (h : IsCommutatorSubgroup ι)
    (R : CommAlgCat.{u} K) : (ι.app R).hom.range.Normal := by
  refine ⟨fun x hx g => ?_⟩
  have e : g * x * g⁻¹ = g * x * g⁻¹ * x⁻¹ * x := by group
  rw [e]
  exact mul_mem (h.2.1 R g x) hx

/-- The points of the commutator subgroup `[H, H]` over `R` contain the commutator subgroup of
the abstract group `H(R)`. -/
theorem IsCommutatorSubgroup.commutator_le {ι : D ⟶ H} (h : IsCommutatorSubgroup ι)
    (R : CommAlgCat.{u} K) : commutator (H.obj R) ≤ (ι.app R).hom.range := by
  rw [commutator_eq_closure]
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨g, k, rfl⟩
  exact h.2.1 R g k

/-- Two commutator subgroups of `H` have the same points. -/
theorem IsCommutatorSubgroup.range_eq {ι : D ⟶ H} {ι' : D' ⟶ H} (h : IsCommutatorSubgroup ι)
    (h' : IsCommutatorSubgroup ι') (R : CommAlgCat.{u} K) :
    (ι.app R).hom.range = (ι'.app R).hom.range :=
  le_antisymm (h.2.2 D' ι' h'.1 h'.2.1 R) (h'.2.2 D ι h.1 h.2.1 R)

/-- The commutator subgroup of a commutative affine group scheme is the trivial subgroup. -/
theorem isCommutatorSubgroup_unitHom
    (hc : ∀ (R : CommAlgCat.{u} K) (g h : H.obj R), g * h = h * g) :
    IsCommutatorSubgroup (unitHom K H) := by
  refine ⟨isClosedEmbedding_unitHom K H, fun R g h => ⟨1, ?_⟩, fun D' _ ι' _ _ R => ?_⟩
  · rw [hc R g h, mul_inv_cancel_right, mul_inv_cancel]
    rfl
  · rw [show ((unitHom K H).app R).hom.range = ⊥ from MonoidHom.range_one]
    exact bot_le

/-- An affine group scheme all of whose groups of points are trivial is its own commutator
subgroup. -/
theorem isCommutatorSubgroup_id (hs : ∀ R : CommAlgCat.{u} K, Subsingleton (H.obj R)) :
    IsCommutatorSubgroup (𝟙 H) := by
  refine ⟨isClosedEmbedding_id H, fun R g h => ⟨1, ?_⟩, fun D' _ ι' _ _ R => ?_⟩
  · have := hs R
    exact Subsingleton.elim _ _
  · have := hs R
    rw [Subgroup.eq_bot_of_subsingleton ((𝟙 H : H ⟶ H).app R).hom.range]
    exact bot_le

end CommutatorSubgroup

section Transport

variable {D H H' : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(D ⋙ forget GrpCat).IsCorepresentable]
  [(H ⋙ forget GrpCat).IsCorepresentable] [(H' ⋙ forget GrpCat).IsCorepresentable]

/-- An isomorphism of affine group schemes carries the commutator subgroup to the commutator
subgroup. -/
theorem IsCommutatorSubgroup.comp_iso {ι : D ⟶ H} (h : IsCommutatorSubgroup ι) (e : H ≅ H') :
    IsCommutatorSubgroup (ι ≫ e.hom) := by
  have hhi : ∀ (R : CommAlgCat.{u} K) (x : H.obj R),
      (e.inv.app R).hom ((e.hom.app R).hom x) = x := fun R x =>
    congrArg (fun t => (t.app R).hom x) e.hom_inv_id
  have hih : ∀ (R : CommAlgCat.{u} K) (x : H'.obj R),
      (e.hom.app R).hom ((e.inv.app R).hom x) = x := fun R x =>
    congrArg (fun t => (t.app R).hom x) e.inv_hom_id
  refine ⟨h.1.comp (isClosedEmbedding_of_isIso e.hom), fun R g k => ?_, fun D' _ ι' hι' hc R => ?_⟩
  · obtain ⟨d, hd⟩ := h.2.1 R ((e.inv.app R).hom g) ((e.inv.app R).hom k)
    refine ⟨d, ?_⟩
    change (e.hom.app R).hom ((ι.app R).hom d) = _
    rw [hd, map_mul, map_mul, map_mul, map_inv, map_inv, hih, hih]
  · have hle := h.2.2 D' (ι' ≫ e.inv) (hι'.comp (isClosedEmbedding_of_isIso e.inv))
      (fun S g k => by
        obtain ⟨d, hd⟩ := hc S ((e.hom.app S).hom g) ((e.hom.app S).hom k)
        refine ⟨d, ?_⟩
        change (e.inv.app S).hom ((ι'.app S).hom d) = _
        rw [hd, map_mul, map_mul, map_mul, map_inv, map_inv, hhi, hhi]) R
    rintro _ ⟨d, rfl⟩
    obtain ⟨d', hd'⟩ := hle ⟨d, rfl⟩
    refine ⟨d', ?_⟩
    change _ = (e.hom.app R).hom ((ι.app R).hom d)
    rw [← hd']
    exact (hih R _).symm

end Transport

section DerivedSeries

variable {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]
  {H : ℕ → CommAlgCat.{u} K ⥤ GrpCat.{u}} [∀ n, (H n ⋙ forget GrpCat).IsCorepresentable]
  {i : ∀ n, H n ⟶ G}

/-- The points over `R` of the `n`-th term of the derived series of `G` contain the `n`-th
derived subgroup of the abstract group `G(R)`. -/
theorem IsDerivedSeries.derivedSeries_le_range (h : IsDerivedSeries i) (n : ℕ)
    (R : CommAlgCat.{u} K) : derivedSeries (G.obj R) n ≤ ((i n).app R).hom.range := by
  induction n with
  | zero =>
    have := h.2.1
    intro x _
    refine ⟨(inv ((i 0).app R)).hom x, ?_⟩
    rw [← GrpCat.comp_apply, IsIso.inv_hom_id, GrpCat.id_apply]
  | succ n ih =>
    obtain ⟨j, hj, hji⟩ := h.2.2 n
    rw [derivedSeries_succ]
    refine (Subgroup.commutator_mono ih ih).trans ?_
    rw [← hji, NatTrans.comp_app, GrpCat.hom_comp, MonoidHom.range_comp,
      MonoidHom.range_eq_map ((i n).app R).hom, ← Subgroup.map_commutator]
    exact Subgroup.map_mono (hj.commutator_le R)

/-- The group of points of a solvable affine group scheme over any algebra is a solvable
abstract group. -/
theorem IsSolvable.isSolvable_points (h : IsSolvable G) (R : CommAlgCat.{u} K) :
    Group.IsSolvable (G.obj R) := by
  obtain ⟨-, H, _, i, hi, n, hn⟩ := h
  exact ⟨n, le_bot_iff.mp ((hi.derivedSeries_le_range n R).trans (hn R).le)⟩

/-- A solvable affine group scheme is smooth. -/
theorem IsSolvable.isSmooth (h : IsSolvable G) : IsSmooth G :=
  h.1

end DerivedSeries

section Unique

variable {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]
  {H H' : ℕ → CommAlgCat.{u} K ⥤ GrpCat.{u}} [∀ n, (H n ⋙ forget GrpCat).IsCorepresentable]
  [∀ n, (H' n ⋙ forget GrpCat).IsCorepresentable] {i : ∀ n, H n ⟶ G} {i' : ∀ n, H' n ⟶ G}

/-- The terms of a derived series are closed subgroups of the group. -/
theorem IsDerivedSeries.isClosedEmbedding (h : IsDerivedSeries i) (n : ℕ) :
    IsClosedEmbedding (i n) := by
  induction n with
  | zero =>
    have := h.2.1
    exact isClosedEmbedding_of_isIso (i 0)
  | succ n ih =>
    obtain ⟨j, hj, hji⟩ := h.2.2 n
    exact hji ▸ hj.1.comp ih

/-- The derived series of a group is unique: the terms of two derived series have the same
points in the group. -/
theorem IsDerivedSeries.range_eq (h : IsDerivedSeries i) (h' : IsDerivedSeries i') (n : ℕ) :
    ∀ R : CommAlgCat.{u} K, ((i n).app R).hom.range = ((i' n).app R).hom.range := by
  induction n with
  | zero =>
    intro R
    have := h.2.1
    have := h'.2.1
    rw [MonoidHom.range_eq_top.mpr (ConcreteCategory.bijective_of_isIso ((i 0).app R)).2,
      MonoidHom.range_eq_top.mpr (ConcreteCategory.bijective_of_isIso ((i' 0).app R)).2]
  | succ n ih =>
    intro R
    obtain ⟨j, hj, hji⟩ := h.2.2 n
    obtain ⟨j', hj', hji'⟩ := h'.2.2 n
    obtain ⟨e, he⟩ := exists_iso_of_range_eq (i n) (i' n) (h.isClosedEmbedding n).injective_app
      (h'.isClosedEmbedding n).injective_app ih
    have hr := (hj.comp_iso e).range_eq hj' R
    rw [← hji, ← hji', ← he, ← Category.assoc, NatTrans.comp_app, GrpCat.hom_comp,
      MonoidHom.range_comp, hr, NatTrans.comp_app j', GrpCat.hom_comp, MonoidHom.range_comp]

end Unique

section Commutative

variable {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]

/-- The derived series of a smooth commutative affine group scheme `G` is `G ▷ 1 ▷ 1 ▷ ⋯`. -/
theorem isDerivedSeries_unitSeriesHom (hs : IsSmooth G)
    (hc : ∀ (R : CommAlgCat.{u} K) (g h : G.obj R), g * h = h * g) :
    IsDerivedSeries (unitSeriesHom K G) :=
  ⟨hs, inferInstanceAs (IsIso (𝟙 G)), fun
    | 0 => ⟨unitHom K G, isCommutatorSubgroup_unitHom hc, Category.comp_id _⟩
    | _ + 1 => ⟨𝟙 _, isCommutatorSubgroup_id fun _ => inferInstanceAs (Subsingleton PUnit),
        Category.id_comp _⟩⟩

/-- A smooth commutative affine group scheme is solvable: the second term of its derived
series is trivial. -/
theorem isSolvable_of_comm (hs : IsSmooth G)
    (hc : ∀ (R : CommAlgCat.{u} K) (g h : G.obj R), g * h = h * g) : IsSolvable G :=
  ⟨hs, unitSeries K G, inferInstance, unitSeriesHom K G, isDerivedSeries_unitSeriesHom hs hc, 1,
    fun _ => MonoidHom.range_one⟩

end Commutative

end AlgebraicGeometry.AffineGroupScheme
