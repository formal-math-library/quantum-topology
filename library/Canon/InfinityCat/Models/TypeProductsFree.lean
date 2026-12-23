import Canon.InfinityCat.Models.TypeFamiliesCoCartesian
import Canon.Lemmas.InfinityCat.TypeFamiliesFibre
import Canon.InfinityCat.Models.TypeProductsTotal
import Canon.Lemmas.InfinityCat.FinsuppPartial

/-!
# The commutative algebra of a commutative monoid, in sets with the cartesian product

A commutative monoid `A` is a commutative algebra in the symmetric monoidal category of sets
with the cartesian product.  As a symmetric monoidal functor from sets with disjoint union it
sends a set `S` to the set of finitely supported functions from `S` to `A`, the `S`-fold power
of `A`, and a map of sets to the pushforward, which adds the values along the fibres: the fold
map from `S ⊔ S` to `S` is sent to the addition of `A`.

## Main definitions and results

* `InfinityCat.TypeProd.free A`: the functor from the finite families of types with the
  morphisms of the disjoint union to those with the morphisms of the cartesian product.
* `InfinityCat.TypeProd.freeMap_fam_map`: on a family of maps it is the family of the
  pushforwards.
* `InfinityCat.TypeProd.isSymMonFunctor_nerveMap_free`: its nerve is a symmetric monoidal
  functor from sets with disjoint union to sets with the cartesian product.
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace TypeProd

variable (A : Type) [AddCommMonoid A]

/-- The family of the sets of finitely supported functions to `A` on the members of a family
of types. -/
abbrev freeObj (X : TypeFam) : TypeProd :=
  ⟨X.card, fun i => X.mem i →₀ A⟩

/-- The map between the products of the families of finitely supported functions given by a
morphism of families of types for the disjoint union: a family of functions is a finitely
supported function on the disjoint union, and this is pushed forward along the partial map of
the morphism. -/
noncomputable def freeMap {X Y : TypeFam} (f : X ⟶ Y) (x : ∀ i, X.mem i →₀ A) :
    ∀ j, Y.mem j →₀ A :=
  Finsupp.sigmaFinsuppEquivPiFinsupp
    (Finsupp.mapPartial f.1.2 (Finsupp.sigmaFinsuppEquivPiFinsupp.symm x))

variable {A}

/-- The value of the finitely supported function on the disjoint union given by a family of
finitely supported functions. -/
theorem sigmaFinsuppEquivPiFinsupp_symm_apply {X : TypeFam} (x : ∀ i, X.mem i →₀ A)
    (i : Fin X.card) (a : X.mem i) :
    (Finsupp.sigmaFinsuppEquivPiFinsupp.symm x : X.total →₀ A) ⟨i, a⟩ = x i a := by
  have h := Finsupp.sigmaFinsuppEquivPiFinsupp_apply
    (Finsupp.sigmaFinsuppEquivPiFinsupp.symm x : X.total →₀ A) i a
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- The values of the map between the products of the families of finitely supported
functions. -/
theorem freeMap_apply {X Y : TypeFam} (f : X ⟶ Y) (x : ∀ i, X.mem i →₀ A)
    (j : Fin Y.card) (y : Y.mem j) :
    freeMap A f x j y =
      Finsupp.mapPartial f.1.2 (Finsupp.sigmaFinsuppEquivPiFinsupp.symm x) ⟨j, y⟩ :=
  Finsupp.sigmaFinsuppEquivPiFinsupp_apply _ _ _

/-- The component of index `j` of the map between the products of the families of finitely
supported functions depends only on the coordinates of index `i` sent to `j`. -/
theorem isLocal_freeMap {X Y : TypeFam} (f : X ⟶ Y) : IsLocal f.1.1 (freeMap A f) := by
  intro j x x' h
  refine Finsupp.ext fun y => ?_
  rw [freeMap_apply, freeMap_apply]
  refine Finsupp.mapPartial_apply_congr _ _ _ _ ?_
  rintro ⟨i, a⟩ ha
  have hi : f.1.1 i = some j := by
    rw [← f.2 ⟨i, a⟩, ha]
    rfl
  rw [sigmaFinsuppEquivPiFinsupp_symm_apply, sigmaFinsuppEquivPiFinsupp_symm_apply, h i hi]

/-- The map given by the identity morphism is the identity. -/
theorem freeMap_id (X : TypeFam) : freeMap A (𝟙 X) = fun x => x := by
  funext x
  change Finsupp.sigmaFinsuppEquivPiFinsupp (Finsupp.mapPartial some
    (Finsupp.sigmaFinsuppEquivPiFinsupp.symm x)) = x
  rw [Finsupp.mapPartial_some, Equiv.apply_symm_apply]

/-- The map given by a composite is the composite of the maps. -/
theorem freeMap_comp {X Y Z : TypeFam} (f : X ⟶ Y) (g : Y ⟶ Z) :
    freeMap A (f ≫ g) = fun x => freeMap A g (freeMap A f x) := by
  funext x
  change Finsupp.sigmaFinsuppEquivPiFinsupp (Finsupp.mapPartial
      (fun a => (f.1.2 a).bind g.1.2) (Finsupp.sigmaFinsuppEquivPiFinsupp.symm x)) =
    Finsupp.sigmaFinsuppEquivPiFinsupp (Finsupp.mapPartial g.1.2
      (Finsupp.sigmaFinsuppEquivPiFinsupp.symm (Finsupp.sigmaFinsuppEquivPiFinsupp
        (Finsupp.mapPartial f.1.2 (Finsupp.sigmaFinsuppEquivPiFinsupp.symm x)))))
  rw [Equiv.symm_apply_apply, Finsupp.mapPartial_bind]

/-- The pushforward of a finitely supported function on a disjoint union along a family of
maps, read on the member of index `j`, is the pushforward of its restriction to that member. -/
theorem mapDomain_sigma_apply {n : ℕ} {X Y : Fin n → Type} (φ : ∀ i, X i → Y i)
    (z : (Σ i, X i) →₀ A) (j : Fin n) (y : Y j) :
    Finsupp.mapDomain (fun p : Σ i, X i => (⟨p.1, φ p.1 p.2⟩ : Σ i, Y i)) z ⟨j, y⟩ =
      Finsupp.mapDomain (φ j) (Finsupp.sigmaFinsuppEquivPiFinsupp z j) y := by
  classical
  induction z using Finsupp.induction_linear with
  | zero =>
    have h0 : Finsupp.sigmaFinsuppEquivPiFinsupp (0 : (Σ i, X i) →₀ A) j = 0 :=
      Finsupp.ext fun a => Finsupp.sigmaFinsuppEquivPiFinsupp_apply _ _ _
    rw [Finsupp.mapDomain_zero, h0, Finsupp.mapDomain_zero]
    rfl
  | add z z' hz hz' =>
    have h0 : Finsupp.sigmaFinsuppEquivPiFinsupp (z + z') j =
        Finsupp.sigmaFinsuppEquivPiFinsupp z j + Finsupp.sigmaFinsuppEquivPiFinsupp z' j :=
      Finsupp.ext fun a => Finsupp.sigmaFinsuppEquivPiFinsupp_apply _ _ _
    rw [Finsupp.mapDomain_add, Finsupp.add_apply, hz, hz', h0, Finsupp.mapDomain_add,
      Finsupp.add_apply]
  | single p m =>
    obtain ⟨i, a⟩ := p
    rw [Finsupp.mapDomain_single]
    by_cases hij : i = j
    · subst hij
      have h0 : Finsupp.sigmaFinsuppEquivPiFinsupp (Finsupp.single (⟨i, a⟩ : Σ i, X i) m) i =
          Finsupp.single a m := by
        refine Finsupp.ext fun a' => ?_
        rw [Finsupp.sigmaFinsuppEquivPiFinsupp_apply, Finsupp.single_apply,
          Finsupp.single_apply]
        by_cases ha : a = a'
        · rw [if_pos ha, if_pos (by rw [ha])]
        · rw [if_neg ha, if_neg fun h => ha (eq_of_heq (Sigma.mk.inj h).2)]
      rw [h0, Finsupp.mapDomain_single, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hy : φ i a = y
      · rw [if_pos hy, if_pos (by rw [hy])]
      · rw [if_neg hy, if_neg fun h => hy (eq_of_heq (Sigma.mk.inj h).2)]
    · have h0 : Finsupp.sigmaFinsuppEquivPiFinsupp (Finsupp.single (⟨i, a⟩ : Σ i, X i) m) j =
          0 := by
        refine Finsupp.ext fun a' => ?_
        rw [Finsupp.sigmaFinsuppEquivPiFinsupp_apply, Finsupp.single_apply,
          if_neg fun h => hij (Sigma.mk.inj h).1]
        rfl
      rw [h0, Finsupp.mapDomain_zero, Finsupp.single_apply,
        if_neg fun h => hij (Sigma.mk.inj h).1]
      rfl

/-- On a family of maps, the map between the products of the families of finitely supported
functions is the family of the pushforwards. -/
theorem freeMap_fam_map {n : ℕ} {X Y : Fin n → Type} (φ : X ⟶ Y) (x : ∀ i, X i →₀ A)
    (j : Fin n) :
    freeMap A ((TypeFam.fam n).map φ) x j = Finsupp.mapDomain (φ j) (x j) := by
  obtain ⟨z, rfl⟩ := Finsupp.sigmaFinsuppEquivPiFinsupp.surjective x
  refine Finsupp.ext fun (y : Y j) => ?_
  have e : (Finsupp.sigmaFinsuppEquivPiFinsupp.symm (Finsupp.sigmaFinsuppEquivPiFinsupp z) :
      (Σ i, X i) →₀ A) = z := Equiv.symm_apply_apply _ z
  refine (freeMap_apply ((TypeFam.fam n).map φ) _ j y).trans ?_
  refine (congrArg (fun w : (Σ i, X i) →₀ A => Finsupp.mapPartial
    (fun p : Σ i, X i => some (⟨p.1, φ p.1 p.2⟩ : Σ i, Y i)) w ⟨j, y⟩) e).trans ?_
  exact (DFunLike.congr_fun (Finsupp.mapPartial_some_comp
    (fun p : Σ i, X i => (⟨p.1, φ p.1 p.2⟩ : Σ i, Y i)) z) ⟨j, y⟩).trans
      (mapDomain_sigma_apply (fun i => φ i) z j y)

variable (A)

/-- The commutative algebra of a commutative monoid `A` in sets with the cartesian product, as
a functor from the finite families of types with the morphisms of the disjoint union: a family
`(X_i)` is sent to the family of the sets of finitely supported functions from `X_i` to `A`,
and a morphism to the pushforward along its partial map, which adds the values along the
fibres. -/
noncomputable def free : TypeFam ⥤ TypeProd where
  obj := freeObj A
  map f := ofTotal f.1.1 (freeMap A f)
  map_id X := by
    change ofTotal some (freeMap A (𝟙 X)) = 𝟙 (freeObj A X)
    rw [freeMap_id]
    exact ofTotal_id
  map_comp f g := by
    change ofTotal (fun i => (f.1.1 i).bind g.1.1) (freeMap A (f ≫ g)) =
      ofTotal f.1.1 (freeMap A f) ≫ ofTotal g.1.1 (freeMap A g)
    rw [freeMap_comp]
    exact (ofTotal_comp (isLocal_freeMap f) (isLocal_freeMap g)).symm

/-- The functor of a commutative monoid lies over pointed finite sets. -/
theorem free_comp_index : free A ⋙ index = TypeFam.index :=
  rfl

/-- The nerve of the functor of a commutative monoid lies over the nerve of pointed finite
sets. -/
theorem nerveMap_free_comp_proj : nerveMap (free A) ≫ proj = TypeFam.proj :=
  rfl

/-- The functor of a commutative monoid sends the one-member family of a set `S` to the
one-member family of the finitely supported functions on `S`, and a map of sets to the
pushforward. -/
theorem free_map_single_map {S T : Type} (g : S ⟶ T) :
    (free A).map (TypeFam.single.map g) =
      single.map (↾(Finsupp.mapDomain (M := A) g) : (S →₀ A) ⟶ (T →₀ A)) := by
  refine hom_ext rfl fun (j : Fin 1) (x : ∀ i : Fin 1, some i = some j → (S →₀ A)) => ?_
  exact (freeMap_fam_map (n := 1) (X := fun _ => S) (Y := fun _ => T) (fun _ => g) _ j).trans
    (congrArg (Finsupp.mapDomain g)
      (extend_of_eq (X := fun _ : Fin 1 => S →₀ A) (α := some) x rfl))

/-- The nerve of the functor of a commutative monoid `A` is a symmetric monoidal functor from
sets with disjoint union to sets with the cartesian product: it sends a disjoint union to the
product of the sets of finitely supported functions. -/
theorem isSymMonFunctor_nerveMap_free :
    IsSymMonFunctor TypeFam.proj proj (nerveMap (free A)) := by
  refine ⟨nerveMap_free_comp_proj A, fun e he => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hb := TypeFam.existsUnique_of_isCoCartesianEdge f he
  rw [nerveMap_app_mk₁]
  refine isCoCartesianEdge_ofTotal (isLocal_freeMap f) (fun j y => ?_)
    fun j x x' hxx i hij => ?_
  · choose r hr _ using hb
    have hw : ∀ w : ∀ j, Y.mem j →₀ A, ∃ x, freeMap A f x = w := by
      intro w
      refine ⟨Finsupp.sigmaFinsuppEquivPiFinsupp
        (Finsupp.mapDomain r (Finsupp.sigmaFinsuppEquivPiFinsupp.symm w)), ?_⟩
      change Finsupp.sigmaFinsuppEquivPiFinsupp (Finsupp.mapPartial f.1.2
        (Finsupp.sigmaFinsuppEquivPiFinsupp.symm (Finsupp.sigmaFinsuppEquivPiFinsupp
          (Finsupp.mapDomain r (Finsupp.sigmaFinsuppEquivPiFinsupp.symm w))))) = w
      rw [Equiv.symm_apply_apply, ← Finsupp.mapPartial_some_comp, ← Finsupp.mapPartial_bind]
      have h1 : (fun a => (some (r a)).bind f.1.2) = some := funext hr
      rw [h1, Finsupp.mapPartial_some]
      exact Equiv.apply_symm_apply _ _
    obtain ⟨x, hx⟩ := hw (Pi.single j y)
    exact ⟨x, (congrFun hx j).trans (Pi.single_eq_same (M := fun j => Y.mem j →₀ A) j y)⟩
  · refine Finsupp.ext fun a => ?_
    obtain ⟨t, ht, htj⟩ : ∃ t, f.1.2 ⟨i, a⟩ = some t ∧ t.1 = j := by
      have h1 := f.2 ⟨i, a⟩
      rw [hij] at h1
      exact Option.map_eq_some_iff.1 h1
    obtain ⟨j', y⟩ := t
    obtain rfl : j' = j := htj
    have hu : ∀ a', f.1.2 a' = some ⟨j', y⟩ → a' = ⟨i, a⟩ := fun a' ha' =>
      (hb ⟨j', y⟩).unique ha' ht
    have key : ∀ x'' : ∀ i, X.mem i →₀ A, x'' i a = freeMap A f x'' j' y := fun x'' =>
      (sigmaFinsuppEquivPiFinsupp_symm_apply x'' i a).symm.trans
        ((Finsupp.mapPartial_apply_of_unique _ ht hu _).symm.trans
          (freeMap_apply f x'' j' y).symm)
    rw [key x, key x']
    exact congrArg (fun v : Y.mem j' →₀ A => v y) hxx

end TypeProd

end InfinityCat
