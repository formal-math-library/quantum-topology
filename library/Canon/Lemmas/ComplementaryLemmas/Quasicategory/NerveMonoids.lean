import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveProducts
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Nerve
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommMon_

/-!
# Commutative monoid objects of a category, in its nerve

A commutative monoid object `G` of a category with finite products has powers `⟨n⟩ ↦ Gⁿ`, along
which a map of finite based sets multiplies the factors in each of its fibres.  They are a
commutative monoid object of the nerve of the category.

## Main definitions and results

* `ComplementaryLemmas.NerveMonoids.powers`: the functor of powers.
* `ComplementaryLemmas.NerveMonoids.isSegalCommMonoid_powers`: it is a commutative monoid object.
-/

universe v u

open CategoryTheory Limits SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas.NerveMonoids

variable {C : Type u} [Category.{v} C]

section Functor

variable (C) in
/-- A category is the homotopy category of its nerve. -/
abbrev ofNerve : hoFunctor.obj (nerve C) ⥤ C :=
  indexFunctor (𝟙 (nerve C))

instance : (ofNerve C).IsEquivalence :=
  have : (indexFunctor (𝟙 (nerve C))).IsEquivalence :=
    Functor.isEquivalence_of_iso OrdinaryMonads.invNerveToHo
  this

/-- The functor on the finite based sets `⟨n⟩` given by a map to the nerve of a category. -/
abbrev functorOf (M : nerve (AsSmall.{max u v} FinBasedSet.Skel) ⟶ nerve C) :
    FinBasedSet.Skel ⥤ C :=
  segalDiagram M ⋙ ofNerve C

/-- **The commutative monoid objects of a nerve** are the functors on the finite based sets `⟨n⟩`
whose value at `⟨n⟩` is the `n`-th power of the value at `⟨1⟩`. -/
theorem isSegalCommMonoid_iff (M : nerve (AsSmall.{max u v} FinBasedSet.Skel) ⟶ nerve C) :
    IsSegalCommMonoid M ↔ ∀ n : ℕ, Nonempty (IsLimit ((functorOf M).mapCone
      (Fan.mk (show FinBasedSet.Skel from n) (FinBasedSet.rho n)))) :=
  forall_congr' fun _ => NerveProducts.isProductCone_nerve_iff.trans
    ⟨fun ⟨h⟩ => ⟨(isLimitOfPreserves (ofNerve C) h).ofIsoLimit (Functor.mapConeMapCone _)⟩,
      fun ⟨h⟩ => ⟨isLimitOfReflects (ofNerve C)
        (h.ofIsoLimit (Functor.mapConeMapCone _).symm)⟩⟩

/-- The value at `⟨0⟩` of a commutative monoid object is terminal. -/
theorem nonempty_isTerminal {M : nerve (AsSmall.{max u v} FinBasedSet.Skel) ⟶ nerve C}
    (hM : IsSegalCommMonoid M) :
    Nonempty (IsTerminal ((functorOf M).obj (show FinBasedSet.Skel from (0 : ℕ)))) := by
  obtain ⟨h⟩ := (isSegalCommMonoid_iff M).1 hM 0
  exact ⟨IsTerminal.ofUniqueHom (fun X => h.lift ⟨X, Discrete.natTrans fun i => i.as.elim0⟩)
    fun X m => h.uniq ⟨X, Discrete.natTrans fun i => i.as.elim0⟩ m fun i => i.as.elim0⟩

/-- The map to the nerve of a category given by a functor on the finite based sets `⟨n⟩`. -/
def nerveOf (F : FinBasedSet.Skel ⥤ C) :
    nerve (AsSmall.{max u v} FinBasedSet.Skel) ⟶ nerve C where
  app _ := ↾fun X => (X ⋙ AsSmall.down ⋙ F : ComposableArrows C _)

/-- The functor given by the map of a functor is that functor. -/
theorem functorOf_nerveOf (F : FinBasedSet.Skel ⥤ C) : functorOf (nerveOf F) = F := by
  refine CategoryTheory.Functor.ext (fun n => rfl) fun m n f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (indexFunctor_map (𝟙 (nerve C)) ((nerve.edgeMk (AsSmall.up.map f)).map (nerveOf F))).trans
    ((Category.id_comp _).trans (Category.comp_id _))

end Functor

section Powers

open scoped MonObj

variable [CartesianMonoidalCategory C] [BraidedCategory C] (G : C) [MonObj G] [IsCommMonObj G]

/-- Composition with a morphism distributes over products of points of a monoid object. -/
theorem comp_prod {X Y : C} (f : X ⟶ Y) {ι : Type*} (s : Finset ι) (g : ι → (Y ⟶ G)) :
    f ≫ ∏ i ∈ s, g i = ∏ i ∈ s, f ≫ g i :=
  map_prod (M := Y ⟶ G) (N := X ⟶ G) (MonCat.Hom.hom ((yonedaMonObj G).map f.op)) g s

/-- The powers of a commutative monoid object: a map of finite based sets multiplies the factors in
each of its fibres. -/
def powers : FinBasedSet.Skel ⥤ C where
  obj n := ∏ᶜ fun _ : Fin n => G
  map {m n} f := Pi.lift fun i : Fin n =>
    ∏ j : Fin m with f.hom.hom.toFun (some j) = some i, Pi.π (fun _ : Fin m => G) j
  map_id n := by
    refine Pi.hom_ext _ _ fun i => ?_
    rw [Pi.lift_π, Category.id_comp]
    refine Finset.prod_eq_single_of_mem i (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) ?_
    exact fun j hj h => (h (Option.some.inj (Finset.mem_filter.1 hj).2)).elim
  map_comp {l m n} f g := by
    refine Pi.hom_ext _ _ fun k => ?_
    rw [Pi.lift_π, Category.assoc, Pi.lift_π, comp_prod]
    simp only [Pi.lift_π]
    rw [Finset.prod_comm' (t' := {j : Fin l | (f ≫ g).hom.hom.toFun (some j) = some k})
      (s' := fun j => {i : Fin m | f.hom.hom.toFun (some j) = some i})]
    · refine Finset.prod_congr rfl fun j hj => ?_
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 fun h : f.hom.hom.toFun (some j) = none => by
        have h' : g.hom.hom.toFun (f.hom.hom.toFun (some j)) = some k := (Finset.mem_filter.1 hj).2
        rw [h, g.hom.hom.map_point] at h'
        cases h'
      refine Eq.symm (Finset.prod_eq_single_of_mem (M := (∏ᶜ fun _ : Fin l => G) ⟶ G) i ?_
        fun i' hi' h => ?_)
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
      · exact (h (Option.some.inj ((Finset.mem_filter.1 hi').2.symm.trans hi))).elim
    · intro i j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hi, hj⟩ => ⟨hj, (congrArg g.hom.hom.toFun hj).trans hi⟩, fun ⟨hj, h⟩ =>
        ⟨(congrArg g.hom.hom.toFun hj).symm.trans h, hj⟩⟩

/-- The inert maps are the projections of the powers. -/
theorem powers_map_rho {n : ℕ} (i : Fin n) :
    (powers G).map (FinBasedSet.rho n i) ≫ Pi.π (fun _ : Fin 1 => G) 0 =
      Pi.π (fun _ : Fin n => G) i := by
  refine (Pi.lift_π _ _).trans (Finset.prod_eq_single_of_mem i ?_ fun j hj h => ?_)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, if_pos rfl⟩
  · cases (if_neg h).symm.trans (Finset.mem_filter.1 hj).2

/-- **A commutative monoid object of a category is one of its nerve.** -/
theorem isSegalCommMonoid_powers : IsSegalCommMonoid (nerveOf (powers G)) :=
  (isSegalCommMonoid_iff _).2 fun n => by
    rw [functorOf_nerveOf]
    have key {X : C} {f g : X ⟶ (powers G).obj (show FinBasedSet.Skel from (1 : ℕ))}
        (h : f ≫ Pi.π (fun _ : Fin 1 => G) 0 = g ≫ Pi.π (fun _ : Fin 1 => G) 0) : f = g :=
      Pi.hom_ext _ _ fun i => by rwa [Subsingleton.elim i 0]
    refine ⟨⟨fun s => Pi.lift fun i : Fin n => s.π.app ⟨i⟩ ≫ Pi.π (fun _ : Fin 1 => G) 0,
      fun s i => key ?_, fun s m hm => Pi.hom_ext _ _ fun i => ?_⟩⟩
    · exact (Category.assoc _ _ _).trans ((congrArg _ (powers_map_rho G i.as)).trans
        (Pi.lift_π _ _))
    · rw [Pi.lift_π, ← hm]
      exact (congrArg (m ≫ ·) (powers_map_rho G i)).symm.trans (Category.assoc _ _ _).symm

end Powers

end ComplementaryLemmas.NerveMonoids
