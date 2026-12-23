/-
Forgetting the embedding respects the local relations.
-/
import Canon.BarNatan.Bracket.EmbeddedCob3Local
import Canon.Lemmas.BarNatan.Cob3Relations
import Canon.Lemmas.BarNatan.Underlying.ClosedComponent
import Canon.Lemmas.BarNatan.Underlying.ClosedSphere
import Canon.Lemmas.BarNatan.Underlying.FourTube

/-!
# Forgetting the embedding modulo the local relations

The functor that forgets how a surface lies in the cylinder respects the relations `S`, `T` and
`4Tu`.  So it induces a functor from the category of embedded cobordisms modulo these relations to
the category of abstract cobordisms modulo the same relations.

## Main definitions and results

* `RefinedNotions.EmbeddedCob3l.forget hb hB`: this functor.
* `RefinedNotions.EmbeddedCob3l.forget_map_homMk`, `RefinedNotions.EmbeddedCob3l.forget_map_homMk'`: its
  values on surfaces and on morphisms of `EmbeddedCob3 B`.
-/

open CategoryTheory Set Metric Topology BarNatan BarNatan.Underlying FurtherNotions AlgebraicTopology

noncomputable section

namespace RefinedNotions.EmbeddedCob3l

open BarNatan.EmbeddedCob3 CylinderCobordism EmbeddedCob3

variable {k : ℕ} {b : Fin k → ℂ} (hb : StrictMono fun i => (b i).arg) {B : Set ℂ} (hB : range b = B)

/-- The functor that takes a surface to the class of the abstract cobordism that underlies it. -/
def forgetClass : EmbeddedCob3 B ⥤ Cob3l k :=
  Underlying.forget hb hB ⋙ Free.embedding ℤ (Cob3 k) ⋙ Cob3l.quotient k

/-- This functor with the smoothings in the disc as its objects, also on the right. -/
def forgetInduced :
    EmbeddedCob3 B ⥤ InducedCategory (Cob3l k) (forgetClass hb hB).obj where
  obj S := S
  map f := InducedCategory.homMk ((forgetClass hb hB).map f)
  map_id S := InducedCategory.hom_ext ((forgetClass hb hB).map_id S)
  map_comp f g := InducedCategory.hom_ext ((forgetClass hb hB).map_comp f g)

/-- The functor that takes a formal combination of surfaces to the class of the combination of the
abstract cobordisms that underlie them. -/
def forgetFree : Free ℤ (EmbeddedCob3 B) ⥤ Cob3l k :=
  Free.lift ℤ (forgetInduced hb hB) ⋙ inducedFunctor (forgetClass hb hB).obj

instance forgetFree_additive : (forgetFree hb hB).Additive := by
  unfold forgetFree
  infer_instance

variable {S S' : EmbeddedCob3 B}

/-- The values on single morphisms. -/
theorem forgetFree_map_freeMk (f : S ⟶ S') :
    (forgetFree hb hB).map (freeMk f) = (forgetClass hb hB).map f :=
  congrArg InducedCategory.Hom.hom
    (show (Free.lift ℤ (forgetInduced hb hB)).map (freeMk f) = (forgetInduced hb hB).map f from
      (Free.lift_map_single ℤ _ _ 1).trans (one_smul ℤ _))

variable {C : Set (ℂ × ℝ)} {hC : IsCobordism B (curve S') (curve S) C} {hv : IsVertical C}

/-- The values on single surfaces. -/
theorem forgetFree_map {X : Cobordism (smoothing hb (isSmoothing_of_range_eq hB S))
    (smoothing hb (isSmoothing_of_range_eq hB S'))} (hX : IsUnderlying hb _ _ C X) :
    (forgetFree hb hB).map (freeMk (EmbeddedCob3.homMk C hC hv)) = Cob3l.homMk X :=
  (forgetFree_map_freeMk hb hB _).trans
    (congrArg (Free.embedding ℤ (Cob3 k) ⋙ Cob3l.quotient k).map
      ((forget_map_homMk_eq_iff hb hB (hC := hC) (hv := hv)).2 hX))

/-- The Euler characteristic of the torus. -/
theorem eulerCharacteristic_torus {K : Set (ℂ × ℝ)}
    (h : Nonempty (K ≃ₜ UnitAddCircle × UnitAddCircle)) : eulerCharacteristic K = 0 := by
  obtain ⟨e⟩ := h
  have c : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  obtain ⟨f₁, -⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := PUnit))
  obtain ⟨-, χ⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (f₁.of_homeomorph (Homeomorph.prodPUnit Circle))
  rw [eulerCharacteristic_eq_of_homeomorph (e.trans (c.prodCongr c)), χ]

/-- Combinations are related as soon as the generators of a relation have the value zero. -/
theorem forgetFree_map_eq_of_mem_closure {X Y : Free ℤ (EmbeddedCob3 B)} {T : Set (X ⟶ Y)}
    (hT : ∀ y ∈ T, (forgetFree hb hB).map y = 0) {x x' : X ⟶ Y}
    (h : x - x' ∈ AddSubgroup.closure T) :
    (forgetFree hb hB).map x = (forgetFree hb hB).map x' := by
  rw [← sub_eq_zero, ← Functor.map_sub]
  exact (AddSubgroup.closure_le (forgetFree hb hB).mapAddHom.ker).2 hT h

/-- **The relation `S`** holds for the underlying cobordisms. -/
theorem forgetFree_map_eq_of_sphereRel {x x' : freeOf S ⟶ freeOf S'} (h : sphereRel x x') :
    (forgetFree hb hB).map x = (forgetFree hb hB).map x' := by
  refine forgetFree_map_eq_of_mem_closure hb hB ?_ h
  rintro _ ⟨C, hC, hv, hs, rfl⟩
  have hC' := isCobordism_of_range_eq hB hC
  obtain ⟨X, hX⟩ := exists_isUnderlying hb (isSmoothing_of_range_eq hB S)
    (isSmoothing_of_range_eq hB S') hC'
  exact (forgetFree_map hb hB hX).trans
    (Cob3l.homMk_eq_zero_of_sphere X ((hX.zero_mem_closed_iff hC').2 hs))

/-- **The relation `T`** holds for the underlying cobordisms. -/
theorem forgetFree_map_eq_of_torusRel {x x' : freeOf S ⟶ freeOf S'} (h : torusRel x x') :
    (forgetFree hb hB).map x = (forgetFree hb hB).map x' := by
  refine forgetFree_map_eq_of_mem_closure hb hB ?_ h
  rintro _ ⟨C, p, hC, hv, hC', hv', hs, ⟨e⟩, rfl⟩
  have hD := isCobordism_of_range_eq hB hC'
  obtain ⟨X, hX⟩ := exists_isUnderlying hb (isSmoothing_of_range_eq hB S)
    (isSmoothing_of_range_eq hB S') hD
  have hKC := connectedComponentIn_subset C p
  have hp : p ∈ C := by_contra fun hp =>
    (connectedComponentIn_eq_empty hp).le (e.symm (0, 0)).2
  have hX' := hX.union hD (hC.2.2.1.of_isClosed_subset (isClosed_of_mem_pieces
    hC.2.2.1.isClosed ⟨p, hp, rfl⟩) hKC) (isConnected_connectedComponentIn_iff.2 hp) hs
    disjoint_sdiff_left
    (g := 1) (by rw [eulerCharacteristic_torus ⟨e⟩]; norm_num)
  rw [sdiff_union_of_subset hKC] at hX'
  rw [Functor.map_sub, Functor.map_zsmul]
  refine (congrArg₂ (fun f g => f - (2 : ℤ) • g) (forgetFree_map hb hB hX')
    (forgetFree_map hb hB hX)).trans (sub_eq_zero.2 ?_)
  exact (Cob3l.homMk_addClosed_one X).trans (two_zsmul _).symm

/-- **The relation `4Tu`** holds for the underlying cobordisms. -/
theorem forgetFree_map_eq_of_fourTubeRel {x x' : freeOf S ⟶ freeOf S'} (h : fourTubeRel x x') :
    (forgetFree hb hB).map x = (forgetFree hb hB).map x' := by
  refine forgetFree_map_eq_of_mem_closure hb hB ?_ h
  rintro _ ⟨C, e, hC, hv, ⟨h1, h2, h3, h4⟩, hA, hout, rfl⟩
  obtain ⟨I, hI, P, a, ha⟩ := exists_isUnderlying_join (hb := hb)
    (hS := isSmoothing_of_range_eq hB S) (hS' := isSmoothing_of_range_eq hB S')
    (fun j => isCobordism_of_range_eq hB (hC j)) (hv 0) ⟨h1, h2, h3, h4⟩ hA hout
  have h := fun j => forgetFree_map hb hB (hC := hC j) (hv := hv j) (ha j)
  rw [Functor.map_sub, Functor.map_add, Functor.map_add]
  refine (congrArg₂ (· - ·) (congrArg₂ (· + ·) (h 0) (h 2))
    (congrArg₂ (· + ·) (h 1) (h 3))).trans (sub_eq_zero.2 ?_)
  rw [P.join_comm (a 2), P.join_comm (a 3)]
  exact (P.homMk_join _ _ _ _).trans (add_comm _ _)

/-- **Forgetting the embedding modulo the local relations**: the functor from the category of
embedded cobordisms modulo `S`, `T` and `4Tu` to the category of abstract cobordisms modulo these
relations. -/
def forget : EmbeddedCob3l B ⥤ Cob3l k :=
  CategoryTheory.Quotient.lift (localRel B) (forgetFree hb hB) fun X Y f g h => by
    refine forgetFree_map_eq_of_mem_closure hb hB ?_ h
    rintro _ ⟨S, S', a, x, x', c, hx, rfl⟩
    have h0 : (forgetFree hb hB).map x = (forgetFree hb hB).map x' := by
      rcases hx with hx | hx | hx
      exacts [forgetFree_map_eq_of_sphereRel hb hB hx, forgetFree_map_eq_of_torusRel hb hB hx,
        forgetFree_map_eq_of_fourTubeRel hb hB hx]
    rw [Functor.map_comp, Functor.map_comp, Functor.map_sub, h0, sub_self, Limits.zero_comp,
      Limits.comp_zero]

instance forget_additive : (forget hb hB).Additive where
  map_add {X Y f g} := by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (localRel B)).map_surjective f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor (localRel B)).map_surjective g
    exact (congrArg (forget hb hB).map (EmbeddedCob3l.quotient B).map_add.symm).trans
      (forgetFree hb hB).map_add

/-- **The values of the functor**: it maps the class of a surface to the class of the cobordism with
its components and its genera. -/
theorem forget_map_homMk {X : Cobordism (smoothing hb (isSmoothing_of_range_eq hB S))
    (smoothing hb (isSmoothing_of_range_eq hB S'))} (hX : IsUnderlying hb _ _ C X) :
    (forget hb hB).map (EmbeddedCob3l.homMk (EmbeddedCob3.homMk C hC hv)) = Cob3l.homMk X :=
  forgetFree_map hb hB hX

/-- Passing to the quotients first or forgetting the embedding first is the same. -/
theorem forget_map_homMk' (f : S ⟶ S') :
    (forget hb hB).map (EmbeddedCob3l.homMk f) =
      Cob3l.homMk (Cob3.cob ((Underlying.forget hb hB).map f)) :=
  forgetFree_map_freeMk hb hB f

end RefinedNotions.EmbeddedCob3l

end
