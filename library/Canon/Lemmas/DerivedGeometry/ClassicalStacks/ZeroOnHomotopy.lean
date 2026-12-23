import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleInvariance
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ProductCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Maps of animated algebras that are zero on higher homotopy groups

A map of animated algebras is zero on homotopy groups when it kills their elements of positive
degree, that is, the classes of maps from spheres of positive dimension that evaluate to zero.  It
is so when its composite with a faithfully flat map is, or when its composites with the legs of a
product are.

## Main definitions and results

* `DerivedGeometry.animatedAlgebras.IsZeroOnHomotopy`.
* `DerivedGeometry.animatedAlgebras.homotopyGroupMap_edge`: homotopy groups as classes.
* `DerivedGeometry.animatedAlgebras.IsZeroOnHomotopy.of_isLimit_fan`: detection on products.
* `DerivedGeometry.animatedAlgebras.IsZeroOnHomotopy.of_isFaithfullyFlat`: detection along
  faithfully flat maps.
* `DerivedGeometry.animatedAlgebras.isTruncated_of_isZeroOnHomotopy_id`: when the identity is zero.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

/-- A base change along a faithfully flat map is injective. -/
theorem LinearMap.IsSemilinearBaseChange.injective_of_faithfullyFlat {R S M N : Type*} [CommRing R]
    [CommRing S] {φ : R →+* S} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {g : M →ₛₗ[φ] N} (hg : g.IsSemilinearBaseChange) (hφ : φ.FaithfullyFlat) :
    Function.Injective g := by
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.FaithfullyFlat R S := hφ
  intro x y hxy
  refine Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) M
    ((IsBaseChange.equiv hg).injective ?_)
  exact (IsBaseChange.equiv_tmul hg 1 x).trans ((congrArg ((1 : S) • ·) hxy).trans
    (IsBaseChange.equiv_tmul hg 1 y).symm)

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k]

section Kernels

variable {X : SSet.{u + 1}} {Φ Ψ : X ⟶ nerve (CommAlgCat.{u} k)}
  (η : ∀ {m : SimplexCategoryᵒᵖ} (σ : X.obj m),
    (show ComposableArrows (CommAlgCat.{u} k) m.unop.len from Φ.app m σ) ⟶ Ψ.app m σ)
  (hη : ∀ {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (σ : X.obj m),
    η (X.map θ σ) ≍ Functor.whiskerLeft θ.unop.toOrderHom.monotone.functor (η σ))
include hη

/-- A map of chains at the vertices of a simplex. -/
private theorem app_vertex_comp {m : SimplexCategoryᵒᵖ} (θ : m ⟶ op ⦋0⦌) (σ : X.obj m) {v : X _⦋0⦌}
    (hv : X.map θ σ = v) {i : Fin (m.unop.len + 1)} (hi : θ.unop.toOrderHom (0 : Fin 1) = i) :
    ∃ (p : nerveEquiv (Ψ.app _ v) =
        (show ComposableArrows (CommAlgCat.{u} k) m.unop.len from Ψ.app m σ).obj i)
      (q : nerveEquiv (Φ.app _ v) =
        (show ComposableArrows (CommAlgCat.{u} k) m.unop.len from Φ.app m σ).obj i),
      (η v).app (0 : Fin 1) ≫ eqToHom p = eqToHom q ≫ (η σ).app i := by
  subst hv hi
  have key : ∀ {F F' G G' : ComposableArrows (CommAlgCat.{u} k) 0} (hF : F = F') (hG : G = G')
      {α : F ⟶ G} {β : F' ⟶ G'}, α ≍ β → α.app (0 : Fin 1) ≫ eqToHom (Functor.congr_obj hG 0) =
        eqToHom (Functor.congr_obj hF 0) ≫ β.app (0 : Fin 1) := by
    rintro _ _ _ _ rfl rfl _ _ ⟨⟩
    simp
  exact ⟨_, _, key (ConcreteCategory.congr_hom (Φ.naturality θ) σ)
    (ConcreteCategory.congr_hom (Ψ.naturality θ) σ) (hη θ σ)⟩

/-- The kernels of a map of chains at the ends of an edge: they map to each other, and whether an
element is killed is seen on the chain of the edge. -/
private theorem ker_edge {v w : X _⦋0⦌} (e : Edge v w) :
    (∀ x, ((η v).app (0 : Fin 1)).hom x = 0 →
      ((η w).app (0 : Fin 1)).hom ((nerve.homEquiv (e.map Φ)).hom x) = 0) ∧
    ((∀ x, ((η (m := op ⦋1⦌) e.edge).app (0 : Fin 2)).hom x = 0 →
        ((show ComposableArrows (CommAlgCat.{u} k) 1 from Φ.app (op ⦋1⦌) e.edge).map
          (homOfLE (Fin.zero_le (1 : Fin 2)))).hom x = 0) ↔
      ∀ x, ((η v).app (0 : Fin 1)).hom x = 0 → (nerve.homEquiv (e.map Φ)).hom x = 0) ∧
    ((∀ x, ((η (m := op ⦋1⦌) e.edge).app (0 : Fin 2)).hom x = 0 →
        ((show ComposableArrows (CommAlgCat.{u} k) 1 from Φ.app (op ⦋1⦌) e.edge).map
          (homOfLE (Fin.zero_le (1 : Fin 2)))).hom x = 0 → x = 0) ↔
      ∀ x, ((η v).app (0 : Fin 1)).hom x = 0 → (nerve.homEquiv (e.map Φ)).hom x = 0 → x = 0) := by
  obtain ⟨p, q, h⟩ := app_vertex_comp η hη (SimplexCategory.δ 1).op e.edge e.src_eq
    (i := (0 : Fin 2)) rfl
  obtain ⟨p', q', h'⟩ := app_vertex_comp η hη (SimplexCategory.δ 0).op e.edge e.tgt_eq
    (i := (1 : Fin 2)) rfl
  have key : ∀ {S₀ P₀ S₁ P₁ S P S' P' : CommAlgCat.{u} k} {e₀ : S₀ ⟶ P₀} {e₁ : S₁ ⟶ P₁} {e : S ⟶ P}
      {e' : S' ⟶ P'} {f : S ⟶ S'} {g : P ⟶ P'} (_ : f ≫ e' = e ≫ g) {p : P₀ = P} {q : S₀ = S}
      (_ : e₀ ≫ eqToHom p = eqToHom q ≫ e) {p' : P₁ = P'} {q' : S₁ = S'}
      (_ : e₁ ≫ eqToHom p' = eqToHom q' ≫ e'),
      (∀ x, e₀.hom x = 0 → e₁.hom ((eqToHom q ≫ f ≫ eqToHom q'.symm).hom x) = 0) ∧
        ((∀ x, e.hom x = 0 → f.hom x = 0) ↔
          ∀ x, e₀.hom x = 0 → (eqToHom q ≫ f ≫ eqToHom q'.symm).hom x = 0) ∧
        ((∀ x, e.hom x = 0 → f.hom x = 0 → x = 0) ↔
          ∀ x, e₀.hom x = 0 → (eqToHom q ≫ f ≫ eqToHom q'.symm).hom x = 0 → x = 0) := by
    intro S₀ P₀ S₁ P₁ S P S' P' e₀ e₁ e e' f g hfg p q h p' q' h'
    subst p q p' q'
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h h' ⊢
    subst h h'
    exact ⟨fun x hx => (congrArg (·.hom x) hfg).trans ((congrArg g.hom hx).trans (map_zero _)),
      Iff.rfl, Iff.rfl⟩
  exact key ((η (m := op ⦋1⦌) e.edge).naturality (homOfLE (Fin.zero_le (1 : Fin 2)))) h h'

end Kernels

variable {v w : (animatedAlgebras k) _⦋0⦌}

/-- A map of animated algebras is zero on homotopy groups if it kills all elements of positive
degree. -/
def IsZeroOnHomotopy (e : Edge v w) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x, homotopyGroupMap n (e.edge : (animatedAlgebras k).obj (op ⦋1⦌))
    (Fin.zero_le (1 : Fin 2)) x = 0

/-- **Homotopy groups along a map** are the classes of maps from the sphere that evaluate to zero:
these map to each other, and the map of homotopy groups is zero or injective when it is so on
them. -/
theorem homotopyGroupMap_edge (n : ℕ) (e : Edge v w) :
    (∀ c : (nerveEquiv ((classesMap k n).app _ v) : CommAlgCat.{u} k),
      ((sphereEvaluation n v).app (0 : Fin 1)).hom c = 0 →
        ((sphereEvaluation n w).app (0 : Fin 1)).hom
          ((nerve.homEquiv (e.map (classesMap k n))).hom c) = 0) ∧
      ((∀ x, homotopyGroupMap n (e.edge : (animatedAlgebras k).obj (op ⦋1⦌))
          (Fin.zero_le (1 : Fin 2)) x = 0) ↔
        ∀ c : (nerveEquiv ((classesMap k n).app _ v) : CommAlgCat.{u} k),
          ((sphereEvaluation n v).app (0 : Fin 1)).hom c = 0 →
            (nerve.homEquiv (e.map (classesMap k n))).hom c = 0) ∧
      (Function.Injective (homotopyGroupMap n (e.edge : (animatedAlgebras k).obj (op ⦋1⦌))
          (Fin.zero_le (1 : Fin 2))) →
        ∀ c : (nerveEquiv ((classesMap k n).app _ v) : CommAlgCat.{u} k),
          ((sphereEvaluation n v).app (0 : Fin 1)).hom c = 0 →
            (nerve.homEquiv (e.map (classesMap k n))).hom c = 0 → c = 0) := by
  have key := ker_edge (Φ := classesMap k n) (Ψ := piZero k) (fun σ => sphereEvaluation n σ)
    (fun θ σ => invariantAlgebraHom_map _ _ _ θ σ) e
  refine ⟨key.1, Iff.trans ?_ key.2.1, fun H => key.2.2.1 fun x hx h => ?_⟩
  · exact ⟨fun H x h => congrArg Subtype.val (H ⟨x, RingHom.mem_ker.2 h⟩),
      fun H x => Subtype.ext (H x.1 (RingHom.mem_ker.1 x.2))⟩
  · exact congrArg Subtype.val (H ((Subtype.ext h).trans (map_zero _).symm) : (⟨x, RingHom.mem_ker.2
      hx⟩ : homotopyGroup n (e.edge : (animatedAlgebras k).obj (op ⦋1⦌)) (0 : Fin 2)) = 0)

/-- **Detection on products.**  A map is zero on homotopy groups when its composites with the legs
of a product are. -/
theorem IsZeroOnHomotopy.of_isLimit_fan {n : ℕ} {x : Fin n → (animatedAlgebras k) _⦋0⦌}
    {e : Edge v w} {g : ∀ i, Edge w (x i)} {h : ∀ i, Edge v (x i)}
    (s : ∀ i, Edge.CompStruct e (g i) (h i))
    (hg : Nonempty (IsLimit (Fan.mk _ fun i => homotopyHom (g i))))
    (hh : ∀ i, IsZeroOnHomotopy (h i)) : IsZeroOnHomotopy e := fun m hm =>
  (homotopyGroupMap_edge m e).2.1.2 fun c hc =>
    (bijective_invariantAlgebra_of_isLimit_fan
      (isProductInvariant_homotopyClassesFunctor (sphere.{u} m)) g hg).1 <| funext fun i =>
        ((congrArg (·.hom c) (nerve.homEquiv_comp ((s i).map (classesMap k m)))).trans
          ((homotopyGroupMap_edge m (h i)).2.1.1 (hh i m hm) c hc)).trans (map_zero _).symm

/-- **Detection along faithfully flat maps.**  A map is zero on homotopy groups when its composite
with a faithfully flat map is. -/
theorem IsZeroOnHomotopy.of_isFaithfullyFlat {x : (animatedAlgebras k) _⦋0⦌} {e : Edge v w}
    {g : Edge w x} {h : Edge v x} (s : Edge.CompStruct e g h) (hg : IsFaithfullyFlat g.edge)
    (hh : IsZeroOnHomotopy h) : IsZeroOnHomotopy e := fun m hm =>
  (homotopyGroupMap_edge m e).2.1.2 fun c hc =>
    (homotopyGroupMap_edge m g).2.2 ((hg.1.2 m).injective_of_faithfullyFlat hg.2) _
      ((homotopyGroupMap_edge m e).1 c hc)
      ((congrArg (·.hom c) (nerve.homEquiv_comp (s.map (classesMap k m)))).trans
        ((homotopyGroupMap_edge m h).2.1.1 (hh m hm) c hc))

/-- An element killed by the first of two maps is killed by their composite. -/
private theorem hom_eq_zero_of_comp_eq {A B C : CommAlgCat.{u} k} {f : A ⟶ B} {g : B ⟶ C}
    {h : A ⟶ C} (H : f ≫ g = h) {x : A} (hx : f.hom x = 0) : h.hom x = 0 := by
  subst H
  exact (congrArg g.hom hx).trans (map_zero _)

/-- An algebra has no homotopy in positive degrees when no class of maps from a sphere of positive
dimension but zero evaluates to zero. -/
theorem isTruncated_zero_iff_classes : IsTruncated 0 v ↔ ∀ n, 0 < n →
    ∀ c : (nerveEquiv ((classesMap k n).app _ v) : CommAlgCat.{u} k),
      ((sphereEvaluation n v).app (0 : Fin 1)).hom c = 0 → c = 0 :=
  forall₂_congr fun n _ => ⟨fun h c hc => congrArg Subtype.val
      (h.elim (⟨c, RingHom.mem_ker.2 hc⟩ : homotopyGroup n v (0 : Fin 1)) 0),
    fun h => ⟨fun x y => Subtype.ext ((h x.1 (RingHom.mem_ker.1 x.2)).trans
      (h y.1 (RingHom.mem_ker.1 y.2)).symm)⟩⟩

/-- A map through an algebra without homotopy in positive degrees is zero on homotopy groups. -/
theorem IsZeroOnHomotopy.of_isTruncated {x : (animatedAlgebras k) _⦋0⦌} {e : Edge v w}
    {g : Edge w x} {h : Edge v x} (s : Edge.CompStruct e g h) (hw : IsTruncated 0 w) :
    IsZeroOnHomotopy h := fun m hm =>
  (homotopyGroupMap_edge m h).2.1.2 fun c hc =>
    hom_eq_zero_of_comp_eq (nerve.homEquiv_comp (s.map (classesMap k m)))
      (isTruncated_zero_iff_classes.1 hw m hm _ ((homotopyGroupMap_edge m e).1 c hc))

/-- An algebra has no homotopy in positive degrees if its identity is zero on homotopy groups. -/
theorem isTruncated_of_isZeroOnHomotopy_id (h : IsZeroOnHomotopy (Edge.id v)) : IsTruncated 0 v :=
  isTruncated_zero_iff_classes.2 fun m hm c hc => by
    have h₀ : nerve.homEquiv ((Edge.id v).map (classesMap k m)) = 𝟙 _ :=
      (congrArg _ (Edge.map_id v (classesMap k m))).trans (nerve.homEquiv_id _)
    exact (congrArg (fun f => f.hom c) h₀).symm.trans
      ((homotopyGroupMap_edge m (Edge.id v)).2.1.1 (h m hm) c hc)

end DerivedGeometry.animatedAlgebras

end
