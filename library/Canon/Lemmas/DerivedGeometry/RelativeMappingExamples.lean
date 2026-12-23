import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TwoPoints
import Canon.Lemmas.InfinityCat.PathFibreProduct.OfPath
import Canon.Lemmas.InfinityCat.PathFibreProductComparison
import Canon.InfinityCat.FibrewisePower.Maps
import Mathlib.CategoryTheory.SingleObj

/-!
# Points of fibre products by paths, and example prestacks

A map to a fibre product by paths is built from two maps and a family of paths.  When the
common target receives exactly one map from every object over the base, the paths carry nothing.
The constant prestack of a classifying space of a group is recorded with the elements of the
edges of its nerve.

## Main results

* `InfinityCat.pathFibreProduct.bijective_projections`: over a final target the fibre product
  is the product over the base.
* `DerivedGeometry.classifyingPrestack.exists_loop`: over the point any two elements are the
  two paths of a loop.
* `DerivedGeometry.classifyingPrestack.nonempty_loops_over_identity`: over itself there is one
  loop for each element.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet Opposite

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {X U V : Over B} {f : X ⟶ V} {g : U ⟶ V} {T : Over B}

/-- When the target receives exactly one map from every object over the base, maps to the fibre
product by paths are the pairs of maps to the two factors. -/
theorem bijective_projections (hV : ∀ T' : Over B, Subsingleton (T' ⟶ V))
    (e : ∀ T' : Over B, Nonempty (T' ⟶ V)) :
    Function.Bijective (fun z : T ⟶ pathFibreProduct f g => (z ≫ fst f g, z ≫ snd f g)) := by
  constructor
  · intro z z' h
    simp only [Prod.mk.injEq] at h
    ext1
    refine hom_ext (congrArg CommaMorphism.left h.1) (congrArg CommaMorphism.left h.2) ?_
    let P (w : T ⟶ pathFibreProduct f g) :
        Over.mk (CartesianMonoidalCategory.fst T.left Δ[1] ≫ T.hom) ⟶ V :=
      Over.homMk (w.left ▷ Δ[1] ≫ homotopy f g) (by
        rw [Category.assoc, homotopy_hom, whiskerRight_fst_assoc, Over.w w]
        rfl)
    exact congrArg CommaMorphism.left ((hV _).elim (P z) (P z'))
  · intro p
    obtain ⟨H⟩ := e (Over.mk (CartesianMonoidalCategory.fst T.left Δ[1] ≫ T.hom))
    refine ⟨ofPath p.1 p.2 H.left (Over.w H) ?_ ?_, Prod.ext (ofPath_fst ..) (ofPath_snd ..)⟩
    · exact congrArg CommaMorphism.left ((hV T).elim
        (Over.homMk (ι₀ ≫ H.left) (by rw [Category.assoc, Over.w H]; exact ι₀_fst_assoc _ _))
        (p.1 ≫ f))
    · exact congrArg CommaMorphism.left ((hV T).elim
        (Over.homMk (ι₁ ≫ H.left) (by rw [Category.assoc, Over.w H]; exact ι₁_fst_assoc _ _))
        (p.2 ≫ g))

end InfinityCat.pathFibreProduct

namespace InfinityCat.fibrewisePower

variable {B : SSet.{u}}

/-- The power by an empty simplicial set receives at most one map from each object. -/
theorem subsingleton_hom_of_empty {K : SSet.{u}} (hK : IsInitial K) (X T : Over B) :
    Subsingleton (T ⟶ fibrewisePower K X) :=
  ⟨fun _ _ => hom_ext ((hK.isInitialObj (tensorRight T.left) K).hom_ext _ _)⟩

/-- The power by an empty simplicial set receives a map from each object. -/
theorem nonempty_hom_of_empty {K : SSet.{u}} (hK : IsInitial K) (X T : Over B) :
    Nonempty (T ⟶ fibrewisePower K X) :=
  ⟨lift ((hK.isInitialObj (tensorRight T.left) K).to _)
    ((hK.isInitialObj (tensorRight T.left) K).hom_ext _ _)⟩

/-- The power of the base receives at most one map from each object. -/
theorem subsingleton_hom_base (K : SSet.{u}) (T : Over B) :
    Subsingleton (T ⟶ fibrewisePower K (Over.mk (𝟙 B))) := by
  refine ⟨fun a b => hom_ext ?_⟩
  have h (c : T ⟶ fibrewisePower K (Over.mk (𝟙 B))) :
      K ◁ c.left ≫ ev K _ = CartesianMonoidalCategory.snd _ _ ≫ T.hom := by
    refine ((Category.comp_id _).symm.trans (Category.assoc _ _ _)).trans ?_
    erw [ev_hom]
    rw [whiskerLeft_snd_assoc, Over.w c]
  rw [h a, h b]

/-- Constant families commute with maps over the base. -/
theorem const_map (K : SSet.{u}) {X Y : Over B} (f : X ⟶ Y) :
    const K X ≫ map K f = f ≫ const K Y := by
  refine hom_ext ?_
  simp only [const, map, Over.comp_left, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    lift_ev, lift_ev_assoc, whiskerLeft_snd]

/-- A point of the fibre product of a map of powers by a point with the constant families gives
a path from the image of its point to its point of the base. -/
theorem exists_path_of_point {X S : Over B} (π : X ⟶ S) {Z : SSet.{u}}
    (z : Z ⟶ (pathFibreProduct (map (𝟙_ SSet.{u}) π) (const (𝟙_ SSet.{u}) S)).left) :
    ∃ (a : Z ⟶ X.left) (H : Z ⊗ Δ[1] ⟶ S.left), ι₀ ≫ H = a ≫ π.left ∧
      ι₁ ≫ H = z ≫ (pathFibreProduct.snd _ _).left := by
  let r (W : Over B) : (fibrewisePower (𝟙_ SSet.{u}) W).left ⟶ W.left :=
    (λ_ (fibrewisePower (𝟙_ SSet.{u}) W).left).inv ≫ ev (𝟙_ SSet.{u}) W
  have hmap : (map (𝟙_ SSet.{u}) π).left ≫ r S = r X ≫ π.left := by
    simp only [r, map, leftUnitor_inv_naturality_assoc, lift_ev, Category.assoc]
  have hconst : (const (𝟙_ SSet.{u}) S).left ≫ r S = 𝟙 _ := by
    simp only [r, const, leftUnitor_inv_naturality_assoc, lift_ev]
    simp
  refine ⟨z ≫ (pathFibreProduct.fst _ _).left ≫ r X,
    z ▷ Δ[1] ≫ pathFibreProduct.homotopy _ _ ≫ r S, ?_, ?_⟩
  · rw [ι₀_comp_assoc, reassoc_of% pathFibreProduct.ι₀_homotopy, hmap]
    simp only [Category.assoc]
  · rw [ι₁_comp_assoc, reassoc_of% pathFibreProduct.ι₁_homotopy, hconst, Category.comp_id]

end InfinityCat.fibrewisePower

namespace DerivedGeometry

variable (k : Type u) [CommRing k] (G : Type (u + 1)) [Group G]

/-- The constant prestack of the classifying space of a group. -/
def classifyingPrestack : Prestack k :=
  ⟨Over.mk (fst (animatedAlgebras k) (nerve (SingleObj G))), by
    have : SSet.KanComplex (nerve (SingleObj G)) := HigherCat.kanComplex_nerve_of_groupoid _
    exact MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (IsPullback.of_is_product' (tensorProductIsBinaryProduct _ _)
        SSet.stdSimplex.isTerminalObj₀).flip
      (InfinityFoundations.leftFibrations_toPoint _)⟩

namespace classifyingPrestack

variable {k G}

/-- The group element of an edge of the nerve of a group. -/
def element (e : (nerve (SingleObj G)) _⦋1⦌) : G :=
  (e : ComposableArrows (SingleObj G) 1).map' 0 1

/-- A constant edge has the element one. -/
theorem element_σ (x : (nerve (SingleObj G)) _⦋0⦌) :
    element ((nerve (SingleObj G)).σ 0 x) = 1 := by
  let F : Fin 1 ⥤ SingleObj G := x
  exact F.map_id 0

/-- An edge is determined by its element. -/
theorem element_injective : Function.Injective (element (G := G)) := fun x y h => by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine h.trans ?_
  simp
  rfl

/-- The elements of the edges of a triangle: the long edge is the product of the short ones. -/
theorem element_comp (σ : (nerve (SingleObj G)) _⦋2⦌) :
    element ((nerve (SingleObj G)).δ 1 σ) =
      element ((nerve (SingleObj G)).δ 0 σ) * element ((nerve (SingleObj G)).δ 2 σ) := by
  let F : Fin 3 ⥤ SingleObj G := σ
  change F.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide)) =
    F.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ≫
      F.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))
  rw [← F.map_comp]
  rfl

/-- A vertex of the interval. -/
abbrev endVertex (i : Fin 2) : (Δ[1] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- In a square in the nerve of a group with two opposite sides constant, the other two sides
have the same element. -/
theorem element_square (Q : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ nerve (SingleObj G))
    (h : ∀ i, ∃ x, lift (SSet.const (endVertex i)) (𝟙 Δ[1]) ≫ Q = SSet.const x) :
    element ((ι₀ ≫ Q).app _ (yonedaEquiv (𝟙 Δ[1]))) =
      element ((ι₁ ≫ Q).app _ (yonedaEquiv (𝟙 Δ[1]))) := by
  let D : SSet.{u + 1} := Δ[1]
  let one : D _⦋1⦌ := yonedaEquiv (𝟙 _)
  let el : (D ⊗ D) _⦋1⦌ → G := fun a => element (Q.app _ a)
  have hlong : ∀ p : (D ⊗ D) _⦋2⦌,
      el ((D ⊗ D).δ 1 p) = el ((D ⊗ D).δ 0 p) * el ((D ⊗ D).δ 2 p) := by
    intro p
    have hn : ∀ i, el ((D ⊗ D).δ i p) =
        element ((nerve (SingleObj G)).δ i (Q.app _ p)) :=
      fun i => congrArg element (SSet.δ_naturality_apply Q i p)
    rw [hn, hn, hn]
    exact element_comp _
  have hside : ∀ i, el (D.σ 0 (endVertex i), one) = 1 := by
    intro i
    obtain ⟨x, hx⟩ := h i
    refine Eq.trans ?_ (element_σ x)
    refine congrArg element (Eq.trans ?_
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hx (op ⦋1⦌)) one).trans ?_))
    · rfl
    · exact congrArg (fun f => (nerve (SingleObj G)).map f x)
        (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
  have hA := hlong (D.σ 1 one, D.σ 0 one)
  have hB := hlong (D.σ 0 one, D.σ 1 one)
  have a₁ : (D ⊗ D).δ 1 ((D.σ 1 one, D.σ 0 one) : (D ⊗ D) _⦋2⦌) = (one, one) := by
    refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  have b₁ : (D ⊗ D).δ 1 ((D.σ 0 one, D.σ 1 one) : (D ⊗ D) _⦋2⦌) = (one, one) := by
    refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  have a₂ : (D ⊗ D).δ 2 ((D.σ 1 one, D.σ 0 one) : (D ⊗ D) _⦋2⦌) =
      (one, D.σ 0 (endVertex 0)) := by
    refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  have a₀ : (D ⊗ D).δ 0 ((D.σ 1 one, D.σ 0 one) : (D ⊗ D) _⦋2⦌) =
      (D.σ 0 (endVertex 1), one) := by
    refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  have b₂ : (D ⊗ D).δ 2 ((D.σ 0 one, D.σ 1 one) : (D ⊗ D) _⦋2⦌) =
      (D.σ 0 (endVertex 0), one) := by
    refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  have b₀ : (D ⊗ D).δ 0 ((D.σ 0 one, D.σ 1 one) : (D ⊗ D) _⦋2⦌) =
      (one, D.σ 0 (endVertex 1)) := by
    refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  rw [a₁, a₀, a₂, hside, one_mul] at hA
  rw [b₁, b₀, b₂, hside, mul_one] at hB
  refine Eq.trans ?_ ((hA.symm.trans hB).trans ?_)
  · exact congrArg element (congrArg (Q.app _) (Prod.ext rfl (by
      apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl)))
  · exact congrArg element (congrArg (Q.app _) (Prod.ext rfl (by
      apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl)))

/-- A map to the nerve of a group is determined by the elements of the edges. -/
theorem nerve_hom_ext {Z : SSet.{u + 1}} {F F' : Z ⟶ nerve (SingleObj G)}
    (h : ∀ e, element (F.app _ e) = element (F'.app _ e)) : F = F' := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
  have := h (Z.map (SimplexCategory.mkOfLe i j (leOfHom f)).op x)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at this
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact this

/-- An edge of the interval is one of its three. -/
theorem interval_edge (t : (Δ[1] : SSet.{u + 1}) _⦋1⦌) :
    (∃ i, t = (Δ[1] : SSet.{u + 1}).σ 0 (endVertex i)) ∨ t = yonedaEquiv (𝟙 Δ[1]) := by
  have hm := (stdSimplex.objEquiv t).toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rcases Fin.exists_fin_two.mp ⟨t 0, rfl⟩ with h₀ | h₀ <;>
    rcases Fin.exists_fin_two.mp ⟨t 1, rfl⟩ with h₁ | h₁
  · refine Or.inl ⟨0, ?_⟩
    apply SSet.stdSimplex.ext; intro i; fin_cases i
    · exact h₀
    · exact h₁
  · refine Or.inr ?_
    apply SSet.stdSimplex.ext; intro i; fin_cases i
    · exact h₀
    · exact h₁
  · exfalso
    change t 0 ≤ t 1 at hm
    rw [h₀, h₁] at hm
    exact absurd hm (by decide)
  · refine Or.inl ⟨1, ?_⟩
    apply SSet.stdSimplex.ext; intro i; fin_cases i
    · exact h₀
    · exact h₁

/-- Two squares in the nerve of a group with opposite sides constant agree when the elements of
their first sides agree. -/
theorem square_ext {Q Q' : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ nerve (SingleObj G)}
    (h : ∀ i, ∃ x, lift (SSet.const (endVertex i)) (𝟙 Δ[1]) ≫ Q = SSet.const x)
    (h' : ∀ i, ∃ x, lift (SSet.const (endVertex i)) (𝟙 Δ[1]) ≫ Q' = SSet.const x)
    (e : element ((ι₀ ≫ Q).app _ (yonedaEquiv (𝟙 Δ[1]))) =
      element ((ι₀ ≫ Q').app _ (yonedaEquiv (𝟙 Δ[1])))) : Q = Q' := by
  let D : SSet.{u + 1} := Δ[1]
  let one : D _⦋1⦌ := yonedaEquiv (𝟙 _)
  let el (R : D ⊗ D ⟶ nerve (SingleObj G)) : (D ⊗ D) _⦋1⦌ → G := fun a => element (R.app _ a)
  have key : ∀ R : D ⊗ D ⟶ nerve (SingleObj G),
      (∀ i, ∃ x, lift (SSet.const (endVertex i)) (𝟙 Δ[1]) ≫ R = SSet.const x) →
      (∀ i j, el R (D.σ 0 (endVertex i), D.σ 0 (endVertex j)) = 1) ∧
        (∀ i, el R (D.σ 0 (endVertex i), one) = 1) ∧
        (∀ i, el R (one, D.σ 0 (endVertex i)) = element ((ι₀ ≫ R).app _ one)) ∧
        el R (one, one) = element ((ι₀ ≫ R).app _ one) := by
    intro R hR
    have hside : ∀ i, el R (D.σ 0 (endVertex i), one) = 1 := fun i => by
      obtain ⟨x, hx⟩ := hR i
      refine Eq.trans ?_ (element_σ x)
      refine congrArg element (Eq.trans ?_
        ((ConcreteCategory.congr_hom (NatTrans.congr_app hx (op ⦋1⦌)) one).trans ?_))
      · rfl
      · exact congrArg (fun f => (nerve (SingleObj G)).map f x)
          (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
    have h0 : el R (one, D.σ 0 (endVertex 0)) = element ((ι₀ ≫ R).app _ one) :=
      congrArg element (congrArg (R.app _) (Prod.ext rfl (by
        apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl)))
    have h1 : el R (one, D.σ 0 (endVertex 1)) = element ((ι₁ ≫ R).app _ one) :=
      congrArg element (congrArg (R.app _) (Prod.ext rfl (by
        apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl)))
    refine ⟨fun i j => ?_, hside, fun i => ?_, ?_⟩
    · refine Eq.trans (congrArg element ?_) (element_σ (R.app _ (endVertex i, endVertex j)))
      exact SSet.σ_naturality_apply R 0 (endVertex i, endVertex j)
    · fin_cases i
      · exact h0
      · exact h1.trans (element_square R hR).symm
    · have hn : ∀ (p : (D ⊗ D) _⦋2⦌) i, el R ((D ⊗ D).δ i p) =
          element ((nerve (SingleObj G)).δ i (R.app _ p)) :=
        fun p i => congrArg element (SSet.δ_naturality_apply R i p)
      let p : (D ⊗ D) _⦋2⦌ := (D.σ 1 one, D.σ 0 one)
      have hl : el R ((D ⊗ D).δ 1 p) = el R ((D ⊗ D).δ 0 p) * el R ((D ⊗ D).δ 2 p) := by
        rw [hn, hn, hn]; exact element_comp _
      have a₁ : (D ⊗ D).δ 1 p = (one, one) := by
        refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
      have a₂ : (D ⊗ D).δ 2 p = (one, D.σ 0 (endVertex 0)) := by
        refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
      have a₀ : (D ⊗ D).δ 0 p = (D.σ 0 (endVertex 1), one) := by
        refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
      rw [a₁, a₀, a₂, hside, one_mul] at hl
      exact hl.trans h0
  obtain ⟨k₁, k₂, k₃, k₄⟩ := key Q h
  obtain ⟨l₁, l₂, l₃, l₄⟩ := key Q' h'
  refine nerve_hom_ext ?_
  rintro ⟨s, t⟩
  change el Q (s, t) = el Q' (s, t)
  rcases interval_edge s with ⟨i, rfl⟩ | rfl <;> rcases interval_edge t with ⟨j, rfl⟩ | rfl
  · exact (k₁ i j).trans (l₁ i j).symm
  · exact (k₂ i).trans (l₂ i).symm
  · exact (k₃ j).trans (e.trans (l₃ j).symm)
  · exact k₄.trans (e.trans l₄.symm)

/-- The classifying space as a constant family. -/
abbrev constantFamily (B : SSet.{u + 1}) (G : Type (u + 1)) [Group G] : Over B :=
  Over.mk (fst B (nerve (SingleObj G)))

/-- An edge with a given element. -/
def edge (g : G) : (Δ[1] : SSet.{u + 1}) ⟶ nerve (SingleObj G) :=
  yonedaEquiv.symm (ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _) g)

/-- A vertex of the base, as an object over it. -/
abbrev vertexOver {B : SSet.{u + 1}} (A : B _⦋0⦌) : Over B :=
  Over.mk (SSet.const A : Δ[0] ⟶ B)

/-- Maps from a vertex to the square of the classifying space agree. -/
theorem subsingleton_vertex_square {B : SSet.{u + 1}}
    (t : constantFamily B G ⟶ Over.mk (𝟙 B)) (A : B _⦋0⦌) :
    Subsingleton (vertexOver A ⟶ InfinityCat.pathFibreProduct t t) := by
  have hX : ∀ a a' : vertexOver A ⟶ constantFamily B G, a = a' := fun a a' =>
    Over.OverMorphism.ext (CartesianMonoidalCategory.hom_ext _ _
      ((Over.w a).trans (Over.w a').symm) (yonedaEquiv.injective (ComposableArrows.ext₀ rfl)))
  exact ⟨fun w w' => (InfinityCat.pathFibreProduct.bijective_projections (f := t) (g := t)
    (fun T' => ⟨fun x y => Over.OverMorphism.ext ((Category.comp_id _).symm.trans
      ((Over.w x).trans ((Over.w y).symm.trans (Category.comp_id _))))⟩)
    (fun T' => ⟨Over.homMk T'.hom (Category.comp_id _)⟩)).1
      (Prod.ext (hX _ _) (hX _ _))⟩

/-- Over the point, any two elements are the two paths of a loop. -/
theorem exists_loop {B : SSet.{u + 1}} (t : constantFamily B G ⟶ Over.mk (𝟙 B))
    (d : constantFamily B G ⟶ InfinityCat.pathFibreProduct t t) (A : B _⦋0⦌) (g g' : G) :
    ∃ z : vertexOver A ⟶ InfinityCat.pathFibreProduct d d,
      element (((InfinityCat.pathFibreProduct.homotopy d d ≫
        (InfinityCat.pathFibreProduct.fst t t).left ≫ snd _ _)).app _
          (yonedaEquiv (lift (SSet.const (z.left.app _ (stdSimplex.obj₀Equiv.symm 0)))
            (𝟙 Δ[1])))) = g ∧
      element (((InfinityCat.pathFibreProduct.homotopy d d ≫
        (InfinityCat.pathFibreProduct.snd t t).left ≫ snd _ _)).app _
          (yonedaEquiv (lift (SSet.const (z.left.app _ (stdSimplex.obj₀Equiv.symm 0)))
            (𝟙 Δ[1])))) = g' := by
  let S := InfinityCat.pathFibreProduct t t
  let C : Over B := Over.mk (fst (vertexOver A).left Δ[1] ≫ (vertexOver A).hom)
  let p (h : G) : C ⟶ constantFamily B G :=
    Over.homMk (lift C.hom (snd _ _ ≫ edge h)) (lift_fst _ _)
  have hpq : p g ≫ t = p g' ≫ t := Over.OverMorphism.ext
    ((Category.comp_id _).symm.trans ((Over.w (p g ≫ t)).trans
      ((Over.w (p g' ≫ t)).symm.trans (Category.comp_id _))))
  let H := InfinityCat.pathFibreProduct.lift (p g) (p g') hpq
  let a : vertexOver A ⟶ constantFamily B G := Over.homMk
    (lift (vertexOver A).hom (SSet.const (nerveEquiv.symm (SingleObj.star G)))) (lift_fst _ _)
  have hsub := subsingleton_vertex_square t A
  have he : ∀ (v : Fin 2), Over.homMk (U := vertexOver A) (V := S)
      (lift (𝟙 _) (SSet.const (endVertex v)) ≫ H.left)
      (by rw [Category.assoc, Over.w H]; exact lift_fst_assoc _ _ _ |>.trans (Category.id_comp _)) =
        a ≫ d := fun v => hsub.elim _ _
  refine ⟨InfinityCat.pathFibreProduct.ofPath a a H.left (Over.w H)
    (congrArg CommaMorphism.left (he 0)) (congrArg CommaMorphism.left (he 1)), ?_⟩
  let z := InfinityCat.pathFibreProduct.ofPath a a H.left (Over.w H)
    (congrArg CommaMorphism.left (he 0)) (congrArg CommaMorphism.left (he 1))
  have hz : lift (SSet.const (z.left.app _ (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) ≫
      InfinityCat.pathFibreProduct.homotopy d d =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H.left := by
    have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ z.left ▷ Δ[1] =
        lift (SSet.const (z.left.app _ (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) := by
      rw [lift_whiskerRight, SSet.const_comp]
    exact ((congrArg (· ≫ _) h1).symm.trans (Category.assoc _ _ _)).trans
      (whisker_eq _ (InfinityCat.pathFibreProduct.ofPath_homotopy a a H.left (Over.w H)
        (congrArg CommaMorphism.left (he 0)) (congrArg CommaMorphism.left (he 1))))
  have hl := InfinityCat.pathFibreProduct.lift_projections (p g) (p g') hpq
  have hp : ∀ h : G, element (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[1] ⟶ Δ[0]) (𝟙 Δ[1]) ≫
        lift C.hom (snd (Δ[0] : SSet.{u + 1}) Δ[1] ≫ edge h) ≫ snd _ _)) = h := by
    intro h
    rw [lift_snd, lift_snd_assoc, Category.id_comp, edge]
    erw [Equiv.apply_symm_apply]
    rfl
  constructor
  · refine Eq.trans (congrArg element (Eq.trans ?_ (congrArg SSet.yonedaEquiv
      (((reassoc_of% hz) ((InfinityCat.pathFibreProduct.fst t t).left ≫ snd _ _)).trans
        (whisker_eq _ ((reassoc_of% hl.1) (snd _ _))))))) (hp g)
    rfl
  · refine Eq.trans (congrArg element (Eq.trans ?_ (congrArg SSet.yonedaEquiv
      (((reassoc_of% hz) ((InfinityCat.pathFibreProduct.snd t t).left ≫ snd _ _)).trans
        (whisker_eq _ ((reassoc_of% hl.2.1) (snd _ _))))))) (hp g')
    rfl

/-- The classifying space, mapped diagonally to the fibre product with itself over itself. -/
abbrev selfDiagonal (B : SSet.{u + 1}) (G : Type (u + 1)) [Group G] :
    constantFamily B G ⟶
      InfinityCat.pathFibreProduct (𝟙 (constantFamily B G)) (𝟙 (constantFamily B G)) :=
  InfinityCat.pathFibreProduct.lift (𝟙 _) (𝟙 _) rfl

/-- The element of the first path of a loop over itself. -/
def selfLoopElement {B : SSet.{u + 1}} {A : B _⦋0⦌}
    (z : vertexOver A ⟶
      InfinityCat.pathFibreProduct (selfDiagonal B G) (selfDiagonal B G)) : G :=
  element (yonedaEquiv (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
    (z.left ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy _ _ ≫
      (InfinityCat.pathFibreProduct.fst (𝟙 (constantFamily B G)) (𝟙 (constantFamily B G))).left) ≫
    snd _ _))

/-- A loop over itself is determined by the element of its first path. -/
theorem selfLoopElement_injective {B : SSet.{u + 1}} (A : B _⦋0⦌) :
    Function.Injective (selfLoopElement (G := G) (A := A)) := by
  let X := constantFamily B G
  let d : X ⟶ InfinityCat.pathFibreProduct (𝟙 X) (𝟙 X) := selfDiagonal B G
  obtain ⟨hd₁, hd₂, hd₃⟩ := InfinityCat.pathFibreProduct.lift_projections
    (f := 𝟙 X) (g := 𝟙 X) (𝟙 X) (𝟙 X) rfl
  let P : X.left ⟶ nerve (SingleObj G) := snd _ _
  let sec : (Δ[1] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1] :=
    lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have hsec : snd (Δ[0] : SSet.{u + 1}) Δ[1] ≫ sec = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by simp [sec])
  have hX : ∀ a a' : vertexOver A ⟶ X, a = a' := fun a a' =>
    Over.OverMorphism.ext (CartesianMonoidalCategory.hom_ext _ _
      ((Over.w a).trans (Over.w a').symm) (yonedaEquiv.injective (ComposableArrows.ext₀ rfl)))
  let side (E : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X.left) : G := element (yonedaEquiv (sec ≫ E ≫ P))
  let p₁ := (InfinityCat.pathFibreProduct.fst (𝟙 X) (𝟙 X)).left
  let p₂ := (InfinityCat.pathFibreProduct.snd (𝟙 X) (𝟙 X)).left
  let Hd := InfinityCat.pathFibreProduct.homotopy d d
  intro z z' hzz
  let Q (w : vertexOver A ⟶ InfinityCat.pathFibreProduct d d) :
      (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ nerve (SingleObj G) :=
    (sec ≫ w.left ▷ Δ[1] ≫ Hd) ▷ Δ[1] ≫
      InfinityCat.pathFibreProduct.homotopy (𝟙 X) (𝟙 X) ≫ P
  have hends : ∀ w i, ∃ y, (SSet.const (endVertex i) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) ≫
      sec ≫ (w : vertexOver A ⟶ InfinityCat.pathFibreProduct d d).left ▷ Δ[1] ≫ Hd =
        SSet.const y ≫ d.left := by
    intro w i
    let o : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hc : (SSet.const (endVertex i) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) ≫ sec =
        SSet.const o ≫ lift (𝟙 _) (SSet.const (endVertex i)) :=
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [sec])
    rw [reassoc_of% hc]
    fin_cases i
    · refine ⟨(w ≫ InfinityCat.pathFibreProduct.fst d d).left.app _ o, ?_⟩
      rw [← SSet.const_comp o]
      simp only [Over.comp_left, Category.assoc]
      refine whisker_eq _ ?_
      exact (ι₀_comp_assoc _ _).trans
        (whisker_eq _ (InfinityCat.pathFibreProduct.ι₀_homotopy d d))
    · refine ⟨(w ≫ InfinityCat.pathFibreProduct.snd d d).left.app _ o, ?_⟩
      rw [← SSet.const_comp o]
      simp only [Over.comp_left, Category.assoc]
      refine whisker_eq _ ?_
      exact (ι₁_comp_assoc _ _).trans
        (whisker_eq _ (InfinityCat.pathFibreProduct.ι₁_homotopy d d))
  have hQ : ∀ w i, ∃ x, lift (SSet.const (endVertex i)) (𝟙 Δ[1]) ≫ Q w = SSet.const x := by
    intro w i
    obtain ⟨y, hy⟩ := hends w i
    refine ⟨P.app _ y, ?_⟩
    simp only [Q]
    rw [lift_whiskerRight_assoc, hy, ← lift_whiskerRight_assoc, reassoc_of% hd₃,
      lift_fst_assoc]
    simp [SSet.const_comp]
  have h₀ : ∀ w, ι₀ ≫ Q w = sec ≫ w.left ▷ Δ[1] ≫ Hd ≫ p₁ ≫ P := by
    intro w
    simp only [Q]
    rw [ι₀_comp_assoc, reassoc_of% InfinityCat.pathFibreProduct.ι₀_homotopy]
    simp [p₁]
  have h₁ : ∀ w, ι₁ ≫ Q w = sec ≫ w.left ▷ Δ[1] ≫ Hd ≫ p₂ ≫ P := by
    intro w
    simp only [Q]
    rw [ι₁_comp_assoc, reassoc_of% InfinityCat.pathFibreProduct.ι₁_homotopy]
    simp [p₂]
  have eQ : Q z = Q z' := by
    refine square_ext (hQ z) (hQ z') ?_
    rw [h₀, h₀]
    simp only [selfLoopElement, Category.assoc] at hzz
    exact hzz
  have hB : ∀ {W : Over B} (π : InfinityCat.pathFibreProduct (𝟙 X) (𝟙 X) ⟶ W),
      z.left ▷ Δ[1] ≫ Hd ≫ π.left ≫ W.hom = z'.left ▷ Δ[1] ≫ Hd ≫ π.left ≫ W.hom := by
    intro W π
    rw [Over.w π, InfinityCat.pathFibreProduct.homotopy_hom, whiskerRight_fst_assoc,
      whiskerRight_fst_assoc, Over.w z, Over.w z']
  have hcancel : ∀ {W : SSet.{u + 1}} (a b : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ W),
      sec ≫ a = sec ≫ b → a = b := fun a b hab => by
    rw [← Category.id_comp a, ← Category.id_comp b, ← hsec, Category.assoc, Category.assoc, hab]
  refine Over.OverMorphism.ext (InfinityCat.pathFibreProduct.hom_ext
    (congrArg CommaMorphism.left (hX (z ≫ InfinityCat.pathFibreProduct.fst d d)
      (z' ≫ InfinityCat.pathFibreProduct.fst d d)))
    (congrArg CommaMorphism.left (hX (z ≫ InfinityCat.pathFibreProduct.snd d d)
      (z' ≫ InfinityCat.pathFibreProduct.snd d d)))
    (InfinityCat.pathFibreProduct.hom_ext ?_ ?_ ?_))
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ (hcancel _ _ ?_)
    · simp only [Category.assoc]
      exact hB (InfinityCat.pathFibreProduct.fst (𝟙 X) (𝟙 X))
    · simpa only [Category.assoc] using
        (h₀ z).symm.trans ((congrArg (ι₀ ≫ ·) eQ).trans (h₀ z'))
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ (hcancel _ _ ?_)
    · simp only [Category.assoc]
      exact hB (InfinityCat.pathFibreProduct.snd (𝟙 X) (𝟙 X))
    · simpa only [Category.assoc] using
        (h₁ z).symm.trans ((congrArg (ι₁ ≫ ·) eQ).trans (h₁ z'))
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · have hbase : ∀ w : vertexOver A ⟶ InfinityCat.pathFibreProduct d d,
          ((w.left ▷ Δ[1] ≫ Hd) ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy (𝟙 X) (𝟙 X)) ≫
            X.hom = fst _ _ ≫ fst _ _ ≫ (vertexOver A).hom := fun w => by
        rw [Category.assoc, InfinityCat.pathFibreProduct.homotopy_hom, whiskerRight_fst_assoc,
          Category.assoc, InfinityCat.pathFibreProduct.homotopy_hom, whiskerRight_fst_assoc,
          Over.w w]
      exact (hbase z).trans (hbase z').symm
    · have e2 : ∀ w : vertexOver A ⟶ InfinityCat.pathFibreProduct d d,
          (w.left ▷ Δ[1] ≫ Hd) ▷ Δ[1] ≫
            InfinityCat.pathFibreProduct.homotopy (𝟙 X) (𝟙 X) ≫ P =
            snd (Δ[0] : SSet.{u + 1}) Δ[1] ▷ Δ[1] ≫ Q w := by
        intro w
        simp only [Q]
        rw [← comp_whiskerRight_assoc, reassoc_of% hsec]
      simpa only [Category.assoc] using
        (e2 z).trans ((congrArg (_ ≫ ·) eQ).trans (e2 z').symm)

/-- Every element is that of a loop over itself. -/
theorem selfLoopElement_surjective {B : SSet.{u + 1}} (A : B _⦋0⦌) :
    Function.Surjective (selfLoopElement (G := G) (A := A)) := by
  intro g
  let X := constantFamily B G
  let C : Over B := Over.mk (fst (vertexOver A).left Δ[1] ≫ (vertexOver A).hom)
  let q : C ⟶ X := Over.homMk (lift C.hom (snd (Δ[0] : SSet.{u + 1}) Δ[1] ≫ edge g)) (lift_fst _ _)
  let v (i : Fin 2) : vertexOver A ⟶ X :=
    Over.homMk (lift (𝟙 _) (SSet.const (endVertex i)) ≫ q.left)
      (by rw [Category.assoc, Over.w q]; exact lift_fst_assoc _ _ _ |>.trans (Category.id_comp _))
  have hH : (q ≫ selfDiagonal B G).left ≫ (InfinityCat.pathFibreProduct (𝟙 X) (𝟙 X)).hom =
      fst _ _ ≫ (vertexOver A).hom := Over.w (q ≫ selfDiagonal B G)
  let z := InfinityCat.pathFibreProduct.ofPath (f := selfDiagonal B G) (g := selfDiagonal B G)
    (v 0) (v 1) (q ≫ selfDiagonal B G).left hH
    (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
  have hz := InfinityCat.pathFibreProduct.ofPath_homotopy (f := selfDiagonal B G)
    (g := selfDiagonal B G) (v 0) (v 1) (q ≫ selfDiagonal B G).left hH
    (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
  have hd := (InfinityCat.pathFibreProduct.lift_projections
    (f := 𝟙 X) (g := 𝟙 X) (𝟙 X) (𝟙 X) rfl).1
  have hp : z.left ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy _ _ ≫
      (InfinityCat.pathFibreProduct.fst (𝟙 X) (𝟙 X)).left = q.left := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz).trans ?_)
    exact (Category.assoc _ _ _).trans ((whisker_eq _ hd).trans (Category.comp_id _))
  have he : lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) (𝟙 Δ[1]) ≫
      lift C.hom (snd (Δ[0] : SSet.{u + 1}) Δ[1] ≫ edge g) ≫ snd _ _ = edge g := by
    rw [lift_snd, lift_snd_assoc, Category.id_comp]
  have hg : element (yonedaEquiv (edge g)) = g := by
    rw [edge]
    erw [Equiv.apply_symm_apply]
    rfl
  exact ⟨z, ((congrArg (fun E => element (yonedaEquiv
    (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ E ≫ snd _ _))) hp).trans
      ((congrArg (fun E => element (yonedaEquiv E)) he).trans hg))⟩

/-- Over itself the classifying space has one loop for each element. -/
theorem nonempty_loops_over_identity {B : SSet.{u + 1}} (A : B _⦋0⦌) :
    Nonempty ((vertexOver A ⟶
      InfinityCat.pathFibreProduct (selfDiagonal B G) (selfDiagonal B G)) ≃ G) :=
  ⟨Equiv.ofBijective _ ⟨selfLoopElement_injective A, selfLoopElement_surjective A⟩⟩

end classifyingPrestack

end DerivedGeometry

end
