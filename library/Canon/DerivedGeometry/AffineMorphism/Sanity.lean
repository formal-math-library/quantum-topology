import Canon.DerivedGeometry.AffineMorphism
import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.DerivedGeometry.AffineIntersectionCover.Sanity.Witnesses
import Canon.DerivedGeometry.AnimatedAlgebra
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.PrestackFibreProduct.Sanity
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.FurtherTheory.AffineMorphism.Classical
import Mathlib.CategoryTheory.SingleObj
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.Slice

/-!
# Tests for affine morphisms

* `edge_source`, `edge_target`: a point of the fibre product with `y` carries a map from `y` to
  the image of its point.
* `isStronglyInitial_nerve_iff`: for a monotone map of preorders the fibre product with `y` is
  the part over the elements above `y`, and its initial points are the least ones.
* `isAffineMorphism_nerve_iff`: such a map is affine exactly when every `{x | y ≤ f x}` has a
  least element, so the successor on `ℕ` is, while a constant map to `ℕ` and the map `ℤ ⟶ pt`
  are not.
* `isAffineMorphism_of_isIso`, `hasAffineDiagonal_terminal`: isomorphisms are affine and the
  terminal prestack over animated algebras has affine diagonal.
* `exists_upperBound_of_hasAffineDiagonal`: with an affine diagonal any two points over one
  algebra map to a common point, so two points over the terminal base have no affine diagonal.

Prestacks over animated algebras.

* `isAffinePrestack_iff_equivalent_spec`: a prestack has an initial point exactly when it is
  equivalent to some `Spec A` over animated algebras.
* `isAffineMorphism_iff_forall_affine`: a map given by a left fibration is affine exactly when
  its fibre product with every map from an affine prestack is affine.
* `isAffineMorphism_comp`, `isAffineMorphism_baseChange`: composition and base change.
* `isAffineMorphism_spec_ground`, `isAffineMorphism_spec`, `isAffineMorphism_of_affine`, `hasAffineDiagonal_spec`,
  `hasAffineDiagonal_product`: affine prestacks; `not_isAffineMorphism_twoPoints`,
  `not_hasAffineDiagonal_twoCopies`: two disjoint copies of the point.

Classical prestacks.

* `isAffineMorphism_classical_iff`, `hasAffineDiagonal_classical_iff`: fibres, respectively
  equalisers of two points, are representable.
* `isAffineMorphism_mapOfAffines`, `isAffineMorphism_openEmbedding`: affine maps; the embedding of
  the punctured plane (`not_isAffineMorphism_puncturedPlaneι`) is not.
* `hasAffineDiagonal_puncturedPlane`, `not_isAffineMorphism_puncturedPlane`: a separated scheme
  that is not affine; `hasAffineDiagonal_addClassifying`, `not_isAffineMorphism_addClassifying`:
  the classifying prestack of the additive group.
* `not_hasAffineDiagonal_doubledPlane`: the plane with doubled origin.
-/


namespace DerivedGeometry.AffineMorphismSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

universe v u

variable {X Y B : SSet.{u}}

noncomputable section

/-- The map carried by a point of the fibre product starts at `y`. -/
theorem edge_source (f : X ⟶ Y) (y : Y _⦋0⦌) (p : (pointFibreProduct f y : SSet.{u}) _⦋0⦌) :
    Y.δ 1 (pointFibreProduct.edge p) = y := by
  have h := congrFun (congrArg (fun r : (Δ[0] ⊗ Δ[0] : SSet.{u}) ⟶ Y ↦
    (r.app (op ⦋0⦌) : _ → _)) p.1.2.2.1)
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
  refine Eq.trans (δ_one_yonedaEquiv _) (Eq.trans ?_ (h.trans (const_app_zero y _)))
  exact congrArg (p.1.2.1.1.app _) (Prod.ext (Prod.ext (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))
    (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))) rfl)

/-- The map carried by a point `x` of the fibre product ends at `f x`. -/
theorem edge_target (f : X ⟶ Y) (y : Y _⦋0⦌) (p : (pointFibreProduct f y : SSet.{u}) _⦋0⦌) :
    Y.δ 0 (pointFibreProduct.edge p) = f.app _ p.1.1 := by
  have h := congrFun (congrArg (fun r : (Δ[0] ⊗ Δ[0] : SSet.{u}) ⟶ Y ↦
    (r.app (op ⦋0⦌) : _ → _)) p.1.2.2.2)
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
  refine Eq.trans (δ_zero_yonedaEquiv _) (Eq.trans ?_ (h.trans ?_))
  · exact congrArg (p.1.2.1.1.app _) (Prod.ext (Prod.ext (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))
      (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))) rfl)
  · exact ((congrArg (fun r : (Δ[0] : SSet.{u}) ⟶ Y ↦ r.app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)) (InfinityCat.altSlice.snd_eq_const p.1.2)).trans
        (const_app_zero _ _)).trans p.2.symm

section Preorder

variable {P Q : Type u} [Preorder P] [Preorder Q] (f : nerve Q ⟶ nerve P) (y : P)

/-- The map of elements given by a map of nerves. -/
abbrev objMap (x : Q) : P :=
  nerveEquiv (f.app (op ⦋0⦌) (show (nerve Q) _⦋0⦌ from nerveEquiv.symm x))

omit [Preorder Q] in
/-- The constant map at the vertex of `y` has the value `y`. -/
theorem nerveEquiv_const_vertex (k : (Δ[0] : SSet.{u}) _⦋0⦌) :
    nerveEquiv ((const (nerveEquiv.symm y) : Δ[0] ⟶ nerve P).app _ k) = y :=
  (congrArg nerveEquiv (const_app_zero (Y := nerve P) (nerveEquiv.symm y) k)).trans
    (nerveEquiv.apply_symm_apply y)

/-- The element of `Q` under a point of the fibre product. -/
def point (c : (pointFibreProduct f (nerveEquiv.symm y) : SSet.{u}) _⦋0⦌) : Q :=
  nerveEquiv c.1.1

/-- A point of the fibre product lies over an element above `y`. -/
theorem le_point (c : (pointFibreProduct f (nerveEquiv.symm y) : SSet.{u}) _⦋0⦌) :
    y ≤ objMap f (point f y c) := by
  have h := InfinityCat.altSlice.nerve_le_proj c.1.2 (stdSimplex.obj₀Equiv.symm 0)
  refine (le_of_eq (nerveEquiv_const_vertex y _).symm).trans (h.trans (le_of_eq ?_))
  refine congrArg nerveEquiv (c.2.symm.trans (congrArg (f.app _) ?_))
  exact (nerveEquiv.symm_apply_apply _).symm

/-- Every element above `y` is under a point of the fibre product. -/
theorem exists_point (x : Q) (hx : y ≤ objMap f x) :
    ∃ c, point f y c = x := by
  obtain ⟨s, hs⟩ := InfinityCat.altSlice.nerve_exists_vertex
    (p := (const (nerveEquiv.symm y) : Δ[0] ⟶ nerve P)) (objMap f x)
    (fun k ↦ (le_of_eq (nerveEquiv_const_vertex y k)).trans hx)
  exact ⟨⟨(nerveEquiv.symm x, s), ((congrArg _ rfl).trans (nerveEquiv.symm_apply_apply _).symm).trans
    hs.symm⟩, nerveEquiv.apply_symm_apply x⟩

/-- A simplex of the fibre product is determined by its simplex of `Q`. -/
theorem pointFibreProduct_ext {n : SimplexCategoryᵒᵖ}
    {a b : (pointFibreProduct f (nerveEquiv.symm y) : SSet.{u}).obj n} (h : a.1.1 = b.1.1) :
    a = b :=
  Subtype.ext (Prod.ext h (InfinityCat.altSlice.nerve_obj_ext (yonedaEquiv.injective
    (a.2.symm.trans ((congrArg (f.app n) h).trans b.2)))))

/-- The initial points of the fibre product with `y` are those over least elements above `y`. -/
theorem isStronglyInitial_nerve_iff
    (c : (pointFibreProduct f (nerveEquiv.symm y) : SSet.{u}) _⦋0⦌) :
    InfinityCat.IsStronglyInitial c ↔
      ∀ x : Q, y ≤ objMap f x → point f y c ≤ x := by
  let pr : (pointFibreProduct f (nerveEquiv.symm y) : SSet.{u}) ⟶ nerve Q :=
    (pointFibreProduct f (nerveEquiv.symm y)).ι ≫ fst _ _
  constructor
  · intro hc x hx
    obtain ⟨d, rfl⟩ := exists_point f y x hx
    obtain ⟨σ, h₀, h₁⟩ := InfinityCat.exists_boundary_one c d
    obtain ⟨e⟩ := (InfinityCat.boundary_one_extension_iff σ).1 (hc 0 σ h₀)
    rw [h₀, h₁] at e
    have h := InfinityCat.nerve_le_of_edge pr e.edge
    rwa [e.src_eq, e.tgt_eq] at h
  · intro hc n σ hσ
    have hext : ∃ τ' : Δ[n + 1] ⟶ nerve Q, ∂Δ[n + 1].ι ≫ τ' = σ ≫ pr := by
      obtain _ | n := n
      · rw [InfinityCat.nerve_preorder_boundary_one_extension_iff]
        have h := hc _ (le_point f y (σ.app _ (InfinityCat.boundaryVertex 0 1)))
        rw [← hσ] at h
        exact h
      · exact InfinityCat.nerve_preorder_boundary_extension n _
    obtain ⟨τ', hτ'⟩ := hext
    obtain ⟨S, hS⟩ := InfinityCat.altSlice.nerve_exists_obj
      (p := (const (nerveEquiv.symm y) : Δ[0] ⟶ nerve P)) (n := op ⦋n + 1⦌) (τ' ≫ f)
      (fun k a ↦ by
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
        have h : τ'.app _ (stdSimplex.obj₀Equiv.symm i) =
            pr.app _ (σ.app _ (InfinityCat.boundaryVertex n i)) :=
          congrFun (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ nerve Q ↦
            (φ.app (op ⦋0⦌) : _ → _)) hτ') (InfinityCat.boundaryVertex n i)
        refine (le_of_eq (nerveEquiv_const_vertex y k)).trans ?_
        change y ≤ nerveEquiv (f.app _ (τ'.app _ (stdSimplex.obj₀Equiv.symm i)))
        rw [h]
        exact (le_point f y (σ.app _ (InfinityCat.boundaryVertex n i))).trans (le_of_eq
          (congrArg (fun z : (nerve Q) _⦋0⦌ ↦ nerveEquiv (f.app (op ⦋0⦌) z))
            (nerveEquiv.symm_apply_apply _))))
    refine ⟨yonedaEquiv.symm ⟨(yonedaEquiv τ', S), ?_⟩, ?_⟩
    · change f.app _ (yonedaEquiv τ') = yonedaEquiv S.1.2
      rw [hS, SSet.yonedaEquiv_comp]
    · refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun b ↦
        pointFibreProduct_ext f y ?_)
      refine Eq.trans ?_ (congrFun (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ nerve Q ↦
        (φ.app m : _ → _)) hτ') b)
      exact congrFun (congrArg (fun φ : Δ[n + 1] ⟶ nerve Q ↦ (φ.app m : _ → _))
        (yonedaEquiv.symm_apply_apply τ')) (b.1 : Δ[n + 1].obj m)

/-- A monotone map is affine exactly when for every `y` some least `x` has `y ≤ f x`. -/
theorem isAffineMorphism_nerve_iff :
    IsAffineMorphism f ↔ ∀ y : P, ∃ x : Q, y ≤ objMap f x ∧
      ∀ x' : Q, y ≤ objMap f x' → x ≤ x' := by
  constructor
  · intro h y
    obtain ⟨c, hc⟩ := h (nerveEquiv.symm y)
    exact ⟨point f y c, le_point f y c, (isStronglyInitial_nerve_iff f y c).1 hc⟩
  · intro h v
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective v
    obtain ⟨x, hx, hx'⟩ := h y
    obtain ⟨c, rfl⟩ := exists_point f y x hx
    exact ⟨c, (isStronglyInitial_nerve_iff f y c).2 hx'⟩

end Preorder

/-- An isomorphism is affine: its fibre product with a point is the slice under that point. -/
theorem isAffineMorphism_of_isIso [Quasicategory Y] (f : X ⟶ Y) [IsIso f] : IsAffineMorphism f := by
  intro y
  have : IsIso ((pointFibreProduct f y).ι ≫ snd _ _) := by
    have hf : ∀ n, Function.Bijective (f.app n) := fun n ↦ by
      rw [← isIso_iff_bijective]
      infer_instance
    have : ∀ n, IsIso (((pointFibreProduct f y).ι ≫ snd _ _).app n) := fun n ↦ by
      rw [isIso_iff_bijective]
      refine ⟨fun a b h ↦ ?_, fun s ↦ ?_⟩
      · change a.1.2 = b.1.2 at h
        exact Subtype.ext (Prod.ext ((hf n).1 (a.2.trans ((congrArg _ h).trans b.2.symm))) h)
      · obtain ⟨x, hx⟩ := (hf n).2 ((altSlice.forget _).app n s)
        exact ⟨⟨(x, s), hx⟩, rfl⟩
    exact NatIso.isIso_of_isIso_app _
  let e := altSlice.coconeVertexOf (p := (const y : (Δ[0] : SSet.{u}) ⟶ Y)) (const y) y
    (comp_const _ _) (comp_const _ _)
  obtain ⟨c, hc⟩ := ((isIso_iff_bijective (((pointFibreProduct f y).ι ≫ snd _ _).app
    (op ⦋0⦌))).1 inferInstance).2 e
  refine ⟨c, (isStronglyInitial_app_iff_of_isIso ((pointFibreProduct f y).ι ≫ snd _ _) c).1 ?_⟩
  rw [hc]
  exact HomInitial.isStronglyInitial_identity y

/-- The terminal prestack over animated algebras has affine diagonal. -/
theorem hasAffineDiagonal_terminal (k : Type u) [CommRing k] :
    HasAffineDiagonal (𝟙 (animatedAlgebras k)) := by
  have : ∀ n, IsIso ((diagonal (𝟙 (animatedAlgebras k))).app n) := fun n ↦ by
    rw [isIso_iff_bijective]
    exact ⟨fun a b h ↦ congrArg (fun p ↦ p.1.1) h,
      fun p ↦ ⟨p.1.1, Subtype.ext (Prod.ext rfl p.2)⟩⟩
  have := NatIso.isIso_of_isIso_app (diagonal (𝟙 (animatedAlgebras k)))
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory (animatedAlgebras k) := by
    unfold animatedAlgebras
    infer_instance
  have : Quasicategory (fibreProduct (𝟙 (animatedAlgebras k)) (𝟙 _) : SSet.{u + 1}) := by
    constructor
    intro n i σ h0 hn
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h0 hn (σ ≫ inv (diagonal (𝟙 (animatedAlgebras k))))
    exact ⟨τ ≫ diagonal _, by rw [← Category.assoc, ← hτ, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]⟩
  exact isAffineMorphism_of_isIso _

/-- The successor of the natural numbers is affine. -/
theorem isAffineMorphism_succ : IsAffineMorphism
    (nerveMap ((show Monotone (fun n : ℕ ↦ n + 1) from fun _ _ h ↦ Nat.succ_le_succ h).functor) :
      nerve ℕ ⟶ nerve ℕ) := by
  rw [isAffineMorphism_nerve_iff]
  intro y
  refine ⟨y - 1, ?_, fun x hx ↦ ?_⟩
  · change y ≤ y - 1 + 1
    omega
  · change y ≤ x + 1 at hx
    omega

/-- A constant map is not affine: nothing lies over an element above its value. -/
theorem not_isAffineMorphism_const : ¬IsAffineMorphism
    (nerveMap ((show Monotone (fun _ : ℕ ↦ 0) from fun _ _ _ ↦ le_rfl).functor) :
      nerve ℕ ⟶ nerve ℕ) := by
  rw [isAffineMorphism_nerve_iff]
  intro h
  obtain ⟨x, hx, -⟩ := h 1
  change (1 : ℕ) ≤ 0 at hx
  omega

/-- The map `ℤ ⟶ pt` is not affine, though every fibre product has points. -/
theorem not_isAffineMorphism_int : ¬IsAffineMorphism
    (nerveMap ((show Monotone (fun _ : ℤ ↦ PUnit.unit) from fun _ _ _ ↦ le_rfl).functor) :
      nerve ℤ ⟶ nerve PUnit) := by
  rw [isAffineMorphism_nerve_iff]
  intro h
  obtain ⟨x, -, hx⟩ := h PUnit.unit
  have := hx (x - 1) (le_refl _)
  omega

/-- With an affine diagonal, two points over one algebra have maps to a common point. -/
theorem exists_upperBound_of_hasAffineDiagonal {q : Y ⟶ B} (hq : HasAffineDiagonal q)
    (a b : Y _⦋0⦌) (hab : q.app _ a = q.app _ b) :
    ∃ z : Y _⦋0⦌, Nonempty (Edge a z) ∧ Nonempty (Edge b z) := by
  obtain ⟨c, -⟩ := hq ⟨(a, b), hab⟩
  exact ⟨c.1.1,
    ⟨Edge.mk (pointFibreProduct.edge c).1.1
      (congrArg (fun p ↦ p.1.1) (edge_source (diagonal q) ⟨(a, b), hab⟩ c))
      (congrArg (fun p ↦ p.1.1) (edge_target (diagonal q) ⟨(a, b), hab⟩ c))⟩,
    ⟨Edge.mk (pointFibreProduct.edge c).1.2
      (congrArg (fun p ↦ p.1.2) (edge_source (diagonal q) ⟨(a, b), hab⟩ c))
      (congrArg (fun p ↦ p.1.2) (edge_target (diagonal q) ⟨(a, b), hab⟩ c))⟩⟩

/-- The type of two incomparable points. -/
def TwoPoints : Type :=
  Bool

/-- Two points, comparable only to themselves. -/
local instance : Preorder TwoPoints where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans

/-- Two incomparable points over the terminal base: the diagonal is not affine. -/
theorem not_hasAffineDiagonal_two :
    ¬HasAffineDiagonal (nerveMap ((show Monotone (fun _ : TwoPoints ↦ PUnit.unit) from
      fun _ _ _ ↦ le_rfl).functor) : nerve TwoPoints ⟶ nerve PUnit) := by
  intro h
  obtain ⟨z, ⟨e⟩, ⟨e'⟩⟩ := exists_upperBound_of_hasAffineDiagonal h
    (nerveEquiv.symm (false : TwoPoints)) (nerveEquiv.symm (true : TwoPoints))
    (nerveEquiv.injective (Subsingleton.elim _ _))
  have h₁ := nerve_le_of_edge (𝟙 (nerve TwoPoints)) e.edge
  have h₂ := nerve_le_of_edge (𝟙 (nerve TwoPoints)) e'.edge
  rw [e.src_eq, e.tgt_eq] at h₁
  rw [e'.src_eq, e'.tgt_eq] at h₂
  exact Bool.false_ne_true ((show (false : TwoPoints) = _ from h₁).trans
    (show (true : TwoPoints) = _ from h₂).symm)

/-- The identity has affine diagonal: no point of another algebra occurs in the product over
the base. -/
theorem hasAffineDiagonal_id [Quasicategory Y] : HasAffineDiagonal (𝟙 Y) := by
  have : ∀ n, IsIso ((diagonal (𝟙 Y)).app n) := fun n ↦ (isIso_iff_bijective _).2
    ⟨fun a b h ↦ congrArg (fun p ↦ p.1.1) h, fun p ↦ ⟨p.1.1, Subtype.ext (Prod.ext rfl p.2)⟩⟩
  have := NatIso.isIso_of_isIso_app (diagonal (𝟙 Y))
  have : Quasicategory (fibreProduct (𝟙 Y) (𝟙 Y) : SSet.{u}) :=
    quasicategory_of_iso (asIso (diagonal (𝟙 Y)))
  exact isAffineMorphism_of_isIso _

/-- The empty open part of a nonempty prestack is not affine: its fibre products have no
point, while `Spec` of an algebra has its identity point. -/
theorem not_isAffineMorphism_of_isEmpty (f : X ⟶ Y) [IsEmpty (X _⦋0⦌)] (y : Y _⦋0⦌) :
    ¬IsAffineMorphism f := fun h ↦ by
  obtain ⟨c, -⟩ := h y
  exact isEmptyElim c.1.1

/-- A prestack without points has affine diagonal, though it is not affine. -/
theorem hasAffineDiagonal_of_isEmpty (q : Y ⟶ B) [IsEmpty (Y _⦋0⦌)] : HasAffineDiagonal q :=
  fun y ↦ isEmptyElim y.1.1

/-- The classifying space of a monoid with two elements is not affine over the point: its only
point has an edge to every point, but not an initial one. -/
theorem not_isAffineMorphism_singleObj : ¬IsAffineMorphism
    (nerveMap ((Functor.const (SingleObj ℕ)).obj PUnit.unit) :
      nerve (SingleObj ℕ) ⟶ nerve PUnit.{1}) := by
  rw [FurtherTheory.AffineMorphism.isAffineMorphism_nerveMap_iff]
  intro h
  obtain ⟨z, η, hη⟩ := h PUnit.unit
  exact Nat.zero_ne_one ((hη z).1 (Subsingleton.elim
    (η ≫ ((Functor.const (SingleObj ℕ)).obj PUnit.unit).map (show z ⟶ z from (0 : ℕ)))
    (η ≫ ((Functor.const (SingleObj ℕ)).obj PUnit.unit).map
      (show z ⟶ z from (1 : ℕ)))))

section Prestacks

open Limits

variable {k : Type u} [CommRing k]

/-- The convention read back: a prestack has an initial point exactly when it is equivalent over
animated algebras to `Spec A` for some `A`. -/
theorem isAffinePrestack_iff_equivalent_spec (S : Prestack k) :
    (∃ s : S.points _⦋0⦌, IsStronglyInitial s) ↔
      ∃ (A : (animatedAlgebras k) _⦋0⦌) (T : SSet.{u + 1}) (a : T ⟶ S.points)
        (b : T ⟶ (Prestack.Spec A).points),
        SSet.trivialFibrations a ∧ SSet.trivialFibrations b ∧
          a ≫ S.proj = b ≫ (Prestack.Spec A).proj := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations S.property
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨S.proj.app _ s, _, altSlice.forget (SSet.const s : Δ[0] ⟶ S.points),
      altSlice.postcomp S.proj (SSet.const_comp _ _),
      HomInitial.trivialFibrations_forget hs.isHomInitial,
      altSlice.trivialFibrations_postcomp_vertex S.property _ _,
      (altSlice.postcomp_forget _ _).symm⟩
  · rintro ⟨A, T, a, b, ha, hb, -⟩
    exact (exists_isStronglyInitial_iff_of_trivialFibration ha).1
      ((exists_isStronglyInitial_iff_of_trivialFibration hb).2
        ⟨_, AffineOpenPoints.isStronglyInitial_identityPoint A⟩)

/-- The definition in the source: a map of prestacks, presented by a left fibration, is affine
exactly when its fibre product with every map from an affine prestack is affine. -/
theorem isAffineMorphism_iff_forall_affine {X Y : Prestack k} (f : X ⟶ Y)
    (hf : leftFibrations (Prestack.Hom.points f)) :
    IsAffineMorphism (Prestack.Hom.points f) ↔
      ∀ (S : Prestack k), (∃ s : S.points _⦋0⦌, IsStronglyInitial s) → ∀ g : S ⟶ Y,
        ∃ v : (pullback (Prestack.Hom.points g) (Prestack.Hom.points f) : SSet.{u + 1}) _⦋0⦌,
          IsStronglyInitial v := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  constructor
  · rintro h S ⟨s, hs⟩ g
    have := quasicategory_of_leftFibrations S.property
    have hsq := (IsPullback.of_hasPullback (Prestack.Hom.points g) (Prestack.Hom.points f)).flip
    have hbc := h.of_isPullback_over hf Y.property
      (by rw [Prestack.Hom.points_proj]; exact S.property) hsq
    exact (exists_isStronglyInitial_iff_of_iso
      (asIso (pullback.snd (𝟙 S.points)
        (pullback.fst (Prestack.Hom.points g) (Prestack.Hom.points f))))).1
      (hbc.exists_isStronglyInitial_pullback
        (MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _) hs)
  · intro h
    refine isAffineMorphism_iff_forall_underObjects.2 fun y ↦ ?_
    obtain ⟨s, hs, hsy⟩ := exists_slice_vertex y
    have hl := altSlice.leftFibrations_forget (SSet.const y : Δ[0] ⟶ Y.points)
    let S : Prestack k :=
      ⟨Over.mk (altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points) ≫ Y.proj),
        MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hl Y.property⟩
    rw [← hsy, ← exists_isStronglyInitial_pullback_iff hl hs]
    exact h S ⟨s, hs⟩ (ObjectProperty.homMk (Over.homMk (altSlice.forget _) rfl))

/-- Affine morphisms compose. -/
theorem isAffineMorphism_comp {Z : SSet.{u}} [Quasicategory Y] [Quasicategory Z] {f : X ⟶ Y}
    {g : Y ⟶ Z} (hf : IsAffineMorphism f) (hg : IsAffineMorphism g) : IsAffineMorphism (f ≫ g) :=
  hf.comp hg

/-- Affine morphisms are stable under base change along left fibrations, and affine left
fibrations along every map of prestacks. -/
theorem isAffineMorphism_baseChange [Quasicategory B] {W A Q : SSet.{u}} {e : X ⟶ W} {G : A ⟶ W}
    {p : W ⟶ B} {G' : Q ⟶ X} {e' : Q ⟶ A} (he : IsAffineMorphism e) (hp : leftFibrations p)
    (hGp : leftFibrations (G ≫ p)) (hQ : IsPullback G' e' e G)
    (h : leftFibrations e ∨ leftFibrations G) : IsAffineMorphism e' := by
  obtain hel | hG := h
  · exact he.of_isPullback_over hel hp hGp hQ
  · have := quasicategory_of_leftFibrations hp
    have := quasicategory_of_leftFibrations hGp
    exact he.of_isPullback hQ hG

/-- `Spec k` is affine over the point, the ground ring being the initial animated algebra. -/
theorem isAffineMorphism_spec_ground :
    IsAffineMorphism (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) k)).proj := by
  have := animatedAlgebras.quasicategory k
  exact isAffineMorphism_of_trivialFibrations
    (HomInitial.trivialFibrations_forget animatedAlgebras.isStronglyInitial_ofAlgebra.isHomInitial)

section Pushouts

variable (hpush : InfinityCat.HasColimitsOfShape
  (pushout InfinityCat.intervalZero.{u + 1} InfinityCat.intervalZero.{u + 1}) (animatedAlgebras k))

include hpush

/-- As animated algebras have pushouts, a hypothesis here, a map of affine prestacks is affine. -/
theorem isAffineMorphism_of_affine {X Y : Prestack k} (f : X ⟶ Y)
    (hX : ∃ x : X.points _⦋0⦌, IsStronglyInitial x)
    (hY : ∃ y : Y.points _⦋0⦌, IsStronglyInitial y) :
    IsAffineMorphism (Prestack.Hom.points f) := by
  have := animatedAlgebras.quasicategory k
  exact isAffineMorphism_of_isStronglyInitial hpush _ Y.property
    (by rw [Prestack.Hom.points_proj]; exact X.property) hX hY

/-- So every `Spec A` is affine over the point. -/
theorem isAffineMorphism_spec (A : (animatedAlgebras k) _⦋0⦌) :
    IsAffineMorphism (Prestack.Spec A).proj := by
  have := animatedAlgebras.quasicategory k
  exact isAffineMorphism_of_isStronglyInitial hpush _
    (q := 𝟙 _) (MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _)
    (by rw [Category.comp_id]; exact (Prestack.Spec A).property)
    ⟨_, AffineOpenPoints.isStronglyInitial_identityPoint A⟩
    ⟨_, animatedAlgebras.isStronglyInitial_ofAlgebra⟩

/-- So every `Spec A` has affine diagonal. -/
theorem hasAffineDiagonal_spec (A : (animatedAlgebras k) _⦋0⦌) :
    HasAffineDiagonal (Prestack.Spec A).proj := by
  have := animatedAlgebras.quasicategory k
  exact (hasAffineDiagonal_iff (Prestack.Spec A).property).2
    (isAffineMorphism_diagonal_of_affine hpush
      (MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _)
      (Prestack.Spec A).property (isAffineMorphism_spec hpush A))

end Pushouts

/-- Affine diagonals pass to products over the base. -/
theorem hasAffineDiagonal_product [Quasicategory B] {U : SSet.{u}} {p : X ⟶ B} {q : U ⟶ B}
    (hp : leftFibrations p) (hq : leftFibrations q) (hX : HasAffineDiagonal p)
    (hU : HasAffineDiagonal q) : HasAffineDiagonal (pullback.fst p q ≫ p) :=
  hX.pullback hp hq hU

/-- The index of the copy of a point of two copies of the point. -/
def twoPointsIndex (k : Type u) [CommRing k] :
    (Prestack.PrestackFibreProductSanity.twoPoints k).points ⟶ nerve (Discrete (ULift.{u + 1} Bool)) :=
  pullback.snd _ _

/-- The point over `A` in the copy `b`. -/
def twoPointsPoint (A : (animatedAlgebras k) _⦋0⦌) (b : Bool) :
    (Prestack.PrestackFibreProductSanity.twoPoints k).points _⦋0⦌ :=
  (Prestack.Hom.points (Prestack.PrestackFibreProductSanity.sect k b)).app _ A

/-- An edge between points of two copies stays in one copy. -/
theorem twoPoints_no_common_edge (A : (animatedAlgebras k) _⦋0⦌)
    (z : (Prestack.PrestackFibreProductSanity.twoPoints k).points _⦋0⦌) :
    ¬∀ b, Nonempty (Edge (twoPointsPoint A b) z) ∨ Nonempty (Edge z (twoPointsPoint A b)) := by
  intro h
  have hπ (b : Bool) : (twoPointsIndex k).app _ (twoPointsPoint A b) =
      nerveEquiv.symm (Discrete.mk (ULift.up b)) := by
    refine (congrArg (fun φ : (Prestack.point k).points ⟶
        nerve (Discrete (ULift.{u + 1} Bool)) ↦ φ.app (op ⦋0⦌) A)
      (pullback.lift_snd _ _ _)).trans ?_
    exact InfinityCat.const_app_zero _ A
  have hb : ∀ b, (ULift.up b : ULift.{u + 1} Bool) =
      (nerveEquiv ((twoPointsIndex k).app _ z)).as := fun b ↦ by
    refine (congrArg (fun w ↦ (nerveEquiv w).as) (hπ b)).symm.trans ?_
    obtain ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ := h b
    · exact Discrete.eq_of_hom (nerve.homEquiv (e.map (twoPointsIndex k)))
    · exact (Discrete.eq_of_hom (nerve.homEquiv (e.map (twoPointsIndex k)))).symm
  exact Bool.false_ne_true (congrArg ULift.down ((hb false).trans (hb true).symm))

/-- Two disjoint copies of the point are not affine over the point. -/
theorem not_isAffineMorphism_twoPoints :
    ¬IsAffineMorphism (Prestack.PrestackFibreProductSanity.twoPoints k).proj := by
  intro h
  have := animatedAlgebras.quasicategory k
  let o : (animatedAlgebras k) _⦋0⦌ := animatedAlgebras.ofAlgebra k
  have ho : IsStronglyInitial o := animatedAlgebras.isStronglyInitial_ofAlgebra
  obtain ⟨v, hv⟩ := (exists_isStronglyInitial_iff_of_iso
    (asIso (pullback.snd (𝟙 (animatedAlgebras k))
      (Prestack.PrestackFibreProductSanity.twoPoints k).proj))).1
    (h.exists_isStronglyInitial_pullback
      (MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _) ho)
  exact twoPoints_no_common_edge o v fun b ↦ Or.inr (hv.nonempty_edge _)

/-- Two disjoint copies of the point have no affine diagonal. -/
theorem not_hasAffineDiagonal_twoCopies :
    ¬HasAffineDiagonal (Prestack.PrestackFibreProductSanity.twoPoints k).proj := by
  intro h
  let o : (animatedAlgebras k) _⦋0⦌ := animatedAlgebras.ofAlgebra k
  have hp (b : Bool) : (Prestack.PrestackFibreProductSanity.twoPoints k).proj.app _ (twoPointsPoint o b) =
      o :=
    congrArg (fun φ : (Prestack.point k).points ⟶ animatedAlgebras k ↦ φ.app (op ⦋0⦌) o)
      (Over.w (Prestack.PrestackFibreProductSanity.sect k b).hom)
  obtain ⟨z, he, he'⟩ := exists_upperBound_of_hasAffineDiagonal h (twoPointsPoint o false)
    (twoPointsPoint o true) ((hp false).trans (hp true).symm)
  exact twoPoints_no_common_edge o z fun b ↦ Or.inl (by cases b <;> assumption)

end Prestacks

/-! ### Classical prestacks -/

section Classical

open Limits FurtherTheory.AffineMorphism AffineIntersectionCoverTests

variable {C : Type u} [Category.{v} C]

/-- For classical prestacks in sets a morphism is affine exactly when each fibre over a point is
representable. -/
theorem isAffineMorphism_classical_iff {F G : C ⥤ Type u} (α : F ⟶ G) :
    IsAffineMorphism (nerveMap (CategoryOfElements.map α)) ↔
      ∀ (b : C) (y : G.obj b), ∃ (c : C) (x : F.obj c) (g : b ⟶ c),
        G.map g y = α.app c x ∧ ∀ (d : C) (x' : F.obj d) (h : b ⟶ d), G.map h y = α.app d x' →
          ∃! χ : c ⟶ d, F.map χ x = x' ∧ g ≫ χ = h :=
  isAffineMorphism_nerveMap_map_iff α

/-- For classical prestacks in sets the diagonal is affine exactly when the locus at which two
points agree is representable. -/
theorem hasAffineDiagonal_classical_iff (F : C ⥤ Type u) :
    HasAffineDiagonal (nerveMap (CategoryOfElements.π F)) ↔
      ∀ (b : C) (x y : F.obj b), ∃ (c : C) (g : b ⟶ c), F.map g x = F.map g y ∧
        ∀ (d : C) (h : b ⟶ d), F.map h x = F.map h y → ∃! χ : c ⟶ d, g ≫ χ = h :=
  hasAffineDiagonal_nerveMap_π_iff F

/-- Maps of affine schemes are affine. -/
theorem isAffineMorphism_mapOfAffines {k : Type u} [CommRing k] {R R' : CommAlgCat.{u} k}
    (φ : R ⟶ R') : IsAffineMorphism (nerveMap (CategoryOfElements.map (FurtherTheory.AffineMorphism.pointsMap φ))) :=
  isAffineMorphism_pointsMap φ

/-- A principal open embedding is affine. -/
theorem isAffineMorphism_openEmbedding {k : Type u} [CommRing k] (R : CommAlgCat.{u} k) (r : R) :
    IsAffineMorphism (nerveMap (CategoryOfElements.map (principalOpenι R r))) :=
  isAffineMorphism_principalOpenι R r

/-- Affine schemes have affine diagonal. -/
theorem hasAffineDiagonal_affineScheme {k : Type u} [CommRing k] (R : CommAlgCat.{u} k) :
    HasAffineDiagonal (nerveMap (CategoryOfElements.π (points R))) :=
  hasAffineDiagonal_points R

/-- The classifying prestack of the additive group, a quotient of the point, has affine
diagonal. -/
theorem hasAffineDiagonal_addClassifying (k : Type u) [CommRing k] :
    HasAffineDiagonal (nerveMap (AddClassifying.forget k)) :=
  AddClassifying.hasAffineDiagonal_forget

/-- It is not affine. -/
theorem not_isAffineMorphism_addClassifying (k : Type u) [CommRing k] [Nontrivial k] :
    ¬IsAffineMorphism (nerveMap (AddClassifying.forget k)) :=
  AddClassifying.not_isAffineMorphism_forget

/-- No point of the punctured plane is universal. -/
theorem isEmpty_isInitial_planePoint (z : PlanePoint) : IsEmpty (IsInitial z) := by
  refine ⟨fun hz ↦ not_isAffineSubprestack_puncturedPlane ?_⟩
  obtain ⟨τ, hτ⟩ := isAffineSubprestack_nerveVertices (C := PlanePoint) (fun _ ↦ True)
    ⟨z, trivial⟩ (IsInitial.ofUniqueHom (fun w ↦ ObjectProperty.homMk (hz.to w.obj))
      fun w m ↦ ObjectProperty.hom_ext _ (hz.hom_ext _ _))
  exact (Set.eq_univ_of_forall (s := InfinityCat.nerveVertices (fun _ : PlanePoint ↦ True))
    fun _ ↦ trivial) ▸ ⟨τ, hτ⟩

/-- Being away from the origin is kept along maps. -/
theorem awayFromOrigin_comp {A A' : CommAlgCat.{0} ℚ} (φ : plane ⟶ A)
    (h : awayFromOrigin (Under.mk φ)) (f : A ⟶ A') : awayFromOrigin (Under.mk (φ ≫ f)) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨f.hom a, f.hom b, ?_⟩
  exact ((congrArg₂ (· + ·) (map_mul f.hom _ _) (map_mul f.hom _ _)).symm.trans
    (map_add f.hom _ _).symm).trans ((congrArg f.hom hab).trans (map_one f.hom))

/-- The origin is in the plane. -/
theorem not_awayFromOrigin_id : ¬awayFromOrigin (Under.mk (𝟙 plane)) := by
  rintro ⟨a, b, h⟩
  exact zero_ne_one (α := ℚ) (by
    simpa using congrArg (MvPolynomial.constantCoeff (σ := Fin 2) (R := ℚ))
      (show (show MvPolynomial (Fin 2) ℚ from a) * MvPolynomial.X 0 +
        (show MvPolynomial (Fin 2) ℚ from b) * MvPolynomial.X 1 = 1 from h))

/-- The punctured plane, as a presheaf on algebras. -/
def punctured : CommAlgCat.{0} ℚ ⥤ Type 1 where
  obj A := ULift.{1} {φ : plane ⟶ A // awayFromOrigin (Under.mk φ)}
  map f := ↾fun x ↦ ULift.up ⟨x.down.1 ≫ f, awayFromOrigin_comp x.down.1 x.down.2 f⟩

/-- Its embedding in the plane. -/
def puncturedι : punctured ⟶ points plane where
  app _ := ↾fun x ↦ ULift.up x.down.1

/-- No point of the punctured plane has exactly one map to each point. -/
theorem not_existsUnique_punctured (c : CommAlgCat.{0} ℚ) (x : plane ⟶ c)
    (hx : awayFromOrigin (Under.mk x)) :
    ¬∀ (d : CommAlgCat.{0} ℚ) (x' : plane ⟶ d), awayFromOrigin (Under.mk x') →
      ∃! χ : c ⟶ d, x ≫ χ = x' := by
  intro h
  choose χ hχ huniq using fun w : PlanePoint ↦ h w.obj.right w.obj.hom w.property
  exact (isEmpty_isInitial_planePoint (⟨Under.mk x, hx⟩ : PlanePoint)).false
    (IsInitial.ofUniqueHom (fun w ↦ ObjectProperty.homMk (Under.homMk (χ w) (hχ w)))
      fun w m ↦ ObjectProperty.hom_ext _ (Under.UnderMorphism.ext
        (huniq w m.hom.right (Under.w m.hom))))

/-- An open embedding that is not affine: the punctured plane in the plane. -/
theorem not_isAffineMorphism_puncturedPlaneι :
    ¬IsAffineMorphism (nerveMap (CategoryOfElements.map puncturedι)) := by
  rw [isAffineMorphism_classical_iff]
  intro h
  obtain ⟨c, x, g, hg, huniv⟩ := h plane (ULift.up (𝟙 plane))
  have hgx : g = x.down.1 := (Category.id_comp g).symm.trans (congrArg ULift.down hg)
  refine not_existsUnique_punctured c x.down.1 x.down.2 fun d x' hx' ↦ ?_
  obtain ⟨χ, hχ, huniq⟩ := huniv d (ULift.up ⟨x', hx'⟩) x'
    (congrArg ULift.up (Category.id_comp x'))
  refine ⟨χ, (congrArg (· ≫ χ) hgx.symm).trans hχ.2, fun χ' hχ' ↦ huniq χ' ⟨?_, ?_⟩⟩
  · exact congrArg ULift.up (Subtype.ext hχ')
  · exact (congrArg (· ≫ χ') hgx).trans hχ'

/-- A separated scheme that is not affine still has affine diagonal: the punctured plane. -/
theorem hasAffineDiagonal_puncturedPlane :
    HasAffineDiagonal (nerveMap (CategoryOfElements.π punctured)) :=
  hasAffineDiagonal_of_injective puncturedι
    (fun _ _ _ h ↦ congrArg ULift.up (Subtype.ext (congrArg ULift.down h)))
    (hasAffineDiagonal_points plane)

/-- The punctured plane is not affine over the point. -/
theorem not_isAffineMorphism_puncturedPlane :
    ¬IsAffineMorphism (nerveMap (CategoryOfElements.π punctured)) := by
  rw [isAffineMorphism_nerveMap_iff]
  intro h
  obtain ⟨z, η, hη⟩ := h (CommAlgCat.of ℚ ℚ)
  refine not_existsUnique_punctured z.1 z.2.down.1 z.2.down.2 fun d x' hx' ↦ ?_
  let w : punctured.Elements := ⟨d, ULift.up ⟨x', hx'⟩⟩
  obtain ⟨m, -⟩ := (hη w).2 (CommAlgCat.ofHom (Algebra.ofId ℚ d))
  refine ⟨m.val, congrArg (fun r ↦ r.down.1) m.property, fun χ hχ ↦ ?_⟩
  have := (hη w).1 (a₁ := (⟨χ, congrArg ULift.up (Subtype.ext hχ)⟩ : z ⟶ w)) (a₂ := m)
    (CommAlgCat.hom_ext (AlgHom.ext fun a ↦
      (AlgHom.commutes _ a).trans (AlgHom.commutes _ a).symm))
  exact congrArg Subtype.val this

/-- A point of the plane with doubled origin: a point of the plane and a choice of origin, which
is `false` away from the origin. -/
def DoubledPoint (A : CommAlgCat.{0} ℚ) : Type :=
  {p : Bool × (plane ⟶ A) // awayFromOrigin (Under.mk p.2) → p.1 = false}

/-- A point lands away from the origins or keeps its choice of origin. -/
def DoubledPoint.map {A A' : CommAlgCat.{0} ℚ} (f : A ⟶ A') (p : DoubledPoint A) :
    DoubledPoint A' :=
  open scoped Classical in
  ⟨(if awayFromOrigin (Under.mk (p.1.2 ≫ f)) then false else p.1.1, p.1.2 ≫ f),
    fun h ↦ if_pos h⟩

/-- The presheaf of two planes glued along the punctured plane. -/
def doubledPlane : CommAlgCat.{0} ℚ ⥤ Type 1 where
  obj A := ULift.{1} (DoubledPoint A)
  map f := ↾fun p ↦ ULift.up (p.down.map f)
  map_id A := by
    ext p
    refine Subtype.ext (Prod.ext ?_ (Category.comp_id _))
    change (open scoped Classical in
      if awayFromOrigin (Under.mk (p.down.1.2 ≫ 𝟙 A)) then false else p.down.1.1) = p.down.1.1
    split_ifs with h
    · exact (p.down.2 (by rwa [Category.comp_id] at h)).symm
    · rfl
  map_comp {A A' A''} f g := by
    ext p
    refine Subtype.ext (Prod.ext ?_ (Category.assoc _ _ _).symm)
    classical
    change (if awayFromOrigin (Under.mk (p.down.1.2 ≫ f ≫ g)) then false else p.down.1.1) =
      if awayFromOrigin (Under.mk ((p.down.1.2 ≫ f) ≫ g)) then false else
        if awayFromOrigin (Under.mk (p.down.1.2 ≫ f)) then false else p.down.1.1
    rw [Category.assoc]
    split_ifs with h₁ h₂ <;> try rfl
    exact absurd (Category.assoc _ f g ▸ awayFromOrigin_comp _ h₂ g) h₁

/-- A non-separated scheme: the plane with doubled origin has no affine diagonal, as the two
copies of the plane agree exactly on the punctured plane. -/
theorem not_hasAffineDiagonal_doubledPlane :
    ¬HasAffineDiagonal (nerveMap (CategoryOfElements.π doubledPlane)) := by
  classical
  rw [hasAffineDiagonal_classical_iff]
  intro h
  have h₀ : ∀ b : Bool, awayFromOrigin (Under.mk (𝟙 plane)) → b = false :=
    fun _ h ↦ (not_awayFromOrigin_id h).elim
  let x : doubledPlane.obj plane := ULift.up ⟨(false, 𝟙 plane), h₀ false⟩
  let y : doubledPlane.obj plane := ULift.up ⟨(true, 𝟙 plane), h₀ true⟩
  have key : ∀ {d : CommAlgCat.{0} ℚ} (f : plane ⟶ d),
      doubledPlane.map f x = doubledPlane.map f y ↔ awayFromOrigin (Under.mk f) := fun {d} f ↦ by
    constructor
    · intro e
      by_contra hn
      have e₁ : (if awayFromOrigin (Under.mk (𝟙 plane ≫ f)) then false else false) =
          if awayFromOrigin (Under.mk (𝟙 plane ≫ f)) then false else true :=
        congrArg (fun p ↦ p.down.1.1) e
      rw [Category.id_comp, if_neg hn, if_neg hn] at e₁
      exact Bool.false_ne_true e₁
    · intro hf
      refine congrArg ULift.up (Subtype.ext (Prod.ext ?_ rfl))
      change (if awayFromOrigin (Under.mk (𝟙 plane ≫ f)) then false else false) =
        if awayFromOrigin (Under.mk (𝟙 plane ≫ f)) then false else true
      rw [Category.id_comp, if_pos hf, if_pos hf]
  obtain ⟨c, g, hg, huniv⟩ := h plane x y
  exact not_existsUnique_punctured c g ((key g).1 hg) fun d x' hx' ↦
    huniv d x' ((key x').2 hx')

end Classical

end

end DerivedGeometry.AffineMorphismSanity
