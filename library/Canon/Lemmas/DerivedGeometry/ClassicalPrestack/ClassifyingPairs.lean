import Canon.DerivedGeometry.QuotientPrestack
import Mathlib.Algebra.Group.Prod
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Pairs of points of a classifying prestack

Homomorphisms of functors of groups give maps of classifying prestacks, and the pairs of points of
the classifying prestack of `G` over the same algebras are the points of that of `G × G`.  For
commutative values multiplication and division are homomorphisms `G × G ⟶ G`.

## Main results

* `DerivedGeometry.ClassicalPrestack.classifyingHom`
* `DerivedGeometry.ClassicalPrestack.isPullback_classifyingPairs`
-/

universe u

open CategoryTheory Limits Simplicial

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {G G' G'' : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- The map of classifying prestacks of a homomorphism of functors of groups. -/
def classifyingHom (φ : G' ⟶ G) :
    (classifying G').toBasedCategory ⥤ᵇ (classifying G).toBasedCategory where
  obj a := ⟨a.base, PUnit.unit⟩
  map {_ b} f := ⟨f.base, (φ.app b.base).hom f.elem, rfl⟩
  map_id a := ActedFunctor.QuotientPoint.Hom.ext rfl (map_one (φ.app a.base).hom)
  map_comp {_ _ c} f g := ActedFunctor.QuotientPoint.Hom.ext rfl
    ((map_mul (φ.app c.base).hom g.elem _).trans
      (congrArg ((φ.app c.base).hom g.elem * ·)
        (ConcreteCategory.congr_hom (φ.naturality g.base) f.elem)))
  w := rfl

variable (G) in
/-- The pairs of elements of a functor of groups. -/
def groupSquare : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (G.obj R × G.obj R)
  map f := GrpCat.ofHom ((G.map f).hom.prodMap (G.map f).hom)
  map_id R := by ext x <;> simp [MonoidHom.prodMap]
  map_comp f g := by ext x <;> simp [MonoidHom.prodMap]

variable (G) in
/-- The first element of a pair. -/
def groupFst : groupSquare G ⟶ G where
  app R := GrpCat.ofHom (MonoidHom.fst (G.obj R) (G.obj R))

variable (G) in
/-- The second element of a pair. -/
def groupSnd : groupSquare G ⟶ G where
  app R := GrpCat.ofHom (MonoidHom.snd (G.obj R) (G.obj R))

/-- The pair of two homomorphisms. -/
def groupPair (φ ψ : G' ⟶ G) : G' ⟶ groupSquare G where
  app R := GrpCat.ofHom ((φ.app R).hom.prod (ψ.app R).hom)
  naturality R S f := by
    ext x
    exact Prod.ext (ConcreteCategory.congr_hom (φ.naturality f) x)
      (ConcreteCategory.congr_hom (ψ.naturality f) x)

variable (G) in
/-- The trivial homomorphism. -/
def groupOne : G' ⟶ G where
  app R := GrpCat.ofHom 1
  naturality R S f := by
    ext x
    exact (map_one (G.map f).hom).symm

variable (G) in
/-- Multiplication, for commutative values. -/
def groupMul (hG : ∀ (R) (g h : G.obj R), g * h = h * g) : groupSquare G ⟶ G where
  app R := GrpCat.ofHom
    { toFun := fun x => x.1 * x.2
      map_one' := mul_one 1
      map_mul' := fun x y => Commute.mul_mul_mul_comm (hG R _ _) _ _ }
  naturality R S f := by
    ext x
    exact (map_mul (G.map f).hom x.1 x.2).symm

variable (G) in
/-- Division, for commutative values. -/
def groupDiv (hG : ∀ (R) (g h : G.obj R), g * h = h * g) : groupSquare G ⟶ G where
  app R := GrpCat.ofHom
    { toFun := fun x => x.1 * x.2⁻¹
      map_one' := by simp
      map_mul' := fun x y => by
        change x.1 * y.1 * (x.2 * y.2)⁻¹ = _
        rw [hG R x.2 y.2, mul_inv_rev]
        exact Commute.mul_mul_mul_comm (hG R _ _) _ _ }
  naturality R S f := by
    ext x
    exact ((map_mul (G.map f).hom x.1 _).trans
      (congrArg ((G.map f).hom x.1 * ·) (map_inv (G.map f).hom x.2))).symm

variable (G) in
/-- The points over the algebras, given by the trivial torsors. -/
def classifyingSection : nerve (CommAlgCat.{u} k) ⟶ (classifying G).points :=
  nerveMap
    { obj := fun R => ⟨R, PUnit.unit⟩
      map := fun f => ⟨f, 1, rfl⟩
      map_id := fun _ => rfl
      map_comp := fun _ g => ActedFunctor.QuotientPoint.Hom.ext rfl
        (by change (1 : G.obj _) = 1 * (G.map g).hom 1; rw [map_one, mul_one]) }

theorem classifyingSection_pointsProjection :
    classifyingSection G ≫ (classifying G).pointsProjection = 𝟙 _ :=
  rfl

/-- Morphisms of points of a classifying prestack with equal ends are equal when their algebra
maps and their elements are. -/
theorem classifyingHom_heq {a b a' b' : (classifying (groupSquare G)).obj} (ha : a = a')
    (hb : b = b') {f : a ⟶ b} {f' : a' ⟶ b'}
    (h₁ : HEq ((classifyingHom (groupFst G)).map f) ((classifyingHom (groupFst G)).map f'))
    (h₂ : HEq ((classifyingHom (groupSnd G)).map f) ((classifyingHom (groupSnd G)).map f')) :
    HEq f f' := by
  subst ha hb
  have e₁ := eq_of_heq h₁
  have e₂ := eq_of_heq h₂
  exact heq_of_eq (ActedFunctor.QuotientPoint.Hom.ext
    (congrArg ActedFunctor.QuotientPoint.Hom.base e₁ :)
    (Prod.ext (congrArg ActedFunctor.QuotientPoint.Hom.elem e₁ :)
      (congrArg ActedFunctor.QuotientPoint.Hom.elem e₂ :)))

variable (G) in
/-- **The pairs of points over the same algebras are the points of the classifying prestack of
pairs.** -/
theorem isPullback_classifyingPairs :
    IsPullback (pointsMap (classifyingHom (groupSnd G)))
      (pointsMap (classifyingHom (groupFst G))) (classifying G).pointsProjection
      (classifying G).pointsProjection := by
  refine IsPullback.of_forall_isPullback_app fun n => ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rintro H H' ⟨h₂, h₁⟩
    let K : Fin (n.unop.len + 1) ⥤ (classifying (groupSquare G)).obj := H
    let K' : Fin (n.unop.len + 1) ⥤ (classifying (groupSquare G)).obj := H'
    change K = K'
    have e₁ : K ⋙ (classifyingHom (groupFst G)).toFunctor =
        K' ⋙ (classifyingHom (groupFst G)).toFunctor := h₁
    have e₂ : K ⋙ (classifyingHom (groupSnd G)).toFunctor =
        K' ⋙ (classifyingHom (groupSnd G)).toFunctor := h₂
    have hobj : ∀ i, K.obj i = K'.obj i := fun i => by
      have h : (K.obj i).base = (K'.obj i).base :=
        (congrArg ActedFunctor.QuotientPoint.base (Functor.congr_obj e₁ i) :)
      generalize K.obj i = x at h ⊢
      generalize K'.obj i = y at h ⊢
      obtain ⟨R, ⟨⟩⟩ := x
      obtain ⟨S, ⟨⟩⟩ := y
      obtain rfl : R = S := h
      rfl
    exact Functor.hext hobj fun i j u => classifyingHom_heq (hobj i) (hobj j)
      (Functor.hcongr_hom e₁ u) (Functor.hcongr_hom e₂ u)
  · intro y x hxy
    let x' : Fin (n.unop.len + 1) ⥤ (classifying G).obj := x
    let y₀ : Fin (n.unop.len + 1) ⥤ (classifying G).obj := y
    have hp : y₀ ⋙ (classifying G).p = x' ⋙ (classifying G).p := hxy
    have hobj : ∀ i, y₀.obj i = x'.obj i := fun i => by
      have h : (y₀.obj i).base = (x'.obj i).base := Functor.congr_obj hp i
      generalize y₀.obj i = a at h ⊢
      generalize x'.obj i = b at h ⊢
      obtain ⟨R, ⟨⟩⟩ := a
      obtain ⟨S, ⟨⟩⟩ := b
      obtain rfl : R = S := h
      rfl
    -- transport the second chain to the objects of the first
    let y' : Fin (n.unop.len + 1) ⥤ (classifying G).obj :=
      y₀.copyObj x'.obj fun i => eqToIso (hobj i)
    have hy : y' = y₀ := CategoryTheory.Functor.ext (fun i => (hobj i).symm) fun i j u => by
      simp [y', Functor.copyObj]
    have hbase : ∀ {i j} (u : i ⟶ j), (y'.map u).base = (x'.map u).base := fun {i j} u => by
      have e : y' ⋙ (classifying G).p = x' ⋙ (classifying G).p := by rw [hy]; exact hp
      exact eq_of_heq (Functor.hcongr_hom e u)
    refine ⟨{ obj := fun i => ⟨(x'.obj i).base, PUnit.unit⟩
              map := fun {i j} u => ⟨(x'.map u).base, ((x'.map u).elem, (y'.map u).elem), rfl⟩
              map_id := fun i => ActedFunctor.QuotientPoint.Hom.ext
                (congrArg ActedFunctor.QuotientPoint.Hom.base (x'.map_id i) :)
                (Prod.ext (congrArg ActedFunctor.QuotientPoint.Hom.elem (x'.map_id i) :)
                  (congrArg ActedFunctor.QuotientPoint.Hom.elem (y'.map_id i) :))
              map_comp := fun u v => ActedFunctor.QuotientPoint.Hom.ext
                (congrArg ActedFunctor.QuotientPoint.Hom.base (x'.map_comp u v) :)
                (Prod.ext (congrArg ActedFunctor.QuotientPoint.Hom.elem (x'.map_comp u v) :)
                  ((congrArg ActedFunctor.QuotientPoint.Hom.elem (y'.map_comp u v) :).trans
                    (congrArg (fun b => (y'.map v).elem * G.map b (y'.map u).elem)
                      (hbase v)))) }, ?_, ?_⟩
    · change _ ⋙ (classifyingHom (groupSnd G)).toFunctor = y₀
      rw [← hy]
      refine Functor.hext (fun i => ?_) fun i j u => heq_of_eq ?_
      · rfl
      · exact ActedFunctor.QuotientPoint.Hom.ext (hbase u).symm rfl
    · rfl

end DerivedGeometry.ClassicalPrestack

end
