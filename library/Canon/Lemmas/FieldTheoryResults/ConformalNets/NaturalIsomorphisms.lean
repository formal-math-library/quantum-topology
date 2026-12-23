/-
Nets and defects as functors, and their isomorphisms as natural isomorphisms.
-/
import Canon.FieldTheoryResults.ConformalNets.Basic
import Canon.Lemmas.Checks.ConformalNet.IntervalCategory
import Canon.Lemmas.ConformalNet.HomLinear
import Canon.Lemmas.ConformalNet.OrientedTensor
import Canon.Lemmas.VonNeumann.SpatialTensor.Unit

/-!
# Nets and defects as functors

A net is a functor from intervals to the category of von Neumann algebras with homomorphisms and
antihomomorphisms. A defect with its two nets is such a functor on bicoloured intervals, which are
the white ones, the black ones and those with both colours, with the embeddings that preserve the
colours. The isomorphisms of nets and the morphisms of defects are the natural isomorphisms of these
functors by homomorphisms. Natural isomorphisms by antihomomorphisms are left out, as they have no
tensor products with the others.

## Main definitions

* `FieldTheoryResults.ConformalNets.OperatorAlgebra`: the category of von Neumann algebras with homomorphisms
  and antihomomorphisms.
* `FieldTheoryResults.ConformalNets.ColouredInterval`: the category of bicoloured intervals.
* `FieldTheoryResults.ConformalNets.netFunctor`: a net as a functor.
* `FieldTheoryResults.ConformalNets.netFunctors`, `FieldTheoryResults.ConformalNets.defectFunctors`: finite nets and
  defects as functors.

## Main results

* `FieldTheoryResults.ConformalNets.existsUnique_netIso_iff`: the isomorphisms of nets are natural
  isomorphisms.
* `FieldTheoryResults.ConformalNets.existsUnique_netFunctors_map_eq_iff`: so are the morphisms of finite nets.
* `FieldTheoryResults.ConformalNets.existsUnique_defectFunctors_map_eq_iff`: so are the morphisms of defects.
* `FieldTheoryResults.ConformalNets.existsUnique_defectIsoOver_iff`: the same over given isomorphisms of nets.
* `FieldTheoryResults.ConformalNets.commute_or_commute_of_tensor`: a homomorphism and an antihomomorphism have
  no tensor product.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  Checks.ConformalIntervals.intervalCategory

/-- The von Neumann algebras, as objects of the category of homomorphisms and antihomomorphisms. -/
structure OperatorAlgebra where
  /-- The algebra. -/
  alg : VonNeumannAlgCat.{0}

/-- Von Neumann algebras with homomorphisms and antihomomorphisms. -/
instance : Category OperatorAlgebra where
  Hom M N := {φ : M.alg.Elements →ₗ[ℂ] N.alg.Elements // ∃ p, IsOrientedHom p φ}
  id M := ⟨homLinear (NormalStarAlgHom.id M.alg.alg), True, isOrientedHom_homLinear _⟩
  comp φ ψ := ⟨ψ.1 ∘ₗ φ.1, _, ψ.2.choose_spec.comp φ.2.choose_spec Iff.rfl⟩

/-- A homomorphism of von Neumann algebras as a morphism of the category. -/
def homOfNormal {M N : VonNeumannAlgCat.{0}} (φ : NormalStarAlgHom M.alg N.alg) :
    (⟨M⟩ : OperatorAlgebra) ⟶ ⟨N⟩ :=
  ⟨homLinear φ, True, isOrientedHom_homLinear φ⟩

/-- An isomorphism of the category is bijective. -/
theorem bijective_of_isIso {M N : OperatorAlgebra} (φ : M ⟶ N) [IsIso φ] :
    Function.Bijective φ.1 :=
  Function.bijective_iff_has_inverse.2 ⟨(inv φ).1,
    fun x => congrArg (fun ψ : M ⟶ M => ψ.1 x) (IsIso.hom_inv_id φ),
    fun x => congrArg (fun ψ : N ⟶ N => ψ.1 x) (IsIso.inv_hom_id φ)⟩

/-- A net as a functor on intervals. -/
def netFunctor (A : Net) : Interval ⥤ OperatorAlgebra where
  obj I := ⟨A.alg I⟩
  map f := ⟨A.map f, _, A.isOrientedHom f⟩
  map_id I := Subtype.ext (LinearMap.ext (A.map_id I))
  map_comp f g := Subtype.ext (LinearMap.ext (A.map_comp g f))

/-- **The isomorphisms of nets are the natural isomorphisms by homomorphisms.** A natural
transformation of two nets, as functors on intervals, is given by an isomorphism of nets, and then
by just one, if and only if it is an isomorphism and its components are homomorphisms. -/
theorem existsUnique_netIso_iff {A B : Net} (τ : netFunctor A ⟶ netFunctor B) :
    (∃! α : NetIso A B, ∀ I, τ.app I = homOfNormal (α.hom I)) ↔
      IsIso τ ∧ ∀ I, IsOrientedHom True (τ.app I).1 := by
  constructor
  · rintro ⟨α, hα, -⟩
    obtain ⟨β, hαβ, hβα⟩ := α.exists_inverse
    have h (I) : IsIso (τ.app I) := ⟨homOfNormal (β.hom I), by
      rw [hα]
      exact ⟨Subtype.ext (LinearMap.ext fun x => congrArg (fun γ : NetIso A A => γ.hom I x) hαβ),
        Subtype.ext (LinearMap.ext fun x => congrArg (fun γ : NetIso B B => γ.hom I x) hβα)⟩⟩
    exact ⟨NatIso.isIso_of_isIso_app τ, fun I => hα I ▸ isOrientedHom_homLinear _⟩
  · rintro ⟨hτ, h⟩
    exact ⟨⟨fun I => (h I).toNormalStarAlgHom trivial, fun I => bijective_of_isIso (τ.app I),
      fun f x => congrArg (fun ψ => ψ.1 x) (τ.naturality f)⟩, fun _ => rfl, fun α hα =>
      NetIso.ext fun I x => (congrArg (fun ψ => ψ.1 x) (hα I)).symm⟩

/-- Finite conformal nets as functors on intervals. -/
def netFunctors : FiniteNet ⥤ Interval ⥤ OperatorAlgebra where
  obj A := netFunctor A.net
  map α :=
    { app := fun I => homOfNormal (α.hom I)
      naturality := fun _ _ f => Subtype.ext (LinearMap.ext (α.natural f)) }

/-- **The morphisms of finite conformal nets are the natural isomorphisms by homomorphisms.** A
natural transformation of two finite conformal nets comes from an isomorphism of nets, and then from
just one, if and only if it is an isomorphism and its components are homomorphisms. -/
theorem existsUnique_netFunctors_map_eq_iff {A B : FiniteNet}
    (τ : netFunctors.obj A ⟶ netFunctors.obj B) :
    (∃! α : NetIso A.net B.net, netFunctors.map (α : A ⟶ B) = τ) ↔
      IsIso τ ∧ ∀ I, IsOrientedHom True (τ.app I).1 := by
  refine Iff.trans (existsUnique_congr fun α => ?_) (existsUnique_netIso_iff τ)
  exact ⟨fun h I => h ▸ rfl, fun h => NatTrans.ext (funext fun I => (h I).symm)⟩

/-- A bicoloured interval: a white one, a black one or one with both colours. -/
inductive ColouredInterval
  /-- A white interval. -/
  | white (K : Interval)
  /-- A black interval. -/
  | black (K : Interval)
  /-- An interval with both colours. -/
  | mixed (I : BiInterval)

namespace ColouredInterval

/-- The embeddings of bicoloured intervals that preserve the colours. -/
def Emb : ColouredInterval → ColouredInterval → Type
  | white K, white L => Interval.Emb K L
  | black K, black L => Interval.Emb K L
  | mixed I, mixed J => BiInterval.Emb I J
  | white K, mixed I => BiInterval.WhiteEmb K I
  | black K, mixed I => BiInterval.BlackEmb K I
  | _, _ => PEmpty

/-- The identity embedding. -/
protected def id : (X : ColouredInterval) → Emb X X
  | white K => Interval.Emb.id K
  | black K => Interval.Emb.id K
  | mixed I => BiInterval.Emb.id I

/-- The composite of two embeddings, the first one applied first. -/
protected def comp : {X Y Z : ColouredInterval} → Emb X Y → Emb Y Z → Emb X Z
  | white _, white _, white _, f, g => Interval.Emb.comp g f
  | black _, black _, black _, f, g => Interval.Emb.comp g f
  | mixed _, mixed _, mixed _, f, g => BiInterval.Emb.comp g f
  | white _, white _, mixed _, f, g => BiInterval.WhiteEmb.comp g f
  | black _, black _, mixed _, f, g => BiInterval.BlackEmb.comp g f
  | white _, mixed _, mixed _, f, g => BiInterval.Emb.compWhite g f
  | black _, mixed _, mixed _, f, g => BiInterval.Emb.compBlack g f

end ColouredInterval

/-- Bicoloured intervals and the embeddings that preserve the colours. -/
instance : Category ColouredInterval where
  Hom := ColouredInterval.Emb
  id := ColouredInterval.id
  comp := ColouredInterval.comp
  id_comp {X Y} f := by cases X <;> cases Y <;> first | rfl | exact f.elim
  comp_id {X Y} f := by cases X <;> cases Y <;> first | rfl | exact f.elim
  assoc {W X Y Z} f g h := by
    cases W <;> cases X <;> first
      | exact f.elim
      | cases Y <;> first
        | exact g.elim
        | cases Z <;> first | exact h.elim | rfl

/-- Defects with their two nets as functors on bicoloured intervals. -/
def defectFunctors : DefectObj ⥤ ColouredInterval ⥤ OperatorAlgebra where
  obj X :=
    { obj := fun
        | .white K => ⟨X.src.net.alg K⟩
        | .black K => ⟨X.tgt.net.alg K⟩
        | .mixed I => ⟨X.defect.net.alg I⟩
      map := fun {I J} f => match I, J, f with
        | .white _, .white _, f => ⟨X.src.net.map f, _, X.src.net.isOrientedHom f⟩
        | .black _, .black _, f => ⟨X.tgt.net.map f, _, X.tgt.net.isOrientedHom f⟩
        | .mixed _, .mixed _, f => ⟨X.defect.net.map f, _, X.defect.net.map_oriented f⟩
        | .white _, .mixed _, f => ⟨X.defect.net.white f, _, X.defect.net.white_oriented f⟩
        | .black _, .mixed _, f => ⟨X.defect.net.black f, _, X.defect.net.black_oriented f⟩
      map_id := fun
        | .white K => Subtype.ext (LinearMap.ext (X.src.net.map_id K))
        | .black K => Subtype.ext (LinearMap.ext (X.tgt.net.map_id K))
        | .mixed I => Subtype.ext (LinearMap.ext (X.defect.net.map_id I))
      map_comp := fun {I J K} f g => Subtype.ext (LinearMap.ext (match I, J, K, f, g with
        | .white _, .white _, .white _, f, g => X.src.net.map_comp g f
        | .black _, .black _, .black _, f, g => X.tgt.net.map_comp g f
        | .mixed _, .mixed _, .mixed _, f, g => X.defect.net.map_comp g f
        | .white _, .white _, .mixed _, f, g => X.defect.net.white_comp g f
        | .black _, .black _, .mixed _, f, g => X.defect.net.black_comp g f
        | .white _, .mixed _, .mixed _, f, g => X.defect.net.map_white g f
        | .black _, .mixed _, .mixed _, f, g => X.defect.net.map_black g f)) }
  map f :=
    { app := fun
        | .white K => homOfNormal (f.src.hom K)
        | .black K => homOfNormal (f.tgt.hom K)
        | .mixed I => homOfNormal (f.iso.hom I)
      naturality := fun I J g => Subtype.ext (LinearMap.ext (match I, J, g with
        | .white _, .white _, g => f.src.natural g
        | .black _, .black _, g => f.tgt.natural g
        | .mixed _, .mixed _, g => f.iso.natural g
        | .white _, .mixed _, g => f.iso.natural_white g
        | .black _, .mixed _, g => f.iso.natural_black g)) }
  map_id X := NatTrans.ext (funext fun I => by cases I <;> rfl)
  map_comp f g := NatTrans.ext (funext fun I => by cases I <;> rfl)

/-- **The morphisms of defects are the natural isomorphisms by homomorphisms.** A natural
transformation of two defects with their nets, as functors on all bicoloured intervals, comes from a
morphism of defects, and then from just one, if and only if it is an isomorphism and its components
are homomorphisms. On the white and on the black intervals it is the isomorphism of the nets. -/
theorem existsUnique_defectFunctors_map_eq_iff {X Y : DefectObj}
    (τ : defectFunctors.obj X ⟶ defectFunctors.obj Y) :
    (∃! f : DefectHom X Y, defectFunctors.map (f : X ⟶ Y) = τ) ↔
      IsIso τ ∧ ∀ I, IsOrientedHom True (τ.app I).1 := by
  constructor
  · rintro ⟨f, rfl, -⟩
    exact ⟨inferInstance, fun I => by cases I <;> exact isOrientedHom_homLinear _⟩
  · rintro ⟨hτ, h⟩
    have key {I J : ColouredInterval} (g : I ⟶ J) (x) :=
      congrArg (fun ψ => ψ.1 x) (τ.naturality g)
    refine ⟨⟨⟨fun K => (h (.white K)).toNormalStarAlgHom trivial,
        fun K => bijective_of_isIso (τ.app (.white K)),
        fun {K L} g => key (I := .white K) (J := .white L) g⟩,
      ⟨fun K => (h (.black K)).toNormalStarAlgHom trivial,
        fun K => bijective_of_isIso (τ.app (.black K)),
        fun {K L} g => key (I := .black K) (J := .black L) g⟩,
      ⟨fun I => (h (.mixed I)).toNormalStarAlgHom trivial,
        fun I => bijective_of_isIso (τ.app (.mixed I)),
        fun {I J} g => key (I := .mixed I) (J := .mixed J) g,
        fun {K I} g => key (I := .white K) (J := .mixed I) g,
        fun {K I} g => key (I := .black K) (J := .mixed I) g⟩⟩,
      NatTrans.ext (funext fun I => by cases I <;> rfl), ?_⟩
    rintro f rfl
    exact DefectHom.ext (NetIso.ext fun _ _ => rfl) (NetIso.ext fun _ _ => rfl) fun _ _ => rfl

/-- **An isomorphism of defects over isomorphisms of their nets** is a natural isomorphism by
homomorphisms that is given on the white and on the black intervals. -/
theorem existsUnique_defectIsoOver_iff {X Y : DefectObj} {α : NetIso X.src.net Y.src.net}
    {β : NetIso X.tgt.net Y.tgt.net} {τ : defectFunctors.obj X ⟶ defectFunctors.obj Y}
    (hα : ∀ K, τ.app (.white K) = homOfNormal (α.hom K))
    (hβ : ∀ K, τ.app (.black K) = homOfNormal (β.hom K)) :
    (∃! δ : DefectIsoOver α β X.defect.net Y.defect.net,
      ∀ I, τ.app (.mixed I) = homOfNormal (δ.hom I)) ↔
      IsIso τ ∧ ∀ I, IsOrientedHom True (τ.app I).1 := by
  constructor
  · rintro ⟨δ, hδ, -⟩
    obtain rfl : defectFunctors.map (⟨α, β, δ⟩ : DefectHom X Y) = τ :=
      NatTrans.ext (funext fun I => by
        cases I
        exacts [(hα _).symm, (hβ _).symm, (hδ _).symm])
    exact ⟨inferInstance, fun I => by cases I <;> exact isOrientedHom_homLinear _⟩
  · intro h
    obtain ⟨⟨α', β', δ⟩, rfl, -⟩ := (existsUnique_defectFunctors_map_eq_iff τ).2 h
    obtain rfl : α' = α := NetIso.ext fun K x => congrArg (fun ψ => ψ.1 x) (hα K)
    obtain rfl : β' = β := NetIso.ext fun K x => congrArg (fun ψ => ψ.1 x) (hβ K)
    exact ⟨δ, fun _ => rfl, fun ε hε =>
      DefectIsoOver.ext fun I x => (congrArg (fun ψ => ψ.1 x) (hε I)).symm⟩

/-- **A homomorphism and an antihomomorphism have no tensor product.** If `φ` is a homomorphism, `ψ`
an antihomomorphism and `φ ⊗ ψ` one of the two, then `φ` or `ψ` has a commutative image. -/
theorem commute_or_commute_of_tensor {M N M' N' : VonNeumannAlgCat.{0}} [Nontrivial M'.space]
    [Nontrivial N'.space] {p : Prop} {φ : M.Elements →ₗ[ℂ] M'.Elements}
    {ψ : N.Elements →ₗ[ℂ] N'.Elements}
    {Φ : (tensorAlg M N).Elements →ₗ[ℂ] (tensorAlg M' N').Elements} (hφ : IsOrientedHom True φ)
    (hψ : IsOrientedHom False ψ) (hΦ : IsOrientedHom p Φ)
    (hl : ∀ x, Φ (leftFactor N.alg x) = leftFactor N'.alg (φ x))
    (hr : ∀ y, Φ (rightFactor M.alg y) = rightFactor M'.alg (ψ y)) :
    (∀ x y, φ x * φ y = φ y * φ x) ∨ ∀ x y, ψ x * ψ y = ψ y * ψ x := by
  let l (A B : VonNeumannAlgCat.{0}) : A.Elements → (tensorAlg A B).Elements := leftFactor B.alg
  let r (A B : VonNeumannAlgCat.{0}) : B.Elements → (tensorAlg A B).Elements := rightFactor A.alg
  have ml (A B : VonNeumannAlgCat.{0}) (x y : A.Elements) : l A B (x * y) = l A B x * l A B y :=
    map_mul (leftFactorHom A.alg B.alg).toStarAlgHom x y
  have mr (A B : VonNeumannAlgCat.{0}) (x y : B.Elements) : r A B (x * y) = r A B x * r A B y :=
    map_mul (rightFactorHom A.alg B.alg).toStarAlgHom x y
  replace hl (x) : Φ (l M N x) = l M' N' (φ x) := hl x
  replace hr (y) : Φ (r M N y) = r M' N' (ψ y) := hr y
  by_cases hp : p
  · refine .inr fun x y => injective_rightFactorHom (M := M'.alg) (N := N'.alg) ?_
    show r M' N' (ψ x * ψ y) = r M' N' (ψ y * ψ x)
    rw [mr, ← hr, ← hr, ← hΦ.map_mul hp, ← mr, hr, hψ.map_mul_rev not_false]
  · refine .inl fun x y => injective_leftFactorHom (M := M'.alg) (N := N'.alg) ?_
    show l M' N' (φ x * φ y) = l M' N' (φ y * φ x)
    rw [ml, ← hl, ← hl, ← hΦ.map_mul_rev hp, ← ml, hl, hφ.map_mul trivial]

end FieldTheoryResults.ConformalNets
