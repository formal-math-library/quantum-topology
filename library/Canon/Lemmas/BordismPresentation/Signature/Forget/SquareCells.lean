/-
2-cells of squares, forwarded to the bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Forget.Lines
import Canon.Lemmas.BordismPresentation.Signature.Forget.Squares

/-!
# Squares, forwarded

A naturality 2-cell of a bicategory of bordisms has the class of a map which follows the collar
lines, continued through products, and which matches the pieces away from their collars.  It is
forwarded to every 2-morphism of `BordismB.BordismBicat m` of the same description.

## Main definitions

* `BordismB.MonoidalCells.bordPoint`: a point of the bordism of a 1-cell, read between `X` and
  `Y`.
* `BordismB.MonoidalCells.Agree`: two maps behind squares match on the source.

## Main results

* `BordismB.MonoidalCells.agree_of_matches`: maps which match one piece agree on it.
* `BordismB.MonoidalCells.Forwards.of_squareMap`: squares are forwarded.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory

noncomputable section

namespace BordismB

namespace MonoidalCells

open TwoBordism (Class)
open Oriented Oriented.CobBicat

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂) {a a' b b' c d : M.carrier}
  {X X' Y Y' : (BordismBicat m).carrier}

/-- The bordism of a 1-cell between `X` and `Y`, as a bordism of the manifolds. -/
abbrev bordism (hx : obj a = X) (hy : obj b = Y) (f : a ⟶ b) :
    BordismB (CobBicat.as X) (CobBicat.as Y) :=
  K.bord hx hy f

/-- A point of the bordism of a 1-cell, as a point of that bordism read between `X` and `Y`. -/
def bordPoint (hx : obj a = X) (hy : obj b = Y) {f : a ⟶ b} (w : (hom f).carrier) :
    (K.bordism hx hy f).carrier := by
  subst hx hy
  exact w

/-- The comparison of the bordism of a tensor product with the disjoint union, as an isomorphism
which moves no point. -/
theorem exists_tensorDiffeo (hx : obj a = X) (hx' : obj a' = X') (hy : obj b = Y)
    (hy' : obj b' = Y') (f : a ⟶ b) (g : a' ⟶ b') :
    ∃ q : CollarDiffeo (K.bordism (K.obj_tensor_eq hx hx') (K.obj_tensor_eq hy hy')
          (M.monoidal.tensorHom f g) : BordismB ((CobBicat.as X).sum (CobBicat.as X'))
            ((CobBicat.as Y).sum (CobBicat.as Y')))
        ((K.bordism hx hy f).sum (K.bordism hx' hy' g)),
      (K.tensorIso hx hx' hy hy' f g).hom = Class.ofDiffeo q ∧ KeepsCollars q ∧
      (∀ p, q (K.bordPoint (K.obj_tensor_eq hx hx') (K.obj_tensor_eq hy hy') (K.sumInl f g p)) =
        Sum.inl (K.bordPoint hx hy p)) ∧
      ∀ p, q (K.bordPoint (K.obj_tensor_eq hx hx') (K.obj_tensor_eq hy hy') (K.sumInr f g p)) =
        Sum.inr (K.bordPoint hx' hy' p) := by
  subst hx hx' hy hy'
  have aux : ∀ {P Q T₁ T₂ : ClosedOrientedManifold m} (S₀ : BordismB P Q) (S S' : BordismB T₁ T₂),
      HEq S₀ S → P = T₁ → Q = T₂ → ∀ h : S = S', ∃ q : CollarDiffeo S S',
        (eqToIso (C := (show CobBicat m from T₁) ⟶ (show CobBicat m from T₂)) h).hom =
          Class.ofDiffeo q ∧ KeepsCollars q ∧ ∀ (x : S₀.carrier) (y : S.carrier),
            HEq x y → HEq (q y) x := by
    intro P Q T₁ T₂ S₀ S S' hS hP hQ h
    subst hP hQ h
    obtain rfl := eq_of_heq hS
    exact ⟨CollarDiffeo.refl _, (Class.ofDiffeo_refl _).symm, ⟨fun _ => rfl, fun _ => rfl⟩,
      fun x y hxy => hxy.symm⟩
  obtain ⟨hP, hl, hr⟩ := K.hom_tensor f g
  have hbord : HEq (hom (M.monoidal.tensorHom f g))
      (K.bord (K.obj_tensor_eq rfl rfl) (K.obj_tensor_eq rfl rfl) (M.monoidal.tensorHom f g)) :=
    (cast_heq _ _).symm
  obtain ⟨q, hq, hq', hpt⟩ := aux _ _ _ hbord (K.obj_tensor a a') (K.obj_tensor b b')
    (K.bord_tensor rfl rfl rfl rfl f g)
  have hcar : (hom (M.monoidal.tensorHom f g)).carrier =
      ((hom f).carrier ⊕ (hom g).carrier) := by
    have : ∀ {P Q R S : ClosedOrientedManifold m} (U : BordismB P Q) (V : BordismB R S),
        P = R → Q = S → HEq U V → U.carrier = V.carrier := by
      intro P Q R S U V h₁ h₂ h
      subst h₁ h₂
      rw [eq_of_heq h]
    exact this _ _ (K.obj_tensor a a') (K.obj_tensor b b') hP
  have hbp : ∀ w : (hom (M.monoidal.tensorHom f g)).carrier, HEq w
      (K.bordPoint (K.obj_tensor_eq rfl rfl) (K.obj_tensor_eq rfl rfl) w) := by
    have : ∀ {T₁ T₂ : (BordismBicat m).carrier}
        (h₁ : obj (M.monoidal.tensorObj a a') = T₁) (h₂ : obj (M.monoidal.tensorObj b b') = T₂)
        (w : (hom (M.monoidal.tensorHom f g)).carrier), HEq w (K.bordPoint h₁ h₂ w) := by
      intro T₁ T₂ h₁ h₂ w
      subst h₁ h₂
      exact HEq.rfl
    exact this _ _
  have app : ∀ {α β γ : Type}, β = γ → ∀ {u : α → β} {v : α → γ}, HEq u v →
      ∀ x, HEq (u x) (v x) := by
    intro α β γ e u v h x
    subst e
    rw [eq_of_heq h]
  refine ⟨q, hq, hq', fun p => eq_of_heq ((hpt _ _ (hbp _)).trans ?_),
    fun p => eq_of_heq ((hpt _ _ (hbp _)).trans ?_)⟩
  · exact app hcar hl p
  · exact app hcar hr p

/-- Two maps behind squares, one between composites in `M` and one between gluings, agree on the
source `F`, read in `F'` by `qF`, outside some width of its collars: both send a point into the
second piece of the target, to points corresponding by `qG`. -/
def Agree {F : a ⟶ b} {P : b ⟶ d} {Q : a ⟶ c} {G : c ⟶ d}
    (Θ : (hom (F ≫ P)).carrier → (hom (Q ≫ G)).carrier) {A B C D : CobBicat m} {f' : A ⟶ B}
    {p' : B ⟶ D} {k' : A ⟶ C} {g' : C ⟶ D}
    (Θ' : BordismB.carrier (f' ≫ p') → BordismB.carrier (k' ≫ g'))
    (qF : (hom F).carrier → BordismB.carrier f') (qG : (hom G).carrier → BordismB.carrier g') :
    Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : (hom F).carrier,
    w ∉ (hom F).inCollar '' {q | q.1.1 0 < ε} → w ∉ (hom F).outCollar '' {q | q.1.1 0 < ε} →
    ∃ v : (hom G).carrier, Θ (K.inl F P w) = K.inr Q G v ∧
      Θ' (glueL f' p' (qF w)) = glueR k' g' (qG v)

include K

/-- On a piece which two maps behind squares match, with collars inside the collars of the source,
the two maps agree. -/
theorem agree_of_matches {F : a ⟶ b} {P : b ⟶ d} {Q : a ⟶ c} {G : c ⟶ d}
    {Θ : (hom (F ≫ P)).carrier → (hom (Q ≫ G)).carrier} {A B C D : CobBicat m} {f' : A ⟶ B}
    {p' : B ⟶ D} {k' : A ⟶ C} {g' : C ⟶ D}
    {Θ' : BordismB.carrier (f' ≫ p') → BordismB.carrier (k' ≫ g')}
    {qF : (hom F).carrier → BordismB.carrier f'} {qG : (hom G).carrier → BordismB.carrier g'}
    {M₀ N₀ : ClosedOrientedManifold m} {X₀ : BordismB M₀ N₀} {i : X₀.carrier → (hom F).carrier}
    {i' : X₀.carrier → (hom G).carrier}
    (hi : ∀ t x, ∃ y, i (X₀.inCollar (t, x)) = (hom F).inCollar (t, y))
    (ho : ∀ t x, ∃ y, i (X₀.outCollar (t, x)) = (hom F).outCollar (t, y))
    (h : IsPieceMap Θ X₀ (K.inl F P ∘ i) (K.inr Q G ∘ i'))
    (h' : IsPieceMap (A := (f' ≫ p' : A ⟶ D)) (B := (k' ≫ g' : A ⟶ D)) Θ' X₀
      (fun p => glueL f' p' (qF (i p))) (fun p => glueR k' g' (qG (i' p)))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p, i p ∉ (hom F).inCollar '' {q | q.1.1 0 < ε} →
      i p ∉ (hom F).outCollar '' {q | q.1.1 0 < ε} →
      ∃ v : (hom G).carrier, Θ (K.inl F P (i p)) = K.inr Q G v ∧
        Θ' (glueL f' p' (qF (i p))) = glueR k' g' (qG v) := by
  obtain ⟨ε, hε, hh⟩ := h
  obtain ⟨ε', hε', hh'⟩ := h'
  refine ⟨max ε ε', lt_max_of_lt_left hε, fun p hp hp' => ⟨i' p, hh p ?_ ?_, hh' p ?_ ?_⟩⟩
  · rintro ⟨⟨t, x⟩, ht, rfl⟩
    obtain ⟨y, hy⟩ := hi t x
    exact hp ⟨(t, y), lt_max_of_lt_left (show t.1 0 < ε from ht), hy.symm⟩
  · rintro ⟨⟨t, x⟩, ht, rfl⟩
    obtain ⟨y, hy⟩ := ho t x
    exact hp' ⟨(t, y), lt_max_of_lt_left (show t.1 0 < ε from ht), hy.symm⟩
  · rintro ⟨⟨t, x⟩, ht, rfl⟩
    obtain ⟨y, hy⟩ := hi t x
    exact hp ⟨(t, y), lt_max_of_lt_right (show t.1 0 < ε' from ht), hy.symm⟩
  · rintro ⟨⟨t, x⟩, ht, rfl⟩
    obtain ⟨y, hy⟩ := ho t x
    exact hp' ⟨(t, y), lt_max_of_lt_right (show t.1 0 < ε' from ht), hy.symm⟩

omit K in
/-- An isomorphism which keeps the collars carries exactly the collar lines to the collar
lines. -/
theorem collarLines_iff {M₀ N₀ : ClosedOrientedManifold m} {S T : BordismB M₀ N₀}
    {q : CollarDiffeo S T} (hq : KeepsCollars q) (r : S.carrier) (e : M₀.carrier ⊕ N₀.carrier) :
    collarLines r e ↔ collarLines (q r) e := by
  rcases e with x | y
  · exact ⟨fun ⟨t, h⟩ => ⟨t, h ▸ hq.1 (t, x)⟩,
      fun ⟨t, h⟩ => ⟨t, q.toDiffeomorph.injective (h.trans (hq.1 (t, x)).symm)⟩⟩
  · exact ⟨fun ⟨t, h⟩ => ⟨t, h ▸ hq.2 (t, y)⟩,
      fun ⟨t, h⟩ => ⟨t, q.toDiffeomorph.injective (h.trans (hq.2 (t, y)).symm)⟩⟩

omit K in
/-- The classes of squares correspond: the raw form of forwarding a square. -/
theorem vcomp_eq_of_squareLines {A B C D : CobBicat m} {φ : Tight A C} {ψ : Tight B D}
    {f : A ⟶ B} {g : C ⟶ D} {S T : BordismB A.as D.as}
    (p : CollarDiffeo (M := A.as) (N := D.as) S (f ≫ companion ψ))
    (q : CollarDiffeo (M := A.as) (N := D.as) T (companion φ ≫ g))
    {LS : S.carrier → A.as.carrier ⊕ D.as.carrier → Prop}
    {LT : T.carrier → A.as.carrier ⊕ D.as.carrier → Prop}
    (hp : ∀ r e, LS r e ↔ (bicategoryCells m).compLines (f := f) (g := companion ψ)
      (collarLines (S := f)) (productLines (S := companion ψ)) (p r) e)
    (hq : ∀ r e, LT r e ↔ (bicategoryCells m).compLines (f := companion φ) (g := g)
      (productLines (S := companion φ)) (collarLines (S := g)) (q r) e)
    {P : CollarDiffeo S T} (hP : IsLineMap LS LT P)
    {P' : CollarDiffeo (M := A.as) (N := D.as) (f ≫ companion ψ) (companion φ ≫ g)}
    (hP' : IsLineMap
      ((bicategoryCells m).compLines (f := f) (g := companion ψ) (collarLines (S := f))
        (productLines (S := companion ψ)))
      ((bicategoryCells m).compLines (f := companion φ) (g := g)
        (productLines (S := companion φ)) (collarLines (S := g))) P') {ε : ℝ}
    (heq : ∀ w, w ∉ BordismB.inCollar (M := A.as) (N := B.as) f '' {q | q.1.1 0 < ε} →
      w ∉ BordismB.outCollar (M := A.as) (N := B.as) f '' {q | q.1.1 0 < ε} →
      P' (glueL f (companion ψ) w) = q (P (p.symm (glueL f (companion ψ) w)))) :
    Class.vcomp (Class.ofDiffeo P) (Class.ofDiffeo q) =
      Class.vcomp (Class.ofDiffeo p) (Class.ofDiffeo P') := by
  have h := ofDiffeo_eq_of_squareLines ((p.symm.trans P).trans q) P' (fun r e hr => ?_) hP' heq
  · refine (Class.vcomp_ofDiffeo _ _).trans (Eq.trans ?_
      (congrArg (Class.vcomp (Class.ofDiffeo p)) h).symm)
    rw [Class.vcomp_ofDiffeo]
    exact congrArg Class.ofDiffeo (CollarDiffeo.ext fun r => by simp)
  · refine (hq _ _).1 (hP _ _ ((hp _ _).2 ?_))
    exact (congrArg (fun z => (bicategoryCells m).compLines (f := f) (g := companion ψ)
      (collarLines (S := f)) (productLines (S := companion ψ)) z e) (p.apply_symm_apply r)).mpr hr

/-- The class of a square map, compared with a class of the same description. -/
theorem hom₂_square_eq {F : a ⟶ b} {P : b ⟶ d} {Q : a ⟶ c} {G : c ⟶ d}
    {φ : Tight (CobBicat.of (obj a)) (CobBicat.of (obj c))}
    {ψ : Tight (CobBicat.of (obj b)) (CobBicat.of (obj d))}
    {f : CobBicat.of (obj a) ⟶ CobBicat.of (obj b)} {g : CobBicat.of (obj c) ⟶ CobBicat.of (obj d)}
    {qF : CollarDiffeo (hom F) f} (hF : KeepsCollars qF)
    {qP : CollarDiffeo (hom P) (companion ψ)} (hP : KeepsCollars qP)
    {qQ : CollarDiffeo (hom Q) (companion φ)} (hQ : KeepsCollars qQ)
    {qG : CollarDiffeo (hom G) g} (hG : KeepsCollars qG)
    {η : F ≫ P ⟶ Q ≫ G} (Θ : K.toBicategoryCells.SquareMap η)
    {η' : (f ≫ companion ψ) ⟶ (companion φ ≫ g)}
    {Θ' : BordismB.carrier (f ≫ companion ψ) → BordismB.carrier (companion φ ≫ g)}
    (hΘ' : Class.IsMappingCylinder (M := obj a) (N := obj d) η' Θ')
    (hlines : IsLineMap
      ((bicategoryCells m).compLines (f := f) (g := companion ψ) (collarLines (S := f))
        (productLines (S := companion ψ)))
      ((bicategoryCells m).compLines (f := companion φ) (g := g)
        (productLines (S := companion φ)) (collarLines (S := g))) Θ')
    (hagree : K.Agree Θ.1 Θ' qF qG) :
    Class.vcomp (hom₂ η) (Class.ofDiffeo ((K.compDiffeo Q G).trans (glueDiffeo qQ qG))) =
      Class.vcomp (Class.ofDiffeo ((K.compDiffeo F P).trans (glueDiffeo qF qP))) η' := by
  obtain ⟨Θ, hΘ, hΘL⟩ := Θ
  obtain ⟨S, hS, hSη⟩ := hΘ.exists_eq_ofDiffeo
  obtain ⟨S', hS', rfl⟩ := hΘ'.exists_eq_ofDiffeo
  obtain ⟨ε, hε, hag⟩ := hagree
  rw [hSη]
  let p := (K.compDiffeo F P).trans (glueDiffeo qF qP)
  let q := (K.compDiffeo Q G).trans (glueDiffeo qQ qG)
  have hp₁ : ∀ u, p (K.inl F P u) = glueL f (companion ψ) (qF u) := fun u =>
    (congrArg (glueDiffeo qF qP) (K.compDiffeo_inl F P u)).trans (glueDiffeo_glueL qF qP u)
  have hq₁ : ∀ v, q (K.inr Q G v) = glueR (companion φ) g (qG v) := fun v =>
    (congrArg (glueDiffeo qQ qG) (K.compDiffeo_inr Q G v)).trans (glueDiffeo_glueR qQ qG v)
  refine vcomp_eq_of_squareLines p q
    (fun r e => (K.compLines_compDiffeo _ _ r e).trans (compLines_congr qF qP
      (collarLines_iff hF) (productLines_iff_of_keepsCollars hP
        (isProduct_ofDiffeoChart ψ.1 ψ.2)) _ e))
    (fun r e => (K.compLines_compDiffeo _ _ r e).trans (compLines_congr qQ qG
      (productLines_iff_of_keepsCollars hQ (isProduct_ofDiffeoChart φ.1 φ.2))
      (collarLines_iff hG) _ e))
    (P := S) (fun r e hr => ?_) (P' := S') (fun r e hr => ?_) (ε := ε) fun w hw hw' => ?_
  · rw [hS]
    exact hΘL r e hr
  · rw [hS']
    exact hlines r e hr
  · -- the point of `F` over `w`
    obtain ⟨u, rfl⟩ := qF.toDiffeomorph.surjective w
    obtain ⟨v, hv, hv'⟩ := hag u
      (fun ⟨z, hz, e⟩ => hw ⟨z, hz, (hF.1 z).symm.trans (congrArg qF e)⟩)
      (fun ⟨z, hz, e⟩ => hw' ⟨z, hz, (hF.2 z).symm.trans (congrArg qF e)⟩)
    refine (hS' _).trans (hv'.trans ?_)
    refine Eq.trans ?_ (congrArg q (congrArg S (congrArg p.symm (hp₁ u))))
    refine Eq.trans ?_ (congrArg q (congrArg S (p.symm_apply_apply _))).symm
    exact ((congrArg q ((hS _).trans hv)).trans (hq₁ v)).symm

omit K in
/-- The comparison of a composite from two mapping cylinders is one mapping cylinder. -/
theorem vcomp_hglue_ofDiffeo {U V W : CobBicat m} {S S' : U ⟶ V} {T T' : V ⟶ W}
    {A : BordismB U.as W.as}
    (d : CollarDiffeo (M := U.as) (N := W.as) A (glue S T))
    (p : CollarDiffeo (M := U.as) (N := V.as) S S')
    (q : CollarDiffeo (M := V.as) (N := W.as) T T') :
    Class.vcomp (Class.ofDiffeo d) (Class.vcomp (Class.hglue (Class.ofDiffeo p) (Class.id T))
      (Class.hglue (Class.id S') (Class.ofDiffeo q))) =
    Class.ofDiffeo (d.trans (glueDiffeo p q)) :=
  (congrArg (Class.vcomp _) ((Class.hglue_eq_vcomp _ _).symm.trans
    (Class.hglue_ofDiffeo p q))).trans (Class.vcomp_ofDiffeo d (glueDiffeo p q))

/-- **Squares are forwarded.**  A 2-cell whose class is that of a square map is forwarded to a
class with the same description whose map agrees with it on the source away from the collars. -/
theorem Forwards.of_squareMap {F : a ⟶ b} {P : b ⟶ d} {Q : a ⟶ c} {G : c ⟶ d}
    {A B C D : (BordismBicat m).carrier} {hA : obj a = A} {hB : obj b = B} {hC : obj c = C}
    {hD : obj d = D} {φ : Tight A C} {ψ : Tight B D}
    {f : BordismB (CobBicat.as A) (CobBicat.as B)} {g : BordismB (CobBicat.as C) (CobBicat.as D)}
    {qF : CollarDiffeo (K.bordism hA hB F) f} (hF : KeepsCollars qF)
    {iP : K.bord hB hD P ≅ companion ψ} (hP : IsStrict iP)
    {iQ : K.bord hA hC Q ≅ companion φ} (hQ : IsStrict iQ)
    {qG : CollarDiffeo (K.bordism hC hD G) g} (hG : KeepsCollars qG)
    {η : F ≫ P ⟶ Q ≫ G} (Θ : K.toBicategoryCells.SquareMap η)
    {η' : Class (glue f (companion ψ)) (glue (companion φ) g)}
    {Θ' : BordismB.carrier (glue f (companion ψ)) → BordismB.carrier (glue (companion φ) g)}
    (hΘ' : Class.IsMappingCylinder (M := CobBicat.as A) (N := CobBicat.as D) η' Θ')
    (hlines : IsLineMap
      ((bicategoryCells m).compLines (a := A) (b := B) (c := D) (f := f) (g := companion ψ)
        (collarLines (S := f)) (productLines (S := companion ψ)))
      ((bicategoryCells m).compLines (a := A) (b := C) (c := D) (f := companion φ) (g := g)
        (productLines (S := companion φ)) (collarLines (S := g))) Θ')
    (hagree : K.Agree (A := A) (B := B) (C := C) (D := D) (f' := f) (p' := companion ψ)
      (k' := companion φ) (g' := g) Θ.1 Θ' (fun w => qF (K.bordPoint hA hB w))
      (fun v => qG (K.bordPoint hC hD v))) :
    K.Forwards hA hD (K.compCmp (mapCyl (X := A) (Y := B) qF) iP)
      (K.compCmp iQ (mapCyl (X := C) (Y := D) qG)) η η' := by
  subst hA hB hC hD
  obtain ⟨qP, hqP, hP'⟩ := hP
  obtain ⟨qQ, hqQ, hQ'⟩ := hQ
  refine (congrArg (Class.vcomp (hom₂ η)) ((congrArg (Class.vcomp _) (congrArg₂ Class.vcomp
    (congrArg (Class.hglue · _) hqQ) rfl)).trans
      (vcomp_hglue_ofDiffeo (K.compDiffeo Q G) qQ qG))).trans ?_
  refine (K.hom₂_square_eq hF hP' hQ' hG Θ hΘ' hlines hagree).trans ?_
  exact (congrArg (Class.vcomp · η') ((congrArg (Class.vcomp _) (congrArg₂ Class.vcomp rfl
    (congrArg (Class.hglue _) hqP))).trans
      (vcomp_hglue_ofDiffeo (K.compDiffeo F P) qF qP))).symm

end MonoidalCells

end BordismB
