/-
Bicoloured nets are the functors on bicoloured intervals that extend two nets.
-/
import Canon.ConformalNet.Defect
import Canon.Lemmas.Checks.ConformalNet.IntervalCategory
import Canon.Lemmas.ConformalNet.OrientedTensor

/-!
# Bicoloured nets as functors

Bicoloured segments, on which one colour or both occur, form a category with the embeddings that
keep the colours and the local coordinate. Bicoloured nets between two nets are functors on it.

## Main results

* `ConformalNet.isOrientedHom_iff_starAlgHom`: oriented homomorphisms are the normal homomorphisms
  to an algebra or to its opposite.
* `ConformalNet.BicolouredNet.bijOn_functor`: bicoloured nets are exactly the functors that extend
  the two nets.
* `ConformalNet.BicolouredNet.functor_identity_eq_forget`: the identity defect is the net after the
  functor that forgets the colours.
-/

open CategoryTheory VonNeumannAlgebra Checks.ConformalIntervals

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar intervalCategory

/-- A von Neumann algebra, as an object of the category with the normal homomorphisms and
antihomomorphisms. -/
structure OperatorAlgebra where
  /-- The algebra. -/
  alg : VonNeumannAlgCat.{0}

/-- The identity is a homomorphism. -/
theorem isOrientedHom_id (M : VonNeumannAlgCat.{0}) :
    IsOrientedHom True (LinearMap.id : M.Elements →ₗ[ℂ] M.Elements) :=
  ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun h => (h True.intro).elim,
    (NormalStarAlgHom.id M.alg).isNormal⟩

/-- **Oriented homomorphisms are the normal homomorphisms of star algebras to the algebra itself
when `p` holds, and to its opposite otherwise.** -/
theorem isOrientedHom_iff_starAlgHom {M N : VonNeumannAlgCat.{0}} {p : Prop}
    {φ : M.Elements →ₗ[ℂ] N.Elements} :
    IsOrientedHom p φ ↔
      (IsNormalMap fun x => ((φ x : N.Elements) : N.space →L[ℂ] N.space)) ∧
        (p → ∃ ψ : M.Elements →⋆ₐ[ℂ] N.Elements, ⇑ψ = φ) ∧
          (¬ p → ∃ ψ : M.Elements →⋆ₐ[ℂ] N.Elementsᵐᵒᵖ, ⇑ψ = MulOpposite.op ∘ φ) := by
  refine ⟨fun h => ⟨h.normal, fun hp => ⟨(h.toNormalStarAlgHom hp).toStarAlgHom, rfl⟩,
    fun hp => ⟨{
      toFun x := .op (φ x)
      map_one' := congrArg MulOpposite.op h.map_one
      map_mul' x y := congrArg MulOpposite.op (h.map_mul_rev hp x y)
      map_zero' := congrArg MulOpposite.op (map_zero φ)
      map_add' x y := congrArg MulOpposite.op (map_add φ x y)
      commutes' c := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact congrArg MulOpposite.op ((_root_.map_smul φ c 1).trans (congrArg (c • ·) h.map_one))
      map_star' x := congrArg MulOpposite.op (h.map_star x) }, rfl⟩⟩, fun ⟨hn, hp, hq⟩ => ?_⟩
  by_cases h : p
  · obtain ⟨ψ, hψ⟩ := hp h
    have e (x) : ψ x = φ x := congrFun hψ x
    exact ⟨(e 1).symm.trans (map_one ψ), fun x => by rw [← e, ← e]; exact map_star ψ x,
      fun _ x y => by rw [← e, ← e, ← e]; exact map_mul ψ x y, fun h' => (h' h).elim, hn⟩
  · obtain ⟨ψ, hψ⟩ := hq h
    have e (x) : (ψ x).unop = φ x := congrArg MulOpposite.unop (congrFun hψ x)
    exact ⟨(e 1).symm.trans (congrArg MulOpposite.unop (map_one ψ)),
      fun x => by rw [← e, ← e]; exact congrArg MulOpposite.unop (map_star ψ x),
      fun h' => (h h').elim,
      fun _ x y => by rw [← e, ← e, ← e]; exact congrArg MulOpposite.unop (map_mul ψ x y), hn⟩

instance : Category OperatorAlgebra where
  Hom M N := {φ : M.alg.Elements →ₗ[ℂ] N.alg.Elements // ∃ p, IsOrientedHom p φ}
  id M := ⟨LinearMap.id, True, isOrientedHom_id M.alg⟩
  comp f g := ⟨g.1 ∘ₗ f.1, _, g.2.choose_spec.comp f.2.choose_spec Iff.rfl⟩

/-- A bicoloured segment, on which one colour or both occur. -/
inductive ColouredSegment
  /-- A white segment. -/
  | white (K : Interval)
  /-- A black segment. -/
  | black (K : Interval)
  /-- A segment with both colours. -/
  | both (I : BiInterval)

namespace ColouredSegment

/-- The segment without its colours. -/
def segment : ColouredSegment → Interval
  | white K => K
  | black K => K
  | both I => I.toInterval

/-- The white part. -/
def whitePart : (X : ColouredSegment) → Set X.segment.carrier
  | white _ => Set.univ
  | black _ => ∅
  | both _ => {x | (x : ℝ) ≤ 0}

/-- The black part. -/
def blackPart : (X : ColouredSegment) → Set X.segment.carrier
  | white _ => ∅
  | black _ => Set.univ
  | both _ => {x | 0 ≤ (x : ℝ)}

/-- The orientation is that of the line. -/
def IsPositive : ColouredSegment → Prop
  | white _ => True
  | black _ => True
  | both I => I.positive

/-- An embedding that keeps the colours and, where they meet, the local coordinate. -/
structure Emb (X Y : ColouredSegment) extends Interval.Emb X.segment Y.segment where
  /-- The white points are those that go to white ones. -/
  preimage_white : toFun ⁻¹' Y.whitePart = X.whitePart
  /-- The black points are those that go to black ones. -/
  preimage_black : toFun ⁻¹' Y.blackPart = X.blackPart
  /-- Near the colour change it is the identity of the coordinate. -/
  coordinate : X.whitePart.Nonempty → X.blackPart.Nonempty →
    ∃ ε > (0 : ℝ), ∀ x : X.segment.carrier, |(x : ℝ)| < ε → (toFun x : ℝ) = x

theorem Emb.ext {X Y : ColouredSegment} {f g : Emb X Y} (h : f.toEmb = g.toEmb) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category ColouredSegment where
  Hom := Emb
  id X := ⟨Interval.Emb.id X.segment, rfl, rfl, fun _ _ => ⟨1, one_pos, fun _ _ => rfl⟩⟩
  comp {X Y Z} f g := ⟨g.toEmb.comp f.toEmb, by
      rw [← f.preimage_white, ← g.preimage_white]
      rfl, by
      rw [← f.preimage_black, ← g.preimage_black]
      rfl, fun hw hb => by
      obtain ⟨ε, hε, hf⟩ := f.coordinate hw hb
      rw [← f.preimage_white] at hw
      rw [← f.preimage_black] at hb
      obtain ⟨δ, hδ, hg⟩ := g.coordinate (hw.elim fun x hx => ⟨_, hx⟩)
        (hb.elim fun x hx => ⟨_, hx⟩)
      refine ⟨min ε δ, lt_min hε hδ, fun x hx => ?_⟩
      have h := hf x (hx.trans_le (min_le_left _ _))
      exact (hg _ (h.symm ▸ hx.trans_le (min_le_right _ _))).trans h⟩

variable {K L : Interval} {I J : BiInterval}

/-- Colour preserving embeddings of a white segment into one of both colours. -/
def whiteEquiv : (white K ⟶ both I) ≃ BiInterval.WhiteEmb K I where
  toFun f := ⟨f.toEmb, fun x => lt_of_not_ge fun h =>
    (f.preimage_black.subset (show x ∈ f.toFun ⁻¹' (both I).blackPart from h)).elim⟩
  invFun g := ⟨g.toEmb, Set.eq_univ_of_forall fun x => (g.neg x).le,
    Set.eq_empty_of_forall_notMem fun x h => (g.neg x).not_ge h,
    fun _ h => h.elim fun _ h => h.elim⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Colour preserving embeddings of a black segment into one of both colours. -/
def blackEquiv : (black K ⟶ both I) ≃ BiInterval.BlackEmb K I where
  toFun f := ⟨f.toEmb, fun x => lt_of_not_ge fun h =>
    (f.preimage_white.subset (show x ∈ f.toFun ⁻¹' (both I).whitePart from h)).elim⟩
  invFun g := ⟨g.toEmb, Set.eq_empty_of_forall_notMem fun x h => (g.pos x).not_ge h,
    Set.eq_univ_of_forall fun x => (g.pos x).le, fun h => h.elim fun _ h => h.elim⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An embedding of segments with both colours keeps the two parts. -/
theorem preimage_parts (g : BiInterval.Emb I J) :
    g.toFun ⁻¹' (both J).whitePart = (both I).whitePart ∧
      g.toFun ⁻¹' (both J).blackPart = (both I).blackPart := by
  obtain ⟨ε, hε, h⟩ := g.eq_self_near
  have h0 (x : I.toInterval.carrier) (hx : (x : ℝ) = 0) : (g.toFun x : ℝ) = 0 :=
    (h x (by simpa [hx])).trans hx
  exact ⟨Set.ext fun x => ⟨fun hx => not_lt.1 fun h => (g.apply_pos h).not_ge hx,
      fun hx => (lt_or_eq_of_le hx).elim (fun h => (g.apply_neg h).le) fun h => (h0 x h).le⟩,
    Set.ext fun x => ⟨fun hx => not_lt.1 fun h => (g.apply_neg h).not_ge hx,
      fun hx => (lt_or_eq_of_le hx).elim (fun h => (g.apply_pos h).le) fun h => (h0 x h.symm).ge⟩⟩

/-- Colour preserving embeddings of segments with both colours. -/
def bothEquiv : (both I ⟶ both J) ≃ BiInterval.Emb I J where
  toFun f := ⟨f.toEmb, f.coordinate ⟨⟨I.lo, I.toInterval.lo_mem⟩, I.lo_neg.le⟩
    ⟨⟨I.hi, I.toInterval.hi_mem⟩, I.hi_pos.le⟩⟩
  invFun g := ⟨g.toEmb, (preimage_parts g).1, (preimage_parts g).2, fun _ _ => g.eq_self_near⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem isEmpty_white_black : IsEmpty (white K ⟶ black L) :=
  ⟨fun f => (f.preimage_white.superset (Set.mem_univ ⟨K.lo, K.lo_mem⟩)).elim⟩

theorem isEmpty_black_white : IsEmpty (black K ⟶ white L) :=
  ⟨fun f => (f.preimage_black.superset (Set.mem_univ ⟨K.lo, K.lo_mem⟩)).elim⟩

theorem isEmpty_both_white : IsEmpty (both I ⟶ white L) :=
  ⟨fun f => (f.preimage_black.superset
    (show ⟨I.hi, I.toInterval.hi_mem⟩ ∈ (both I).blackPart from I.hi_pos.le)).elim⟩

theorem isEmpty_both_black : IsEmpty (both I ⟶ black L) :=
  ⟨fun f => (f.preimage_white.superset
    (show ⟨I.lo, I.toInterval.lo_mem⟩ ∈ (both I).whitePart from I.lo_neg.le)).elim⟩

/-- The white segments. -/
def whites : Interval ⥤ ColouredSegment where
  obj := white
  map f := ⟨f, rfl, rfl, fun _ h => h.elim fun _ h => h.elim⟩

/-- The black segments. -/
def blacks : Interval ⥤ ColouredSegment where
  obj := black
  map f := ⟨f, rfl, rfl, fun h => h.elim fun _ h => h.elim⟩

/-- An embedding of bicoloured segments preserves the orientation when it is increasing exactly if
both are oriented as the line or neither is. -/
def Preserves {X Y : ColouredSegment} (f : X ⟶ Y) : Prop :=
  f.toEmb.IsPreserving ↔ (X.IsPositive ↔ Y.IsPositive)

end ColouredSegment

/-- A net as a functor. -/
@[simps]
def Net.functor (A : Net) : Interval ⥤ OperatorAlgebra where
  obj K := ⟨A.alg K⟩
  map f := ⟨A.map f, _, A.isOrientedHom f⟩
  map_id K := Subtype.ext (LinearMap.ext (A.map_id K))
  map_comp f g := Subtype.ext (LinearMap.ext (A.map_comp g f))

open ColouredSegment

variable {A B : Net}

/-- The algebra of a bicoloured segment. -/
def BicolouredNet.algebra (D : BicolouredNet A B) : ColouredSegment → OperatorAlgebra
  | .white K => ⟨A.alg K⟩
  | .black K => ⟨B.alg K⟩
  | .both I => ⟨D.alg I⟩

/-- The map of an embedding of bicoloured segments. -/
def BicolouredNet.colouredMap (D : BicolouredNet A B) :
    ∀ {X Y : ColouredSegment}, (X ⟶ Y) → (D.algebra X ⟶ D.algebra Y)
  | .white _, .white _, f => ⟨A.map f.toEmb, _, A.isOrientedHom _⟩
  | .black _, .black _, f => ⟨B.map f.toEmb, _, B.isOrientedHom _⟩
  | .both _, .both _, f => ⟨D.map (bothEquiv f), _, D.map_oriented _⟩
  | .white _, .both _, f => ⟨D.white (whiteEquiv f), _, D.white_oriented _⟩
  | .black _, .both _, f => ⟨D.black (blackEquiv f), _, D.black_oriented _⟩
  | .white _, .black _, f => (isEmpty_white_black.false f).elim
  | .black _, .white _, f => (isEmpty_black_white.false f).elim
  | .both _, .white _, f => (isEmpty_both_white.false f).elim
  | .both _, .black _, f => (isEmpty_both_black.false f).elim

/-- A bicoloured net as a functor on all bicoloured segments. -/
def BicolouredNet.functor (D : BicolouredNet A B) : ColouredSegment ⥤ OperatorAlgebra where
  obj := D.algebra
  map := D.colouredMap
  map_id
    | .white K => Subtype.ext (LinearMap.ext (A.map_id K))
    | .black K => Subtype.ext (LinearMap.ext (B.map_id K))
    | .both I => Subtype.ext (LinearMap.ext (D.map_id I))
  map_comp {X Y Z} f g := by
    match X, Y, Z, f, g with
    | .white _, .white _, .white _, f, g =>
      exact Subtype.ext (LinearMap.ext (A.map_comp g.toEmb f.toEmb))
    | .black _, .black _, .black _, f, g =>
      exact Subtype.ext (LinearMap.ext (B.map_comp g.toEmb f.toEmb))
    | .white _, .white _, .both _, f, g =>
      exact Subtype.ext (LinearMap.ext (D.white_comp (whiteEquiv g) f.toEmb))
    | .black _, .black _, .both _, f, g =>
      exact Subtype.ext (LinearMap.ext (D.black_comp (blackEquiv g) f.toEmb))
    | .white _, .both _, .both _, f, g =>
      exact Subtype.ext (LinearMap.ext (D.map_white (bothEquiv g) (whiteEquiv f)))
    | .black _, .both _, .both _, f, g =>
      exact Subtype.ext (LinearMap.ext (D.map_black (bothEquiv g) (blackEquiv f)))
    | .both _, .both _, .both _, f, g =>
      exact Subtype.ext (LinearMap.ext (D.map_comp (bothEquiv g) (bothEquiv f)))
    | .white _, .black _, _, f, _ => exact (isEmpty_white_black.false f).elim
    | .black _, .white _, _, f, _ => exact (isEmpty_black_white.false f).elim
    | .both _, .white _, _, f, _ => exact (isEmpty_both_white.false f).elim
    | .both _, .black _, _, f, _ => exact (isEmpty_both_black.false f).elim
    | .white _, .white _, .black _, _, g => exact (isEmpty_white_black.false g).elim
    | .black _, .black _, .white _, _, g => exact (isEmpty_black_white.false g).elim
    | _, .both _, .white _, _, g => exact (isEmpty_both_white.false g).elim
    | _, .both _, .black _, _, g => exact (isEmpty_both_black.false g).elim

/-- The functor `F` on bicoloured segments **extends** the nets `A` and `B`: it is `A` on white
segments and `B` on black ones, takes the embeddings that preserve the orientation to homomorphisms
and the others to antihomomorphisms, and is isotonic on the segments with both colours. -/
structure Extends (A B : Net) (F : ColouredSegment ⥤ OperatorAlgebra) : Prop where
  /-- On white segments it is `A`. -/
  white : whites ⋙ F = A.functor
  /-- On black segments it is `B`. -/
  black : blacks ⋙ F = B.functor
  /-- Homomorphisms and antihomomorphisms are as the orientations say. -/
  oriented : ∀ {X Y : ColouredSegment} (f : X ⟶ Y), IsOrientedHom (Preserves f) (F.map f).1
  /-- Isotony. -/
  injective : ∀ {I J : BiInterval} (f : both I ⟶ both J), Function.Injective (F.map f).1

theorem preserves_both_iff {I J : BiInterval} (f : both I ⟶ both J) :
    Preserves f ↔ (bothEquiv f).IsPreserving := by
  show (f.toEmb.IsPreserving ↔ (I.positive = true ↔ J.positive = true)) ↔ I.positive = J.positive
  rw [iff_true_intro (show f.toEmb.IsPreserving from (bothEquiv f).strictMono), true_iff,
    Bool.coe_iff_coe]

theorem preserves_white_iff {K : Interval} {I : BiInterval} (f : .white K ⟶ both I) :
    Preserves f ↔ (whiteEquiv f).IsPreserving :=
  iff_congr Iff.rfl (iff_of_eq (true_iff _))

theorem preserves_black_iff {K : Interval} {I : BiInterval} (f : .black K ⟶ both I) :
    Preserves f ↔ (blackEquiv f).IsPreserving :=
  iff_congr Iff.rfl (iff_of_eq (true_iff _))

theorem IsOrientedHom.congr {M N : VonNeumannAlgCat.{0}} {p q : Prop}
    {φ : M.Elements →ₗ[ℂ] N.Elements} (h : IsOrientedHom p φ) (hpq : q ↔ p) : IsOrientedHom q φ :=
  propext hpq ▸ h

/-- The functor of a bicoloured net extends the two nets. -/
theorem BicolouredNet.extends (D : BicolouredNet A B) : Extends A B D.functor where
  white := rfl
  black := rfl
  oriented {X Y} f := by
    match X, Y, f with
    | .white _, .white _, f => exact (A.isOrientedHom f.toEmb).congr (iff_true_right Iff.rfl)
    | .black _, .black _, f => exact (B.isOrientedHom f.toEmb).congr (iff_true_right Iff.rfl)
    | .both _, .both _, f => exact (D.map_oriented (bothEquiv f)).congr (preserves_both_iff f)
    | .white _, .both _, f => exact (D.white_oriented (whiteEquiv f)).congr (preserves_white_iff f)
    | .black _, .both _, f => exact (D.black_oriented (blackEquiv f)).congr (preserves_black_iff f)
    | .white _, .black _, f => exact (isEmpty_white_black.false f).elim
    | .black _, .white _, f => exact (isEmpty_black_white.false f).elim
    | .both _, .white _, f => exact (isEmpty_both_white.false f).elim
    | .both _, .black _, f => exact (isEmpty_both_black.false f).elim
  injective f := D.map_injective (bothEquiv f)

/-- A morphism between equal objects followed by an oriented homomorphism. -/
theorem isOrientedHom_eqToHom_comp {M N P : OperatorAlgebra} (h : M = N) {f : N ⟶ P} {p : Prop}
    (hf : IsOrientedHom p f.1) : IsOrientedHom p (eqToHom h ≫ f).1 := by
  subst h
  exact hf

/-- Two functors that agree on a morphism `f`, before a further morphism. -/
theorem eqToHom_comp_map {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (h : F = G)
    {X Y : C} (f : X ⟶ Y) {Z : D} (k : F.obj Y ⟶ Z) :
    eqToHom (Functor.congr_obj h X).symm ≫ F.map f ≫ k =
      G.map f ≫ eqToHom (Functor.congr_obj h Y).symm ≫ k := by
  subst h
  simp

/-- The bicoloured net of a functor that extends two nets. -/
def Extends.net {F : ColouredSegment ⥤ OperatorAlgebra} (h : Extends A B F) :
    BicolouredNet A B where
  alg I := (F.obj (both I)).alg
  map f := (F.map (bothEquiv.symm f)).1
  white {K _} g := (eqToHom (Functor.congr_obj h.white K).symm ≫ F.map (whiteEquiv.symm g)).1
  black {K _} g := (eqToHom (Functor.congr_obj h.black K).symm ≫ F.map (blackEquiv.symm g)).1
  map_oriented f := (h.oriented _).congr (preserves_both_iff (bothEquiv.symm f)).symm
  white_oriented g := isOrientedHom_eqToHom_comp _
    ((h.oriented _).congr (preserves_white_iff (whiteEquiv.symm g)).symm)
  black_oriented g := isOrientedHom_eqToHom_comp _
    ((h.oriented _).congr (preserves_black_iff (blackEquiv.symm g)).symm)
  map_injective f := h.injective _
  map_id I x := LinearMap.congr_fun (congrArg Subtype.val (F.map_id (both I))) x
  map_comp g f x := LinearMap.congr_fun (congrArg Subtype.val
    (F.map_comp (bothEquiv.symm f) (bothEquiv.symm g))) x
  white_comp g f x := by
    refine LinearMap.congr_fun (congrArg Subtype.val (Eq.trans ?_
      (eqToHom_comp_map h.white f (F.map (whiteEquiv.symm g))))) x
    exact congrArg (_ ≫ ·) (F.map_comp (whites.map f) (whiteEquiv.symm g))
  black_comp g f x := by
    refine LinearMap.congr_fun (congrArg Subtype.val (Eq.trans ?_
      (eqToHom_comp_map h.black f (F.map (blackEquiv.symm g))))) x
    exact congrArg (_ ≫ ·) (F.map_comp (blacks.map f) (blackEquiv.symm g))
  map_white f g x := LinearMap.congr_fun (congrArg Subtype.val
    (congrArg (_ ≫ ·) (F.map_comp (whiteEquiv.symm g) (bothEquiv.symm f)))) x
  map_black f g x := LinearMap.congr_fun (congrArg Subtype.val
    (congrArg (_ ≫ ·) (F.map_comp (blackEquiv.symm g) (bothEquiv.symm f)))) x

theorem Extends.functor_net {F : ColouredSegment ⥤ OperatorAlgebra} (h : Extends A B F) :
    h.net.functor = F := by
  refine CategoryTheory.Functor.ext (fun X => ?_) fun X Y f => ?_
  · match X with
    | .white K => exact (Functor.congr_obj h.white K).symm
    | .black K => exact (Functor.congr_obj h.black K).symm
    | .both I => rfl
  · match X, Y, f with
    | .white _, .white _, f => exact Functor.congr_hom h.white.symm f.toEmb
    | .black _, .black _, f => exact Functor.congr_hom h.black.symm f.toEmb
    | .both _, .both _, f => rfl
    | .white _, .both _, f => rfl
    | .black _, .both _, f => rfl
    | .white _, .black _, f => exact (isEmpty_white_black.false f).elim
    | .black _, .white _, f => exact (isEmpty_black_white.false f).elim
    | .both _, .white _, f => exact (isEmpty_both_white.false f).elim
    | .both _, .black _, f => exact (isEmpty_both_black.false f).elim

/-- **Bicoloured nets from `A` to `B` are exactly the functors on bicoloured segments that extend
`A` and `B`.** -/
theorem BicolouredNet.bijOn_functor (A B : Net) :
    Set.BijOn (fun D : BicolouredNet A B => D.functor) Set.univ {F | Extends A B F} :=
  ⟨fun D _ => D.extends, fun D _ E _ (h : D.functor = E.functor) => by
    have key {F G : ColouredSegment ⥤ OperatorAlgebra} (hF : Extends A B F) (hG : Extends A B G)
        (h : F = G) : hF.net = hG.net := by
      subst h
      rfl
    exact key D.extends E.extends h, fun F hF => ⟨Extends.net hF, trivial, hF.functor_net⟩⟩

namespace ColouredSegment

/-- A bicoloured segment without its colours, as a segment with the usual orientation. -/
def uncoloured : ColouredSegment → Interval
  | white K => K
  | black K => K
  | both I => I.oriented

/-- The passage to the segment with the usual orientation. -/
def toUncoloured : (X : ColouredSegment) → Interval.Emb X.segment X.uncoloured
  | white K => Interval.Emb.id K
  | black K => Interval.Emb.id K
  | both I => I.toOriented

/-- The passage back. -/
def ofUncoloured : (X : ColouredSegment) → Interval.Emb X.uncoloured X.segment
  | white K => Interval.Emb.id K
  | black K => Interval.Emb.id K
  | both I => I.ofOriented

theorem ofUncoloured_comp_toUncoloured : ∀ X : ColouredSegment,
    X.ofUncoloured.comp X.toUncoloured = Interval.Emb.id X.segment
  | white _ => rfl
  | black _ => rfl
  | both I => I.ofOriented_comp_toOriented

theorem toUncoloured_comp_ofUncoloured : ∀ X : ColouredSegment,
    X.toUncoloured.comp X.ofUncoloured = Interval.Emb.id X.uncoloured
  | white _ => rfl
  | black _ => rfl
  | both I => Interval.Emb.ext (funext fun t => Subtype.ext (I.sign_mul_sign_mul t))

/-- The functor that forgets the colours. -/
def forget : ColouredSegment ⥤ Interval where
  obj := uncoloured
  map {X Y} f := Y.toUncoloured.comp (f.toEmb.comp X.ofUncoloured)
  map_id X := X.toUncoloured_comp_ofUncoloured
  map_comp {X Y Z} f g := by
    show Z.toUncoloured.comp (g.toEmb.comp ((Interval.Emb.id Y.segment).comp
      (f.toEmb.comp X.ofUncoloured))) = _
    rw [← Y.ofUncoloured_comp_toUncoloured]
    rfl

end ColouredSegment

/-- **The identity defect of a net is the net after the functor that forgets the colours.** -/
theorem BicolouredNet.functor_identity_eq_forget (A : Net) :
    (identity A).functor = ColouredSegment.forget ⋙ A.functor := by
  refine CategoryTheory.Functor.ext (fun X => ?_) fun X Y f => ?_
  · match X with
    | .white K => rfl
    | .black K => rfl
    | .both I => rfl
  · match X, Y, f with
    | .white _, .white _, f => rfl
    | .black _, .black _, f => rfl
    | .both _, .both _, f => rfl
    | .white _, .both _, f => rfl
    | .black _, .both _, f => rfl
    | .white _, .black _, f => exact (isEmpty_white_black.false f).elim
    | .black _, .white _, f => exact (isEmpty_black_white.false f).elim
    | .both _, .white _, f => exact (isEmpty_both_white.false f).elim
    | .both _, .black _, f => exact (isEmpty_both_black.false f).elim

end ConformalNet

end
