import Canon.Lemmas.ComplementaryLemmas.CylinderEnds
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.MorphismProperty.IsSmall
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# Sets with an idempotent map

In the category of sets `X` with a map `e : X → X` such that `e ∘ e = e`, the map `e` itself is an
endomorphism of the identity functor, other than the identity.
-/

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas

/-- The category of sets with an idempotent map. -/
abbrev IdempotentMap : Type 1 := SingleObj (ZMod 2) ⥤ Type

namespace IdempotentMap

/-- The underlying set. -/
abbrev carrier (X : IdempotentMap) : Type := X.obj (SingleObj.star _)

/-- The idempotent map. -/
def e {X : IdempotentMap} : X.carrier → X.carrier :=
  X.map (X := SingleObj.star _) (Y := SingleObj.star _) (0 : ZMod 2)

theorem map_eq (X : IdempotentMap) (m : ZMod 2) (x : X.carrier) :
    X.map (X := SingleObj.star _) (Y := SingleObj.star _) m x = if m = 0 then e x else x := by
  fin_cases m
  · rfl
  · exact congrArg (fun f => f x) (X.map_id _)

@[simp]
theorem e_e {X : IdempotentMap} (x : X.carrier) : e (e x) = e x :=
  (congrArg (fun f => f x) (X.map_comp (X := SingleObj.star _) (Y := SingleObj.star _)
    (Z := SingleObj.star _) (0 : ZMod 2) (0 : ZMod 2))).symm

/-- The map of underlying sets. -/
abbrev fn {X Y : IdempotentMap} (f : X ⟶ Y) : X.carrier → Y.carrier :=
  f.app (SingleObj.star _)

theorem fn_e {X Y : IdempotentMap} (f : X ⟶ Y) (x : X.carrier) : fn f (e x) = e (fn f x) :=
  NatTrans.naturality_apply f (0 : ZMod 2) x

theorem fn_injective {X Y : IdempotentMap} {f g : X ⟶ Y} (h : ∀ x, fn f x = fn g x) : f = g :=
  NatTrans.ext (funext fun _ => by ext x; exact h x)

/-- The map of sets with an idempotent map that is given by a map `f` with `f ∘ e = e ∘ f`. -/
def homMk {X Y : IdempotentMap} (f : X.carrier → Y.carrier) (hf : ∀ x, f (e x) = e (f x)) :
    X ⟶ Y where
  app _ := ↾f
  naturality _ _ m := by
    ext x
    change f (X.map m x) = Y.map m (f x)
    rw [map_eq, map_eq]
    split_ifs
    · exact hf x
    · rfl

/-- A set with a given idempotent map. -/
def mk (X : Type) (f : X → X) (hf : ∀ x, f (f x) = f x) : IdempotentMap where
  obj _ := X
  map (m : ZMod 2) := ↾fun x => if m = 0 then f x else x
  map_id _ := by
    ext x
    exact (if_neg one_ne_zero : (if (1 : ZMod 2) = 0 then f x else x) = x)
  map_comp (m n : ZMod 2) := by
    ext x
    change (if n * m = 0 then f x else x) = if n = 0 then f (if m = 0 then f x else x)
      else if m = 0 then f x else x
    have h (m : ZMod 2) : m = 0 ∨ m = 1 := by decide +revert
    obtain rfl | rfl := h m <;> obtain rfl | rfl := h n <;> simp [hf]

theorem e_mk (X : Type) (f : X → X) (hf : ∀ x, f (f x) = f x) (x : X) :
    e (X := mk X f hf) x = f x :=
  (if_pos rfl : (if (0 : ZMod 2) = 0 then f x else x) = f x)

/-- The point. -/
abbrev point : IdempotentMap := mk Unit id fun _ => rfl

/-- The idempotent map of `threePoints`. -/
def collapse (x : Option Bool) : Option Bool := if x = some true then none else x

/-- The set with the elements `a`, `y`, `e y`, where `e a = a`. -/
abbrev threePoints : IdempotentMap := mk (Option Bool) collapse (by decide)

/-- The inclusion of the point `e y` in the set with the elements `a`, `y`, `e y`. -/
def generator : point ⟶ threePoints :=
  homMk (fun _ => none) fun _ => (e_mk (Option Bool) collapse _ none).symm

/-- The class with the one element `generator`. -/
abbrev generators : MorphismProperty IdempotentMap :=
  MorphismProperty.ofHoms fun _ : Unit => generator

theorem exists_lift {X Y : IdempotentMap} {p : X ⟶ Y} (hp : generators.rlp p) {x : X.carrier}
    (hx : e x = x) {b y : Y.carrier} (hb : e b = b) (hy : e y = fn p x) :
    ∃ a z, e a = a ∧ fn p a = b ∧ e z = x ∧ fn p z = y := by
  let t : point ⟶ X := homMk (fun _ => x) fun _ => hx.symm
  let u : threePoints ⟶ Y := homMk (fun c : Option Bool => c.elim (fn p x) fun c => cond c y b)
    (by
      rintro (_ | _ | _) <;> rw [e_mk]
      · exact (congrArg (fn p) hx).symm.trans (fn_e p x)
      · exact hb.symm
      · exact hy.symm)
  have := hp _ ⟨()⟩
  have sq : CommSq t generator p u := ⟨fn_injective fun _ => rfl⟩
  have h (c : threePoints.carrier) : fn p (fn sq.lift c) = fn u c :=
    congrArg (fun f => fn f c) sq.fac_right
  have h' (c : Option Bool) : e (fn sq.lift c) = fn sq.lift (collapse c) :=
    (fn_e sq.lift c).symm.trans (congrArg (fn sq.lift) (e_mk (Option Bool) collapse _ c))
  exact ⟨fn sq.lift (some false : Option Bool), fn sq.lift (some true : Option Bool), h' _, h _,
    (h' (some true)).trans (congrArg (fun f => fn f ()) sq.fac_left), h _⟩

/-- The injective maps whose source is nonempty if their target is. -/
def nonemptyMono : MorphismProperty IdempotentMap := fun K L f =>
  Function.Injective (fn f) ∧ (Nonempty L.carrier → Nonempty K.carrier)

theorem llp_rlp_generators : generators.rlp.llp = nonemptyMono := by
  ext K L f
  constructor
  · intro hf
    refine ⟨fun a b hab => ?_, fun ⟨l⟩ => ?_⟩
    · have hp : generators.rlp (homMk (fun _ => ()) fun _ => rfl : K ⟶ point) := by
        rintro _ _ _ ⟨⟨⟩⟩
        exact ⟨fun {t _} _ => ⟨⟨{
          l := homMk (fun _ => fn t ()) fun _ => fn_e t ()
          fac_left := rfl
          fac_right := rfl }⟩⟩⟩
      have := hf _ hp
      have sq : CommSq (𝟙 K) f (homMk (fun _ => ()) fun _ => rfl : K ⟶ point)
        (homMk (fun _ => ()) fun _ => rfl) := ⟨rfl⟩
      have h (k : K.carrier) : fn sq.lift (fn f k) = k := congrArg (fun g => fn g k) sq.fac_left
      rw [← h a, hab, h]
    · by_contra hK
      have hp : generators.rlp f := by
        rintro _ _ _ ⟨⟨⟩⟩
        exact ⟨fun {t _} _ => (hK ⟨fn t ()⟩).elim⟩
      have := hf _ hp
      have sq : CommSq (𝟙 K) f f (𝟙 L) := ⟨rfl⟩
      exact hK ⟨fn sq.lift l⟩
  · rintro ⟨hf, hne⟩ X Y p hp
    refine ⟨fun {t b} sq => ?_⟩
    have hsq (k : K.carrier) : fn p (fn t k) = fn b (fn f k) := congrArg (fun g => fn g k) sq.w
    have fixed (l : L.carrier) (hl : e l = l) : ∃ x : X.carrier, e x = x ∧ fn p x = fn b l ∧
        ∀ k, fn f k = l → x = fn t k := by
      by_cases hk : ∃ k, fn f k = l
      · obtain ⟨k, rfl⟩ := hk
        refine ⟨fn t k, ?_, hsq k, fun k' h => by rw [hf h]⟩
        rw [← fn_e, hf ((fn_e f k).trans hl)]
      · obtain ⟨k⟩ := hne ⟨l⟩
        obtain ⟨a, -, ha, h, -⟩ := exists_lift hp (x := fn t (e k)) (b := fn b l)
          (y := fn p (fn t (e k))) (by rw [← fn_e, e_e]) (by rw [← fn_e, hl])
          (by rw [← fn_e, ← fn_e, e_e])
        exact ⟨a, ha, h, fun k' h' => (hk ⟨k', h'⟩).elim⟩
    choose g hg hgp hgf using fixed
    have key (l : L.carrier) : ∃ x : X.carrier, e x = g (e l) (e_e l) ∧ fn p x = fn b l ∧
        (∀ k, fn f k = l → x = fn t k) ∧ ∀ h : e l = l, x = g l h := by
      by_cases hl : e l = l
      · have h (m) (hm : e m = m) (h : m = l) : g m hm = g l hl := by
          subst h
          rfl
        exact ⟨g l hl, (hg l hl).trans (h _ _ hl).symm, hgp l hl, hgf l hl, fun _ => rfl⟩
      by_cases hk : ∃ k, fn f k = l
      · obtain ⟨k, rfl⟩ := hk
        exact ⟨fn t k, (fn_e t k).symm.trans (hgf _ _ (e k) (fn_e f k)).symm, hsq k,
          fun k' h => by rw [hf h], fun h => (hl h).elim⟩
      · obtain ⟨-, z, -, -, hz, hz'⟩ := exists_lift hp (hg _ (e_e l))
          (b := fn p (g (e l) (e_e l))) (y := fn b l) (by rw [← fn_e, hg])
          (by rw [hgp, fn_e])
        exact ⟨z, hz, hz', fun k' h' => (hk ⟨k', h'⟩).elim, fun h => (hl h).elim⟩
    choose G hG hGp hGf hGg using key
    exact ⟨⟨{
      l := homMk G fun l => (hGg (e l) (e_e l)).trans (hG l).symm
      fac_left := fn_injective fun k => hGf _ k rfl
      fac_right := fn_injective hGp }⟩⟩

theorem mono_iff {X Y : IdempotentMap} (f : X ⟶ Y) : Mono f ↔ Function.Injective (fn f) := by
  rw [NatTrans.mono_iff_mono_app]
  exact ⟨fun h => (mono_iff_injective _).1 (h _), fun h _ => (mono_iff_injective _).2 h⟩

theorem generators_le : generators ≤ MorphismProperty.monomorphisms IdempotentMap := by
  rintro _ _ _ ⟨⟨⟩⟩
  exact (mono_iff _).2 fun _ _ _ => rfl

/-- A map out of a pushout is injective if its two parts are, and if they meet only in the common
part. -/
theorem injective_pushout_desc {X Y Z T : IdempotentMap} {f : X ⟶ Y} {g : X ⟶ Z} {a : Y ⟶ T}
    {b : Z ⟶ T} (h : f ≫ a = g ≫ b) (ha : Function.Injective (fn a))
    (hb : Function.Injective (fn b)) (hab : ∀ y z, fn a y = fn b z → ∃ x, fn f x = y ∧ fn g x = z) :
    Function.Injective (fn (pushout.desc a b h)) := by
  have hl (y) : fn (pushout.desc a b h) (fn (pushout.inl f g) y) = fn a y :=
    congrArg (fun k => fn k y) (pushout.inl_desc a b h)
  have hr (z) : fn (pushout.desc a b h) (fn (pushout.inr f g) z) = fn b z :=
    congrArg (fun k => fn k z) (pushout.inr_desc a b h)
  have hc (x) : fn (pushout.inl f g) (fn f x) = fn (pushout.inr f g) (fn g x) :=
    congrArg (fun k => fn k x) (pushout.condition (f := f) (g := g))
  have hs (w : (pushout f g).carrier) :
      (∃ y, w = fn (pushout.inl f g) y) ∨ ∃ z, w = fn (pushout.inr f g) z := by
    obtain ⟨_ | _ | _, y, hy⟩ := FunctorToTypes.jointly_surjective' (F := span f g) _ w
    · exact .inl ⟨fn f y, hy.trans (congrArg (fun k => fn k y)
        (colimit.w (span f g) WalkingSpan.Hom.fst).symm)⟩
    · exact .inl ⟨y, hy⟩
    · exact .inr ⟨y, hy⟩
  intro v w hvw
  obtain ⟨y, rfl⟩ | ⟨z, rfl⟩ := hs v <;> obtain ⟨y', rfl⟩ | ⟨z', rfl⟩ := hs w
  · rw [hl, hl] at hvw
    rw [ha hvw]
  · rw [hl, hr] at hvw
    obtain ⟨x, rfl, rfl⟩ := hab _ _ hvw
    exact hc x
  · rw [hl, hr] at hvw
    obtain ⟨x, rfl, rfl⟩ := hab _ _ hvw.symm
    exact (hc x).symm
  · rw [hr, hr] at hvw
    rw [hb hvw]

/-- The cylinder `X × {0, 1}`. -/
abbrev cylinder : IdempotentMap ⥤ IdempotentMap :=
  MonoidalCategory.tensorRight (mk Bool id fun _ => rfl)

theorem e_cylinder {X : IdempotentMap} (x : X.carrier) (c : Bool) :
    e (X := cylinder.obj X) (x, c) = (e x, c) :=
  Prod.ext rfl (e_mk Bool id _ c)

/-- The end `c` of the cylinder. -/
abbrev cylinderEnd (c : Bool) : 𝟭 _ ⟶ cylinder where
  app _ := homMk (fun x => (x, c)) fun x => (e_cylinder x c).symm
  naturality _ _ _ := rfl

/-- The map that is the idempotent map on the end `c`, and the identity on the other end. -/
def twist {X : IdempotentMap} (c : Bool) (p : X.carrier × Bool) : X.carrier :=
  if p.2 = c then e p.1 else p.1

/-- The projection of the cylinder that is the idempotent map on the end `c`, and the identity on
the other end. -/
abbrev twistedProjection (c : Bool) : cylinder ⟶ 𝟭 _ where
  app X := homMk (twist c) fun p : X.carrier × Bool =>
    (congrArg (twist c) (e_cylinder p.1 p.2)).trans (apply_ite e (p.2 = c) (e p.1) p.1).symm
  naturality X _ f := fn_injective fun p : X.carrier × Bool => by
    change twist c (fn f p.1, p.2) = fn f (twist c p)
    rw [twist, twist, apply_ite (fn f), fn_e]

theorem cylinderEnd_twistedProjection {c d : Bool} (h : c ≠ d) :
    cylinderEnd c ≫ twistedProjection d = 𝟙 _ :=
  NatTrans.ext (funext fun _ => fn_injective fun _ => if_neg h)

theorem mono_cylinder_map {X Y : IdempotentMap} (f : X ⟶ Y) (hf : Mono f) :
    Mono (cylinder.map f) := by
  rw [mono_iff] at hf ⊢
  rintro ⟨a, c⟩ ⟨b, d⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (h : (fn f a, c) = (fn f b, d))
  exact Prod.ext (hf h₁) h₂

/-- The ends of the cylinder are disjoint. -/
theorem cylinderEnd_disjoint {X Z : IdempotentMap} (a b : Z ⟶ X)
    (h : a ≫ (cylinderEnd false).app X = b ≫ (cylinderEnd true).app X) {W : IdempotentMap}
    (g g' : Z ⟶ W) : g = g' :=
  fn_injective fun z => Bool.noConfusion (congrArg
    (fun f : Z ⟶ cylinder.obj X => (show X.carrier × Bool from fn f z).2) h : false = true)

/-- The part of `K × {0, 1}` in an end of `L × {0, 1}` is the end of `K × {0, 1}`. -/
theorem isPullback_cylinderEnd (c : Bool) {K L : IdempotentMap} (j : K ⟶ L) (hj : Mono j) :
    IsPullback j ((cylinderEnd c).app K) ((cylinderEnd c).app L) (cylinder.map j) :=
  isPullback_of_section (cylinderEnd_twistedProjection (Bool.self_ne_not c)) j hj
    (mono_cylinder_map j hj)

/-- The map `{0, 1} × K ∪ {c} × L ⟶ {0, 1} × L` of a monomorphism `K ⟶ L`. -/
theorem nonemptyMono_endUnion (c : Bool) {K L : IdempotentMap} (j : K ⟶ L) (hj : Mono j) :
    nonemptyMono (pushout.desc (cylinder.map j) ((cylinderEnd c).app L)
      ((cylinderEnd c).naturality j).symm) := by
  refine ⟨injective_pushout_desc _ ((mono_iff _).1 (mono_cylinder_map j hj))
    (fun a b h => congrArg Prod.fst h) ?_, fun ⟨l, _⟩ => ⟨fn (pushout.inr _ j) l⟩⟩
  rintro ⟨k, c'⟩ l h
  obtain ⟨h₁, rfl⟩ := Prod.mk.inj (h : (fn j k, c') = (l, c))
  exact ⟨k, rfl, h₁⟩

/-- The inclusion of both ends is bijective. -/
theorem bijective_ends (X : IdempotentMap) : Function.Bijective
    (fn (coprod.desc ((cylinderEnd false).app X) ((cylinderEnd true).app X))) := by
  have hl (x : X.carrier) : fn (coprod.desc ((cylinderEnd false).app X) ((cylinderEnd true).app X))
      (fn coprod.inl x) = (x, false) :=
    congrArg (fun f => fn f x) (coprod.inl_desc ((cylinderEnd false).app X) _)
  have hr (x : X.carrier) : fn (coprod.desc ((cylinderEnd false).app X) ((cylinderEnd true).app X))
      (fn coprod.inr x) = (x, true) :=
    congrArg (fun f => fn f x) (coprod.inr_desc _ ((cylinderEnd true).app X))
  have hs (z : (X ⨿ X).carrier) : (∃ x, z = fn coprod.inl x) ∨ ∃ x, z = fn coprod.inr x := by
    obtain ⟨⟨_ | _⟩, x, hx⟩ := FunctorToTypes.jointly_surjective' (F := pair X X) _ z
    · exact .inl ⟨x, hx⟩
    · exact .inr ⟨x, hx⟩
  constructor
  · intro a b h
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hs a <;> obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ := hs b
    · rw [(Prod.mk.inj ((hl a).symm.trans (h.trans (hl b)))).1]
    · exact Bool.noConfusion (Prod.mk.inj ((hl a).symm.trans (h.trans (hr b)))).2
    · exact Bool.noConfusion (Prod.mk.inj ((hr a).symm.trans (h.trans (hl b)))).2
    · rw [(Prod.mk.inj ((hr a).symm.trans (h.trans (hr b)))).1]
  · rintro ⟨x, _ | _⟩
    · exact ⟨_, hl x⟩
    · exact ⟨_, hr x⟩

/-- The map `{0, 1} × K ∪ {0, 1} × L ⟶ {0, 1} × L` of a map `K ⟶ L` in `nonemptyMono`. -/
theorem nonemptyMono_boundaryUnion {K L : IdempotentMap} (j : K ⟶ L) (hj : nonemptyMono j)
    (h : coprod.desc ((cylinderEnd false).app K) ((cylinderEnd true).app K) ≫ cylinder.map j =
      coprod.map j j ≫ coprod.desc ((cylinderEnd false).app L) ((cylinderEnd true).app L)) :
    nonemptyMono (pushout.desc (cylinder.map j)
      (coprod.desc ((cylinderEnd false).app L) ((cylinderEnd true).app L)) h) := by
  refine ⟨injective_pushout_desc _
    ((mono_iff _).1 (mono_cylinder_map j ((mono_iff _).2 hj.1)))
    (bijective_ends L).1 fun y z h' => ?_, fun ⟨l, _⟩ =>
      ⟨fn (pushout.inr _ (coprod.map j j)) (fn coprod.inl l)⟩⟩
  obtain ⟨x, rfl⟩ := (bijective_ends K).2 y
  exact ⟨x, rfl, (bijective_ends L).1 ((congrArg (fun f => fn f x) h).symm.trans h')⟩

end IdempotentMap

end ComplementaryLemmas
