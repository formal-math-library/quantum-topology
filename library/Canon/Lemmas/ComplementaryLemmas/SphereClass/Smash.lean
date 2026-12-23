import Canon.Lemmas.ComplementaryLemmas.SphereClass.Products
import Canon.Lemmas.ComplementaryLemmas.SphereClass.Sphere
import Mathlib.Topology.LocalAtTarget

/-!
# Sphere classes and smash products

Let `S''` be the smash product of two spheres `S` and `S'`. The classes on `S × S'` that vanish on
both axes come from `S''`, so `S''` has a sphere class that becomes the product of given sphere
classes of `S` and `S'`.

* `ComplementaryLemmas.SphereClass.IsSmash.exists_pull_eq`
* `ComplementaryLemmas.SphereClass.IsSmash.exists_isSphereClass`
-/

universe u

open CategoryTheory Opposite TopPair unitInterval

namespace ComplementaryLemmas.SphereClass

/-- Classes on a contractible space that vanish at some point vanish. -/
theorem eq_zero_of_contractible (E : CohomologyTheory.{u}) (n : ℤ) {Z : TopCat.{u}}
    (hZ : ContractibleSpace Z) (z : Z) (a : (incl.op ⋙ E.A n).obj (op Z))
    (ha : pull E n (TopCat.ofHom (.const _ z) : pt ⟶ Z) a = 0) : a = 0 := by
  obtain ⟨z', h⟩ := id_nullhomotopic Z
  exact eq_zero_of_pull_eq_zero E n (p := toPt Z) (s := TopCat.ofHom (.const _ z'))
    (t := TopCat.ofHom (.const _ z)) h.symm rfl a ha

/-- Classes on a contractible space come from the point. -/
theorem exists_pull_toPt_eq (E : CohomologyTheory.{u}) (n : ℤ) {Z : TopCat.{u}}
    (hZ : ContractibleSpace Z) (a : (incl.op ⋙ E.A n).obj (op Z)) :
    ∃ a₀, pull E n (toPt Z) a₀ = a := by
  obtain ⟨z', h⟩ := id_nullhomotopic Z
  exact ⟨_, eq_pull_pull E n (p := toPt Z) (s := TopCat.ofHom (.const _ z'))
    (t := TopCat.ofHom (.const _ z')) h.symm rfl a⟩

/-- Constant maps of a contractible space are homotopic to the identity. -/
theorem homotopic_const_id {Z : Type*} [TopologicalSpace Z] [ContractibleSpace Z] (z : Z) :
    (ContinuousMap.const Z z).Homotopic (.id Z) := by
  obtain ⟨z', h⟩ := id_nullhomotopic Z
  obtain ⟨γ⟩ := PathConnectedSpace.joined z z'
  have h' : (ContinuousMap.const Z z).Homotopic (.const Z z') :=
    ⟨⟨γ.toContinuousMap.comp .fst, fun _ => γ.source, fun _ => γ.target⟩⟩
  exact h'.trans h.symm

variable {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {s a : S} {s' a' : S'}

/-- The complement of a point in a product of two spaces. -/
def offPoint (a : S) (a' : S') : Set (times (times pt.{u} S) S') := {x | x.2 ≠ a' ∨ x.1.2 ≠ a}

/-- The complement of a point in a product of two spaces, as a space. -/
abbrev offSpace (a : S) (a' : S') : TopCat.{u} := TopCat.of ↥(offPoint.{u} a a')

/-- A class on the product of two spheres that vanishes on both axes vanishes on the complement of a
point. -/
theorem pull_offPoint_eq_zero [T1Space S] [T1Space S'] [ContractibleSpace ({a}ᶜ : Set S)]
    [ContractibleSpace ({a'}ᶜ : Set S')] (hs : s ≠ a) (hs' : s' ≠ a') (E : CohomologyTheory.{u})
    (n : ℤ) (c : (incl.op ⋙ E.A (n + 1)).obj (op (times (times pt S) S')))
    (hc : pull E (n + 1) (slice (times pt S) s') c = 0)
    (hc' : pull E (n + 1) (timesMap (slice pt s) S') c = 0) :
    pull E (n + 1) (subsetIncl (offPoint a a')) c = 0 := by
  let B : Set (offSpace.{u} a a') := {x | x.1.2 ≠ a'}
  let U : Set (offSpace.{u} a a') := {x | x.1.1.2 = a}
  have hUc : IsClosed U := isClosed_singleton.preimage (by fun_prop)
  have hBo : IsOpen B := isClosed_singleton.isOpen_compl.preimage (by fun_prop)
  have hUB : closure U ⊆ interior B := by
    rw [hUc.closure_eq, hBo.interior_eq]
    exact fun x hx => x.2.resolve_right fun h => h hx
  have h₁ : pull E (n + 1) (complIncl U) (pull E (n + 1) (subsetIncl (offPoint a a')) c) = 0 := by
    obtain ⟨H⟩ := homotopic_const_id (⟨s, hs⟩ : ({a}ᶜ : Set S))
    let p : TopCat.of ↥Uᶜ ⟶ times pt S' := TopCat.ofHom ⟨fun x => (⟨⟩, x.1.1.2), by fun_prop⟩
    let t : times pt S' ⟶ TopCat.of ↥Uᶜ :=
      TopCat.ofHom ⟨fun y => ⟨⟨((⟨⟩, s), y.2), .inr hs⟩, hs⟩, by fun_prop⟩
    refine eq_zero_of_pull_eq_zero E (n + 1) (p := p) (s := t) (t := t) ?_ rfl _
      ((congrArg _ (pull_pull E _ _ _ c)).trans ((pull_pull E _ _ _ c).trans hc'))
    let F (q : I × ↥Uᶜ) : ({a}ᶜ : Set S) := H (q.1, ⟨q.2.1.1.1.2, q.2.2⟩)
    have hF : Continuous F := by fun_prop
    refine ⟨⟨⟨fun q => ⟨⟨((⟨⟩, (F q).1), q.2.1.1.2), .inr (F q).2⟩, (F q).2⟩, by fun_prop⟩,
      fun x => ?_, fun x => ?_⟩⟩
    · exact Subtype.ext (Subtype.ext (Prod.ext (Prod.ext rfl
        (congrArg Subtype.val (H.apply_zero _))) rfl))
    · exact Subtype.ext (Subtype.ext (Prod.ext (Prod.ext rfl
        (congrArg Subtype.val (H.apply_one _))) rfl))
  have h₂ : pull E (n + 1) (subsetIncl B) (pull E (n + 1) (subsetIncl (offPoint a a')) c) = 0 := by
    obtain ⟨H⟩ := homotopic_const_id (⟨s', hs'⟩ : ({a'}ᶜ : Set S'))
    let p : TopCat.of ↥B ⟶ times pt S := TopCat.ofHom ⟨fun x => x.1.1.1, by fun_prop⟩
    let t : times pt S ⟶ TopCat.of ↥B :=
      TopCat.ofHom ⟨fun y => ⟨⟨(y, s'), .inl hs'⟩, hs'⟩, by fun_prop⟩
    refine eq_zero_of_pull_eq_zero E (n + 1) (p := p) (s := t) (t := t) ?_ rfl _
      ((congrArg _ (pull_pull E _ _ _ c)).trans ((pull_pull E _ _ _ c).trans hc))
    let F (q : I × ↥B) : ({a'}ᶜ : Set S') := H (q.1, ⟨q.2.1.1.2, q.2.2⟩)
    have hF : Continuous F := by fun_prop
    refine ⟨⟨⟨fun q => ⟨⟨(q.2.1.1.1, (F q).1), .inl (F q).2⟩, (F q).2⟩, by fun_prop⟩,
      fun x => ?_, fun x => ?_⟩⟩
    · exact Subtype.ext (Subtype.ext (Prod.ext rfl (congrArg Subtype.val (H.apply_zero _))))
    · exact Subtype.ext (Subtype.ext (Prod.ext rfl (congrArg Subtype.val (H.apply_one _))))
  obtain ⟨w, hw⟩ := (exists_boundary_eq_iff E hUB n _).2 ⟨h₁, h₂⟩
  have hI : ContractibleSpace (inter B U) := by
    let e : inter B U ≃ₜ ({a}ᶜ : Set S) × ({a'}ᶜ : Set S') :=
      { toFun := fun x => (⟨x.1.1.1.1.2, x.1.2⟩, ⟨x.1.1.1.2, x.2⟩)
        invFun := fun y => ⟨⟨⟨((⟨⟩, y.1.1), y.2.1), .inl y.2.2⟩, y.1.2⟩, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact e.contractibleSpace
  obtain ⟨w₀, rfl⟩ := exists_pull_toPt_eq E n hI w
  rw [← hw]
  refine (boundary_eq_zero_iff E hUB n _).2 ⟨pull E n (toPt _) w₀, 0, ?_⟩
  rw [map_zero, add_zero, pull_pull]
  rfl

variable {S'' : Type} [TopologicalSpace S''] {s'' : S''}

/-- The map `κ` makes `S''` the smash product of `S` and `S'`: it collapses the two axes to a
point. -/
structure IsSmash (κ : C(S × S', S'')) (s : S) (s' : S') (s'' : S'') : Prop where
  surjective : Function.Surjective κ
  eq_iff (p : S × S') : κ p = s'' ↔ p.2 = s' ∨ p.1 = s
  eq_of_eq (p q : S × S') : κ p = κ q → κ p ≠ s'' → p = q

/-- Off the axes the collapse is a homeomorphism. -/
theorem IsSmash.exists_inverse [CompactSpace S] [CompactSpace S'] [T2Space S'']
    {κ : C(S × S', S'')} (hκ : IsSmash κ s s' s'') :
    ∃ r : C(({s''}ᶜ : Set S''), S × S'), ∀ w, κ (r w) = w := by
  let f : κ ⁻¹' {s''}ᶜ → ({s''}ᶜ : Set S'') := Set.restrictPreimage {s''}ᶜ κ
  have hf : Function.Bijective f := by
    refine ⟨fun p q h => Subtype.ext (hκ.eq_of_eq _ _ (congrArg Subtype.val h) p.2), fun w => ?_⟩
    obtain ⟨p, hp⟩ := hκ.surjective w
    exact ⟨⟨p, fun h => w.2 (hp.symm.trans h)⟩, Subtype.ext hp⟩
  let e := (Equiv.ofBijective f hf).toHomeomorphOfContinuousClosed
    (κ.continuous.restrictPreimage) (IsClosedMap.restrictPreimage κ.continuous.isClosedMap _)
  exact ⟨⟨fun w => (e.symm w).1, by fun_prop⟩, fun w => congrArg Subtype.val (e.apply_symm_apply w)⟩

/-- The map of products with the point that is induced by a map of a product. -/
def smashMap (κ : C(S × S', S'')) : times (times pt.{u} S) S' ⟶ times pt.{u} S'' :=
  TopCat.ofHom ⟨fun x => (⟨⟩, κ (x.1.2, x.2)), by fun_prop⟩

/-- A class on the product of two spheres that vanishes on both axes comes from their smash
product. -/
theorem IsSmash.exists_pull_eq [CompactSpace S] [CompactSpace S'] [T1Space S] [T1Space S']
    [T2Space S''] [PathConnectedSpace S'] [Nontrivial S] [Nontrivial S']
    (hS : ∀ a, ContractibleSpace ({a}ᶜ : Set S)) (hS' : ∀ a, ContractibleSpace ({a}ᶜ : Set S'))
    {κ : C(S × S', S'')} (hκ : IsSmash κ s s' s'') (E : CohomologyTheory.{u}) (k : ℤ)
    (c : (incl.op ⋙ E.A k).obj (op (times (times pt S) S')))
    (hc : pull E k (slice (times pt S) s') c = 0)
    (hc' : pull E k (timesMap (slice pt s) S') c = 0) :
    ∃ b, pull E k (smashMap κ) b = c := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨a, ha⟩ := exists_ne s
  obtain ⟨a', ha'⟩ := exists_ne s'
  have hκa : κ (a, a') ≠ s'' := fun h => ((hκ.eq_iff _).1 h).elim ha' ha
  let U : Set (times (times pt.{u} S) S') := {x | x.2 = s' ∨ x.1.2 = s}
  have hp₁ : Continuous fun x : times (times pt.{u} S) S' => x.1.2 := by fun_prop
  have hp₂ : Continuous fun x : times (times pt.{u} S) S' => x.2 := by fun_prop
  have hUc : IsClosed U :=
    (isClosed_singleton.preimage hp₂).union (isClosed_singleton.preimage hp₁)
  have hBo : IsOpen (offPoint.{u} a a') :=
    (isClosed_singleton.isOpen_compl.preimage hp₂).union
      (isClosed_singleton.isOpen_compl.preimage hp₁)
  have hUB : closure U ⊆ interior (offPoint.{u} a a') := by
    rw [hUc.closure_eq, hBo.interior_eq]
    rintro x (hx | hx)
    · exact .inl fun h => ha' (h.symm.trans hx)
    · exact .inr fun h => ha (h.symm.trans hx)
  have h₁ : pull E (n + 1) (complIncl U) c = 0 := by
    have := hS s
    have := hS' s'
    let e : ↥Uᶜ ≃ₜ ({s}ᶜ : Set S) × ({s'}ᶜ : Set S') :=
      { toFun := fun x => (⟨x.1.1.2, fun h => x.2 (.inr h)⟩, ⟨x.1.2, fun h => x.2 (.inl h)⟩)
        invFun := fun y => ⟨((⟨⟩, y.1.1), y.2.1), fun h => h.elim y.2.2 y.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine eq_zero_of_contractible E (n + 1) (Z := TopCat.of ↥Uᶜ) e.contractibleSpace
      ⟨((⟨⟩, a), a'), fun h => h.elim ha' ha⟩ _ ((pull_pull E _ _ _ c).trans ?_)
    obtain ⟨γ⟩ := PathConnectedSpace.joined a' s'
    let x₀ : times (times pt.{u} S) S' := ((⟨⟩, a), a')
    have hγ : (ContinuousMap.const (pt : TopCat.{u}) x₀).Homotopic
        (slice pt a ≫ slice (times pt S) s').hom :=
      ⟨⟨⟨fun q => ((⟨⟩, a), γ q.1), by fun_prop⟩, fun _ => Prod.ext rfl γ.source,
        fun _ => Prod.ext rfl γ.target⟩⟩
    refine (pull_eq_of_homotopic E (n + 1) hγ c).trans ?_
    rw [← pull_pull, hc, map_zero]
  have h₂ : pull E (n + 1) (subsetIncl (offPoint.{u} a a')) c = 0 := by
    have := hS a
    have := hS' a'
    exact pull_offPoint_eq_zero ha.symm ha'.symm E n c hc hc'
  obtain ⟨v, rfl⟩ := (exists_boundary_eq_iff E hUB n _).2 ⟨h₁, h₂⟩
  let U' : Set (times pt.{u} S'') := {x | x.2 = s''}
  let B' : Set (times pt.{u} S'') := {x | x.2 ≠ κ (a, a')}
  have hUB' : closure U' ⊆ interior B' := by
    have hU' : IsClosed U' := isClosed_singleton.preimage
      (by fun_prop : Continuous fun x : times pt.{u} S'' => x.2)
    have hB' : IsOpen B' := isClosed_singleton.isOpen_compl.preimage
      (by fun_prop : Continuous fun x : times pt.{u} S'' => x.2)
    rw [hU'.closure_eq, hB'.interior_eq]
    exact fun x hx h => hκa (h.symm.trans hx)
  obtain ⟨r, hr⟩ := hκ.exists_inverse
  let R (y : inter B' U') : S × S' := r ⟨y.1.1.2, y.1.2⟩
  have hR (y : inter B' U') : κ (R y) = y.1.1.2 := hr _
  have hRc : Continuous R := by fun_prop
  have hoff (p : S × S') : κ p ≠ κ (a, a') ↔ p.2 ≠ a' ∨ p.1 ≠ a := by
    rw [← not_and_or, not_iff_not]
    exact ⟨fun h => (Prod.ext_iff.1 (hκ.eq_of_eq _ _ h (h ▸ hκa))).symm,
      fun h => congrArg κ (Prod.ext h.2 h.1)⟩
  let g : inter (offPoint.{u} a a') U ⟶ inter B' U' :=
    TopCat.ofHom ⟨fun x => ⟨⟨(⟨⟩, κ (x.1.1.1.2, x.1.1.2)), fun h => x.1.2 ((hκ.eq_iff _).1 h)⟩,
      (hoff _).2 x.2⟩, by fun_prop⟩
  let g' : inter B' U' ⟶ inter (offPoint.{u} a a') U :=
    TopCat.ofHom ⟨fun y => ⟨⟨((⟨⟩, (R y).1), (R y).2), fun h =>
      y.1.2 ((hR y).symm.trans ((hκ.eq_iff _).2 h))⟩,
        (hoff _).1 fun h => y.2 ((hR y).symm.trans h)⟩, by fun_prop⟩
  have hg : g ≫ g' = 𝟙 _ := by
    refine TopCat.hom_ext (ContinuousMap.ext fun x => ?_)
    have hx : R (g x) = (x.1.1.1.2, x.1.1.2) := by
      refine hκ.eq_of_eq _ _ (hR (g x)) fun h => (g x).1.2 ((hR (g x)).symm.trans h)
    exact Subtype.ext (Subtype.ext
      (congrArg (fun p : S × S' => (((⟨⟩, p.1), p.2) : times (times pt.{u} S) S')) hx))
  refine ⟨boundary E hUB' n (pull E n g' v), (pull_boundary E hUB hUB' (smashMap κ)
    (fun x hx => (hoff _).2 hx) (fun x hx h => hx ((hκ.eq_iff _).1 h)) g (fun _ => rfl) n _).trans
      (congrArg _ ((pull_pull E n g g' v).trans ?_))⟩
  rw [hg, pull_id]

/-! ### Products with classes of the point -/

section Scale

variable {E : MultiplicativeCohomologyTheory.{u}}

variable (E) in
/-- The product of a class of a space and a class of the point. -/
noncomputable def scale (Z : TopCat.{u}) {n k m : ℤ} (h : n + k = m)
    (w : (incl.op ⋙ E.A n).obj (op Z)) :
    (incl.op ⋙ E.A k).obj (op pt) →+ (incl.op ⋙ E.A m).obj (op Z) :=
  (E.mul Z h w).comp (pull E.toCohomologyTheory k (toPt Z))

/-- Products with classes of the point are natural. -/
theorem pull_scale {Z Z' : TopCat.{u}} (f : Z ⟶ Z') {n k m : ℤ} (h : n + k = m)
    (w : (incl.op ⋙ E.A n).obj (op Z')) (x : (incl.op ⋙ E.A k).obj (op pt)) :
    pull E.toCohomologyTheory m f (scale E Z' h w x) =
      scale E Z h (pull E.toCohomologyTheory n f w) x :=
  (E.map_mul f h _ _).trans (congrArg (E.mul Z h _) (pull_pull E.toCohomologyTheory k f _ x))

/-- Products with classes of the point are associative. -/
theorem scale_scale (Z : TopCat.{u}) {n k l nk kl m : ℤ} (h₁ : n + k = nk) (h₂ : nk + l = m)
    (h₃ : k + l = kl) (h₄ : n + kl = m) (w : (incl.op ⋙ E.A n).obj (op Z))
    (x : (incl.op ⋙ E.A k).obj (op pt)) (y : (incl.op ⋙ E.A l).obj (op pt)) :
    scale E Z h₂ (scale E Z h₁ w x) y = scale E Z h₄ w (E.mul pt h₃ x y) :=
  (E.mul_assoc Z h₁ h₂ h₃ h₄ _ _ _).trans
    (congrArg (E.mul Z h₄ w) (E.map_mul (toPt Z) h₃ x y).symm)

/-- The unit acts as the identity. -/
theorem scale_one (Z : TopCat.{u}) {n : ℤ} (h : n + 0 = n) (w : (incl.op ⋙ E.A n).obj (op Z)) :
    scale E Z h w (E.one pt) = w :=
  (congrArg (E.mul Z h w) (E.map_one (toPt Z))).trans (E.mul_one Z h w)

/-- Over the point the product with a class on `S` is the product with a class of the point. -/
theorem cross_eq_scale {n k m : ℤ} (h : n + k = m) (ι : (incl.op ⋙ E.A n).obj (op (times pt S)))
    (x : (incl.op ⋙ E.A k).obj (op pt)) : cross E pt h ι x = scale E (times pt S) h ι x := by
  have e : timesMap (toPt pt) S = 𝟙 (times pt.{u} S) := rfl
  exact congrArg (fun q => E.mul (times pt S) h q (pull E.toCohomologyTheory k (proj pt S) x))
    ((congrArg (fun f => pull E.toCohomologyTheory n f ι) e).trans
      (pull_id E.toCohomologyTheory n ι))

/-- Products with a class on `S` commute with products with classes of the point. -/
theorem cross_scale (Y : TopCat.{u}) {n k l nk kl m : ℤ} (h₁ : n + k = nk) (h₂ : nk + l = m)
    (h₃ : k + l = kl) (h₄ : n + kl = m) (ι : (incl.op ⋙ E.A n).obj (op (times pt S)))
    (y : (incl.op ⋙ E.A k).obj (op Y)) (x : (incl.op ⋙ E.A l).obj (op pt)) :
    cross E Y h₄ ι (scale E Y h₃ y x) = scale E (times Y S) h₂ (cross E Y h₁ ι y) x := by
  refine .trans ?_ (E.mul_assoc (times Y S) h₁ h₂ h₃ h₄ _ _ _).symm
  exact congrArg (E.mul (times Y S) h₄ _) (pull_scale (proj Y S) h₃ y x)

/-- Products with the class zero vanish. -/
theorem zero_scale (Z : TopCat.{u}) {n k m : ℤ} (h : n + k = m)
    (x : (incl.op ⋙ E.A k).obj (op pt)) : scale E Z h 0 x = 0 := by
  rw [scale, map_zero]
  rfl

/-- The product of a sphere class and a unit of the ring of the point is a sphere class. -/
theorem IsSphereClass.scale_unit {n : ℤ} {ι : (incl.op ⋙ E.A n).obj (op (times pt S))}
    (hι : IsSphereClass E s ι) {v z : (incl.op ⋙ E.A 0).obj (op pt)}
    (hzv : E.mul pt (add_zero 0) z v = E.one pt) :
    IsSphereClass E s (scale E (times pt S) (add_zero n) ι v) where
  pull_slice := by rw [pull_scale, hι.pull_slice, zero_scale]
  existsUnique Y k m h c hc := by
    have hvz : E.mul pt (add_zero 0) v z = E.one pt := by
      rw [← hzv, E.mul_comm pt (add_zero 0) (add_zero 0) v z, zero_mul, Int.negOnePow_zero,
        Units.val_one, one_smul]
    let V (x : (incl.op ⋙ E.A 0).obj (op pt)) :=
      E.mul Y (zero_add k) (pull E.toCohomologyTheory 0 (toPt Y) x)
    have hV {x y : (incl.op ⋙ E.A 0).obj (op pt)} (hxy : E.mul pt (add_zero 0) x y = E.one pt)
        (w : (incl.op ⋙ E.A k).obj (op Y)) : V x (V y w) = w := by
      refine (E.mul_assoc Y (add_zero 0) (zero_add k) (zero_add k) (zero_add k) _ _ w).symm.trans ?_
      have e : E.mul Y (add_zero 0) (pull E.toCohomologyTheory 0 (toPt Y) x)
          (pull E.toCohomologyTheory 0 (toPt Y) y) = E.one Y :=
        (E.map_mul (toPt Y) (add_zero 0) x y).symm.trans
          ((congrArg (pull E.toCohomologyTheory 0 (toPt Y)) hxy).trans (E.map_one (toPt Y)))
      rw [e]
      exact E.one_mul Y (zero_add k) w
    have key (x : (incl.op ⋙ E.A k).obj (op Y)) :
        cross E Y h (scale E (times pt S) (add_zero n) ι v) x = cross E Y h ι (V v x) := by
      refine (congrArg (fun q => E.mul (times Y S) h q (pull E.toCohomologyTheory k (proj Y S) x))
        (pull_scale (timesMap (toPt Y) S) (add_zero n) ι v)).trans ?_
      refine (E.mul_assoc (times Y S) (add_zero n) h (zero_add k) h _ _ _).trans
        (congrArg (E.mul (times Y S) h _) ?_)
      refine .trans ?_ (E.map_mul (proj Y S) (zero_add k) _ x).symm
      exact congrArg (fun q => E.mul (times Y S) (zero_add k) q _)
        (pull_pull E.toCohomologyTheory 0 (proj Y S) (toPt Y) v).symm
    obtain ⟨y, hy, hy'⟩ := hι.existsUnique Y h c hc
    refine ⟨V z y, (key _).trans ((congrArg _ (hV hvz y)).trans hy), fun x hx => ?_⟩
    rw [← hy' (V v x) ((key x).symm.trans hx), hV hzv]

end Scale

/-- A class on the smash product of two spheres that vanishes at the base point becomes a product of
the two sphere classes and a class of the point. -/
theorem IsSmash.exists_cross_cross_eq {κ : C(S × S', S'')} (hκ : IsSmash κ s s' s'')
    {E : MultiplicativeCohomologyTheory.{u}} {n n' m : ℤ}
    {ι : (incl.op ⋙ E.A n).obj (op (times pt S))} {ι' : (incl.op ⋙ E.A n').obj (op (times pt S'))}
    (hι : IsSphereClass E s ι) (hι' : IsSphereClass E s' ι') (h : n' + n = m)
    (c : (incl.op ⋙ E.A m).obj (op (times pt S'')))
    (hc : pull E.toCohomologyTheory m (slice pt s'') c = 0) :
    ∃ z, cross E (times pt S) h ι' (cross E pt (add_zero n) ι z) =
      pull E.toCohomologyTheory m (smashMap κ) c := by
  refine (hι.existsUnique_cross_cross hι' (add_zero n) h _ ?_ ?_).exists
  · have e : slice (times pt.{u} S) s' ≫ smashMap κ = toPt _ ≫ slice pt s'' :=
      TopCat.hom_ext (ContinuousMap.ext fun _ => Prod.ext rfl ((hκ.eq_iff _).2 (.inl rfl)))
    rw [pull_pull, e, ← pull_pull, hc, map_zero]
  · have e : timesMap (slice pt.{u} s) S' ≫ smashMap κ = toPt _ ≫ slice pt s'' :=
      TopCat.hom_ext (ContinuousMap.ext fun _ => Prod.ext rfl ((hκ.eq_iff _).2 (.inr rfl)))
    rw [pull_pull, e, ← pull_pull, hc, map_zero]

/-- The smash product of two spheres with sphere classes has a sphere class that becomes the product
of the two sphere classes on the product of the spheres. -/
theorem IsSmash.exists_isSphereClass [CompactSpace S] [CompactSpace S'] [T1Space S] [T1Space S']
    [T2Space S''] [PathConnectedSpace S'] [Nontrivial S] [Nontrivial S']
    (hS : ∀ a, ContractibleSpace ({a}ᶜ : Set S)) (hS' : ∀ a, ContractibleSpace ({a}ᶜ : Set S'))
    {κ : C(S × S', S'')} (hκ : IsSmash κ s s' s'') {E : MultiplicativeCohomologyTheory.{u}}
    {n n' m : ℤ} {ι : (incl.op ⋙ E.A n).obj (op (times pt S))}
    {ι' : (incl.op ⋙ E.A n').obj (op (times pt S'))}
    {ι₀ : (incl.op ⋙ E.A m).obj (op (times pt S''))} (hι : IsSphereClass E s ι)
    (hι' : IsSphereClass E s' ι') (hι₀ : IsSphereClass E s'' ι₀) (h : n' + n = m) :
    ∃ ι'' : (incl.op ⋙ E.A m).obj (op (times pt S'')), IsSphereClass E s'' ι'' ∧
      pull E.toCohomologyTheory m (smashMap κ) ι'' = cross E (times pt S) h ι' ι := by
  obtain ⟨b, hb⟩ := hκ.exists_pull_eq hS hS' E.toCohomologyTheory m (cross E (times pt S) h ι' ι)
    (pull_slice_cross (times pt S) h hι'.pull_slice ι) (by
      rw [pull_timesMap_cross, hι.pull_slice, map_zero])
  have hs : κ (s, s') = s'' := (hκ.eq_iff _).2 (.inl rfl)
  have hb₀ : pull E.toCohomologyTheory m (slice pt s'') b = 0 := by
    have e : slice pt s'' = slice pt s ≫ slice (times pt.{u} S) s' ≫ smashMap κ :=
      TopCat.hom_ext (ContinuousMap.ext fun _ => Prod.ext rfl hs.symm)
    rw [e, ← pull_pull, ← pull_pull, hb, pull_slice_cross _ h hι'.pull_slice, map_zero]
  obtain ⟨v, rfl, -⟩ := hι₀.existsUnique pt (add_zero m) b hb₀
  obtain ⟨z, hz⟩ := hκ.exists_cross_cross_eq hι hι' h ι₀ hι₀.pull_slice
  have key : E.mul pt (add_zero 0) z v = E.one pt := by
    refine hι.injective_cross pt (add_zero n) (hι'.injective_cross (times pt S) h ?_)
    rw [cross_eq_scale (add_zero n) ι (E.one pt), scale_one, ← hb, cross_eq_scale (add_zero m),
      pull_scale, ← hz, ← cross_scale (times pt S) h (add_zero m) (add_zero n) h,
      cross_eq_scale (add_zero n), cross_eq_scale (add_zero n),
      scale_scale (times pt S) (add_zero n) (add_zero n) (add_zero 0) (add_zero n)]
  exact ⟨_, cross_eq_scale (add_zero m) ι₀ v ▸ hι₀.scale_unit key, hb⟩

/-- The map of products with a space `Y` that is induced by a map of a product. -/
def timesSmash (Y : TopCat.{u}) (κ : C(S × S', S'')) : times (times Y S) S' ⟶ times Y S'' :=
  TopCat.ofHom ⟨fun x => (x.1.1, κ (x.1.2, x.2)), by fun_prop⟩

/-- If a class on `S''` becomes the product of two classes on `S × S'`, then products with it become
products with the two classes. -/
theorem pull_timesSmash_cross {E : MultiplicativeCohomologyTheory.{u}} (Y : TopCat.{u})
    {κ : C(S × S', S'')} {n n' m k l r : ℤ} {ι : (incl.op ⋙ E.A n).obj (op (times pt S))}
    {ι' : (incl.op ⋙ E.A n').obj (op (times pt S'))}
    {ι'' : (incl.op ⋙ E.A m).obj (op (times pt S''))} (h : n' + n = m) (h₁ : m + k = r)
    (h₂ : n + k = l) (h₃ : n' + l = r)
    (hκ : pull E.toCohomologyTheory m (smashMap κ) ι'' = cross E (times pt S) h ι' ι)
    (w : (incl.op ⋙ E.A k).obj (op Y)) :
    pull E.toCohomologyTheory r (timesSmash Y κ) (cross E Y h₁ ι'' w) =
      cross E (times Y S) h₃ ι' (cross E Y h₂ ι w) := by
  have e₁ : timesSmash Y κ ≫ timesMap (toPt Y) S'' =
    timesMap (timesMap (toPt Y) S) S' ≫ smashMap κ := rfl
  have e₂ : timesSmash Y κ ≫ proj Y S'' = proj (times Y S) S' ≫ proj Y S := rfl
  refine (E.map_mul (timesSmash Y κ) h₁ _ _).trans ?_
  have h₄ : pull E.toCohomologyTheory m (timesSmash Y κ)
      (pull E.toCohomologyTheory m (timesMap (toPt Y) S'') ι'') =
        cross E (times Y S) h ι' (pull E.toCohomologyTheory n (timesMap (toPt Y) S) ι) := by
    rw [pull_pull, e₁, ← pull_pull, hκ, pull_timesMap_cross]
  have h₅ : pull E.toCohomologyTheory k (timesSmash Y κ)
      (pull E.toCohomologyTheory k (proj Y S'') w) =
        pull E.toCohomologyTheory k (proj (times Y S) S')
          (pull E.toCohomologyTheory k (proj Y S) w) := by
    rw [pull_pull, e₂, ← pull_pull]
  refine (congrArg₂ (fun a b => E.mul _ h₁ a b) h₄ h₅).trans ?_
  refine (E.mul_assoc _ h h₁ h₂ h₃ _ _ _).trans (congrArg (E.mul _ h₃ _) ?_)
  exact (E.map_mul (proj (times Y S) S') h₂ _ _).symm

end ComplementaryLemmas.SphereClass
