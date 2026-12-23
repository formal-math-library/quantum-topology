/-
Tests for twists.
-/
import Canon.FurtherTheory.StolzTeichner.Twist
import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedOver
import Canon.Lemmas.FurtherTheory.StolzTeichner.DisjointUnion
import Canon.Lemmas.FurtherTheory.StolzTeichner.FreeFamily
import Canon.Lemmas.FurtherTheory.StolzTeichner.LabelCircle
import Canon.Lemmas.FurtherTheory.StolzTeichner.MapGroupoid
import Canon.Lemmas.FurtherTheory.StolzTeichner.MapValues
import Canon.Lemmas.FurtherTheory.StolzTeichner.PartTwist
import Canon.Lemmas.FurtherTheory.StolzTeichner.UnionUnique

/-!
# Tests for twists

The tensor product of row vectors and column vectors over the matrices is the family of functions,
that of an algebra and a module over the algebra is the module, and tensor products over an algebra
are unique.  The constant twist exists, twists that give the circle the algebra `ℂ^n`, and twists
that are zero on a part of the target `X`; no twist has rank two everywhere, and the algebra of the
empty collar is never zero.  A twist that is zero on a collar is zero on all bordisms that are glued
along it, and gluing along collars with empty core gives tensor products over the functions.  The
sections over the identity bordism of a collar form an algebra, which is pulled back along maps of
collars and whose unit is kept by disjoint union, and maps of bordisms over one parameter space
induce isomorphisms.  Homogeneous sections change the sign when two copies of a bordism are
exchanged, and when the last of three bordisms is moved to the front.

Closed surfaces with a smooth map to `X` are bordisms over `X`.  The maps of the collars are
restrictions of the map of the surface, also after gluing and disjoint union.  Any two bordisms over
`X` with a common collar can be glued, and any two bordisms over `X` have a disjoint union; both are
unique up to exactly one isomorphism.  Over one parameter space all maps of bordisms over `X` are
invertible, and families of tori over `X` have pullbacks along smooth maps of the parameters.
-/

noncomputable section

namespace FurtherTheory

open TopologicalSpace Set CSManifold ModuleSheaf Bordism.Over
open scoped Manifold ContDiff

namespace TwistSanity

/-- The tensor product of row vectors and column vectors over the matrices is the family of
functions. -/
theorem isTensorOver_pairing : ∀ (S : CSManifold.{0}) (n : ℕ),
    (pairing : Bilinear (freeFamily S (Fin (n + 1))) _ _).IsTensorOver rowMul mulColumn :=
  fun _ _ => ⟨fun _ => pairing_rowMul, fun _ b hb => existsUnique_pairing_of_balanced b hb⟩

/-- The matrices are the tensor product of two families of vectors over the functions, but not over
the matrices. -/
theorem not_isTensorOver_outer : ∀ (S : CSManifold.{0}) [Nonempty S.space],
    ¬ (outer : Bilinear (freeFamily S (Fin 2)) (freeFamily S (Fin 2)) _).IsTensorOver
      rowMul mulColumn := by
  intro S hS h
  have := nontrivial_functions (S := S) (U := ⊤) (x := hS.some) trivial
  have e := h.1 ⊤ (basisSection 0) (basisSection (0, 1)) (basisSection 1)
  rw [rowMul_basisSection, mulColumn_basisSection, if_pos rfl, outer_basisSection (1, 1),
    outer_basisSection (0, 0)] at e
  have e' : (Pi.single (1, 1) (1 : S.functions ⊤) : Fin 2 × Fin 2 → S.functions ⊤) (0, 0) =
    (Pi.single (0, 0) (1 : S.functions ⊤) : Fin 2 × Fin 2 → S.functions ⊤) (0, 0) :=
      congrFun e (0, 0)
  simp at e'

/-- The tensor product of an algebra and a module over the algebra is the module. -/
theorem isTensorOver_action : ∀ (S : CSManifold.{0}) (A V : ModuleSheaf S) (m : Bilinear A A A)
    (l : Bilinear A V V) (e : A.sections ⊤), A.parity ⊤ e = e →
    (∀ U x, m.app U (A.restrict le_top e) x = x) → (∀ U y, l.app U (A.restrict le_top e) y = y) →
    (∀ U x a y, l.app U (m.app U x a) y = l.app U x (l.app U a y)) → l.IsTensorOver m l := by
  intro S A V m l e he hm hl ha
  refine ⟨ha, fun W b hb => ⟨b.applyLeft e he, fun U x y => ?_, fun L hL => ?_⟩⟩
  · exact (hb U _ x y).symm.trans (congrArg (b.app U · y) (hm U x))
  · refine Hom.ext_app fun U y => ?_
    exact (congrArg (L.app U) (hl U y).symm).trans (hL U _ y)

/-- Two tensor products over the same algebra are isomorphic. -/
theorem isTensorOver_unique : ∀ (S : CSManifold.{0}) (A V V' W W' : ModuleSheaf S)
    (r : Bilinear V A V) (l : Bilinear A V' V') (m : Bilinear V V' W) (m' : Bilinear V V' W'),
    m.IsTensorOver r l → m'.IsTensorOver r l →
      ∃ L : Hom (.id S) W W', (∀ U, Function.Bijective (L.app U)) ∧
        ∀ U x y, L.app U (m.app U x y) = m'.app U x y := by
  intro S A V V' W W' r l m m' h h'
  obtain ⟨L, hL, -⟩ := h.2 W' m' h'.1
  obtain ⟨L', hL', -⟩ := h'.2 W m h.1
  have e : L'.comp L = Hom.id W := (h.2 W m h.1).unique
    (fun U x y => (congrArg (L'.app U) (hL U x y)).trans (hL' U x y)) fun _ _ _ => rfl
  have e' : L.comp L' = Hom.id W' := (h'.2 W' m' h'.1).unique
    (fun U x y => (congrArg (L.app U) (hL' U x y)).trans (hL U x y)) fun _ _ _ => rfl
  exact ⟨L, fun U => Function.bijective_iff_has_inverse.2 ⟨L'.app U,
    fun x => congrArg (fun L : Hom (.id S) W W => L.app U x) e,
    fun x => congrArg (fun L : Hom (.id S) W' W' => L.app U x) e'⟩, hL⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]

/-- The constant twist: every bordism has the functions on the parameter space. -/
theorem exists_constant : ∃ T : Twist.{0} I X, ∀ {S : CSManifold.{0}} {A₀ A₁ : Collar.Over I X S}
    (B : Bordism.Over A₀ A₁), ∃ e : Hom (.id S) (functionsSheaf S) (T.obj B),
      ∀ U, Function.Bijective (e.app U) :=
  ⟨constantTwist I X, fun _ => ⟨Hom.id _, fun _ => Function.bijective_id⟩⟩

/-- For every `n` there is a twist that gives every circle an algebra with a basis of `n` orthogonal
idempotents. -/
theorem exists_idempotents (n : ℕ) : ∃ T : Twist.{0} I X, ∀ (p q : ℕ)
    (V : Opens (EuclideanSpace ℝ (Fin p))) (u : (SuperCylinder.circle V q).total.SmoothMap I X),
    let B := refl (⟨SuperCylinder.circle V q, u⟩ : Collar.Over I X _)
    ∃ e : Fin n → (T.obj B).sections ⊤,
      (∀ g : Gluing B B B, g.first = .id _ →
        ∀ i j, (T.glue g).app ⊤ (e i) (e j) = if i = j then e i else 0) ∧
      ∀ x, ∃! a : Fin n → (CSManifold.superDomain p q V).functions ⊤, ∑ i, a i • e i = x := by
  refine ⟨labelTwist (Fin n) I X, fun p q V u => ?_⟩
  obtain ⟨e, he, h⟩ := FurtherTheory.exists_idempotents (.refl _) ⟨SuperCylinder.circle V q, u⟩
    (SuperCylinder.connectedSpace_circle V q)
  refine ⟨e, fun g hg => ?_, fun x => ?_⟩
  · obtain rfl := Gluing.eq_reflRight hg
    exact h
  have := (he.bijective le_rfl).existsUnique x
  simpa only [Fintype.linearCombination_apply, ModuleSheaf.restrict_refl] using this

/-- For a closed and open part `P` of the target there is a twist that gives a circle at a point
of `P` the functions on the parameter space, and a circle at another point zero. -/
theorem exists_part (P : Clopens X) : ∃ T : Twist.{0} I X, ∀ (p q : ℕ)
    (V : Opens (EuclideanSpace ℝ (Fin p))) (x : X),
    let B := refl (⟨SuperCylinder.circle V q, .const _ I x⟩ : Collar.Over I X _)
    (x ∈ P → ∃ e : Hom (.id _) (functionsSheaf _) (T.obj B), ∀ U, Function.Bijective (e.app U)) ∧
      (x ∉ P → ∀ U, Subsingleton ((T.obj B).sections U)) := by
  refine ⟨partTwist I P, fun p q V x => ⟨fun hx => ?_, fun hx U => ?_⟩⟩
  · exact ⟨(functionsSheaf _).cutOut le_rfl, fun U => bijective_cutOut (within_const hx) U⟩
  · refine subsingleton_cutFunctions (eq_bot_iff.2 fun s hs => ?_) U
    have y := (SuperCylinder.connectedSpace_circle V q s).toNonempty.some
    exact hx (CSManifold.SmoothMap.mem_preimage_const.1 (mem_within.1 hs y.1 y.2))

/-- The units of the algebras are even. -/
theorem parity_one (T : Twist.{0} I X) (S : CSManifold.{0}) (A : Collar.Over I X S) :
    (T.obj (refl A)).parity ⊤ (T.one A) = T.one A :=
  (T.map_flip (refl A).flip rfl ⊤ _).symm.trans (T.map_one _)

/-- The algebra of the empty collar over a nonempty parameter space is not zero. -/
theorem one_ne_zero (T : Twist.{0} I X) (S : CSManifold.{0}) [Nonempty S.space] :
    T.one (⟨emptyCollar S, default⟩ : Collar.Over I X S) ≠ 0 := by
  intro h
  have := nontrivial_functions (S := S) (U := ⊤) (x := Classical.arbitrary _) trivial
  let := S.functionsTopology ⊤
  have e := (T.isFreeOn_one ⟨emptyCollar S, default⟩ inferInstance ⊤).injective
  refine zero_ne_one (@e (0 : S.functions ⊤) (1 : S.functions ⊤) ?_)
  simp [h]

/-- No twist gives every bordism a free family of rank two. -/
theorem not_exists_rank_two : ¬ ∃ T : Twist.{0} I X, ∀ {S : CSManifold.{0}}
    {A₀ A₁ : Collar.Over I X S} (B : Bordism.Over A₀ A₁),
      ∃ e : Hom (.id S) (freeFamily S (Fin 2)) (T.obj B), ∀ U, Function.Bijective (e.app U) := by
  rintro ⟨T, hT⟩
  let S := CSManifold.superDomain 0 0 ⊤
  have := nontrivial_functions (S := S) (U := ⊤) (x := ⟨0, trivial⟩) trivial
  let := S.functionsTopology ⊤
  let A : Collar.Over I X S := ⟨emptyCollar S, default⟩
  let V := T.obj (refl A)
  obtain ⟨L, hL⟩ := hT (refl A)
  let l := L.linearMap ⊤
  have hl : Function.Bijective l := hL ⊤
  have hp : ∀ x, l ((freeFamily S (Fin 2)).parity ⊤ x) = V.parity ⊤ (l x) := L.app_parity ⊤
  have hu := T.isFreeOn_one A inferInstance ⊤
  let u : V.sections ⊤ := V.restrict le_top (T.one A)
  obtain ⟨a, ha⟩ := hu.surjective (l (basisSection 0))
  obtain ⟨b, hb⟩ := hu.surjective (l (basisSection 1))
  change a • u = _ at ha
  change b • u = _ at hb
  have ha' : (S.functions ⊤).parity a = a := hu.injective (by
    change (S.functions ⊤).parity a • u = a • u
    have : V.parity ⊤ u = u := by
      rw [← V.restrict_parity, parity_one]
    rw [ha, ← parity_basisSection 0, hp, ← ha, V.parity_smul, this])
  have e : b • basisSection 0 - a • basisSection 1 = (0 : (freeFamily S (Fin 2)).sections ⊤) :=
    hl.1 (by
      rw [map_sub, map_smul, map_smul, ← ha, ← hb, smul_smul, smul_smul, map_zero,
        (S.functions ⊤).even_comm a b ha', sub_self])
  have e₁ : b * (0 : S.functions ⊤) - a * 1 = 0 := congrFun e 1
  rw [mul_zero, mul_one, zero_sub, neg_eq_zero] at e₁
  have e₂ : basisSection 0 = (0 : (freeFamily S (Fin 2)).sections ⊤) :=
    hl.1 (by rw [← ha, e₁, zero_smul, map_zero])
  have e₃ : (1 : S.functions ⊤) = 0 := congrFun e₂ 0
  exact _root_.one_ne_zero e₃

variable {S : CSManifold.{0}} {A₀ A₁ A₂ : Collar.Over I X S}

/-- The family of a glued bordism is zero if the algebra of the collar in the middle is. -/
theorem subsingleton_glue (T : Twist.{0} I X) {B₁ : Bordism.Over A₀ A₁} {B₂ : Bordism.Over A₁ A₂}
    {B : Bordism.Over A₀ A₂} (g : Gluing B₁ B₂ B) (h : T.one A₁ = 0) (U : Opens S.space) :
    Subsingleton ((T.obj B).sections U) := by
  have h₁ : ∀ U (y : (T.obj B₁).sections U), y = 0 := fun U y => by
    rw [← T.one_glue (.reflRight B₁) rfl U y, h, map_zero, map_zero, LinearMap.zero_apply]
  have hg := T.isTensorOver_glue g (.reflLeft B₂) (.reflRight B₁) rfl rfl
  have e := (hg.2 _ _ hg.1).unique
    (y₁ := Hom.id _) (y₂ := ⟨fun _ => 0, fun _ => continuous_const, fun _ _ => (map_zero _).symm,
      fun _ _ _ => (smul_zero _).symm, fun _ _ => (map_zero _).symm⟩) (fun _ _ _ => rfl)
      fun U x y => by
        rw [h₁ U y, map_zero]
        rfl
  exact ⟨fun x y => ((congrArg (fun L : Hom (.id S) _ _ => L.app U x) e).trans
    (congrArg (fun L : Hom (.id S) _ _ => L.app U y) e).symm)⟩

/-- The family of a bordism that is glued along a collar with empty core is the tensor product of
the families of the two pieces over the functions. -/
theorem isTensor_glue (T : Twist.{0} I X) {B₁ : Bordism.Over A₀ A₁} {B₂ : Bordism.Over A₁ A₂}
    {B : Bordism.Over A₀ A₂} (g : Gluing B₁ B₂ B) (h : IsEmpty A₁.1.core.space) :
    (T.glue g).IsTensor := by
  intro W b
  refine (T.isTensorOver_glue g (.reflLeft B₂) (.reflRight B₁) rfl rfl).2 W b fun U x a y => ?_
  let u := (T.obj (refl A₁)).restrict (le_top : U ≤ ⊤) (T.one A₁)
  let := S.functionsTopology U
  obtain ⟨c, rfl⟩ := (T.isFreeOn_one A₁ h U).surjective a
  obtain ⟨c, d, hc, hd, rfl⟩ := exists_even_add_odd _ c
  have hu : (T.obj (refl A₁)).parity U u = u := by rw [← ModuleSheaf.restrict_parity, parity_one]
  have hy : ∀ c : S.functions U, (T.glue (.reflRight B₁)).app U (c • u) y = c • y := fun c =>
    ((T.glue _).app_smul_left U c u y).trans (congrArg (c • ·) (T.one_glue _ rfl U y))
  have hx := T.glue_one (.reflLeft B₂) rfl U
  change b.app U ((T.glue (.reflLeft B₂)).app U x ((c + d) • u)) y =
    b.app U x ((T.glue (.reflRight B₁)).app U ((c + d) • u) y)
  rw [hy, add_smul, add_smul, map_add, map_add, map_add, LinearMap.add_apply,
    (T.glue _).app_smul_right_even U c x u hc, (T.glue _).app_smul_right_odd U d x u hd, hx, hx,
    b.app_smul_left, b.app_smul_left, b.app_smul_right_even U c x y hc,
    b.app_smul_right_odd U d x y hd]

/-- The sections over the identity bordism of a collar form an algebra. -/
theorem exists_ring (T : Twist.{0} I X) (A : Collar.Over I X S)
    (g : Gluing (refl A) (refl A) (refl A)) (hg : g.first = .id _) (U : Opens S.space) :
    ∃ (R : Type) (_ : Ring R) (e : R ≃+ (T.obj (refl A)).sections U),
      e 1 = (T.obj (refl A)).restrict le_top (T.one A) ∧
        ∀ x y, e (x * y) = (T.glue g).app U (e x) (e y) := by
  obtain rfl := Gluing.eq_reflRight hg
  have hg' : (Gluing.reflRight (refl A)).second = .id _ :=
    Germ.ofSubset_comp_ofSubset (Bordism.core_refl A.1).subset (Bordism.core_refl A.1).superset
  let m := (T.glue (.reflRight (refl A))).app U
  let R : Ring ((T.obj (refl A)).sections U) :=
    { (inferInstance : AddCommGroup ((T.obj (refl A)).sections U)) with
      mul := fun x y => m x y
      one := (T.obj (refl A)).restrict le_top (T.one A)
      zero_mul := fun y => congrArg (· y) (map_zero m)
      mul_zero := fun x => map_zero (m x)
      left_distrib := fun x => map_add (m x)
      right_distrib := fun x y z => congrArg (· z) (map_add m x y)
      mul_assoc := (T.isTensorOver_glue _ _ _ hg' rfl).1 U
      one_mul := T.one_glue _ rfl U
      mul_one := T.glue_one _ hg' U }
  exact ⟨_, R, .refl _, rfl, fun _ _ => rfl⟩

/-- Maps of bordisms over one parameter space induce isomorphisms. -/
theorem bijective_map (T : Twist.{0} I X) {A₀' A₁' : Collar.Over I X S} {B' : Bordism.Over A₀' A₁'}
    {B : Bordism.Over A₀ A₁} (φ : Map (.id S) B' B) (U : Opens S.space) :
    Function.Bijective ((T.map φ).app U) := by
  obtain ⟨L, hL, -⟩ := T.isPullback_map φ (T.obj B)
    ⟨fun _ => .id _, fun _ => continuous_id, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  let φ' : Hom (.id S) (T.obj B) (T.obj B') := ⟨(T.map φ).app, (T.map φ).continuous,
    (T.map φ).natural, (T.map φ).app_smul, (T.map φ).app_parity⟩
  have e : φ'.comp L = ModuleSheaf.Hom.id _ := (T.isPullback_map φ _ (T.map φ)).unique
    (fun U x => congrArg ((T.map φ).app U) (hL U x)) fun _ _ => rfl
  exact Function.bijective_iff_has_inverse.2 ⟨L.app U, hL U,
    fun x => congrArg (fun L : Hom (.id S) (T.obj B') (T.obj B') => L.app U x) e⟩

/-- The unit of a disjoint union is the product of the units. -/
theorem union_one (T : Twist.{0} I X) {A A' A'' : Collar.Over I X S}
    (w : Union (refl A) (refl A') (refl A'')) :
    (T.union w).app ⊤ (T.one A) (T.one A') = T.one A'' := by
  have hg (A : Collar.Over I X S) : (Gluing.reflRight (refl A)).second = .id _ :=
    Germ.ofSubset_comp_ofSubset (Bordism.core_refl A.1).subset (Bordism.core_refl A.1).superset
  have hφ {A : Collar.Over I X S}
      (φ : Bordism.Map (.id S) (refl A).toBordism (refl A'').toBordism) :
      φ.onSurface.comp (Gluing.reflRight (refl A)).second =
        (Gluing.reflRight (refl A'')).second.comp φ.onSurface := by
    rw [hg, hg]
    exact (Germ.comp_id _).trans (Germ.id_comp _).symm
  have he : (T.obj (refl A'')).parity ⊤ ((T.union w).app ⊤ (T.one A) (T.one A')) =
      (T.union w).app ⊤ (T.one A) (T.one A') := by
    rw [(T.union w).app_parity, parity_one, parity_one]
  have e : (T.glue (.reflRight (refl A''))).applyLeft _ he = ModuleSheaf.Hom.id _ := by
    refine (T.isTensor_union w _ (T.union w)).unique (fun U x x' => ?_) fun _ _ _ => rfl
    have h : ∀ x p, (T.obj (refl A)).HasDegree x p →
        (T.glue (.reflRight (refl A''))).app U ((T.obj (refl A'')).restrict le_top
          ((T.union w).app ⊤ (T.one A) (T.one A'))) ((T.union w).app U x x') =
            (T.union w).app U x x' := fun x p hx => by
      have h := T.glue_union (.reflRight (refl A)) (.reflRight (refl A')) (.reflRight (refl A''))
        w w w ((Germ.comp_id _).trans (Germ.id_comp _).symm) (hφ w.left)
        ((Germ.comp_id _).trans (Germ.id_comp _).symm) (hφ w.right)
        U x x' ((T.obj (refl A)).restrict le_top (T.one A))
        ((T.obj (refl A')).restrict le_top (T.one A')) p 0 hx (by
          rw [HasDegree, ← ModuleSheaf.restrict_parity, parity_one, pow_zero, one_smul])
      rw [(T.union w).natural, mul_zero, pow_zero, one_smul] at h
      exact h.trans (congrArg₂ ((T.union w).app U · ·) (T.one_glue _ rfl U x)
        (T.one_glue _ rfl U x'))
    rw [← evenPart_add_oddPart x, map_add, LinearMap.add_apply, Hom.app_add]
    exact congrArg₂ (· + ·)
      (h _ 0 ((parity_evenPart x).trans (by rw [pow_zero, one_smul])))
      (h _ 1 ((parity_oddPart x).trans (by rw [pow_one, neg_one_smul])))
  have h := T.glue_one (.reflRight (refl A'')) (hg A'') ⊤ ((T.union w).app ⊤ (T.one A) (T.one A'))
  have h' := congrArg (fun L : Hom (.id S) _ _ => L.app ⊤ (T.one A'')) e
  rw [ModuleSheaf.restrict_refl] at h
  exact h.symm.trans ((congrArg ((T.glue _).app ⊤ · _)
    (ModuleSheaf.restrict_refl _ ⊤ _).symm).trans h')

/-- The algebra of a collar is pulled back as an algebra: maps of sections along maps of collars are
multiplicative. -/
theorem map_mul (T : Twist.{0} I X) {S' : CSManifold.{0}} {f : Hom S' S} {A' : Collar.Over I X S'}
    {A : Collar.Over I X S} (φ : Map f (refl A') (refl A)) (U : Opens S.space)
    (x y : (T.obj (refl A)).sections U) :
    (T.map φ).app U ((T.glue (.reflRight (refl A))).app U x y) =
      (T.glue (.reflRight (refl A'))).app _ ((T.map φ).app U x) ((T.map φ).app U y) := by
  have hg {S : CSManifold.{0}} (A : Collar.Over I X S) :
      (Gluing.reflRight (refl A)).second = .id _ :=
    Germ.ofSubset_comp_ofSubset (Bordism.core_refl A.1).subset (Bordism.core_refl A.1).superset
  refine T.map_glue (.reflRight (refl A')) (.reflRight (refl A)) φ φ φ
    ((Germ.comp_id _).trans (Germ.id_comp _).symm) ?_ U x y
  rw [hg, hg]
  exact (Germ.comp_id _).trans (Germ.id_comp _).symm

/-- Maps of bordisms whose composite is the identity induce maps of sections whose composite is the
identity. -/
theorem map_map_eq_self (T : Twist.{0} I X) {A₀' A₁' : Collar.Over I X S}
    {B' : Bordism.Over A₀' A₁'} {B : Bordism.Over A₀ A₁} (φ : Map (.id S) B' B)
    (ψ : Map (.id S) B B') (h : φ.toMap.comp ψ.toMap = .id _) (U : Opens S.space)
    (x : (T.obj B).sections U) : (T.map ψ).app U ((T.map φ).app U x) = x := by
  let i : Map (.id S) B B := ⟨.id _, Bordism.Map.isFibrewise_id _, Germ.isOver_id _ _⟩
  exact (T.map_comp φ ψ i h.symm U x).symm.trans (T.map_id i rfl U x)

/-- The disjoint union of two bordisms in the other order. -/
def swapUnion {C₀ C₁ D₀ D₁ : Collar.Over I X S} {B : Bordism.Over A₀ A₁} {C : Bordism.Over C₀ C₁}
    {D : Bordism.Over D₀ D₁} (w : Union B C D) : Union C B D where
  left := w.right
  right := w.left
  isUnion := by
    have h {α β γ : Type} {f : α → γ} {g : β → γ} (h : Function.Bijective (Sum.elim f g)) :
        Function.Bijective (Sum.elim g f) := by
      have e : Sum.elim g f = Sum.elim f g ∘ Sum.swap := funext fun x => by cases x <;> rfl
      exact e ▸ h.comp (Equiv.sumComm _ _).bijective
    exact ⟨h w.isUnion.1, h w.isUnion.2.1, h w.isUnion.2.2⟩
  isOver_left := w.isOver_right
  isOver_right := w.isOver_left

/-- The exchange of two copies of a bordism acts on the tensor square of its family by the exchange
of homogeneous sections, with a sign. -/
theorem map_exchange (T : Twist.{0} I X) {D₀ D₁ : Collar.Over I X S} {B : Bordism.Over A₀ A₁}
    {D : Bordism.Over D₀ D₁} (w : Union B B D) (χ : Map (.id S) D D)
    (h : χ.toMap.comp w.left = w.right) (h' : χ.toMap.comp w.right = w.left) (U : Opens S.space)
    {x y : (T.obj B).sections U} {p q : ℕ} (hx : (T.obj B).HasDegree x p)
    (hy : (T.obj B).HasDegree y q) :
    (T.map χ).app U ((T.union w).app U x y) = (-1 : ℤ) ^ (p * q) • (T.union w).app U y x := by
  let i : Map (.id S) B B := ⟨.id _, Bordism.Map.isFibrewise_id _, Germ.isOver_id _ _⟩
  have k (φ : Bordism.Map (.id S) B.toBordism D.toBordism) : φ = φ.comp (.id _) :=
    Bordism.Map.ext (Germ.comp_id _).symm (Collar.Map.ext (Germ.comp_id _).symm)
      (Collar.Map.ext (Germ.comp_id _).symm)
  rw [T.union_comm w (swapUnion w) rfl rfl U x y p q hx hy, map_zsmul]
  exact congrArg _ ((T.map_union w (swapUnion w) i i χ (h.trans (k _)) (h'.trans (k _)) U y x).trans
    (congrArg₂ ((T.union w).app U · ·) (T.map_id i rfl U y) (T.map_id i rfl U x)))

/-- In a disjoint union of three bordisms the last homogeneous section may be taken first, with a
sign. -/
theorem union_rotate (T : Twist.{0} I X) {C₀ C₁ D₀ D₁ P₀ P₁ Q₀ Q₁ R₀ R₁ : Collar.Over I X S}
    {B : Bordism.Over A₀ A₁} {C : Bordism.Over C₀ C₁} {D : Bordism.Over D₀ D₁}
    {P : Bordism.Over P₀ P₁} {Q : Bordism.Over Q₀ Q₁} {R : Bordism.Over R₀ R₁}
    (w₁ : Union B C P) (w : Union P D R) (w₂ : Union D B Q) (w' : Union Q C R)
    (h : w.left.comp w₁.left = w'.left.comp w₂.right) (h₁ : w.left.comp w₁.right = w'.right)
    (h₂ : w.right = w'.left.comp w₂.left) (U : Opens S.space) {x : (T.obj B).sections U}
    {y : (T.obj C).sections U} {z : (T.obj D).sections U} {p q r : ℕ}
    (hx : (T.obj B).HasDegree x p) (hy : (T.obj C).HasDegree y q) (hz : (T.obj D).HasDegree z r) :
    (T.union w).app U ((T.union w₁).app U x y) z =
      (-1 : ℤ) ^ ((p + q) * r) • (T.union w').app U ((T.union w₂).app U z x) y := by
  have hxy : (T.obj P).HasDegree ((T.union w₁).app U x y) (p + q) := by
    rw [HasDegree] at hx hy ⊢
    rw [(T.union w₁).app_parity, hx, hy, map_zsmul, map_zsmul, LinearMap.smul_apply, smul_smul,
      ← pow_add, add_comm]
  exact (T.union_comm w (swapUnion w) rfl rfl U _ z _ r hxy hz).trans (congrArg _
    (T.union_assoc w₂ w' w₁ (swapUnion w) h₂.symm h.symm h₁.symm U z x y).symm)

section Over

variable {C₀ C₁ D₀ D₁ : Collar.Over I X S}

/-- Every smooth map from a family of closed surfaces to `X` makes it a bordism over `X` between
empty collars. -/
theorem exists_closed (M : EuclideanFamily S) (hM : IsProperMap M.proj)
    (u : M.total.SmoothMap I X) :
    ∃ B : Bordism.Over (⟨emptyCollar S, default⟩ : Collar.Over I X S) ⟨emptyCollar S, default⟩,
      (⟨B.surface, B.toTarget⟩ : Σ M : EuclideanFamily S, M.total.SmoothMap I X) = ⟨M, u⟩ :=
  ⟨⟨closedBordism M hM, u, Germ.isOver_of_isEmpty _ _ _, Germ.isOver_of_isEmpty _ _ _⟩, rfl⟩

/-- The identity bordism of a collar `Y` is a bordism over `X` between `Y` with the map `u` and `Y`
with the map `v` if and only if `u` and `v` agree near the core. -/
theorem exists_refl_iff (Y : Collar S) (u v : Y.total.SmoothMap I X) :
    (∃ B : Bordism.Over (⟨Y, u⟩ : Collar.Over I X S) ⟨Y, v⟩, B.toBordism = .refl Y) ↔
      ∃ U : Opens Y.total.space, range Y.incl ⊆ U ∧
        u.comp (Y.total.incl U) = v.comp (Y.total.incl U) := by
  have h (U : Opens Y.total.space) : (LocalHom.ofHom (.id Y.total)).map.comp
    (Y.total.inclusion (le_top : U ≤ ⊤)) = Y.total.incl U := incl_comp_inclusion _
  constructor
  · rintro ⟨⟨B, w, h₀, h₁⟩, rfl⟩
    obtain ⟨U₀, h₀, hU₀, e₀⟩ := Germ.isOver_mk_iff.1 h₀
    obtain ⟨U₁, h₁, hU₁, e₁⟩ := Germ.isOver_mk_iff.1 h₁
    have k {U V : Opens Y.total.space} (hU : U ≤ V) {w u : Y.total.SmoothMap I X}
        (e : w.comp (Y.total.incl V) = u.comp (Y.total.incl V)) :
        w.comp (Y.total.incl U) = u.comp (Y.total.incl U) := by
      rw [← incl_comp_inclusion hU, ← SmoothMap.comp_comp, e, SmoothMap.comp_comp]
    exact ⟨U₀ ⊓ U₁, subset_inter hU₀ hU₁,
      (k inf_le_left ((congrArg w.comp (h U₀)).symm.trans e₀)).symm.trans
        (k inf_le_right ((congrArg w.comp (h U₁)).symm.trans e₁))⟩
  · rintro ⟨U, hU, e⟩
    exact ⟨⟨.refl Y, u, ⟨_, rfl, rfl⟩, Germ.isOver_mk_iff.2
      ⟨U, le_top, hU, (congrArg u.comp (h U)).trans e⟩⟩, rfl⟩

/-- The map to `X` of a bordism sends the cores of the collars to the same points as the maps of the
collars. -/
theorem sendsTo_incoming (B : Bordism.Over A₀ A₁) (x : X) :
    (∀ y, B.toTarget.SendsTo (B.incoming.toFun y).1 x ↔ A₀.2.SendsTo y.1 x) ∧
      ∀ y, B.toTarget.SendsTo (B.outgoing.toFun y).1 x ↔ A₁.2.SendsTo y.1 x :=
  ⟨B.isOver_incoming.sendsTo_iff, B.isOver_outgoing.sendsTo_iff⟩

/-- There is a map over `X` from the identity bordism of a nonempty collar with the constant map to
`x` to the one with the constant map to `x'` if and only if `x = x'`. -/
theorem exists_map_const_iff (Y : Collar S) [Nonempty Y.core.space] (x x' : X) :
    Nonempty (Map (.id S) (refl (⟨Y, .const _ I x⟩ : Collar.Over I X S))
      (refl ⟨Y, .const _ I x'⟩)) ↔ x = x' := by
  refine ⟨fun ⟨φ⟩ => ?_, by rintro rfl; exact ⟨.id _⟩⟩
  have : Nonempty (refl (⟨Y, .const _ I x⟩ : Collar.Over I X S)).core :=
    ((Bordism.core_refl Y).symm ▸ range_nonempty Y.incl).to_subtype
  exact Germ.isOver_const_iff.1 φ.isOver

/-- Every family of tori with a smooth map to `X` has a pullback along every smooth map `b` of the
parameters, also if `b` is not injective: the family of tori for the composite with `b`. -/
theorem exists_map_torus {p q p' q' : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}
    {V' : Opens (EuclideanSpace ℝ (Fin p'))} {τ : EuclideanSpace ℝ (Fin p) → ℂ}
    {τ' : EuclideanSpace ℝ (Fin p') → ℂ} (hτ : ContDiffOn ℝ ∞ τ V) (h0 : ∀ s : V, 0 < (τ s).im)
    (hτ' : ContDiffOn ℝ ∞ τ' V') (h0' : ∀ s : V', 0 < (τ' s).im) (s : ℤˣ × ℤˣ)
    (l : (Fin q → ℂ) →ₗ[ℂ] Fin q' → ℂ) {b : C(V', V)}
    (hb : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p')) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞
      fun y => (b y).1) (h : ∀ y, τ (b y) = τ' y)
    (u : (SuperTorus.family hτ h0 s).total.SmoothMap I X) :
    ∃ (B' : Bordism.Over (⟨emptyCollar _, default⟩ : Collar.Over I X (superDomain p' q' V'))
        ⟨emptyCollar _, default⟩)
      (B : Bordism.Over (⟨emptyCollar _, default⟩ : Collar.Over I X (superDomain p q V))
        ⟨emptyCollar _, default⟩), B'.surface = SuperTorus.family hτ' h0' s ∧
      (⟨B.surface, B.toTarget⟩ : Σ M : EuclideanFamily _, M.total.SmoothMap I X) =
        ⟨SuperTorus.family hτ h0 s, u⟩ ∧ Nonempty (Map (domainMap l b hb) B' B) := by
  obtain ⟨u', φ⟩ := SuperTorus.exists_map_closedOver hτ h0 hτ' h0' s l hb h u
  exact ⟨_, _, rfl, rfl, φ⟩

/-- The empty bordism has a map over `X` to a bordism if and only if that is empty. -/
theorem exists_map_empty_iff (B : Bordism.Over A₀ A₁) :
    Nonempty (Map (.id S) (refl (⟨emptyCollar S, default⟩ : Collar.Over I X S)) B) ↔
      B.core = ∅ := by
  refine ⟨fun ⟨φ⟩ => eq_empty_of_forall_notMem fun y hy => ?_, fun h => ?_⟩
  · obtain ⟨x, -, -⟩ := (φ.isFibrewise.2.2 (B.surface.proj y)).surjOn (a := ⟨y, hy⟩) rfl
    exact isEmptyElim (α := (refl (emptyOver I X S)).core) x
  · have : IsEmpty B.core := isEmpty_coe_sort.2 h
    exact ⟨(default : Map (.id S) (refl (emptyOver I X S)) B)⟩

/-- Any two bordisms over `X` with a common collar can be glued. -/
theorem exists_gluing (B₁ : Bordism.Over A₀ A₁) (B₂ : Bordism.Over A₁ A₂) :
    ∃ B : Bordism.Over A₀ A₂, Nonempty (Gluing B₁ B₂ B) :=
  Bordism.Over.exists_gluing B₁ B₂

/-- Glued bordisms are unique: between two bordisms over `X` that are glued from the same bordisms
there is exactly one map that is compatible with the gluings. -/
theorem existsUnique_map_gluing {B₁ : Bordism.Over A₀ A₁} {B₂ : Bordism.Over A₁ A₂}
    {B B' : Bordism.Over A₀ A₂} (g : Gluing B₁ B₂ B) (g' : Gluing B₁ B₂ B') :
    ∃! φ : Map (.id S) B B', φ.onSurface.comp g.first = g'.first ∧
      φ.onSurface.comp g.second = g'.second :=
  g.existsUnique_map g'

/-- Over one parameter space every map of bordisms over `X` has exactly one inverse. -/
theorem existsUnique_inverse {B : Bordism.Over A₀ A₁} {C : Bordism.Over C₀ C₁}
    (φ : Map (.id S) B C) :
    ∃! ψ : Map (.id S) C B, φ.toMap.comp ψ.toMap = .id _ ∧ ψ.toMap.comp φ.toMap = .id _ :=
  φ.existsUnique_inverse

/-- After gluing the points of the two parts are sent to the same points of `X` as before. -/
theorem sendsTo_gluing {B₁ : Bordism.Over A₀ A₁} {B₂ : Bordism.Over A₁ A₂} {B : Bordism.Over A₀ A₂}
    (g : Gluing B₁ B₂ B) (x : X) :
    (∀ y, B.toTarget.SendsTo (g.first.toFun y).1 x ↔ B₁.toTarget.SendsTo y.1 x) ∧
      ∀ y, B.toTarget.SendsTo (g.second.toFun y).1 x ↔ B₂.toTarget.SendsTo y.1 x :=
  ⟨g.isOver_first.sendsTo_iff, g.isOver_second.sendsTo_iff⟩

/-- The surface that is glued from two empty bordisms is empty. -/
theorem exists_gluing_empty_iff {A : Collar.Over I X S} [IsEmpty A.1.core.space]
    (B : Bordism.Over A A) : Nonempty (Gluing (refl A) (refl A) B) ↔ B.core = ∅ := by
  refine ⟨fun ⟨g⟩ => eq_empty_of_forall_notMem fun x hx => ?_, fun h => ?_⟩
  · obtain ⟨y | y, -⟩ := g.isGluing.2.2.2 ⟨x, hx⟩
    · exact isEmptyElim y.1
    · exact isEmptyElim y
  · have : IsEmpty B.core := isEmpty_coe_sort.2 h
    exact ⟨⟨default, default, ⟨⟨⟨_, rfl, EuclideanFamily.isIsometry_default _ _ _⟩,
      ⟨_, rfl, EuclideanFamily.isIsometry_default _ _ _⟩⟩, ⟨Subsingleton.elim _ _,
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩, .sumElim (fun x => isEmptyElim x.1)
          (fun x => isEmptyElim x) fun x => isEmptyElim x.1, fun x => isEmptyElim x⟩,
      Germ.isOver_of_isEmpty _ _ _, Germ.isOver_of_isEmpty _ _ _⟩⟩

/-- Any two bordisms over `X` have a disjoint union. -/
theorem exists_union (B : Bordism.Over A₀ A₁) (C : Bordism.Over C₀ C₁) :
    ∃ (D₀ D₁ : Collar.Over I X S) (D : Bordism.Over D₀ D₁), Nonempty (Union B C D) :=
  Bordism.Over.exists_union B C

/-- Disjoint unions are unique: between two disjoint unions of the same bordisms over `X` there is
exactly one map that is compatible with the maps of the two bordisms. -/
theorem existsUnique_map_union {D₀' D₁' : Collar.Over I X S} {B : Bordism.Over A₀ A₁}
    {C : Bordism.Over C₀ C₁} {D : Bordism.Over D₀ D₁} {D' : Bordism.Over D₀' D₁'}
    (w : Union B C D) (w' : Union B C D') :
    ∃! φ : Map (.id S) D D', φ.toMap.comp w.left = w'.left ∧ φ.toMap.comp w.right = w'.right :=
  w.existsUnique_map w'

/-- In a disjoint union the points of the two parts are sent to the same points of `X` as before. -/
theorem sendsTo_union {B : Bordism.Over A₀ A₁} {C : Bordism.Over C₀ C₁} {D : Bordism.Over D₀ D₁}
    (w : Union B C D) (x : X) :
    (∀ y, D.toTarget.SendsTo (w.left.onSurface.toFun y).1 x ↔ B.toTarget.SendsTo y.1 x) ∧
      ∀ y, D.toTarget.SendsTo (w.right.onSurface.toFun y).1 x ↔ C.toTarget.SendsTo y.1 x :=
  ⟨w.isOver_left.sendsTo_iff, w.isOver_right.sendsTo_iff⟩

/-- A disjoint union with a connected core has an empty part. -/
theorem isEmpty_or_isEmpty {B : Bordism.Over A₀ A₁} {C : Bordism.Over C₀ C₁}
    {D : Bordism.Over D₀ D₁} (w : Union B C D) (h : IsPreconnected D.core) :
    B.core = ∅ ∨ C.core = ∅ := by
  have : PreconnectedSpace D.core := isPreconnected_iff_preconnectedSpace.1 h
  have key {A A' : Collar.Over I X S} {B : Bordism.Over A A'}
      (φ : Bordism.Map (.id S) B.toBordism D.toBordism) : IsClosed (range φ.onSurface.toFun) := by
    refine (isProperMap_of_comp_of_t2 (g := fun x : D.core => D.surface.proj x)
      φ.onSurface.continuous_toFun ?_ ?_).isClosedMap.isClosed_range
    · exact D.surface.proj.toContinuousMap.continuous.comp continuous_subtype_val
    · exact (congrArg IsProperMap (funext φ.proj_toFun)).mpr B.isProperMap_core
  have e : (range w.left.onSurface.toFun)ᶜ = range w.right.onSurface.toFun := by
    have h := image_compl_eq (s := range Sum.inl) w.isUnion.2.2
    rwa [compl_range_inl, ← range_comp, ← range_comp, eq_comm] at h
  have hc : IsClopen (range w.left.onSurface.toFun) :=
    ⟨key w.left, isClosed_compl_iff.1 (e ▸ key w.right)⟩
  rcases isClopen_iff.1 hc with h | h
  · exact .inl (isEmpty_coe_sort.1 (range_eq_empty_iff.1 h))
  · rw [h, compl_univ] at e
    exact .inr (isEmpty_coe_sort.1 (range_eq_empty_iff.1 e.symm))

end Over

end TwistSanity

end FurtherTheory

end
