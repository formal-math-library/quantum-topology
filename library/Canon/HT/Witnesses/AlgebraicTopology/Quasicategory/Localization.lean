import Canon.AlgebraicTopology.Quasicategory.Localization.Sanity
import Mathlib.CategoryTheory.Limits.Types.Colimits

universe u

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Localization

noncomputable section DiscreteSets

open Simplicial SimplicialCategory CartesianMonoidalCategory Opposite

attribute [local instance high] FunctorToTypes.monoidalClosed

instance : CategoryWithWeakEquivalences Type := ⟨isomorphisms Type⟩
instance : CategoryWithCofibrations Type := ⟨⊤⟩
instance : CategoryWithFibrations Type := ⟨⊤⟩

theorem cofibration_type {X Y : Type} (f : X ⟶ Y) : Cofibration f := ⟨trivial⟩
theorem fibration_type {X Y : Type} (f : X ⟶ Y) : Fibration f := ⟨trivial⟩
theorem weakEquivalence_type_iff {X Y : Type} (f : X ⟶ Y) : WeakEquivalence f ↔ IsIso f :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

theorem trivialCofibration_id (X : Type) : trivialCofibrations Type (𝟙 X) :=
  ⟨trivial, (isomorphisms Type).id_mem X⟩

theorem trivialFibration_id (X : Type) : trivialFibrations Type (𝟙 X) :=
  ⟨trivial, (isomorphisms Type).id_mem X⟩

/-- `f = 𝟙 ≫ f`: a trivial cofibration followed by a fibration. -/
def factTrivCof {X Y : Type} (f : X ⟶ Y) :
    (trivialCofibrations Type).MapFactorizationData (fibrations Type) f where
  Z := X
  i := 𝟙 X
  p := f
  hi := trivialCofibration_id X
  hp := trivial

/-- `f = f ≫ 𝟙`: a cofibration followed by a trivial fibration. -/
def factCof {X Y : Type} (f : X ⟶ Y) :
    (cofibrations Type).MapFactorizationData (trivialFibrations Type) f where
  Z := Y
  i := f
  p := 𝟙 Y
  hi := trivial
  hp := trivialFibration_id Y

instance : ModelCategory Type where
  cm2 := by change (isomorphisms Type).HasTwoOutOfThreeProperty; infer_instance
  cm3a := by change (isomorphisms Type).IsStableUnderRetracts; infer_instance
  cm3b := ⟨fun _ _ ↦ by constructor⟩
  cm3c := ⟨fun _ _ ↦ by constructor⟩
  cm4a i p _ hi _ := by
    have : IsIso i := hi.1
    infer_instance
  cm4b i p _ _ hp := by
    have : IsIso p := hp.1
    infer_instance
  cm5a := ⟨fun f ↦ ⟨factTrivCof f⟩⟩
  cm5b := ⟨fun f ↦ ⟨factCof f⟩⟩

/-- The discrete simplicial set on a type. -/
abbrev disc (S : Type) : SSet.{0} := (Functor.const _).obj S

/-- A map of types as a map of discrete simplicial sets. -/
def discMap {S T : Type} (f : S → T) : disc S ⟶ disc T where
  app _ := ↾f

instance : EnrichedCategory SSet.{0} Type where
  Hom X Y := disc (X ⟶ Y)
  id X := { app _ := ↾fun _ ↦ 𝟙 X }
  comp X Y Z := { app _ := ↾fun p ↦ p.1 ≫ p.2 }
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := rfl

theorem disc_ext {A : SSet.{0}} {S : Type} (f g : A ⟶ disc S)
    (h : ∀ n (a : A.obj n), f.app n a = g.app n a) : f = g := by
  ext n a
  exact h n a

instance : SimplicialCategory Type where
  homEquiv :=
    { toFun f := { app _ := ↾fun _ ↦ f }
      invFun g := g.app (op ⦋0⦌) PUnit.unit
      left_inv _ := rfl
      right_inv g := by
        ext n ⟨⟩
        exact (ConcreteCategory.congr_hom (g.naturality
          (SimplexCategory.const n.unop ⦋0⦌ 0).op) PUnit.unit).symm }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := rfl

theorem disc_app_map {X : SSet.{0}} {S : Type} (t : X ⟶ disc S) {m m' : SimplexCategoryᵒᵖ}
    (g : m ⟶ m') (x : X.obj m) : t.app m' (X.map g x) = t.app m x :=
  (ConcreteCategory.congr_hom (t.naturality g) x)

/-- Every map `Δ[N] ⟶ disc S` is constant, with value its Yoneda element. -/
theorem stdSimplex_disc_app {N : ℕ} {S : Type} (g : Δ[N] ⟶ disc S) {m : SimplexCategoryᵒᵖ}
    (x : Δ[N].obj m) : g.app m x = SSet.yonedaEquiv g := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply g]
  rfl

theorem stdSimplex_disc_const {N : ℕ} {S : Type} (g : Δ[N] ⟶ disc S) {m : SimplexCategoryᵒᵖ}
    (x : Δ[N].obj m) (m' : SimplexCategoryᵒᵖ) (y : Δ[N].obj m') : g.app m x = g.app m' y := by
  rw [stdSimplex_disc_app, stdSimplex_disc_app]

/-- Simplicial sets whose maps from standard simplices are determined by one vertex. -/
def DiscLike (P : SSet.{0}) : Prop :=
  ∀ (N : ℕ) (g₁ g₂ : Δ[N] ⟶ P) (v : Δ[N] _⦋0⦌), g₁.app _ v = g₂.app _ v → g₁ = g₂

theorem discLike_disc (S : Type) : DiscLike (disc S) := by
  intro N g₁ g₂ v h
  ext m x
  exact (stdSimplex_disc_const g₁ x _ v).trans (h.trans (stdSimplex_disc_const g₂ x _ v).symm)

theorem discLike_pullback {P Q R : SSet.{0}} (hP : DiscLike P) (hQ : DiscLike Q) (u : P ⟶ R)
    (w : Q ⟶ R) : DiscLike (pullback u w) := by
  intro N g₁ g₂ v h
  apply pullback.hom_ext
  · exact hP N _ _ v (by simp only [NatTrans.comp_app_apply, h])
  · exact hQ N _ _ v (by simp only [NatTrans.comp_app_apply, h])

theorem horn_vertex_ext {n : ℕ} {i : Fin (n + 1)} (a b : (Λ[n, i] : SSet.{0}) _⦋0⦌)
    (h : a.1 0 = b.1 0) : a = b :=
  Subtype.ext (SSet.stdSimplex.obj₀Equiv.injective h)

theorem horn_const_mem {n : ℕ} (i : Fin (n + 2)) :
    SSet.stdSimplex.const (n + 1) i (op ⦋0⦌) ∈ (SSet.horn.{0} (n + 1) i).obj (op ⦋0⦌) := by
  rw [SSet.mem_horn_iff_notMem_range]
  obtain ⟨k, hk⟩ := exists_ne i
  refine ⟨k, hk, ?_⟩
  rintro ⟨p, hp⟩
  exact hk hp.symm

/-- The vertex `i` of `Λ[n + 1, i]`. -/
def hornVertex {n : ℕ} (i : Fin (n + 2)) : (Λ[n + 1, i] : SSet.{0}) _⦋0⦌ :=
  ⟨_, horn_const_mem i⟩

/-- Every map from a horn to a discrete simplicial set is constant. -/
theorem horn_disc_const {n : ℕ} {i : Fin (n + 2)} {S : Type} (t : (Λ[n + 1, i] : SSet.{0}) ⟶ disc S)
    {k : ℕ} (s : (Λ[n + 1, i] : SSet.{0}) _⦋k⦌) : t.app _ s = t.app _ (hornVertex i) := by
  let j : Fin (n + 2) := s.1 0
  have hw := disc_app_map t (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op s
  rw [← hw]
  by_cases hij : j = i
  · congr 1
    exact horn_vertex_ext _ _ hij
  · have H : Finset.card {i, min i j, max i j} ≤ n + 1 := by
      have hsub : ({i, min i j, max i j} : Finset (Fin (n + 2))) ⊆ {i, j} := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (min_choice i j).imp id id
        · exact (max_choice i j).imp id id
      refine (Finset.card_le_card hsub).trans ((Finset.card_le_two).trans ?_)
      rcases Nat.lt_or_ge 0 n with hn | hn
      · omega
      · exfalso
        obtain ⟨k', hk', hk's⟩ := (SSet.mem_horn_iff_notMem_range s.1 i).1 s.2
        have : k' = j := by
          have := hk'
          have := hij
          omega
        exact hk's ⟨0, this.symm⟩
    let e := SSet.horn.edge (n + 1) i (min i j) (max i j) min_le_max H
    have h0 := disc_app_map t (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e
    have h1 := disc_app_map t (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e
    rcases le_total i j with hle | hle
    · have hA : (Λ[n + 1, i] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e =
          hornVertex i :=
        horn_vertex_ext _ _ (show min i j = i from min_eq_left hle)
      have hB : (Λ[n + 1, i] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e =
          (Λ[n + 1, i] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op s :=
        horn_vertex_ext _ _ (show max i j = j from max_eq_right hle)
      rw [← hB, h1, ← h0, hA]
    · have hA : (Λ[n + 1, i] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e =
          hornVertex i :=
        horn_vertex_ext _ _ (show max i j = i from max_eq_left hle)
      have hB : (Λ[n + 1, i] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e =
          (Λ[n + 1, i] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op s :=
        horn_vertex_ext _ _ (show min i j = j from min_eq_right hle)
      rw [← hB, h0, ← h1, hA]

/-- A map from a discrete simplicial set to a `DiscLike` one is a Kan fibration. -/
theorem rlp_J_of_discLike {S : Type} {P : SSet.{0}} (f : disc S ⟶ P) (hP : DiscLike P) :
    SSet.modelCategoryQuillen.J.rlp f := by
  intro A B ι hι
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hι
  obtain ⟨n, ⟨i⟩⟩ := hι
  constructor
  intro t b sq
  let a : S := t.app (op ⦋0⦌) (hornVertex i)
  let l : Δ[n + 1] ⟶ disc S := (SSet.yonedaEquiv (X := disc S) (n := ⦋n + 1⦌)).symm a
  have hl : ∀ {m} (x : Δ[n + 1].obj m), l.app m x = a := fun x ↦
    (stdSimplex_disc_app l x).trans
      ((SSet.yonedaEquiv (X := disc S) (n := ⦋n + 1⦌)).apply_symm_apply a)
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · ext m s
    obtain ⟨⟨k⟩⟩ := m
    change l.app _ s.1 = t.app _ s
    rw [hl, horn_disc_const]
  · apply hP (n + 1) _ _ (hornVertex i).1
    change f.app _ (l.app _ (hornVertex i).1) = b.app _ ((Λ[n + 1, i]).ι.app _ (hornVertex i))
    rw [hl, ← NatTrans.comp_app_apply]
    exact ConcreteCategory.congr_hom (congrArg (fun φ ↦ NatTrans.app φ (op ⦋0⦌)) sq.w) _

/-- The map `d ⟶ ⦋0⦌` of `SimplexCategoryᵒᵖ` to a level from `⦋0⦌`. -/
def toZero (d : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ d := (SimplexCategory.const d.unop ⦋0⦌ 0).op

theorem toZero_comp {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d') : toZero d ≫ g = toZero d' := by
  apply Quiver.Hom.unop_inj
  ext : 3
  exact Subsingleton.elim (α := Fin 1) _ _

variable {K : SSet.{0}} {S : Type}

/-- An `N`-simplex of `[K, disc S]` does not depend on the index map. -/
theorem ihom_disc_app {N : ℕ} (ψ : ((ihom K).obj (disc S)).obj (op ⦋N⦌)) {d : SimplexCategoryᵒᵖ}
    (f f' : op ⦋N⦌ ⟶ d) (k : K.obj d) : ψ.app d f k = ψ.app d f' k := by
  have nat : ∀ {d d' : SimplexCategoryᵒᵖ} (a : op ⦋N⦌ ⟶ d) (g : d ⟶ d') (k : K.obj d),
      ψ.app d' (a ≫ g) (K.map g k) = ψ.app d a k := fun a g k ↦
    ConcreteCategory.congr_hom (ψ.naturality g a) k
  have key : ∀ (x : K _⦋0⦌) (u u' : op ⦋N⦌ ⟶ op ⦋0⦌), ψ.app _ u x = ψ.app _ u' x := by
    intro x u u'
    let Φ : Δ[N] ⟶ disc S :=
      { app d := ↾fun y ↦ ψ.app d (SSet.stdSimplex.objEquiv y).op (K.map (toZero d) x)
        naturality d d' g := by
          ext y
          change ψ.app d' ((SSet.stdSimplex.objEquiv y).op ≫ g) (K.map (toZero d') x) =
            ψ.app d (SSet.stdSimplex.objEquiv y).op (K.map (toZero d) x)
          rw [← toZero_comp g, Functor.map_comp_apply, nat] }
    have hu := stdSimplex_disc_app Φ (SSet.stdSimplex.objEquiv.symm u.unop)
    have hu' := stdSimplex_disc_app Φ (SSet.stdSimplex.objEquiv.symm u'.unop)
    have hz : toZero (op ⦋0⦌) = 𝟙 _ := by
      apply Quiver.Hom.unop_inj
      ext : 3
      exact Subsingleton.elim (α := Fin 1) _ _
    have e1 : Φ.app _ (SSet.stdSimplex.objEquiv.symm u.unop) = ψ.app _ u x := by
      change ψ.app _ _ (K.map (toZero _) x) = _
      rw [hz, Functor.map_id_apply]
      rfl
    have e2 : Φ.app _ (SSet.stdSimplex.objEquiv.symm u'.unop) = ψ.app _ u' x := by
      change ψ.app _ _ (K.map (toZero _) x) = _
      rw [hz, Functor.map_id_apply]
      rfl
    rw [← e1, ← e2, hu, hu']
  let v : d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop 0).op
  rw [← nat f v k, ← nat f' v k, key]

/-- `π₀ K`, as the colimit of `K : SimplexCategoryᵒᵖ ⥤ Type`. -/
abbrev pi0 (K : SSet.{0}) : Type := colimit K

/-- The component of a simplex. -/
noncomputable abbrev cls (K : SSet.{0}) {d : SimplexCategoryᵒᵖ} (k : K.obj d) : pi0 K :=
  colimit.ι K d k

theorem cls_map (K : SSet.{0}) {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d') (k : K.obj d) :
    cls K (K.map g k) = cls K k :=
  colimit.w_apply K g k

/-- A map `c ⟶ d` of `SimplexCategoryᵒᵖ` (constant at the vertex `0`). -/
def fromC (c d : SimplexCategoryᵒᵖ) : c ⟶ d := (SimplexCategory.const d.unop c.unop 0).op

/-- The map `K ⟶ disc S` defined by an `N`-simplex of `[K, disc S]`. -/
def ofIhom {N : ℕ} (ψ : ((ihom K).obj (disc S)).obj (op ⦋N⦌)) : K ⟶ disc S where
  app d := ↾fun k ↦ ψ.app d (fromC _ d) k
  naturality d d' g := by
    ext k
    change ψ.app d' (fromC _ d') (K.map g k) = ψ.app d (fromC _ d) k
    rw [ihom_disc_app ψ (fromC _ d') (fromC _ d ≫ g)]
    exact ConcreteCategory.congr_hom (ψ.naturality g (fromC _ d)) k

/-- Descend a map `K ⟶ disc S` to `π₀ K`. -/
noncomputable abbrev descPi0 (t : K ⟶ disc S) : pi0 K → S := colimit.desc K ⟨S, t⟩

theorem descPi0_cls (t : K ⟶ disc S) {d : SimplexCategoryᵒᵖ} (k : K.obj d) :
    descPi0 t (cls K k) = t.app d k :=
  colimit.ι_desc_apply (F := K) (⟨S, t⟩ : Cocone K) d k

theorem pi0_induction {P : pi0 K → Prop} (h : ∀ d (k : K.obj d), P (cls K k)) (q : pi0 K) :
    P q := by
  obtain ⟨d, k, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit K) q
  exact h d k

variable (K) in
/-- The unit `K ⟶ Map(X, π₀ K × X)`, `k ↦ (x ↦ ([k], x))`. -/
noncomputable def tensorUnitD (X : Type) : K ⟶ (X ⟶[SSet.{0}] (pi0 K ⊗ X : Type)) where
  app _ := ↾fun k ↦ ↾fun x ↦ (cls K k, x)
  naturality _ _ g := by
    ext k
    change (↾fun x ↦ (cls K (K.map g k), x) : X ⟶ pi0 K ⊗ X) = ↾fun x ↦ (cls K k, x)
    rw [cls_map]

theorem tensorComparison_apply (X Y : Type) {N : ℕ}
    (φ : ((pi0 K ⊗ X : Type) ⟶[SSet.{0}] Y).obj (op ⦋N⦌))
    {d : SimplexCategoryᵒᵖ} (f : op ⦋N⦌ ⟶ d) (k : K.obj d) (x : X) :
    (show X ⟶ Y from ((tensorComparison SSet.{0} (tensorUnitD K X) Y).app _ φ).app d f k) x =
      (show (pi0 K ⊗ X : Type) ⟶ Y from φ) (cls K k, x) :=
  rfl

theorem isIso_tensorComparisonD (X Y : Type) :
    IsIso (tensorComparison SSet.{0} (tensorUnitD K X) Y) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨N⟩⟩
  rw [isIso_iff_bijective]
  constructor
  · intro φ φ' h
    refine ConcreteCategory.hom_ext (C := Type) (show (pi0 K ⊗ X : Type) ⟶ Y from φ)
      (show (pi0 K ⊗ X : Type) ⟶ Y from φ') ?_
    rintro ⟨q, x⟩
    induction q using pi0_induction with
    | h d k =>
      exact congrArg (fun ψ ↦ (show X ⟶ Y from
        (ψ : ((ihom K).obj (X ⟶[SSet.{0}] Y)).obj _).app d (fromC _ d) k) x) h
  · intro ψ
    refine ⟨(↾fun p : pi0 K × X ↦
      (show X ⟶ Y from descPi0 (ofIhom (S := X ⟶ Y) ψ) p.1) p.2 : (pi0 K ⊗ X : Type) ⟶ Y), ?_⟩
    apply Functor.HomObj.ext
    funext d f
    ext k
    refine ConcreteCategory.hom_ext (C := Type) (Y := Y) (show X ⟶ Y from _) (show X ⟶ Y from _)
      fun x ↦ ?_
    change (show X ⟶ Y from descPi0 (ofIhom (S := X ⟶ Y) ψ) (cls K k)) x = _
    rw [descPi0_cls]
    change (show X ⟶ Y from ψ.app d (fromC _ d) k) x = (show X ⟶ Y from ψ.app d f k) x
    rw [ihom_disc_app (S := X ⟶ Y) ψ (fromC _ d) f]

variable (K) in
/-- The counit `K ⟶ Map(Y^{π₀ K}, Y)`, `k ↦ (h ↦ h [k])`. -/
noncomputable def cotensorCounitD (Y : Type) : K ⟶ ((pi0 K ⟶ Y : Type) ⟶[SSet.{0}] Y) where
  app _ := ↾fun k ↦ ↾fun h ↦ h (cls K k)
  naturality _ _ g := by
    ext k
    change (↾fun h ↦ h (cls K (K.map g k)) : (pi0 K ⟶ Y) ⟶ Y) = ↾fun h ↦ h (cls K k)
    rw [cls_map]

theorem isIso_cotensorComparisonD (X Y : Type) :
    IsIso (cotensorComparison SSet.{0} (cotensorCounitD K Y) X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨N⟩⟩
  rw [isIso_iff_bijective]
  constructor
  · intro φ φ' h
    refine ConcreteCategory.hom_ext (C := Type) (show X ⟶ (pi0 K ⟶ Y : Type) from φ)
      (show X ⟶ (pi0 K ⟶ Y : Type) from φ') fun x ↦ ?_
    refine ConcreteCategory.hom_ext (C := Type) (Y := Y) (show (pi0 K ⟶ Y : Type) from _)
      (show (pi0 K ⟶ Y : Type) from _) fun q ↦ ?_
    induction q using pi0_induction with
    | h d k =>
      exact congrArg (fun ψ ↦ (show X ⟶ Y from
        (ψ : ((ihom K).obj (X ⟶[SSet.{0}] Y)).obj _).app d (fromC _ d) k) x) h
  · intro ψ
    refine ⟨(↾fun x : X ↦ (↾fun q : pi0 K ↦
      (show X ⟶ Y from descPi0 (ofIhom (S := X ⟶ Y) ψ) q) x : (pi0 K ⟶ Y : Type)) :
        X ⟶ (pi0 K ⟶ Y : Type)), ?_⟩
    apply Functor.HomObj.ext
    funext d f
    ext k
    refine ConcreteCategory.hom_ext (C := Type) (Y := Y) (show X ⟶ Y from _) (show X ⟶ Y from _)
      fun x ↦ ?_
    change (show X ⟶ Y from descPi0 (ofIhom (S := X ⟶ Y) ψ) (cls K k)) x = _
    rw [descPi0_cls]
    change (show X ⟶ Y from ψ.app d (fromC _ d) k) x = (show X ⟶ Y from ψ.app d f k) x
    rw [ihom_disc_app (S := X ⟶ Y) ψ (fromC _ d) f]

/-- Tensors `K ⊗ X = π₀ K × X`. -/
noncomputable def tensorD (K : SSet.{0}) (X : Type) : EnrichedTensor SSet.{0} K X where
  obj := pi0 K ⊗ X
  unit := tensorUnitD K X
  isIso_comparison := isIso_tensorComparisonD X

/-- Cotensors `Y^K = Y^{π₀ K}`. -/
noncomputable def cotensorD (K : SSet.{0}) (Y : Type) : EnrichedCotensor SSet.{0} K Y where
  obj := (pi0 K ⟶ Y : Type)
  counit := cotensorCounitD K Y
  isIso_comparison X := isIso_cotensorComparisonD X Y

instance : SimpliciallyPowered Type where
  nonempty_tensor K X := ⟨tensorD K X⟩
  nonempty_cotensor K Y := ⟨cotensorD K Y⟩

theorem isIso_π_of_isIso_left {X₁ Y₁ X₃ Y₃ : Type} (i : X₁ ⟶ Y₁) (p : X₃ ⟶ Y₃) [IsIso i] :
    IsIso (Functor.PullbackObjObj.ofHasPullback (sHomFunctor Type) i p).π := by
  let sq := Functor.PullbackObjObj.ofHasPullback (sHomFunctor Type) i p
  have := sq.isPullback.isIso_fst_of_isIso
  have : IsIso (sq.π ≫ sq.fst) := by rw [sq.π_fst]; infer_instance
  exact IsIso.of_isIso_comp_right sq.π sq.fst

theorem isIso_π_of_isIso_right {X₁ Y₁ X₃ Y₃ : Type} (i : X₁ ⟶ Y₁) (p : X₃ ⟶ Y₃) [IsIso p] :
    IsIso (Functor.PullbackObjObj.ofHasPullback (sHomFunctor Type) i p).π := by
  let sq := Functor.PullbackObjObj.ofHasPullback (sHomFunctor Type) i p
  have := sq.isPullback.isIso_snd_of_isIso
  have : IsIso (sq.π ≫ sq.snd) := by rw [sq.π_snd]; infer_instance
  exact IsIso.of_isIso_comp_right sq.π sq.snd

/-- Sets with the trivial model structure and the discrete enrichment form a simplicial model
category: the pullback-hom of discrete mapping spaces is a Kan fibration, an isomorphism when
`i` or `p` is. -/
instance : SimplicialModelCategory Type where
  sm7 A B X Y i p _ _ := by
    refine ⟨rlp_J_of_discLike (S := B ⟶ X) _
      (discLike_pullback (discLike_disc _) (discLike_disc _) _ _), fun h ↦ ?_⟩
    rcases h with hi | hp
    · have : IsIso i := hi.1
      have := isIso_π_of_isIso_left i p
      exact MorphismProperty.rlp_of_isIso _ _
    · have : IsIso p := hp.1
      have := isIso_π_of_isIso_right i p
      exact MorphismProperty.rlp_of_isIso _ _

/-- Every set is cofibrant in the trivial model structure. -/
theorem isCofibrant_type (X : Type) : IsCofibrant X := cofibration_type _

/-- Every set is fibrant in the trivial model structure. -/
theorem isFibrant_type (X : Type) : IsFibrant X := fibration_type _

/-- **Model** (`CofibrantFibrantCorrespondence`): the object `(1, Bool)` of the simplicial
category `M` of HA, Construction 1.3.4.18, for the simplicial model category of sets (trivial
model structure, discrete enrichment): the two-element set, cofibrant and fibrant, over the
vertex `1` of `Δ¹`. -/
def boolOverOne : CofibrantFibrantCorrespondence Type where
  idx := 1
  obj := Bool
  isCofibrant := isCofibrant_type Bool
  isFibrant _ := isFibrant_type Bool

/-- The object `(0, Bool)` of `M`, over the vertex `0` of `Δ¹`. -/
def boolOverZero : CofibrantFibrantCorrespondence Type where
  idx := 0
  obj := Bool
  isCofibrant := isCofibrant_type Bool
  isFibrant h := absurd h (by decide)

/-- Into `(1, Bool)`, the mapping space of `M` is all of `Map(Bool, Bool)`: every vertex, e.g.
`not`, is a map of `M`. -/
theorem mem_mapping_boolOverOne (x : CofibrantFibrantCorrespondence Type)
    {m : SimplexCategoryᵒᵖ} (σ : (x.obj ⟶[SSet.{0}] Bool).obj m) :
    σ ∈ (CofibrantFibrantCorrespondence.mapping x boolOverOne).obj m :=
  Or.inl rfl

/-- There are no maps `(1, Bool) ⟶ (0, Bool)` in `M`. -/
theorem isEmpty_boolOverOne_boolOverZero (m : SimplexCategoryᵒᵖ) :
    IsEmpty ((boolOverOne ⟶[SSet.{0}] boolOverZero).obj m) :=
  CofibrantFibrantCorrespondence.isEmpty_of_idx rfl rfl m

end DiscreteSets

end HT.Witnesses.AlgebraicTopology.Quasicategory.Localization
