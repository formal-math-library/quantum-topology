/-
Shrinks of families of unions of planes, and maps of cocones on families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.PathCocone
import Canon.Bridge.Proofs.FactorizationHomology.Families.Morphisms
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pseudo
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskShrink
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceExtension

/-!
# Maps of cocones on families of unions of planes

The data on families give a functor on disk families in the sense of `DiskFunctor`.  A family of
unions of planes shrinks member by member, so every map of cocones on families commutes with the
actions of paths.

* `FamPseudo.diskFunctor`: the functor.
* `DiskFunctor.SliceCocone.move_comp_app_of_lifts`: the local criterion.
* `FamPseudo.move_comp_app`, `FamPseudo.pathCoconeIso`: maps of cocones on families.
-/

open CategoryTheory InfinityCat Set Topology TopologicalSpace

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam

namespace DiskFunctor.SliceCocone

variable {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C}
  {P : C → Prop} {F : DiskFunctor hC P} {M : C} {E : Type*} [Category E]

/-- When a morphism to `D` acting by an equivalence lifts nearby maps through the maps
themselves, maps of cocones commute with the actions of paths at `D`. -/
theorem move_comp_app_of_lifts {G G' : F.SliceCocone M E} (m : G ⟶ G') (A : G.PathAction)
    (A' : G'.PathAction) (D : {D : C // P D}) (s : D.1 ⟶ D.1)
    [((F.map D D).obj ⟨s⟩).IsEquivalence] (U : (D.1 ⟶ M) → Opens (D.1 ⟶ M))
    (hU : ∀ e, e ∈ U e) (l : ∀ e, C(U e, D.1 ⟶ D.1)) (hl : ∀ e (x : U e), l e x ≫ e = s ≫ x.1)
    {f g : D.1 ⟶ M} (γ : Path f g) :
    A.move D γ ≫ m.app D g = m.app D f ≫ A'.move D γ := by
  suffices H : ∀ (f g : D.1 ⟶ M) (c : Path.Homotopic.Quotient f g) (γ : Path f g),
      Path.Homotopic.Quotient.mk γ = c → A.move D γ ≫ m.app D g = m.app D f ≫ A'.move D γ from
    H f g _ γ rfl
  intro f g c
  refine Canon.PathClass.induction_of_local (U := fun e => (U e : Set (D.1 ⟶ M)))
    (fun e => (U e).isOpen) (fun e => ⟨e, hU e⟩)
    (R := fun f g c => ∀ γ : Path f g,
      Path.Homotopic.Quotient.mk γ = c → A.move D γ ≫ m.app D g = m.app D f ≫ A'.move D γ)
    ?_ ?_ c
  · intro x y z c₁ c₂ h₁ h₂ γ hγ
    induction c₁ using Path.Homotopic.Quotient.ind with | mk q₁ =>
    induction c₂ using Path.Homotopic.Quotient.ind with | mk q₂ =>
    rw [← Path.Homotopic.Quotient.mk_trans] at hγ
    have hh := Path.Homotopic.Quotient.exact hγ
    rw [A.move_congr D hh, A'.move_congr D hh, A.move_trans, A'.move_trans, Category.assoc,
      h₂ q₂ rfl, ← Category.assoc, h₁ q₁ rfl, Category.assoc]
  · intro e x y q hq γ hγ
    have hh := Path.Homotopic.Quotient.exact hγ
    rw [A.move_congr D hh, A'.move_congr D hh]
    apply ((Functor.whiskeringLeft _ _ E).obj ((F.map D D).obj ⟨s⟩)).map_injective
    refine (SliceCocone.push_comp_app G m s _ _ rfl rfl).1 ?_
    rw [← A.move_precomp s q rfl rfl, ← A'.move_precomp s q rfl rfl]
    have hl' : ∀ t, q t ∈ U e := fun t => hq ⟨t, rfl⟩
    let α : Path (l e ⟨x, q.source ▸ hl' 0⟩) (l e ⟨y, q.target ▸ hl' 1⟩) :=
      { toFun := fun t => l e ⟨q t, hl' t⟩
        continuous_toFun := (l e).continuous.comp (q.continuous.subtype_mk hl')
        source' := by simp only [q.source]
        target' := by simp only [q.target] }
    have he : pathPrecomp hC s q rfl rfl = pathPostcomp hC α e (hl _ _) (hl _ _) :=
      Path.ext (funext fun t => (hl e ⟨q t, hl' t⟩).symm)
    rw [he, A.move_postcomp, A'.move_postcomp]
    exact G.act_comp_app m _ _ _ _

end DiskFunctor.SliceCocone

namespace FamPseudo

section DiskFunctor

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {P : C → Prop}
  (V : FamPseudo k U hC P)

/-- The families of the objects with the property. -/
abbrev HasMembers (P : C → Prop) (X : OperadicNerve.Fam U hC) : Prop :=
  ∀ i, P (X.2 i)

/-- The isomorphism of functors of an isomorphism of morphisms of families. -/
def toFunctors (A B : PrOp.Fam.{w} k) : (A ⟶ B) ⥤ (A.total ⥤ B.total) where
  obj f := PrOp.Fam.Hom.functor f
  map a := a.1.hom

theorem val_congr {X Y : FamIn U hC P} {f g : X.1 ⟶ Y.1} (h : f = g) :
    (V.val X Y).obj ⟨f⟩ = (V.val X Y).obj ⟨g⟩ :=
  h ▸ rfl

theorem comp_natural_left {X Y Z : FamIn U hC P} {f f' : X.1 ⟶ Y.1}
    (α : Path.Homotopic.Quotient f f') (g : Y.1 ⟶ Z.1) (x : (V.obj X).total) :
    cellApp ((V.val X Z).map (X := ⟨f ≫ g⟩) (Y := ⟨f' ≫ g⟩) (classComp α (.refl g))) x ≫
        cellApp (V.comp f' g) x =
      cellApp (V.comp f g) x ≫ (PrOp.Fam.Hom.functor ((V.val Y Z).obj ⟨g⟩)).map
        (cellApp ((V.val X Y).map (X := ⟨f⟩) (Y := ⟨f'⟩) α) x) := by
  have key := V.comp_natural α (.refl g) x
  rw [val_map_refl, cellApp_id] at key
  exact key.trans (congrArg (_ ≫ ·) (Category.comp_id _))

theorem comp_natural_right {X Y Z : FamIn U hC P} (f : X.1 ⟶ Y.1) {g g' : Y.1 ⟶ Z.1}
    (β : Path.Homotopic.Quotient g g') (x : (V.obj X).total) :
    cellApp ((V.val X Z).map (X := ⟨f ≫ g⟩) (Y := ⟨f ≫ g'⟩) (classComp (.refl f) β)) x ≫
        cellApp (V.comp f g') x =
      cellApp (V.comp f g) x ≫ cellApp ((V.val Y Z).map (X := ⟨g⟩) (Y := ⟨g'⟩) β)
        ((PrOp.Fam.Hom.functor ((V.val X Y).obj ⟨f⟩)).obj x) := by
  have key := V.comp_natural (.refl f) β x
  rw [val_map_refl, cellApp_id] at key
  exact key.trans (congrArg (_ ≫ ·)
    ((congrArg (· ≫ _) ((PrOp.Fam.Hom.functor _).map_id _)).trans (Category.id_comp _)))

theorem comp_id_left_app {X Y : FamIn U hC P} (g : X.1 ⟶ Y.1) (x : (V.obj X).total) :
    cellApp (V.comp (𝟙 X.1) g) x = eqToHom (by rw [V.val_id, Category.id_comp, Category.id_comp]) := by
  rw [V.comp_id_left, cellApp_eqToHom]

theorem comp_id_right_app {X Y : FamIn U hC P} (f : X.1 ⟶ Y.1) (x : (V.obj X).total) :
    cellApp (V.comp f (𝟙 Y.1)) x = eqToHom (by rw [V.val_id, Category.comp_id, Category.comp_id]) := by
  rw [V.comp_id_right, cellApp_eqToHom]

/-- A naturality equation, with identities in front of the comparisons. -/
theorem comp_conj {A : Type*} [Category A] {a b c d : A} {p : a ⟶ b} {q : b ⟶ c} {r : a ⟶ d}
    (s : d ⟶ c) (h : p ≫ q = r ≫ s) : p ≫ 𝟙 b ≫ q = (𝟙 a ≫ r) ≫ s := by
  simpa using h

/-- An associativity equation, with equalities in front of the comparisons. -/
theorem assoc_conj {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {a₁ a₂ : A}
    {b₀ b₁ b₂ : B} {p : b₀ ⟶ F.obj a₁} {m : a₁ ⟶ a₂} {q : b₁ ⟶ b₂}
    {r' : b₂ ⟶ F.obj a₂} {e : b₀ = b₁} {E : b₀ ⟶ b₁} (hE : E = eqToHom e)
    (h : p ≫ F.map m = eqToHom e ≫ q ≫ r') :
    (𝟙 _ ≫ p) ≫ F.map (𝟙 _ ≫ m) = (E ≫ q) ≫ 𝟙 _ ≫ r' := by
  subst hE
  simpa using h

/-- A unit equation with equalities. -/
theorem unit_conj {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {a a' : A} {b₁ : B}
    {E : F.obj a' ⟶ b₁} {e₁ : F.obj a' = b₁} {c : b₁ ⟶ F.obj a} {e₂ : b₁ = F.obj a} {i : a ⟶ a'}
    {e₃ : a = a'} (hE : E = eqToHom e₁) (hi : i = eqToHom e₃) (hc : c = eqToHom e₂) :
    (E ≫ c) ≫ F.map i = 𝟙 (F.obj a') := by
  subst hE hi hc
  simp [eqToHom_map]

/-- A unit equation with equalities. -/
theorem unit_conj' {A : Type*} [Category A] {b b₁ b₂ : A} {E : b ⟶ b₁} {e₁ : b = b₁}
    {c : b₁ ⟶ b₂} {e₂ : b₁ = b₂} {i : b₂ ⟶ b} {e₃ : b₂ = b} (hE : E = eqToHom e₁)
    (hi : i = eqToHom e₃) (hc : c = eqToHom e₂) : (E ≫ c) ≫ i = 𝟙 b := by
  subst hE hi hc
  simp

/-- The data on families as a functor on the families of objects with the property. -/
def diskFunctor : DiskFunctor.{w, w + 1}
    (fun X Y Z => OperadicNerve.Fam.continuous_comp_hom (U := U) (hC := hC) X Y Z)
    (HasMembers P) where
  obj X := Cat.of (V.obj X).total
  map X Y := V.val X Y ⋙ toFunctors _ _
  mapId X := eqToIso (congrArg PrOp.Fam.Hom.functor (V.val_id X))
  mapComp f g h w := eqToIso (congrArg PrOp.Fam.Hom.functor (V.val_congr w.symm)) ≪≫
    (V.comp f g).1
  mapComp_left {X Y Z f f'} α g {h h'} w w' x := by
    subst w w'
    exact comp_conj _ (V.comp_natural_left (Path.Homotopic.Quotient.mk α) g x)
  mapComp_right {X Y Z} f {g g'} β {h h'} w w' x := by
    subst w w'
    exact comp_conj _ (V.comp_natural_right f (Path.Homotopic.Quotient.mk β) x)
  mapComp_assoc {X Y Z T} f g h fg gh e h₁ h₂ h₃ h₄ x := by
    subst h₁ h₂ h₃
    exact assoc_conj (PrOp.Fam.Hom.functor ((V.val Z T).obj ⟨h⟩))
      (eqToHom_app (congrArg PrOp.Fam.Hom.functor (V.val_congr h₄.symm)) x)
      (V.comp_assoc f g h x)
  mapId_comp {X Y} g x :=
    unit_conj (PrOp.Fam.Hom.functor ((V.val X Y).obj ⟨g⟩))
      (eqToHom_app (congrArg PrOp.Fam.Hom.functor (V.val_congr (Category.id_comp g).symm)) x)
      (eqToHom_app (congrArg PrOp.Fam.Hom.functor (V.val_id X)) x)
      (V.comp_id_left_app g x)
  mapComp_id {X Y} f x :=
    unit_conj' (eqToHom_app (congrArg PrOp.Fam.Hom.functor (V.val_congr (Category.comp_id f).symm)) x)
      (eqToHom_app (congrArg PrOp.Fam.Hom.functor (V.val_id Y)) _) (V.comp_id_right_app f x)

end DiskFunctor

/-! ### Families of unions of planes -/

section Surfaces

open Surface OperadicNerve

variable {k : Type w} [CommRing k]
  (V : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false)
    (Surface.IsDiskUnion false))
  (X : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false))

/-- Maps that send the squares into the image of a map lift continuously after a shrink. -/
theorem exists_continuous_lift {D W M : Surface.{w + 1} false} (c : DiskCover D) {r : ℝ}
    (hr : 0 < r) (v : W ⟶ M) {T : Type (w + 1)} [TopologicalSpace T] (φ : T → (D ⟶ M))
    (hφ : Continuous φ) (h : ∀ t, MapsTo (Hom.toContinuousMap (φ t))
      (c.squares (r * (Real.pi / 2))) (range (Hom.toContinuousMap v))) :
    ∃ l : C(T, D ⟶ W), ∀ t, l t ≫ v = c.shrinkHom hr ≫ φ t := by
  choose l hl using fun t =>
    Surface.exists_comp_eq_of_range_subset v _ (c.range_shrinkHom_comp_subset hr (h t))
  refine ⟨⟨l, ?_⟩, hl⟩
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
  refine (ContinuousMap.isInducing_postcomp (Hom.toContinuousMap v)
    (Hom.isOpenEmbedding v).isInducing).continuous_iff.2 ?_
  refine Continuous.congr (continuous_subtype_val.comp
    ((Surface.continuous_comp false D D M).comp
      ((continuous_const (y := c.shrinkHom hr)).prodMk hφ))) fun t => ?_
  exact congrArg Subtype.val (hl t).symm

variable {X}

/-- The member by member morphisms of a family to itself. -/
theorem exists_memberwise (f : ∀ i, X.2 i ⟶ X.2 i) :
    ∃ F : X ⟶ X, Fam.Hom.index F = some ∧
      ∀ i (hF : Fam.Hom.index F i = some i), slot F hF = f i := by
  obtain ⟨F, hF, hslot⟩ := exists_hom_of_slots (X := X) (Y := X) some
    (fun i j h => f i ≫ eqToHom (congrArg X.2 (Option.some_injective _ h)))
    (fun i j h => Surface.Hom.injective (f i ≫ eqToHom _)) (fun i i' hne j h h' =>
      absurd ((Option.some_injective _ h).trans (Option.some_injective _ h').symm) hne)
  exact ⟨F, hF, fun i hi => (hslot i i rfl hi).trans (Category.comp_id _)⟩

variable {D : FamIn (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false)
  (Surface.IsDiskUnion false)}

/-- A shrink of a family of unions of planes acts by an equivalence. -/
theorem exists_shrink (c : ∀ i, DiskCover (D.1.2 i)) :
    ∃ s : D.1 ⟶ D.1, Fam.Hom.index s = some ∧
      (∀ i (h : Fam.Hom.index s i = some i), slot s h = (c i).shrinkHom one_pos) ∧
      ((V.diskFunctor.map D D).obj ⟨s⟩).IsEquivalence := by
  choose φ hφ hφslot using fun t =>
    exists_memberwise (X := D.1) fun i => (c i).shrinkPath one_pos t
  have hcont : Continuous φ := continuous_of_slots some hφ fun i j hi => by
    obtain rfl := Option.some_injective _ hi
    exact ((c i).shrinkPath one_pos).continuous.congr fun t => (hφslot t i _).symm
  have h0 : φ 0 = 𝟙 D.1 := hom_ext_slots ((hφ 0).trans rfl) fun i j hF hG => by
    obtain rfl : i = j := Option.some_injective _ ((congrFun (hφ 0) i).symm.trans hF)
    rw [hφslot 0 i hF, slot_id, Path.source]
  let γ : (⟨𝟙 D.1⟩ : FundamentalGroupoid (D.1 ⟶ D.1)) ⟶ ⟨φ 1⟩ := Path.Homotopic.Quotient.mk
    { toFun := φ, continuous_toFun := hcont, source' := h0, target' := rfl }
  exact ⟨φ 1, hφ 1, fun i h => (hφslot 1 i h).trans ((c i).shrinkPath one_pos).target,
    Functor.isEquivalence_of_iso
      ((V.diskFunctor.mapId D).symm ≪≫ (V.diskFunctor.map D D).mapIso (asIso γ))⟩

/-- Maps of cocones on families commute with the actions of paths. -/
theorem move_comp_app {E : Type*} [Category E] {G G' : V.diskFunctor.SliceCocone X E}
    (m : G ⟶ G') (A : G.PathAction) (A' : G'.PathAction) {f g : D.1 ⟶ X} (γ : Path f g) :
    A.move D γ ≫ m.app D g = m.app D f ≫ A'.move D γ := by
  have c : ∀ i, DiskCover (D.1.2 i) := fun i => (nonempty_diskCover (D.2 i)).some
  obtain ⟨s, hs, hsslot, _⟩ := V.exists_shrink c
  let O (e : D.1 ⟶ X) : Opens (D.1 ⟶ X) :=
    ⟨{x | Fam.Hom.index x = Fam.Hom.index e},
      (Fam.isLocallyConstant_hom_index D.1 X).isOpen_fiber _⟩
  let good (e : D.1 ⟶ X) : Set (O e) :=
    ⋂ i, ⋂ j, ⋂ h : Fam.Hom.index e i = some j,
      {x : O e | MapsTo (Hom.toContinuousMap (slot x.1 ((congrFun x.2 i).trans h)))
        ((c i).squares (1 * (Real.pi / 2))) (range (Hom.toContinuousMap (slot e h)))}
  have hgood : ∀ e, IsOpen (good e) := fun e => isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun h =>
      (ContinuousMap.isOpen_setOfPred_mapsTo ((c i).isCompact_squares _)
        (Hom.isOpenEmbedding (slot e h)).isOpen_range).preimage
          (continuous_subtype_val.comp
            (continuous_slot (φ := fun x : O e => x.1) continuous_subtype_val
              fun x => (congrFun x.2 i).trans h))
  let U (e : D.1 ⟶ X) : Opens (D.1 ⟶ X) :=
    ⟨Subtype.val '' good e, (O e).isOpen.isOpenMap_subtype_val _ (hgood e)⟩
  have hU : ∀ e, e ∈ U e := fun e => ⟨⟨e, rfl⟩,
    mem_iInter.2 fun i => mem_iInter.2 fun j => mem_iInter.2 fun h y _ => ⟨y, rfl⟩, rfl⟩
  have hidx : ∀ {e} (x : U e), Fam.Hom.index x.1 = Fam.Hom.index e := by
    rintro e ⟨_, y, hy, rfl⟩
    exact y.2
  have hmaps : ∀ {e} (x : U e) i j (h : Fam.Hom.index e i = some j),
      MapsTo (Hom.toContinuousMap (slot x.1 ((congrFun (hidx x) i).trans h)))
        ((c i).squares (1 * (Real.pi / 2))) (range (Hom.toContinuousMap (slot e h))) := by
    rintro e ⟨_, y, hy, rfl⟩ i j h
    exact mem_iInter.1 (mem_iInter.1 (mem_iInter.1 hy i) j) h
  have key : ∀ e, ∃ l : C(U e, D.1 ⟶ D.1), ∀ x : U e, l x ≫ e = s ≫ x.1 := fun e => by
    have hmem : ∀ i, ∃ l : C(U e, D.1.2 i ⟶ D.1.2 i), ∀ x j (h : Fam.Hom.index e i = some j),
        l x ≫ slot e h = (c i).shrinkHom one_pos ≫ slot x.1 ((congrFun (hidx x) i).trans h) :=
      fun i => by
      rcases Option.eq_none_or_eq_some (Fam.Hom.index e i) with hi | ⟨j, hi⟩
      · exact ⟨ContinuousMap.const _ (𝟙 _), fun x j h =>
          absurd (hi.symm.trans h) (Option.some_ne_none j).symm⟩
      · obtain ⟨l, hl⟩ := exists_continuous_lift (c i) one_pos (slot e hi)
          (fun x : U e => slot x.1 ((congrFun (hidx x) i).trans hi))
          (continuous_slot continuous_subtype_val _) fun x => hmaps x i j hi
        exact ⟨l, fun x j' h => by obtain rfl : j = j' := Option.some_injective _ (hi.symm.trans h); exact hl x⟩
    choose l hl using hmem
    choose L hL hLslot using fun x : U e => exists_memberwise (X := D.1) fun i => l i x
    refine ⟨⟨L, continuous_of_slots some hL fun i j hi => ?_⟩, fun x => ?_⟩
    · obtain rfl := Option.some_injective _ hi
      exact (l i).continuous.congr fun x => (hLslot x i _).symm
    · have hl₁ : ∀ i, Fam.Hom.index (L x ≫ e) i = Fam.Hom.index e i := fun i =>
        (Fam.Hom.index_comp _ _ i).trans (by rw [hL x]; rfl)
      have hs₁ : ∀ i, Fam.Hom.index (s ≫ x.1) i = Fam.Hom.index x.1 i := fun i =>
        (Fam.Hom.index_comp _ _ i).trans (by rw [hs]; rfl)
      refine hom_ext_slots (funext fun i => (hl₁ i).trans
        ((congrFun (hidx x) i).symm.trans (hs₁ i).symm)) fun i j hF hG => ?_
      change slot (L x ≫ e) hF = _
      rw [slot_comp (L x) e (congrFun (hL x) i) ((hl₁ i).symm.trans hF) hF,
        slot_comp s x.1 (congrFun hs i) ((hs₁ i).symm.trans hG) hG, hLslot x i, hsslot i]
      exact hl i x j _
  choose l hl using key
  exact DiskFunctor.SliceCocone.move_comp_app_of_lifts m A A' D s U hU l hl γ

/-- An isomorphism of cocones on families is one of cocones with actions of paths. -/
def pathCoconeIso {E : Type*} [Category E] {G G' : V.diskFunctor.PathCocone X E}
    (e : G.cocone ≅ G'.cocone) : G ≅ G' where
  hom := ⟨e.hom, fun _ _ _ γ => V.move_comp_app e.hom G.action G'.action γ⟩
  inv := ⟨e.inv, fun _ _ _ γ => V.move_comp_app e.inv G'.action G.action γ⟩
  hom_inv_id := DiskFunctor.PathCocone.hom_ext fun D f => by
    rw [DiskFunctor.PathCocone.comp_app, ← DiskFunctor.SliceCocone.comp_app, e.hom_inv_id,
      DiskFunctor.SliceCocone.id_app, DiskFunctor.PathCocone.id_app]
  inv_hom_id := DiskFunctor.PathCocone.hom_ext fun D f => by
    rw [DiskFunctor.PathCocone.comp_app, ← DiskFunctor.SliceCocone.comp_app, e.inv_hom_id,
      DiskFunctor.SliceCocone.id_app, DiskFunctor.PathCocone.id_app]

end Surfaces

end FamPseudo

end FactorizationHomology.Bridge

end
