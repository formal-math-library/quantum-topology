import Canon.CategoryTheory.Bicategory.HomotopyFixedPoint
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CasesM
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Topology.Instances.ZMod
import Canon.Models.PathTwoTracks
import Mathlib.Analysis.Complex.Circle

universe w v u u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.HomotopyFixedPointSanity

variable {C : Type u} [Bicategory.{w, v} C]

/-- The component at `c` of an invertible modification. -/
def appIso {F F' : C ⥤ᵖ C} {σ τ : F ⟶ F'} (η : σ ≅ τ) (c : C) : σ.app c ≅ τ.app c where
  hom := η.hom.as.app c
  inv := η.inv.as.app c
  hom_inv_id := congrArg (fun m => m.as.app c) η.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app c) η.inv_hom_id

/-- The components of a pseudo-natural equivalence are equivalences. -/
theorem app_mem {F F' : C ⥤ᵖ C} {σ : F ⟶ F'} (h : (equivalenceClass (C ⥤ᵖ C)).mem σ) (c : C) :
    (equivalenceClass C).mem (σ.app c) := by
  obtain ⟨τ, ⟨η⟩, ⟨ε⟩⟩ := h
  exact ⟨τ.app c, ⟨appIso η c⟩, ⟨appIso ε c⟩⟩

/-- The identity homomorphism is an auto-equivalence: `Aut(C)` is nonempty. -/
theorem autEquiv_nonempty (C : Type u) [Bicategory.{w, v} C] : Nonempty (AutEquiv C) := by
  have h : (Pseudofunctor.id C).comp (Pseudofunctor.id C) = Pseudofunctor.id C :=
    Category.id_comp (obj := Bicat.{w, v, u}) (X := Bicat.of C) (Y := Bicat.of C)
      (Pseudofunctor.id C)
  have e : Bicategory.Equivalent (C ⥤ᵖ C) (Pseudofunctor.id C)
      ((Pseudofunctor.id C).comp (Pseudofunctor.id C)) := by
    rw [h]; exact ⟨𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  exact ⟨⟨Pseudofunctor.id C, Pseudofunctor.id C, e, e⟩⟩

/-- Every object of `Aut(C)` is an equivalence of bicategories. -/
theorem autEquiv_isEquivalence (F : AutEquiv C) : F.toPseudofunctor.IsEquivalence := F.2

/-- Every 1-cell of `Aut(C)` is a pseudo-natural equivalence, with components equivalences. -/
theorem autEquiv_trans_app_mem {F F' : AutEquiv C} (σ : F ⟶ F') (c : C) :
    (equivalenceClass C).mem ((AutEquiv.trans σ).app c) :=
  app_mem σ.hom.of.2 c

/-- Homotopic paths are 2-isomorphic 1-cells of `Π₂(X)`. -/
theorem nonempty_track_of_homotopic {X : Type u} [TopologicalSpace X]
    {x y : FundamentalTwoGroupoid X} (γ δ : x ⟶ y) (h : γ.as.Homotopic δ.as) :
    Nonempty (γ ⟶ δ) :=
  ⟨h.some.toTrack⟩

/-- A path `P` in the space of paths from `x` to `y`, read as a homotopy rel endpoints. -/
def homotopyOfPath {X : Type u} [TopologicalSpace X] {x y : X} {p q : Path x y} (P : Path p q) :
    p.Homotopy q where
  toFun st := P st.1 st.2
  continuous_toFun := Path.continuous_uncurry_iff.2 P.continuous
  map_zero_left t := by simp only [Path.source]; rfl
  map_one_left t := by simp only [Path.target]; rfl
  prop' t s hs := by
    rcases hs with rfl | rfl
    · exact (P t).source.trans p.source.symm
    · exact (P t).target.trans p.target.symm

/-- Two parallel 1-cells of `Π₂(X)` are 2-isomorphic iff the paths are homotopic rel endpoints. -/
theorem nonempty_track_iff {X : Type u} [TopologicalSpace X]
    {x y : FundamentalTwoGroupoid X} (γ δ : x ⟶ y) :
    Nonempty (γ ⟶ δ) ↔ γ.as.Homotopic δ.as :=
  ⟨fun ⟨m⟩ => ⟨homotopyOfPath (Quotient.out m)⟩, fun h => ⟨h.some.toTrack⟩⟩

instance (a b : PUnit.{u + 1}) : Subsingleton (Path a b) :=
  ⟨fun _ _ => Path.ext (funext fun _ => Subsingleton.elim _ _)⟩

instance {a b : PUnit.{u + 1}} (p q : Path a b) : Subsingleton (Path p q) :=
  ⟨fun _ _ => Path.ext (funext fun _ => Subsingleton.elim _ _)⟩

/-- 2-tracks of the one-point space are unique. -/
theorem track_subsingleton {x y : FundamentalTwoGroupoid PUnit.{u + 1}} (γ δ : x ⟶ y) :
    Subsingleton (γ ⟶ δ) :=
  inferInstanceAs (Subsingleton (Quot _))

/-- The fundamental 2-groupoid of a point satisfies the coherence laws (degenerate case). -/
instance coherent_punit : FundamentalTwoGroupoid.Coherent PUnit.{u + 1} where
  id_whiskerLeft := by intros; exact (track_subsingleton _ _).elim _ _
  comp_whiskerLeft := by intros; exact (track_subsingleton _ _).elim _ _
  whiskerRight_id := by intros; exact (track_subsingleton _ _).elim _ _
  whiskerRight_comp := by intros; exact (track_subsingleton _ _).elim _ _
  whisker_assoc := by intros; exact (track_subsingleton _ _).elim _ _
  whisker_exchange := by intros; exact (track_subsingleton _ _).elim _ _
  pentagon := by intros; exact (track_subsingleton _ _).elim _ _
  triangle := by intros; exact (track_subsingleton _ _).elim _ _

instance {X : Type u} [TopologicalSpace X] [DiscreteTopology X] (a b : X) :
    Subsingleton (Path a b) :=
  ⟨fun p q => Path.ext (funext fun t => by
    rw [PreconnectedSpace.constant inferInstance p.continuous (x := t) (y := 0),
      PreconnectedSpace.constant inferInstance q.continuous (x := t) (y := 0), p.source,
      q.source])⟩

instance {X : Type u} [TopologicalSpace X] [DiscreteTopology X] {a b : X} (p q : Path a b) :
    Subsingleton (Path p q) :=
  ⟨fun _ _ => Path.ext (funext fun _ => Subsingleton.elim _ _)⟩

/-- 2-tracks of a discrete space are unique. -/
theorem track_subsingleton_of_discrete {X : Type u} [TopologicalSpace X] [DiscreteTopology X]
    {x y : FundamentalTwoGroupoid X} (γ δ : x ⟶ y) : Subsingleton (γ ⟶ δ) :=
  inferInstanceAs (Subsingleton (Quot _))

/-- The fundamental 2-groupoid of a discrete space (e.g. a finite group) satisfies the coherence
laws, so `Π₂(G)` is a bicategory for every discrete group `G`. -/
instance coherent_of_discrete {X : Type u} [TopologicalSpace X] [DiscreteTopology X] :
    FundamentalTwoGroupoid.Coherent X where
  id_whiskerLeft := by intros; exact (track_subsingleton_of_discrete _ _).elim _ _
  comp_whiskerLeft := by intros; exact (track_subsingleton_of_discrete _ _).elim _ _
  whiskerRight_id := by intros; exact (track_subsingleton_of_discrete _ _).elim _ _
  whiskerRight_comp := by intros; exact (track_subsingleton_of_discrete _ _).elim _ _
  whisker_assoc := by intros; exact (track_subsingleton_of_discrete _ _).elim _ _
  whisker_exchange := by intros; exact (track_subsingleton_of_discrete _ _).elim _ _
  pentagon := by intros; exact (track_subsingleton_of_discrete _ _).elim _ _
  triangle := by intros; exact (track_subsingleton_of_discrete _ _).elim _ _

variable {G : Type u₁} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [FundamentalTwoGroupoid.Coherent G] (ρ : GroupAction C G)

/-- Left action: `χ_{g,h}` has components equivalences `F_g(F_h c) ⟶ F_{gh}(c)`. -/
theorem tensorator_app_mem (g h : G) (c : C) :
    (equivalenceClass C).mem ((ρ.tensorator g h).app c :
      (actObj ρ.toPseudofunctor g).obj ((actObj ρ.toPseudofunctor h).obj c) ⟶
        (actObj ρ.toPseudofunctor (g * h)).obj c) :=
  app_mem (ρ.tensorator_mem g h) c

/-- `ι` has components equivalences `c ⟶ F_e(c)`. -/
theorem unitor_app_mem (c : C) :
    (equivalenceClass C).mem (ρ.unitor.app c : c ⟶ (actObj ρ.toPseudofunctor 1).obj c) :=
  app_mem ρ.unitor_mem c

/-- HTA1 (`associativity_assoc`): for every action, the two pastings of `ω`'s from `((gh)k)l` to
`g(h(kl))` agree at each object. -/
theorem associativity_assoc_eq (g h k l : G) (c : C) :
    (ρ.tensorator g h).app _ ◁ (ρ.tensorator (g * h) k).app _ ◁ (ρ.tensorator (g * h * k) l).app c ◁
        (eqToHomTransIso
          (congrArg (fun x => (actObj ρ.toPseudofunctor x).obj c) (mul_assoc (g * h) k l))
          (congrArg (fun x => (actObj ρ.toPseudofunctor x).obj c) (mul_assoc g h (k * l)))).hom ≫
      _ ◁ _ ◁ (α_ _ _ _).inv ≫ _ ◁ (α_ _ _ _).inv ≫
      _ ◁ (ρ.associativity (g * h) k l c).hom ▷ _ ≫ _ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
      ((ρ.tensorator g h).naturality ((ρ.tensorator k l).app c)).inv ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ (ρ.associativity g h (k * l) c).hom =
    (ρ.tensorator g h).app _ ◁ (ρ.tensorator (g * h) k).app _ ◁ (ρ.tensorator (g * h * k) l).app c ◁
        (eqToHomTransIso
          (congrArg (fun x => (actObj ρ.toPseudofunctor (x * l)).obj c) (mul_assoc g h k))
          (congrArg (fun x => (actObj ρ.toPseudofunctor x).obj c)
            (by simp only [mul_assoc]))).hom ≫
      _ ◁ _ ◁ (α_ _ _ _).inv ≫
      _ ◁ _ ◁ (eqToHomConjIso (fun x => (ρ.tensorator x l).app c) (mul_assoc g h k)).hom ▷ _ ≫
      _ ◁ _ ◁ (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
      (ρ.associativity g h k ((actObj ρ.toPseudofunctor l).obj c)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ _ ◁ _ ◁ (eqToHomTransIso
          (congrArg (fun x => (actObj ρ.toPseudofunctor x).obj c) (mul_assoc g (h * k) l))
          (congrArg (fun x => (actObj ρ.toPseudofunctor (g * x)).obj c) (mul_assoc h k l))).hom ≫
      _ ◁ _ ◁ (α_ _ _ _).inv ≫ _ ◁ (α_ _ _ _).inv ≫
      _ ◁ (ρ.associativity g (h * k) l c).hom ▷ _ ≫ _ ◁ (α_ _ _ _).hom ≫
      _ ◁ _ ◁ (eqToHomConjIso (fun x => (ρ.tensorator g x).app c) (mul_assoc h k l)).hom ≫
      _ ◁ _ ◁ (mapEqToHomIso (actObj ρ.toPseudofunctor g)
        (congrArg (fun x => (actObj ρ.toPseudofunctor x).obj c) (mul_assoc h k l))).inv ▷ _ ≫
      _ ◁ (α_ _ _ _).inv ≫ _ ◁ ((actObj ρ.toPseudofunctor g).mapComp _ _).inv ▷ _ ≫
      (α_ _ _ _).inv ≫ ((actObj ρ.toPseudofunctor g).mapComp _ _).inv ▷ _ ≫
      (actObj ρ.toPseudofunctor g).map₂ (ρ.associativity h k l c).hom ▷ _ ≫
      ((actObj ρ.toPseudofunctor g).mapComp _ _).hom ▷ _ ≫ (α_ _ _ _).hom :=
  ρ.associativity_assoc g h k l c

/-- Each `F_g(c)` is equivalent to the object `c` of a homotopy fixed point, via `Θ_g`. -/
theorem hfp_equivalent (x : ρ.HomotopyFixedPoint) (g : G) :
    Bicategory.Equivalent C x.obj ((actObj ρ.toPseudofunctor g).obj x.obj) :=
  ⟨x.θ g, x.θ_mem g⟩

/-- The value of `Θ_γ` at a constant path `γ = 1_g`: the unitors, corrected by `φ_g = mapId`. -/
theorem θPath_refl_eq (x : ρ.HomotopyFixedPoint) (g : G) :
    (x.θPath (Path.refl g)).hom = (λ_ (x.θ g)).hom ≫ (ρ_ (x.θ g)).inv ≫
      x.θ g ◁ AutEquiv.app (ρ.toPseudofunctor.mapId ⟨g⟩).inv x.obj := by
  have e : AutEquiv.app (ρ.toPseudofunctor.mapId ⟨g⟩).hom x.obj ≫
      AutEquiv.app (ρ.toPseudofunctor.mapId ⟨g⟩).inv x.obj = 𝟙 _ :=
    congrArg (fun Γ => AutEquiv.app Γ x.obj) (Iso.hom_inv_id _)
  calc (x.θPath (Path.refl g)).hom
      = (x.θPath (Path.refl g)).hom ≫ x.θ g ◁ (AutEquiv.app (ρ.toPseudofunctor.mapId ⟨g⟩).hom
          x.obj ≫ AutEquiv.app (ρ.toPseudofunctor.mapId ⟨g⟩).inv x.obj) := by
        rw [e]; erw [whiskerLeft_id, Category.comp_id]
    _ = ((x.θPath (Path.refl g)).hom ≫
          x.θ g ◁ AutEquiv.app (ρ.toPseudofunctor.mapId ⟨g⟩).hom x.obj) ≫
          x.θ g ◁ AutEquiv.app (ρ.toPseudofunctor.mapId ⟨g⟩).inv x.obj := by
        rw [whiskerLeft_comp, Category.assoc]
    _ = ((λ_ (x.θ g)).hom ≫ (ρ_ (x.θ g)).inv) ≫
          x.θ g ◁ AutEquiv.app (ρ.toPseudofunctor.mapId ⟨g⟩).inv x.obj :=
        congrArg (· ≫ x.θ g ◁ AutEquiv.app (ρ.toPseudofunctor.mapId ⟨g⟩).inv x.obj)
          (x.θPath_refl g)
    _ = _ := Category.assoc _ _ _

/-- There is no 1-morphism of homotopy fixed points `x ⟶ y` when `C` has no 1-cell
`x.obj ⟶ y.obj` (degenerate case; also pins the direction of 1-morphisms). -/
theorem hom_isEmpty {x y : ρ.HomotopyFixedPoint} [IsEmpty (x.obj ⟶ y.obj)] :
    IsEmpty (x ⟶ y) :=
  ⟨fun φ => isEmptyElim φ.f⟩

/-- By the unit condition (3.24), `m_e` is determined by `f`, `M`, `M'` and `ι`. -/
theorem hom_m_one_eq {x y : ρ.HomotopyFixedPoint} (φ : x ⟶ y) :
    (φ.m 1).hom = φ.f ◁ y.θOne.hom ≫ (ρ.unitor.naturality φ.f).hom ≫
      x.θOne.inv ▷ (actObj ρ.toPseudofunctor 1).map φ.f := by
  refine Eq.trans ?_ ((congrArg (· ≫ x.θOne.inv ▷ (actObj ρ.toPseudofunctor 1).map φ.f)
    φ.m_one.symm).trans (Category.assoc _ _ _))
  exact (Category.comp_id _).symm.trans ((congrArg ((φ.m 1).hom ≫ ·)
    (hom_inv_whiskerRight x.θOne _).symm).trans (Category.assoc _ _ _).symm)

/-- By (3.23), `m_{gh}` is determined by `m_g`, `m_h`, `Π`, `Π'` and the naturality of `χ`. -/
theorem hom_m_mul_eq {x y : ρ.HomotopyFixedPoint} (φ : x ⟶ y) (g h : G) :
    (φ.m (g * h)).hom = φ.f ◁ (y.θMul g h).inv ≫
      (α_ _ _ _).inv ≫ (φ.m g).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      x.θ g ◁ ((α_ _ _ _).inv ≫ ((actObj ρ.toPseudofunctor g).mapComp φ.f (y.θ h)).inv ▷ _ ≫
        (actObj ρ.toPseudofunctor g).map₂ (φ.m h).hom ▷ _ ≫
        ((actObj ρ.toPseudofunctor g).mapComp (x.θ h) _).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ ((ρ.tensorator g h).naturality φ.f).hom ≫
        (α_ _ _ _).inv) ≫
      (α_ _ _ _).inv ≫ (x.θMul g h).hom ▷ (actObj ρ.toPseudofunctor (g * h)).map φ.f :=
  (cancel_epi (φ.f ◁ (y.θMul g h).hom)).1 (by rw [φ.m_mul, whiskerLeft_hom_inv_assoc])

open GroupAction.HomotopyFixedPoint in
/-- A 2-morphism of homotopy fixed points is invertible iff its underlying 2-cell of `C` is: the
perturbation condition (3.26) transfers to `α⁻¹`. -/
theorem hom₂_isIso_iff {x y : ρ.HomotopyFixedPoint} {φ ψ : x ⟶ y} (a : φ ⟶ ψ) :
    IsIso a ↔ IsIso a.α := by
  refine ⟨fun _ => ⟨(inv a).α, congrArg Hom₂.α (IsIso.hom_inv_id a),
    congrArg Hom₂.α (IsIso.inv_hom_id a)⟩, fun _ => ?_⟩
  refine ⟨⟨⟨inv a.α, fun g => ?_⟩, Hom₂.ext (IsIso.hom_inv_id a.α),
    Hom₂.ext (IsIso.inv_hom_id a.α)⟩⟩
  rw [← cancel_epi (a.α ▷ y.θ g), ← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight,
    Category.id_comp, reassoc_of% (a.comm g), ← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp,
    IsIso.hom_inv_id, PrelaxFunctor.map₂_id, whiskerLeft_id, Category.comp_id]

/-- The perturbation condition (3.26) at every `g`, in conjugated form. -/
theorem hom₂_comm_conj {x y : ρ.HomotopyFixedPoint} {φ ψ : x ⟶ y} (a : φ ⟶ ψ) (g : G) :
    (φ.m g).hom ≫ x.θ g ◁ (actObj ρ.toPseudofunctor g).map₂ a.α ≫ (ψ.m g).inv = a.α ▷ y.θ g := by
  rw [← Category.assoc, ← a.comm g, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- There is no 2-morphism `φ ⟶ ψ` when `C` has no 2-cell `φ.f ⟶ ψ.f` (degenerate case). -/
theorem hom₂_isEmpty {x y : ρ.HomotopyFixedPoint} {φ ψ : x ⟶ y} [IsEmpty (φ.f ⟶ ψ.f)] :
    IsEmpty (φ ⟶ ψ) :=
  ⟨fun a => isEmptyElim a.α⟩

/-- The identity 2-morphism of `C^G` has underlying 2-cell the identity of `C`. -/
theorem hom₂_id_α {x y : ρ.HomotopyFixedPoint} (φ : x ⟶ y) : (𝟙 φ : φ ⟶ φ).α = 𝟙 φ.f :=
  rfl

/-- Vertical composition of 2-morphisms of `C^G` is vertical composition in `C`. -/
theorem hom₂_comp_α {x y : ρ.HomotopyFixedPoint} {φ ψ ξ : x ⟶ y} (a : φ ⟶ ψ) (b : ψ ⟶ ξ) :
    (a ≫ b).α = a.α ≫ b.α :=
  rfl

/-- Every homotopy fixed point has an endo-1-morphism: the identity `(𝟙 c, m)` satisfies the
conditions (3.23)–(3.25) for every action. -/
theorem hom_nonempty_self (x : ρ.HomotopyFixedPoint) : Nonempty (x ⟶ x) :=
  ⟨GroupAction.HomotopyFixedPoint.Hom.id x⟩

/-- The identity 1-morphism of `C^G` has underlying 1-cell the identity of `C`, and its `m_g` is
the unitor composite followed by `F_g.mapId⁻¹`. -/
theorem hom_id_f (x : ρ.HomotopyFixedPoint) (g : G) :
    (GroupAction.HomotopyFixedPoint.Hom.id x).f = 𝟙 x.obj ∧
      ((GroupAction.HomotopyFixedPoint.Hom.id x).m g).hom = (λ_ (x.θ g)).hom ≫
        (ρ_ (x.θ g)).inv ≫ x.θ g ◁ ((actObj ρ.toPseudofunctor g).mapId x.obj).inv :=
  ⟨rfl, rfl⟩

/-- The composite of 1-morphisms `(f, m) : x ⟶ y` and `(f', m') : y ⟶ z` of `C^G` has underlying
1-cell `f ≫ f'`; in particular every such composable pair has a 1-morphism `x ⟶ z` over `f ≫ f'`. -/
theorem hom_comp_f {x y z : ρ.HomotopyFixedPoint} (φ : x ⟶ y) (ψ : y ⟶ z) :
    (GroupAction.HomotopyFixedPoint.Hom.comp φ ψ).f = φ.f ≫ ψ.f ∧
      ∃ χ : x ⟶ z, χ.f = φ.f ≫ ψ.f :=
  ⟨rfl, GroupAction.HomotopyFixedPoint.Hom.comp φ ψ, rfl⟩

open GroupAction.HomotopyFixedPoint in
/-- The composite's `m''` is unital on the left: the left unitor `λ_f : 𝟙 ≫ f ⟶ f` of `C`
satisfies the perturbation condition (3.26) from `Hom.comp (Hom.id x) φ` to `φ`. -/
theorem hom_comp_id_left {x y : ρ.HomotopyFixedPoint} (φ : x ⟶ y) :
    ∃ a : Hom₂ (Hom.comp (Hom.id x) φ) φ, a.α = (λ_ φ.f).hom := by
  refine ⟨⟨(λ_ φ.f).hom, fun g => ?_⟩, rfl⟩
  simp only [Hom.comp, Hom.compM, Hom.id, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Pseudofunctor.map₂_left_unitor]
  simp only [whiskerLeft_comp, comp_whiskerRight, whisker_assoc, Category.assoc,
    whiskerLeft_inv_hom_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_whiskerRight_assoc]
  bicategory

open GroupAction.HomotopyFixedPoint in
/-- The composite's `m''` is unital on the right: the right unitor `ρ_f : f ≫ 𝟙 ⟶ f` of `C`
satisfies the perturbation condition (3.26) from `Hom.comp φ (Hom.id y)` to `φ`. -/
theorem hom_comp_id_right {x y : ρ.HomotopyFixedPoint} (φ : x ⟶ y) :
    ∃ a : Hom₂ (Hom.comp φ (Hom.id y)) φ, a.α = (ρ_ φ.f).hom :=
  ⟨⟨(ρ_ φ.f).hom, Aux.rightUnitor_comm φ⟩, rfl⟩

/-- A bicategory with no objects has no homotopy fixed points (degenerate case). -/
theorem homotopyFixedPoint_isEmpty [IsEmpty C] : IsEmpty ρ.HomotopyFixedPoint :=
  ⟨fun x => isEmptyElim x.obj⟩

/-- By the left unit condition, `M ▷ -` is determined by `Π_{e,g}`, `ι` and `γ_g`. -/
theorem θOne_whiskerRight_eq (x : ρ.HomotopyFixedPoint) (g : G) :
    (α_ _ _ _).hom ≫ x.θOne.hom ▷ _ =
      ((x.θMul 1 g).hom ▷ eqToHom (by rw [one_mul]) ≫
        (eqToHomTransportIso x.θ (one_mul g)).hom) ≫
      (whiskerLeftIso (ρ.unitor.app x.obj) (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (ρ.unitor.naturality (x.θ g)).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (x.θ g) (ρ.leftUnitality g x.obj) ≪≫ ρ_ _).inv := by
  refine (Iso.eq_comp_inv _).2 ?_
  exact (Category.assoc _ _ _).trans (x.θMul_one_left g).symm

/-- The terminal bicategory, with one object, one 1-cell and one 2-cell. -/
def Pt : Type := PUnit

/-- The unique 1-cell of `Pt`. -/
def PtHom : Type := PUnit

instance : Category.{0} PtHom where
  Hom _ _ := PUnit
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

instance : Bicategory.{0, 0} Pt where
  Hom _ _ := PtHom
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  homCategory _ _ := inferInstanceAs (Category PtHom)
  whiskerLeft _ _ _ _ := ⟨⟩
  whiskerRight _ _ := ⟨⟩
  associator _ _ _ := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
  leftUnitor _ := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
  rightUnitor _ := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft _ := rfl
  comp_whiskerLeft _ _ _ _ _ := rfl
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id _ := rfl
  whiskerRight_comp _ _ _ := rfl
  whisker_assoc _ _ _ _ _ := rfl
  whisker_exchange _ _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- Any two parallel 1-cells of `Pt` are isomorphic. -/
def ptIso {a b : Pt} (f g : a ⟶ b) : f ≅ g := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩

/-- The unique strong transformation between pseudofunctors `Pt ⥤ᵖ Pt`. -/
def ptTrans (F G : Pt ⥤ᵖ Pt) : F ⟶ G where
  app _ := ⟨⟩
  naturality _ := ptIso _ _
  naturality_naturality _ := rfl
  naturality_id _ := rfl
  naturality_comp _ _ := rfl

/-- Any two strong transformations `Pt ⥤ᵖ Pt` are isomorphic. -/
def ptTransIso {F G : Pt ⥤ᵖ Pt} (σ τ : F ⟶ G) : σ ≅ τ where
  hom := ⟨⟨fun _ => ⟨⟩, fun _ => rfl⟩⟩
  inv := ⟨⟨fun _ => ⟨⟩, fun _ => rfl⟩⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Every strong transformation `Pt ⥤ᵖ Pt` is an equivalence. -/
theorem ptTrans_mem {F G : Pt ⥤ᵖ Pt} (σ : F ⟶ G) : (equivalenceClass (Pt ⥤ᵖ Pt)).mem σ :=
  ⟨ptTrans G F, ⟨ptTransIso _ _⟩, ⟨ptTransIso _ _⟩⟩

/-- The constant pseudofunctor `Π₂(PUnit) ⥤ᵖ Aut(Pt)` at an auto-equivalence. -/
def ptConst (E : AutEquiv Pt) : FundamentalTwoGroupoid PUnit.{1} ⥤ᵖ AutEquiv Pt where
  obj _ := E
  map _ := 𝟙 E
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ _).symm
  map₂_id := by intros; rfl
  map₂_comp := by intros; rfl
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The trivial action of the trivial group on the terminal bicategory. -/
noncomputable def ptAction : GroupAction Pt PUnit.{1} where
  toPseudofunctor := ptConst (autEquiv_nonempty Pt).some
  tensorator _ _ := ptTrans _ _
  tensorator_mem _ _ := ptTrans_mem _
  unitor := ptTrans _ _
  unitor_mem := ptTrans_mem _
  tensoratorPath _ _ := ptTransIso _ _
  associativity _ _ _ _ := ptIso _ _
  leftUnitality _ _ := ptIso _ _
  rightUnitality _ _ := ptIso _ _
  tensoratorPath_track_left := by intros; rfl
  tensoratorPath_track_right := by intros; rfl
  associativity_naturality := by intros; rfl
  leftUnitality_naturality := by intros; rfl
  rightUnitality_naturality := by intros; rfl
  tensoratorPath_trans := by intros; rfl
  tensoratorPath_refl := by intros; rfl
  associativity_path := by intros; rfl
  leftUnitality_path := by intros; rfl
  rightUnitality_path := by intros; rfl
  associativity_assoc := by intros; rfl
  associativity_unit := by intros; rfl

/-- Non-vacuity of `GroupAction`: the trivial group acts trivially on the terminal bicategory
(one object, one 1-cell, one 2-cell), with every law holding. -/
theorem groupAction_nonempty_pt : Nonempty (GroupAction Pt PUnit.{1}) :=
  ⟨ptAction⟩

/-- The homotopy fixed point of the trivial action on `Pt`. -/
noncomputable def ptHfp : ptAction.HomotopyFixedPoint where
  obj := ⟨⟩
  θ _ := ⟨⟩
  θ_mem _ := ⟨⟨⟩, ⟨ptIso _ _⟩, ⟨ptIso _ _⟩⟩
  θPath _ := ptIso _ _
  θPath_track := by intros; rfl
  θPath_refl := by intros; rfl
  θPath_trans := by intros; rfl
  θMul _ _ := ptIso _ _
  θOne := ptIso _ _
  θMul_path := by intros; rfl
  θMul_assoc := by intros; rfl
  θMul_one_left := by intros; rfl
  θMul_one_right := by intros; rfl

/-- The trivial action on the terminal bicategory has a homotopy fixed point: the laws (3.16)–(3.18)
and the unit conditions are jointly satisfiable. -/
theorem homotopyFixedPoint_nonempty_pt : Nonempty ptAction.HomotopyFixedPoint :=
  ⟨ptHfp⟩

/-- The homotopy fixed point of the trivial action on `Pt` has an endo-1-morphism: the conditions
(3.23)–(3.25) are jointly satisfiable. -/
theorem hom_nonempty_pt : Nonempty (ptHfp ⟶ ptHfp) :=
  ⟨{ f := ⟨⟩, m := fun _ => ptIso _ _, m_path := by intros; rfl, m_one := rfl,
     m_mul := by intros; rfl }⟩

/-- The endo-1-morphism of the homotopy fixed point of the trivial action on `Pt`, as a term of
`Hom` (degenerate case: one object, one 1-cell, one 2-cell). -/
noncomputable def homPt : GroupAction.HomotopyFixedPoint.Hom ptHfp ptHfp :=
  { f := ⟨⟩, m := fun _ => ptIso _ _, m_path := by intros; rfl, m_one := rfl,
    m_mul := by intros; rfl }

section TrivialAction

set_option backward.defeqAttrib.useBackward true

/-- The identity homomorphism is an equivalence of bicategories. -/
theorem pseudofunctor_id_isEquivalence (C : Type u) [Bicategory.{w, v} C] :
    (Pseudofunctor.id C).IsEquivalence := by
  have h : (Pseudofunctor.id C).comp (Pseudofunctor.id C) = Pseudofunctor.id C :=
    Category.id_comp (obj := Bicat.{w, v, u}) (X := Bicat.of C) (Y := Bicat.of C)
      (Pseudofunctor.id C)
  have e : Bicategory.Equivalent (C ⥤ᵖ C) (Pseudofunctor.id C)
      ((Pseudofunctor.id C).comp (Pseudofunctor.id C)) := by
    rw [h]; exact ⟨𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  exact ⟨Pseudofunctor.id C, e, e⟩

/-- The identity homomorphism as an object of `Aut(C)`. -/
abbrev autEquivId (C : Type u) [Bicategory.{w, v} C] : AutEquiv C :=
  ⟨Pseudofunctor.id C, pseudofunctor_id_isEquivalence C⟩

/-- The constant pseudofunctor `Π₂(PUnit) ⥤ᵖ Aut(C)` at the identity. -/
abbrev trivConst (C : Type u) [Bicategory.{w, v} C] :
    FundamentalTwoGroupoid PUnit.{1} ⥤ᵖ AutEquiv C where
  obj _ := autEquivId C
  map _ := 𝟙 _
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ _).symm
  map₂_id := by intros; rfl
  map₂_comp := by intros; simp only [InducedBicategory.bicategory_Hom, Category.comp_id]
  map₂_whisker_left := by
    intros
    simp only [InducedBicategory.bicategory_Hom, Iso.symm_hom, unitors_inv_equal, id_whiskerLeft,
      unitors_equal, Category.id_comp, Iso.hom_inv_id, Iso.symm_inv, Iso.inv_hom_id]
  map₂_whisker_right := by
    intros
    simp only [InducedBicategory.bicategory_Hom, Iso.symm_hom, unitors_inv_equal, whiskerRight_id,
      Category.id_comp, Iso.hom_inv_id, Iso.symm_inv, unitors_equal, Iso.inv_hom_id]
  map₂_associator := by
    intros
    simp only [InducedBicategory.bicategory_Hom, Iso.symm_hom, unitors_inv_equal, whiskerRight_id,
      Iso.hom_inv_id_assoc, Iso.symm_inv, unitors_equal, whiskerLeft_rightUnitor, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  map₂_left_unitor := by
    intros
    simp only [InducedBicategory.bicategory_Hom, Iso.symm_hom, unitors_inv_equal, Iso.refl_hom,
      whiskerRight_id, Category.id_comp, Iso.hom_inv_id, unitors_equal, Iso.inv_hom_id]
  map₂_right_unitor := by
    intros
    simp only [InducedBicategory.bicategory_Hom, Iso.symm_hom, unitors_inv_equal, Iso.refl_hom,
      id_whiskerLeft, unitors_equal, Category.id_comp, Iso.hom_inv_id, Iso.inv_hom_id]

/-- `id ∘ id ⟶ id` with identity components. -/
@[simps, reducible]
def idCompTrans : (Pseudofunctor.id C).comp (Pseudofunctor.id C) ⟶ Pseudofunctor.id C where
  app c := 𝟙 c
  naturality f := ρ_ f ≪≫ (λ_ f).symm
  naturality_naturality {a b} f g η := by
    change η ▷ 𝟙 b ≫ (ρ_ g).hom ≫ (λ_ g).inv = ((ρ_ f).hom ≫ (λ_ f).inv) ≫ 𝟙 a ◁ η
    bicategory
  naturality_id a := by
    change ((ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv) ≫ 𝟙 a ◁ 𝟙 (𝟙 a) =
      (𝟙 (𝟙 a) ≫ 𝟙 (𝟙 a)) ▷ 𝟙 a ≫ (λ_ _).hom ≫ (ρ_ _).inv
    bicategory
  naturality_comp {a b c} f g := by
    change ((ρ_ (f ≫ g)).hom ≫ (λ_ (f ≫ g)).inv) ≫ 𝟙 a ◁ 𝟙 (f ≫ g) =
      (𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g)) ▷ 𝟙 c ≫ (α_ f g (𝟙 c)).hom ≫
        f ◁ ((ρ_ g).hom ≫ (λ_ g).inv) ≫ (α_ f (𝟙 b) g).inv ≫
          ((ρ_ f).hom ≫ (λ_ f).inv) ▷ g ≫ (α_ (𝟙 a) f g).hom
    bicategory

/-- `id ⟶ id ∘ id` with identity components. -/
@[simps, reducible]
def idCompTransInv : Pseudofunctor.id C ⟶ (Pseudofunctor.id C).comp (Pseudofunctor.id C) where
  app c := 𝟙 c
  naturality f := ρ_ f ≪≫ (λ_ f).symm
  naturality_naturality {a b} f g η := by
    change η ▷ 𝟙 b ≫ (ρ_ g).hom ≫ (λ_ g).inv = ((ρ_ f).hom ≫ (λ_ f).inv) ≫ 𝟙 a ◁ η
    bicategory
  naturality_id a := by
    change ((ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv) ≫ 𝟙 a ◁ (𝟙 (𝟙 a) ≫ 𝟙 (𝟙 a)) =
      𝟙 (𝟙 a) ▷ 𝟙 a ≫ (λ_ _).hom ≫ (ρ_ _).inv
    bicategory
  naturality_comp {a b c} f g := by
    change ((ρ_ (f ≫ g)).hom ≫ (λ_ (f ≫ g)).inv) ≫ 𝟙 a ◁ (𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g)) =
      𝟙 (f ≫ g) ▷ 𝟙 c ≫ (α_ f g (𝟙 c)).hom ≫
        f ◁ ((ρ_ g).hom ≫ (λ_ g).inv) ≫ (α_ f (𝟙 b) g).inv ≫
          ((ρ_ f).hom ≫ (λ_ f).inv) ▷ g ≫ (α_ (𝟙 a) f g).hom
    bicategory

/-- The identity homomorphism is the identity on objects. -/
lemma pseudofunctorId_obj (a : C) : (Pseudofunctor.id C).obj a = a := rfl

/-- The identity homomorphism is the identity on 1-cells. -/
lemma pseudofunctorId_map {a b : C} (f : a ⟶ b) : (Pseudofunctor.id C).map f = f := rfl

/-- The identity homomorphism composed with itself is the identity on objects. -/
lemma pseudofunctorIdComp_obj (a : C) :
    ((Pseudofunctor.id C).comp (Pseudofunctor.id C)).obj a = a := rfl

/-- The identity homomorphism composed with itself is the identity on 1-cells. -/
lemma pseudofunctorIdComp_map {a b : C} (f : a ⟶ b) :
    ((Pseudofunctor.id C).comp (Pseudofunctor.id C)).map f = f := rfl

/-- The identity prelax functor is the identity on 2-cells. -/
lemma prelaxFunctorId_map₂ {a b : C} {f g : a ⟶ b} (η : f ⟶ g) :
    (PrelaxFunctor.id C).map₂ η = η := rfl

/-- The identity prelax functor structure is the identity on 2-cells. -/
lemma prelaxFunctorStructId_map₂ {a b : C} {f g : a ⟶ b} (η : f ⟶ g) :
    (PrelaxFunctorStruct.id C).map₂ η = η := rfl

/-- The naturality cell of the identity transformation of the identity homomorphism. -/
lemma strongTransId_naturality_hom {a b : C} (f : a ⟶ b) :
    ((𝟙 (Pseudofunctor.id C) : Pseudofunctor.id C ⟶ Pseudofunctor.id C).naturality f).hom =
      (ρ_ f).hom ≫ (λ_ f).inv := rfl

/-- The inverse naturality cell of the identity transformation of the identity
homomorphism. -/
lemma strongTransId_naturality_inv {a b : C} (f : a ⟶ b) :
    ((𝟙 (Pseudofunctor.id C) : Pseudofunctor.id C ⟶ Pseudofunctor.id C).naturality f).inv =
      (λ_ f).hom ≫ (ρ_ f).inv := rfl

@[simp] lemma autEquiv_trans_id (F : AutEquiv C) : AutEquiv.trans (𝟙 F) = 𝟙 F.toPseudofunctor :=
  rfl

@[simp] lemma autEquiv_app_id {F F' : AutEquiv C} (σ : F ⟶ F') (c : C) :
    AutEquiv.app (𝟙 σ) c = 𝟙 _ := rfl

@[simp] lemma autEquiv_app_leftUnitor_inv {F F' : AutEquiv C} (σ : F ⟶ F') (c : C) :
    AutEquiv.app (λ_ σ).inv c = (λ_ ((AutEquiv.trans σ).app c)).inv := rfl

@[simp] lemma autEquiv_app_leftUnitor_hom {F F' : AutEquiv C} (σ : F ⟶ F') (c : C) :
    AutEquiv.app (λ_ σ).hom c = (λ_ ((AutEquiv.trans σ).app c)).hom := rfl

/-- The transport cell along `rfl`. -/
lemma eqToHomConjIso_rfl {K : Type*} {X Y : K → C} (φ : ∀ k, X k ⟶ Y k) (a : K) :
    eqToHomConjIso φ (rfl : a = a) = ρ_ (φ a) ≪≫ (λ_ (φ a)).symm := rfl

/-- `mapEqToHomIso` along `rfl` is `mapId`. -/
lemma mapEqToHomIso_rfl {D : Type*} [Bicategory D] (F : C ⥤ᵖ D) (X : C) :
    mapEqToHomIso F (rfl : X = X) = F.mapId X := rfl

lemma actPathCongrIso_constId (ha : (PUnit.unit : PUnit.{1}) = PUnit.unit)
    (hb : (PUnit.unit : PUnit.{1}) = PUnit.unit) (γ γ' : Path PUnit.unit PUnit.unit)
    (h : ∀ t, γ t = γ' t) (c : C) :
    actPathCongrIso (trivConst C) ha hb γ γ' h c =
      ρ_ (𝟙 c) ≪≫ (λ_ (𝟙 c)).symm := by
  obtain rfl : γ = γ' := Path.ext (funext h)
  rfl

/-- Split `PUnit` variables and reduce the transport cells to unitors. -/
local macro "triv_unit" : tactic => `(tactic| (
  cases_type* PUnit
  dsimp only [PUnit.mul_eq, PUnit.one_eq]
  simp only [eqToHomConjIso_rfl, mapEqToHomIso_rfl, actPathCongrIso_constId,
    eqToHomTransIso_refl_refl, eqToHom_refl]))

/-- Unfold the trivial action to structural 2-cells of `C`. -/
local macro "triv_simp" : tactic => `(tactic| dsimp only [Pseudofunctor.comp_toPrelaxFunctor,
      Pseudofunctor.id_toPrelaxFunctor, PrelaxFunctor.comp_toPrelaxFunctorStruct,
      PrelaxFunctor.id_toPrelaxFunctorStruct, PrelaxFunctorStruct.comp_toPrefunctor,
      PrelaxFunctorStruct.id_toPrefunctor, PrelaxFunctorStruct.id_map₂,
      PrelaxFunctorStruct.comp_map₂, Prefunctor.comp_map, Prefunctor.id_map, Prefunctor.comp_obj,
      Prefunctor.id_obj, Pseudofunctor.comp_mapId, Pseudofunctor.comp_mapComp,
      Pseudofunctor.id_mapId, Pseudofunctor.id_mapComp, idCompTrans_app, idCompTransInv_app,
      idCompTrans_naturality, idCompTransInv_naturality, actObj, actPath,
      AutEquiv.toPseudofunctor, AutEquiv.trans, AutEquiv.app, Pseudofunctor.StrongTrans.hcomp,
      Pseudofunctor.StrongTrans.categoryStruct_id_app,
      Pseudofunctor.StrongTrans.comp_app,
      Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom,
      Pseudofunctor.StrongTrans.categoryStruct_id_naturality_inv,
      Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
      Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_inv,
      Pseudofunctor.StrongTrans.isoMk_hom_as_app, autEquiv_trans_id, autEquiv_app_id,
      autEquiv_app_leftUnitor_inv, autEquiv_app_leftUnitor_hom, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, PrelaxFunctor.map₂Iso_hom,
      PrelaxFunctor.map₂Iso_inv, eqToHom_refl, Pseudofunctor.StrongTrans.toOplax_app,
      Pseudofunctor.StrongTrans.toOplax_naturality, Pseudofunctor.StrongTrans.id.toOplax])

/-- Read the identity homomorphism as the identity, and composites and inverses of
isomorphisms as composites and inverses of their components. -/
local macro "triv_unfold" : tactic => `(tactic| (
  try dsimp only [pseudofunctorId_obj, pseudofunctorId_map, pseudofunctorIdComp_obj,
    pseudofunctorIdComp_map, prelaxFunctorId_map₂, prelaxFunctorStructId_map₂,
    strongTransId_naturality_hom,
    strongTransId_naturality_inv]
  try delta Iso.trans Iso.symm Iso.refl PrelaxFunctor.map₂Iso whiskerLeftIso whiskerRightIso
  try delta Functor.mapIso PrelaxFunctor.mapFunctor Pseudofunctor.StrongTrans.isoMk
  try dsimp only [pseudofunctorId_obj, pseudofunctorId_map, pseudofunctorIdComp_obj,
    pseudofunctorIdComp_map, prelaxFunctorId_map₂, prelaxFunctorStructId_map₂,
    strongTransId_naturality_hom,
    strongTransId_naturality_inv]))

/-- Unfold the identity homomorphism itself, then the cells as in `triv_unfold`. -/
local macro "triv_delta" : tactic => `(tactic| (
  triv_unfold
  try delta Pseudofunctor.id PrelaxFunctor.id PrelaxFunctorStruct.id Prefunctor.id
  try dsimp only
  triv_unfold))

/-- Close a law of the trivial action by the coherence theorem of `C`. -/
local macro "triv_coh" : tactic => `(tactic| (
  triv_unfold
  try triv_simp
  triv_unfold
  try dsimp only [Pseudofunctor.StrongTrans.postWhisker, Pseudofunctor.StrongTrans.preWhisker]
  try triv_simp
  triv_delta
  bicategory))

/-- `idCompTrans` is a pseudo-natural equivalence. -/
theorem idCompTrans_mem : (equivalenceClass (C ⥤ᵖ C)).mem (idCompTrans (C := C)) :=
  ⟨idCompTransInv,
    ⟨Pseudofunctor.StrongTrans.isoMk (fun c => (λ_ (𝟙 c)).symm) (by
      intro a b f
      simp only [Iso.symm_hom, Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
        Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom]
      triv_coh)⟩,
    ⟨Pseudofunctor.StrongTrans.isoMk (fun c => λ_ (𝟙 c)) (by
      intro a b f
      simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
        Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom]
      triv_coh)⟩⟩

/-- The trivial action of the trivial group on an arbitrary bicategory `C`: `F_e = id`,
`χ`, `ι` identities; every law is a coherence identity of `C`. -/
def trivAction (C : Type u) [Bicategory.{w, v} C] : GroupAction C PUnit.{1} := by
  refine
  { toPseudofunctor := trivConst C
    tensorator := fun _ _ => idCompTrans
    tensorator_mem := fun _ _ => idCompTrans_mem
    unitor := 𝟙 _
    unitor_mem := (equivalenceClass _).id_mem _
    tensoratorPath := fun _ _ => Pseudofunctor.StrongTrans.isoMk
      (fun c => whiskerRightIso (λ_ (𝟙 c)) (𝟙 c)) ?nat
    associativity := fun _ _ _ c => λ_ _ ≪≫ λ_ _ ≪≫ (λ_ (𝟙 c)).symm
    leftUnitality := fun _ c => λ_ _ ≪≫ λ_ _
    rightUnitality := fun _ c => λ_ _ ≪≫ λ_ _
    tensoratorPath_track_left := ?tensoratorPath_track_left
    tensoratorPath_track_right := ?tensoratorPath_track_right
    associativity_naturality := ?associativity_naturality
    leftUnitality_naturality := ?leftUnitality_naturality
    rightUnitality_naturality := ?rightUnitality_naturality
    tensoratorPath_trans := ?tensoratorPath_trans
    tensoratorPath_refl := ?tensoratorPath_refl
    associativity_path := ?associativity_path
    leftUnitality_path := ?leftUnitality_path
    rightUnitality_path := ?rightUnitality_path
    associativity_assoc := ?associativity_assoc
    associativity_unit := ?associativity_unit
  }
  case nat =>
    intros
    triv_coh
  case tensoratorPath_track_left =>
    intros
    triv_coh
  case tensoratorPath_track_right =>
    intros
    triv_coh
  case associativity_naturality =>
    intros
    triv_unit
    triv_coh
  case leftUnitality_naturality =>
    intros
    triv_unit
    triv_coh
  case rightUnitality_naturality =>
    intros
    triv_unit
    triv_coh
  case tensoratorPath_trans =>
    intros
    triv_coh
  case tensoratorPath_refl =>
    intros
    triv_coh
  case associativity_path =>
    intros
    triv_unit
    triv_coh
  case leftUnitality_path =>
    intros
    triv_unit
    triv_coh
  case rightUnitality_path =>
    intros
    triv_unit
    triv_coh
  case associativity_assoc =>
    intros
    triv_unit
    erw [eqToHomConjIso_rfl]
    triv_coh
  case associativity_unit =>
    intros
    triv_unit
    triv_coh

/-- Non-vacuity of `GroupAction` on every bicategory: the trivial group acts trivially on an
arbitrary `C`, with the laws (HTA1, HTA2, the path and naturality laws) holding as coherence
identities of `C`. -/
theorem groupAction_nonempty_trivial (C : Type u) [Bicategory.{w, v} C] :
    Nonempty (GroupAction C PUnit.{1}) :=
  ⟨trivAction C⟩

/-- The trivial action: `F_e` is the identity, and `ω_{e,e,e}` at `c` is the canonical unitor
composite `𝟙 ≫ 𝟙 ≫ 𝟙 ≅ 𝟙 ≫ 𝟙` of `C`. -/
theorem trivAction_associativity (C : Type u) [Bicategory.{w, v} C] (c : C) :
    actObj (trivAction C).toPseudofunctor PUnit.unit = Pseudofunctor.id C ∧
      ((trivAction C).associativity PUnit.unit PUnit.unit PUnit.unit c).hom =
        (λ_ _).hom ≫ (λ_ _).hom ≫ (λ_ (𝟙 c)).inv :=
  ⟨rfl, rfl⟩

section TrivialActionG

variable (C G) in
/-- The constant pseudofunctor `Π₂(G) ⥤ᵖ Aut(C)` at the identity. -/
abbrev trivConstG : FundamentalTwoGroupoid G ⥤ᵖ AutEquiv C where
  obj _ := autEquivId C
  map _ := 𝟙 _
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ _).symm
  map₂_id := by intros; rfl
  map₂_comp := by intros; simp only [InducedBicategory.bicategory_Hom, Category.comp_id]
  map₂_whisker_left := by
    intros
    simp only [InducedBicategory.bicategory_Hom, Iso.symm_hom, unitors_inv_equal, id_whiskerLeft,
      unitors_equal, Category.id_comp, Iso.hom_inv_id, Iso.symm_inv, Iso.inv_hom_id]
  map₂_whisker_right := by
    intros
    simp only [InducedBicategory.bicategory_Hom, Iso.symm_hom, unitors_inv_equal, whiskerRight_id,
      Category.id_comp, Iso.hom_inv_id, Iso.symm_inv, unitors_equal, Iso.inv_hom_id]
  map₂_associator := by
    intros
    simp only [InducedBicategory.bicategory_Hom, Iso.symm_hom, unitors_inv_equal, whiskerRight_id,
      Iso.hom_inv_id_assoc, Iso.symm_inv, unitors_equal, whiskerLeft_rightUnitor, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  map₂_left_unitor := by
    intros
    simp only [InducedBicategory.bicategory_Hom, Iso.symm_hom, unitors_inv_equal, Iso.refl_hom,
      whiskerRight_id, Category.id_comp, Iso.hom_inv_id, unitors_equal, Iso.inv_hom_id]
  map₂_right_unitor := by
    intros
    simp only [InducedBicategory.bicategory_Hom, Iso.symm_hom, unitors_inv_equal, Iso.refl_hom,
      id_whiskerLeft, unitors_equal, Category.id_comp, Iso.hom_inv_id, Iso.inv_hom_id]

/-- Transport of `F_x(f)` along `a = b` for the trivial action: the unitors. -/
lemma eqToHomConjIso_trivMap {a b : G} (p : a = b) {c c' : C} (f : c ⟶ c') :
    eqToHomConjIso (fun x => (actObj (trivConstG C G) x).map f) p = ρ_ f ≪≫ (λ_ f).symm := by
  subst p; rfl

/-- Transport of `χ_{x,l}` along `a = b` for the trivial action: the unitors. -/
lemma eqToHomConjIso_trivTensorL {a b : G} (p : a = b) (l : G) (c : C) :
    eqToHomConjIso (Y := fun x => (actObj (trivConstG C G) (x * l)).obj c)
      (fun _x => (idCompTrans (C := C)).app c) p = ρ_ (𝟙 c) ≪≫ (λ_ (𝟙 c)).symm := by
  subst p; rfl

/-- Transport of `χ_{g,x}` along `a = b` for the trivial action: the unitors. -/
lemma eqToHomConjIso_trivTensorR {a b : G} (p : a = b) (g : G) (c : C) :
    eqToHomConjIso (Y := fun x => (actObj (trivConstG C G) (g * x)).obj c)
      (fun _x => (idCompTrans (C := C)).app c) p = ρ_ (𝟙 c) ≪≫ (λ_ (𝟙 c)).symm := by
  subst p; rfl

/-- `F_g` applied to a transport, for the trivial action: `mapId`. -/
lemma mapEqToHomIso_triv (g : G) {a b : G} (p : a = b) (c : C) :
    mapEqToHomIso (actObj (trivConstG C G) g)
      (congrArg (fun x => (actObj (trivConstG C G) x).obj c) p) =
      (Pseudofunctor.id C).mapId c := by
  subst p; rfl

/-- Two transports composed, for the trivial action: the left unitor. -/
lemma eqToHomTransIso_triv {a b d : G} (p : a = b) (q : b = d) (c : C) :
    eqToHomTransIso (congrArg (fun x => (actObj (trivConstG C G) x).obj c) p)
      (congrArg (fun x => (actObj (trivConstG C G) x).obj c) q) = (λ_ (𝟙 c)).symm := by
  subst p q; rfl

/-- Transport of `ρ(γ)` along moving endpoints, for the trivial action: the unitors. -/
lemma actPathCongrIso_triv {a a' b b' : G} (ha : a = a') (hb : b = b') (γ : Path a b)
    (γ' : Path a' b') (h : ∀ t, γ t = γ' t) (c : C) :
    actPathCongrIso (trivConstG C G) ha hb γ γ' h c = ρ_ (𝟙 c) ≪≫ (λ_ (𝟙 c)).symm := by
  subst ha hb
  obtain rfl : γ = γ' := Path.ext (funext h)
  rfl

/-- A composite of two transports between equal objects is the left unitor. -/
lemma eqToHomTransIso_self {x : C} (p q : x = x) : eqToHomTransIso p q = (λ_ (𝟙 x)).symm := rfl

/-- A pseudofunctor applied to a transport between equal objects: `mapId`. -/
lemma mapEqToHomIso_self {D : Type*} [Bicategory D] (F : C ⥤ᵖ D) {x : C} (p : x = x) :
    mapEqToHomIso F p = F.mapId x := rfl

/-- Transport of the constant family `𝟙 c` along `a = b`: the right unitor. -/
lemma eqToHomTransportIso_triv {a b : G} (p : a = b) (c : C) :
    eqToHomTransportIso (Y := fun x => (actObj (trivConstG C G) x).obj c) (fun _ => 𝟙 c) p =
      ρ_ (𝟙 c) := by
  subst p; rfl

/-- Transport of a constant family between equal objects: the right unitor. -/
lemma eqToHomTransportIso_self {K : Type*} {x : C} {a b : K} (p : a = b) :
    eqToHomTransportIso (Y := fun _ => x) (fun _ => 𝟙 x) p = ρ_ (𝟙 x) := by
  subst p; rfl

/-- Unfold the trivial action to structural 2-cells of `C`. -/
local macro "trivG_simp" : tactic => `(tactic| dsimp only [Pseudofunctor.comp_toPrelaxFunctor,
      Pseudofunctor.id_toPrelaxFunctor, PrelaxFunctor.comp_toPrelaxFunctorStruct,
      PrelaxFunctor.id_toPrelaxFunctorStruct, PrelaxFunctorStruct.comp_toPrefunctor,
      PrelaxFunctorStruct.id_toPrefunctor, PrelaxFunctorStruct.id_map₂,
      PrelaxFunctorStruct.comp_map₂, Prefunctor.comp_map, Prefunctor.id_map, Prefunctor.comp_obj,
      Prefunctor.id_obj, Pseudofunctor.comp_mapId, Pseudofunctor.comp_mapComp,
      Pseudofunctor.id_mapId, Pseudofunctor.id_mapComp, idCompTrans_app, idCompTransInv_app,
      idCompTrans_naturality, idCompTransInv_naturality, actObj, actPath,
      AutEquiv.toPseudofunctor, AutEquiv.trans, AutEquiv.app, Pseudofunctor.StrongTrans.hcomp,
      Pseudofunctor.StrongTrans.categoryStruct_id_app,
      Pseudofunctor.StrongTrans.comp_app,
      Pseudofunctor.StrongTrans.categoryStruct_id_naturality_hom,
      Pseudofunctor.StrongTrans.categoryStruct_id_naturality_inv,
      Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
      Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_inv,
      Pseudofunctor.StrongTrans.isoMk_hom_as_app, autEquiv_trans_id, autEquiv_app_id,
      autEquiv_app_leftUnitor_inv, autEquiv_app_leftUnitor_hom, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, PrelaxFunctor.map₂Iso_hom,
      PrelaxFunctor.map₂Iso_inv, eqToHom_refl, Pseudofunctor.StrongTrans.toOplax_app,
      Pseudofunctor.StrongTrans.toOplax_naturality, Pseudofunctor.StrongTrans.id.toOplax])

/-- Replace the transport cells of the trivial action by unitors. -/
local macro "trivG_transport" : tactic => `(tactic| (
  try simp only [eqToHomConjIso_trivMap, eqToHomConjIso_trivTensorL, eqToHomConjIso_trivTensorR,
    mapEqToHomIso_triv, eqToHomTransIso_triv, actPathCongrIso_triv,
    eqToHomTransportIso_triv]))

/-- Close a law of the trivial action by the coherence theorem of `C`. -/
local macro "trivG_coh" : tactic => `(tactic| (
  trivG_transport
  triv_unfold
  try trivG_simp
  triv_unfold
  try dsimp only [Pseudofunctor.StrongTrans.postWhisker, Pseudofunctor.StrongTrans.preWhisker]
  try trivG_simp
  try simp only [eqToHom_refl, eqToHomTransIso_refl_refl, eqToHomTransIso_self, mapEqToHomIso_self,
    eqToHomTransportIso_self, Iso.symm_hom, Iso.symm_inv, Pseudofunctor.id_mapId, Iso.refl_hom,
    Iso.refl_inv]
  triv_delta
  bicategory))

variable (C G) in
/-- The trivial action of a topological group `G` on an arbitrary bicategory `C` (Example 3.16 of
Hesse–Schweigert–Valentino for discrete `G`): `F_g = id`, `χ`, `ι` identities, and every law a
coherence identity of `C`. -/
def trivActionG : GroupAction C G := by
  refine
  { toPseudofunctor := trivConstG C G
    tensorator := fun _ _ => idCompTrans
    tensorator_mem := fun _ _ => idCompTrans_mem
    unitor := 𝟙 _
    unitor_mem := (equivalenceClass _).id_mem _
    tensoratorPath := fun _ _ => Pseudofunctor.StrongTrans.isoMk
      (fun c => whiskerRightIso (λ_ (𝟙 c)) (𝟙 c)) ?nat
    associativity := fun _ _ _ c => λ_ _ ≪≫ λ_ _ ≪≫ (λ_ (𝟙 c)).symm
    leftUnitality := fun _ c => λ_ _ ≪≫ λ_ _
    rightUnitality := fun _ c => λ_ _ ≪≫ λ_ _
    tensoratorPath_track_left := ?tensoratorPath_track_left
    tensoratorPath_track_right := ?tensoratorPath_track_right
    associativity_naturality := ?associativity_naturality
    leftUnitality_naturality := ?leftUnitality_naturality
    rightUnitality_naturality := ?rightUnitality_naturality
    tensoratorPath_trans := ?tensoratorPath_trans
    tensoratorPath_refl := ?tensoratorPath_refl
    associativity_path := ?associativity_path
    leftUnitality_path := ?leftUnitality_path
    rightUnitality_path := ?rightUnitality_path
    associativity_assoc := ?associativity_assoc
    associativity_unit := ?associativity_unit
  }
  case associativity_assoc =>
    intro g h k l c
    erw [mapEqToHomIso_triv g (mul_assoc h k l) c]
    trivG_transport
    triv_unfold
    try trivG_simp
    triv_unfold
    try dsimp only [Pseudofunctor.StrongTrans.postWhisker, Pseudofunctor.StrongTrans.preWhisker]
    try trivG_simp
    try simp only [eqToHom_refl, eqToHomTransIso_refl_refl, eqToHomTransIso_self,
      mapEqToHomIso_self, eqToHomTransportIso_self, Iso.symm_hom, Iso.symm_inv,
      Pseudofunctor.id_mapId, Iso.refl_hom, Iso.refl_inv]
    try erw [mapEqToHomIso_self]
    triv_delta
    bicategory
  case associativity_unit =>
    intro g h c
    erw [mapEqToHomIso_triv g (one_mul h) c]
    trivG_transport
    triv_unfold
    try trivG_simp
    triv_unfold
    try dsimp only [Pseudofunctor.StrongTrans.postWhisker, Pseudofunctor.StrongTrans.preWhisker]
    try trivG_simp
    try simp only [eqToHom_refl, eqToHomTransIso_refl_refl, eqToHomTransIso_self,
      mapEqToHomIso_self, eqToHomTransportIso_self, Iso.symm_hom, Iso.symm_inv,
      Pseudofunctor.id_mapId, Iso.refl_hom, Iso.refl_inv]
    try erw [mapEqToHomIso_self]
    triv_delta
    bicategory
  all_goals intros; trivG_coh

/-- Close a law of a homotopy fixed point of the trivial action by coherence in `C`. -/
local macro "hfpG_coh" : tactic => `(tactic| (
  dsimp only [trivActionG]
  trivG_coh))

variable (G) in
/-- The homotopy fixed point `(c, Θ, Π, M)` of the trivial action at an object `c`: `Θ_g = 𝟙 c`,
`Θ_γ`, `M` identities and `Π_{g,h}` the unitors (the object `c` with the trivial `G`-action, a
pseudofunctor `BG ⥤ᵖ C` under `C^G ≃ Fun(BG, C)`, Example 3.16). -/
def trivHfp (c : C) : (trivActionG C G).HomotopyFixedPoint := by
  refine
  { obj := c
    θ := fun _ => 𝟙 c
    θ_mem := fun _ => (equivalenceClass C).id_mem c
    θPath := fun _ => Iso.refl _
    θPath_track := ?_
    θPath_refl := ?_
    θPath_trans := ?_
    θMul := fun _ _ => λ_ _ ≪≫ λ_ _
    θOne := Iso.refl _
    θMul_path := ?_
    θMul_assoc := ?_
    θMul_one_left := ?_
    θMul_one_right := ?_ }
  all_goals intros; hfpG_coh

/-- As `hfpG_coh`, for morphisms of the trivial homotopy fixed points. -/
local macro "homG_coh" : tactic => `(tactic| (
  dsimp only [trivActionG, trivHfp]
  trivG_coh))

/-- The 1-morphism `(f, m)` of trivial homotopy fixed points given by any 1-cell `f : c ⟶ c'` of
`C`, with `m_g : f ≫ 𝟙 ≅ 𝟙 ≫ f` the unitors. -/
def trivHom {c c' : C} (f : c ⟶ c') : trivHfp G c ⟶ trivHfp G c' := by
  refine
  { f := f
    m := fun _ => ρ_ f ≪≫ (λ_ f).symm
    m_path := ?_
    m_one := ?_
    m_mul := ?_ }
  all_goals intros; homG_coh

/-- The 2-morphism of homotopy fixed points given by any 2-cell `α : f ⟶ f'` of `C`: the
perturbation condition (3.26) is naturality of the unitors. -/
def trivHom₂ {c c' : C} {f f' : c ⟶ c'} (α : f ⟶ f') :
    GroupAction.HomotopyFixedPoint.Hom₂ (trivHom (G := G) f) (trivHom f') where
  α := α
  comm := by intros; dsimp only [trivHom]; homG_coh

end TrivialActionG

end TrivialAction

end CategoryTheory.Bicategory.HomotopyFixedPointSanity

namespace CategoryTheory.Bicategory.HomotopyFixedPointSanity

open GroupAction.HomotopyFixedPoint

variable {C : Type u} [Bicategory.{w, v} C] {G : Type u₁} [Group G] [TopologicalSpace G]
  [DiscreteTopology G] [IsTopologicalGroup G]

/-- For a discrete group, a 2-morphism of homotopy fixed points is invertible iff its underlying
2-cell of `C` is. -/
theorem hom₂_isIso_iff_of_discrete (ρ : GroupAction C G) {x y : ρ.HomotopyFixedPoint}
    {φ ψ : x ⟶ y} (a : φ ⟶ ψ) : IsIso a ↔ IsIso a.α :=
  hom₂_isIso_iff ρ a

/-- For the trivial action of a discrete group, every 2-cell `α : f ⟶ f'` of `C` is the underlying
2-cell of a 2-morphism of homotopy fixed points between the 1-morphisms over `f` and `f'`. -/
theorem exists_hom₂_trivHom_of_discrete {c c' : C} {f f' : c ⟶ c'} (α : f ⟶ f') :
    ∃ a : Hom₂ (trivHom (G := G) f) (trivHom f'), a.α = α :=
  ⟨trivHom₂ α, rfl⟩

/-- For a discrete group, (3.23) determines `m_{gh}` from `m_g`, `m_h`, `Π`, `Π'` and `χ`. -/
theorem hom_m_mul_eq_of_discrete (ρ : GroupAction C G) {x y : ρ.HomotopyFixedPoint} (φ : x ⟶ y)
    (g h : G) :
    (φ.m (g * h)).hom = φ.f ◁ (y.θMul g h).inv ≫
      (α_ _ _ _).inv ≫ (φ.m g).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      x.θ g ◁ ((α_ _ _ _).inv ≫ ((actObj ρ.toPseudofunctor g).mapComp φ.f (y.θ h)).inv ▷ _ ≫
        (actObj ρ.toPseudofunctor g).map₂ (φ.m h).hom ▷ _ ≫
        ((actObj ρ.toPseudofunctor g).mapComp (x.θ h) _).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        (actObj ρ.toPseudofunctor g).map (x.θ h) ◁ ((ρ.tensorator g h).naturality φ.f).hom ≫
        (α_ _ _ _).inv) ≫
      (α_ _ _ _).inv ≫ (x.θMul g h).hom ▷ (actObj ρ.toPseudofunctor (g * h)).map φ.f :=
  hom_m_mul_eq ρ φ g h

variable (G) in
/-- For a discrete group, every object `c` of `C` underlies a homotopy fixed point of the trivial
action. -/
theorem exists_homotopyFixedPoint_obj_of_discrete (c : C) :
    ∃ x : (trivActionG C G).HomotopyFixedPoint, x.obj = c :=
  ⟨trivHfp G c, rfl⟩

/-- For a discrete group, the left unitor of `C` is a 2-morphism `Hom.comp (Hom.id x) φ ⟶ φ` of
`C^G`. -/
theorem hom_comp_id_left_of_discrete (ρ : GroupAction C G) {x y : ρ.HomotopyFixedPoint}
    (φ : x ⟶ y) : ∃ a : Hom₂ (Hom.comp (Hom.id x) φ) φ, a.α = (λ_ φ.f).hom :=
  hom_comp_id_left ρ φ

end CategoryTheory.Bicategory.HomotopyFixedPointSanity

namespace CategoryTheory.Pseudofunctor.HomotopyFixedPointSanity

variable {G : Type u₁} [Group G]

/-- The equivariantization of an action on the empty category is empty. -/
theorem equivariantization_isEmpty (ρ : LocallyDiscrete (SingleObj G) ⥤ᵖ Cat.{v, u})
    [IsEmpty (ρ.obj ⟨SingleObj.star G⟩)] : IsEmpty (Equivariantization ρ) :=
  ⟨fun σ => isEmptyElim (((show constTerminal ⟶ ρ from σ).app
    ⟨SingleObj.star G⟩).toFunctor.obj (ShrinkHoms.toShrinkHoms PUnit.unit))⟩

/-- The identity of the constant pseudofunctor `Δ` at the terminal category is an object of
`Δ^G`: the equivariantization of the trivial action on the point is nonempty. -/
theorem equivariantization_constTerminal_nonempty :
    Nonempty (Equivariantization (constTerminal (G := G) : _ ⥤ᵖ Cat.{v, u})) :=
  ⟨𝟙 _⟩

/-- An object `σ` of `C^G` carries, for every `g`, an invertible 2-cell
`Δ(g) ≫ σ(⋆) ≅ σ(⋆) ≫ ρ(g)`: the equivariant structure, which lax or oplax cones lack. -/
theorem equivariantization_naturality_nonempty
    (ρ : LocallyDiscrete (SingleObj G) ⥤ᵖ Cat.{v, u}) (σ : Equivariantization ρ) (g : G) :
    Nonempty (constTerminal.map (⟨g⟩ : (⟨SingleObj.star G⟩ :
        LocallyDiscrete (SingleObj G)) ⟶ ⟨SingleObj.star G⟩) ≫
          (show constTerminal ⟶ ρ from σ).app ⟨SingleObj.star G⟩ ≅
      (show constTerminal ⟶ ρ from σ).app ⟨SingleObj.star G⟩ ≫ ρ.map ⟨g⟩) :=
  ⟨(show constTerminal ⟶ ρ from σ).naturality _⟩

/-- A morphism of `C^G` is determined by its single component
(`BG` has one object). -/
theorem equivariantization_hom_ext (ρ : LocallyDiscrete (SingleObj G) ⥤ᵖ Cat.{v, u})
    {σ τ : Equivariantization ρ} (a b : σ ⟶ τ)
    (h : a.as.app ⟨SingleObj.star G⟩ = b.as.app ⟨SingleObj.star G⟩) : a = b :=
  Pseudofunctor.StrongTrans.homCategory.ext fun ⟨⟨⟩⟩ => h

end CategoryTheory.Pseudofunctor.HomotopyFixedPointSanity

namespace CategoryTheory.Bicategory.HomotopyFixedPointSanity

open FundamentalTwoGroupoid

/-- The product of two path homotopies, a path homotopy between the product paths. -/
def pathHomotopyProd {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {a₁ a₂ : α}
    {b₁ b₂ : β} {p p' : Path a₁ a₂} {q q' : Path b₁ b₂} (F : p.Homotopy p')
    (K : q.Homotopy q') : (p.prod q).Homotopy (p'.prod q') := {
  toFun := fun t => (F t, K t)
  continuous_toFun := F.continuous.prodMk K.continuous
  map_zero_left := fun x => Prod.ext (F.apply_zero x) (K.apply_zero x)
  map_one_left := fun x => Prod.ext (F.apply_one x) (K.apply_one x)
  prop' := fun t x hx => Prod.ext (F.prop' t x hx) (K.prop' t x hx) }

section PathMul

variable {M : Type u} [TopologicalSpace M] [Mul M] [ContinuousMul M]

/-- The pointwise product of paths, a continuous map on pairs of paths. -/
def pathMulMap (g g' h h' : M) : C(Path g g' × Path h h', Path (g * h) (g' * h')) :=
  ⟨fun pq => pq.1.mul pq.2, Path.continuous_uncurry_iff.1
    ((Path.continuous_uncurry_iff.2 continuous_fst).mul
      (Path.continuous_uncurry_iff.2 continuous_snd))⟩

/-- The product `m · n` of 2-tracks at representatives `m = [P]`, `n = [Q]` (paths in the
path spaces): `(m · δ) ≫ (γ₂ · n)` is the class of the path `t ↦ P(t) · Q(t)`. -/
theorem mulTrackRight_comp_mulTrackLeft_mk {g g' h h' : M} {γ γ₂ : Path g g'}
    {δ δ₂ : Path h h'} (P : Path γ γ₂) (Q : Path δ δ₂) :
    mulTrackRight (⟦P⟧ : Track γ γ₂) δ ≫ mulTrackLeft γ₂ (⟦Q⟧ : Track δ δ₂) =
      (⟦(P.prod Q).map (pathMulMap g g' h h').continuous⟧ : Track (γ.mul δ) (γ₂.mul δ₂)) := by
  have hR : Continuous fun p : Path g g' => p.mul δ :=
    (pathMulMap g g' h h').continuous.comp (continuous_id.prodMk continuous_const)
  have hL : Continuous fun q : Path h h' => γ₂.mul q :=
    (pathMulMap g g' h h').continuous.comp (continuous_const.prodMk continuous_id)
  have e : ((P.trans (Path.refl γ₂)).prod ((Path.refl δ).trans Q)).map
        (pathMulMap g g' h h').continuous = (P.map hR).trans (Q.map hL) := by
    rw [← Path.trans_prod_eq_prod_trans, Path.map_trans]
    rfl
  refine Eq.trans ?_ (_root_.Quotient.sound ⟨((pathHomotopyProd (Path.Homotopy.transRefl P)
    (Path.Homotopy.reflTrans Q)).map (pathMulMap g g' h h'))⟩)
  rw [e]
  rfl

/-- The other order: `(γ · n) ≫ (m · δ₂)` is also the class of the path `t ↦ P(t) · Q(t)`. -/
theorem mulTrackLeft_comp_mulTrackRight_mk {g g' h h' : M} {γ γ₂ : Path g g'}
    {δ δ₂ : Path h h'} (P : Path γ γ₂) (Q : Path δ δ₂) :
    mulTrackLeft γ (⟦Q⟧ : Track δ δ₂) ≫ mulTrackRight (⟦P⟧ : Track γ γ₂) δ₂ =
      (⟦(P.prod Q).map (pathMulMap g g' h h').continuous⟧ : Track (γ.mul δ) (γ₂.mul δ₂)) := by
  have hR : Continuous fun p : Path g g' => p.mul δ₂ :=
    (pathMulMap g g' h h').continuous.comp (continuous_id.prodMk continuous_const)
  have hL : Continuous fun q : Path h h' => γ.mul q :=
    (pathMulMap g g' h h').continuous.comp (continuous_const.prodMk continuous_id)
  have e : (((Path.refl γ).trans P).prod (Q.trans (Path.refl δ₂))).map
        (pathMulMap g g' h h').continuous = (Q.map hL).trans (P.map hR) := by
    rw [← Path.trans_prod_eq_prod_trans, Path.map_trans]
    rfl
  refine Eq.trans ?_ (_root_.Quotient.sound ⟨((pathHomotopyProd (Path.Homotopy.reflTrans P)
    (Path.Homotopy.transRefl Q)).map (pathMulMap g g' h h'))⟩)
  rw [e]
  rfl

/-- Interchange of the two halves of the pointwise product of 2-tracks:
`(m · δ) ≫ (γ₂ · n) = (γ · n) ≫ (m · δ₂)`. -/
theorem mulTrack_interchange {g g' h h' : M} {γ γ₂ : Path g g'} {δ δ₂ : Path h h'}
    (m : Track γ γ₂) (n : Track δ δ₂) :
    mulTrackRight m δ ≫ mulTrackLeft γ₂ n = mulTrackLeft γ n ≫ mulTrackRight m δ₂ := by
  induction m using Quotient.inductionOn with | h P => ?_
  induction n using Quotient.inductionOn with | h Q => ?_
  exact (mulTrackRight_comp_mulTrackLeft_mk P Q).trans
    (mulTrackLeft_comp_mulTrackRight_mk P Q).symm

/-- For `m = [H]`, `n = [K]` the product `(m · δ) ≫ (γ₂ · n)` is the 2-track of the pointwise
product homotopy `(s, t) ↦ H(s, t) · K(s, t)`. -/
theorem mulTrack_toTrack {g g' h h' : M} {γ γ₂ : Path g g'} {δ δ₂ : Path h h'}
    (H : γ.Homotopy γ₂) (K : δ.Homotopy δ₂) :
    mulTrackRight H.toTrack δ ≫ mulTrackLeft γ₂ K.toTrack =
      (((pathHomotopyProd H K).map ⟨fun x : M × M => x.1 * x.2, continuous_mul⟩).toTrack :
        Track (γ.mul δ) (γ₂.mul δ₂)) :=
  mulTrackRight_comp_mulTrackLeft_mk _ _

end PathMul

section HomByN

variable {C : Type u} [Bicategory.{w, v} C]
variable {G : Type u₁} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [FundamentalTwoGroupoid.Coherent G] (ρ : GroupAction C G)

/-- The unit condition (3.24) in the printed arrangement, for `n = m.symm`:
`M ▷ F_e(f) ≫ ι_f⁻¹ = n_e ≫ f ◁ M'`. -/
theorem hom_n_one {x y : ρ.HomotopyFixedPoint} (φ : x ⟶ y) :
    x.θOne.hom ▷ (actObj ρ.toPseudofunctor 1).map φ.f ≫ (ρ.unitor.naturality φ.f).inv =
      (φ.m 1).symm.hom ≫ φ.f ◁ y.θOne.hom := by
  refine (Iso.eq_inv_comp (φ.m 1)).2 ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (ρ.unitor.naturality φ.f).inv) φ.m_one.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (φ.f ◁ y.θOne.hom ≫ ·)
        (Iso.hom_inv_id _)).trans (Category.comp_id _))))

/-- The condition (3.23) in the printed arrangement, for `n = m.symm`:
`Π_{gh} ▷ F_{gh}(f) ≫ n_{gh}` is `f ◁ Π'_{gh}` after the inverse of the pasting of `m_g`,
`F_g(m_h)` and `χ_f`. -/
theorem hom_n_mul {x y : ρ.HomotopyFixedPoint} (φ : x ⟶ y) (g h : G) :
    (x.θMul g h).hom ▷ (actObj ρ.toPseudofunctor (g * h)).map φ.f ≫ (φ.m (g * h)).symm.hom =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (φ.m g) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (x.θ g) ((α_ _ _ _).symm ≪≫
          whiskerRightIso ((actObj ρ.toPseudofunctor g).mapComp φ.f (y.θ h)).symm _ ≪≫
          whiskerRightIso ((actObj ρ.toPseudofunctor g).map₂Iso (φ.m h)) _ ≪≫
          whiskerRightIso ((actObj ρ.toPseudofunctor g).mapComp (x.θ h) _) _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso ((actObj ρ.toPseudofunctor g).map (x.θ h))
            ((ρ.tensorator g h).naturality φ.f) ≪≫ (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm).inv ≫ φ.f ◁ (y.θMul g h).hom := by
  refine (Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ (φ.m (g * h)).symm.hom)
    (?_ : _ = φ.f ◁ (y.θMul g h).hom ≫ (φ.m (g * h)).hom)).trans ?_
  · refine Eq.trans ?_ (φ.m_mul g h).symm
    exact (Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
      (whisker_eq _ ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))))))
  · exact (Category.assoc _ _ _).trans ((whisker_eq _ (Iso.hom_inv_id _)).trans
      (Category.comp_id _))

/-- A 1-morphism of homotopy fixed points in the other direction of the 2-cells:
`n_g : Θ_g ≫ F_g(f) ≅ f ≫ Θ'_g`, with (3.24) and (3.23) in the printed arrangement. -/
structure HomByN {ρ : GroupAction C G} (x y : ρ.HomotopyFixedPoint) where
  /-- The 1-cell `f : c ⟶ c'`. -/
  f : x.obj ⟶ y.obj
  /-- `n_g : Θ_g ≫ F_g(f) ≅ f ≫ Θ'_g`. -/
  n (g : G) : x.θ g ≫ (actObj ρ.toPseudofunctor g).map f ≅ f ≫ y.θ g
  /-- The modification condition (3.25), in the letters `n_g⁻¹`. -/
  n_path {g h : G} (γ : Path g h) :
    𝟙 (f ≫ y.θ h) ⊗≫ f ◁ (y.θPath γ).hom ⊗≫
      (n g).inv ▷ (actPath ρ.toPseudofunctor γ).app y.obj ⊗≫
      𝟙 (x.θ g ≫ (actObj ρ.toPseudofunctor g).map f ≫ (actPath ρ.toPseudofunctor γ).app y.obj) =
    (n h).inv ⊗≫ (x.θPath γ).hom ▷ (actObj ρ.toPseudofunctor h).map f ⊗≫
      x.θ g ◁ ((actPath ρ.toPseudofunctor γ).naturality f).inv ⊗≫
      𝟙 (x.θ g ≫ (actObj ρ.toPseudofunctor g).map f ≫ (actPath ρ.toPseudofunctor γ).app y.obj)
  /-- (3.24): `M ▷ F_e(f) ≫ ι_f⁻¹ = n_e ≫ f ◁ M'`. -/
  n_one : x.θOne.hom ▷ (actObj ρ.toPseudofunctor 1).map f ≫ (ρ.unitor.naturality f).inv =
    (n 1).hom ≫ f ◁ y.θOne.hom
  /-- (3.23): `Π_{gh} ▷ F_{gh}(f) ≫ n_{gh}` is `f ◁ Π'_{gh}` after `χ_f⁻¹`, `F_g(n_h)`, `n_g`. -/
  n_mul (g h : G) :
    (x.θMul g h).hom ▷ (actObj ρ.toPseudofunctor (g * h)).map f ≫ (n (g * h)).hom =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (n g).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (x.θ g) ((α_ _ _ _).symm ≪≫
          whiskerRightIso ((actObj ρ.toPseudofunctor g).mapComp f (y.θ h)).symm _ ≪≫
          whiskerRightIso ((actObj ρ.toPseudofunctor g).map₂Iso (n h).symm) _ ≪≫
          whiskerRightIso ((actObj ρ.toPseudofunctor g).mapComp (x.θ h) _) _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso ((actObj ρ.toPseudofunctor g).map (x.θ h))
            ((ρ.tensorator g h).naturality f) ≪≫ (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm).inv ≫ f ◁ (y.θMul g h).hom

/-- The dictionary `m ↦ n = m.symm`: 1-morphisms of homotopy fixed points are the same as the
data `(f, n)` with `n_g : Θ_g ≫ F_g(f) ≅ f ≫ Θ'_g` and (3.23), (3.24) as printed. -/
def homEquivHomByN {x y : ρ.HomotopyFixedPoint} : (x ⟶ y) ≃ HomByN x y := {
  toFun := fun φ => ⟨φ.f, fun g => (φ.m g).symm, φ.m_path, hom_n_one ρ φ, hom_n_mul ρ φ⟩
  invFun := fun ψ => ⟨ψ.f, fun g => (ψ.n g).symm, ψ.n_path, by
      refine (Iso.eq_inv_comp (ψ.n 1)).2 ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ρ.unitor.naturality ψ.f).hom)
        ψ.n_one.symm).trans ((Category.assoc _ _ _).trans ((whisker_eq _ (Iso.inv_hom_id _)).trans
          (Category.comp_id _)))),
    fun g h => by
      have h0 := (Iso.eq_inv_comp _).1 (ψ.n_mul g h)
      refine (congrArg (· ≫ (ψ.n (g * h)).inv) h0.symm).trans ?_
      refine ((Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
        ((whisker_eq _ (Iso.hom_inv_id _)).trans (Category.comp_id _))))).trans ?_
      exact (Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
        (whisker_eq _ ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))))))⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl }

end HomByN

end CategoryTheory.Bicategory.HomotopyFixedPointSanity

open CategoryTheory Bicategory
open CategoryTheory.Bicategory.HomotopyFixedPointSanity

namespace BicategoryHomotopyFixedPointModels

/-- The cyclic group of order two, as a discrete topological group. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The generator of `ℤ/2`. -/
abbrev z2Gen : Z2 := Multiplicative.ofAdd 1

/-- The one-object category `B(ℤ/2)` as an object of `Cat`. -/
abbrev BZ2 : Cat.{0, 0} := Cat.of (SingleObj Z2)

/-- The discrete category on `Bool` as an object of `Cat`. -/
abbrev DBool : Cat.{0, 0} := Cat.of (Discrete Bool)

/-- `ℤ/2` acting on `Bool`, the generator by negation. -/
def z2ActBool (g : Z2) (b : Bool) : Bool := if g = 1 then b else !b

/-- The action `z2ActBool` is a right action: `h` after `g` is `g * h`. -/
lemma z2ActBool_mul (g h : Z2) (b : Bool) : z2ActBool h (z2ActBool g b) = z2ActBool (g * h) b := by
  revert g h b; decide

/-- The unit of `ℤ/2` acts trivially on `Bool`. -/
lemma z2ActBool_one (b : Bool) : z2ActBool 1 b = b := by
  revert b; decide

/-- Every element of `ℤ/2` acts on `Bool` as an involution. -/
lemma z2ActBool_invol (g : Z2) (b : Bool) : z2ActBool g (z2ActBool g b) = b := by
  revert g b; decide

/-- Every element of `ℤ/2` is `1` or the generator. -/
lemma z2_cases (g : Z2) : g = 1 ∨ g = z2Gen := by
  revert g; decide

/-- The endofunctor of `Discrete Bool` by which `g : ℤ/2` acts. -/
def boolθ (g : Z2) : DBool ⟶ DBool :=
  (Discrete.functor fun b : Bool => (⟨z2ActBool g b⟩ : Discrete Bool)).toCatHom

/-- Morphisms of `Discrete Bool` are unique. -/
lemma dBool_hom_eq {X Y : DBool} (f f' : X ⟶ Y) : f = f' :=
  (Discrete.instSubsingletonDiscreteHom (α := Bool) X Y).elim f f'

/-- 2-cells of `Cat` into `Discrete Bool` are unique. -/
lemma dBool_hom₂_eq {A : Cat.{0, 0}} {F G : A ⟶ DBool} (η η' : F ⟶ G) : η = η' := by
  ext X; exact dBool_hom_eq _ _

/-- Functors into `Discrete Bool` agreeing on objects are isomorphic. -/
def dBoolIso {A : Cat.{0, 0}} {F G : A ⟶ DBool}
    (h : ∀ a, F.toFunctor.obj a = G.toFunctor.obj a) : F ≅ G where
  hom := ⟨{ app := fun a => eqToHom (h a), naturality := fun _ _ _ => dBool_hom_eq _ _ }⟩
  inv := ⟨{ app := fun a => eqToHom (h a).symm, naturality := fun _ _ _ => dBool_hom_eq _ _ }⟩
  hom_inv_id := dBool_hom₂_eq _ _
  inv_hom_id := dBool_hom₂_eq _ _

/-- A path in the discrete group `ℤ/2` is constant. -/
lemma eq_of_path_z2 {g h : Z2} (γ : Path g h) : g = h := by
  have := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  rwa [γ.source, γ.target] at this

/-- The homotopy fixed point of the trivial `ℤ/2`-action on `Cat` at `Discrete Bool` with
`Θ_gen` the swap: under (3.27) the non-constant functor `B(ℤ/2) ⥤ Cat` at `Discrete Bool`. -/
noncomputable def boolSwapFixedPoint : (trivActionG Cat.{0, 0} Z2).HomotopyFixedPoint where
  obj := DBool
  θ := boolθ
  θ_mem g := ⟨boolθ g, ⟨dBoolIso fun b => by
      change (⟨b.as⟩ : Discrete Bool) = ⟨z2ActBool g (z2ActBool g b.as)⟩
      rw [z2ActBool_invol]⟩,
    ⟨dBoolIso fun b => by
      change (⟨z2ActBool g (z2ActBool g b.as)⟩ : Discrete Bool) = ⟨b.as⟩
      rw [z2ActBool_invol]⟩⟩
  θPath {g h} γ := dBoolIso fun b => by
    obtain rfl := eq_of_path_z2 γ; rfl
  θPath_track _ := dBool_hom₂_eq _ _
  θPath_refl _ := dBool_hom₂_eq _ _
  θPath_trans _ _ := dBool_hom₂_eq _ _
  θMul g h := dBoolIso fun b => by
    change (⟨z2ActBool h (z2ActBool g b.as)⟩ : Discrete Bool) = ⟨z2ActBool (g * h) b.as⟩
    rw [z2ActBool_mul]
  θOne := dBoolIso fun b => by
    change (⟨z2ActBool 1 b.as⟩ : Discrete Bool) = ⟨b.as⟩
    rw [z2ActBool_one]
  θMul_path _ _ := dBool_hom₂_eq _ _
  θMul_assoc _ _ _ := dBool_hom₂_eq _ _
  θMul_one_left _ := dBool_hom₂_eq _ _
  θMul_one_right _ := dBool_hom₂_eq _ _

/-- The constant functor `Discrete Bool ⥤ B(ℤ/2)`. -/
def boolToStar : DBool ⟶ BZ2 :=
  ((Functor.const (Discrete Bool)).obj (SingleObj.star Z2)).toCatHom

/-- The isomorphism of functors `Discrete Bool ⥤ B(ℤ/2)` sending every morphism to `1`, with
component `c b` at `b`. -/
def bz2Iso {F G : DBool ⟶ BZ2} (hF : ∀ {a a'} (φ : a ⟶ a'), F.toFunctor.map φ = 𝟙 _)
    (hG : ∀ {a a'} (φ : a ⟶ a'), G.toFunctor.map φ = 𝟙 _) (c : Bool → Z2) : F ≅ G where
  hom := ⟨{ app := fun a => (c a.as : Z2)
            naturality := fun a a' φ => by
              obtain rfl : a = a' := Discrete.ext (Discrete.eq_of_hom φ)
              erw [hF, hG, Category.id_comp, Category.comp_id] }⟩
  inv := ⟨{ app := fun a => ((c a.as)⁻¹ : Z2)
            naturality := fun a a' φ => by
              obtain rfl : a = a' := Discrete.ext (Discrete.eq_of_hom φ)
              erw [hF, hG, Category.id_comp, Category.comp_id] }⟩
  hom_inv_id := by
    ext a; exact inv_mul_cancel (c a.as)
  inv_hom_id := by
    ext a; exact mul_inv_cancel (c a.as)

/-- The 1-morphism of homotopy fixed points from `boolSwapFixedPoint` to the constant fixed point
at `B(ℤ/2)` over the constant functor, with `m_g` of component `g` at both objects (a
pseudonatural transformation of functors `B(ℤ/2) ⥤ Cat` under (3.27)).
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points of group actions
on bicategories, Example 3.16, p. 13, which considers homotopy fixed points of the trivial
`ℤ/2`-action on `Cat` and the morphisms between them. -/
noncomputable def boolParityHom :
    GroupAction.HomotopyFixedPoint.Hom boolSwapFixedPoint (trivHfp Z2 BZ2) where
  f := boolToStar
  m g := bz2Iso (fun _ => rfl) (fun _ => rfl) (fun _ => g)
  m_path {g h} γ := by
    obtain rfl := eq_of_path_z2 γ
    rcases z2_cases g with rfl | rfl <;> ext ⟨_ | _⟩ <;> rfl
  m_one := by
    ext ⟨_ | _⟩ <;> rfl
  m_mul g h := by
    rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;>
      ext ⟨_ | _⟩ <;> rfl

/-- The component at `b` of a 2-cell between functors `Discrete Bool ⥤ B(ℤ/2)`, in `ℤ/2`. -/
def bz2Comp {F G : DBool ⟶ BZ2} (η : F ⟶ G) (b : Bool) : Z2 := η.toNatTrans.app ⟨b⟩

/-- The 2-cell of `Cat` on the constant functor `Discrete Bool ⥤ B(ℤ/2)` with component `z` at
both objects. -/
def boolConst (z : Z2) : boolToStar ⟶ boolToStar :=
  ⟨{ app := fun _ => z
     naturality := fun _ _ φ => by
        erw [show boolToStar.toFunctor.map φ = 𝟙 _ from rfl, Category.id_comp,
          Category.comp_id] }⟩

/-- A 2-morphism of homotopy fixed points (Remark 3.15) in the source's Example 3.16: `G = ℤ/2`
discrete, `C = Cat`, `ρ` the trivial action; on the 1-morphism `boolParityHom` from the
non-constant fixed point at `Discrete Bool` to the one at `B(ℤ/2)`, with 2-cell the generator of
`ℤ/2` at both objects (a modification of `Fun(B(ℤ/2), Cat)` under (3.27)).
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points of group actions
on bicategories, Example 3.16, p. 13, which considers homotopy fixed points of the trivial
`ℤ/2`-action on `Cat` and the morphisms between them. -/
def boolParityCentre : GroupAction.HomotopyFixedPoint.Hom₂ boolParityHom boolParityHom where
  α := boolConst z2Gen
  comm g := by rcases z2_cases g with rfl | rfl <;> ext ⟨_ | _⟩ <;> rfl

/-- The 2-morphism of homotopy fixed points on `boolParityHom` with 2-cell `z` at both objects. -/
def boolConstHom₂ (z : Z2) :
    GroupAction.HomotopyFixedPoint.Hom₂ boolParityHom boolParityHom where
  α := boolConst z
  comm g := by
    rcases z2_cases g with rfl | rfl <;> rcases z2_cases z with rfl | rfl <;>
      ext ⟨_ | _⟩ <;> rfl

/-- Our reading of (3.27), Example 3.16, on 2-morphisms, at the witness: a 2-cell
`α : boolToStar ⟶ boolToStar` of `Cat` underlies exactly one 2-morphism
`boolParityHom ⟶ boolParityHom` of `C^G` when it is, read as a modification of
`Fun(B(ℤ/2), Cat)`, one with equal components at both objects (since `Θ_gen` swaps them), and
none otherwise. The uniqueness half is `Hom₂.ext`. -/
theorem boolParityCentre_first (α : boolToStar ⟶ boolToStar) :
    (∃! a : GroupAction.HomotopyFixedPoint.Hom₂ boolParityHom boolParityHom, a.α = α) ↔
      bz2Comp α true = bz2Comp α false := by
  constructor
  · rintro ⟨a, rfl, -⟩
    have h : z2Gen * bz2Comp a.α true = bz2Comp a.α false * z2Gen :=
      congrArg (fun η => η.toNatTrans.app (⟨true⟩ : Discrete Bool)) (a.comm z2Gen)
    rw [mul_comm] at h
    exact mul_right_cancel h
  · intro h
    have hα : α = boolConst (bz2Comp α true) := by
      ext ⟨b⟩
      cases b
      · exact h.symm
      · rfl
    refine ⟨boolConstHom₂ (bz2Comp α true), hα.symm, fun a ha => ?_⟩
    exact GroupAction.HomotopyFixedPoint.Hom₂.ext (ha.trans hα)

/-- Identification (by `rfl` on the constructor): the witness is the 2-morphism over the constant
2-cell at the generator. -/
theorem boolParityCentre_first_α : boolParityCentre.α = boolConst z2Gen := rfl

/-- Separation: the 2-cell of `boolParityCentre` is not an identity 2-cell of `Cat`. -/
theorem boolParityCentre_sep_ne : boolParityCentre.α ≠ 𝟙 _ := fun h => by
  have := congrArg (fun a : boolToStar ⟶ boolToStar => a.toNatTrans.app (⟨true⟩ : Discrete Bool)) h
  change (z2Gen : Z2) = 1 at this
  exact absurd this (by decide)

/-- The 2-cell of `Cat` on `boolToStar` with component the generator at `true` and `1` at
`false`. -/
def boolMixed : boolToStar ⟶ boolToStar :=
  ⟨{ app := fun b => ((if b.as then z2Gen else 1 : Z2) : _)
     naturality := fun a a' φ => by
        obtain rfl : a = a' := Discrete.ext (Discrete.eq_of_hom φ)
        erw [show boolToStar.toFunctor.map φ = 𝟙 _ from rfl, Category.id_comp,
          Category.comp_id] }⟩

/-- Separation: condition (3.26) is not vacuous at the witness; the 2-cell `boolMixed` of `Cat`
underlies no 2-morphism `boolParityHom ⟶ boolParityHom`. -/
theorem boolParityCentre_sep_not_lift :
    ¬ ∃ a : GroupAction.HomotopyFixedPoint.Hom₂ boolParityHom boolParityHom, a.α = boolMixed := by
  rintro ⟨a, ha⟩
  have h := (boolParityCentre_first boolMixed).1 ⟨a, ha, fun b hb =>
    GroupAction.HomotopyFixedPoint.Hom₂.ext (hb.trans ha.symm)⟩
  change (z2Gen : Z2) = 1 at h
  exact absurd h (by decide)

/-- Separation: the source of the witness is a non-constant homotopy fixed point; `Θ_gen` (the
swap) is not isomorphic to `Θ_e`. -/
theorem boolParityCentre_sep_source :
    ¬ Nonempty (boolSwapFixedPoint.θ z2Gen ≅ boolSwapFixedPoint.θ 1) := fun ⟨e⟩ => by
  have := Discrete.eq_of_hom (e.hom.toNatTrans.app (⟨true⟩ : Discrete Bool))
  exact absurd this (by decide)

/-- Separation: the 1-morphism under the witness is not built from unitors; `m_gen` has component
the generator. -/
theorem boolParityCentre_sep_m : bz2Comp (boolParityHom.m z2Gen).hom true ≠ 1 := by
  change z2Gen ≠ 1
  decide

end BicategoryHomotopyFixedPointModels

namespace BicategoryHomotopyFixedPointModels

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans
open CategoryTheory.Bicategory.HomotopyFixedPointSanity

/-- The point `1` of the circle group `SO(2) = U(1)` (Mathlib's `Circle`, the unit circle of `ℂ`)
as an object of the fundamental 2-groupoid `Π₂(SO(2))`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points of group actions
on bicategories, Definition 3.5, p. 7 (the fundamental 2-groupoid of a space, whose objects are
its points), and Theorem 4.1, proof, p. 14 (where `Π₂(SO(2))` is used). -/
noncomputable def circleBasepoint : FundamentalTwoGroupoid Circle := ⟨1⟩

/-- Identification: the point underlying `circleBasepoint` is the unit `1` of `SO(2)`. -/
theorem circleBasepoint_as : circleBasepoint.as = 1 := rfl

/-- The module's `CategoryStruct` unfolded at the term (true by `rfl` of every object of every
`Π₂(X)`): the identity 1-cell is the constant loop `Path.refl 1`. -/
theorem circleBasepoint_id :
    (𝟙 circleBasepoint : circleBasepoint ⟶ circleBasepoint) =
      (⟨Path.refl (1 : Circle)⟩ : FundamentalGroupoid (Path (1 : Circle) 1)) := rfl

/-- The half-turn of `SO(2)`, the path `t ↦ exp(π t i)` from `1` to `-1`. -/
noncomputable def circleHalfTurn : Path (1 : Circle) (-1) where
  toFun t := Circle.exp (Real.pi * t)
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  source' := by
    change Circle.exp (Real.pi * 0) = 1
    rw [mul_zero, Circle.exp_zero]
  target' := by
    change Circle.exp (Real.pi * 1) = -1
    apply Circle.ext
    rw [mul_one, Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]

/-- A 1-cell between distinct objects of `Π₂(SO(2))`, from `circleBasepoint` to the point `-1`,
which no discrete space has (with `circleBasepoint_sep`, this excludes the point and every
discrete space). -/
theorem circleBasepoint_first :
    Nonempty (circleBasepoint ⟶ (⟨-1⟩ : FundamentalTwoGroupoid Circle)) :=
  ⟨⟨circleHalfTurn⟩⟩

/-- In a discrete space, a 1-cell of `Π₂(X)` joins equal points. -/
theorem fundamentalTwoGroupoid_as_eq_of_discrete {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] {x y : FundamentalTwoGroupoid X} (γ : x ⟶ y) : x.as = y.as := by
  have := PreconnectedSpace.constant inferInstance γ.as.continuous (x := 0) (y := 1)
  rwa [γ.as.source, γ.as.target] at this

/-- Separation from the one-point space `PUnit` (on record for `Coherent`): `Π₂(SO(2))` has two
distinct objects, `circleBasepoint` and the point `-1`. -/
theorem circleBasepoint_sep :
    circleBasepoint ≠ (⟨-1⟩ : FundamentalTwoGroupoid Circle) := fun h => by
  have h' := congrArg (fun x : FundamentalTwoGroupoid Circle => ((x.as : Circle) : ℂ)) h
  change ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) at h'
  rw [Circle.coe_one, Circle.coe_neg, Circle.coe_one] at h'
  norm_num at h'

section CoherentAll

open FundamentalTwoGroupoid PathTwoTracks

variable {X : Type*} [TopologicalSpace X]

/-- Tie (by `rfl`): the 2-track of a homotopy is the class of its path in the path space, so the
module's `toTrack` is read through the support file's `trackPath`. -/
theorem toTrack_eq {x y : X} {p q : Path x y} (H : p.Homotopy q) :
    H.toTrack = ⟦trackPath H⟧ := rfl

/-- The law `id_whiskerLeft` of `Π₂(X)`: naturality of the left unitor homotopy. -/
theorem id_whiskerLeft' {x y : FundamentalTwoGroupoid X} {γ δ : x ⟶ y} (m : γ ⟶ δ) :
    whiskerLeftTrack (𝟙 x) m = (leftUnitorTrack γ).hom ≫ m ≫ (leftUnitorTrack δ).inv := by
  rcases Path.Homotopic.Quotient.mk_surjective m with ⟨M, rfl⟩
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact natSq (reflTransFam x.as y.as) M

/-- The law `comp_whiskerLeft` of `Π₂(X)`: naturality of the associator in its third path. -/
theorem comp_whiskerLeft' {w x y z : FundamentalTwoGroupoid X} (γ : w ⟶ x) (δ : x ⟶ y)
    {ε ε' : y ⟶ z} (m : ε ⟶ ε') :
    whiskerLeftTrack (γ ≫ δ) m = (associatorTrack γ δ ε).hom ≫
      whiskerLeftTrack γ (whiskerLeftTrack δ m) ≫ (associatorTrack γ δ ε').inv := by
  rcases Path.Homotopic.Quotient.mk_surjective m with ⟨M, rfl⟩
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact natSq (assocFam₃ γ.as δ.as) M

/-- The law `whiskerRight_id` of `Π₂(X)`: naturality of the right unitor homotopy. -/
theorem whiskerRight_id' {x y : FundamentalTwoGroupoid X} {γ δ : x ⟶ y} (m : γ ⟶ δ) :
    whiskerRightTrack m (𝟙 y) = (rightUnitorTrack γ).hom ≫ m ≫ (rightUnitorTrack δ).inv := by
  rcases Path.Homotopic.Quotient.mk_surjective m with ⟨M, rfl⟩
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact natSq (transReflFam x.as y.as) M

/-- The law `whiskerRight_comp` of `Π₂(X)`: naturality of the associator in its first path. -/
theorem whiskerRight_comp' {w x y z : FundamentalTwoGroupoid X} {γ γ' : w ⟶ x} (m : γ ⟶ γ')
    (δ : x ⟶ y) (ε : y ⟶ z) :
    whiskerRightTrack m (δ ≫ ε) = (associatorTrack γ δ ε).inv ≫
      whiskerRightTrack (whiskerRightTrack m δ) ε ≫ (associatorTrack γ' δ ε).hom := by
  rcases Path.Homotopic.Quotient.mk_surjective m with ⟨M, rfl⟩
  rw [Iso.eq_inv_comp]
  exact (natSq (assocFam₁ δ.as ε.as) M).symm

/-- The law `whisker_assoc` of `Π₂(X)`: naturality of the associator in its second path. -/
theorem whisker_assoc' {w x y z : FundamentalTwoGroupoid X} (γ : w ⟶ x) {δ δ' : x ⟶ y}
    (m : δ ⟶ δ') (ε : y ⟶ z) :
    whiskerRightTrack (whiskerLeftTrack γ m) ε = (associatorTrack γ δ ε).hom ≫
      whiskerLeftTrack γ (whiskerRightTrack m ε) ≫ (associatorTrack γ δ' ε).inv := by
  rcases Path.Homotopic.Quotient.mk_surjective m with ⟨M, rfl⟩
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact natSq (assocFam₂ γ.as ε.as) M

/-- The law `whisker_exchange` of `Π₂(X)`: the interchange of two 2-tracks. -/
theorem whisker_exchange' {x y z : FundamentalTwoGroupoid X} {γ γ' : x ⟶ y} {δ δ' : y ⟶ z}
    (m : γ ⟶ γ') (n : δ ⟶ δ') :
    whiskerLeftTrack γ n ≫ whiskerRightTrack m δ' =
      whiskerRightTrack m δ ≫ whiskerLeftTrack γ' n := by
  rcases Path.Homotopic.Quotient.mk_surjective m with ⟨M, rfl⟩
  rcases Path.Homotopic.Quotient.mk_surjective n with ⟨N, rfl⟩
  exact natSq (whLFam (z := z.as) M) N

/-- The pentagon of `Π₂(X)`. -/
theorem pentagon' {v w x y z : FundamentalTwoGroupoid X} (γ : v ⟶ w) (δ : w ⟶ x) (ε : x ⟶ y)
    (ζ : y ⟶ z) :
    whiskerRightTrack (associatorTrack γ δ ε).hom ζ ≫ (associatorTrack γ (δ ≫ ε) ζ).hom ≫
        whiskerLeftTrack γ (associatorTrack δ ε ζ).hom =
      (associatorTrack (γ ≫ δ) ε ζ).hom ≫ (associatorTrack γ δ (ε ≫ ζ)).hom :=
  Quotient.sound (pentagon_homotopic γ.as δ.as ε.as ζ.as)

/-- The triangle of `Π₂(X)`. -/
theorem triangle' {x y z : FundamentalTwoGroupoid X} (γ : x ⟶ y) (δ : y ⟶ z) :
    (associatorTrack γ (𝟙 y) δ).hom ≫ whiskerLeftTrack γ (leftUnitorTrack δ).hom =
      whiskerRightTrack (rightUnitorTrack γ).hom δ :=
  Quotient.sound (triangle_homotopic γ.as δ.as)

/-- The coherence laws of the fundamental 2-groupoid hold for every topological space: the laws
with a 2-track argument are naturality squares of reparametrisation homotopies, and the pentagon
and triangle are images of the same identities in the interval, whose path spaces are convex. -/
theorem coherent (X : Type*) [TopologicalSpace X] : FundamentalTwoGroupoid.Coherent X :=
  { id_whiskerLeft := id_whiskerLeft'
    comp_whiskerLeft := comp_whiskerLeft'
    whiskerRight_id := whiskerRight_id'
    whiskerRight_comp := whiskerRight_comp'
    whisker_assoc := whisker_assoc'
    whisker_exchange := whisker_exchange'
    pentagon := pentagon'
    triangle := triangle' }

end CoherentAll

/-- The coherence laws of the fundamental 2-groupoid `Π₂(SO(2))` of the circle group (Mathlib's
`Circle`, the unit circle of `ℂ`), an instance of `coherent`: with them `Π₂(SO(2))` is a
bicategory. Declared as a theorem, not an instance.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points of group actions
on bicategories, Theorem 4.1, proof, p. 14, where `Π₂(SO(2))` is treated as a bicategory.
This statement is redundant: by `coherent` the class holds for every space and excludes no
model. The source does not state the eight laws; its π₂(SO(2)) = 0 (p. 14) would also give them
by uniqueness of 2-tracks (argued informally, not formalized, and not used here). -/
theorem coherentCircle : FundamentalTwoGroupoid.Coherent Circle := coherent Circle

/-- The instance `bicategory` unfolded (true by `rfl` for every space and every proof of
`Coherent`): the associator of `Π₂(SO(2))` is the 2-track of `Path.Homotopy.transAssoc`.
Definition 3.5 does not name this associator. -/
theorem coherentCircle_first {w x y z : FundamentalTwoGroupoid Circle} (γ : w ⟶ x) (δ : x ⟶ y)
    (ε : y ⟶ z) :
    (@Bicategory.associator _ (@FundamentalTwoGroupoid.bicategory Circle _ coherentCircle)
      _ _ _ _ γ δ ε).hom = (Path.Homotopy.transAssoc γ.as δ.as ε.as).toTrack := rfl

/-- Not a separation of `Coherent`: a Mathlib fact about `Circle`; it names nothing of the module
and holds of a two-point discrete space. `Coherent` has no non-example (`coherent`), so no
separation clause can be posed. -/
theorem coherentCircle_sep : ¬ Subsingleton Circle := fun h => by
  have := congrArg (fun z : Circle => (z : ℂ)) (h.elim 1 (-1))
  change ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) at this
  rw [Circle.coe_one, Circle.coe_neg, Circle.coe_one] at this
  norm_num at this

section SwapAction

/-- `g` acting on `F_h(b)` is `gh` acting on `b` (a left action). -/
lemma z2ActBool_comp (g h : Z2) (b : Bool) :
    z2ActBool g (z2ActBool h b) = z2ActBool (g * h) b := by
  revert g h b; decide

/-- The locally discrete bicategory on the discrete category `Bool`. -/
abbrev LBool : Type := LocallyDiscrete (Discrete Bool)

/-- Parallel 1-cells of `LBool` are equal (stated as a theorem, not an instance). -/
theorem lBool_subsingleton_hom (a b : LBool) : Subsingleton (a ⟶ b) :=
  ⟨fun ⟨⟨⟨_⟩⟩⟩ ⟨⟨⟨_⟩⟩⟩ => rfl⟩

/-- 2-cells of `LBool` are unique. -/
lemma lBool_hom₂_eq {a b : LBool} {f g : a ⟶ b} (η η' : f ⟶ g) : η = η' :=
  (LocallyDiscrete.subsingleton2Hom f g).elim η η'

/-- The 1-cell `a ⟶ b` of `LBool` between objects with the same label. -/
def lBoolHom {a b : LBool} (h : a.as.as = b.as.as) : a ⟶ b := ⟨⟨⟨h⟩⟩⟩

/-- Parallel 1-cells of `LBool` are isomorphic. -/
def lBoolIso {a b : LBool} (f g : a ⟶ b) : f ≅ g :=
  eqToIso ((lBool_subsingleton_hom a b).elim f g)

/-- The pseudofunctor `LBool ⥤ᵖ LBool` relabelling the objects by `o`. -/
def lBoolRelabel (o : Bool → Bool) : LBool ⥤ᵖ LBool where
  obj a := ⟨⟨o a.as.as⟩⟩
  map f := lBoolHom (congrArg o (Discrete.eq_of_hom f.as))
  map₂ _ := eqToHom ((lBool_subsingleton_hom _ _).elim _ _)
  map₂_id := by intros; exact lBool_hom₂_eq _ _
  map₂_comp := by intros; exact lBool_hom₂_eq _ _
  mapId _ := lBoolIso _ _
  mapComp _ _ := lBoolIso _ _
  map₂_whisker_left := by intros; exact lBool_hom₂_eq _ _
  map₂_whisker_right := by intros; exact lBool_hom₂_eq _ _
  map₂_associator := by intros; exact lBool_hom₂_eq _ _
  map₂_left_unitor := by intros; exact lBool_hom₂_eq _ _
  map₂_right_unitor := by intros; exact lBool_hom₂_eq _ _

variable {B : Type*} [Bicategory B]

/-- The strong transformation between pseudofunctors into `LBool` agreeing on labels. -/
def lBoolTrans {P Q : B ⥤ᵖ LBool} (h : ∀ a, (P.obj a).as.as = (Q.obj a).as.as) : P ⟶ Q where
  app a := lBoolHom (h a)
  naturality _ := lBoolIso _ _
  naturality_naturality := by intros; exact lBool_hom₂_eq _ _
  naturality_id := by intros; exact lBool_hom₂_eq _ _
  naturality_comp := by intros; exact lBool_hom₂_eq _ _

/-- Parallel strong transformations into `LBool` are isomorphic. -/
def lBoolModIso {P Q : B ⥤ᵖ LBool} (σ τ : P ⟶ Q) : σ ≅ τ :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => lBoolIso _ _) (fun _ => lBool_hom₂_eq _ _)

/-- Every strong transformation into `LBool` is a pseudo-natural equivalence. -/
lemma lBool_mem_equivalenceClass {P Q : B ⥤ᵖ LBool} (σ : P ⟶ Q) :
    (equivalenceClass (B ⥤ᵖ LBool)).mem σ :=
  ⟨lBoolTrans fun a => (Discrete.eq_of_hom (σ.app a).as).symm, ⟨lBoolModIso _ _⟩,
    ⟨lBoolModIso _ _⟩⟩

/-- The relabelling by an involution is an equivalence of bicategories. -/
lemma lBoolRelabel_isEquivalence (o : Bool → Bool) (ho : ∀ b, o (o b) = b) :
    (lBoolRelabel o).IsEquivalence :=
  ⟨lBoolRelabel o,
    ⟨lBoolTrans fun a => (ho a.as.as).symm, lBoolTrans fun a => ho a.as.as, ⟨lBoolModIso _ _⟩,
      ⟨lBoolModIso _ _⟩⟩,
    ⟨lBoolTrans fun a => (ho a.as.as).symm, lBoolTrans fun a => ho a.as.as, ⟨lBoolModIso _ _⟩,
      ⟨lBoolModIso _ _⟩⟩⟩

/-- 2-cells of `Aut(LBool)` are unique. -/
lemma autLBool_hom₂_eq {F F' : AutEquiv LBool} {σ τ : F ⟶ F'} (Γ Γ' : σ ⟶ τ) : Γ = Γ' := by
  apply InducedBicategory.Hom₂.ext
  apply Pith.hom₂_ext
  exact Pseudofunctor.StrongTrans.homCategory.ext fun _ => lBool_hom₂_eq _ _

/-- The 1-cell of `Aut(LBool)` given by a strong transformation. -/
def autLBoolHom {F F' : AutEquiv LBool} (σ : F.toPseudofunctor ⟶ F'.toPseudofunctor) :
    F ⟶ F' :=
  InducedBicategory.mkHom ⟨⟨σ, lBool_mem_equivalenceClass σ⟩⟩

/-- Parallel 1-cells of `Aut(LBool)` are isomorphic. -/
def autLBoolIso {F F' : AutEquiv LBool} (σ τ : F ⟶ F') : σ ≅ τ where
  hom := ⟨⟨PredicateSubbicategory.isoMk (lBoolModIso _ _)⟩⟩
  inv := ⟨⟨PredicateSubbicategory.isoMk (lBoolModIso _ _)⟩⟩
  hom_inv_id := autLBool_hom₂_eq _ _
  inv_hom_id := autLBool_hom₂_eq _ _

/-- `F_g`, the relabelling of `LBool` by `g : ℤ/2`, as an object of `Aut(LBool)`. -/
def swapAut (g : Z2) : AutEquiv LBool :=
  ⟨lBoolRelabel (z2ActBool g), lBoolRelabel_isEquivalence _ (z2ActBool_invol g)⟩

/-- The weak 2-functor `Π₂(ℤ/2) ⥤ᵖ Aut(LBool)`, `g ↦ F_g` (paths in the discrete group `ℤ/2` are
constant, so `ρ(γ)` is the unique transformation). -/
def swapRho : FundamentalTwoGroupoid Z2 ⥤ᵖ AutEquiv LBool where
  obj g := swapAut g.as
  map γ := autLBoolHom (lBoolTrans fun a => by
    change z2ActBool _ a.as.as = z2ActBool _ a.as.as
    rw [eq_of_path_z2 γ.as])
  map₂ _ := (autLBoolIso _ _).hom
  map₂_id := by intros; exact autLBool_hom₂_eq _ _
  map₂_comp := by intros; exact autLBool_hom₂_eq _ _
  mapId _ := autLBoolIso _ _
  mapComp _ _ := autLBoolIso _ _
  map₂_whisker_left := by intros; exact autLBool_hom₂_eq _ _
  map₂_whisker_right := by intros; exact autLBool_hom₂_eq _ _
  map₂_associator := by intros; exact autLBool_hom₂_eq _ _
  map₂_left_unitor := by intros; exact autLBool_hom₂_eq _ _
  map₂_right_unitor := by intros; exact autLBool_hom₂_eq _ _

/-- The action of the discrete group `ℤ/2` on the locally discrete bicategory on `Bool` in which
the generator swaps the two objects: `F_g` the relabelling by `g`, and `χ`, `ι`, `tensoratorPath`,
`ω`, `γ`, `δ` the unique cells; every law, HTA1 and HTA2 included, holds because 2-cells of `LBool`
are unique (a degenerate term: only `F_g` on objects carries content). Compare the source, p. 7.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points of group actions
on bicategories, Definition 3.6, p. 7. -/
def swapAction : GroupAction LBool Z2 where
  toPseudofunctor := swapRho
  tensorator g h := lBoolTrans fun a => z2ActBool_comp g h a.as.as
  tensorator_mem _ _ := lBool_mem_equivalenceClass _
  unitor := lBoolTrans fun a => (z2ActBool_one a.as.as).symm
  unitor_mem := lBool_mem_equivalenceClass _
  tensoratorPath _ _ := lBoolModIso _ _
  associativity _ _ _ _ := lBoolIso _ _
  leftUnitality _ _ := lBoolIso _ _
  rightUnitality _ _ := lBoolIso _ _
  tensoratorPath_track_left := by intros; exact lBool_hom₂_eq _ _
  tensoratorPath_track_right := by intros; exact lBool_hom₂_eq _ _
  associativity_naturality := by intros; exact lBool_hom₂_eq _ _
  leftUnitality_naturality := by intros; exact lBool_hom₂_eq _ _
  rightUnitality_naturality := by intros; exact lBool_hom₂_eq _ _
  tensoratorPath_trans := by intros; exact lBool_hom₂_eq _ _
  tensoratorPath_refl := by intros; exact lBool_hom₂_eq _ _
  associativity_path := by intros; exact lBool_hom₂_eq _ _
  leftUnitality_path := by intros; exact lBool_hom₂_eq _ _
  rightUnitality_path := by intros; exact lBool_hom₂_eq _ _
  associativity_assoc := by intros; exact lBool_hom₂_eq _ _
  associativity_unit := by intros; exact lBool_hom₂_eq _ _

/-- Identification and separation from the trivial action: in `swapAction` the generator of `ℤ/2`
sends the object `true` to `false`, so `F_gen` is not the identity. -/
theorem swapAction_gen :
    (actObj swapAction.toPseudofunctor z2Gen).obj ⟨⟨true⟩⟩ = ⟨⟨false⟩⟩ :=
  rfl

/-- On objects, `F_gen(F_gen(true)) = F_{gen·gen}(true)` (by `rfl`); the statement does not name
the tensorator. -/
theorem swapAction_first :
    (actObj swapAction.toPseudofunctor z2Gen).obj
        ((actObj swapAction.toPseudofunctor z2Gen).obj ⟨⟨true⟩⟩) =
      (actObj swapAction.toPseudofunctor (z2Gen * z2Gen)).obj ⟨⟨true⟩⟩ :=
  rfl

end SwapAction

section CubeAction

/-- Some `ω_{g,h,k}` at some object of the action `ρ` is not the only 2-cell with its source and
target: a condition that no action on a bicategory with unique 2-cells meets. -/
def OmegaNonthin {C : Type*} [Bicategory C] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [FundamentalTwoGroupoid.Coherent G] (ρ : GroupAction C G) : Prop :=
  ∃ (g h k : G) (c : C), ∃ η, η ≠ (ρ.associativity g h k c).hom

/-- The type underlying the one-object bicategory `B²(ℤ/2)`. -/
def B2Z2 : Type := Unit

/-- The bicategory `B²(ℤ/2)`: one object, one 1-cell, and the elements of `ℤ/2` as 2-cells, with
vertical composition the product of `ℤ/2`; whiskering leaves a 2-cell unchanged, and the
associator and unitors are identities. Declared as a definition and used as a local instance. -/
def b2z2Bicategory : Bicategory B2Z2 where
  Hom _ _ := SingleObj Z2
  id _ := SingleObj.star Z2
  comp _ _ := SingleObj.star Z2
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; exact (Category.comp_id _).symm.trans (Category.id_comp _).symm
  comp_whiskerLeft := by intros; exact (Category.comp_id _).symm.trans (Category.id_comp _).symm
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; exact (Category.comp_id _).symm.trans (Category.id_comp _).symm
  whiskerRight_comp := by intros; exact (Category.comp_id _).symm.trans (Category.id_comp _).symm
  whisker_assoc := by intros; exact (Category.comp_id _).symm.trans (Category.id_comp _).symm
  whisker_exchange := by intros; exact mul_comm (G := Z2) _ _
  pentagon := by intros; rfl
  triangle := by intros; rfl

attribute [local instance] b2z2Bicategory

/-- Equality in `ℤ/2` is decidable. -/
def instDecidableEqZ2 : DecidableEq Z2 := inferInstanceAs (DecidableEq (ZMod 2))

/-- The 2-cell of `B²(ℤ/2)` given by an element `z` of `ℤ/2`, as an isomorphism. -/
def b2z2Iso {a b : B2Z2} {f g : a ⟶ b} (z : Z2) : f ≅ g where
  hom := (z : Z2)
  inv := (z⁻¹ : Z2)
  hom_inv_id := inv_mul_cancel z
  inv_hom_id := mul_inv_cancel z

/-- A path in the discrete group `ℤ/2` with equal ends is the constant path. -/
theorem path_z2_eq_refl {g : Z2} (γ : Path g g) : γ = Path.refl g := by
  ext t
  have := PreconnectedSpace.constant inferInstance γ.continuous (x := t) (y := 0)
  rw [γ.source] at this
  exact this

/-- The normalised 3-cochain of `ℤ/2` with values in `ℤ/2`, the cube of the generator of
`H¹(ℤ/2; ℤ/2)`: the generator at `(gen, gen, gen)` and `1` elsewhere (that it is a 3-cocycle,
and that its class in `H³(ℤ/2; ℤ/2)` is not zero: not proved here). -/
def cubeCocycle (g h k : Z2) : Z2 := if g = z2Gen ∧ h = z2Gen ∧ k = z2Gen then z2Gen else 1

/-- A 3-cochain of `ℤ/2` with values in `ℤ/2` that is not a cocycle, trivial when the middle
argument is 1 (not normalised: value gen at (gen, gen, 1)): the generator at `(gen, gen, k)` for
every `k`, and `1` elsewhere. -/
def badCochain (g h _k : Z2) : Z2 := if g = z2Gen ∧ h = z2Gen then z2Gen else 1

local notation "ρ₀" => trivConstG B2Z2 Z2
local notation "χ₀" => GroupAction.tensorator (trivActionG B2Z2 Z2)

/-- The candidate `ω` of an action of `ℤ/2` on `B²(ℤ/2)` with every `F_g` the identity and `χ`,
`ι` identities: the 2-cell `ω g h k` at every object. -/
def twistAssoc (ω : Z2 → Z2 → Z2 → Z2) (g h k : Z2) (c : B2Z2) :
    (χ₀ g h).app ((actObj ρ₀ k).obj c) ≫ (χ₀ (g * h) k).app c ≫ eqToHom (by rw [mul_assoc]) ≅
      (actObj ρ₀ g).map ((χ₀ h k).app c) ≫ (χ₀ g (h * k)).app c :=
  b2z2Iso (ω g h k)

/-- HTA1 (the field `GroupAction.associativity_assoc`) for the data of `trivActionG B2Z2 Z2`
with `ω` replaced by `twistAssoc ω`. -/
def CubeHTA1 (ω : Z2 → Z2 → Z2 → Z2) : Prop :=
  ∀ (g h k l : Z2) (c : B2Z2),
    (χ₀ g h).app _ ◁ (χ₀ (g * h) k).app _ ◁ (χ₀ (g * h * k) l).app c ◁
        (eqToHomTransIso
          (congrArg (fun x => (actObj ρ₀ x).obj c) (mul_assoc (g * h) k l))
          (congrArg (fun x => (actObj ρ₀ x).obj c) (mul_assoc g h (k * l)))).hom ≫
      _ ◁ _ ◁ (α_ _ _ _).inv ≫ _ ◁ (α_ _ _ _).inv ≫
      _ ◁ (twistAssoc ω (g * h) k l c).hom ▷ _ ≫ _ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
      ((χ₀ g h).naturality ((χ₀ k l).app c)).inv ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ (twistAssoc ω g h (k * l) c).hom =
    (χ₀ g h).app _ ◁ (χ₀ (g * h) k).app _ ◁ (χ₀ (g * h * k) l).app c ◁
        (eqToHomTransIso
          (congrArg (fun x => (actObj ρ₀ (x * l)).obj c) (mul_assoc g h k))
          (congrArg (fun x => (actObj ρ₀ x).obj c)
            (by simp only [mul_assoc]))).hom ≫
      _ ◁ _ ◁ (α_ _ _ _).inv ≫
      _ ◁ _ ◁ (eqToHomConjIso (fun x => (χ₀ x l).app c) (mul_assoc g h k)).hom ▷ _ ≫
      _ ◁ _ ◁ (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
      (twistAssoc ω g h k ((actObj ρ₀ l).obj c)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ _ ◁ _ ◁ (eqToHomTransIso
          (congrArg (fun x => (actObj ρ₀ x).obj c) (mul_assoc g (h * k) l))
          (congrArg (fun x => (actObj ρ₀ (g * x)).obj c) (mul_assoc h k l))).hom ≫
      _ ◁ _ ◁ (α_ _ _ _).inv ≫ _ ◁ (α_ _ _ _).inv ≫
      _ ◁ (twistAssoc ω g (h * k) l c).hom ▷ _ ≫ _ ◁ (α_ _ _ _).hom ≫
      _ ◁ _ ◁ (eqToHomConjIso (fun x => (χ₀ g x).app c) (mul_assoc h k l)).hom ≫
      _ ◁ _ ◁ (mapEqToHomIso (actObj ρ₀ g)
        (congrArg (fun x => (actObj ρ₀ x).obj c) (mul_assoc h k l))).inv ▷ _ ≫
      _ ◁ (α_ _ _ _).inv ≫ _ ◁ ((actObj ρ₀ g).mapComp _ _).inv ▷ _ ≫
      (α_ _ _ _).inv ≫ ((actObj ρ₀ g).mapComp _ _).inv ▷ _ ≫
      (actObj ρ₀ g).map₂ (twistAssoc ω h k l c).hom ▷ _ ≫
      ((actObj ρ₀ g).mapComp _ _).hom ▷ _ ≫ (α_ _ _ _).hom

/-- The action of the discrete group `ℤ/2` on the bicategory `B²(ℤ/2)` (one object, one 1-cell,
2-cells `ℤ/2`) with every `F_g` the identity, `χ`, `ι`, `γ`, `δ` those of the trivial action, and
`ω_{g,h,k}` the 2-cell `cubeCocycle g h k`, which is not an identity at `(gen, gen, gen)`. Our
reading (not proved here): HTA1 is then the 3-cocycle identity for `ω`, and HTA2 its
normalisation. `B²(ℤ/2)` has non-unique 2-cells, so these laws are not met by uniqueness.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points of group actions
on bicategories, Definition 3.6, p. 7. -/
def cubeAction : GroupAction B2Z2 Z2 := by
  refine
  { toPseudofunctor := ρ₀
    tensorator := χ₀
    tensorator_mem := (trivActionG B2Z2 Z2).tensorator_mem
    unitor := (trivActionG B2Z2 Z2).unitor
    unitor_mem := (trivActionG B2Z2 Z2).unitor_mem
    tensoratorPath := (trivActionG B2Z2 Z2).tensoratorPath
    associativity := twistAssoc cubeCocycle
    leftUnitality := (trivActionG B2Z2 Z2).leftUnitality
    rightUnitality := (trivActionG B2Z2 Z2).rightUnitality
    tensoratorPath_track_left := (trivActionG B2Z2 Z2).tensoratorPath_track_left
    tensoratorPath_track_right := (trivActionG B2Z2 Z2).tensoratorPath_track_right
    associativity_naturality := ?_
    leftUnitality_naturality := (trivActionG B2Z2 Z2).leftUnitality_naturality
    rightUnitality_naturality := (trivActionG B2Z2 Z2).rightUnitality_naturality
    tensoratorPath_trans := (trivActionG B2Z2 Z2).tensoratorPath_trans
    tensoratorPath_refl := (trivActionG B2Z2 Z2).tensoratorPath_refl
    associativity_path := ?_
    leftUnitality_path := (trivActionG B2Z2 Z2).leftUnitality_path
    rightUnitality_path := (trivActionG B2Z2 Z2).rightUnitality_path
    associativity_assoc := ?_
    associativity_unit := ?_ }
  · intro g h k c c' f
    cases c; cases c'; cases f
    revert g h k
    refine @of_decide_eq_true _ (@Fintype.decidableForallFintype Z2 _ (fun _ =>
      @Fintype.decidableForallFintype Z2 _ (fun _ => @Fintype.decidableForallFintype Z2 _
        (fun _ => instDecidableEqZ2 _ _) _) _) _) ?_
    decide +kernel
  · intro g g' h h' k k' γ δ ε c
    obtain rfl := eq_of_path_z2 γ
    obtain rfl := eq_of_path_z2 δ
    obtain rfl := eq_of_path_z2 ε
    obtain rfl := path_z2_eq_refl γ
    obtain rfl := path_z2_eq_refl δ
    obtain rfl := path_z2_eq_refl ε
    cases c
    revert g h k
    refine @of_decide_eq_true _ (@Fintype.decidableForallFintype Z2 _ (fun _ =>
      @Fintype.decidableForallFintype Z2 _ (fun _ => @Fintype.decidableForallFintype Z2 _
        (fun _ => instDecidableEqZ2 _ _) _) _) _) ?_
    decide +kernel
  · intro g h k l c
    cases c
    revert g h k l
    refine @of_decide_eq_true _ (@Fintype.decidableForallFintype Z2 _ (fun _ =>
      @Fintype.decidableForallFintype Z2 _ (fun _ => @Fintype.decidableForallFintype Z2 _
        (fun _ => @Fintype.decidableForallFintype Z2 _ (fun _ => instDecidableEqZ2 _ _) _) _) _)
      _) ?_
    decide +kernel
  · intro g h c
    cases c
    revert g h
    refine @of_decide_eq_true _ (@Fintype.decidableForallFintype Z2 _ (fun _ =>
      @Fintype.decidableForallFintype Z2 _ (fun _ => instDecidableEqZ2 _ _) _) _) ?_
    decide +kernel

/-- Identification of `cubeAction`: every `F_g` is the identity of `B²(ℤ/2)`, and `ω_{g,h,k}` at
the object is the element `cubeCocycle g h k` of `ℤ/2`. -/
theorem cubeAction_id (g h k : Z2) :
    cubeAction.toPseudofunctor = ρ₀ ∧
      ((cubeAction.associativity g h k ()).hom : Z2) = cubeCocycle g h k :=
  ⟨rfl, rfl⟩

/-- HTA1 holds for the cube 3-cocycle: `CubeHTA1 cubeCocycle`, checked at every `(g, h, k, l)`
(the field `associativity_assoc` of `cubeAction` copied as a predicate; that it is this field is not proved here). -/
theorem cubeAction_hta1 : CubeHTA1 cubeCocycle := by
  intro g h k l c
  cases c
  revert g h k l
  refine @of_decide_eq_true _ (@Fintype.decidableForallFintype Z2 _ (fun _ =>
    @Fintype.decidableForallFintype Z2 _ (fun _ => @Fintype.decidableForallFintype Z2 _
      (fun _ => @Fintype.decidableForallFintype Z2 _ (fun _ => instDecidableEqZ2 _ _) _) _) _)
    _) ?_
  decide +kernel

/-- HTA1 constrains `ω` at the model: with every other datum of `cubeAction` kept, the 3-cochain
`badCochain` (trivial when the middle argument is 1; not normalised: value gen at (gen, gen, 1))
fails the predicate `CubeHTA1` (at `(gen, gen, 1, 1)`), the field HTA1 copied as a predicate
(the match with the field is not proved here). -/
theorem cubeAction_first : ¬ CubeHTA1 badCochain := fun h => by
  have h' := h z2Gen z2Gen 1 1 ()
  revert h'
  exact @of_decide_eq_true _ (@instDecidableNot _ (instDecidableEqZ2 _ _)) (by decide +kernel)

/-- Separation: `ω_{gen,gen,gen}` of `cubeAction` is not the only 2-cell with its source and
target (the element `1` of `ℤ/2` is another). The trivial action on B²(ℤ/2) meets it too
(`omegaNonthin_trivActionG`): this tests the bicategory, not `ω`; see `cubeAction_sep_triv`. -/
theorem cubeAction_sep : OmegaNonthin cubeAction :=
  ⟨z2Gen, z2Gen, z2Gen, (), (1 : Z2), fun h =>
    absurd (show (1 : Z2) = cubeCocycle z2Gen z2Gen z2Gen from
      h.trans (cubeAction_id z2Gen z2Gen z2Gen).2) (by decide)⟩

/-- An action on a bicategory whose parallel 2-cells are unique does not meet `OmegaNonthin`. -/
theorem not_omegaNonthin_of_subsingleton {C : Type*} [Bicategory C] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [FundamentalTwoGroupoid.Coherent G]
    (ρ : GroupAction C G) (hs : ∀ {a b : C} (f g : a ⟶ b), Subsingleton (f ⟶ g)) :
    ¬ OmegaNonthin ρ :=
  fun ⟨_, _, _, _, _, hη⟩ => hη ((hs _ _).elim _ _)

/-- The separation `OmegaNonthin` fails at the degenerate term `swapAction`: its 2-cells are
unique. -/
theorem not_omegaNonthin_swapAction : ¬ OmegaNonthin swapAction :=
  not_omegaNonthin_of_subsingleton swapAction fun _ _ => ⟨fun η η' => lBool_hom₂_eq η η'⟩

/-- The trivial action of `ℤ/2` on `B²(ℤ/2)` meets `OmegaNonthin` too: the generator of `ℤ/2` is a
2-cell other than its `ω_{1,1,1}`; so `OmegaNonthin` does not separate `cubeAction` from it. -/
theorem omegaNonthin_trivActionG : OmegaNonthin (trivActionG B2Z2 Z2) :=
  ⟨1, 1, 1, (), (z2Gen : Z2), fun h => by
    revert h
    exact @of_decide_eq_true _ (@instDecidableNot _ (instDecidableEqZ2 _ _)) (by decide +kernel)⟩

/-- Separation from the trivial action on `B²(ℤ/2)`: `ω_{gen,gen,gen}` of `cubeAction` is not the
identity 2-cell. This compares one coordinate of `ω` and is not an invariant: that the class of
`ω` in `H³(ℤ/2; ℤ/2)` is not zero is argued, not proved here. -/
theorem cubeAction_sep_triv : (cubeAction.associativity z2Gen z2Gen z2Gen ()).hom ≠ 𝟙 _ :=
  fun h => absurd (show cubeCocycle z2Gen z2Gen z2Gen = (1 : Z2) from
    (cubeAction_id z2Gen z2Gen z2Gen).2.symm.trans h) (by decide)

/-- The separation `cubeAction_sep_triv` fails at the trivial action on `B²(ℤ/2)`: there
`ω_{gen,gen,gen}` is the identity 2-cell. -/
theorem trivActionG_associativity_eq_id :
    ((trivActionG B2Z2 Z2).associativity z2Gen z2Gen z2Gen ()).hom = 𝟙 _ :=
  @of_decide_eq_true _ (instDecidableEqZ2 _ _) (by decide +kernel)

end CubeAction

/-- Identification of `boolSwapFixedPoint`: its object is `Discrete Bool` and `Θ_gen` swaps the
two objects. -/
theorem boolSwapFixedPoint_id :
    boolSwapFixedPoint.obj = DBool ∧
      (boolSwapFixedPoint.θ z2Gen).toFunctor.obj ⟨true⟩ = ⟨false⟩ :=
  ⟨rfl, rfl⟩

/-- The field `θ_mem` at the generator; holds of every term; not evidence. -/
theorem boolSwapFixedPoint_θ_mem :
    (equivalenceClass Cat.{0, 0}).mem (boolSwapFixedPoint.θ z2Gen) :=
  boolSwapFixedPoint.θ_mem z2Gen

/-- The 2-cocycle of `ℤ/2` with values in `ℤ/2` of the extension `ℤ/4`. -/
def cz (g h : Z2) : Z2 := if g = z2Gen ∧ h = z2Gen then z2Gen else 1

/-- The central natural automorphism of the identity of `B(ℤ/2)` with component `z`. -/
def centralIso (z : Z2) : (𝟙 BZ2 : BZ2 ⟶ BZ2) ≅ 𝟙 BZ2 where
  hom := ⟨{ app := fun _ => (z : Z2), naturality := fun _ _ f => mul_comm (G := Z2) z f }⟩
  inv := ⟨{ app := fun _ => (z⁻¹ : Z2), naturality := fun _ _ f => mul_comm (G := Z2) z⁻¹ f }⟩
  hom_inv_id := by ext; exact inv_mul_cancel z
  inv_hom_id := by ext; exact mul_inv_cancel z

/-- A homotopy fixed point of the trivial `ℤ/2`-action on `Cat` (Example 3.16) at `B(ℤ/2)` with
every `Θ_g` the identity functor and `Π_{g,h}` the central automorphism with component `cz g h`,
the 2-cocycle of the extension `ℤ/4` (our reading: condition (3.18) is then the cocycle identity,
and under (3.27) the term is a pseudofunctor `B(ℤ/2) ⥤ Cat` whose compositor is not an identity).
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points of group actions
on bicategories, Example 3.16, p. 13. -/
noncomputable def twistedFixedPoint : (trivActionG Cat.{0, 0} Z2).HomotopyFixedPoint := by
  refine
  { obj := BZ2
    θ := fun _ => 𝟙 BZ2
    θ_mem := fun _ => (equivalenceClass _).id_mem _
    θPath := fun _ => Iso.refl _
    θPath_track := ?_
    θPath_refl := ?_
    θPath_trans := ?_
    θMul := fun g h => λ_ _ ≪≫ λ_ _ ≪≫ centralIso (cz g h)
    θOne := Iso.refl _
    θMul_path := ?_
    θMul_assoc := ?_
    θMul_one_left := ?_
    θMul_one_right := ?_ }
  · intros; ext x; rfl
  · intros; ext x; rfl
  · intros; ext x; rfl
  · intro g g' h h' γ δ
    obtain rfl := eq_of_path_z2 γ
    obtain rfl := eq_of_path_z2 δ
    ext x
    rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;> rfl
  · intro g h k
    ext x
    rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;>
      rcases z2_cases k with rfl | rfl <;> rfl
  · intro g; ext x; rcases z2_cases g with rfl | rfl <;> rfl
  · intro g; ext x; rcases z2_cases g with rfl | rfl <;> rfl

/-- Identification of `twistedFixedPoint`: its object is `B(ℤ/2)`, every `Θ_g` is the identity
functor, and `Π_{gen,gen}` has component the generator. -/
theorem twistedFixedPoint_id :
    twistedFixedPoint.obj = BZ2 ∧ twistedFixedPoint.θ z2Gen = 𝟙 BZ2 ∧
      ((twistedFixedPoint.θMul z2Gen z2Gen).hom.toNatTrans.app (SingleObj.star Z2) : Z2) =
        z2Gen :=
  ⟨rfl, rfl, rfl⟩

/-- Holds of every term of the type (`Iso.hom` is invertible); not evidence. -/
theorem twistedFixedPoint_θMul_isIso : IsIso (twistedFixedPoint.θMul z2Gen z2Gen).hom :=
  inferInstance

/-- `Θ_g = 𝟙` at `B(ℤ/2)`, typed as a `Θ` of a fixed point of the trivial action. -/
def bz2Theta (g : Z2) : BZ2 ⟶ (actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).obj BZ2 :=
  𝟙 BZ2

/-- The candidate `Π` at `B(ℤ/2)` with every `Θ_g` the identity: the central automorphism with
component `P g h`. -/
def bz2Pi (P : Z2 → Z2 → Z2) (g h : Z2) :
    bz2Theta g ≫ (actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).map (bz2Theta h) ≫
      ((trivActionG Cat.{0, 0} Z2).tensorator g h).app BZ2 ≅ bz2Theta (g * h) :=
  λ_ _ ≪≫ λ_ _ ≪≫ centralIso (P g h)

/-- The coherence (3.18) (the field `θMul_assoc`) for the data `Θ = 𝟙`, `Π = bz2Pi P` at
`B(ℤ/2)` of the trivial `ℤ/2`-action on `Cat`. -/
def PiAssocLaw (P : Z2 → Z2 → Z2) : Prop :=
  ∀ g h k : Z2,
    bz2Theta g ◁ (actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).map (bz2Theta h) ◁
        ((α_ _ _ _).inv ≫
        (((trivActionG Cat.{0, 0} Z2).tensorator g h).naturality (bz2Theta k)).hom ▷ _ ≫
        (α_ _ _ _).hom) ≫
      bz2Theta g ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (bz2Pi P g h).hom ▷ _ ≫
      bz2Theta (g * h) ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (bz2Pi P (g * h) k).hom ▷ _ ≫
      (eqToHomTransportIso bz2Theta (mul_assoc g h k)).hom =
    bz2Theta g ◁ (actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).map (bz2Theta h) ◁
        ((actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).map
            ((actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor h).map (bz2Theta k)) ◁
          ((trivActionG Cat.{0, 0} Z2).associativity g h k BZ2).hom ≫ (α_ _ _ _).inv ≫
          ((actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).mapComp _ _).inv ▷ _) ≫
      bz2Theta g ◁ (α_ _ _ _).inv ≫
      bz2Theta g ◁ ((actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).mapComp _ _).inv ▷ _ ≫
      bz2Theta g ◁ (actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).map₂
        (bz2Pi P h k).hom ▷ _ ≫ (bz2Pi P g (h * k)).hom

/-- The field (3.18) of `twistedFixedPoint`, read as `PiAssocLaw cz` (a projection; it ties the
predicate to the field so that `twistedFixedPoint_first` reads as a statement about (3.18)). -/
theorem twistedFixedPoint_piAssocLaw : PiAssocLaw cz := twistedFixedPoint.θMul_assoc

/-- (3.18) constrains `Π` at the model: this non-cocycle (component the generator exactly when
`g` is the generator) fails the predicate `PiAssocLaw`, which `twistedFixedPoint_piAssocLaw` ties
to the field (3.18) for `Θ = 𝟙` at `B(ℤ/2)`; the law fails at `g = h = k = gen`. -/
theorem twistedFixedPoint_first : ¬ PiAssocLaw (fun g _ => if g = z2Gen then z2Gen else 1) :=
  fun h => by
    have h' := congrArg (fun η => η.toNatTrans.app (SingleObj.star Z2)) (h z2Gen z2Gen z2Gen)
    revert h'
    exact @of_decide_eq_true _ (@instDecidableNot _ (instDecidableEqZ2 _ _)) (by decide +kernel)

/-- Separation from the constant fixed point `trivHfp Z2 BZ2` on record: there `Π_{gen,gen}` has
component `1`, here the generator. This compares one coordinate of `Π` and is not an invariant:
inequivalence with `trivHfp Z2 BZ2` is argued (the class of `cz` in H²(ℤ/2; ℤ/2) is not zero)
but not proved here; `twistedFixedPoint_no_hom_id` below excludes 1-morphisms over the identity. -/
theorem twistedFixedPoint_sep :
    ((twistedFixedPoint.θMul z2Gen z2Gen).hom.toNatTrans.app (SingleObj.star Z2) : Z2) ≠
      ((trivHfp Z2 BZ2).θMul z2Gen z2Gen).hom.toNatTrans.app (SingleObj.star Z2) := by
  change z2Gen ≠ (1 : Z2)
  decide

/-- The condition (3.23) (the field `Hom.m_mul`) on data `(f, m)` between homotopy fixed points of
the trivial `ℤ/2`-action on `Cat`. -/
def HomMulLaw {x y : (trivActionG Cat.{0, 0} Z2).HomotopyFixedPoint} (f : x.obj ⟶ y.obj)
    (m : ∀ g : Z2, f ≫ y.θ g ≅
      x.θ g ≫ (actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).map f) : Prop :=
  ∀ g h : Z2, f ◁ (y.θMul g h).hom ≫ (m (g * h)).hom =
    (α_ _ _ _).inv ≫ (m g).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      x.θ g ◁ ((α_ _ _ _).inv ≫
        ((actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).mapComp f (y.θ h)).inv ▷ _ ≫
        (actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).map₂ (m h).hom ▷ _ ≫
        ((actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).mapComp (x.θ h) _).hom ▷ _ ≫
        (α_ _ _ _).hom ≫
        (actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).map (x.θ h) ◁
          (((trivActionG Cat.{0, 0} Z2).tensorator g h).naturality f).hom ≫
        (α_ _ _ _).inv) ≫
      (α_ _ _ _).inv ≫
        (x.θMul g h).hom ▷ (actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor (g * h)).map f

/-- Tie of `HomMulLaw` to the field `Hom.m_mul` (a projection; holds of every 1-morphism between
these fixed points), so that `not_homMulLaw_boolBadM` reads as a statement about the field. -/
theorem boolParityHom_homMulLaw : HomMulLaw boolParityHom.f boolParityHom.m :=
  boolParityHom.m_mul

/-- (3.23) at `(1, 1)` and `(gen, gen)`, at the object `true`, for data over `boolToStar` with
components `c g b`, forces `c gen true = c gen false` (checked over all sixteen `c`). -/
theorem homMulLaw_bz2Iso_comp_eq (c : Z2 → Bool → Z2)
    (h : HomMulLaw (x := boolSwapFixedPoint) (y := trivHfp Z2 BZ2) boolToStar
      (fun g => bz2Iso (fun _ => rfl) (fun _ => rfl) (c g))) :
    c z2Gen true = c z2Gen false := by
  have h1 := congrArg (fun η => η.toNatTrans.app (⟨true⟩ : Discrete Bool)) (h 1 1)
  have h2 := congrArg (fun η => η.toNatTrans.app (⟨true⟩ : Discrete Bool)) (h z2Gen z2Gen)
  clear h
  revert h1 h2
  revert c
  refine @of_decide_eq_true _ (@Fintype.decidableForallFintype _ _ (fun _ =>
    @forall_prop_decidable _ _ (instDecidableEqZ2 _ _) (fun _ =>
      @forall_prop_decidable _ _ (instDecidableEqZ2 _ _) (fun _ => instDecidableEqZ2 _ _))) _) ?_
  decide +kernel

/-- (3.23) at the model forces `m_gen` to have equal components: for any data `m` over
`boolToStar` obeying `HomMulLaw`, the components of `m_gen` at `true` and `false` agree (since
`Θ_gen` swaps the two objects). -/
theorem boolParityHom_first
    (m : ∀ g : Z2, boolToStar ≫ (trivHfp Z2 BZ2).θ g ≅ boolSwapFixedPoint.θ g ≫
      (actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).map boolToStar)
    (h : HomMulLaw (x := boolSwapFixedPoint) (y := trivHfp Z2 BZ2) boolToStar m) :
    bz2Comp (m z2Gen).hom true = bz2Comp (m z2Gen).hom false := by
  have hm : m = fun g => bz2Iso (fun _ => rfl) (fun _ => rfl) (fun b => bz2Comp (m g).hom b) := by
    funext g
    ext ⟨b⟩
    rfl
  rw [hm] at h
  exact homMulLaw_bz2Iso_comp_eq _ h

/-- Data over `boolToStar` with `m_gen` of component the generator at `true` and `1` at `false`. -/
noncomputable def boolBadM (g : Z2) : boolToStar ≫ (trivHfp Z2 BZ2).θ g ≅
    boolSwapFixedPoint.θ g ≫
      (actObj (trivActionG Cat.{0, 0} Z2).toPseudofunctor g).map boolToStar :=
  bz2Iso (fun _ => rfl) (fun _ => rfl) (fun b => if g = 1 then 1 else if b then z2Gen else 1)

/-- Separation: (3.23) constrains the data of `boolParityHom`; over the same functor, `m_gen` with
components the generator and `1` violates it. -/
theorem not_homMulLaw_boolBadM :
    ¬ HomMulLaw (x := boolSwapFixedPoint) (y := trivHfp Z2 BZ2) boolToStar boolBadM := fun h => by
  have := congrArg (fun η => bz2Comp η true) (h z2Gen z2Gen)
  change (1 : Z2) = z2Gen at this
  exact absurd this (by decide)

/-- Separation on the structure: no 1-morphism of homotopy fixed points from `boolSwapFixedPoint`
to `trivHfp Z2 BZ2` lies over `boolToStar` with `m = boolBadM`. -/
theorem not_hom_boolBadM :
    ¬ ∃ φ : GroupAction.HomotopyFixedPoint.Hom boolSwapFixedPoint (trivHfp Z2 BZ2),
      φ.f = boolToStar ∧ HEq φ.m boolBadM := by
  rintro ⟨⟨f, m, _, _, m_mul⟩, hf, hm⟩
  change f = boolToStar at hf
  subst hf
  obtain rfl := eq_of_heq hm
  exact not_homMulLaw_boolBadM m_mul

/-- The isomorphism of endofunctors of `B(ℤ/2)` acting as the identity on morphisms, with
component `z`. -/
def bz2EndIso {F G : BZ2 ⟶ BZ2} (hF : ∀ {a a'} (φ : a ⟶ a'), F.toFunctor.map φ = φ)
    (hG : ∀ {a a'} (φ : a ⟶ a'), G.toFunctor.map φ = φ) (z : Z2) : F ≅ G where
  hom := ⟨{ app := fun _ => (z : Z2)
            naturality := fun _ _ φ => by
              erw [hF, hG]
              exact mul_comm (G := Z2) z φ }⟩
  inv := ⟨{ app := fun _ => (z⁻¹ : Z2)
            naturality := fun _ _ φ => by
              erw [hF, hG]
              exact mul_comm (G := Z2) z⁻¹ φ }⟩
  hom_inv_id := by
    ext a; exact inv_mul_cancel z
  inv_hom_id := by
    ext a; exact mul_inv_cancel z

/-- (3.23) at `(1, 1)` and `(gen, gen)` fails for every datum over `𝟙 B(ℤ/2)` from
`twistedFixedPoint` to `trivHfp Z2 BZ2` (checked over all four `c`). -/
theorem not_homMulLaw_twisted (c : Z2 → Z2) :
    ¬ HomMulLaw (x := twistedFixedPoint) (y := trivHfp Z2 BZ2) (𝟙 BZ2)
      (fun g => bz2EndIso (fun _ => rfl) (fun _ => rfl) (c g)) := fun h => by
  have h1 := congrArg (fun η => η.toNatTrans.app (SingleObj.star Z2)) (h 1 1)
  have h2 := congrArg (fun η => η.toNatTrans.app (SingleObj.star Z2)) (h z2Gen z2Gen)
  clear h
  revert h1 h2
  revert c
  refine @of_decide_eq_true _ (@Fintype.decidableForallFintype _ _ (fun _ =>
    @forall_prop_decidable _ _ (instDecidableEqZ2 _ _) (fun _ =>
      @instDecidableNot _ (instDecidableEqZ2 _ _))) _) ?_
  decide +kernel

/-- No 1-morphism from `twistedFixedPoint` to the constant fixed point `trivHfp Z2 BZ2` lies over
the identity of `B(ℤ/2)`: (3.23) at `(1, 1)` and (3.23) at `(gen, gen)` cannot both hold. -/
theorem twistedFixedPoint_no_hom_id :
    ¬ ∃ φ : GroupAction.HomotopyFixedPoint.Hom twistedFixedPoint (trivHfp Z2 BZ2),
      φ.f = 𝟙 BZ2 := by
  rintro ⟨⟨f, m, _, _, m_mul⟩, hf⟩
  change f = 𝟙 BZ2 at hf
  subst hf
  have hm : m = fun g => bz2EndIso (fun _ => rfl) (fun _ => rfl)
      ((m g).hom.toNatTrans.app (SingleObj.star Z2)) := by
    funext g
    ext a
    rfl
  have h : HomMulLaw (x := twistedFixedPoint) (y := trivHfp Z2 BZ2) (𝟙 BZ2) m := m_mul
  rw [hm] at h
  exact not_homMulLaw_twisted _ h

end BicategoryHomotopyFixedPointModels
