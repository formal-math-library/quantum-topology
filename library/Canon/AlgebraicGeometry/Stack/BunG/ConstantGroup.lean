import Canon.AlgebraicGeometry.Stack.BunG
import Canon.ClassicalLanglands.Bun
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Torsors under a constant group scheme

Let `G` be a group scheme over `S` and `X` a scheme over `S`. The families of bundles on `X` under
the constant group scheme `X ×_S G` are torsors on which the group acts on the left. The same
schemes are torsors under `G`, which acts on the right: `x g = g⁻¹ x`. So the notions for these
torsors, such as associated bundles, apply to them.

## Main definitions

* `ComplementaryLemmas.ConstantGroup.toSchemeTorsor`: a torsor under `X ×_S G` as a torsor under `G`.
* `ComplementaryLemmas.ConstantGroup.toBun`: a family of bundles as a family of torsors under `G`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

namespace ComplementaryLemmas.ConstantGroup

attribute [local instance] Over.grpObjMkPullbackSnd

variable {X S G : Scheme.{u}} (p : X ⟶ S) (f : G ⟶ S)

/-- A map to `G` over `S` from a scheme `Z` over `X`, as a map to `X ×_S G` over `X`. -/
def point {Z : Over X} (g : (Over.map p).obj Z ⟶ Over.mk f) : Z ⟶ Over.mk (pullback.snd f p) :=
  Over.homMk (pullback.lift g.left Z.hom (Over.w g)) (pullback.lift_snd _ _ _)

theorem point_eq {Z : Over X} (g : (Over.map p).obj Z ⟶ Over.mk f) :
    point p f g = (Over.mapPullbackAdj p).homEquiv Z (Over.mk f) g := by
  rw [Adjunction.homEquiv_unit]
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · refine (pullback.lift_fst _ _ _).trans ?_
    symm
    refine (Category.assoc _ _ _).trans ((congrArg _ (pullback.lift_fst _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_)
    exact Category.id_comp _
  · refine (pullback.lift_snd _ _ _).trans ?_
    symm
    refine (Category.assoc _ _ _).trans ((congrArg _ (pullback.lift_snd _ _ _)).trans ?_)
    exact pullback.lift_snd _ _ _

theorem comp_point {Z Z' : Over X} (h : Z' ⟶ Z) (g : (Over.map p).obj Z ⟶ Over.mk f) :
    h ≫ point p f g = point p f ((Over.map p).map h ≫ g) := by
  rw [point_eq, point_eq, Adjunction.homEquiv_naturality_left]

variable [GrpObj (Over.mk f)]

open scoped Obj in
theorem point_mul {Z : Over X} (g h : (Over.map p).obj Z ⟶ Over.mk f) :
    point p f (g * h) = point p f g * point p f h := by
  rw [point_eq, point_eq, point_eq, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Adjunction.homEquiv_unit, Functor.map_mul, MonObj.comp_mul]
  rfl

open scoped Obj in
theorem point_one {Z : Over X} :
    point p f (1 : (Over.map p).obj Z ⟶ Over.mk f) = 1 := by
  rw [point_eq, Adjunction.homEquiv_unit, Functor.map_one, MonObj.comp_one]
  rfl

section Action

variable (P : Over X)

/-- A property of the maps over `S` to `P` that holds for the maps over `X` holds for all. -/
theorem map_induction {motive : ∀ T : Over S, (T ⟶ (Over.map p).obj P) → Prop}
    (h : ∀ (Z : Over X) (x : Z ⟶ P), motive ((Over.map p).obj Z) ((Over.map p).map x))
    {T : Over S} (x : T ⟶ (Over.map p).obj P) : motive T x := by
  have key : ∀ {T : Scheme.{u}} (t : T ⟶ S) (x : T ⟶ P.left) (hx : (x ≫ P.hom) ≫ p = t),
      motive (Over.mk t) (Over.homMk x ((Category.assoc _ _ _).symm.trans hx)) := by
    rintro T _ x rfl
    exact h (Over.mk (x ≫ P.hom)) (Over.homMk x)
  exact key T.hom x.left ((Category.assoc _ _ _).trans (Over.w x))

/-- The scheme `P ×_S G` over `X`. -/
abbrev pairs : Over X :=
  Over.mk ((fst ((Over.map p).obj P) (Over.mk f)).left ≫ P.hom)

/-- The scheme `P ×_S G` over `S`. -/
def pairsIso : (Over.map p).obj P ⊗ Over.mk f ≅ (Over.map p).obj (pairs p f P) :=
  Over.isoMk (Iso.refl _) (by simp)

/-- The projection of `P ×_S G` to `P`, over `X`. -/
def pairsFst : pairs p f P ⟶ P :=
  Over.homMk (fst ((Over.map p).obj P) (Over.mk f)).left

variable [ModObj (Over.mk (pullback.snd f p)) P]

/-- The right action of `G` on `P`: `x g` is `g⁻¹ x`. -/
def rightAct : (Over.map p).obj P ⊗ Over.mk f ⟶ (Over.map p).obj P :=
  (pairsIso p f P).hom ≫ (Over.map p).map
    ((point p f ((pairsIso p f P).inv ≫ snd _ _))⁻¹ • pairsFst p f P)

theorem lift_rightAct {Z : Over X} (x : Z ⟶ P) (g : (Over.map p).obj Z ⟶ Over.mk f) :
    lift ((Over.map p).map x) g ≫ rightAct p f P = (Over.map p).map ((point p f g)⁻¹ • x) := by
  have e : (lift ((Over.map p).map x) g).left ≫ (fst ((Over.map p).obj P) (Over.mk f)).left =
      x.left := by
    rw [← Over.comp_left, lift_fst, Over.map_map_left]
  let h : Z ⟶ pairs p f P := Over.homMk (lift ((Over.map p).map x) g).left
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.hom) e).trans (Over.w x)))
  have hh : lift ((Over.map p).map x) g ≫ (pairsIso p f P).hom = (Over.map p).map h :=
    Over.OverMorphism.ext (Category.comp_id _)
  have hx : h ≫ pairsFst p f P = x := Over.OverMorphism.ext e
  rw [rightAct, reassoc_of% hh, ← Functor.map_comp, ModObj.comp_smul, GrpObj.comp_inv, comp_point,
    ← reassoc_of% hh, Iso.hom_inv_id_assoc, lift_snd, hx]

/-- The right action of `G` on a scheme `P` over `X` with an action of `X × G` on the left. -/
def rightAction : GrpObj.RightAction (Over.mk f) ((Over.map p).obj P) :=
  .ofPoints (rightAct p f P)
    (fun {T} x => by
      induction x using map_induction with
      | h Z x => rw [lift_rightAct, point_one, inv_one, one_smul])
    (fun {T} x => by
      induction x using map_induction with
      | h Z x =>
        intro g h
        rw [lift_rightAct, lift_rightAct, lift_rightAct, point_mul, mul_inv_rev, mul_smul])

end Action

section Torsor

/-- A commutative square with exactly one fill-in for each pair of maps is cartesian. -/
theorem isPullback_of_existsUnique {C : Type*} [Category C] {W A B D : C} {a : W ⟶ A} {b : W ⟶ B}
    {c : A ⟶ D} {d : B ⟶ D} (w : a ≫ c = b ≫ d)
    (h : ∀ {T : C} (s : T ⟶ A) (t : T ⟶ B), s ≫ c = t ≫ d → ∃! l : T ⟶ W, l ≫ a = s ∧ l ≫ b = t) :
    IsPullback a b c d := by
  choose l hl hu using fun {T : C} (s : T ⟶ A) (t : T ⟶ B) (e : s ≫ c = t ≫ d) => h s t e
  exact ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => l s.fst s.snd s.condition)
    (fun s => (hl _ _ _).1) (fun s => (hl _ _ _).2) fun s m h₁ h₂ => hu _ _ _ m ⟨h₁, h₂⟩⟩⟩

variable {Y : Over X} (P : Scheme.Torsor (Over.mk (pullback.snd f p)) Y)

/-- The group acts simply transitively on the fibres, on points. -/
theorem existsUnique_smul_eq {Z : Over X} (u v : Z ⟶ P.tot) (h : u ≫ P.proj = v ≫ P.proj) :
    ∃! g : Z ⟶ Over.mk (pullback.snd f p), g • v = u := by
  have := P.isIso_act
  have hP : IsPullback (ModObj.smul (M := Over.mk (pullback.snd f p)) (X := P.tot)) (snd _ P.tot)
      P.proj P.proj :=
    .of_iso_pullback ⟨P.smul_proj⟩ (asIso (pullback.lift _ _ P.smul_proj)) (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _)
  refine ⟨hP.lift u v h ≫ fst _ _, ?_, fun g hg => ?_⟩
  · have e : lift (hP.lift u v h ≫ fst _ _) v = hP.lift u v h :=
      CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _)
        ((lift_snd _ _).trans (hP.lift_snd _ _ _).symm)
    exact (Hom.smul_def _ _ _).trans ((congrArg (· ≫ _) e).trans (hP.lift_fst _ _ _))
  · have e : lift g v = hP.lift u v h := hP.hom_ext
      (((Hom.smul_def _ _ _).symm.trans hg).trans (hP.lift_fst _ _ _).symm)
      ((lift_snd _ _).trans (hP.lift_snd _ _ _).symm)
    rw [← e, lift_fst]

/-- The left action preserves the fibres, on points. -/
theorem smul_comp_proj {Z : Over X} (g : Z ⟶ Over.mk (pullback.snd f p)) (x : Z ⟶ P.tot) :
    (g • x) ≫ P.proj = x ≫ P.proj := by
  rw [Hom.smul_def, Category.assoc, P.smul_proj, lift_snd_assoc]

/-- The right action preserves the fibres. -/
theorem rightAct_proj :
    rightAct p f P.tot ≫ (Over.map p).map P.proj = fst _ _ ≫ (Over.map p).map P.proj := by
  have h : ∀ {T : Over S} (x : T ⟶ (Over.map p).obj P.tot) (g : T ⟶ Over.mk f),
      lift x g ≫ rightAct p f P.tot ≫ (Over.map p).map P.proj = x ≫ (Over.map p).map P.proj := by
    intro T x
    induction x using map_induction with
    | h Z x =>
      intro g
      rw [← Category.assoc, lift_rightAct, ← Functor.map_comp, ← Functor.map_comp, smul_comp_proj]
  rw [← h (fst _ _) (snd _ _), lift_fst_snd, Category.id_comp]

/-- The square of the right action over the base of the torsor is cartesian. -/
theorem isPullback_rightAct :
    IsPullback (rightAct p f P.tot) (fst _ (Over.mk f)) ((Over.map p).map P.proj)
      ((Over.map p).map P.proj) := by
  refine isPullback_of_existsUnique (rightAct_proj p f P) ?_
  intro T s t
  induction t using map_induction with
  | h Z v =>
    intro hs
    obtain ⟨u, rfl⟩ : ∃ u : Z ⟶ P.tot, s = (Over.map p).map u := by
      refine ⟨Over.homMk s.left ?_, rfl⟩
      have := congrArg Over.Hom.left hs
      simp only [Over.comp_left, Over.map_map_left] at this
      rw [← Over.w P.proj, ← Category.assoc, this, Category.assoc, Over.w P.proj, Over.w v]
    have map_inj {A B : Over X} {a b : A ⟶ B} (h : (Over.map p).map a = (Over.map p).map b) :
        a = b := by
      have h' := congrArg Over.Hom.left h
      exact Over.OverMorphism.ext h'
    have huv : u ≫ P.proj = v ≫ P.proj := by
      rw [← Functor.map_comp, ← Functor.map_comp] at hs
      exact map_inj hs
    obtain ⟨g, hg, hu⟩ := existsUnique_smul_eq p f P u v huv
    let c := ((Over.mapPullbackAdj p).homEquiv Z (Over.mk f)).symm
      (g⁻¹ : Z ⟶ Over.mk (pullback.snd f p))
    have hc : point p f c = g⁻¹ := by rw [point_eq, Equiv.apply_symm_apply]
    refine ⟨lift ((Over.map p).map v) c, ⟨?_, lift_fst _ _⟩, fun l hl => ?_⟩
    · rw [lift_rightAct, hc, inv_inv, hg]
    · have hl' : l = lift ((Over.map p).map v) (l ≫ snd _ _) :=
        CartesianMonoidalCategory.hom_ext _ _ (hl.2.trans (lift_fst _ _).symm) (lift_snd _ _).symm
      have h := hl.1
      rw [hl', lift_rightAct] at h
      have h' := hu _ (map_inj h)
      rw [inv_eq_iff_eq_inv, ← hc, point_eq, point_eq] at h'
      rw [hl', ((Over.mapPullbackAdj p).homEquiv Z (Over.mk f)).injective h']

variable {p f}

/-- **A torsor under `X ×_S G` as a torsor under `G`.** The scheme over `Y` is the same, and `G`
acts on the right by `x g = g⁻¹ x`. -/
def toSchemeTorsor : SchemeTorsor (Over.mk f) ((Over.map p).obj Y) where
  tot := (Over.map p).obj P.tot
  proj := (Over.map p).map P.proj
  action := rightAction p f P.tot
  act_proj := rightAct_proj p f P
  isPullback := isPullback_rightAct p f P
  flat := P.flat
  surjective := P.surjective
  locallyOfFinitePresentation := P.locallyOfFinitePresentation

/-- Equivariant maps commute with the action, on points. -/
theorem smul_comp {A B : Over X} [ModObj (Over.mk (pullback.snd f p)) A]
    [ModObj (Over.mk (pullback.snd f p)) B] (h : A ⟶ B) [IsModHom (Over.mk (pullback.snd f p)) h]
    {Z : Over X} (g : Z ⟶ Over.mk (pullback.snd f p)) (x : Z ⟶ A) : (g • x) ≫ h = g • x ≫ h := by
  have e : ModObj.smul (M := Over.mk (pullback.snd f p)) (X := A) ≫ h =
      Over.mk (pullback.snd f p) ◁ h ≫ ModObj.smul (M := Over.mk (pullback.snd f p)) (X := B) :=
    IsModHom.smul_hom
  rw [Hom.smul_def, Hom.smul_def, Category.assoc, e, ← Category.assoc, lift_whiskerLeft]

/-- A map of bundles as a map of torsors under `G`. -/
def mapOver {a b : Bun p (Over.mk (pullback.snd f p))} (h : a ⟶ b) :
    SchemeTorsor.MapOver ((Over.map p).map ((Over.pullback p).map (Bun.Hom.base h)))
      (toSchemeTorsor a.torsor) (toSchemeTorsor b.torsor) where
  hom := (Over.map p).map (Bun.Hom.tot h)
  isPullback := by
    have e := congrArg (Over.map p).map (Bun.Hom.isPullback h).w
    rw [Functor.map_comp, Functor.map_comp] at e
    exact .of_map (Over.forget S) e ((Bun.Hom.isPullback h).map (Over.forget X))
  act_hom := by
    have key : ∀ {T : Over S} (x : T ⟶ (Over.map p).obj a.torsor.tot) (g : T ⟶ Over.mk f),
        lift x g ≫ rightAct p f a.torsor.tot ≫ (Over.map p).map (Bun.Hom.tot h) =
          lift (x ≫ (Over.map p).map (Bun.Hom.tot h)) g ≫ rightAct p f b.torsor.tot := by
      intro T x
      induction x using map_induction with
      | h Z x =>
        intro g
        rw [← Category.assoc, lift_rightAct, ← Functor.map_comp, ← Functor.map_comp, smul_comp,
          lift_rightAct]
    have := key (fst _ _) (snd _ _)
    rwa [lift_fst_snd, Category.id_comp] at this

end Torsor

section Bun

variable {p f}

variable (p) in
/-- The product `X × T` over `S` as the base change of `T` to `X`. -/
def swap (T : Over S) : Over.mk p ⊗ T ⟶ (Over.map p).obj ((Over.pullback p).obj T) :=
  Over.homMk (pullbackSymmetry p T.hom).hom (by simp [pullback.condition])

theorem swap_comp {T T' : Over S} (t : T' ⟶ T) :
    (Over.mk p ◁ t) ≫ swap p T = swap p T' ≫ (Over.map p).map ((Over.pullback p).map t) := by
  have h₁ : (Over.mk p ◁ t).left ≫ pullback.fst p T.hom = pullback.fst p T'.hom :=
    congrArg Over.Hom.left (whiskerLeft_fst (Over.mk p) t)
  have h₂ : (Over.mk p ◁ t).left ≫ pullback.snd p T.hom = pullback.snd p T'.hom ≫ t.left :=
    congrArg Over.Hom.left (whiskerLeft_snd (Over.mk p) t)
  have h₃ : ((Over.pullback p).map t).left ≫ pullback.fst T.hom p =
      pullback.fst T'.hom p ≫ t.left :=
    pullback.lift_fst _ _ _
  have h₄ : ((Over.pullback p).map t).left ≫ pullback.snd T.hom p = pullback.snd T'.hom p :=
    pullback.lift_snd _ _ _
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · simp [swap, h₂, -Over.pullback_map_left, h₃]
  · simp [swap, h₁, -Over.pullback_map_left, h₄]

theorem mapOver_id (a : Bun p (Over.mk (pullback.snd f p))) : (mapOver (𝟙 a)).hom = 𝟙 _ :=
  (Over.map p).map_id a.torsor.tot

theorem mapOver_comp {a b c : Bun p (Over.mk (pullback.snd f p))} (g : a ⟶ b) (h : b ⟶ c) :
    (mapOver (g ≫ h)).hom = (mapOver g).hom ≫ (mapOver h).hom :=
  (Over.map p).map_comp (Bun.Hom.tot g) (Bun.Hom.tot h)

variable (p f) in
/-- **The family of torsors under `G` of a family of bundles on `X`.** The bundles on `X ×_S T`
under the constant group `X ×_S G` are the torsors under `G` there. -/
def toBun :
    Bun p (Over.mk (pullback.snd f p)) ⥤ ClassicalLanglands.Bun (Over.mk p) (Over.mk f) where
  obj a := ⟨a.base, (toSchemeTorsor a.torsor).pullback (swap p a.base)⟩
  map {a b} h := ⟨Bun.Hom.base h, (mapOver h).restrict _ (swap_comp (Bun.Hom.base h))⟩
  map_id a := ClassicalLanglands.Bun.Hom.ext' rfl
    (((toSchemeTorsor a.torsor).isPullback_pullbackFst (swap p a.base)).hom_ext
      ((SchemeTorsor.MapOver.restrict_hom_fst _ _ (swap_comp (Bun.Hom.base (𝟙 a)))).trans (by
        rw [mapOver_id, Category.comp_id, ClassicalLanglands.Bun.id_hom, Category.id_comp]))
      ((SchemeTorsor.MapOver.restrict_hom_proj _ _ (swap_comp (Bun.Hom.base (𝟙 a)))).trans (by
        rw [ClassicalLanglands.Bun.id_hom, Category.id_comp]
        exact (congrArg _ (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.comp_id _))))
  map_comp {a b c} g h := ClassicalLanglands.Bun.Hom.ext' rfl
    (((toSchemeTorsor c.torsor).isPullback_pullbackFst (swap p c.base)).hom_ext
      ((SchemeTorsor.MapOver.restrict_hom_fst _ _ (swap_comp (Bun.Hom.base (g ≫ h)))).trans (by
        rw [mapOver_comp, ClassicalLanglands.Bun.comp_hom, Category.assoc,
          SchemeTorsor.MapOver.restrict_hom_fst, SchemeTorsor.MapOver.restrict_hom_fst_assoc]))
      ((SchemeTorsor.MapOver.restrict_hom_proj _ _ (swap_comp (Bun.Hom.base (g ≫ h)))).trans (by
        rw [ClassicalLanglands.Bun.comp_hom, Category.assoc,
          SchemeTorsor.MapOver.restrict_hom_proj, SchemeTorsor.MapOver.restrict_hom_proj_assoc]
        exact congrArg _ (MonoidalCategory.whiskerLeft_comp _ _ _))))

end Bun

end ComplementaryLemmas.ConstantGroup
