import Canon.AlgebraicTopology.Quasicategory.Deformation.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Monoidal.Closed.Functor
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Basic

universe u

open CategoryTheory
open Limits Simplicial SSet

noncomputable section

namespace HT.Witnesses.AlgebraicTopology
namespace Quasicategory.Deformation.Basic

namespace NerveModel

open MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed Opposite SimplicialCategory

/-- A simplicial set `T` is subterminal when each simplicial set has at most one map to it. -/
def Subterminal (T : SSet.{u}) : Prop := ∀ ⦃W : SSet.{u}⦄ (a b : W ⟶ T), a = b

theorem sub_point : Subterminal (Δ[0] : SSet.{u}) := by
  intro _ a b
  exact stdSimplex.isTerminalObj₀.hom_ext a b

theorem triv {T : SSet.{u}} (sub : Subterminal T)
    (pt : Δ[0] ⟶ T) : trivialFibrations (toUnit T) := by
  intro _ B _ _
  refine ⟨fun {_ _} _ => ⟨⟨?_⟩⟩⟩
  exact
    { l := stdSimplex.isTerminalObj₀.from B ≫ pt
      fac_left := sub _ _
      fac_right := toUnit_unique _ _ }

/-- We call `T` *edge-separated* if two maps into `T` that agree on all `1`-simplices are equal. -/
def ESep (T : SSet.{u}) : Prop :=
  ∀ ⦃W : SSet.{u}⦄ (f g : W ⟶ T), (∀ w : W _⦋1⦌, f.app _ w = g.app _ w) → f = g

theorem esep_of_simplex
    {T : SSet.{u}}
    (sep : ∀ (m : ℕ) (a b : T _⦋m⦌),
      (∀ θ : ⦋1⦌ ⟶ ⦋m⦌, T.map θ.op a = T.map θ.op b) → a = b) :
    ESep T := by
  intro W f g hfg
  refine NatTrans.ext (funext fun ⟨⟨m⟩⟩ => ConcreteCategory.hom_ext _ _ fun w => ?_)
  refine sep m _ _ fun θ => ?_
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hfg]

/-- Nerves are edge-separated, because a simplex of a nerve is determined by its spine. -/
theorem esep_nerve (D : Type u) [SmallCategory D] : ESep (nerve D) := by
  refine esep_of_simplex fun m a b hab => ?_
  -- every vertex is a face of a degenerate edge, so the vertices agree as well
  have vert (j : Fin (m + 1)) :
      (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op a =
        (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op b := by
    have fac : SimplexCategory.const ⦋0⦌ ⦋m⦌ j =
        SimplexCategory.δ (1 : Fin 2) ≫
          SimplexCategory.const ⦋1⦌ ⦋m⦌ j := by
      ext t; fin_cases t; rfl
    rw [fac, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hab]
  refine (Nerve.strictSegal D).spineInjective ?_
  refine SSet.Path.ext ?_ ?_
  · funext j
    exact vert j
  · funext j
    exact hab _

theorem esep_pullback {A B D : SSet.{u}} (p : A ⟶ D) (q : B ⟶ D)
    (hA : ESep A) (hB : ESep B) : ESep (pullback p q) := by
  intro _ f g hfg
  refine pullback.hom_ext ?_ ?_
  · exact hA _ _ fun w => congrArg ((pullback.fst p q).app _) (hfg w)
  · exact hB _ _ fun w => congrArg ((pullback.snd p q).app _) (hfg w)

theorem esep_tensor {A B : SSet.{u}} (hA : ESep A) (hB : ESep B) : ESep (A ⊗ B) := by
  intro _ f g hfg
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact hA _ _ fun w => congrArg ((fst A B).app _) (hfg w)
  · exact hB _ _ fun w => congrArg ((snd A B).app _) (hfg w)

theorem esep_point : ESep (Δ[0] : SSet.{u}) := by
  intro _ a b _
  exact sub_point a b

/-- The nondegenerate edge of `Δ[1]`, that is, the simplex classified by the identity. -/
abbrev ι₁ : (Δ[1] : SSet.{u}) _⦋1⦌ :=
  yonedaEquiv (𝟙 Δ[1])

theorem yonedaEquiv_symm_app_ι₁ {B : SSet.{u}} (b : B _⦋1⦌) :
    (yonedaEquiv.symm b).app _ ι₁ = b := by
  rw [← yonedaEquiv_comp, Category.id_comp]
  exact Equiv.apply_symm_apply _ _

/-- Data exhibiting `P` as an exponential of `R` by `L`: bijections `(A ⟶ P) ≃ (L ⊗ A ⟶ R)`,
compatible with precomposition in `A`. -/
structure ExpData (P L R : SSet.{u}) where
  /-- The bijection between maps into `P` and maps out of the product with `L`. -/
  Φ {A : SSet.{u}} : (A ⟶ P) ≃ (L ⊗ A ⟶ R)
  nat : ∀ {A B : SSet.{u}} (s : A ⟶ B) (t : B ⟶ P), Φ (s ≫ t) = L ◁ s ≫ Φ t

theorem ExpData.Φ_app₁ {P L R : SSet.{u}} (D : ExpData P L R)
    {B : SSet.{u}} (t : B ⟶ P) (l : L _⦋1⦌) (b : B _⦋1⦌) :
    (D.Φ t).app _ ((l, b) : (L ⊗ B) _⦋1⦌) =
      (D.Φ (yonedaEquiv.symm (t.app _ b))).app _
        ((l, ι₁) : (L ⊗ Δ[1]) _⦋1⦌) := by
  have fac : yonedaEquiv.symm (t.app _ b) = yonedaEquiv.symm b ≫ t := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [fac, D.nat]
  change _ = (D.Φ t).app _ ((l, (yonedaEquiv.symm b).app _ ι₁) : (L ⊗ B) _⦋1⦌)
  rw [yonedaEquiv_symm_app_ι₁]

theorem ExpData.esep {P L R : SSet.{u}} (D : ExpData P L R) (hR : ESep R) : ESep P := by
  intro _ s t hst
  refine D.Φ.injective (hR _ _ fun q => ?_)
  have hq : q = (q.1, q.2) := rfl
  rw [hq, D.Φ_app₁ s, D.Φ_app₁ t, hst q.2]

/-- The exponential structure on the internal hom `ihom L R`, given by currying. -/
def expIhom (L R : SSet.{u}) :
    ExpData ((ihom L).obj R) L R where
  Φ :=
    { toFun := uncurry
      invFun := curry
      left_inv := curry_uncurry
      right_inv := uncurry_curry }
  nat s t := uncurry_natural_left s t

/-- The exponential structure on the simplicial hom `sHom L R`. -/
def expSHom (L R : SSet.{u}) :
    ExpData (sHom L R) L R where
  Φ {W} :=
    (Functor.functorHomEquiv L R W).trans
      (Functor.homObjEquiv L R W)
  nat _ _ := rfl

theorem esep_ihom (L : SSet.{u}) {R : SSet.{u}} (hR : ESep R) :
    ESep ((ihom L).obj R) :=
  (expIhom L R).esep hR

theorem esep_sHom (L : SSet.{u}) {R : SSet.{u}} (hR : ESep R) :
    ESep (sHom L R) :=
  (expSHom L R).esep hR

/-- The map `T^{Δ¹} ⟶ T` that evaluates at the vertex `i` of `Δ¹`. -/
abbrev evv (T : SSet.{u}) (i : Fin 2) :
    (ihom Δ[1]).obj T ⟶ T :=
  lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
    (ihom.ev Δ[1]).app T

theorem uncurry_app_const {W T : SSet.{u}}
    (G : W ⟶ (ihom Δ[1]).obj T) (i : Fin 2) {k : SimplexCategoryᵒᵖ} (w : W.obj k) :
    (uncurry G).app _
      (((const (stdSimplex.obj₀Equiv.symm i) : W ⟶ Δ[1]).app _ w, w) : (Δ[1] ⊗ W).obj k) =
        (G ≫ evv T i).app _ w := by
  rw [uncurry_eq]
  rfl

/-- The mapping space `homSpace T a b`, written out as a pullback. -/
abbrev HS (T : SSet.{u}) (a b : T _⦋0⦌) : SSet.{u} :=
  pullback
    (lift (evv T 0) (evv T 1))
    (lift (const (X := Δ[0]) a) (const b))

theorem edge_cases (e : (Δ[1] : SSet.{u}) _⦋1⦌) :
    e 0 = e 1 ∨ e 0 = 0 ∧ e 1 = 1 := by
  have split : ∀ s t : Fin 2, s ≤ t → s = t ∨ (s = 0 ∧ t = 1) := by decide
  have mono : e 0 ≤ e 1 :=
    stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 from Fin.zero_le 1)
  exact split _ _ mono

theorem const_app_zero' {X Y : SSet.{u}} (b : Y _⦋0⦌) (a : X _⦋0⦌) :
    (const b : X ⟶ Y).app _ a = b := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
  rw [SimplexCategory.const_eq_id]
  rw [op_id, Functor.map_id_apply]

/-- If `T` is edge-separated and there is at most one edge from `a` to `b`, then the mapping space
from `a` to `b` is subterminal. -/
theorem sub_homSpace {T : SSet.{u}} (hT : ESep T) (a b : T _⦋0⦌)
    (huniq : ∀ d d' : T.Edge a b, d = d') :
    Subterminal (homSpace T a b) := by
  change Subterminal (HS T a b)
  intro W f g
  -- the two endpoints of a family of edges in the mapping space are constant
  have ends (r : W ⟶ HS T a b) :
      (r ≫ pullback.fst _ _) ≫ evv T 0 = const a ∧ (r ≫ pullback.fst _ _) ≫ evv T 1 = const b := by
    have sq := pullback.condition
      (f := lift (evv T 0) (evv T 1)) (g := lift (const (X := Δ[0]) a) (const b))
    have sq₀ := congrArg (fun t => r ≫ t ≫ CartesianMonoidalCategory.fst T T) sq
    have sq₁ := congrArg (fun t => r ≫ t ≫ CartesianMonoidalCategory.snd T T) sq
    simp only [Category.assoc, lift_fst, lift_snd, comp_const] at sq₀ sq₁
    exact ⟨sq₀, sq₁⟩
  have agree (i : Fin 2) :
      (f ≫ pullback.fst _ _) ≫ evv T i = (g ≫ pullback.fst _ _) ≫ evv T i := by
    fin_cases i
    · exact (ends f).1.trans (ends g).1.symm
    · exact (ends f).2.trans (ends g).2.symm
  refine pullback.hom_ext ?_ ?_
  swap
  · exact sub_point _ _
  apply uncurry_injective
  apply hT
  rintro ⟨e, w⟩
  obtain hdeg | ⟨he₀, he₁⟩ := edge_cases e
  · -- a degenerate edge of `Δ[1]`: only the endpoints matter
    have hconst : e = (const (stdSimplex.obj₀Equiv.symm (e 0)) : W ⟶ Δ[1]).app _ w := by
      apply SSet.stdSimplex.ext
      intro j; fin_cases j
      · rfl
      · exact hdeg.symm
    rw [hconst, uncurry_app_const, uncurry_app_const]
    exact congrArg (fun t : W ⟶ T => t.app _ w) (agree (e 0))
  · -- the nondegenerate edge: both values are edges from `a` to `b`
    have face (G : W ⟶ (ihom Δ[1]).obj T) (x : T _⦋0⦌) (i : Fin 2) (hi : e i = i) (d : Fin 2)
        (hd : (SimplexCategory.δ d : ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
        (hG : G ≫ evv T i = const x) :
        T.δ d ((uncurry G).app _ ((e, w) : (Δ[1] ⊗ W) _⦋1⦌)) = x := by
      have vtx : (Δ[1] : SSet.{u}).map (SimplexCategory.δ d).op e =
          (const (stdSimplex.obj₀Equiv.symm i) : W ⟶ Δ[1]).app _ (W.δ d w) := by
        apply SSet.stdSimplex.ext
        intro j; fin_cases j
        show e ((SimplexCategory.δ d).toOrderHom 0) = i
        rw [hd]; exact hi
      refine (NatTrans.naturality_apply (uncurry G)
        (SimplexCategory.δ d : ⦋0⦌ ⟶ ⦋1⦌).op ((e, w) : (Δ[1] ⊗ W) _⦋1⦌)).symm.trans ?_
      change (uncurry G).app _
        ((Δ[1] : SSet.{u}).map (SimplexCategory.δ d).op e, W.δ d w) = x
      rw [vtx, uncurry_app_const, hG, const_app_zero']
    have src (r : W ⟶ HS T a b) :
        T.δ 1 ((uncurry (r ≫ pullback.fst _ _)).app _ ((e, w) : (Δ[1] ⊗ W) _⦋1⦌)) = a :=
      face _ a 0 he₀ 1 (by ext j; fin_cases j; rfl) (ends r).1
    have tgt (r : W ⟶ HS T a b) :
        T.δ 0 ((uncurry (r ≫ pullback.fst _ _)).app _ ((e, w) : (Δ[1] ⊗ W) _⦋1⦌)) = b :=
      face _ b 1 he₁ 0 (by ext j; fin_cases j; rfl) (ends r).2
    exact congrArg Edge.edge
      (huniq (Edge.mk _ (src f) (tgt f)) (Edge.mk _ (src g) (tgt g)))

/-- An edge from `a` to `b`, regarded as a point of the mapping space `homSpace T a b`. -/
def homSpacePoint {T : SSet.{u}} {a b : T _⦋0⦌} (d : T.Edge a b) :
    Δ[0] ⟶ homSpace T a b := by
  change Δ[0] ⟶ HS T a b
  refine pullback.lift
    (curry (CartesianMonoidalCategory.fst Δ[1] Δ[0] ≫ yonedaEquiv.symm d.edge))
    (𝟙 _) ?_
  have endpoint (i : Fin 2) (x : T _⦋0⦌) (hx : T.δ (1 - i) d.edge = x) :
      curry (CartesianMonoidalCategory.fst Δ[1] Δ[0] ≫ yonedaEquiv.symm d.edge) ≫
        evv T i = const x := by
    apply yonedaEquiv.injective
    conv_rhs => rw [← Category.id_comp (const x), yonedaEquiv_comp, const_app_zero']
    rw [← Category.id_comp (curry _ ≫ evv T i), yonedaEquiv_comp]
    rw [← uncurry_app_const, uncurry_curry]
    change (yonedaEquiv.symm d.edge).app _
      ((const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]).app _ (yonedaEquiv (𝟙 Δ[0]))) = x
    rw [const_app_zero', ← hx]
    fin_cases i <;>
      exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => T.map θ.op d.edge) (by ext j; fin_cases j; rfl)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [lift_fst, Category.assoc, Category.id_comp]
    exact endpoint 0 a d.src_eq
  · simp only [lift_snd, Category.assoc, Category.id_comp]
    exact endpoint 1 b d.tgt_eq

/-- Let `T` be edge-separated. If there is a unique edge from `a` to each vertex, then `a` is
initial in `T`. -/
theorem isHomInitial_of_esep {T : SSet.{u}} (hT : ESep T) (a : T _⦋0⦌)
    (huniq : ∀ (b : T _⦋0⦌) (d d' : T.Edge a b), d = d')
    (hex : ∀ b : T _⦋0⦌, Nonempty (T.Edge a b)) :
    IsHomInitial T a := by
  intro b
  obtain ⟨d⟩ := hex b
  exact triv (sub_homSpace hT a b (huniq b)) (homSpacePoint d)

/-- Let `T` be edge-separated. If there is a unique edge from each vertex to `b`, then `b` is
terminal in `T`. -/
theorem isHomTerminal_of_esep {T : SSet.{u}} (hT : ESep T) (b : T _⦋0⦌)
    (huniq : ∀ (a : T _⦋0⦌) (d d' : T.Edge a b), d = d')
    (hex : ∀ a : T _⦋0⦌, Nonempty (T.Edge a b)) :
    IsHomTerminal T b := by
  intro a
  obtain ⟨d⟩ := hex a
  exact triv (sub_homSpace hT a b (huniq a)) (homSpacePoint d)

/-- A vertex of the nerve of `D` is a zero vertex as soon as the object it names is a zero object
of `D`. -/
theorem isZeroVertex_nerve {D : Type u} [SmallCategory D]
    (v : (nerve D) _⦋0⦌) (hv : IsZero (nerveEquiv v)) : IsZeroVertex (nerve D) v := by
  refine ⟨?_, ?_⟩
  · refine isHomInitial_of_esep (esep_nerve D) v (fun w d d' => ?_) (fun w => ?_)
    · exact nerve.homEquiv.injective (hv.eq_of_src _ _)
    · exact ⟨nerve.homEquiv.symm (hv.to_ _)⟩
  · refine isHomTerminal_of_esep (esep_nerve D) v (fun w d d' => ?_) (fun w => ?_)
    · exact nerve.homEquiv.injective (hv.eq_of_tgt _ _)
    · exact ⟨nerve.homEquiv.symm (hv.from_ _)⟩

/-- Edge-separatedness passes from `T` to the space of cocones under any diagram in `T`. -/
theorem esep_coconeSpace {L T : SSet.{u}} (q : L ⟶ T) (hT : ESep T) : ESep (coconeSpace q) := by
  have harr : ESep (sHom Δ[1] T) := esep_sHom Δ[1] hT
  exact esep_pullback _ _ (esep_ihom L harr) hT

/-- Let `X` be edge-separated, for instance a nerve. A cocone is a colimit cocone if the cocone
space has a unique edge from it to each cocone. To obtain `IsPushoutSquare` in a nerve, what is
left is to build these edges out of a pushout in the category. -/
theorem isColimitCocone_of_esep {K X : SSet.{u}} {p : K ⟶ X}
    (sep : ESep X) (s : (coconeSpace p) _⦋0⦌)
    (huniq : ∀ (t : (coconeSpace p) _⦋0⦌) (d d' : (coconeSpace p).Edge s t), d = d')
    (hex : ∀ t : (coconeSpace p) _⦋0⦌, Nonempty ((coconeSpace p).Edge s t)) :
    IsColimitCocone s := by
  have hcc := esep_coconeSpace p sep
  exact isHomInitial_of_esep hcc s huniq hex

variable {C : Type u}
variable [SmallCategory C]

/-- The map `A ⟶ nerve C` induced by a functor from the homotopy category of `A` to `C`. It is the
unique extension of the map `homToNerveMk G` of `2`-truncations, which exists since nerves are
`2`-coskeletal. -/
def nerveLift {A : SSet.{u}}
    (G : ((truncation 2).obj A).HomotopyCategory ⥤ C) :
    A ⟶ nerve C :=
  (nerve C).liftOfIsRightKanExtension
    (𝟙 ((SimplexCategory.Truncated.inclusion 2).op ⋙ nerve C))
    A <| Truncated.HomotopyCategory.homToNerveMk G

open SimplexCategory.Truncated in
theorem nerveLift_app_zero {A : SSet.{u}}
    (G : ((truncation 2).obj A).HomotopyCategory ⥤ C) (a : A _⦋0⦌) :
    (nerveLift G).app _ a =
      nerveEquiv.symm (G.obj (Truncated.HomotopyCategory.mk a)) := by
  have fac := (nerve C).liftOfIsRightKanExtension_fac_app
    (𝟙 ((SimplexCategory.Truncated.inclusion 2).op ⋙ nerve C))
    A (Truncated.HomotopyCategory.homToNerveMk G) (op ⦋0⦌₂)
  have value := congrArg (fun t => t a) (congrArg ConcreteCategory.hom fac)
  simp only [NatTrans.id_app] at value
  exact value.trans rfl

open SimplexCategory.Truncated in
theorem nerveLift_app_one {A : SSet.{u}}
    (G : ((truncation 2).obj A).HomotopyCategory ⥤ C) (e : A _⦋1⦌) :
    (nerveLift G).app _ e =
      ComposableArrows.mk₁ (G.map
        (Truncated.HomotopyCategory.homMk
          (Truncated.Edge.mk' (X := (truncation 2).obj A) e))) := by
  have fac := (nerve C).liftOfIsRightKanExtension_fac_app
    (𝟙 ((SimplexCategory.Truncated.inclusion 2).op ⋙ nerve C))
    A (Truncated.HomotopyCategory.homToNerveMk G) (op ⦋1⦌₂)
  have value := congrArg (fun t => t e) (congrArg ConcreteCategory.hom fac)
  simp only [NatTrans.id_app] at value
  exact value.trans rfl

/-- Sends a vertex of `Λ[2, 0]` to the corresponding object of the walking span; the vertex `0`
is the common source `zero`. -/
def spanObj : Fin 3 → WalkingSpan :=
  ![WalkingSpan.zero, WalkingSpan.left, WalkingSpan.right]

/-- Two vertices `i`, `j` of `Λ[2, 0]` span an edge `i ⟶ j` exactly when this holds. -/
def SpanAllowed (i j : Fin 3) : Prop :=
  i = j ∨ i = 0

/-- An edge `i ⟶ j` of `Λ[2, 0]`, read as a morphism of the walking span. -/
def spanHom (i j : Fin 3) (hij : SpanAllowed i j) :
    spanObj i ⟶ spanObj j := by
  by_cases same : i = j
  · exact eqToHom (congrArg spanObj same)
  · obtain rfl : i = 0 := hij.resolve_left same
    revert j
    exact Fin.cases
      (fun _ _ => 𝟙 _)
      (Fin.cases
        (fun _ _ => WalkingSpan.Hom.fst)
        (Fin.cases (fun _ _ => WalkingSpan.Hom.snd) fun t => t.elim0))

instance (p q : Fin 2 × WalkingSpan) :
    Subsingleton (p ⟶ q) where
  allEq _ _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The shape `Δ¹ × (Λ[2, 0] × Δ⁰)`: the legs of a cocone under a span are a map out of it. -/
abbrev LegShape : SSet.{u} :=
  Δ[1] ⊗ (Λ[2, 0] : SSet.{u}) ⊗ Δ[0]

/-- The vertex of the horn `Λ[2, 0]` underlying a vertex of `LegShape`. -/
def hornCoord (p : LegShape.{u} _⦋0⦌) : Fin 3 :=
  stdSimplex.obj₀Equiv p.2.1.1

/-- A vertex of `LegShape`, seen as an object of `Fin 2 × WalkingSpan`. -/
def legCoord (p : LegShape.{u} _⦋0⦌) :
    Fin 2 × WalkingSpan :=
  ⟨stdSimplex.obj₀Equiv p.1, spanObj (hornCoord p)⟩

theorem allowed_of_simplex (e : LegShape.{u} _⦋1⦌) :
    (stdSimplex.obj₀Equiv (LegShape.δ 1 e).1 ≤
        stdSimplex.obj₀Equiv (LegShape.δ 0 e).1) ∧
      SpanAllowed
        (hornCoord (LegShape.δ 1 e))
        (hornCoord (LegShape.δ 0 e)) := by
  have cases₃ : ∀ i j : Fin 3, i ≤ j → i = j ∨ i = 0 ∨ (i = 1 ∧ j = 2) := by decide
  obtain ⟨x, ⟨y, hy⟩, t⟩ := e
  have hx : x 0 ≤ x 1 := stdSimplex.monotone_apply x (Fin.zero_le 1)
  have hle : y 0 ≤ y 1 := stdSimplex.monotone_apply y (Fin.zero_le 1)
  rw [mem_horn_iff] at hy
  refine ⟨hx, ?_⟩
  change y 0 = y 1 ∨ y 0 = 0
  rcases cases₃ (y 0) (y 1) hle with same | zero | ⟨one, two⟩
  · exact Or.inl same
  · exact Or.inr zero
  · -- the edge `1 ⟶ 2` is the one missing from the horn
    refine (hy ?_).elim
    refine Set.eq_univ_of_forall fun i => ?_
    fin_cases i
    · exact Or.inr rfl
    · exact Or.inl ⟨0, one⟩
    · exact Or.inl ⟨1, two⟩

/-- An edge of `LegShape`, read as a morphism of `Fin 2 × WalkingSpan`. -/
def legHom {p q : LegShape.{u} _⦋0⦌} (d : Edge p q) :
    legCoord p ⟶ legCoord q := by
  have ok := allowed_of_simplex d.edge
  rw [d.src_eq, d.tgt_eq] at ok
  exact (homOfLE ok.1, spanHom _ _ ok.2)

/-- A functor `Fin 2 × WalkingSpan ⥤ C` is a cocone under a span, with the span over `0` and the
apex over `1`; this is the map `Δ¹ × Λ[2, 0] ⟶ N C` it induces. -/
def legsMap (G : Fin 2 × WalkingSpan ⥤ C) :
    LegShape.{u} ⟶ nerve C :=
  nerveLift (Truncated.HomotopyCategory.lift
    (fun p => G.obj (legCoord p))
    (fun d => G.map (legHom (Edge.ofTruncated (X := LegShape) d)))
    (fun _ =>
      (congrArg G.map (Subsingleton.elim _ _)).trans (G.map_id _))
    (fun _ =>
      (G.map_comp _ _).symm.trans
        (congrArg G.map (Subsingleton.elim _ _))))

/-- A pushout cocone as a functor `Fin 2 × WalkingSpan ⥤ C`: over `0` it is the span, over `1`
the apex. -/
def coconeFunctor {P Q R : C} {f : P ⟶ Q} {g : P ⟶ R}
    (c : PushoutCocone f g) :
    Fin 2 × WalkingSpan ⥤ C :=
  Functor.uncurry.obj <| ComposableArrows.mk₁ c.ι

/-- The legs of a pushout cocone, as a vertex of `Fun(Λ[2, 0], Fun(Δ¹, N C))`. -/
def coconeLegsVertex {P Q R : C} {f : P ⟶ Q} {g : P ⟶ R}
    (c : PushoutCocone f g) :
    ((ihom (Λ[2, 0] : SSet.{u})).obj
      (sHom Δ[1] (nerve C))) _⦋0⦌ :=
  yonedaEquiv <| curry <|
    (Functor.functorHomEquiv Δ[1] (nerve C) _).symm <|
      (Functor.homObjEquiv Δ[1] (nerve C) _).symm <|
        legsMap (coconeFunctor c)

/-- A morphism of `C`, as an edge of `nerve C`. -/
abbrev edgeOf {P Q : C} (t : P ⟶ Q) :
    (nerve C).Edge (nerveEquiv.symm P) (nerveEquiv.symm Q) :=
  nerve.edgeMk t

theorem expSHom_evVertex {T W : SSet.{u}}
    (r : W ⟶ sHom Δ[1] T) (i : Fin 2) :
    (expSHom Δ[0] T).Φ (r ≫ T.evVertex i) =
      const (stdSimplex.obj₀Equiv.symm i) ▷ W ≫
        (expSHom Δ[1] T).Φ r := by
  ext k ⟨a, w⟩
  rfl

theorem expSHom_toEHom (T : SSet.{u}) :
    (expSHom Δ[0] T).Φ T.toEHomStdSimplexZero =
      snd _ _ := by
  simp only [expSHom, toEHomStdSimplexZero,
    Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem uncurry_comp_map {L W S T : SSet.{u}}
    (r : W ⟶ (ihom L).obj S) (t : S ⟶ T) :
    (expIhom L T).Φ (r ≫ (ihom L).map t) = (expIhom L S).Φ r ≫ t :=
  uncurry_natural_right r t

/-- Transposing `coconeLegsVertex c` twice gives back `legsMap`. -/
theorem expSHom_coconeLegs {P Q R : C} {f : P ⟶ Q} {g : P ⟶ R}
    (c : PushoutCocone f g) :
    (expSHom Δ[1] (nerve C)).Φ
        ((expIhom _ _).Φ (SSet.yonedaEquiv.symm (coconeLegsVertex c))) =
      legsMap (coconeFunctor c) := by
  simp only [Equiv.symm_apply_apply, coconeLegsVertex]
  change (expSHom Δ[1] (nerve C)).Φ (uncurry (curry _)) = _
  rw [uncurry_curry]
  exact (expSHom Δ[1] (nerve C)).Φ.apply_symm_apply (legsMap (coconeFunctor c))

theorem legsMap_app_one (G : Fin 2 × WalkingSpan ⥤ C)
    (e : LegShape.{u} _⦋1⦌) :
    (legsMap G).app _ e =
      ComposableArrows.mk₁ (G.map (legHom (Edge.mk' e))) := by
  rw [legsMap, nerveLift_app_one]
  refine congrArg _ ?_
  exact Category.id_comp _

theorem mk₁_map_eq (G : Fin 2 × WalkingSpan ⥤ C)
    {a b : Fin 2 × WalkingSpan} (r t : a ⟶ b) :
    ComposableArrows.mk₁ (G.map r) = ComposableArrows.mk₁ (G.map t) := by
  rw [Subsingleton.elim r t]

/-- Restricting the legs of the cocone to `0` recovers the span. -/
theorem legsMap_restrict_zero {P Q R : C} {f : P ⟶ Q} {g : P ⟶ R}
    (c : PushoutCocone f g) :
    lift
        (const (stdSimplex.obj₀Equiv.symm 0) :
          (Λ[2, 0] : SSet.{u}) ⟶ Δ[1])
        (lift (𝟙 _)
          (stdSimplex.isTerminalObj₀.from _)) ≫
      legsMap (coconeFunctor c) =
        hornSpan.{u} (edgeOf f) (edgeOf g) := by
  have onFst : horn₂₀.ι₀₁ ≫ hornSpan.{u} (edgeOf f) (edgeOf g) =
      SSet.yonedaEquiv.symm (edgeOf f).edge := horn₂₀.isPushout.inl_desc _ _ _
  have onSnd : horn₂₀.ι₀₂ ≫ hornSpan.{u} (edgeOf f) (edgeOf g) =
      SSet.yonedaEquiv.symm (edgeOf g).edge := horn₂₀.isPushout.inr_desc _ _ _
  apply horn₂₀.isPushout.hom_ext
  · rw [onFst, eq_comm, Equiv.symm_apply_eq,
      SSet.yonedaEquiv_comp, NatTrans.comp_app,
      ConcreteCategory.comp_apply, legsMap_app_one]
    refine Eq.trans ?_ <| mk₁_map_eq (coconeFunctor c)
      (a := ((0 : Fin 2), WalkingSpan.zero)) (b := ((0 : Fin 2), WalkingSpan.left))
      (𝟙 _, WalkingSpan.Hom.fst) _
    exact (congrArg ComposableArrows.mk₁ (Category.id_comp f)).symm
  · rw [onSnd, eq_comm, Equiv.symm_apply_eq,
      SSet.yonedaEquiv_comp, NatTrans.comp_app,
      ConcreteCategory.comp_apply, legsMap_app_one]
    refine Eq.trans ?_ <| mk₁_map_eq (coconeFunctor c)
      (a := ((0 : Fin 2), WalkingSpan.zero)) (b := ((0 : Fin 2), WalkingSpan.right))
      (𝟙 _, WalkingSpan.Hom.snd) _
    exact (congrArg ComposableArrows.mk₁ (Category.id_comp g)).symm

theorem whisker_const_eq {X : SSet.{u}} (i : Fin 2) :
    (const (stdSimplex.obj₀Equiv.symm i) :
        (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ X =
      snd _ _ ≫
        lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 X) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, comp_const, whiskerRight_fst, comp_const]
  · rw [Category.assoc, lift_snd, Category.comp_id, whiskerRight_snd]

theorem fst_lift_eq :
    fst (Λ[2, 0] : SSet.{u}) Δ[0] ≫
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]

/-- Over `1` the cocone functor takes every morphism to the identity of the apex. -/
theorem coconeFunctor_map_of_fst_one {P Q R : C} {f : P ⟶ Q} {g : P ⟶ R}
    (c : PushoutCocone f g) {v w : Fin 2 × WalkingSpan}
    (hv : v.1 = 1) (hw : w.1 = 1) (t : v ⟶ w) :
    ComposableArrows.mk₁ ((coconeFunctor c).map t) =
      ComposableArrows.mk₁ (𝟙 c.pt) := by
  obtain ⟨i, x⟩ := v
  obtain ⟨j, y⟩ := w
  obtain rfl : i = 1 := hv
  obtain rfl : j = 1 := hw
  refine congrArg ComposableArrows.mk₁ (Category.id_comp _)

theorem yonedaEquiv_symm_nerve_app (Z : C)
    (e : (Δ[0] : SSet.{u}) _⦋1⦌) :
    (SSet.yonedaEquiv.symm
        (nerveEquiv.symm Z : (nerve C) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ nerve C).app _ e =
      (ComposableArrows.mk₁ (𝟙 Z) : (nerve C) _⦋1⦌) := by
  have degen : stdSimplex.objEquiv e = SimplexCategory.σ 0 := by
    ext j
    refine congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  change (nerve C).map (stdSimplex.objEquiv e).op (nerveEquiv.symm Z) = _
  rw [degen]
  exact nerve.σ₀_mk₀_eq Z

/-- The legs and the apex of a pushout cocone are compatible, hence define a vertex of the
pullback `coconeSpace`: at `0` the legs are the span, at `1` they are constant at the apex. -/
theorem coconeLegs_condition {P Q R : C} {f : P ⟶ Q} {g : P ⟶ R}
    (c : PushoutCocone f g) :
    SSet.yonedaEquiv.symm (coconeLegsVertex c) ≫ lift
        ((ihom (Λ[2, 0] : SSet.{u})).map
          ((nerve C).evVertex 0))
        ((ihom (Λ[2, 0] : SSet.{u})).map
          ((nerve C).evVertex 1)) =
      SSet.yonedaEquiv.symm (nerveEquiv.symm c.pt) ≫ lift
        (const (diagramVertex
          (hornSpan.{u} (edgeOf f) (edgeOf g) ≫ (nerve C).toEHomStdSimplexZero)))
        (curry
          (snd _ (nerve C) ≫ (nerve C).toEHomStdSimplexZero)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · -- the component at `0`
    have point (T : SSet.{u}) (y : T _⦋0⦌) :
        (const y : (Δ[0] : SSet.{u}) ⟶ T) = SSet.yonedaEquiv.symm y :=
      SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply])
    have atSpan := point _ (diagramVertex
      (hornSpan.{u} (edgeOf f) (edgeOf g) ≫ (nerve C).toEHomStdSimplexZero))
    simp only [Category.assoc, lift_fst]
    apply (expIhom _ _).Φ.injective
    apply (expSHom _ _).Φ.injective
    rw [uncurry_comp_map, expSHom_evVertex,
      expSHom_coconeLegs, comp_const, atSpan,
      diagramVertex, Equiv.symm_apply_apply]
    change _ = (expSHom _ _).Φ (uncurry (curry _))
    rw [uncurry_curry, ← Category.assoc,
      (expSHom _ _).nat, expSHom_toEHom,
      whiskerLeft_snd, whisker_const_eq, Category.assoc,
      ← legsMap_restrict_zero c,
      ← Category.assoc (fst _ _), comp_lift,
      comp_const, fst_lift_eq]
  · -- the component at `1`, compared on edges
    simp only [Category.assoc, lift_snd]
    apply (expIhom _ _).Φ.injective
    apply (expSHom _ _).Φ.injective
    rw [uncurry_comp_map,
      expSHom_evVertex, expSHom_coconeLegs]
    change _ = (expSHom _ _).Φ (uncurry (_ ≫ curry _))
    rw [uncurry_natural_left, uncurry_curry,
      ← Category.assoc, whiskerLeft_snd, (expSHom _ _).nat,
      expSHom_toEHom, whiskerLeft_snd]
    apply esep_nerve C
    intro e
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
      legsMap_app_one, coconeFunctor_map_of_fst_one c rfl rfl,
      NatTrans.comp_app, ConcreteCategory.comp_apply,
      NatTrans.comp_app, ConcreteCategory.comp_apply,
      yonedaEquiv_symm_nerve_app]

/-- A pushout cocone `c` of `C` under `f` and `g` gives a vertex of the cocone space of the span
`hornSpan (edgeOf f) (edgeOf g)` in `nerve C`, with legs `coconeLegsVertex c` and apex `c.pt`. -/
def coconeVertex {P Q R : C} {f : P ⟶ Q} {g : P ⟶ R}
    (c : PushoutCocone f g) :
    (coconeSpace
      (hornSpan.{u} (edgeOf f) (edgeOf g))) _⦋0⦌ :=
  SSet.yonedaEquiv <| pullback.lift
    (SSet.yonedaEquiv.symm (coconeLegsVertex c))
    (SSet.yonedaEquiv.symm (nerveEquiv.symm c.pt))
    (coconeLegs_condition c)

/-- Two `2`-simplices of a nerve agree as soon as their faces `d₂` and `d₀` do. -/
theorem nerve_eq_of_δ {x y : (nerve C) _⦋2⦌}
    (front : (nerve C).δ 2 x = (nerve C).δ 2 y)
    (back : (nerve C).δ 0 x = (nerve C).δ 0 y) :
    x = y := by
  obtain ⟨_, _, _, p, q, rfl⟩ := ComposableArrows.mk₂_surjective x
  obtain ⟨_, _, _, p', q', rfl⟩ := ComposableArrows.mk₂_surjective y
  rw [nerve.δ₂_mk₂_eq, nerve.δ₂_mk₂_eq] at front
  rw [nerve.δ₀_mk₂_eq, nerve.δ₀_mk₂_eq] at back
  refine ComposableArrows.ext₂_of_arrow ?_ ?_
  · exact congrArg (fun G : ComposableArrows C 1 => Arrow.mk (G.map' 0 1)) front
  · exact congrArg (fun G : ComposableArrows C 1 => Arrow.mk (G.map' 0 1)) back

theorem map_map_id {X : SSet.{u}} {k l : ℕ}
    (r : ⦋l⦌ ⟶ ⦋k⦌) (t : ⦋k⦌ ⟶ ⦋l⦌)
    (hrt : r ≫ t = 𝟙 _) (x : X _⦋l⦌) :
    X.map r.op (X.map t.op x) = x := by
  rw [← Functor.map_comp_apply, ← op_comp, hrt]
  rw [op_id, Functor.map_id_apply]

theorem map_map_swap {X : SSet.{u}} {i j j' k : ℕ}
    (r : ⦋i⦌ ⟶ ⦋j⦌) (t : ⦋j⦌ ⟶ ⦋k⦌)
    (r' : ⦋i⦌ ⟶ ⦋j'⦌) (t' : ⦋j'⦌ ⟶ ⦋k⦌)
    (sq : r ≫ t = r' ≫ t') (x : X _⦋k⦌) :
    X.map r.op (X.map t.op x) =
      X.map r'.op (X.map t'.op x) := by
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, sq]

theorem δ_app {S T : SSet.{u}} (r : S ⟶ T) {m : ℕ}
    (j : Fin (m + 2)) (s : S _⦋m + 1⦌) :
    T.δ j (r.app _ s) = r.app _ (S.δ j s) := by
  exact (NatTrans.naturality_apply r (SimplexCategory.δ j).op s).symm

/-- Two maps `Δ¹ × (L × Δ¹) ⟶ N C` are equal if they agree on the faces `{i} × L × Δ¹` and
`Δ¹ × L × {i}`, since the edge `(x, l, y)` factors as `(x, l, y₀)` followed by `(x₁, l₁, y)`. -/
theorem nerve_hom_ext_faces {L : SSet.{u}}
    (G H : (Δ[1] : SSet.{u}) ⊗ (L ⊗ Δ[1]) ⟶ nerve C)
    (sides : ∀ (i : (Δ[1] : SSet.{u}) _⦋0⦌) (l : L _⦋1⦌)
      (y : (Δ[1] : SSet.{u}) _⦋1⦌),
      G.app _ (((Δ[1] : SSet.{u}).σ 0 i, (l, y)) :
          ((Δ[1] : SSet.{u}) ⊗ (L ⊗ Δ[1])) _⦋1⦌) =
        H.app _ ((Δ[1] : SSet.{u}).σ 0 i, (l, y)))
    (caps : ∀ (x : (Δ[1] : SSet.{u}) _⦋1⦌) (l : L _⦋1⦌)
      (i : (Δ[1] : SSet.{u}) _⦋0⦌),
      G.app _ ((x, (l, (Δ[1] : SSet.{u}).σ 0 i)) :
          ((Δ[1] : SSet.{u}) ⊗ (L ⊗ Δ[1])) _⦋1⦌) =
        H.app _ (x, (l, (Δ[1] : SSet.{u}).σ 0 i))) :
    G = H := by
  apply esep_nerve C
  rintro ⟨x, l, y⟩
  -- the simplicial identities for the faces of the triangle `τ` below
  have id₂₁ : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ := by
    ext t; fin_cases t <;> rfl
  have id₀₀ : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by
    ext t; fin_cases t <;> rfl
  have id₁₀ : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by
    ext t; fin_cases t <;> rfl
  have id₁₁ : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ := by
    ext t; fin_cases t <;> rfl
  have sw₂₀ : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫
        SimplexCategory.δ (1 : Fin 2) := by
    ext t; fin_cases t <;> rfl
  have sw₀₁ : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫
        SimplexCategory.δ (0 : Fin 2) := by
    ext t; fin_cases t <;> rfl
  -- its long edge is `(x, l, y)`, and its short edges lie on the given faces
  let τ : ((Δ[1] : SSet.{u}) ⊗ (L ⊗ Δ[1])) _⦋2⦌ :=
    ((Δ[1] : SSet.{u}).σ 1 x, (L.σ 1 l, (Δ[1] : SSet.{u}).σ 0 y))
  have long : ((Δ[1] : SSet.{u}) ⊗ (L ⊗ Δ[1])).δ 1 τ = (x, (l, y)) :=
    Prod.ext (map_map_id _ _ id₁₁ x)
      (Prod.ext (map_map_id _ _ id₁₁ l) (map_map_id _ _ id₁₀ y))
  have front : ((Δ[1] : SSet.{u}) ⊗ (L ⊗ Δ[1])).δ 2 τ =
      (x, (l, (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 1 y))) :=
    Prod.ext (map_map_id _ _ id₂₁ x)
      (Prod.ext (map_map_id _ _ id₂₁ l) (map_map_swap _ _ _ _ sw₂₀ y))
  have back : ((Δ[1] : SSet.{u}) ⊗ (L ⊗ Δ[1])).δ 0 τ =
      ((Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 0 x), (L.σ 0 (L.δ 0 l), y)) :=
    Prod.ext (map_map_swap _ _ _ _ sw₀₁ x)
      (Prod.ext (map_map_swap _ _ _ _ sw₀₁ l) (map_map_id _ _ id₀₀ y))
  have agree : G.app _ τ = H.app _ τ := by
    apply nerve_eq_of_δ
    · rw [δ_app, δ_app, front]
      exact caps _ _ _
    · rw [δ_app, δ_app, back]
      exact sides _ _ _
  have key := (δ_app G 1 τ).symm.trans
    ((congrArg ((nerve C).δ 1) agree).trans (δ_app H 1 τ))
  rw [long] at key
  exact key

section CoconeSpace

variable {J : SSet.{u}} {dg : J ⟶ nerve C}

theorem yonedaEquiv_symm_app_eq {A B : SSet.{u}} {m : ℕ}
    (t : A ⟶ B) (a : A _⦋m⦌) :
    SSet.yonedaEquiv.symm (t.app _ a) = SSet.yonedaEquiv.symm a ≫ t := by
  rw [Equiv.symm_apply_eq, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The constant map `Δ[0] ⟶ A` at `a` sends every `1`-simplex to the degenerate edge `σ₀ a`. -/
theorem const_app_one {A : SSet.{u}} (a : A _⦋0⦌)
    (s : (Δ[0] : SSet.{u}) _⦋1⦌) :
    (const (X := Δ[0]) a).app _ s = A.σ 0 a := by
  refine congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => A.map θ.op a) ?_
  ext t
  refine congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

/-- The legs of an `m`-simplex of the cocone space, transposed to a map
`Δ¹ × (J × Δᵐ) ⟶ N C`; the leading factor `Δ¹` is the direction of the cocone. -/
def simplexLegs {m : ℕ} (s : (coconeSpace dg) _⦋m⦌) :
    (Δ[1] : SSet.{u}) ⊗ (J ⊗ Δ[m]) ⟶ nerve C :=
  (expSHom Δ[1] (nerve C)).Φ <| (expIhom J _).Φ <|
    SSet.yonedaEquiv.symm <|
      (pullback.fst _ _ : coconeSpace dg ⟶ _).app _ s

theorem simplexLegs_map {k m : ℕ} (θ : ⦋k⦌ ⟶ ⦋m⦌)
    (s : (coconeSpace dg) _⦋m⦌) :
    simplexLegs ((coconeSpace dg).map θ.op s) =
      (Δ[1] : SSet.{u}) ◁ (J ◁ SSet.stdSimplex.map θ) ≫ simplexLegs s := by
  rw [simplexLegs, simplexLegs,
    ← (expSHom Δ[1] _).nat, ← (expIhom J _).nat,
    SSet.yonedaEquiv_symm_naturality_left,
    NatTrans.naturality_apply]

theorem simplexLegs_cond {m : ℕ} (s : (coconeSpace dg) _⦋m⦌) :
    SSet.yonedaEquiv.symm ((pullback.fst _ _ : coconeSpace dg ⟶ _).app _ s) ≫
        lift ((ihom J).map ((nerve C).evVertex 0))
          ((ihom J).map ((nerve C).evVertex 1)) =
      SSet.yonedaEquiv.symm ((pullback.snd _ _ : coconeSpace dg ⟶ _).app _ s) ≫
        lift (const (diagramVertex (dg ≫ (nerve C).toEHomStdSimplexZero)))
          (curry (snd J (nerve C) ≫ (nerve C).toEHomStdSimplexZero)) := by
  rw [yonedaEquiv_symm_app_eq, yonedaEquiv_symm_app_eq]
  rw [Category.assoc, Category.assoc, pullback.condition]

/-- The legs restricted to `{i} × J × Δᵐ` are the evaluation at the vertex `i`, and this is what
the pullback condition controls. -/
theorem simplexLegs_face {m : ℕ} (s : (coconeSpace dg) _⦋m⦌) (i : Fin 2) :
    (const (stdSimplex.obj₀Equiv.symm i :
        (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (J ⊗ Δ[m]) ≫
        simplexLegs s =
      (expSHom Δ[0] (nerve C)).Φ ((expIhom J _).Φ
        (SSet.yonedaEquiv.symm ((pullback.fst _ _ : coconeSpace dg ⟶ _).app _ s) ≫
          (ihom J).map ((nerve C).evVertex i))) := by
  rw [uncurry_comp_map,
    expSHom_evVertex]
  rfl

theorem simplexLegs_face_zero {m : ℕ} (s s' : (coconeSpace dg) _⦋m⦌) :
    (const (stdSimplex.obj₀Equiv.symm 0 :
        (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (J ⊗ Δ[m]) ≫
        simplexLegs s =
      (const (stdSimplex.obj₀Equiv.symm 0 :
        (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (J ⊗ Δ[m]) ≫
        simplexLegs s' := by
  have hs := congrArg (· ≫ fst _ _) (simplexLegs_cond s)
  have hs' := congrArg (· ≫ fst _ _) (simplexLegs_cond s')
  simp only [Category.assoc, lift_fst, comp_const] at hs hs'
  rw [simplexLegs_face, simplexLegs_face, hs.trans hs'.symm]

theorem simplexLegs_face_one {m : ℕ} (s s' : (coconeSpace dg) _⦋m⦌)
    (apex : (pullback.snd _ _ : coconeSpace dg ⟶ _).app _ s =
      (pullback.snd _ _ : coconeSpace dg ⟶ _).app _ s') :
    (const (stdSimplex.obj₀Equiv.symm 1 :
        (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (J ⊗ Δ[m]) ≫
        simplexLegs s =
      (const (stdSimplex.obj₀Equiv.symm 1 :
        (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (J ⊗ Δ[m]) ≫
        simplexLegs s' := by
  have hs := congrArg (· ≫ snd _ _) (simplexLegs_cond s)
  have hs' := congrArg (· ≫ snd _ _) (simplexLegs_cond s')
  simp only [Category.assoc, lift_snd] at hs hs'
  rw [apex] at hs
  rw [simplexLegs_face, simplexLegs_face, hs.trans hs'.symm]

/-- Two edges `x ⟶ y` of `coconeSpace dg` are equal if their apex edges are, i.e. their images
under the second projection of the pullback. -/
theorem coconeSpace_edge_ext {x y : (coconeSpace dg) _⦋0⦌}
    (α β : (coconeSpace dg).Edge x y)
    (apex : (pullback.snd _ _ : coconeSpace dg ⟶ _).app _ α.edge =
      (pullback.snd _ _ : coconeSpace dg ⟶ _).app _ β.edge) :
    α = β := by
  -- the apex edges agree, so only the legs remain
  suffices legs : simplexLegs α.edge = simplexLegs β.edge by
    apply Edge.ext
    refine SSet.yonedaEquiv.symm.injective ?_
    apply pullback.hom_ext <;> rw [← yonedaEquiv_symm_app_eq, ← yonedaEquiv_symm_app_eq]
    · exact (expIhom J _).Φ.injective ((expSHom Δ[1] _).Φ.injective legs)
    · rw [apex]
  -- the legs agree over the common endpoints of the two edges
  have onEnds (j : Fin 2) :
      (Δ[1] : SSet.{u}) ◁ (J ◁ SSet.stdSimplex.map (SimplexCategory.δ j)) ≫
          simplexLegs α.edge =
        (Δ[1] : SSet.{u}) ◁ (J ◁ SSet.stdSimplex.map (SimplexCategory.δ j)) ≫
          simplexLegs β.edge := by
    iterate 2 rw [← simplexLegs_map]
    fin_cases j
    · exact congrArg simplexLegs (α.tgt_eq.trans β.tgt_eq.symm)
    · exact congrArg simplexLegs (α.src_eq.trans β.src_eq.symm)
  apply nerve_hom_ext_faces
  · -- the faces at the two ends of the cocone direction
    intro z l w
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
    let o : (Δ[0] : SSet.{u}) _⦋1⦌ := stdSimplex.const 0 0 _
    have slide (M : (Δ[1] : SSet.{u}) ⊗ (J ⊗ Δ[1]) ⟶ nerve C) :
        M.app _ (((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm j), (l, w)) :
          ((Δ[1] : SSet.{u}) ⊗ (J ⊗ Δ[1])) _⦋1⦌) =
        ((const (stdSimplex.obj₀Equiv.symm j :
            (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (J ⊗ Δ[1]) ≫
          M).app _ (o, (l, w)) := by
      exact congrArg (M.app _)
        (Prod.ext (const_app_one (stdSimplex.obj₀Equiv.symm j) o).symm rfl)
    rw [slide, slide]
    fin_cases j
    · exact congrArg (fun M : (Δ[0] : SSet.{u}) ⊗ (J ⊗ Δ[1]) ⟶ nerve C => M.app _ (o, (l, w)))
        (simplexLegs_face_zero α.edge β.edge)
    · exact congrArg (fun M : (Δ[0] : SSet.{u}) ⊗ (J ⊗ Δ[1]) ⟶ nerve C => M.app _ (o, (l, w)))
        (simplexLegs_face_one α.edge β.edge apex)
  · -- the faces over the endpoints of the edges
    intro w l z
    obtain ⟨j, rfl⟩ : ∃ j : Fin 2, (SSet.stdSimplex.map (SimplexCategory.δ j)).app _
        (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) = z := by
      obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
      refine ⟨1 - k, ?_⟩
      refine stdSimplex.obj₀Equiv.injective ?_
      fin_cases k <;> rfl
    have slide (M : (Δ[1] : SSet.{u}) ⊗ (J ⊗ Δ[1]) ⟶ nerve C) :
        M.app _ ((w, (l, (Δ[1] : SSet.{u}).σ 0
          ((SSet.stdSimplex.map (SimplexCategory.δ j)).app _
            (stdSimplex.obj₀Equiv.symm 0 :
              (Δ[0] : SSet.{u}) _⦋0⦌)))) : ((Δ[1] : SSet.{u}) ⊗ (J ⊗ Δ[1])) _⦋1⦌) =
        ((Δ[1] : SSet.{u}) ◁ (J ◁ SSet.stdSimplex.map (SimplexCategory.δ j)) ≫ M).app _
          (w, (l, (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0))) := by
      exact congrArg (M.app _) <| Prod.ext rfl <| Prod.ext rfl
        (NatTrans.naturality_apply _ _ _).symm
    rw [slide, slide, onEnds]

/-- At the end `0` of the cocone direction, the legs of a cocone restrict to the diagram `dg`. -/
theorem simplexLegs_face_zero_eq (s : (coconeSpace dg) _⦋0⦌) :
    (const (stdSimplex.obj₀Equiv.symm 0 :
        (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (J ⊗ Δ[0]) ≫
        simplexLegs s =
      snd _ _ ≫ fst _ _ ≫ dg := by
  have point (T : SSet.{u}) (y : T _⦋0⦌) :
      (const y : (Δ[0] : SSet.{u}) ⟶ T) = SSet.yonedaEquiv.symm y := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  have atDiagram := point _ (diagramVertex (dg ≫ (nerve C).toEHomStdSimplexZero))
  have hs := congrArg (· ≫ fst _ _) (simplexLegs_cond s)
  simp only [Category.assoc, lift_fst, comp_const] at hs
  rw [simplexLegs_face, hs, atDiagram, diagramVertex, Equiv.symm_apply_apply]
  change (expSHom _ _).Φ (uncurry (curry _)) = _
  rw [uncurry_curry, ← Category.assoc,
    (expSHom _ _).nat, expSHom_toEHom,
    whiskerLeft_snd]

/-- At the end `1` of the cocone direction, the legs of a cocone are constant at the apex. -/
theorem simplexLegs_face_one_eq (s : (coconeSpace dg) _⦋0⦌) :
    (const (stdSimplex.obj₀Equiv.symm 1 :
        (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (J ⊗ Δ[0]) ≫
        simplexLegs s =
      snd _ _ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm (coconeApex s) := by
  have hs := congrArg (· ≫ snd _ _) (simplexLegs_cond s)
  simp only [Category.assoc, lift_snd] at hs
  rw [simplexLegs_face, hs]
  change (expSHom _ _).Φ (uncurry (_ ≫ curry _)) = _
  rw [uncurry_natural_left, uncurry_curry,
    ← Category.assoc, whiskerLeft_snd, (expSHom _ _).nat,
    expSHom_toEHom, whiskerLeft_snd]
  rfl

end CoconeSpace

section CoconeLegs

variable {K : SSet.{u}}
  {p : K ⟶ nerve C}

/-- The vertex `0` of `Δ¹`, where the interval starts. -/
abbrev v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

/-- The vertex `1` of `Δ¹`, where the interval ends. -/
abbrev v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 1

/-- The unique `1`-simplex of `Δ⁰`. -/
abbrev t₁ : (Δ[0] : SSet.{u}) _⦋1⦌ :=
  stdSimplex.const 0 0 _

/-- The unique `2`-simplex of `Δ⁰`. -/
abbrev t₂ : (Δ[0] : SSet.{u}) _⦋2⦌ :=
  stdSimplex.const 0 0 _

theorem pt_eq {m : ℕ} (s t : (Δ[0] : SSet.{u}) _⦋m⦌) : s = t := by
  refine SSet.stdSimplex.ext _ _ fun _ => ?_
  exact Subsingleton.elim (α := Fin 1) _ _

theorem δ_one_ι₁ : (Δ[1] : SSet.{u}).δ 1 ι₁ = v₀ := by
  refine SSet.stdSimplex.ext _ _ fun t => ?_
  fin_cases t
  rfl

theorem δ_zero_ι₁ : (Δ[1] : SSet.{u}).δ 0 ι₁ = v₁ := by
  refine SSet.stdSimplex.ext _ _ fun t => ?_
  fin_cases t
  rfl

open SimplexCategory in
theorem sδσ₂₀ :
    δ (2 : Fin 3) ≫ σ (0 : Fin 2) =
      σ (0 : Fin 1) ≫ δ (1 : Fin 2) := by
  ext t
  fin_cases t <;> rfl

open SimplexCategory in
theorem sδσ₂₁ :
    δ (2 : Fin 3) ≫ σ (1 : Fin 2) = 𝟙 _ := by
  ext t
  fin_cases t <;> rfl

open SimplexCategory in
theorem sδσ₀₀ :
    δ (0 : Fin 3) ≫ σ (0 : Fin 2) = 𝟙 _ := by
  ext t
  fin_cases t <;> rfl

open SimplexCategory in
theorem sδσ₀₁ :
    δ (0 : Fin 3) ≫ σ (1 : Fin 2) =
      σ (0 : Fin 1) ≫ δ (0 : Fin 2) := by
  ext t
  fin_cases t <;> rfl

open SimplexCategory in
theorem sδσ₁₀ :
    δ (1 : Fin 3) ≫ σ (0 : Fin 2) = 𝟙 _ := by
  ext t
  fin_cases t <;> rfl

open SimplexCategory in
theorem sδσ₁₁ :
    δ (1 : Fin 3) ≫ σ (1 : Fin 2) = 𝟙 _ := by
  ext t
  fin_cases t <;> rfl

theorem δδ_swap {A : SSet.{u}}
    (a : Fin 2) (b : Fin 3) (a' : Fin 2) (b' : Fin 3)
    (sq : SimplexCategory.δ a ≫ SimplexCategory.δ b =
      SimplexCategory.δ a' ≫ SimplexCategory.δ b')
    (t : A _⦋2⦌) : A.δ a (A.δ b t) = A.δ a' (A.δ b' t) := by
  exact map_map_swap _ _ _ _ sq t

theorem δ_σ_zero {A : SSet.{u}} (j : Fin 2) (a : A _⦋0⦌) :
    A.δ j (A.σ 0 a) = a := by
  have retr : SimplexCategory.δ j ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ := by
    ext t
    fin_cases j <;> fin_cases t <;> rfl
  exact map_map_id _ _ retr a

theorem simplexLegs_app_zero (s : (coconeSpace p) _⦋0⦌)
    (e : K _⦋1⦌) :
    (simplexLegs s).app _
        (((Δ[1] : SSet.{u}).σ 0 v₀, (e, t₁)) :
          ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) =
      p.app _ e := by
  rw [← const_app_one v₀ t₁]
  exact congrArg (fun M : (Δ[0] : SSet.{u}) ⊗ (K ⊗ Δ[0]) ⟶ nerve C =>
    M.app _ ((t₁, (e, t₁)) : ((Δ[0] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌))
    (simplexLegs_face_zero_eq s)

theorem simplexLegs_app_one (s : (coconeSpace p) _⦋0⦌)
    (e : K _⦋1⦌) :
    (simplexLegs s).app _
        (((Δ[1] : SSet.{u}).σ 0 v₁, (e, t₁)) :
          ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) =
      (nerve C).σ 0 (coconeApex s) := by
  have degen : stdSimplex.objEquiv t₁.{u} = SimplexCategory.σ 0 := by
    ext t
    refine congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  rw [← const_app_one v₁ t₁]
  refine (congrArg (fun M : (Δ[0] : SSet.{u}) ⊗ (K ⊗ Δ[0]) ⟶ nerve C =>
    M.app _ ((t₁, (e, t₁)) : ((Δ[0] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌))
    (simplexLegs_face_one_eq s)).trans ?_
  change (nerve C).map (stdSimplex.objEquiv t₁.{u}).op _ = _
  rw [degen]
  rfl

/-- For an edge `e` of `K`, the `2`-simplex `(0, e₀) → (0, e₁) → (1, e₁)` in the domain of the
legs. -/
def triOne (e : K _⦋1⦌) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋2⦌ :=
  ((Δ[1] : SSet.{u}).σ 0 ι₁, (K.σ 1 e, t₂))

/-- For an edge `e` of `K`, the `2`-simplex `(0, e₀) → (1, e₀) → (1, e₁)` in the domain of the
legs. -/
def triTwo (e : K _⦋1⦌) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋2⦌ :=
  ((Δ[1] : SSet.{u}).σ 1 ι₁, (K.σ 0 e, t₂))

theorem triOne_δ₂ (e : K _⦋1⦌) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 2 (triOne e) =
    ((Δ[1] : SSet.{u}).σ 0 v₀, (e, t₁)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (pt_eq _ _))
  · exact (map_map_swap _ _ _ _ sδσ₂₀ _).trans (congrArg _ δ_one_ι₁)
  · exact map_map_id _ _ sδσ₂₁ e

theorem triOne_δ₀ (e : K _⦋1⦌) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 0 (triOne e) =
    (ι₁, (K.σ 0 (K.δ 0 e), t₁)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (pt_eq _ _))
  · exact map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₀₀ ι₁
  · exact map_map_swap _ _ _ _ sδσ₀₁ e

theorem triOne_δ₁ (e : K _⦋1⦌) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 1 (triOne e) =
    (ι₁, (e, t₁)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (pt_eq _ _))
  · exact map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₁₀ ι₁
  · exact map_map_id _ _ sδσ₁₁ e

theorem triTwo_δ₂ (e : K _⦋1⦌) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 2 (triTwo e) =
    (ι₁, (K.σ 0 (K.δ 1 e), t₁)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (pt_eq _ _))
  · exact map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₂₁ ι₁
  · exact map_map_swap _ _ _ _ sδσ₂₀ e

theorem triTwo_δ₀ (e : K _⦋1⦌) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 0 (triTwo e) =
    ((Δ[1] : SSet.{u}).σ 0 v₁, (e, t₁)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (pt_eq _ _))
  · exact (map_map_swap _ _ _ _ sδσ₀₁ _).trans (congrArg _ δ_zero_ι₁)
  · exact map_map_id _ _ sδσ₀₀ e

theorem triTwo_δ₁ (e : K _⦋1⦌) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])).δ 1 (triTwo e) =
    (ι₁, (e, t₁)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (pt_eq _ _))
  · exact map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₁₁ ι₁
  · exact map_map_id _ _ sδσ₁₀ e

/-- The triangle of `nerve C` to which the legs of `d` send `triOne e`. -/
abbrev legTriOne (d : (coconeSpace p) _⦋0⦌) (e : K _⦋1⦌) : (nerve C) _⦋2⦌ :=
  (simplexLegs d).app _ (triOne e)

/-- The triangle of `nerve C` to which the legs of `d` send `triTwo e`. -/
abbrev legTriTwo (d : (coconeSpace p) _⦋0⦌) (e : K _⦋1⦌) : (nerve C) _⦋2⦌ :=
  (simplexLegs d).app _ (triTwo e)

theorem legTriOne_δ₂ (d : (coconeSpace p) _⦋0⦌) (e : K _⦋1⦌) :
    (nerve C).δ 2 (legTriOne d e) = p.app _ e := by
  rw [δ_app, triOne_δ₂]
  exact simplexLegs_app_zero d e

theorem legTriOne_δ₁ (d : (coconeSpace p) _⦋0⦌) (e : K _⦋1⦌) :
    (nerve C).δ 1 (legTriOne d e) = (nerve C).δ 1 (legTriTwo d e) := by
  rw [δ_app, triOne_δ₁, δ_app, triTwo_δ₁]

theorem legTriTwo_δ₀ (d : (coconeSpace p) _⦋0⦌) (e : K _⦋1⦌) :
    (nerve C).δ 0 (legTriTwo d e) = (nerve C).σ 0 (coconeApex d) := by
  rw [δ_app, triTwo_δ₀]
  exact simplexLegs_app_one d e

theorem legTriTwo_δ₂ (d : (coconeSpace p) _⦋0⦌) (e : K _⦋1⦌) :
    (nerve C).δ 2 (legTriTwo d e) =
      (simplexLegs d).app _ ((ι₁, (K.σ 0 (K.δ 1 e), t₁)) :
        ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) := by
  rw [δ_app]
  exact congrArg ((simplexLegs d).app _) (triTwo_δ₂ e)

theorem legTri_apex (d : (coconeSpace p) _⦋0⦌) (e : K _⦋1⦌) :
    (nerve C).δ 0 ((nerve C).δ 1 (legTriOne d e)) = coconeApex d := by
  rw [legTriOne_δ₁]
  rw [δδ_swap 0 1 0 0 (by ext j; fin_cases j; rfl)]
  rw [legTriTwo_δ₀, δ_σ_zero]

variable {a b : C} {g : a ⟶ b}

theorem legTri_base (d : (coconeSpace p) _⦋0⦌) {e : K _⦋1⦌} (he : p.app _ e = (edgeOf g).edge) :
    (nerve C).δ 1 ((nerve C).δ 1 (legTriOne d e)) = nerveEquiv.symm a := by
  rw [δδ_swap 1 1 1 2 (by ext j; fin_cases j; rfl)]
  rw [legTriOne_δ₂, he]
  exact (edgeOf g).src_eq

/-- For an edge `e` of the diagram sent to `g : a ⟶ b`, the leg `b ⟶ apex` of the cocone `v`. -/
def legEdge (v : (coconeSpace p) _⦋0⦌) {e : K _⦋1⦌} (he : p.app _ e = (edgeOf g).edge) :
    (nerve C).Edge (nerveEquiv.symm b) (coconeApex v) :=
  Edge.mk ((nerve C).δ 0 (legTriOne v e))
    (by
      rw [δδ_swap 1 0 0 2 (by ext j; fin_cases j; rfl)]
      rw [legTriOne_δ₂, he]
      exact (edgeOf g).tgt_eq)
    (by
      rw [δδ_swap 0 0 0 1 (by ext j; fin_cases j; rfl)]
      exact legTri_apex v e)

/-- The edge `a ⟶ apex` running diagonally across the square of legs over `e`. -/
def diagEdge (v : (coconeSpace p) _⦋0⦌) {e : K _⦋1⦌} (he : p.app _ e = (edgeOf g).edge) :
    (nerve C).Edge (nerveEquiv.symm a) (coconeApex v) :=
  Edge.mk ((nerve C).δ 1 (legTriOne v e)) (legTri_base v he) (legTri_apex v e)

/-- The leg `a ⟶ apex` sitting over the source vertex of `e`. -/
def baseEdge (v : (coconeSpace p) _⦋0⦌) {e : K _⦋1⦌} (he : p.app _ e = (edgeOf g).edge) :
    (nerve C).Edge (nerveEquiv.symm a) (coconeApex v) :=
  Edge.mk ((nerve C).δ 2 (legTriTwo v e))
    (by
      rw [δδ_swap 1 2 1 1 (by ext j; fin_cases j; rfl)]
      rw [← legTriOne_δ₁]
      exact legTri_base v he)
    (by
      rw [δδ_swap 0 2 1 0 (by ext j; fin_cases j; rfl)]
      rw [legTriTwo_δ₀, δ_σ_zero])

/-- Precomposing the leg at the target of `e` with `g` gives the leg at the source of `e`. -/
theorem legEdge_comm (d : (coconeSpace p) _⦋0⦌) {e : K _⦋1⦌} (he : p.app _ e = (edgeOf g).edge) :
    g ≫ nerve.homEquiv (legEdge d he) = nerve.homEquiv (baseEdge d he) := by
  have upper := nerve.homEquiv_comp (Edge.CompStruct.mk (legTriTwo d e)
    (e₀₁ := baseEdge d he) (e₁₂ := Edge.id (coconeApex d)) (e₀₂ := diagEdge d he)
    rfl (legTriTwo_δ₀ d e) (legTriOne_δ₁ d e).symm)
  have lower := nerve.homEquiv_comp (Edge.CompStruct.mk (legTriOne d e)
    (e₀₁ := edgeOf g) (e₁₂ := legEdge d he) (e₀₂ := diagEdge d he)
    (by rw [legTriOne_δ₂, he]) rfl rfl)
  rw [nerve.homEquiv_edgeMk] at lower
  refine lower.trans (upper.symm.trans ?_)
  exact (congrArg (nerve.homEquiv (baseEdge d he) ≫ ·) (nerve.homEquiv_id _)).trans
    (Category.comp_id _)

end CoconeLegs

section CoconeOfVertex

variable {x'' x y'' : C}
  {gpp : x'' ⟶ x} {fpp : x'' ⟶ y''}

theorem hornSpan_app_ι₀₁ :
    (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)).app _
        (SSet.yonedaEquiv horn₂₀.ι₀₁) = (edgeOf gpp).edge := by
  have restr : horn₂₀.ι₀₁ ≫ hornSpan.{u} (edgeOf gpp) (edgeOf fpp) =
      SSet.yonedaEquiv.symm (edgeOf gpp).edge := horn₂₀.isPushout.inl_desc _ _ _
  change SSet.yonedaEquiv (horn₂₀.ι₀₁ ≫ hornSpan.{u} (edgeOf gpp) (edgeOf fpp)) = _
  rw [restr, Equiv.apply_symm_apply]

theorem hornSpan_app_ι₀₂ :
    (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)).app _
        (SSet.yonedaEquiv horn₂₀.ι₀₂) = (edgeOf fpp).edge := by
  have restr : horn₂₀.ι₀₂ ≫ hornSpan.{u} (edgeOf gpp) (edgeOf fpp) =
      SSet.yonedaEquiv.symm (edgeOf fpp).edge := horn₂₀.isPushout.inr_desc _ _ _
  change SSet.yonedaEquiv (horn₂₀.ι₀₂ ≫ hornSpan.{u} (edgeOf gpp) (edgeOf fpp)) = _
  rw [restr, Equiv.apply_symm_apply]

theorem horn_δ_one_ι₀₁_ι₀₂ :
    (Λ[2, 0] : SSet.{u}).δ 1 (SSet.yonedaEquiv horn₂₀.ι₀₁) =
      (Λ[2, 0] : SSet.{u}).δ 1 (SSet.yonedaEquiv horn₂₀.ι₀₂) := by
  refine Subtype.ext (SSet.stdSimplex.ext _ _ fun j => ?_)
  fin_cases j
  rfl

/-- A vertex `v` of the cocone space of the span `hornSpan gpp fpp` in `nerve C` determines a
pushout cocone in `C`: its point is the apex of `v` and its two maps are the legs of `v`. -/
def coconeOfVertex
    (v : (coconeSpace (hornSpan.{u} (edgeOf gpp) (edgeOf fpp))) _⦋0⦌) :
    PushoutCocone gpp fpp :=
  PushoutCocone.mk
    (W := nerveEquiv (coconeApex v))
    (nerve.homEquiv (legEdge v hornSpan_app_ι₀₁))
    (nerve.homEquiv (legEdge v hornSpan_app_ι₀₂))
    (by
      rw [legEdge_comm, legEdge_comm]
      apply congrArg nerve.homEquiv
      apply Edge.ext
      change (nerve C).δ 2 (legTriTwo v _) = (nerve C).δ 2 (legTriTwo v _)
      rw [legTriTwo_δ₂, horn_δ_one_ι₀₁_ι₀₂, legTriTwo_δ₂])

end CoconeOfVertex

section PushoutNerve

variable {x'' x y'' : C}
  {gpp : x'' ⟶ x} {fpp : x'' ⟶ y''}

theorem mk₁_inj {a b : C}
    {f g : a ⟶ b}
    (same₁ : (ComposableArrows.mk₁ f : ComposableArrows C 1) = ComposableArrows.mk₁ g) :
    f = g := by
  have same : edgeOf f = edgeOf g := Edge.ext same₁
  refine (nerve.homEquiv_edgeMk f).symm.trans (Eq.trans ?_ (nerve.homEquiv_edgeMk g))
  exact congrArg _ same

theorem nerve_δ₁_eq {σ : (nerve C) _⦋2⦌}
    {a b c : C} {f : a ⟶ b} {g : b ⟶ c}
    (face₂ : (nerve C).δ 2 σ = ComposableArrows.mk₁ f)
    (face₀ : (nerve C).δ 0 σ = ComposableArrows.mk₁ g) :
    (nerve C).δ 1 σ =
      ComposableArrows.mk₁ (f ≫ g) := by
  have hσ : σ = ComposableArrows.mk₂ f g := nerve_eq_of_δ
    (face₂.trans (nerve.δ₂_mk₂_eq f g).symm)
    (face₀.trans (nerve.δ₀_mk₂_eq f g).symm)
  exact (congrArg ((nerve C).δ 1) hσ).trans (nerve.δ₁_mk₂_eq f g)

theorem edge_mk₁ {a b : ComposableArrows C 0}
    (ε : (nerve C).Edge a b) :
    ε.edge = ComposableArrows.mk₁ (nerve.homEquiv ε) := by
  symm
  exact (nerve.mk₁_homEquiv_apply ε).trans (ComposableArrows.mk₁_hom _)

theorem simplexLegs_coconeVertex (c : PushoutCocone gpp fpp) :
    simplexLegs (coconeVertex c) = legsMap (coconeFunctor c) := by
  rw [simplexLegs, coconeVertex, ← SSet.yonedaEquiv_comp]
  rw [pullback.lift_fst, Equiv.symm_apply_apply]
  exact expSHom_coconeLegs c

theorem coconeApex_coconeVertex (c : PushoutCocone gpp fpp) :
    coconeApex (coconeVertex c) = nerveEquiv.symm c.pt := by
  rw [coconeApex, coconeVertex, ← SSet.yonedaEquiv_comp]
  rw [pullback.lift_snd]
  exact Equiv.apply_symm_apply SSet.yonedaEquiv _

/-- The corner of the horn `Λ[2, 0]`, that is, its vertex `0`. -/
abbrev hv₀ : (Λ[2, 0] : SSet.{u}) _⦋0⦌ :=
  (Λ[2, 0] : SSet.{u}).δ 1 (SSet.yonedaEquiv horn₂₀.ι₀₁)

/-- The end of the edge `0 → 1` of `Λ[2, 0]`, that is, its vertex `1`. -/
abbrev hv₁ : (Λ[2, 0] : SSet.{u}) _⦋0⦌ :=
  (Λ[2, 0] : SSet.{u}).δ 0 (SSet.yonedaEquiv horn₂₀.ι₀₁)

/-- The end of the edge `0 → 2` of `Λ[2, 0]`, that is, its vertex `2`. -/
abbrev hv₂ : (Λ[2, 0] : SSet.{u}) _⦋0⦌ :=
  (Λ[2, 0] : SSet.{u}).δ 0 (SSet.yonedaEquiv horn₂₀.ι₀₂)

theorem horn_vertex (w : (Λ[2, 0] : SSet.{u}) _⦋0⦌) :
    w = hv₀ ∨ w = hv₁ ∨ w = hv₂ := by
  obtain ⟨z, hz⟩ := w
  obtain ⟨m, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
  fin_cases m
  · left
    exact Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
  · right; left
    exact Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
  · right; right
    exact Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)

theorem coconeFunctor_leg (c : PushoutCocone gpp fpp) (i : WalkingSpan)
    (ψ : ((0 : Fin 2), i) ⟶ ((1 : Fin 2), i)) : (coconeFunctor c).map ψ = c.ι.app i := by
  obtain ⟨α, β⟩ := ψ
  obtain rfl : β = 𝟙 _ := Subsingleton.elim _ _
  exact Category.comp_id _

theorem coconeFunctor_apex (c : PushoutCocone gpp fpp) (i i' : WalkingSpan)
    (ψ : ((1 : Fin 2), i) ⟶ ((1 : Fin 2), i')) : (coconeFunctor c).map ψ = 𝟙 c.pt := by
  obtain ⟨α, β⟩ := ψ
  obtain rfl : α = 𝟙 _ := Subsingleton.elim _ _
  refine (Category.id_comp _).trans ?_
  rfl

theorem coconeFunctor_fst (c : PushoutCocone gpp fpp)
    (ψ : ((0 : Fin 2), WalkingSpan.zero) ⟶ ((0 : Fin 2), WalkingSpan.left)) :
    (coconeFunctor c).map ψ = gpp := by
  obtain ⟨α, β⟩ := ψ
  obtain rfl : β = WalkingSpan.Hom.fst := Subsingleton.elim _ _
  obtain rfl : α = 𝟙 _ := Subsingleton.elim _ _
  refine (Category.id_comp _).trans ?_
  rfl

theorem coconeFunctor_snd (c : PushoutCocone gpp fpp)
    (ψ : ((0 : Fin 2), WalkingSpan.zero) ⟶ ((0 : Fin 2), WalkingSpan.right)) :
    (coconeFunctor c).map ψ = fpp := by
  obtain ⟨α, β⟩ := ψ
  obtain rfl : β = WalkingSpan.Hom.snd := Subsingleton.elim _ _
  obtain rfl : α = 𝟙 _ := Subsingleton.elim _ _
  refine (Category.id_comp _).trans ?_
  rfl

theorem coconeVertex_leg (c : PushoutCocone gpp fpp) (w : (Λ[2, 0] : SSet.{u}) _⦋0⦌) :
    (simplexLegs (coconeVertex c)).app _
        ((ι₁, ((Λ[2, 0] : SSet.{u}).σ 0 w, t₁)) : LegShape.{u} _⦋1⦌) =
      ComposableArrows.mk₁ (c.ι.app (spanObj (stdSimplex.obj₀Equiv w.1))) := by
  rw [simplexLegs_coconeVertex]
  refine (legsMap_app_one _ _).trans ?_
  exact congrArg ComposableArrows.mk₁ (coconeFunctor_leg c _ _)

/-- A map `Δ¹ × (K × Δ⁰) ⟶ N C` is determined by its restrictions to the two ends `{w} × K` and to
the legs `Δ¹ × {z}` over the vertices `z` of `K`. -/
theorem nerve_hom_ext_faces₀ {K : SSet.{u}} (F F' : (Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0]) ⟶ nerve C)
    (onEnds : ∀ (w : (Δ[1] : SSet.{u}) _⦋0⦌) (e : K _⦋1⦌),
      F.app _ (((Δ[1] : SSet.{u}).σ 0 w, (e, t₁)) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) =
        F'.app _ ((Δ[1] : SSet.{u}).σ 0 w, (e, t₁)))
    (onLegs : ∀ z : K _⦋0⦌,
      F.app _ ((ι₁, (K.σ 0 z, t₁)) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) =
        F'.app _ (ι₁, (K.σ 0 z, t₁))) :
    F = F' := by
  apply esep_nerve C
  rintro ⟨r, k, t⟩
  obtain rfl : t = t₁ := pt_eq _ _
  rcases edge_cases r with hr | ⟨hr0, hr1⟩
  · -- the `Δ¹`-component is degenerate
    have hdeg : r = (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm (r 0)) := by
      apply SSet.stdSimplex.ext
      intro l
      fin_cases l
      · rfl
      · exact hr.symm
    rw [hdeg]
    exact onEnds _ _
  · -- the `Δ¹`-component is the identity edge, so we compare the triangles `triTwo k`
    have hid : r = ι₁ := SSet.stdSimplex.ext _ _ fun l => by
      fin_cases l
      · exact hr0
      · exact hr1
    subst hid
    have tri : F.app _ (triTwo k) = F'.app _ (triTwo k) := by
      apply nerve_eq_of_δ
      · rw [δ_app, δ_app, triTwo_δ₂]
        exact onLegs _
      · rw [δ_app, δ_app, triTwo_δ₀]
        exact onEnds _ _
    have diag := (δ_app F 1 _).symm.trans ((congrArg ((nerve C).δ 1) tri).trans (δ_app F' 1 _))
    rwa [triTwo_δ₁] at diag

theorem coconeSpace_vertex_ext {K : SSet.{u}} {p : K ⟶ nerve C}
    {d d' : (coconeSpace p) _⦋0⦌}
    (apex : coconeApex d = coconeApex d')
    (onLegs : ∀ z : K _⦋0⦌,
      (simplexLegs d).app _
          ((ι₁, (K.σ 0 z, t₁)) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) =
        (simplexLegs d').app _ (ι₁, (K.σ 0 z, t₁))) :
    d = d' := by
  have legs : simplexLegs d = simplexLegs d' := by
    refine nerve_hom_ext_faces₀ _ _ (fun w e => ?_) onLegs
    obtain ⟨m, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
    fin_cases m
    · exact (simplexLegs_app_zero d e).trans (simplexLegs_app_zero d' e).symm
    · refine (simplexLegs_app_one d e).trans ?_
      exact (congrArg _ apex).trans (simplexLegs_app_one d' e).symm
  refine SSet.yonedaEquiv.symm.injective ?_
  apply pullback.hom_ext <;> rw [← yonedaEquiv_symm_app_eq, ← yonedaEquiv_symm_app_eq]
  · exact (expIhom K _).Φ.injective ((expSHom Δ[1] _).Φ.injective legs)
  · exact congrArg SSet.yonedaEquiv.symm apex

theorem spanObj_hv {i : Fin 3}
    {v : (Λ[2, 0] : SSet.{u}) _⦋0⦌}
    (corner : v.1 = stdSimplex.obj₀Equiv.symm i) :
    spanObj (stdSimplex.obj₀Equiv v.1) = spanObj i := by
  have back := stdSimplex.obj₀Equiv.{u}.apply_symm_apply i
  rw [corner]
  exact congrArg spanObj back

theorem hv₀_val : (hv₀.{u}).1 = stdSimplex.obj₀Equiv.symm 0 := by
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  fin_cases l
  rfl

theorem hv₁_val : (hv₁.{u}).1 = stdSimplex.obj₀Equiv.symm 1 := by
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  fin_cases l
  rfl

theorem hv₂_val : (hv₂.{u}).1 = stdSimplex.obj₀Equiv.symm 2 := by
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  fin_cases l
  rfl

/-- Reading off the pushout cocone of a vertex `vtx` of the cocone space and then taking its
vertex returns `vtx`; so each vertex over a span in `nerve C` comes from a pushout cocone. -/
theorem coconeVertex_coconeOfVertex (vtx :
      (coconeSpace (hornSpan.{u} (edgeOf gpp) (edgeOf fpp))) _⦋0⦌) :
    coconeVertex (coconeOfVertex vtx) = vtx := by
  have sameApex : coconeApex (coconeVertex (coconeOfVertex vtx)) = coconeApex vtx :=
    (coconeApex_coconeVertex _).trans (nerveEquiv.symm_apply_apply _)
  refine coconeSpace_vertex_ext sameApex fun w => ?_
  rw [coconeVertex_leg]
  rcases horn_vertex w with rfl | rfl | rfl
  · rw [spanObj_hv hv₀_val]
    have comm := legEdge_comm vtx hornSpan_app_ι₀₁
    have base := edge_mk₁ (baseEdge vtx hornSpan_app_ι₀₁)
    refine (congrArg ComposableArrows.mk₁
      (PushoutCocone.condition_zero (coconeOfVertex vtx))).trans ?_
    refine (congrArg ComposableArrows.mk₁ comm).trans (base.symm.trans ?_)
    exact legTriTwo_δ₂ vtx (SSet.yonedaEquiv horn₂₀.ι₀₁)
  · rw [spanObj_hv hv₁_val]
    have face := δ_app (simplexLegs vtx) 0 (triOne (SSet.yonedaEquiv horn₂₀.ι₀₁))
    refine (edge_mk₁ (legEdge vtx hornSpan_app_ι₀₁)).symm.trans (face.trans ?_)
    exact congrArg _ (triOne_δ₀ _)
  · rw [spanObj_hv hv₂_val]
    have face := δ_app (simplexLegs vtx) 0 (triOne (SSet.yonedaEquiv horn₂₀.ι₀₂))
    refine (edge_mk₁ (legEdge vtx hornSpan_app_ι₀₂)).symm.trans (face.trans ?_)
    exact congrArg _ (triOne_δ₀ _)

/-- The product `Δ¹ × (Λ[2, 0] × Δ¹)`, the domain of the legs of an edge in a cocone space. -/
abbrev EShape : SSet.{u} :=
  (Δ[1] : SSet.{u}) ⊗ (Λ[2, 0] : SSet.{u}) ⊗ Δ[1]

/-- Where `(i, k)` sits in the cocone direction: on the span (`0`), at the apex of the source
(`1`), or at the apex of the target (`2`). -/
def psi (i k : Fin 2) : Fin 3 :=
  if i = 0 then 0 else if k = 0 then 1 else 2

theorem psi_mono : ∀ i i' k k' : Fin 2,
    i ≤ i' → k ≤ k' → psi i k ≤ psi i' k' := by
  decide

theorem psi_one_ne (k : Fin 2) : psi 1 k ≠ 0 := by
  revert k
  decide

/-- The object of `Fin 3 × WalkingSpan` over which a vertex of `EShape` lies. -/
def eCoord (q : EShape.{u} _⦋0⦌) : Fin 3 × WalkingSpan :=
  (psi (stdSimplex.obj₀Equiv q.1) (stdSimplex.obj₀Equiv q.2.2),
    spanObj (stdSimplex.obj₀Equiv q.2.1.1))

theorem eAllowed (ε : EShape.{u} _⦋1⦌) :
    (eCoord (EShape.δ 1 ε)).1 ≤ (eCoord (EShape.δ 0 ε)).1 ∧
      SpanAllowed (stdSimplex.obj₀Equiv (EShape.δ 1 ε).2.1.1)
        (stdSimplex.obj₀Equiv (EShape.δ 0 ε).2.1.1) := by
  obtain ⟨r, k, t⟩ := ε
  have onLeg := allowed_of_simplex.{u} ((r, (k, t₁)) : LegShape.{u} _⦋1⦌)
  refine ⟨psi_mono _ _ _ _ onLeg.1 ?_, onLeg.2⟩
  exact stdSimplex.monotone_apply t (Fin.zero_le 1)

/-- An edge of `EShape` gives a morphism between the coordinates of its endpoints. -/
def eHom {q r : EShape.{u} _⦋0⦌} (ε : Edge q r) :
    eCoord q ⟶ eCoord r := by
  have ok := eAllowed ε.edge
  rw [ε.src_eq, ε.tgt_eq] at ok
  exact (homOfLE ok.1, spanHom _ _ ok.2)

instance (p q : Fin 3 × WalkingSpan) : Subsingleton (p ⟶ q) where
  allEq _ _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- A functor `Fin 3 × WalkingSpan ⥤ C` induces, through the coordinates, a map from `EShape`
to the nerve of `C`. -/
def eMap (H : Fin 3 × WalkingSpan ⥤ C) : EShape.{u} ⟶ nerve C :=
  nerveLift (Truncated.HomotopyCategory.lift (fun q => H.obj (eCoord q))
    (fun ε => H.map (eHom (Edge.ofTruncated (X := EShape) ε)))
    (fun _ => (congrArg H.map (Subsingleton.elim _ _)).trans (H.map_id _))
    (fun _ => (H.map_comp _ _).symm.trans (congrArg H.map (Subsingleton.elim _ _))))

theorem eMap_app_one (H : Fin 3 × WalkingSpan ⥤ C) (ε : EShape.{u} _⦋1⦌) :
    (eMap H).app _ ε = ComposableArrows.mk₁ (H.map (eHom (Edge.mk' ε))) := by
  rw [eMap, nerveLift_app_one]
  refine congrArg _ ?_
  exact Category.id_comp _

theorem eMap_app_zero (H : Fin 3 × WalkingSpan ⥤ C) (q : EShape.{u} _⦋0⦌) :
    (eMap H).app _ q = nerveEquiv.symm (H.obj (eCoord q)) := by
  rw [eMap, nerveLift_app_zero]
  rfl

/-- A map `φ` between the apexes of two pushout cocones, packaged together with the legs of the
first one as a functor `Fin 3 × WalkingSpan ⥤ C`. -/
def edgeFunctor (c c' : PushoutCocone gpp fpp) (φ : c.pt ⟶ c'.pt) :
    Fin 3 × WalkingSpan ⥤ C :=
  Functor.uncurry.obj (ComposableArrows.mk₂ c.ι ((Functor.const WalkingSpan).map φ))

theorem edgeFunctor_src (c c' : PushoutCocone gpp fpp) (φ : c.pt ⟶ c'.pt)
    (a b : Fin 2 × WalkingSpan)
    (ψ : ((psi a.1 0, a.2) : Fin 3 × WalkingSpan) ⟶ (psi b.1 0, b.2)) (θ : a ⟶ b) :
    ComposableArrows.mk₁ ((edgeFunctor c c' φ).map ψ) =
      ComposableArrows.mk₁ ((coconeFunctor c).map θ) := by
  obtain ⟨i, w⟩ := a
  obtain ⟨j, z⟩ := b
  obtain ⟨α, β⟩ := ψ
  obtain ⟨α', β'⟩ := θ
  obtain rfl : β = β' := Subsingleton.elim _ _
  have le := leOfHom α'
  revert α α'
  fin_cases i <;> fin_cases j <;> intro α α' <;> first | rfl | exact absurd le (by simp)

theorem edgeFunctor_tgt (c c' : PushoutCocone gpp fpp) (φ : c.pt ⟶ c'.pt)
    (compat : c.ι ≫ (Functor.const WalkingSpan).map φ = c'.ι) (a b : Fin 2 × WalkingSpan)
    (ψ : ((psi a.1 1, a.2) : Fin 3 × WalkingSpan) ⟶ (psi b.1 1, b.2)) (θ : a ⟶ b) :
    ComposableArrows.mk₁ ((edgeFunctor c c' φ).map ψ) =
      ComposableArrows.mk₁ ((coconeFunctor c').map θ) := by
  obtain ⟨i, w⟩ := a
  obtain ⟨j, z⟩ := b
  obtain ⟨α, β⟩ := ψ
  obtain ⟨α', β'⟩ := θ
  obtain rfl : β = β' := Subsingleton.elim _ _
  have le := leOfHom α'
  revert α α'
  fin_cases i <;> fin_cases j <;> intro α α'
  · rfl
  · show ComposableArrows.mk₁ ((c.ι ≫ (Functor.const WalkingSpan).map φ).app w ≫ _) = _
    rw [compat]
    rfl
  · exact absurd le (by simp)
  · rfl

theorem edgeFunctor_apex (c c' : PushoutCocone gpp fpp) (φ : c.pt ⟶ c'.pt)
    (a b a' b' : Fin 3 × WalkingSpan)
    (ea : a.1 = a'.1) (eb : b.1 = b'.1) (nz : a.1 ≠ 0)
    (ψ : a ⟶ b) (ψ' : a' ⟶ b') :
    ComposableArrows.mk₁ ((edgeFunctor c c' φ).map ψ) =
      ComposableArrows.mk₁ ((edgeFunctor c c' φ).map ψ') := by
  obtain ⟨i, w⟩ := a
  obtain ⟨j, z⟩ := b
  obtain ⟨i', w'⟩ := a'
  obtain ⟨j', z'⟩ := b'
  obtain rfl : i = i' := ea
  obtain rfl : j = j' := eb
  obtain ⟨α, β⟩ := ψ
  obtain ⟨α', β'⟩ := ψ'
  have le := leOfHom α
  revert α α' nz
  fin_cases i
  · exact fun ne => (ne rfl).elim
  all_goals fin_cases j <;> intro ne α α' <;> first | rfl | (exact absurd le (by simp))

theorem edgeFunctor_src' (c c' : PushoutCocone gpp fpp) (φ : c.pt ⟶ c'.pt)
    {k l : Fin 3 × WalkingSpan} {a b : Fin 2 × WalkingSpan} (ψ : k ⟶ l) (θ : a ⟶ b)
    (ek : k = (psi a.1 0, a.2)) (el : l = (psi b.1 0, b.2)) :
    ComposableArrows.mk₁ ((edgeFunctor c c' φ).map ψ) =
      ComposableArrows.mk₁ ((coconeFunctor c).map θ) := by
  subst ek
  subst el
  exact edgeFunctor_src c c' φ a b ψ θ

theorem edgeFunctor_tgt' (c c' : PushoutCocone gpp fpp) (φ : c.pt ⟶ c'.pt)
    (compat : c.ι ≫ (Functor.const WalkingSpan).map φ = c'.ι)
    {k l : Fin 3 × WalkingSpan} {a b : Fin 2 × WalkingSpan} (ψ : k ⟶ l) (θ : a ⟶ b)
    (ek : k = (psi a.1 1, a.2)) (el : l = (psi b.1 1, b.2)) :
    ComposableArrows.mk₁ ((edgeFunctor c c' φ).map ψ) =
      ComposableArrows.mk₁ ((coconeFunctor c').map θ) := by
  subst ek
  subst el
  exact edgeFunctor_tgt c c' φ compat a b ψ θ

/-- Auxiliary: the inclusion of `Δ¹` in `EShape` as `{1} × {0} × Δ¹`, which traces the apex. -/
def apexIncl : (Δ[1] : SSet.{u}) ⟶ EShape.{u} := lift (const v₁) <| lift (const hv₀) (𝟙 _)

/-- The compatibility needed to map `B` into `coconeSpace q`: it holds for the transpose of any
`H : Δ¹ × (L × B) ⟶ N C` that is the diagram `q` over `0` and factors through a map `tip` out of
`B` over `1`. -/
theorem cocone_cond {L B : SSet.{u}} {q : L ⟶ nerve C}
    (H : (Δ[1] : SSet.{u}) ⊗ (L ⊗ B) ⟶ nerve C) (tip : B ⟶ nerve C)
    (atZero : ((const
        (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷
          (L ⊗ B)) ≫ H = snd _ _ ≫ fst _ _ ≫ q)
    (atOne : ((const
        (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷
          (L ⊗ B)) ≫ H = snd _ _ ≫ snd _ _ ≫ tip) :
    (expIhom L _).Φ.symm ((expSHom Δ[1] (nerve C)).Φ.symm H) ≫
        lift ((ihom L).map ((nerve C).evVertex 0)) ((ihom L).map ((nerve C).evVertex 1)) =
      tip ≫ lift (const (diagramVertex (q ≫ (nerve C).toEHomStdSimplexZero)))
        (curry (snd L (nerve C) ≫ (nerve C).toEHomStdSimplexZero)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · have constEq : (const (diagramVertex (q ≫ (nerve C).toEHomStdSimplexZero)) :
        (Δ[0] : SSet.{u}) ⟶ _) =
        SSet.yonedaEquiv.symm (diagramVertex (q ≫ (nerve C).toEHomStdSimplexZero)) :=
      SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply])
    simp only [Category.assoc, lift_fst, comp_const]
    apply (expIhom _ _).Φ.injective
    apply (expSHom _ _).Φ.injective
    rw [uncurry_comp_map, expSHom_evVertex]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, atZero]
    rw [← comp_const (stdSimplex.isTerminalObj₀.from B), constEq, (expIhom _ _).nat]
    rw [diagramVertex, Equiv.symm_apply_apply]
    show _ =
      (expSHom _ _).Φ (_ ≫ uncurry (curry _))
    rw [uncurry_curry, ← Category.assoc, ← Category.assoc]
    rw [(expSHom _ _).nat, (expSHom _ _).nat, expSHom_toEHom]
    simp only [whiskerLeft_fst, whiskerLeft_fst_assoc, whiskerLeft_snd,
      whiskerLeft_snd_assoc, Category.assoc]
  · simp only [lift_snd, Category.assoc]
    apply (expIhom _ _).Φ.injective
    apply (expSHom _ _).Φ.injective
    rw [uncurry_comp_map, expSHom_evVertex]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, atOne, (expIhom _ _).nat]
    show _ =
      (expSHom _ _).Φ (_ ≫ uncurry (curry _))
    rw [uncurry_curry]
    rw [(expSHom _ _).nat, (expSHom _ _).nat, expSHom_toEHom]
    simp only [whiskerLeft_fst, whiskerLeft_fst_assoc, whiskerLeft_snd,
      whiskerLeft_snd_assoc, Category.assoc]

theorem eFace_zero (c c' : PushoutCocone gpp fpp) (φ : c.pt ⟶ c'.pt) :
    ((const
        (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷
          ((Λ[2, 0] : SSet.{u}) ⊗ Δ[1])) ≫ eMap (edgeFunctor c c' φ) =
      snd _ _ ≫ fst _ _ ≫
        hornSpan.{u} (edgeOf gpp) (edgeOf fpp) := by
  rw [← legsMap_restrict_zero c]
  refine esep_nerve C _ _ fun ε => ?_
  simp only [ConcreteCategory.comp_apply, NatTrans.comp_app]
  rw [eMap_app_one, legsMap_app_one]
  obtain ⟨r, k, t⟩ := ε
  exact edgeFunctor_src' c c' φ _ _ (by rfl) (by rfl)

theorem eFace_one (c c' : PushoutCocone gpp fpp) (φ : c.pt ⟶ c'.pt) :
    ((const
        (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷
          ((Λ[2, 0] : SSet.{u}) ⊗ Δ[1])) ≫ eMap (edgeFunctor c c' φ) =
      snd _ _ ≫ snd _ _ ≫ apexIncl ≫ eMap (edgeFunctor c c' φ) := by
  refine esep_nerve C _ _ fun ε => ?_
  simp only [ConcreteCategory.comp_apply, NatTrans.comp_app]
  rw [eMap_app_one, eMap_app_one]
  obtain ⟨r, k, t⟩ := ε
  exact edgeFunctor_apex c c' φ _ _ _ _ (by rfl) (by rfl) (fun ne => psi_one_ne _ ne) _ _

/-- The map `Δ¹ ⟶ coconeSpace` determined by a map `φ` of apexes: its legs are given by
`edgeFunctor`, and its apex by the restriction along `apexIncl`. -/
def edgeLift (c c' : PushoutCocone gpp fpp) (φ : c.pt ⟶ c'.pt) :
    (Δ[1] : SSet.{u}) ⟶
      coconeSpace (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)) :=
  pullback.lift
    ((expIhom _ _).Φ.symm
      ((expSHom Δ[1] (nerve C)).Φ.symm (eMap (edgeFunctor c c' φ))))
    (apexIncl ≫ eMap (edgeFunctor c c' φ))
    (cocone_cond _ _ (eFace_zero c c' φ) (eFace_one c c' φ))

theorem simplexLegs_edgeLift (c c' : PushoutCocone gpp fpp) (φ : c.pt ⟶ c'.pt) :
    simplexLegs (SSet.yonedaEquiv (edgeLift c c' φ)) = eMap (edgeFunctor c c' φ) := by
  rw [simplexLegs, edgeLift, ← SSet.yonedaEquiv_comp, pullback.lift_fst]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem coconeApex_edgeLift (c c' : PushoutCocone gpp fpp) (φ : c.pt ⟶ c'.pt) (j : Fin 2) :
    coconeApex ((coconeSpace _).δ j (SSet.yonedaEquiv (edgeLift c c' φ))) =
      (eMap (edgeFunctor c c' φ)).app _ (EShape.δ j (apexIncl.app _ ι₁)) := by
  rw [coconeApex, ← δ_app, ← SSet.yonedaEquiv_comp]
  rw [edgeLift, pullback.lift_snd, SSet.yonedaEquiv_comp, δ_app]
  rfl

/-- A morphism of pushout cocones from `c` to `c'`, seen as an edge of the cocone space from
`coconeVertex c` to `coconeVertex c'`. -/
def coconeEdge (c c' : PushoutCocone gpp fpp) (φ : c.pt ⟶ c'.pt)
    (compat : c.ι ≫ (Functor.const WalkingSpan).map φ = c'.ι) :
    (coconeSpace
      (hornSpan.{u} (edgeOf gpp) (edgeOf fpp))).Edge (coconeVertex c) (coconeVertex c') :=
  Edge.mk (SSet.yonedaEquiv (edgeLift c c' φ))
    (by
      have sameLegs : simplexLegs ((coconeSpace _).δ 1 (SSet.yonedaEquiv (edgeLift c c' φ))) =
          simplexLegs (coconeVertex c) := by
        rw [simplexLegs_coconeVertex]
        refine (simplexLegs_map
          (SimplexCategory.δ 1) _).trans ?_
        rw [simplexLegs_edgeLift]
        apply esep_nerve C
        intro ε
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
        rw [eMap_app_one, legsMap_app_one]
        obtain ⟨r, k, t⟩ := ε
        obtain rfl : t = t₁ := pt_eq _ _
        exact edgeFunctor_src' c c' φ _ _ (by rfl) (by rfl)
      refine coconeSpace_vertex_ext ?_ fun z => ?_
      · rw [coconeApex_edgeLift, coconeApex_coconeVertex, eMap_app_zero]
        rfl
      · rw [sameLegs])
    (by
      have sameLegs : simplexLegs ((coconeSpace _).δ 0 (SSet.yonedaEquiv (edgeLift c c' φ))) =
          simplexLegs (coconeVertex c') := by
        rw [simplexLegs_coconeVertex]
        refine (simplexLegs_map
          (SimplexCategory.δ 0) _).trans ?_
        rw [simplexLegs_edgeLift]
        apply esep_nerve C
        intro ε
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
        rw [eMap_app_one, legsMap_app_one]
        obtain ⟨r, k, t⟩ := ε
        exact edgeFunctor_tgt' c c' φ compat _ _ (by rfl) (by rfl)
      refine coconeSpace_vertex_ext ?_ fun z => ?_
      · rw [coconeApex_edgeLift, coconeApex_coconeVertex, eMap_app_zero]
        rfl
      · rw [sameLegs])

/-- At the end `1` of the leg direction, the legs of an `m`-simplex of the cocone space are
constant along `S` with value the apex simplex. -/
theorem simplexLegs_face_one_gen {S : SSet.{u}} {d : S ⟶ nerve C}
    {m : ℕ} (a : (coconeSpace d) _⦋m⦌) :
    ((const
        (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷
          (S ⊗ Δ[m])) ≫ simplexLegs a =
      snd _ _ ≫ snd _ _ ≫
        SSet.yonedaEquiv.symm ((pullback.snd _ _ : coconeSpace d ⟶ _).app _ a) := by
  have apexPart := congrArg (· ≫ snd _ _) (simplexLegs_cond a)
  simp only [Category.assoc, lift_snd] at apexPart
  rw [simplexLegs_face, apexPart]
  show (expSHom _ _).Φ (uncurry (_ ≫ curry _)) = _
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, whiskerLeft_snd,
    (expSHom _ _).nat, expSHom_toEHom, whiskerLeft_snd]

/-- At the end `0` of the leg direction, the legs of an `m`-simplex of the cocone space are
given by the diagram `d`. -/
theorem simplexLegs_face_zero_gen {S : SSet.{u}} {d : S ⟶ nerve C}
    {m : ℕ} (a : (coconeSpace d) _⦋m⦌) :
    ((const
        (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷
          (S ⊗ Δ[m])) ≫ simplexLegs a = snd _ _ ≫ fst _ _ ≫ d := by
  have constEq : (const (diagramVertex (d ≫ (nerve C).toEHomStdSimplexZero)) :
        (Δ[0] : SSet.{u}) ⟶ _) =
      SSet.yonedaEquiv.symm (diagramVertex (d ≫ (nerve C).toEHomStdSimplexZero)) :=
    SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply])
  have diagramPart := congrArg (· ≫ fst _ _) (simplexLegs_cond a)
  simp only [Category.assoc, lift_fst, comp_const] at diagramPart
  rw [simplexLegs_face, diagramPart]
  rw [← comp_const (stdSimplex.isTerminalObj₀.from _), constEq, (expIhom _ _).nat]
  rw [diagramVertex, Equiv.symm_apply_apply]
  show (expSHom _ _).Φ (_ ≫ uncurry (curry _)) = _
  rw [uncurry_curry, ← Category.assoc, ← Category.assoc]
  rw [(expSHom _ _).nat, expSHom_toEHom, whiskerLeft_snd, whiskerLeft_fst]

/-- An edge of the cocone space joining the vertices of two pushout cocones projects to an edge
of `nerve C` between their apices. -/
def apexEdge {c c' : PushoutCocone gpp fpp}
    (e : (coconeSpace
      (hornSpan.{u} (edgeOf gpp) (edgeOf fpp))).Edge (coconeVertex c) (coconeVertex c')) :
    (nerve C).Edge (nerveEquiv.symm c.pt) (nerveEquiv.symm c'.pt) :=
  Edge.mk
    ((pullback.snd _ _ : coconeSpace
      (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)) ⟶ _).app _ e.edge)
    (by
      rw [δ_app, e.src_eq]
      exact coconeApex_coconeVertex c)
    (by
      rw [δ_app, e.tgt_eq]
      exact coconeApex_coconeVertex c')

theorem sδσ₂₀' {X : SSet.{u}} (e : X _⦋1⦌) : X.δ 2 (X.σ 0 e) = X.σ 0 (X.δ 1 e) :=
  map_map_swap _ _ _ _ sδσ₂₀ e

theorem δ_σ₁_two {X : SSet.{u}} (e : X _⦋1⦌) : X.δ 2 (X.σ 1 e) = e :=
  map_map_id _ _ sδσ₂₁ e

theorem sδσ₀₁' {X : SSet.{u}} (e : X _⦋1⦌) : X.δ 0 (X.σ 1 e) = X.σ 0 (X.δ 0 e) :=
  map_map_swap _ _ _ _ sδσ₀₁ e

/-- Let `m` be the apex edge of an edge from the cocone of `c` to that of `c'`. Composing a leg
of `c` with `m` gives the corresponding leg of `c'`. The proof compares the diagonals of the two
triangles that fill the square spanned by the leg direction and the edge. -/
theorem apexEdge_comp {c c' : PushoutCocone gpp fpp}
    (e : (coconeSpace
      (hornSpan.{u} (edgeOf gpp) (edgeOf fpp))).Edge (coconeVertex c) (coconeVertex c'))
    (z : (Λ[2, 0] : SSet.{u}) _⦋0⦌) {A : C}
    (hz : (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)).app _ z = nerveEquiv.symm A)
    (l : A ⟶ c.pt) (l' : A ⟶ c'.pt)
    (hl : ComposableArrows.mk₁ (c.ι.app (spanObj (stdSimplex.obj₀Equiv z.1))) =
      (ComposableArrows.mk₁ l : ComposableArrows C 1))
    (hl' : ComposableArrows.mk₁ (c'.ι.app (spanObj (stdSimplex.obj₀Equiv z.1))) =
      (ComposableArrows.mk₁ l' : ComposableArrows C 1)) :
    l ≫ nerve.homEquiv (apexEdge e) = l' := by
  let K := (Λ[2, 0] : SSet.{u})
  let G := simplexLegs e.edge
  -- simplicial identities on edges
  have d₂₁ (Z : SSet.{u}) (w : Z _⦋1⦌) : Z.δ 2 (Z.σ 1 w) = w := δ_σ₁_two w
  have d₀₀ (Z : SSet.{u}) (w : Z _⦋1⦌) : Z.δ 0 (Z.σ 0 w) = w := map_map_id _ _ sδσ₀₀ w
  have d₁₁ (Z : SSet.{u}) (w : Z _⦋1⦌) : Z.δ 1 (Z.σ 1 w) = w := map_map_id _ _ sδσ₁₁ w
  have d₁₀ (Z : SSet.{u}) (w : Z _⦋1⦌) : Z.δ 1 (Z.σ 0 w) = w := map_map_id _ _ sδσ₁₀ w
  have i₂ : (Δ[1] : SSet.{u}).δ 2 ((Δ[1] : SSet.{u}).σ 0 ι₁) = (Δ[1] : SSet.{u}).σ 0 v₀ :=
    (sδσ₂₀' (X := (Δ[1] : SSet.{u})) ι₁).trans (congrArg _ δ_one_ι₁)
  have i₀ : (Δ[1] : SSet.{u}).δ 0 ((Δ[1] : SSet.{u}).σ 1 ι₁) = (Δ[1] : SSet.{u}).σ 0 v₁ :=
    (sδσ₀₁' (X := (Δ[1] : SSet.{u})) ι₁).trans (congrArg _ δ_zero_ι₁)
  have i₁ : (Δ[1] : SSet.{u}).δ 1 ((Δ[1] : SSet.{u}).σ 1 ι₁) =
      (Δ[1] : SSet.{u}).δ 1 ((Δ[1] : SSet.{u}).σ 0 ι₁) :=
    (d₁₁ Δ[1] ι₁).trans (d₁₀ Δ[1] ι₁).symm
  -- the two nondegenerate triangles of the square, placed over the vertex `z`
  let U : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])) _⦋2⦌ :=
    ((Δ[1] : SSet.{u}).σ 1 ι₁, (K.σ 0 (K.σ 0 z), (Δ[1] : SSet.{u}).σ 0 ι₁))
  let V : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])) _⦋2⦌ :=
    ((Δ[1] : SSet.{u}).σ 0 ι₁, (K.σ 0 (K.σ 0 z), (Δ[1] : SSet.{u}).σ 1 ι₁))
  -- their faces
  have U₂ : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])).δ 2 U =
      (ι₁, (K.σ 0 z, (Δ[1] : SSet.{u}).σ 0 v₀)) :=
    Prod.ext (d₂₁ Δ[1] ι₁)
      (Prod.ext ((sδσ₂₀' (X := K) (K.σ 0 z)).trans (congrArg _ (δ_σ_zero 1 z))) i₂)
  have U₀ : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])).δ 0 U =
      ((Δ[1] : SSet.{u}).σ 0 v₁, (K.σ 0 z, ι₁)) :=
    Prod.ext i₀ (Prod.ext (d₀₀ K (K.σ 0 z)) (d₀₀ Δ[1] ι₁))
  have V₂ : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])).δ 2 V =
      ((Δ[1] : SSet.{u}).σ 0 v₀, (K.σ 0 z, ι₁)) :=
    Prod.ext i₂
      (Prod.ext ((sδσ₂₀' (X := K) (K.σ 0 z)).trans (congrArg _ (δ_σ_zero 1 z)))
        (d₂₁ Δ[1] ι₁))
  have V₀ : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])).δ 0 V =
      (ι₁, (K.σ 0 z, (Δ[1] : SSet.{u}).σ 0 v₁)) :=
    Prod.ext (d₀₀ Δ[1] ι₁) (Prod.ext (d₀₀ K (K.σ 0 z)) i₀)
  have diag : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])).δ 1 U =
      ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[1])).δ 1 V :=
    Prod.ext i₁ (Prod.ext rfl i₁.symm)
  -- the values of the legs on the four sides of the square
  have start : G.app _ (ι₁, (K.σ 0 z, (Δ[1] : SSet.{u}).σ 0 v₀)) = ComposableArrows.mk₁ l := by
    have deg : ((Δ[1] : SSet.{u}).σ 0 v₀) = (SSet.stdSimplex.map
        (SimplexCategory.δ (1 : Fin 2))).app _ t₁ :=
      SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl
    rw [deg, ← hl, ← coconeVertex_leg c z, ← e.src_eq]
    exact congrArg (fun T => T.app _ ((ι₁, (K.σ 0 z, t₁)) : LegShape.{u} _⦋1⦌))
      (simplexLegs_map
        (SimplexCategory.δ 1) e.edge).symm
  have finish : G.app _ (ι₁, (K.σ 0 z, (Δ[1] : SSet.{u}).σ 0 v₁)) =
      ComposableArrows.mk₁ l' := by
    have deg : ((Δ[1] : SSet.{u}).σ 0 v₁) = (SSet.stdSimplex.map
        (SimplexCategory.δ (0 : Fin 2))).app _ t₁ :=
      SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl
    rw [deg, ← hl', ← coconeVertex_leg c' z, ← e.tgt_eq]
    exact congrArg (fun T => T.app _ ((ι₁, (K.σ 0 z, t₁)) : LegShape.{u} _⦋1⦌))
      (simplexLegs_map
        (SimplexCategory.δ 0) e.edge).symm
  have bottom : G.app _ ((Δ[1] : SSet.{u}).σ 0 v₀, (K.σ 0 z, ι₁)) =
      ComposableArrows.mk₁ (𝟙 A) := by
    rw [← const_app_one v₀ t₁]
    rw [← nerve.σ_zero_nerveEquiv_symm, ← hz]
    refine (congrArg (fun T => T.app _ ((t₁, (K.σ 0 z, ι₁)) :
      ((Δ[0] : SSet.{u}) ⊗ (K ⊗ Δ[1])) _⦋1⦌)) (simplexLegs_face_zero_gen e.edge)).trans ?_
    exact NatTrans.naturality_apply
      (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)) (SimplexCategory.σ (0 : Fin 1)).op z
  have top : G.app _ ((Δ[1] : SSet.{u}).σ 0 v₁, (K.σ 0 z, ι₁)) =
      ComposableArrows.mk₁ (nerve.homEquiv (apexEdge e)) := by
    rw [← edge_mk₁]
    rw [← const_app_one v₁ t₁]
    refine (congrArg (fun T => T.app _ ((t₁, (K.σ 0 z, ι₁)) :
      ((Δ[0] : SSet.{u}) ⊗ (K ⊗ Δ[1])) _⦋1⦌)) (simplexLegs_face_one_gen e.edge)).trans ?_
    exact @yonedaEquiv_symm_app_ι₁ (nerve C)
      ((pullback.snd _ _ : coconeSpace
        (hornSpan.{u} (edgeOf gpp) (edgeOf fpp)) ⟶ _).app _ e.edge)
  -- each triangle computes the diagonal as a composite
  have compU : (nerve C).δ 1 (G.app _ U) =
      ComposableArrows.mk₁ (l ≫ nerve.homEquiv (apexEdge e)) :=
    nerve_δ₁_eq
      ((δ_app G 2 U).trans ((congrArg (G.app _) U₂).trans start))
      ((δ_app G 0 U).trans ((congrArg (G.app _) U₀).trans top))
  have compV : (nerve C).δ 1 (G.app _ V) = ComposableArrows.mk₁ (𝟙 A ≫ l') :=
    nerve_δ₁_eq
      ((δ_app G 2 V).trans ((congrArg (G.app _) V₂).trans bottom))
      ((δ_app G 0 V).trans ((congrArg (G.app _) V₀).trans finish))
  have same : (nerve C).δ 1 (G.app _ U) = (nerve C).δ 1 (G.app _ V) :=
    (δ_app G 1 U).trans ((congrArg (G.app _) diag).trans (δ_app G 1 V).symm)
  have key := mk₁_inj (compU.symm.trans (same.trans compV))
  exact key.trans (Category.id_comp l')

theorem hornSpan_app_hv₁ :
    (hornSpan.{u}
      (edgeOf gpp) (edgeOf fpp)).app _ hv₁ = nerveEquiv.symm x := by
  rw [← δ_app, hornSpan_app_ι₀₁]
  exact (edgeOf gpp).tgt_eq

theorem hornSpan_app_hv₂ :
    (hornSpan.{u}
      (edgeOf gpp) (edgeOf fpp)).app _ hv₂ = nerveEquiv.symm y'' := by
  rw [← δ_app, hornSpan_app_ι₀₂]
  exact (edgeOf fpp).tgt_eq

/-- If a pushout cocone is a colimit in `C`, then the vertex it defines is a colimit cocone in
`nerve C`. -/
theorem isColimitCocone_coconeVertex (c : PushoutCocone gpp fpp)
    (hc : IsColimit c) : IsColimitCocone (coconeVertex c) := by
  have onto : ∀ a : (coconeSpace (hornSpan.{u} (edgeOf gpp) (edgeOf fpp))) _⦋0⦌,
      ∃ d : PushoutCocone gpp fpp, coconeVertex d = a :=
    fun a => ⟨_, coconeVertex_coconeOfVertex a⟩
  refine isHomInitial_of_esep (esep_coconeSpace _ (esep_nerve C)) _
    (fun a e e' => ?_) (fun a => ?_)
  · obtain ⟨d, rfl⟩ := onto a
    have sameApex : nerve.homEquiv (apexEdge e) = nerve.homEquiv (apexEdge e') := by
      refine PushoutCocone.IsColimit.hom_ext hc ?_ ?_
      · exact (apexEdge_comp e hv₁ hornSpan_app_hv₁ c.inl d.inl rfl rfl).trans
          (apexEdge_comp e' hv₁ hornSpan_app_hv₁ c.inl d.inl rfl rfl).symm
      · exact (apexEdge_comp e hv₂ hornSpan_app_hv₂ c.inr d.inr rfl rfl).trans
          (apexEdge_comp e' hv₂ hornSpan_app_hv₂ c.inr d.inr rfl rfl).symm
    apply coconeSpace_edge_ext
    exact (edge_mk₁ (apexEdge e)).trans ((congrArg ComposableArrows.mk₁ sameApex).trans
      (edge_mk₁ (apexEdge e')).symm)
  · obtain ⟨d, rfl⟩ := onto a
    exact ⟨coconeEdge c d (hc.desc d) (NatTrans.ext (funext fun k => hc.fac d k))⟩

/-- The triangle `τ₁`, exhibiting the diagonal `h` as `f'' ≫ inr`. -/
def sqτ₁ (c : PushoutCocone gpp fpp) : Edge.CompStruct
    (edgeOf fpp) (edgeOf c.inr) (edgeOf (c.ι.app WalkingSpan.zero)) :=
  Edge.CompStruct.mk (ComposableArrows.mk₂ fpp c.inr)
    (nerve.δ₂_mk₂_eq _ _)
    (nerve.δ₀_mk₂_eq _ _)
    ((nerve.δ₁_mk₂_eq _ _).trans <| congrArg ComposableArrows.mk₁ <| by
      rw [PushoutCocone.condition_zero, c.condition])

/-- The triangle `τ₂`, exhibiting the diagonal `h` as `g'' ≫ inl`. -/
def sqτ₂ (c : PushoutCocone gpp fpp) : Edge.CompStruct
    (edgeOf gpp) (edgeOf c.inl) (edgeOf (c.ι.app WalkingSpan.zero)) :=
  Edge.CompStruct.mk (ComposableArrows.mk₂ gpp c.inl)
    (nerve.δ₂_mk₂_eq _ _)
    (nerve.δ₀_mk₂_eq _ _)
    ((nerve.δ₁_mk₂_eq _ _).trans <|
      congrArg ComposableArrows.mk₁ (PushoutCocone.condition_zero c).symm)

theorem coconeLegs_coconeVertex (c : PushoutCocone gpp fpp) :
    coconeLegs (coconeVertex c) = coconeLegsVertex c := by
  rw [coconeLegs, coconeVertex]
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
  exact Equiv.apply_symm_apply SSet.yonedaEquiv _

theorem coconeSquare_coconeVertex (c : PushoutCocone gpp fpp)
    (γ : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) :
    coconeSquare (coconeVertex c) γ =
      (Δ[1] : SSet.{u}) ◁ lift γ (stdSimplex.isTerminalObj₀.from _) ≫
        legsMap (coconeFunctor c) := by
  unfold coconeSquare
  rw [coconeLegs_coconeVertex]
  show (expSHom Δ[1] (nerve C)).Φ (_ ≫ (expIhom _ _).Φ _) = _
  rw [(expSHom _ _).nat]
  exact congrArg (_ ≫ ·) (expSHom_coconeLegs c)

theorem squareTriangle_coconeVertex (c : PushoutCocone gpp fpp)
    (γ : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) (j : Fin 2) :
    squareTriangle (coconeSquare (coconeVertex c) γ) j =
      (legsMap (coconeFunctor c)).app _ (SSet.yonedaEquiv (lift
        (SSet.yonedaEquiv.symm (stdSimplex.triangle 0 (1 - j) 1 (Fin.zero_le _) (Fin.le_last _)))
        (SSet.yonedaEquiv.symm (stdSimplex.triangle 0 j 1 (Fin.zero_le _) (Fin.le_last _))) ≫
          (Δ[1] : SSet.{u}) ◁ lift γ (stdSimplex.isTerminalObj₀.from _))) := by
  unfold squareTriangle
  rw [coconeSquare_coconeVertex]
  rw [← Category.assoc, SSet.yonedaEquiv_comp]

/-- Pushout squares in `C` give pushout squares, in the sense of `SSet.IsPushoutSquare`, in
`nerve C`. -/
theorem isPushoutSquare_nerve (c : PushoutCocone gpp fpp)
    (hc : IsColimit c) : IsPushoutSquare (sqτ₁ c) (sqτ₂ c) := by
  refine ⟨coconeVertex c, ?_, ?_, ?_, ?_, isColimitCocone_coconeVertex c hc⟩ <;>
    (rw [squareTriangle_coconeVertex]; apply nerve_eq_of_δ)
  -- the square over the first edge of the horn
  · rw [δ_app, legsMap_app_one, (sqτ₂ c).d₂]
    exact congrArg ComposableArrows.mk₁ (coconeFunctor_fst c _)
  · rw [δ_app, legsMap_app_one, (sqτ₂ c).d₀]
    exact congrArg ComposableArrows.mk₁ (coconeFunctor_leg c _ _)
  · rw [δ_app, legsMap_app_one]
    rw [δ_σ₁_two]
    exact congrArg ComposableArrows.mk₁ (coconeFunctor_leg c _ _)
  · rw [δ_app, legsMap_app_one]
    rw [sδσ₀₁']
    refine (congrArg ComposableArrows.mk₁ (coconeFunctor_apex c _ _ _)).trans ?_
    exact ((congrArg _ (edgeOf
      (c.ι.app WalkingSpan.zero)).tgt_eq).trans (nerve.σ_zero_nerveEquiv_symm _)).symm
  -- the square over the second edge of the horn
  · rw [δ_app, legsMap_app_one, (sqτ₁ c).d₂]
    exact congrArg ComposableArrows.mk₁ (coconeFunctor_snd c _)
  · rw [δ_app, legsMap_app_one, (sqτ₁ c).d₀]
    exact congrArg ComposableArrows.mk₁ (coconeFunctor_leg c _ _)
  · rw [δ_app, legsMap_app_one]
    rw [δ_σ₁_two]
    exact congrArg ComposableArrows.mk₁ (coconeFunctor_leg c _ _)
  · rw [δ_app, legsMap_app_one]
    rw [sδσ₀₁']
    refine (congrArg ComposableArrows.mk₁ (coconeFunctor_apex c _ _ _)).trans ?_
    exact ((congrArg _ (edgeOf
      (c.ι.app WalkingSpan.zero)).tgt_eq).trans (nerve.σ_zero_nerveEquiv_symm _)).symm

end PushoutNerve

section SquareNerve

variable {x'' x : C} {y'' : C}
  {gpp : x'' ⟶ x}
  {fpp : x'' ⟶ y''}

instance (k l : Fin 2 × Fin 2) : Subsingleton (k ⟶ l) where
  allEq _ _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The simplicial square, the product of two copies of `Δ¹`. -/
abbrev SqShape : SSet.{u} :=
  Δ[1] ⊗ Δ[1]

/-- The pair of elements of `Fin 2` naming a vertex of the square `Δ¹ × Δ¹`. -/
def sqCoord (p : SqShape.{u} _⦋0⦌) : Fin 2 × Fin 2 :=
  ⟨stdSimplex.obj₀Equiv p.1, stdSimplex.obj₀Equiv p.2⟩

theorem sq_monotone (ε : SqShape.{u} _⦋1⦌) :
    stdSimplex.obj₀Equiv (SqShape.δ 1 ε).1 ≤ stdSimplex.obj₀Equiv (SqShape.δ 0 ε).1 ∧
      stdSimplex.obj₀Equiv (SqShape.δ 1 ε).2 ≤ stdSimplex.obj₀Equiv (SqShape.δ 0 ε).2 := by
  obtain ⟨a, b⟩ := ε
  refine ⟨?_, ?_⟩
  · exact stdSimplex.monotone_apply a (Fin.zero_le 1)
  · exact stdSimplex.monotone_apply b (Fin.zero_le 1)

/-- An edge `p ⟶ q` of `Δ¹ × Δ¹` gives a morphism between the coordinates of its endpoints in the
poset `Fin 2 × Fin 2`. -/
def sqHom {p q : SqShape.{u} _⦋0⦌}
    (η : Edge p q) : sqCoord p ⟶ sqCoord q := by
  have mono := sq_monotone η.edge
  rw [η.src_eq, η.tgt_eq] at mono
  exact (homOfLE mono.1, homOfLE mono.2)

/-- A functor `Fin 2 × Fin 2 ⥤ C` induces a map of simplicial sets `Δ¹ × Δ¹ ⟶ N C`. -/
def squareMap (D : Fin 2 × Fin 2 ⥤ C) : SqShape.{u} ⟶ nerve C :=
  nerveLift (Truncated.HomotopyCategory.lift (fun p => D.obj (sqCoord p))
    (fun a => D.map (sqHom (Edge.ofTruncated (X := SqShape) a)))
    (fun _ => (congrArg D.map (Subsingleton.elim _ _)).trans (D.map_id _))
    (fun _ => (D.map_comp _ _).symm.trans (congrArg D.map (Subsingleton.elim _ _))))

theorem squareMap_app_one (D : Fin 2 × Fin 2 ⥤ C) (a : SqShape.{u} _⦋1⦌) :
    (squareMap D).app _ a = ComposableArrows.mk₁ (D.map (sqHom (Edge.mk' a))) := by
  unfold squareMap
  rw [nerveLift_app_one]
  refine congrArg _ (Category.id_comp _)

variable (κ : PushoutCocone gpp fpp)

/-- A pushout cocone, regarded as a functor `Fin 2 × Fin 2 ⥤ C`. Its corners are `x''` at `(0, 0)`,
`x` at `(1, 0)`, `y''` at `(0, 1)` and `κ.pt` at `(1, 1)`. Moving in the first coordinate is
horizontal, through `gpp` and `κ.inr`; moving in the second is vertical, through `fpp` and
`κ.inl`. -/
def squareFunctor : Fin 2 × Fin 2 ⥤ C :=
  Functor.uncurry.obj
    (ComposableArrows.mk₁
      (ComposableArrows.homMk₁ (F := ComposableArrows.mk₁ fpp) (G := ComposableArrows.mk₁ κ.inl)
        gpp κ.inr κ.condition.symm))

theorem squareFunctor_left (m : ((0, 0) : Fin 2 × Fin 2) ⟶ (0, 1)) :
    (squareFunctor κ).map m = fpp := by
  rcases m with ⟨a, b⟩
  have ha : a = 𝟙 _ := Subsingleton.elim _ _
  subst ha
  refine (Category.id_comp _).trans ?_
  exact rfl

theorem squareFunctor_bottom (m : ((0, 1) : Fin 2 × Fin 2) ⟶ (1, 1)) :
    (squareFunctor κ).map m = κ.inr := by
  rcases m with ⟨a, b⟩
  have hb : b = 𝟙 _ := Subsingleton.elim _ _
  subst hb
  refine (Category.comp_id _).trans ?_
  exact rfl

theorem squareFunctor_top (m : ((0, 0) : Fin 2 × Fin 2) ⟶ (1, 0)) :
    (squareFunctor κ).map m = gpp := by
  rcases m with ⟨a, b⟩
  have hb : b = 𝟙 _ := Subsingleton.elim _ _
  subst hb
  refine (Category.comp_id _).trans ?_
  exact rfl

theorem squareFunctor_right (m : ((1, 0) : Fin 2 × Fin 2) ⟶ (1, 1)) :
    (squareFunctor κ).map m = κ.inl := by
  rcases m with ⟨a, b⟩
  have ha : a = 𝟙 _ := Subsingleton.elim _ _
  subst ha
  refine (Category.id_comp _).trans ?_
  exact rfl

/-- A pushout cocone of `C`, drawn as a square `Δ¹ × Δ¹ ⟶ N C` in the nerve. -/
def pushoutSquare : SqShape.{u} ⟶ nerve C :=
  squareMap (squareFunctor κ)

theorem pushoutSquare_left : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
    pushoutSquare κ = SSet.yonedaEquiv.symm (edgeOf fpp).edge := by
  refine SSet.yonedaEquiv.injective ?_
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, pushoutSquare, squareMap_app_one]
  exact (congrArg ComposableArrows.mk₁ (squareFunctor_left κ _)).trans rfl

theorem pushoutSquare_bottom : lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) ≫
    pushoutSquare κ = SSet.yonedaEquiv.symm (edgeOf κ.inr).edge := by
  refine SSet.yonedaEquiv.injective ?_
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, pushoutSquare, squareMap_app_one]
  exact (congrArg ComposableArrows.mk₁ (squareFunctor_bottom κ _)).trans rfl

theorem squareTriangle_pushoutSquare_one : (sqτ₁ κ).simplex =
    squareTriangle (pushoutSquare κ) 1 := by
  unfold squareTriangle
  rw [SSet.yonedaEquiv_comp]
  apply nerve_eq_of_δ
  · refine (sqτ₁ κ).d₂.trans ?_
    rw [δ_app, pushoutSquare, squareMap_app_one]
    refine congrArg ComposableArrows.mk₁ (squareFunctor_left κ _).symm
  · refine (sqτ₁ κ).d₀.trans ?_
    rw [δ_app, pushoutSquare, squareMap_app_one]
    refine congrArg ComposableArrows.mk₁ (squareFunctor_bottom κ _).symm

theorem squareTriangle_pushoutSquare_zero : (sqτ₂ κ).simplex =
    squareTriangle (pushoutSquare κ) 0 := by
  unfold squareTriangle
  rw [SSet.yonedaEquiv_comp]
  apply nerve_eq_of_δ
  · refine (sqτ₂ κ).d₂.trans ?_
    rw [δ_app, pushoutSquare, squareMap_app_one]
    refine congrArg ComposableArrows.mk₁ (squareFunctor_top κ _).symm
  · refine (sqτ₂ κ).d₀.trans ?_
    rw [δ_app, pushoutSquare, squareMap_app_one]
    refine congrArg ComposableArrows.mk₁ (squareFunctor_right κ _).symm

/-- If a pushout cocone of `C` is colimiting, then the square it draws in `N C` is a pushout
square. -/
theorem isPushoutSquareMap_pushoutSquare (hκ : IsColimit κ) :
    IsPushoutSquareMap (pushoutSquare κ) := by
  refine ⟨_, _, _, _, _, _, _, _, _, sqτ₁ κ, sqτ₂ κ, squareTriangle_pushoutSquare_one κ,
    squareTriangle_pushoutSquare_zero κ, ?_⟩
  exact isPushoutSquare_nerve κ hκ

/-- Every pushout square of `C` yields a deformation in `N C`: with left edge `f = fpp` and bottom
edge `b = κ.inr`, it deforms `B = κ.pt` along `f`. -/
def deformationOfPushout (hκ : IsColimit κ) :
    Deformation (edgeOf fpp) (edgeOf κ.inr) where
  square := pushoutSquare κ
  left_eq := pushoutSquare_left κ
  bottom_eq := pushoutSquare_bottom κ
  isPushout := isPushoutSquareMap_pushoutSquare κ hκ

end SquareNerve

end NerveModel

open NerveModel

/-- The category of commutative rings, made small by lifting it to `Type 1`. -/
abbrev Ring₁ : Type 1 :=
  AsSmall.{1} CommRingCat.{0}

instance : HasPushouts Ring₁ :=
  Adjunction.hasColimitsOfShape_of_equivalence
    (AsSmall.equiv : CommRingCat.{0} ≌ Ring₁).inverse

/-- The ring of dual numbers `ℤ[ε]`, in the role of `Ã`. -/
abbrev dualRing : Ring₁ :=
  AsSmall.up.obj <| CommRingCat.of <| DualNumber ℤ

/-- The integers `ℤ`, in the role of `A`. -/
abbrev intRing : Ring₁ :=
  AsSmall.up.obj <| CommRingCat.of ℤ

/-- The polynomial ring `ℤ[ε][x]`, in the role of `B̃`. -/
abbrev dualPolyRing : Ring₁ :=
  AsSmall.up.obj <| CommRingCat.of <| Polynomial <| DualNumber ℤ

/-- The square-zero extension `f : ℤ[ε] ⟶ ℤ` that sends `ε` to `0`. -/
def dualToInt :
    dualRing ⟶ intRing :=
  AsSmall.up.map <| CommRingCat.ofHom <|
    (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom

/-- The inclusion of constants `ℤ[ε] ⟶ ℤ[ε][x]`, in the role of `Ã ⟶ B̃`. -/
def dualToPoly :
    dualRing ⟶ dualPolyRing :=
  AsSmall.up.map <| CommRingCat.ofHom Polynomial.C

/-- The element `ε` lies in the kernel of `f`, so `f` fails to be injective. -/
theorem dualToInt_eps : (AsSmall.down.map dualToInt).hom
    (DualNumber.eps : DualNumber ℤ) = 0 :=
  rfl

/-- Model: an instance of HA Def. 7.4.2.1 in `N(CRing)`. Along the dual numbers `f : ℤ[ε] ⟶ ℤ`, the
ring `B̃ = ℤ[ε][x]` is a first-order deformation of its reduction
`B = B̃ ⊗_{ℤ[ε]} ℤ ≅ ℤ[x]`. The square is the pushout taken in `CommRing`, and its bottom edge is
`b : ℤ ⟶ B`. -/
def dualNumberDeformation : Deformation
    (edgeOf dualToInt)
    (edgeOf (pushout.inr dualToPoly dualToInt)) :=
  deformationOfPushout
    (PushoutCocone.mk _ _ pushout.condition) <|
      pushoutIsPushout dualToPoly dualToInt

end Quasicategory.Deformation.Basic
end HT.Witnesses.AlgebraicTopology
