import Canon.Lemmas.ComplementaryLemmas.StrictDiagrams.Morphisms
import Canon.Lemmas.DerivedGeometry.AnimatedDG.KanAddCommGrp
import Canon.Lemmas.InfinityCat.SpacesComponents
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Maps from a diagram of sets to a diagram of Eilenberg-Mac Lane spaces

Let `P` be a diagram of sets and `A` a diagram of abelian groups on a small category.  A normalised
two-cocycle on the elements of `P` with values in `A` gives a map from the sections of `P` to the
sections of the diagram `K(A, 2)`.  If the maps of two cocycles are homotopic, the cocycles differ
by a coboundary.

Original citation: Goerss, Jardine, Simplicial homotopy theory.
See more: Cohen, Bundles, Manifolds, and Homotopy; Rognes, Spectral Sequences, Definition 7.1.1.

## Main definitions and results

* `ComplementaryLemmas.StrictDiagrams.twoCocycleGroup`: the simplicial abelian group `K(A, 2)`.
* `ComplementaryLemmas.StrictDiagrams.TwistedCocycle`, `TwistedCocycle.toMap`.
* `ComplementaryLemmas.StrictDiagrams.exists_cochain_of_areHomotopic`: homotopic cocycles are cohomologous.
-/

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  InfinityCat InfinityCat.LeftStraighten
open InfinityCat.DiagramRectification (sectionsOver)

noncomputable section

namespace ComplementaryLemmas.StrictDiagrams

/-! ### Eilenberg-Mac Lane spaces in degree two -/

/-- The normalised two-cocycles of a simplex with values in an abelian group: functions of the
triples of its vertices. -/
def twoCocycles (A : Type v) [AddCommGroup A] (k : SimplexCategory) :
    AddSubgroup ((⦋2⦌ ⟶ k) → A) where
  carrier := {ω | (∀ ρ, ρ.toOrderHom 0 = ρ.toOrderHom 1 ∨ ρ.toOrderHom 1 = ρ.toOrderHom 2 →
      ω ρ = 0) ∧ ∀ ρ : ⦋3⦌ ⟶ k, ω (SimplexCategory.δ 0 ≫ ρ) + ω (SimplexCategory.δ 2 ≫ ρ) =
        ω (SimplexCategory.δ 1 ≫ ρ) + ω (SimplexCategory.δ 3 ≫ ρ)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  add_mem' {a b} ha hb := ⟨fun ρ h => by simp [ha.1 ρ h, hb.1 ρ h], fun _ => by
    simp only [Pi.add_apply]
    rw [add_add_add_comm, ha.2, hb.2, add_add_add_comm]⟩
  neg_mem' {a} ha := ⟨fun ρ h => by simp [ha.1 ρ h], fun _ => by
    simp only [Pi.neg_apply]
    rw [← neg_add, ← neg_add, ha.2]⟩

/-- The simplicial abelian group of normalised two-cocycles, an Eilenberg-Mac Lane space in degree
two. -/
def twoCocycleGroup : AddCommGrpCat.{u} ⥤ SimplicialObject AddCommGrpCat.{u} where
  obj A :=
    { obj k := .of (twoCocycles A k.unop)
      map θ := AddCommGrpCat.ofHom
        { toFun ω := ⟨fun ρ => ω.1 (ρ ≫ θ.unop),
            fun _ h => ω.2.1 _ (h.imp (congrArg θ.unop.toOrderHom) (congrArg θ.unop.toOrderHom)),
            fun ρ => ω.2.2 (ρ ≫ θ.unop)⟩
          map_zero' := rfl
          map_add' _ _ := rfl }
      map_id _ := AddCommGrpCat.ext fun ω =>
        Subtype.ext (funext fun ρ => congrArg ω.1 (Category.comp_id ρ))
      map_comp _ _ := rfl }
  map f :=
    { app _ := AddCommGrpCat.ofHom
        { toFun ω := ⟨fun ρ => f.hom (ω.1 ρ),
            fun ρ h => (congrArg f.hom (ω.2.1 ρ h)).trans (map_zero _),
            fun ρ => (map_add f.hom _ _).symm.trans
              ((congrArg f.hom (ω.2.2 ρ)).trans (map_add f.hom _ _))⟩
          map_zero' := Subtype.ext (funext fun _ => map_zero _)
          map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _) }
      naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The underlying Kan complex of a simplicial abelian group. -/
def kanOfGroup : SimplicialObject AddCommGrpCat.{u} ⥤ InfinityCat.Kan.{u} :=
  ObjectProperty.lift _ ((Functor.whiskeringRight _ _ _).obj (forget AddCommGrpCat.{u}))
    fun M => DerivedGeometry.kanComplex_simplicialAddCommGrp M

variable {I : Type u} [SmallCategory I] {A : I ⥤ AddCommGrpCat.{u}} {P : I ⥤ Type u} {m : ℕ}

/-- The diagram of Eilenberg-Mac Lane spaces in degree two. -/
abbrev twoCocycleDiagram (A : I ⥤ AddCommGrpCat.{u}) : I ⥤ InfinityCat.Kan.{u} :=
  A ⋙ twoCocycleGroup ⋙ kanOfGroup

/-- The diagram of discrete spaces of a diagram of sets. -/
abbrev discreteDiagram (P : I ⥤ Type u) : I ⥤ InfinityCat.Kan.{u} :=
  P ⋙ DerivedGeometry.discreteKanComplex

/-! ### Sections of sets over a chain -/

section Chain

variable {s : ComposableArrows I m}

/-- Two steps of a chain act like one, on abelian groups. -/
theorem map_map_chain {i j l : Fin (m + 1)} (h : i ≤ j) (h' : j ≤ l) (x : A.obj (s.obj i)) :
    A.map (s.map (homOfLE h')) (A.map (s.map (homOfLE h)) x) =
      A.map (s.map (homOfLE (h.trans h'))) x := by
  rw [← ConcreteCategory.comp_apply, ← A.map_comp, ← s.map_comp]
  rfl

/-- The step of a chain from a vertex to itself does nothing. -/
theorem map_chain_self {i : Fin (m + 1)} (h : i ≤ i) (x : A.obj (s.obj i)) :
    A.map (s.map (homOfLE h)) x = x := by
  change A.map (s.map (𝟙 i)) x = x
  rw [s.map_id, A.map_id]
  rfl

/-- Two steps of a chain act like one, on sets. -/
theorem map_map_chain_set {i j l : Fin (m + 1)} (h : i ≤ j) (h' : j ≤ l) (x : P.obj (s.obj i)) :
    P.map (s.map (homOfLE h')) (P.map (s.map (homOfLE h)) x) =
      P.map (s.map (homOfLE (h.trans h'))) x := by
  rw [← ConcreteCategory.comp_apply, ← P.map_comp, ← s.map_comp]
  rfl

/-- A section of sets over a chain. -/
abbrev PointSection (P : I ⥤ Type u) (s : ComposableArrows I m) : Type u :=
  ChainSection (s ⋙ discreteDiagram P ⋙ ObjectProperty.ι _)

/-- The member of a section of sets at a vertex. -/
def member (v : PointSection P s) (i : Fin (m + 1)) : P.obj (s.obj i) :=
  v.val ⦋0⦌ (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)

/-- The chain takes the members of a section to each other. -/
theorem map_member (v : PointSection P s) {i j : Fin (m + 1)} (h : i ≤ j) :
    P.map (s.map (homOfLE h)) (member v i) = member v j := by
  have h₀ := v.compat ⦋1⦌ ⦋0⦌ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (SimplexCategory.mkOfLe i j h)
  have h₁ := v.compat ⦋1⦌ ⦋0⦌ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (SimplexCategory.mkOfLe i j h)
  refine Eq.trans h₀ (h₁.symm.trans ?_)
  change P.map (s.map (𝟙 j)) (member v j) = member v j
  rw [s.map_id, P.map_id]
  rfl

variable (s) in
/-- The section of sets with a given first member. -/
def ofPoint (x : P.obj (s.obj 0)) : PointSection P s where
  val k θ := P.map (s.map (homOfLE (Fin.zero_le (θ.toOrderHom (Fin.last k.len))))) x
  compat _ _ _ _ := map_map_chain_set _ _ x

/-- A section of sets is determined by its first member. -/
theorem eq_ofPoint (v : PointSection P s) : v = ofPoint s (member v 0) := by
  refine ChainSection.ext (funext fun k => funext fun θ => ?_)
  refine Eq.trans ?_ (map_member v (Fin.zero_le (θ.toOrderHom (Fin.last k.len)))).symm
  refine (v.compat k ⦋0⦌ (SimplexCategory.const ⦋0⦌ k (Fin.last k.len)) θ).symm.trans ?_
  change P.map (s.map (𝟙 _)) (member v _) = _
  rw [s.map_id, P.map_id]
  rfl

end Chain

/-! ### The map of a cocycle -/

variable (A P) in
/-- A normalised two-cocycle on the elements of a diagram of sets, with values in a diagram of
abelian groups. -/
structure TwistedCocycle where
  /-- The value at an element and two composable morphisms. -/
  val {a b c : I} (x : P.obj a) (f : a ⟶ b) (g : b ⟶ c) : A.obj c
  val_id_left {a b : I} (x : P.obj a) (g : a ⟶ b) : val x (𝟙 a) g = 0
  val_id_right {a b : I} (x : P.obj a) (f : a ⟶ b) : val x f (𝟙 b) = 0
  val_comp {a b c d : I} (x : P.obj a) (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    val (P.map f x) g h + val x f (g ≫ h) = val x (f ≫ g) h + A.map h (val x f g)

namespace TwistedCocycle

variable (c : TwistedCocycle A P) {s : ComposableArrows I m} (v : PointSection P s)

/-- The value of a cocycle at three vertices of a section. -/
def chainValue {i j l : Fin (m + 1)} (h : i ≤ j) (h' : j ≤ l) : A.obj (s.obj l) :=
  c.val (member v i) (s.map (homOfLE h)) (s.map (homOfLE h'))

/-- The values are normalised. -/
theorem chainValue_eq_zero {i j l : Fin (m + 1)} (h : i ≤ j) (h' : j ≤ l) (e : i = j ∨ j = l) :
    c.chainValue v h h' = 0 := by
  obtain rfl | rfl := e
  · refine Eq.trans ?_ (c.val_id_left (member v i) (s.map (homOfLE h')))
    exact congrArg (fun f => c.val (member v i) f _) (s.map_id i)
  · refine Eq.trans ?_ (c.val_id_right (member v i) (s.map (homOfLE h)))
    exact congrArg (fun f => c.val (member v i) _ f) (s.map_id j)

/-- The values form a cocycle. -/
theorem chainValue_add {i j l n : Fin (m + 1)} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ n) :
    c.chainValue v h' h'' + c.chainValue v h (h'.trans h'') =
      c.chainValue v (h.trans h') h'' + A.map (s.map (homOfLE h'')) (c.chainValue v h h') := by
  have H := c.val_comp (member v i) (s.map (homOfLE h)) (s.map (homOfLE h')) (s.map (homOfLE h''))
  rw [map_member, ← s.map_comp, ← s.map_comp] at H
  exact H

/-- The section of Eilenberg-Mac Lane spaces of a cocycle and a section of sets. -/
def chainSection : ChainSection (s ⋙ twoCocycleDiagram A ⋙ ObjectProperty.ι _) where
  val k θ := (⟨fun ρ => A.map (s.map (homOfLE (θ.toOrderHom.monotone (Fin.le_last _))))
      (c.chainValue v (i := θ.toOrderHom (ρ.toOrderHom 0)) (j := θ.toOrderHom (ρ.toOrderHom 1))
        (l := θ.toOrderHom (ρ.toOrderHom 2))
        (θ.toOrderHom.monotone (ρ.toOrderHom.monotone (by decide)))
        (θ.toOrderHom.monotone (ρ.toOrderHom.monotone (by decide)))),
      fun ρ h => (congrArg _ (c.chainValue_eq_zero v _ _
        (h.imp (congrArg θ.toOrderHom) (congrArg θ.toOrderHom)))).trans (map_zero _),
      fun ρ => by
        have h {a b : Fin 4} (h : a ≤ b) :
            θ.toOrderHom (ρ.toOrderHom a) ≤ θ.toOrderHom (ρ.toOrderHom b) :=
          θ.toOrderHom.monotone (ρ.toOrderHom.monotone h)
        have h' : θ.toOrderHom (ρ.toOrderHom 3) ≤ θ.toOrderHom (Fin.last k.len) :=
          θ.toOrderHom.monotone (Fin.le_last _)
        have H := congrArg (A.map (s.map (homOfLE h'))) (c.chainValue_add v
          (h (a := 0) (b := 1) (by decide)) (h (a := 1) (b := 2) (by decide))
          (h (a := 2) (b := 3) (by decide)))
        refine (map_add _ _ _).symm.trans (H.trans ((map_add _ _ _).trans ?_))
        exact congrArg _ (map_map_chain _ _ _)⟩ :
      twoCocycles (A.obj (s.obj (θ.toOrderHom (Fin.last k.len)))) k)
  compat _ _ _ _ := Subtype.ext (funext fun _ => by exact map_map_chain _ _ _)

/-- The map from the sections of sets to the sections of Eilenberg-Mac Lane spaces of a cocycle. -/
def toMap : sections (discreteDiagram P) ⟶ sections (twoCocycleDiagram A) :=
  ObjectProperty.homMk (Over.homMk
    { app d := ↾fun p => ⟨p.1, c.chainSection (m := d.unop.len) (s := p.1) p.2⟩
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
        Family.ofChains_total_ext rfl (ChainSection.ext (funext fun _ => funext fun _ => rfl)) }
    rfl)

/-- The cocycle zero. -/
instance : Zero (TwistedCocycle A P) :=
  ⟨{  val _ _ _ := 0
      val_id_left _ _ := rfl
      val_id_right _ _ := rfl
      val_comp _ _ _ _ := congrArg (0 + ·) (map_zero _).symm }⟩

/-- The cocycle of a map of diagrams of sets. -/
def comap {Q : I ⥤ Type u} (τ : Q ⟶ P) : TwistedCocycle A Q where
  val x f g := c.val (τ.app _ x) f g
  val_id_left _ _ := c.val_id_left _ _
  val_id_right _ _ := c.val_id_right _ _
  val_comp x f g h := by
    rw [NatTrans.naturality_apply]
    exact c.val_comp _ f g h

end TwistedCocycle

/-! ### Homotopies over the nerve -/

section Cylinder

variable {G F : I ⥤ SSet.{u}}

/-- A simplex of the cylinder on the sections of a diagram. -/
abbrev cylinderSimplex {s : ComposableArrows I m} (v : ChainSection (s ⋙ G)) (p : ⦋m⦌ ⟶ ⦋1⦌) :
    ((sectionsOver G).left ⊗ Δ[1]) _⦋m⦌ :=
  ((⟨s, v⟩ : (sectionsOver G).left _⦋m⦌), (stdSimplex.objEquiv.symm p : Δ[1] _⦋m⦌))

variable (G F) in
/-- A homotopy of maps from the sections of `G` to those of `F`, over the nerve. -/
structure CylinderMap where
  /-- The map from the cylinder. -/
  hom : (sectionsOver G).left ⊗ Δ[1] ⟶ (sectionsOver F).left
  w : hom ≫ (sectionsOver F).hom = fst _ _ ≫ (sectionsOver G).hom

namespace CylinderMap

variable (H : CylinderMap G F) {s : ComposableArrows I m} (v : ChainSection (s ⋙ G))
  (p : ⦋m⦌ ⟶ ⦋1⦌)

/-- A homotopy over the nerve keeps the chains. -/
theorem base_eq : (H.hom.app (op ⦋m⦌) (cylinderSimplex v p)).1 = s :=
  congrArg (fun f : (sectionsOver G).left ⊗ Δ[1] ⟶ nerve I => f.app (op ⦋m⦌) (cylinderSimplex v p))
    H.w

/-- The value of a homotopy at a simplex of the cylinder. -/
def value : ChainSection (s ⋙ F) :=
  ChainSection.push (eqToHom (congrArg (· ⋙ F) (H.base_eq v p)))
    (H.hom.app (op ⦋m⦌) (cylinderSimplex v p)).2

/-- The values of a homotopy restrict to each other. -/
theorem comap_value {l : ℕ} (θ : ⦋l⦌ ⟶ ⦋m⦌) :
    ChainSection.comap θ (H.value v p) =
      H.value (s := s.whiskerLeft θ.toOrderHom.monotone.functor) (ChainSection.comap θ v)
        (θ ≫ p) := by
  have key : ∀ (t : (sectionsOver F).left _⦋m⦌) (t' : (sectionsOver F).left _⦋l⦌)
      (_ : t' = (sectionsOver F).left.map θ.op t) (e : t.1 = s)
      (e' : t'.1 = s.whiskerLeft θ.toOrderHom.monotone.functor),
      ChainSection.comap θ (ChainSection.push (eqToHom (congrArg (· ⋙ F) e)) t.2) =
        ChainSection.push (eqToHom (congrArg (· ⋙ F) e')) t'.2 := by
    rintro ⟨s, w⟩ _ rfl rfl e'
    rfl
  exact key _ _ (NatTrans.naturality_apply H.hom θ.op (cylinderSimplex v p)) (H.base_eq v p)
    (H.base_eq _ _)

/-- The value of a homotopy is read off from its simplex. -/
theorem value_eq {w : ChainSection (s ⋙ F)}
    (h : H.hom.app _ (cylinderSimplex v p) = ⟨s, w⟩) : H.value v p = w := by
  have key : ∀ (t : (sectionsOver F).left _⦋m⦌) (_ : t = ⟨s, w⟩) (e : t.1 = s),
      ChainSection.push (eqToHom (congrArg (· ⋙ F) e)) t.2 = w := by
    rintro _ rfl e
    rfl
  exact key _ h (H.base_eq v p)

end CylinderMap

end Cylinder

/-! ### The cochain of a homotopy -/

section Cochain

variable (H : CylinderMap (discreteDiagram P ⋙ ObjectProperty.ι _)
  (twoCocycleDiagram A ⋙ ObjectProperty.ι _))

section Values

variable {s : ComposableArrows I m} (v : PointSection P s)

/-- The cocycle that a homotopy takes at a simplex of the cylinder. -/
def cylinderCocycle (p : ⦋m⦌ ⟶ ⦋1⦌) : twoCocycles (A.obj (s.obj (Fin.last m))) ⦋m⦌ :=
  (H.value v p).val ⦋m⦌ (𝟙 ⦋m⦌)

/-- The cocycles at a simplex and at its restrictions agree. -/
theorem cylinderCocycle_comap (p : ⦋m⦌ ⟶ ⦋1⦌) {l : ℕ} (θ : ⦋l⦌ ⟶ ⦋m⦌) (ρ : ⦋2⦌ ⟶ ⦋l⦌) :
    A.map (s.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last l)))))
        ((cylinderCocycle H (s := s.whiskerLeft θ.toOrderHom.monotone.functor)
          (ChainSection.comap θ v) (θ ≫ p)).1 ρ) =
      (cylinderCocycle H v p).1 (ρ ≫ θ) := by
  have h := (H.value v p).compat ⦋m⦌ ⦋l⦌ θ (𝟙 ⦋m⦌)
  have h' := congrArg (fun z : ChainSection _ => z.val ⦋l⦌ (𝟙 ⦋l⦌)) (H.comap_value v p θ)
  refine Eq.trans ?_ (congrArg (fun z : twoCocycles (A.obj (s.obj (Fin.last m))) ⦋l⦌ => z.1 ρ) h)
  exact congrArg (fun z : twoCocycles (A.obj (s.obj (θ.toOrderHom (Fin.last l)))) ⦋l⦌ =>
    A.map (s.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last l))))) (z.1 ρ)) h'.symm

/-- The value of the cocycles at a face of a simplex, moved to its last vertex. -/
def faceValue (φ : ⦋2⦌ ⟶ ⦋m⦌) (p : ⦋2⦌ ⟶ ⦋1⦌) : A.obj (s.obj (Fin.last m)) :=
  A.map (s.map (homOfLE (Fin.le_last (φ.toOrderHom (Fin.last 2)))))
    ((cylinderCocycle H (s := s.whiskerLeft φ.toOrderHom.monotone.functor)
      (ChainSection.comap φ v) p).1 (𝟙 ⦋2⦌))

/-- The values at the faces of a simplex form a cocycle on the cylinder. -/
theorem faceValue_add (θ : ⦋3⦌ ⟶ ⦋m⦌) (q : ⦋3⦌ ⟶ ⦋1⦌) :
    faceValue H v (SimplexCategory.δ 0 ≫ θ) (SimplexCategory.δ 0 ≫ q) +
        faceValue H v (SimplexCategory.δ 2 ≫ θ) (SimplexCategory.δ 2 ≫ q) =
      faceValue H v (SimplexCategory.δ 1 ≫ θ) (SimplexCategory.δ 1 ≫ q) +
        faceValue H v (SimplexCategory.δ 3 ≫ θ) (SimplexCategory.δ 3 ≫ q) := by
  let f := A.map (s.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last 3)))))
  let z : twoCocycles (A.obj (s.obj (θ.toOrderHom (Fin.last 3)))) ⦋3⦌ :=
    cylinderCocycle H (s := s.whiskerLeft θ.toOrderHom.monotone.functor) (ChainSection.comap θ v) q
  have key (j : Fin 4) : f (z.1 (SimplexCategory.δ j)) =
      faceValue H v (SimplexCategory.δ j ≫ θ) (SimplexCategory.δ j ≫ q) := by
    refine (congrArg f (cylinderCocycle_comap H (s := s.whiskerLeft θ.toOrderHom.monotone.functor)
      (ChainSection.comap θ v) q (SimplexCategory.δ j) (𝟙 _)).symm).trans ?_
    exact map_map_chain _ _ _
  rw [← key, ← key, ← key, ← key]
  exact (map_add f.hom _ _).symm.trans ((congrArg f (z.2.2 (𝟙 _))).trans (map_add f.hom _ _))

end Values

/-- The map to the interval that takes the value zero `a` times. -/
def cut (n a : ℕ) : ⦋n⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom ⟨fun i => if i.val < a then 0 else 1, fun i j h => by
    have h' : i.val ≤ j.val := h
    dsimp only
    split_ifs
    · exact le_rfl
    · exact Fin.zero_le _
    · omega
    · exact le_rfl⟩

/-- The cochain of a homotopy, at an edge. -/
def edgeCochain {s : ComposableArrows I 1} (v : PointSection P s) : A.obj (s.obj 1) :=
  faceValue H v (SimplexCategory.σ 0) (cut 2 1) - faceValue H v (SimplexCategory.σ 1) (cut 2 2)

/-- The cochain of a homotopy, at an element and a morphism. -/
def homotopyCochain {a b : I} (x : P.obj a) (f : a ⟶ b) : A.obj b :=
  edgeCochain H (ofPoint (ComposableArrows.mk₁ f) x)

/-- An edge is given by an element and a morphism. -/
theorem edgeCochain_eq {s : ComposableArrows I 1} (v : PointSection P s) :
    edgeCochain H v = homotopyCochain H (member v 0) (s.map (homOfLE (Fin.zero_le 1))) := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective s
  exact congrArg _ (eq_ofPoint v)

section Triangle

variable {s : ComposableArrows I 2} (v : PointSection P s)

/-- The cochain at a side of a triangle. -/
theorem map_edgeCochain (j : Fin 3) :
    A.map (s.map (homOfLE (Fin.le_last ((SimplexCategory.δ j).toOrderHom 1))))
        (edgeCochain H (s := s.whiskerLeft (SimplexCategory.δ j).toOrderHom.monotone.functor)
          (ChainSection.comap (SimplexCategory.δ j) v)) =
      faceValue H v (SimplexCategory.σ 0 ≫ SimplexCategory.δ j) (cut 2 1) -
        faceValue H v (SimplexCategory.σ 1 ≫ SimplexCategory.δ j) (cut 2 2) := by
  refine (map_sub _ _ _).trans (congrArg₂ _ ?_ ?_) <;> exact map_map_chain _ _ _

/-- The difference of the two ends of the prism on a triangle is the coboundary of the cochain. -/
theorem faceValue_coboundary :
    faceValue H v (𝟙 _) (cut 2 0) +
        (faceValue H v (SimplexCategory.σ 0 ≫ SimplexCategory.δ 1) (cut 2 1) -
          faceValue H v (SimplexCategory.σ 1 ≫ SimplexCategory.δ 1) (cut 2 2)) =
      faceValue H v (𝟙 _) (cut 2 3) +
        (faceValue H v (SimplexCategory.σ 0 ≫ SimplexCategory.δ 0) (cut 2 1) -
          faceValue H v (SimplexCategory.σ 1 ≫ SimplexCategory.δ 0) (cut 2 2)) +
        (faceValue H v (SimplexCategory.σ 0 ≫ SimplexCategory.δ 2) (cut 2 1) -
          faceValue H v (SimplexCategory.σ 1 ≫ SimplexCategory.δ 2) (cut 2 2)) := by
  have h₀ := faceValue_add H v (SimplexCategory.σ 0) (cut 3 1)
  have h₁ := faceValue_add H v (SimplexCategory.σ 1) (cut 3 2)
  have h₂ := faceValue_add H v (SimplexCategory.σ 2) (cut 3 3)
  have e {n : ℕ} {φ ψ : ⦋2⦌ ⟶ ⦋n⦌} (h : ∀ i, φ.toOrderHom i = ψ.toOrderHom i) : φ = ψ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))
  rw [e (φ := SimplexCategory.δ 0 ≫ SimplexCategory.σ 0) (ψ := 𝟙 _) (by decide),
    e (φ := SimplexCategory.δ 1 ≫ SimplexCategory.σ 0) (ψ := 𝟙 _) (by decide),
    e (φ := SimplexCategory.δ 2 ≫ SimplexCategory.σ 0)
      (ψ := SimplexCategory.σ 0 ≫ SimplexCategory.δ 1) (by decide),
    e (φ := SimplexCategory.δ 3 ≫ SimplexCategory.σ 0)
      (ψ := SimplexCategory.σ 0 ≫ SimplexCategory.δ 2) (by decide),
    e (φ := SimplexCategory.δ 0 ≫ cut 3 1) (ψ := cut 2 0) (by decide),
    e (φ := SimplexCategory.δ 1 ≫ cut 3 1) (ψ := cut 2 1) (by decide),
    e (φ := SimplexCategory.δ 2 ≫ cut 3 1) (ψ := cut 2 1) (by decide),
    e (φ := SimplexCategory.δ 3 ≫ cut 3 1) (ψ := cut 2 1) (by decide)] at h₀
  rw [e (φ := SimplexCategory.δ 0 ≫ SimplexCategory.σ 1)
      (ψ := SimplexCategory.σ 0 ≫ SimplexCategory.δ 0) (by decide),
    e (φ := SimplexCategory.δ 1 ≫ SimplexCategory.σ 1) (ψ := 𝟙 _) (by decide),
    e (φ := SimplexCategory.δ 2 ≫ SimplexCategory.σ 1) (ψ := 𝟙 _) (by decide),
    e (φ := SimplexCategory.δ 3 ≫ SimplexCategory.σ 1)
      (ψ := SimplexCategory.σ 1 ≫ SimplexCategory.δ 2) (by decide),
    e (φ := SimplexCategory.δ 0 ≫ cut 3 2) (ψ := cut 2 1) (by decide),
    e (φ := SimplexCategory.δ 1 ≫ cut 3 2) (ψ := cut 2 1) (by decide),
    e (φ := SimplexCategory.δ 2 ≫ cut 3 2) (ψ := cut 2 2) (by decide),
    e (φ := SimplexCategory.δ 3 ≫ cut 3 2) (ψ := cut 2 2) (by decide)] at h₁
  rw [e (φ := SimplexCategory.δ 0 ≫ SimplexCategory.σ 2)
      (ψ := SimplexCategory.σ 1 ≫ SimplexCategory.δ 0) (by decide),
    e (φ := SimplexCategory.δ 1 ≫ SimplexCategory.σ 2)
      (ψ := SimplexCategory.σ 1 ≫ SimplexCategory.δ 1) (by decide),
    e (φ := SimplexCategory.δ 2 ≫ SimplexCategory.σ 2) (ψ := 𝟙 _) (by decide),
    e (φ := SimplexCategory.δ 3 ≫ SimplexCategory.σ 2) (ψ := 𝟙 _) (by decide),
    e (φ := SimplexCategory.δ 0 ≫ cut 3 3) (ψ := cut 2 2) (by decide),
    e (φ := SimplexCategory.δ 1 ≫ cut 3 3) (ψ := cut 2 2) (by decide),
    e (φ := SimplexCategory.δ 2 ≫ cut 3 3) (ψ := cut 2 2) (by decide),
    e (φ := SimplexCategory.δ 3 ≫ cut 3 3) (ψ := cut 2 3) (by decide)] at h₂
  linear_combination (norm := abel) h₀ - h₁ + h₂

variable (c c' : TwistedCocycle A P)

/-- The value at an end of the prism on a triangle, for the map of a cocycle. -/
theorem faceValue_id (p : ⦋2⦌ ⟶ ⦋1⦌)
    (h : H.hom.app _ (cylinderSimplex v p) = ⟨s, c.chainSection v⟩) :
    faceValue H v (𝟙 _) p = c.chainValue v (i := 0) (j := 1) (l := 2) (by decide) (by decide) := by
  refine (congrArg (faceValue H v (𝟙 _)) (Category.id_comp p).symm).trans
    ((cylinderCocycle_comap H v p (𝟙 _) (𝟙 _)).trans ?_)
  refine (congrArg (fun z : ChainSection (s ⋙ twoCocycleDiagram A ⋙ ObjectProperty.ι _) =>
    (show twoCocycles (A.obj (s.obj (Fin.last 2))) ⦋2⦌ from z.val ⦋2⦌ (𝟙 _)).1 (𝟙 ⦋2⦌))
      (H.value_eq v p h)).trans ?_
  exact map_chain_self _ _

/-- The cochain of a homotopy bounds the difference of its ends, on a triangle. -/
theorem chainValue_add_homotopyCochain
    (h : H.hom.app _ (cylinderSimplex v (cut 2 3)) = ⟨s, c.chainSection v⟩)
    (h' : H.hom.app _ (cylinderSimplex v (cut 2 0)) = ⟨s, c'.chainSection v⟩) :
    c'.chainValue v (i := 0) (j := 1) (l := 2) (by decide) (by decide) +
        homotopyCochain H (member v 0) (s.map (homOfLE (x := 0) (y := 2) (by decide))) =
      c.chainValue v (i := 0) (j := 1) (l := 2) (by decide) (by decide) +
        homotopyCochain H (member v 1) (s.map (homOfLE (x := 1) (y := 2) (by decide))) +
        A.map (s.map (homOfLE (x := 1) (y := 2) (by decide)))
          (homotopyCochain H (member v 0) (s.map (homOfLE (x := 0) (y := 1) (by decide)))) := by
  have key := faceValue_coboundary H v
  rw [← map_edgeCochain, ← map_edgeCochain, ← map_edgeCochain] at key
  refine (congrArg₂ _ (faceValue_id H v c' _ h').symm ?_).trans (key.trans
    (congrArg₂ _ (congrArg₂ _ (faceValue_id H v c _ h) ?_) ?_))
  · refine Eq.symm ?_
    exact (congrArg _ (edgeCochain_eq H _)).trans (map_chain_self _ _)
  · exact (congrArg _ (edgeCochain_eq H _)).trans (map_chain_self _ _)
  · exact congrArg _ (edgeCochain_eq H _)

end Triangle

end Cochain

/-- **Homotopic cocycles are cohomologous.** If the maps of two cocycles are homotopic over the
nerve, the cocycles differ by the coboundary of a function of an element and a morphism. -/
theorem exists_cochain_of_areHomotopic {c c' : TwistedCocycle A P}
    (h : AreHomotopic c.toMap c'.toMap) :
    ∃ b : ∀ {i j : I}, P.obj i → (i ⟶ j) → A.obj j, ∀ {i j l : I} (x : P.obj i) (f : i ⟶ j)
      (g : j ⟶ l), c'.val x f g + b x (f ≫ g) =
        c.val x f g + b (P.map f x) g + A.map g (b x f) := by
  obtain ⟨H', hw, h₀, h₁⟩ := h
  let H : CylinderMap (discreteDiagram P ⋙ ObjectProperty.ι _)
    (twoCocycleDiagram A ⋙ ObjectProperty.ι _) := ⟨H', hw⟩
  refine ⟨homotopyCochain H, fun {i j l} x f g => ?_⟩
  let s := ComposableArrows.mk₂ f g
  have hp (p : ⦋2⦌ ⟶ ⦋1⦌) (j : Fin 2) (hj : ∀ i, p.toOrderHom i = j) (v : PointSection P s) :
      cylinderSimplex v p = (⟨s, v⟩, (SSet.const (stdSimplex.obj₀Equiv.symm j) :
        (sectionsOver (discreteDiagram P ⋙ ObjectProperty.ι _)).left ⟶ Δ[1]).app (op ⦋2⦌) ⟨s, v⟩) :=
    Prod.ext rfl (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => hj i))))
  have key := chainValue_add_homotopyCochain H (ofPoint s x) c c'
    ((congrArg _ (hp _ 0 (by decide) _)).trans
      (congrArg (fun f => f.app (op ⦋2⦌) ⟨s, ofPoint s x⟩) h₀))
    ((congrArg _ (hp _ 1 (by decide) _)).trans
      (congrArg (fun f => f.app (op ⦋2⦌) ⟨s, ofPoint s x⟩) h₁))
  have e : member (ofPoint s x) 0 = x := by
    change P.map (𝟙 i) x = x
    rw [P.map_id]
    rfl
  have e' : member (ofPoint s x) 1 = P.map f x := rfl
  rw [TwistedCocycle.chainValue, TwistedCocycle.chainValue, e, e'] at key
  exact key

end ComplementaryLemmas.StrictDiagrams

end
