import Canon.CategoryTheory.Bicategory.BurnsideCube
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finite.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for cube functors

The example `flips n` sends every vertex to a point and an arrow `v ⟶ w` to the ways of marking
some of the coordinates that change along it; two markings compose by union.
-/

universe u

namespace BurnsideCube.Sanity

open CategoryTheory Bicategory Burnside

/-- The markings of some of the coordinates in which `v` is `1` and `w` is `0`. -/
def Mark {n : ℕ} (v w : Cube n) : Type :=
  { f : Fin n → Bool // ∀ i, f i = true → v.vertex i = true ∧ w.vertex i = false }

instance {n : ℕ} (v w : Cube n) : Finite (Mark v w) := Subtype.finite

theorem mark_eq {n : ℕ} {v w : Cube n} {f g : Mark v w} (h : ∀ i, f.1 i = g.1 i) : f = g :=
  Subtype.ext (funext h)

theorem mark_self {n : ℕ} {v : Cube n} (f : Mark v v) (i : Fin n) : f.1 i = false := by
  cases hf : f.1 i
  · rfl
  · obtain ⟨h₁, h₂⟩ := f.2 i hf
    exact absurd h₁ (by rw [h₂]; decide)

instance {n : ℕ} (v : Cube n) : Subsingleton (Mark v v) :=
  ⟨fun f g => mark_eq fun i => (mark_self f i).trans (mark_self g i).symm⟩

/-- The empty marking. -/
def Mark.none {n : ℕ} (v w : Cube n) : Mark v w :=
  ⟨fun _ => false, fun _ h => absurd h Bool.false_ne_true⟩

/-- The correspondence of markings, between two points. -/
def markCorr {n : ℕ} (v w : Cube n) :
    (⟨Mark v v, inferInstance⟩ : FiniteSet.{0}) ⟶ ⟨Mark w w, inferInstance⟩ :=
  (⟨Mark v w, inferInstance, fun _ => Mark.none v v, fun _ => Mark.none w w⟩ :
    Correspondence _ _)

theorem markCorr_self {n : ℕ} (v : Cube n) : markCorr v v = 𝟙 _ := by
  show Correspondence.mk (Mark v v) _ _ _ = Correspondence.mk (Mark v v) _ _ _
  congr 1 <;> funext f <;> exact Subsingleton.elim _ _

/-- Union of markings along `v ⟶ w ⟶ z`, a bijection. -/
def union {n : ℕ} {v w z : Cube n} (hvw : ∀ i, w.vertex i ≤ v.vertex i)
    (hwz : ∀ i, z.vertex i ≤ w.vertex i) : markCorr v w ≫ markCorr w z ⟶ markCorr v z :=
  Correspondence.Hom.mk
    { toFun := fun p => ⟨fun i => p.1.1.1 i || p.1.2.1 i, fun i hi => by
        rcases Bool.or_eq_true_iff.1 hi with h | h
        · exact ⟨Bool.eq_true_of_true_le ((p.1.1.2 i h).1 ▸ hvw i), (p.1.1.2 i h).2⟩
        · exact ⟨(p.1.2.2 i h).1, Bool.eq_false_of_le_false ((p.1.2.2 i h).2 ▸ hwz i)⟩⟩
      invFun := fun h => ⟨(⟨fun i => h.1 i && w.vertex i, fun i hi => by
          rw [Bool.and_eq_true] at hi
          exact ⟨hi.2, (h.2 i hi.1).2⟩⟩,
        ⟨fun i => h.1 i && !w.vertex i, fun i hi => by
          rw [Bool.and_eq_true, Bool.not_eq_true'] at hi
          exact ⟨(h.2 i hi.1).1, hi.2⟩⟩), Subsingleton.elim (α := Mark w w) _ _⟩
      left_inv := fun p => by
        refine Subtype.ext (Prod.ext (mark_eq fun i => ?_) (mark_eq fun i => ?_))
        · show ((p.1.1.1 i || p.1.2.1 i) && w.vertex i) = p.1.1.1 i
          cases hg : p.1.1.1 i
          · cases hf : p.1.2.1 i
            · rfl
            · simp [(p.1.2.2 i hf).2]
          · simp [(p.1.1.2 i hg).1]
        · show ((p.1.1.1 i || p.1.2.1 i) && !w.vertex i) = p.1.2.1 i
          cases hf : p.1.2.1 i
          · cases hg : p.1.1.1 i
            · rfl
            · simp [(p.1.1.2 i hg).1]
          · simp [(p.1.2.2 i hf).2]
      right_inv := fun h => mark_eq fun i => by
        show (h.1 i && w.vertex i || h.1 i && !w.vertex i) = h.1 i
        cases h.1 i <;> cases w.vertex i <;> rfl }
    (fun _ => Subsingleton.elim (α := Mark v v) _ _)
    (fun _ => Subsingleton.elim (α := Mark z z) _ _)

/-- Replacing the first of two composed correspondences by an equal one keeps the element of the
second. -/
theorem fst_eqToHom {X Y Z : FiniteSet.{0}} {A B : X ⟶ Y} (h : A = B) (g : Y ⟶ Z)
    (e : A ≫ g = B ≫ g) (p : (A ≫ g).carrier) :
    ((eqToHom e : A ≫ g ⟶ B ≫ g).toEquiv p).1.1 = p.1.1 := by
  subst h
  rfl

/-- Replacing the second of two composed correspondences by an equal one keeps the element of the
first. -/
theorem snd_eqToHom {X Y Z : FiniteSet.{0}} (f : X ⟶ Y) {A B : Y ⟶ Z} (h : A = B)
    (e : f ≫ A = f ≫ B) (p : (f ≫ A).carrier) :
    ((eqToHom e : f ≫ A ⟶ f ≫ B).toEquiv p).1.2 = p.1.2 := by
  subst h
  rfl

/-- Example. The cube functor of markings, on the cube of every dimension. -/
def flips (n : ℕ) : CubeFunctor.{0} n :=
  StrictlyUnitaryLaxFunctor.mk'
    { obj := fun v => ⟨Mark v.as v.as, inferInstance⟩
      map := fun {v w} _ => markCorr v.as w.as
      map_id := fun v => markCorr_self v.as
      map₂ := fun _ => 𝟙 _
      map₂_id := fun _ => rfl
      map₂_comp := fun _ _ => rfl
      mapComp := fun f g => union f.as.down.down g.as.down.down
      mapComp_naturality_left := fun {_ _ _ _ _} _ _ => Correspondence.hom_ext fun _ => rfl
      mapComp_naturality_right := fun {_ _ _} _ {_ _} _ => Correspondence.hom_ext fun _ => rfl
      map₂_leftUnitor := fun {v w} f => Correspondence.hom_ext fun x => mark_eq fun i => by
        have h := fst_eqToHom (markCorr_self v.as).symm (markCorr v.as w.as)
          (congrArg (· ≫ markCorr v.as w.as) (markCorr_self v.as).symm)
          ((λ_ (markCorr v.as w.as)).inv.toEquiv x)
        show x.1 i = (_ || _)
        exact ((congrArg₂ (· || ·) (congrArg (fun z => z.1 i) h)
          (mark_self (v := v.as) _ i)).trans (Bool.or_false _)).symm
      map₂_rightUnitor := fun {v w} f => Correspondence.hom_ext fun x => mark_eq fun i => by
        have h := snd_eqToHom (markCorr v.as w.as) (markCorr_self w.as).symm
          (congrArg (markCorr v.as w.as ≫ ·) (markCorr_self w.as).symm)
          ((ρ_ (markCorr v.as w.as)).inv.toEquiv x)
        show x.1 i = (_ || _)
        exact ((congrArg₂ (· || ·) (mark_self (v := w.as) _ i)
          (congrArg (fun z => z.1 i) h)).trans (Bool.false_or _)).symm
      map₂_associator := fun f g h => Correspondence.hom_ext fun p => mark_eq fun i =>
        (Bool.or_assoc _ _ _).symm }

/-- The correspondence given by a map of finite sets: its graph. -/
def graph {X Y : FiniteSet.{0}} (f : X.carrier → Y.carrier) : X ⟶ Y :=
  (⟨X.carrier, X.finite, fun x => x, f⟩ : Correspondence X Y)

/-- A graph determines its map. -/
theorem graph_inj {X Y : FiniteSet.{0}} {k k' : X.carrier → Y.carrier}
    (h : graph k = graph k') : k = k' :=
  eq_of_heq (Sigma.mk.inj
    (congrArg (fun A => (⟨A.carrier, A.target⟩ : Σ T : Type, T → Y.carrier)) h)).2

/-- A 2-morphism between equal graphs is the identity on elements. -/
theorem eqToHom_graph {X Y : FiniteSet.{0}} {k k' : X.carrier → Y.carrier}
    (h : graph k = graph k') (x : X.carrier) : (eqToHom h).toEquiv x = x := by
  obtain rfl : k = k' := graph_inj h
  rfl

/-- Graphs compose to the graph of the composite. -/
def graphComp {X Y Z : FiniteSet.{0}} (f : X.carrier → Y.carrier) (g : Y.carrier → Z.carrier)
    (k : X.carrier → Z.carrier) (hk : ∀ x, k x = g (f x)) : graph f ≫ graph g ⟶ graph k :=
  Correspondence.Hom.mk
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(f x, x), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext p.2 rfl)
      right_inv := fun _ => rfl }
    (fun _ => rfl) (fun p => (hk p.1.2).trans (congrArg g p.2))

/-- The element of the first correspondence survives when it replaces an identity. -/
theorem first_id {X Z : FiniteSet.{0}} {k : X.carrier → X.carrier} (h : graph k = 𝟙 X)
    (g : X ⟶ Z) (e : 𝟙 X ≫ g = graph k ≫ g) (p : (𝟙 X ≫ g).carrier) :
    ((eqToHom e).toEquiv p).1.2 = p.1.2 := by
  obtain rfl : k = fun x => x := graph_inj h
  rfl

/-- Example. An ordinary diagram of finite sets on the cube is a cube functor, by graphs. -/
def ofDiagram {n : ℕ} (X : Cube n → FiniteSet.{0})
    (m : ∀ {v w : Cube n}, (v ⟶ w) → (X v).carrier → (X w).carrier)
    (m_id : ∀ v x, m (𝟙 v) x = x)
    (m_comp : ∀ {u v w : Cube n} (f : u ⟶ v) (g : v ⟶ w) x, m (f ≫ g) x = m g (m f x)) :
    CubeFunctor.{0} n :=
  StrictlyUnitaryLaxFunctor.mk'
    { obj := fun v => X v.as
      map := fun f => graph (m f.as)
      map_id := fun v => by
        show graph (m (𝟙 v.as)) = _
        rw [show m (𝟙 v.as) = fun x => x from funext (m_id v.as)]
        rfl
      map₂ := fun η => eqToHom (by rw [LocallyDiscrete.eq_of_hom η])
      map₂_id := fun _ => rfl
      map₂_comp := fun η θ => by simp
      mapComp := fun f g => graphComp (m f.as) (m g.as) (m (f ≫ g).as) (m_comp f.as g.as)
      mapComp_naturality_left := fun {_ _ _ f f'} η g => by
        obtain rfl : f = f' := LocallyDiscrete.eq_of_hom η
        exact Correspondence.hom_ext fun _ => rfl
      mapComp_naturality_right := fun {_ _ _} f {g g'} η => by
        obtain rfl : g = g' := LocallyDiscrete.eq_of_hom η
        exact Correspondence.hom_ext fun _ => rfl
      map₂_leftUnitor := fun {v w} f => Correspondence.hom_ext fun x => by
        refine (eqToHom_graph _ x).trans ?_
        have h : graph (m (𝟙 v.as)) = 𝟙 _ := by
          rw [show m (𝟙 v.as) = fun x => x from funext (m_id v.as)]
          rfl
        show x = _
        have hx : x = ((λ_ (graph (m f.as))).inv.toEquiv x).1.2 := rfl
        exact hx.trans (first_id h (graph (m f.as)) (congrArg (· ≫ graph (m f.as)) h.symm)
          ((λ_ (graph (m f.as))).inv.toEquiv x)).symm
      map₂_rightUnitor := fun {v w} f => Correspondence.hom_ext fun x => by
        refine (eqToHom_graph _ x).trans ?_
        have h : graph (m (𝟙 w.as)) = 𝟙 _ := by
          rw [show m (𝟙 w.as) = fun x => x from funext (m_id w.as)]
          rfl
        exact (snd_eqToHom (graph (m f.as)) h.symm (congrArg (graph (m f.as) ≫ ·) h.symm)
          ((ρ_ (graph (m f.as))).inv.toEquiv x)).symm
      map₂_associator := fun f g h => Correspondence.hom_ext fun p => by
        rw [Correspondence.comp_toEquiv_apply, Correspondence.comp_toEquiv_apply]
        exact (eqToHom_graph _ _).trans rfl }

/-- Example. The diagram on the interval that sends `1` to the empty set and `0` to a point. -/
def emptyToPoint : CubeFunctor.{0} 1 :=
  ofDiagram (fun v => ⟨PLift (v.vertex 0 = false), inferInstance⟩)
    (fun f x => ⟨Bool.eq_false_of_le_false (x.down ▸ f.down.down 0)⟩)
    (fun _ _ => rfl) (fun _ _ _ => rfl)

/-- The vertex with all coordinates `1`. -/
def top (n : ℕ) : Cube n := ⟨fun _ => true⟩

/-- The vertex with all coordinates `0`. -/
def bot (n : ℕ) : Cube n := ⟨fun _ => false⟩

/-- Property. An identity goes to the identity correspondence. -/
theorem map_id {n : ℕ} (F : CubeFunctor.{u} n) (v : Cube n) :
    F.corr (CategoryStruct.id v) = CategoryStruct.id (F.atVertex v) :=
  F.map_id ⟨v⟩

/-- Property. The unit 2-morphism is the identity. -/
theorem mapId_eq {n : ℕ} (F : CubeFunctor.{u} n) (v : LocallyDiscrete (Cube n)) :
    F.mapId v = eqToHom (F.map_id v).symm :=
  F.mapId_eq_eqToHom v

/-- Property. All structure 2-morphisms of composition are bijections. -/
theorem isIso_mapComp {n : ℕ} (F : CubeFunctor.{u} n) {a b c : LocallyDiscrete (Cube n)}
    (f : a ⟶ b) (g : b ⟶ c) : IsIso (F.mapComp f g) :=
  (Correspondence.isoOfHom (F.mapComp f g)).isIso_hom

/-- Non-example. Data with composable elements over two arrows and none over their composite
extend to no cube functor. -/
theorem nonempty_map_comp {n : ℕ} (F : CubeFunctor.{u} n) {a b c : LocallyDiscrete (Cube n)}
    (f : a ⟶ b) (g : b ⟶ c) (h : Nonempty (F.map f ≫ F.map g).carrier) :
    Nonempty (F.map (f ≫ g)).carrier :=
  h.map (F.mapComp f g).toEquiv

/-- Property. Both ways of composing three arrows give the same bijection. -/
theorem associativity {n : ℕ} (F : CubeFunctor.{u} n) {a b c d : LocallyDiscrete (Cube n)}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.mapComp f g ▷ F.map h ≫ F.mapComp (f ≫ g) h ≫ F.map₂ (α_ f g h).hom =
      (α_ (F.map f) (F.map g) (F.map h)).hom ≫ F.map f ◁ F.mapComp g h ≫
        F.mapComp f (g ≫ h) :=
  F.map₂_associator f g h

/-- Degenerate case. On the cube of dimension `0` all values agree. -/
theorem obj_eq_zero (F : CubeFunctor.{u} 0) (v w) : F.obj v = F.obj w := by
  obtain ⟨⟨v⟩⟩ := v
  obtain ⟨⟨w⟩⟩ := w
  rw [Subsingleton.elim v w]

/-- Every 2-morphism of the Burnside 2-category can be cancelled on the left. -/
theorem cancel_left {X Y : FiniteSet.{u}} {p q r : X ⟶ Y} (η : p ⟶ q) {x y : q ⟶ r}
    (h : η ≫ x = η ≫ y) : x = y :=
  (cancel_epi (Correspondence.isoOfHom η).hom).1 h

/-- Classification. A cube functor of dimension `0` is nothing more than a finite set: two with
the same set are equal. -/
theorem eq_of_atVertex_eq (F G : CubeFunctor.{u} 0)
    (h : ∀ v, F.atVertex v = G.atVertex v) : F = G := by
  have hid : ∀ {a b : LocallyDiscrete (Cube 0)} (f : a ⟶ b), ∃ e : a = b, f = eqToHom e := by
    intro a b f
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨b⟩⟩ := b
    obtain rfl : a = b := Subsingleton.elim a b
    exact ⟨rfl, Discrete.ext (ULift.ext _ _ (Subsingleton.elim _ _))⟩
  obtain ⟨⟨⟨⟨⟨oF, mF⟩, m₂F⟩, i₂F, c₂F⟩, iF, cF, a₁, a₂, a₃, a₄, a₅⟩, sF, tF⟩ := F
  obtain ⟨⟨⟨⟨⟨oG, mG⟩, m₂G⟩, i₂G, c₂G⟩, iG, cG, b₁, b₂, b₃, b₄, b₅⟩, sG, tG⟩ := G
  obtain rfl : oF = oG := funext fun v => h v.as
  obtain rfl : @mF = @mG := by
    funext a b f
    obtain ⟨rfl, rfl⟩ := hid f
    exact (sF a).trans (sG a).symm
  obtain rfl : @m₂F = @m₂G := by
    funext a b f g η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    exact (i₂F f).trans (i₂G f).symm
  obtain rfl : @iF = @iG := funext fun a => (tF a).trans (tG a).symm
  obtain rfl : @cF = @cG := by
    funext a b c f g
    obtain ⟨rfl, rfl⟩ := hid f
    have hu := (a₄ g).symm.trans (b₄ g)
    exact cancel_left _ (cancel_left _ hu)
  rfl

/-- Example. In dimension `1` the two values can differ. -/
theorem emptyToPoint_obj :
    IsEmpty (emptyToPoint.obj ⟨top 1⟩).carrier ∧ Nonempty (emptyToPoint.obj ⟨bot 1⟩).carrier :=
  ⟨(show IsEmpty (PLift ((top 1).vertex 0 = false)) from
      ⟨fun x => Bool.false_ne_true x.down.symm⟩),
    (show Nonempty (PLift ((bot 1).vertex 0 = false)) from ⟨⟨rfl⟩⟩)⟩

/-- Convention. There is an arrow from all ones to all zeros, and none back. -/
theorem arrows (n : ℕ) :
    Nonempty ((⟨top n⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨bot n⟩) ∧
      (0 < n → IsEmpty ((⟨bot n⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨top n⟩)) :=
  ⟨⟨⟨⟨⟨fun _ => Bool.false_le _⟩⟩⟩⟩, fun h => ⟨fun f =>
    absurd (f.as.down.down ⟨0, h⟩) (by decide : ¬ true ≤ false)⟩⟩

/-- Value. From all ones to all zeros the markings are all `2 ^ n` sets of coordinates. -/
theorem card_flips (n : ℕ) (f : (⟨top n⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨bot n⟩) :
    Nat.card ((flips n).map f).carrier = 2 ^ n :=
  (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ _ _ => ⟨rfl, rfl⟩)).trans
    (by simp [Nat.card_eq_fintype_card])

/-- The vertex of the square with first coordinate `0` and second `1`. -/
def side : Cube 2 := ⟨fun i => decide (i = 1)⟩

/-- Value. Along `11 ⟶ 01 ⟶ 00`, marking the first and then the second coordinate gives both. -/
theorem mapComp_flips (f : (⟨top 2⟩ : LocallyDiscrete (Cube 2)) ⟶ ⟨side⟩)
    (g : (⟨side⟩ : LocallyDiscrete (Cube 2)) ⟶ ⟨bot 2⟩) (p) (i : Fin 2)
    (h₁ : p.1.2.1 0 = true) (h₂ : p.1.1.1 1 = true) :
    (((flips 2).mapComp f g).toEquiv p).1 i = true := by
  show (p.1.1.1 i || p.1.2.1 i) = true
  rcases (by omega : i.val = 0 ∨ i.val = 1) with h | h
  · rw [show i = 0 from Fin.ext h]
    exact (congrArg (_ || ·) h₁).trans (Bool.or_true _)
  · rw [show i = 1 from Fin.ext h]
    exact (congrArg (· || _) h₂).trans (Bool.true_or _)

/-- Example. Both coordinates can be marked along the two edges of that path. -/
theorem exists_marks (f : (⟨top 2⟩ : LocallyDiscrete (Cube 2)) ⟶ ⟨side⟩)
    (g : (⟨side⟩ : LocallyDiscrete (Cube 2)) ⟶ ⟨bot 2⟩) :
    ∃ p : ((flips 2).map f ≫ (flips 2).map g).carrier, p.1.2.1 0 = true ∧ p.1.1.1 1 = true :=
  ⟨⟨((⟨fun i => decide (i = 1), fun _ hi => ⟨hi, rfl⟩⟩ : Mark side (bot 2)),
      (⟨fun i => decide (i ≠ 1), fun _ hi => ⟨rfl, by simpa [side] using hi⟩⟩ :
        Mark (top 2) side)), Subsingleton.elim (α := Mark side side) _ _⟩, rfl, rfl⟩

end BurnsideCube.Sanity
