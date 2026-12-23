/-
Extension of cocones from strict factorisations to isotopies.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskFunctor
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Transport

/-!
# Cocones on strict factorisations act on isotopies

A shrink of an object `D` is a morphism `s : D' ⟶ D` that acts by an equivalence and such that
near each map `e : D ⟶ M` the composites `s ≫ e` factor continuously through the objects over
`M` through which `e` factors.  When there are enough shrinks, every cocone on the strict
factorisations carries exactly one action of the path classes of maps to `M`, and every map of
cocones commutes with these actions.

## Main definitions and results

* `DiskFunctor.Shrink`, `DiskFunctor.ShrinkSystem`: shrinks and a system of enough shrinks.
* `DiskFunctor.ShrinkSystem.pathAction`: the action on a cocone.
* `DiskFunctor.ShrinkSystem.move_comp_app`: maps of cocones commute with all actions.
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe vE uE v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} (F : DiskFunctor.{v, u} hC P) (M : C)

/-- A morphism to `D` that acts by an equivalence and after which the maps near a map to `M`
factor continuously through the same objects over `M`. -/
structure Shrink (D : {D : C // P D}) where
  /-- The source. -/
  src : {D : C // P D}
  /-- The morphism. -/
  incl : src.1 ⟶ D.1
  isEquivalence : ((F.map src D).obj ⟨incl⟩).IsEquivalence
  /-- The maps near those that factor through an object over `M`. -/
  near : ∀ W : {D : C // P D}, (W.1 ⟶ M) → Opens (D.1 ⟶ M)
  /-- The factorisation of the composite with such a map. -/
  lift : ∀ (W : {D : C // P D}) (w : W.1 ⟶ M), C(near W w, src.1 ⟶ W.1)
  lift_comp : ∀ (W : {D : C // P D}) (w : W.1 ⟶ M) (e : near W w), lift W w e ≫ w = incl ≫ e.1
  mem_near : ∀ {W : {D : C // P D}} {w : W.1 ⟶ M} (a : D.1 ⟶ W.1) {e : D.1 ⟶ M},
    a ≫ w = e → e ∈ near W w
  directed : ∀ {W W' : {D : C // P D}} {w : W.1 ⟶ M} {w' : W'.1 ⟶ M} {e : D.1 ⟶ M},
    e ∈ near W w → e ∈ near W' w' → ∃ (W'' : {D : C // P D}) (w'' : W''.1 ⟶ M)
      (a : W''.1 ⟶ W.1) (a' : W''.1 ⟶ W'.1),
      a ≫ w = w'' ∧ a' ≫ w' = w'' ∧ e ∈ near W'' w''

/-- Enough shrinks: every object has one, the maps from objects to `M` are monomorphisms, and a
shrink of the source of a morphism and a shrink of its target factor through one shrink of the
target. -/
structure ShrinkSystem where
  mono : ∀ (W : {D : C // P D}) (w : W.1 ⟶ M), Mono w
  /-- The names of the shrinks of an object. -/
  Idx : {D : C // P D} → Type*
  /-- The shrink with a name. -/
  shrink : ∀ D, Idx D → F.Shrink M D
  /-- A shrink of each object. -/
  base : ∀ D, Idx D
  exists_le : ∀ {D₁ D : {D : C // P D}} (a : D₁.1 ⟶ D.1) (i : Idx D₁) (j : Idx D),
    ∃ (l : Idx D) (c : (shrink D j).src.1 ⟶ (shrink D l).src.1)
      (r : (shrink D₁ i).src.1 ⟶ (shrink D l).src.1),
      c ≫ (shrink D l).incl = (shrink D j).incl ∧
        r ≫ (shrink D l).incl = (shrink D₁ i).incl ≫ a

variable {F M}

namespace Shrink

variable {D : {D : C // P D}} (s : F.Shrink M D)

/-- The path of factorisations of the composites with a path of maps near a factorisable one. -/
def liftPath (W : {D : C // P D}) (w : W.1 ⟶ M) {a b : D.1 ⟶ M} (p : Path a b)
    (hp : ∀ t, p t ∈ s.near W w) :
    Path (s.lift W w ⟨a, p.source ▸ hp 0⟩) (s.lift W w ⟨b, p.target ▸ hp 1⟩) where
  toFun t := s.lift W w ⟨p t, hp t⟩
  continuous_toFun := (s.lift W w).continuous.comp (p.continuous.subtype_mk hp)
  source' := by simp only [p.source]
  target' := by simp only [p.target]

theorem liftPath_apply (W : {D : C // P D}) (w : W.1 ⟶ M) {a b : D.1 ⟶ M} (p : Path a b)
    (hp : ∀ t, p t ∈ s.near W w) (t : unitInterval) :
    s.liftPath W w p hp t = s.lift W w ⟨p t, hp t⟩ :=
  rfl

end Shrink

namespace SliceCocone

variable {E : Type uE} [Category.{vE} E] (G : F.SliceCocone M E)

/-- The action only depends on the values of the path. -/
theorem act_eq_of_eq {X D : {D : C // P D}} {a a' b b' : X.1 ⟶ D.1} (α : Path a a')
    (β : Path b b') (hαβ : ∀ t, α t = β t) (f : D.1 ⟶ M) {h h' : X.1 ⟶ M} (w : a ≫ f = h)
    (w' : a' ≫ f = h') (v : b ≫ f = h) (v' : b' ≫ f = h') :
    G.act α f w w' = G.act β f v v' := by
  obtain rfl : a = b := α.source.symm.trans ((hαβ 0).trans β.source)
  obtain rfl : a' = b' := α.target.symm.trans ((hαβ 1).trans β.target)
  obtain rfl : α = β := Path.ext (funext hαβ)
  rfl

/-- A map of cocones commutes with the actions of paths of factorisations. -/
theorem act_comp_app {G' : F.SliceCocone M E} (m : G ⟶ G') {X D : {D : C // P D}}
    {a a' : X.1 ⟶ D.1} (α : Path a a') (f : D.1 ⟶ M) {h h' : X.1 ⟶ M} (w : a ≫ f = h)
    (w' : a' ≫ f = h') : G.act α f w w' ≫ m.app X h' = m.app X h ≫ G'.act α f w w' := by
  ext x
  have h₀ := NatTrans.congr_app (m.comm a f h w) x
  have h₁ := NatTrans.congr_app (m.comm a' f h' w') x
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h₀ h₁
  rw [NatTrans.comp_app, NatTrans.comp_app, act_app, act_app]
  simp only [Category.assoc]
  rw [← cancel_mono ((G'.cell a' f h' w').hom.app x)]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  rw [h₁, Iso.inv_hom_id_app_assoc]
  erw [Category.comp_id]
  rw [← Category.assoc (m.app X h |>.app x), h₀, Category.assoc]
  exact congrArg ((G.cell a f h w).hom.app x ≫ ·) ((m.app D f).naturality _)

/-- A map of cocones commutes with pushing. -/
theorem push_comp_app {G' : F.SliceCocone M E} (m : G ⟶ G') {X D : {D : C // P D}}
    (r : X.1 ⟶ D.1) {e e' : D.1 ⟶ M} (φ : G.leg D e ⟶ G.leg D e')
    (φ' : G'.leg D e ⟶ G'.leg D e') {h h' : X.1 ⟶ M} (w : r ≫ e = h) (w' : r ≫ e' = h') :
    G.push r φ w w' ≫ m.app X h' = m.app X h ≫ G'.push r φ' w w' ↔
      Functor.whiskerLeft ((F.map X D).obj ⟨r⟩) (φ ≫ m.app D e') =
        Functor.whiskerLeft ((F.map X D).obj ⟨r⟩) (m.app D e ≫ φ') := by
  rw [← cancel_mono (G'.cell r e' h' w').hom, ← cancel_epi (G.cell r e h w).inv]
  simp only [push, Category.assoc, Iso.inv_hom_id, Category.comp_id, m.comm r e' h' w',
    m.comm_assoc r e h w, Iso.inv_hom_id_assoc, Functor.whiskerLeft_comp]

/-- Pushing along a morphism that acts by an equivalence is injective. -/
theorem push_injective {X D : {D : C // P D}} (r : X.1 ⟶ D.1)
    [((F.map X D).obj ⟨r⟩).IsEquivalence] {e e' : D.1 ⟶ M} {h h' : X.1 ⟶ M} (w : r ≫ e = h)
    (w' : r ≫ e' = h') :
    Function.Injective fun φ : G.leg D e ⟶ G.leg D e' => G.push r φ w w' := fun φ ψ hφψ => by
  simp only [push, cancel_epi, cancel_mono] at hφψ
  exact ((Functor.whiskeringLeft _ _ E).obj ((F.map X D).obj ⟨r⟩)).map_injective hφψ

/-- A preimage under pushing along a morphism that acts by an equivalence. -/
def unpush {X D : {D : C // P D}} (r : X.1 ⟶ D.1) [((F.map X D).obj ⟨r⟩).IsEquivalence]
    {e e' : D.1 ⟶ M} {h h' : X.1 ⟶ M} (w : r ≫ e = h) (w' : r ≫ e' = h')
    (ψ : G.leg X h ⟶ G.leg X h') : G.leg D e ⟶ G.leg D e' :=
  ((Functor.whiskeringLeft _ _ E).obj ((F.map X D).obj ⟨r⟩)).preimage
    ((G.cell r e h w).inv ≫ ψ ≫ (G.cell r e' h' w').hom)

theorem push_unpush {X D : {D : C // P D}} (r : X.1 ⟶ D.1)
    [((F.map X D).obj ⟨r⟩).IsEquivalence] {e e' : D.1 ⟶ M} {h h' : X.1 ⟶ M} (w : r ≫ e = h)
    (w' : r ≫ e' = h') (ψ : G.leg X h ⟶ G.leg X h') :
    G.push r (G.unpush r w w' ψ) w w' = ψ := by
  change (G.cell r e h w).hom ≫ ((Functor.whiskeringLeft _ _ E).obj ((F.map X D).obj ⟨r⟩)).map
    (G.unpush r w w' ψ) ≫ (G.cell r e' h' w').inv = ψ
  simp only [unpush, Functor.map_preimage, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id]

end SliceCocone

namespace ShrinkSystem

variable (S : F.ShrinkSystem M) {E : Type uE} [Category.{vE} E] (G : F.SliceCocone M E)
  {D : {D : C // P D}}

/-- The action of lifted paths respects the homotopies near the object lifted to. -/
theorem act_liftPath_homotopic (i : S.Idx D) (j : Σ W : {D : C // P D}, (W.1 ⟶ M))
    {a b : D.1 ⟶ M} {p q : Path a b} (H : Path.Homotopy p q)
    (hp : ∀ t, p t ∈ (S.shrink D i).near j.1 j.2) (hq : ∀ t, q t ∈ (S.shrink D i).near j.1 j.2)
    (hH : ∀ z, H z ∈ (S.shrink D i).near j.1 j.2) :
    G.act ((S.shrink D i).liftPath j.1 j.2 p hp) j.2 ((S.shrink D i).lift_comp _ _ _)
        ((S.shrink D i).lift_comp _ _ _) =
      G.act ((S.shrink D i).liftPath j.1 j.2 q hq) j.2 ((S.shrink D i).lift_comp _ _ _)
        ((S.shrink D i).lift_comp _ _ _) :=
  G.act_congr
    ⟨{ toFun := fun z => (S.shrink D i).lift j.1 j.2 ⟨H z, hH z⟩
       continuous_toFun :=
         ((S.shrink D i).lift j.1 j.2).continuous.comp (H.continuous.subtype_mk hH)
       map_zero_left := fun t => by simp [Shrink.liftPath_apply]
       map_one_left := fun t => by simp [Shrink.liftPath_apply]
       prop' := fun s t ht => by
         change (S.shrink D i).lift j.1 j.2 ⟨H (s, t), hH (s, t)⟩ =
           (S.shrink D i).liftPath j.1 j.2 p hp t
         exact congrArg _ (Subtype.ext (H.eq_fst s ht)) }⟩ _ _ _

/-- The action of a lifted composite path is the composite of the actions. -/
theorem act_liftPath_trans (i : S.Idx D) (j : Σ W : {D : C // P D}, (W.1 ⟶ M))
    {a b c : D.1 ⟶ M} (p : Path a b) (q : Path b c)
    (hp : ∀ t, p t ∈ (S.shrink D i).near j.1 j.2) (hq : ∀ t, q t ∈ (S.shrink D i).near j.1 j.2)
    (h : ∀ t, p.trans q t ∈ (S.shrink D i).near j.1 j.2) :
    G.act ((S.shrink D i).liftPath j.1 j.2 (p.trans q) h) j.2 ((S.shrink D i).lift_comp _ _ _)
        ((S.shrink D i).lift_comp _ _ _) =
      G.act ((S.shrink D i).liftPath j.1 j.2 p hp) j.2 ((S.shrink D i).lift_comp _ _ _)
          ((S.shrink D i).lift_comp _ _ _) ≫
        G.act ((S.shrink D i).liftPath j.1 j.2 q hq) j.2 ((S.shrink D i).lift_comp _ _ _)
          ((S.shrink D i).lift_comp _ _ _) := by
  refine Eq.trans ?_ (G.act_trans _ _ _ _ _ _)
  refine G.act_eq_of_eq _ _ (fun t => ?_) _ _ _ _ _
  simp only [Path.trans_apply, Shrink.liftPath_apply]
  split_ifs <;> rfl

/-- The action of a path near two objects over `M`, lifted to one of them, is the action of the
path lifted to an object over both, wherever such an object is near. -/
theorem act_liftPath_of_le (i : S.Idx D) (j k : Σ W : {D : C // P D}, (W.1 ⟶ M))
    (c : k.1.1 ⟶ j.1.1) (hc : c ≫ j.2 = k.2) {a b : D.1 ⟶ M} (p : Path a b)
    (hj : ∀ t, p t ∈ (S.shrink D i).near j.1 j.2) (hk : ∀ t, p t ∈ (S.shrink D i).near k.1 k.2) :
    G.act ((S.shrink D i).liftPath j.1 j.2 p hj) j.2 ((S.shrink D i).lift_comp _ _ _)
        ((S.shrink D i).lift_comp _ _ _) =
      G.act ((S.shrink D i).liftPath k.1 k.2 p hk) k.2 ((S.shrink D i).lift_comp _ _ _)
        ((S.shrink D i).lift_comp _ _ _) := by
  let s := S.shrink D i
  have hv : ∀ (e : D.1 ⟶ M) (h₁ : e ∈ s.near k.1 k.2) (h₂ : e ∈ s.near j.1 j.2),
      s.lift k.1 k.2 ⟨e, h₁⟩ ≫ c = s.lift j.1 j.2 ⟨e, h₂⟩ := fun e h₁ h₂ =>
    (S.mono j.1 j.2).right_cancellation _ _ (by
      rw [Category.assoc, hc, s.lift_comp, s.lift_comp])
  rw [← G.act_postcomp (s.liftPath k.1 k.2 p hk) c j.2 k.2 hc
    (hv a _ (p.source ▸ hj 0)) (hv b _ (p.target ▸ hj 1))
    (s.lift_comp _ _ _) (s.lift_comp _ _ _) (s.lift_comp _ _ _) (s.lift_comp _ _ _)]
  refine G.act_eq_of_eq _ _ (fun t => ?_) _ _ _ _ _
  exact (hv (p t) (hk t) (hj t)).symm

/-- The transports of the shrunk maps along short paths. -/
def localTransport (i : S.Idx D) :
    LocalTransport (fun p : Σ W : {D : C // P D}, (W.1 ⟶ M) => (S.shrink D i).near p.1 p.2)
      (fun e => G.leg (S.shrink D i).src ((S.shrink D i).incl ≫ e)) where
  move j {a b} p hp := G.act ((S.shrink D i).liftPath j.1 j.2 p hp) j.2
    ((S.shrink D i).lift_comp _ _ _) ((S.shrink D i).lift_comp _ _ _)
  move_refl j a h := by
    rw [show (S.shrink D i).liftPath j.1 j.2 (Path.refl a) h = Path.refl _ from
      Path.ext (funext fun _ => rfl)]
    exact G.act_refl _ _ _
  move_trans j {a b c} p q hp hq h := S.act_liftPath_trans G i j p q hp hq h
  move_homotopic j {a b p q} H hp hq hH := S.act_liftPath_homotopic G i j H hp hq hH
  move_agree j k {a b} p hj hk := by
    let s := S.shrink D i
    let O : Set (D.1 ⟶ M) := (s.near j.1 j.2 : Set _) ∩ s.near k.1 k.2
    let R : ∀ x y : O, Path.Homotopic.Quotient x y → Prop := fun x y γ =>
      ∀ q : Path x y, Path.Homotopic.Quotient.mk q = γ →
        G.act (s.liftPath j.1 j.2 (q.map continuous_subtype_val) fun t => (q t).2.1) j.2
            (s.lift_comp _ _ _) (s.lift_comp _ _ _) =
          G.act (s.liftPath k.1 k.2 (q.map continuous_subtype_val) fun t => (q t).2.2) k.2
            (s.lift_comp _ _ _) (s.lift_comp _ _ _)
    have main : ∀ (x y : O) (γ : Path.Homotopic.Quotient x y), R x y γ := fun x y γ => by
      refine Canon.PathClass.induction_of_local
        (U := fun l : Σ' (W : {D : C // P D}) (w : W.1 ⟶ M) (c : W.1 ⟶ j.1.1)
          (c' : W.1 ⟶ k.1.1), c ≫ j.2 = w ∧ c' ≫ k.2 = w => {z : O | z.1 ∈ s.near l.1 l.2.1})
        (fun l => (s.near l.1 l.2.1).isOpen.preimage continuous_subtype_val)
        (fun z => ?_) (R := R) ?_ ?_ γ
      · obtain ⟨W, w, c, c', hc, hc', hz⟩ := s.directed z.2.1 z.2.2
        exact ⟨⟨W, w, c, c', hc, hc'⟩, hz⟩
      · intro x y z γ γ' hγ hγ' q hq
        induction γ using Path.Homotopic.Quotient.ind with | mk q₁ =>
        induction γ' using Path.Homotopic.Quotient.ind with | mk q₂ =>
        rw [← Path.Homotopic.Quotient.mk_trans] at hq
        obtain ⟨H⟩ := Path.Homotopic.Quotient.exact hq
        have hom : ∀ (l : Σ W : {D : C // P D}, (W.1 ⟶ M))
            (hl : ∀ z : O, z.1 ∈ s.near l.1 l.2),
            G.act (s.liftPath l.1 l.2 (q.map continuous_subtype_val) fun t => hl _) l.2
                (s.lift_comp _ _ _) (s.lift_comp _ _ _) =
              G.act (s.liftPath l.1 l.2 (q₁.map continuous_subtype_val) fun t => hl _) l.2
                  (s.lift_comp _ _ _) (s.lift_comp _ _ _) ≫
                G.act (s.liftPath l.1 l.2 (q₂.map continuous_subtype_val) fun t => hl _) l.2
                  (s.lift_comp _ _ _) (s.lift_comp _ _ _) := by
          intro l hl
          have hu : ∀ t, (q₁.map continuous_subtype_val).trans
              (q₂.map continuous_subtype_val) t ∈ s.near l.1 l.2 := fun t => by
            rw [← Path.map_trans]
            exact hl _
          refine Eq.trans ?_ (S.act_liftPath_trans G i l (q₁.map continuous_subtype_val)
            (q₂.map continuous_subtype_val) (fun t => hl _) (fun t => hl _) hu)
          refine (S.act_liftPath_homotopic G i l (H.map ⟨Subtype.val, continuous_subtype_val⟩)
            (fun t => hl _) (fun t => hl _) fun z => hl _).trans
              (G.act_eq_of_eq _ _ (fun t => ?_) _ _ _ _ _)
          exact congrArg (s.lift l.1 l.2) (Subtype.ext
            (congrArg (fun P => P t) (Path.map_trans q₁ q₂ continuous_subtype_val)))
        rw [hom j fun z => z.2.1, hom k fun z => z.2.2, hγ q₁ rfl, hγ' q₂ rfl]
      · intro l x y q hq q' hq'
        obtain ⟨H⟩ := Path.Homotopic.Quotient.exact hq'
        have hl : ∀ t, q.map continuous_subtype_val t ∈ s.near l.1 l.2.1 := fun t => hq ⟨t, rfl⟩
        rw [S.act_liftPath_homotopic G i j (H.map ⟨Subtype.val, continuous_subtype_val⟩)
            (fun t => (q' t).2.1) (fun t => (q t).2.1) fun z => (H z).2.1,
          S.act_liftPath_homotopic G i k (H.map ⟨Subtype.val, continuous_subtype_val⟩)
            (fun t => (q' t).2.2) (fun t => (q t).2.2) fun z => (H z).2.2]
        exact (S.act_liftPath_of_le G i j ⟨l.1, l.2.1⟩ l.2.2.1 l.2.2.2.2.1
            (q.map continuous_subtype_val) (fun t => (q t).2.1) hl).trans
          (S.act_liftPath_of_le G i k ⟨l.1, l.2.1⟩ l.2.2.2.1 l.2.2.2.2.2
            (q.map continuous_subtype_val) (fun t => (q t).2.2) hl).symm
    let q : Path (⟨a, p.source ▸ hj 0, p.source ▸ hk 0⟩ : O)
        ⟨b, p.target ▸ hj 1, p.target ▸ hk 1⟩ :=
      { toFun := fun t => ⟨p t, hj t, hk t⟩
        continuous_toFun := p.continuous.subtype_mk _
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    exact main _ _ _ q rfl

theorem exists_near (i : S.Idx D) (e : D.1 ⟶ M) :
    ∃ j : Σ W : {D : C // P D}, (W.1 ⟶ M), e ∈ (S.shrink D i).near j.1 j.2 :=
  ⟨⟨D, e⟩, (S.shrink D i).mem_near (𝟙 _) (Category.id_comp e)⟩

/-- The action on the shrunk maps of a path of maps to `M`. -/
def shrunk (i : S.Idx D) {a b : D.1 ⟶ M} (p : Path a b) :
    G.leg (S.shrink D i).src ((S.shrink D i).incl ≫ a) ⟶
      G.leg (S.shrink D i).src ((S.shrink D i).incl ≫ b) :=
  (S.localTransport G i).pathTr (S.exists_near i) p

theorem shrunk_congr (i : S.Idx D) {a b : D.1 ⟶ M} {p q : Path a b} (h : Path.Homotopic p q) :
    S.shrunk G i p = S.shrunk G i q :=
  h.elim ((S.localTransport G i).pathTr_homotopic (S.exists_near i))

theorem shrunk_trans (i : S.Idx D) {a b c : D.1 ⟶ M} (p : Path a b) (q : Path b c) :
    S.shrunk G i (p.trans q) = S.shrunk G i p ≫ S.shrunk G i q :=
  (S.localTransport G i).pathTr_trans (S.exists_near i) p q

theorem shrunk_eq_act (i : S.Idx D) (W : {D : C // P D}) (w : W.1 ⟶ M) {a b : D.1 ⟶ M}
    (p : Path a b) (hp : ∀ t, p t ∈ (S.shrink D i).near W w)
    {c c' : (S.shrink D i).src.1 ⟶ W.1} (α : Path c c')
    (hα : ∀ t, α t ≫ w = (S.shrink D i).incl ≫ p t) (hc : c ≫ w = (S.shrink D i).incl ≫ a)
    (hc' : c' ≫ w = (S.shrink D i).incl ≫ b) : S.shrunk G i p = G.act α w hc hc' := by
  refine ((S.localTransport G i).pathTr_eq_move (S.exists_near i) ⟨W, w⟩ p hp).trans ?_
  refine G.act_eq_of_eq ((S.shrink D i).liftPath W w p hp) α (fun t => ?_) w _ _ hc hc'
  exact (S.mono W w).right_cancellation _ _ (((S.shrink D i).lift_comp _ _ _).trans (hα t).symm)

/-- The actions on the shrunk maps, for shrinks that factor one through the other, agree. -/
theorem push_shrunk {D₁ : {D : C // P D}} (a : D₁.1 ⟶ D.1) (i : S.Idx D₁) (j : S.Idx D)
    (r : (S.shrink D₁ i).src.1 ⟶ (S.shrink D j).src.1)
    (hr : r ≫ (S.shrink D j).incl = (S.shrink D₁ i).incl ≫ a) {f f' : D.1 ⟶ M} (γ : Path f f')
    {h h' : D₁.1 ⟶ M} (w : a ≫ f = h) (w' : a ≫ f' = h')
    (v : r ≫ (S.shrink D j).incl ≫ f = (S.shrink D₁ i).incl ≫ h)
    (v' : r ≫ (S.shrink D j).incl ≫ f' = (S.shrink D₁ i).incl ≫ h') :
    S.shrunk G i (pathPrecomp hC a γ w w') = G.push r (S.shrunk G j γ) v v' := by
  have hcont : Continuous fun e : D.1 ⟶ M => a ≫ e :=
    (hC _ _ _).comp (continuous_const.prodMk continuous_id)
  suffices H : ∀ (f f' : D.1 ⟶ M) (c : Path.Homotopic.Quotient f f') (q : Path f f'),
      Path.Homotopic.Quotient.mk q = c → ∀ (h h' : D₁.1 ⟶ M) (w : a ≫ f = h)
      (w' : a ≫ f' = h') (v : r ≫ (S.shrink D j).incl ≫ f = (S.shrink D₁ i).incl ≫ h)
      (v' : r ≫ (S.shrink D j).incl ≫ f' = (S.shrink D₁ i).incl ≫ h'),
      S.shrunk G i (pathPrecomp hC a q w w') = G.push r (S.shrunk G j q) v v' from
    H f f' _ γ rfl h h' w w' v v'
  intro f f' c
  refine Canon.PathClass.induction_of_local
    (U := fun p : Σ W : {D : C // P D}, (W.1 ⟶ M) =>
      {e : D.1 ⟶ M | e ∈ (S.shrink D j).near p.1 p.2 ∧ a ≫ e ∈ (S.shrink D₁ i).near p.1 p.2})
    (fun p => ((S.shrink D j).near p.1 p.2).isOpen.inter
      (((S.shrink D₁ i).near p.1 p.2).isOpen.preimage hcont))
    (fun e => ⟨⟨D, e⟩, (S.shrink D j).mem_near (𝟙 _) (Category.id_comp e),
      (S.shrink D₁ i).mem_near a rfl⟩)
    (R := fun f f' c => ∀ q : Path f f',
      Path.Homotopic.Quotient.mk q = c → ∀ (h h' : D₁.1 ⟶ M) (w : a ≫ f = h)
      (w' : a ≫ f' = h') (v : r ≫ (S.shrink D j).incl ≫ f = (S.shrink D₁ i).incl ≫ h)
      (v' : r ≫ (S.shrink D j).incl ≫ f' = (S.shrink D₁ i).incl ≫ h'),
      S.shrunk G i (pathPrecomp hC a q w w') = G.push r (S.shrunk G j q) v v') ?_ ?_ c
  · intro x y z c₁ c₂ h₁ h₂ q hq h h' w w' v v'
    induction c₁ using Path.Homotopic.Quotient.ind with | mk q₁ =>
    induction c₂ using Path.Homotopic.Quotient.ind with | mk q₂ =>
    rw [← Path.Homotopic.Quotient.mk_trans] at hq
    obtain ⟨H⟩ := Path.Homotopic.Quotient.exact hq
    have vy : r ≫ (S.shrink D j).incl ≫ y = (S.shrink D₁ i).incl ≫ a ≫ y := by
      rw [← Category.assoc, hr, Category.assoc]
    subst w w'
    have hq' : Path.Homotopic (pathPrecomp hC a q rfl rfl)
        ((pathPrecomp hC a q₁ rfl rfl).trans (pathPrecomp hC a q₂ rfl rfl)) :=
      ⟨(H.map ⟨_, hcont⟩).cast (Path.ext (funext fun _ => rfl)) (Path.ext (funext fun t => by
        simp only [Path.trans_apply, pathPrecomp_apply, Path.map_coe, Function.comp_apply]
        split_ifs <;> rfl))⟩
    rw [S.shrunk_congr G i hq', S.shrunk_congr G j ⟨H⟩, S.shrunk_trans, S.shrunk_trans,
      h₁ q₁ rfl _ _ rfl rfl v vy, h₂ q₂ rfl _ _ rfl rfl vy v', G.push_comp _ _ _ v vy v']
  · intro p x y q hq q' hq' h h' w w' v v'
    obtain ⟨H⟩ := Path.Homotopic.Quotient.exact hq'
    subst w w'
    have hpre : Path.Homotopic (pathPrecomp hC a q' rfl rfl) (pathPrecomp hC a q rfl rfl) :=
      ⟨(H.map ⟨_, hcont⟩).cast (Path.ext (funext fun _ => rfl)) (Path.ext (funext fun _ => rfl))⟩
    have hl : ∀ t, q t ∈ (S.shrink D j).near p.1 p.2 := fun t => (hq ⟨t, rfl⟩).1
    have hl₁ : ∀ t, pathPrecomp hC a q rfl rfl t ∈ (S.shrink D₁ i).near p.1 p.2 :=
      fun t => (hq ⟨t, rfl⟩).2
    have hj := S.shrunk_eq_act G j p.1 p.2 q hl ((S.shrink D j).liftPath p.1 p.2 q hl)
      (fun t => (S.shrink D j).lift_comp _ _ _) ((S.shrink D j).lift_comp _ _ _)
      ((S.shrink D j).lift_comp _ _ _)
    rw [S.shrunk_congr G i hpre, S.shrunk_congr G j ⟨H⟩, hj, G.push_act r _ p.2 _ _ rfl rfl v v'
      (by rw [Category.assoc, (S.shrink D j).lift_comp]; exact v)
      (by rw [Category.assoc, (S.shrink D j).lift_comp]; exact v')]
    refine S.shrunk_eq_act G i p.1 p.2 _ hl₁ _ (fun t => ?_) _ _
    rw [pathPrecomp_apply, pathPrecomp_apply, Category.assoc, Shrink.liftPath_apply,
      (S.shrink D j).lift_comp, ← Category.assoc, hr, Category.assoc]

/-- The action of a path of maps to `M`. -/
def move (D : {D : C // P D}) {f g : D.1 ⟶ M} (γ : Path f g) : G.leg D f ⟶ G.leg D g :=
  have := (S.shrink D (S.base D)).isEquivalence
  G.unpush (S.shrink D (S.base D)).incl rfl rfl
    (S.shrunk G (S.base D) γ)

/-- Pushed along any shrink, the action is that on the shrunk maps. -/
theorem push_move (i : S.Idx D) {f g : D.1 ⟶ M} (γ : Path f g) :
    G.push (S.shrink D i).incl (S.move G D γ) rfl rfl =
      S.shrunk G i γ := by
  obtain ⟨l, c, r, hc, hr⟩ := S.exists_le (𝟙 D.1) i (S.base D)
  have := (S.shrink D l).isEquivalence
  have := (S.shrink D (S.base D)).isEquivalence
  have hid : pathPrecomp hC (𝟙 D.1) γ (Category.id_comp f) (Category.id_comp g) = γ :=
    Path.ext (funext fun t => Category.id_comp _)
  have hγ : S.move G D γ = G.unpush (S.shrink D l).incl rfl rfl
      (S.shrunk G l γ) := by
    apply G.push_injective (S.shrink D (S.base D)).incl rfl rfl
    change G.push _ _ _ _ = G.push _ _ _ _
    rw [move, G.push_unpush]
    have hc' : c ≫ (S.shrink D l).incl = (S.shrink D (S.base D)).incl ≫ 𝟙 D.1 := by
      rw [hc, Category.comp_id]
    rw [← G.push_push c (S.shrink D l).incl _ hc _ rfl rfl (by rw [← Category.assoc, hc])
      (by rw [← Category.assoc, hc]) rfl rfl, G.push_unpush,
      ← S.push_shrunk G (𝟙 D.1) (S.base D) l c hc' γ (Category.id_comp f) (Category.id_comp g),
      hid]
  have hr' : r ≫ (S.shrink D l).incl = (S.shrink D i).incl := by rw [hr, Category.comp_id]
  rw [hγ, ← G.push_push r (S.shrink D l).incl _ hr' _ rfl rfl (by rw [← Category.assoc, hr'])
    (by rw [← Category.assoc, hr']) rfl rfl, G.push_unpush,
    ← S.push_shrunk G (𝟙 D.1) i l r hr γ (Category.id_comp f) (Category.id_comp g), hid]

theorem move_trans {f g h : D.1 ⟶ M} (γ : Path f g) (γ' : Path g h) :
    S.move G D (γ.trans γ') = S.move G D γ ≫ S.move G D γ' := by
  have := (S.shrink D (S.base D)).isEquivalence
  apply G.push_injective (S.shrink D (S.base D)).incl rfl rfl
  change G.push _ _ _ _ = G.push _ _ _ _
  rw [G.push_comp _ _ _ rfl rfl rfl, S.push_move, S.push_move, S.push_move, S.shrunk_trans]

theorem move_refl (f : D.1 ⟶ M) : S.move G D (Path.refl f) = 𝟙 _ := by
  have := (S.shrink D (S.base D)).isEquivalence
  apply G.push_injective (S.shrink D (S.base D)).incl rfl rfl
  change G.push _ _ _ _ = G.push _ _ _ _
  rw [G.push_id, S.push_move]
  exact (S.localTransport G _).pathTr_refl (S.exists_near _) f

theorem move_postcomp {X : {D : C // P D}} {a a' : X.1 ⟶ D.1} (α : Path a a') (f : D.1 ⟶ M)
    {h h' : X.1 ⟶ M} (w : a ≫ f = h) (w' : a' ≫ f = h') :
    S.move G X (pathPostcomp hC α f w w') = G.act α f w w' := by
  have := (S.shrink X (S.base X)).isEquivalence
  apply G.push_injective (S.shrink X (S.base X)).incl rfl rfl
  change G.push _ _ _ _ = G.push _ _ _ _
  rw [S.push_move, G.push_act _ α f w w' rfl rfl rfl rfl (by rw [Category.assoc, w])
    (by rw [Category.assoc, w'])]
  exact S.shrunk_eq_act G (S.base X) D f _ (fun t => (S.shrink X _).mem_near (α t) rfl) _
    (fun t => by rw [pathPrecomp_apply, pathPostcomp_apply, Category.assoc]) _ _

theorem move_precomp {X : {D : C // P D}} (a : X.1 ⟶ D.1) {f f' : D.1 ⟶ M} (γ : Path f f')
    {h h' : X.1 ⟶ M} (w : a ≫ f = h) (w' : a ≫ f' = h') :
    S.move G X (pathPrecomp hC a γ w w') = G.push a (S.move G D γ) w w' := by
  obtain ⟨l, c, r, hc, hr⟩ := S.exists_le a (S.base X) (S.base D)
  have := (S.shrink X (S.base X)).isEquivalence
  apply G.push_injective (S.shrink X (S.base X)).incl rfl rfl
  change G.push _ _ _ _ = G.push _ _ _ _
  have v : r ≫ (S.shrink D l).incl ≫ f = (S.shrink X (S.base X)).incl ≫ h := by
    rw [← Category.assoc, hr, Category.assoc, w]
  have v' : r ≫ (S.shrink D l).incl ≫ f' = (S.shrink X (S.base X)).incl ≫ h' := by
    rw [← Category.assoc, hr, Category.assoc, w']
  have u₀ : ((S.shrink X (S.base X)).incl ≫ a) ≫ f = (S.shrink X (S.base X)).incl ≫ h := by
    rw [Category.assoc, w]
  have u₁ : ((S.shrink X (S.base X)).incl ≫ a) ≫ f' = (S.shrink X (S.base X)).incl ≫ h' := by
    rw [Category.assoc, w']
  rw [S.push_move, S.push_shrunk G a _ l r hr γ w w' v v', ← S.push_move,
    G.push_push r (S.shrink D l).incl ((S.shrink X (S.base X)).incl ≫ a) hr _ rfl rfl v v' u₀ u₁,
    G.push_push (S.shrink X (S.base X)).incl a ((S.shrink X (S.base X)).incl ≫ a) rfl _ w w' rfl
      rfl u₀ u₁]

/-- The action of the path classes of maps to `M` on a cocone. -/
def pathAction : G.PathAction where
  move := S.move G
  move_congr D {f g γ γ'} h := by
    unfold move
    rw [S.shrunk_congr G _ h]
  move_refl D f := S.move_refl G f
  move_trans D {f g h} γ γ' := S.move_trans G γ γ'
  move_postcomp α f _ _ w w' := S.move_postcomp G α f w w'
  move_precomp a _ _ γ _ _ w w' := S.move_precomp G a γ w w'

include S in
/-- A map of cocones commutes with all actions of path classes. -/
theorem move_comp_app {G G' : F.SliceCocone M E} (m : G ⟶ G') (A : G.PathAction)
    (A' : G'.PathAction) (D : {D : C // P D}) {f g : D.1 ⟶ M} (γ : Path f g) :
    A.move D γ ≫ m.app D g = m.app D f ≫ A'.move D γ := by
  suffices H : ∀ (f g : D.1 ⟶ M) (c : Path.Homotopic.Quotient f g) (γ : Path f g),
      Path.Homotopic.Quotient.mk γ = c → A.move D γ ≫ m.app D g = m.app D f ≫ A'.move D γ from
    H f g _ γ rfl
  intro f g c
  let i := S.base D
  refine Canon.PathClass.induction_of_local
    (U := fun p : Σ W : {D : C // P D}, (W.1 ⟶ M) =>
      ((S.shrink D i).near p.1 p.2 : Set (D.1 ⟶ M)))
    (fun p => ((S.shrink D i).near p.1 p.2).isOpen) (S.exists_near i)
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
  · intro p x y q hq γ hγ
    have hh := Path.Homotopic.Quotient.exact hγ
    rw [A.move_congr D hh, A'.move_congr D hh]
    have := (S.shrink D i).isEquivalence
    apply ((Functor.whiskeringLeft _ _ E).obj
      ((F.map (S.shrink D i).src D).obj ⟨(S.shrink D i).incl⟩)).map_injective
    refine (SliceCocone.push_comp_app G m (S.shrink D i).incl _ _ rfl rfl).1 ?_
    rw [← A.move_precomp (S.shrink D i).incl q rfl rfl,
      ← A'.move_precomp (S.shrink D i).incl q rfl rfl]
    have hl : ∀ t, q t ∈ (S.shrink D i).near p.1 p.2 := fun t => hq ⟨t, rfl⟩
    have he : pathPrecomp hC (S.shrink D i).incl q rfl rfl = pathPostcomp hC
        ((S.shrink D i).liftPath p.1 p.2 q hl) p.2 ((S.shrink D i).lift_comp _ _ _)
        ((S.shrink D i).lift_comp _ _ _) :=
      Path.ext (funext fun t => ((S.shrink D i).lift_comp p.1 p.2 ⟨q t, hl t⟩).symm)
    rw [he, A.move_postcomp, A'.move_postcomp]
    exact G.act_comp_app m _ _ _ _

end ShrinkSystem

end FactorizationHomology.Bridge.DiskFunctor

end
