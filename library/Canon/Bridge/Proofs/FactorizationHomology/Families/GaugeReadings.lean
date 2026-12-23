/-
Coherent data on families made to have given readings as values.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Strictify
import Canon.Bridge.Proofs.FactorizationHomology.Families.PseudoTriangles

/-!
# The gauge of a coherent set of readings

* `FamPseudo.Gauge.ofReadings`: the gauge of a set of readings that agree when they have the same
  morphism of families.
* `FamPseudo.Gauge.readingAt`: the readings of a gauge between any frames.
* `FamPseudo.Gauge.toMap_triangle`, `toMap_homotopy`, `toMap_edge`: the map of the replaced data
  at the standard simplices, in the readings.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {P : C → Prop}

namespace FamPseudo

variable (V : FamPseudo k U hC P)

/-- A reading between families with their own values. -/
abbrev Item : Type (w + 2) :=
  Σ X Y : FamIn U hC P, V.frameOf X ⟶ V.frameOf Y

variable {V}

/-- The morphism of families of an item. -/
abbrev Item.arrow (p : V.Item) : Σ X Y : FamIn U hC P, X.1 ⟶ Y.1 :=
  ⟨p.1, p.2.1, p.2.2.hom⟩

/-- A reading between frames as an item. -/
def Reading.item {F G : V.Frame} (r : F ⟶ G) : V.Item := by
  obtain ⟨n, a, ha, c, hc⟩ := F
  obtain ⟨m, b, hb, d, hd⟩ := G
  obtain rfl := funext hc
  obtain rfl := funext hd
  exact ⟨⟨⟨n, a⟩, ha⟩, ⟨⟨m, b⟩, hb⟩, r⟩

theorem Reading.arrow_item {F G : V.Frame} (r : F ⟶ G) :
    Item.arrow (Reading.item r) = ⟨F.fam, G.fam, r.hom⟩ := by
  obtain ⟨n, a, ha, c, hc⟩ := F
  obtain ⟨m, b, hb, d, hd⟩ := G
  obtain rfl := funext hc
  obtain rfl := funext hd
  rfl

namespace Gauge

/-- A set of readings agrees when they have the same morphisms of families, and is the identity at
identities. -/
structure IsCoherent (Std : Set V.Item) : Prop where
  eq_of_arrow : ∀ p ∈ Std, ∀ q ∈ Std, p.arrow = q.arrow → p = q
  eq_id : ∀ (X : FamIn U hC P) (r : V.frameOf X ⟶ V.frameOf X),
    (⟨X, X, r⟩ : V.Item) ∈ Std → r.hom = 𝟙 X.1 → r = 𝟙 _

open Classical in
/-- The reading of the set at a morphism of families, the value where there is none. -/
def pick (Std : Set V.Item) {X Y : FamIn U hC P} (f : X.1 ⟶ Y.1) : V.frameOf X ⟶ V.frameOf Y :=
  if h : ∃ r : V.frameOf X ⟶ V.frameOf Y, (⟨X, Y, r⟩ : V.Item) ∈ Std ∧ r.hom = f then h.choose
  else ⟨f, (V.val X Y).obj ⟨f⟩, 𝟙 _⟩

theorem hom_pick (Std : Set V.Item) {X Y : FamIn U hC P} (f : X.1 ⟶ Y.1) :
    (pick Std f).hom = f := by
  unfold pick
  split_ifs with h
  · exact h.choose_spec.2
  · rfl

theorem pick_id {Std : Set V.Item} (hStd : IsCoherent Std) (X : FamIn U hC P) :
    pick Std (𝟙 X.1) = 𝟙 (V.frameOf X) := by
  unfold pick
  split_ifs with h
  · exact hStd.eq_id X _ h.choose_spec.1 h.choose_spec.2
  · refine Reading.ext' rfl (V.val_id X) ?_
    change 𝟙 _ ≫ eqToHom _ = eqToHom _ ≫ eqToHom (Frame.val_id (V.frameOf X))
    exact (Category.id_comp _).trans (eqToHom_trans _ _).symm

/-- The gauge of a coherent set of readings. -/
def ofReadings (Std : Set V.Item) (hStd : IsCoherent Std) : V.Gauge where
  read f := (pick Std f).read
  iso {X Y} f := eqToHom (congrArg (fun t => (V.val X Y).obj ⟨t⟩) (hom_pick Std f).symm) ≫
    (pick Std f).iso
  read_id X := congrArg Reading.read (pick_id hStd X)
  iso_id X := by
    have key : ∀ {g : X.1 ⟶ X.1} {r : V.frameOf X ⟶ V.frameOf X} (h : r = 𝟙 _) (hg : r.hom = g)
        (e : (V.val X X).obj ⟨g⟩ = r.read),
        eqToHom (congrArg (fun t => (V.val X X).obj ⟨t⟩) hg.symm) ≫ r.iso = eqToHom e := by
      intro g r h hg e
      subst hg h
      exact Category.id_comp _
    exact key (pick_id hStd X) (hom_pick Std _) _

theorem reading_ofReadings {Std : Set V.Item} (hStd : IsCoherent Std) {X Y : FamIn U hC P}
    {r : V.frameOf X ⟶ V.frameOf Y} (hr : (⟨X, Y, r⟩ : V.Item) ∈ Std) :
    (ofReadings Std hStd).reading r.hom = r := by
  have key : ∀ {g : X.1 ⟶ Y.1} (s : V.frameOf X ⟶ V.frameOf Y) (hg : s.hom = g),
      (⟨g, s.read, eqToHom (congrArg (fun t => (V.val X Y).obj ⟨t⟩) hg.symm) ≫ s.iso⟩ :
        V.frameOf X ⟶ V.frameOf Y) = s := by
    intro g s hg
    subst hg
    exact congrArg (fun η => Reading.mk s.hom s.read η) (Category.id_comp _)
  refine (key (pick Std r.hom) (hom_pick Std r.hom)).trans ?_
  unfold pick
  have h : ∃ s : V.frameOf X ⟶ V.frameOf Y, (⟨X, Y, s⟩ : V.Item) ∈ Std ∧ s.hom = r.hom :=
    ⟨r, hr, rfl⟩
  rw [dif_pos h]
  exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1
    (hStd.eq_of_arrow _ h.choose_spec.1 _ hr
      (congrArg (fun t => (⟨X, Y, t⟩ : Σ X Y : FamIn U hC P, X.1 ⟶ Y.1))
        h.choose_spec.2))).2)).2

variable (W : V.Gauge)

/-- The reading of a gauge between frames. -/
def readingAt (F G : V.Frame) (f : F.fam.1 ⟶ G.fam.1) : F ⟶ G := by
  obtain ⟨n, a, ha, c, hc⟩ := F
  obtain ⟨m, b, hb, d, hd⟩ := G
  obtain rfl := funext hc
  obtain rfl := funext hd
  exact W.reading (X := ⟨⟨n, a⟩, ha⟩) (Y := ⟨⟨m, b⟩, hb⟩) f

theorem hom_readingAt (F G : V.Frame) (f : F.fam.1 ⟶ G.fam.1) :
    (W.readingAt F G f).hom = f := by
  obtain ⟨n, a, ha, c, hc⟩ := F
  obtain ⟨m, b, hb, d, hd⟩ := G
  obtain rfl := funext hc
  obtain rfl := funext hd
  rfl

theorem readingAt_id (F : V.Frame) : W.readingAt F F (𝟙 F.fam.1) = 𝟙 F := by
  obtain ⟨n, a, ha, c, hc⟩ := F
  obtain rfl := funext hc
  exact W.reading_id ⟨⟨n, a⟩, ha⟩

theorem readingAt_ofReadings {Std : Set V.Item} (hStd : IsCoherent Std) :
    ∀ {F G : V.Frame} (r : F ⟶ G), Reading.item r ∈ Std →
      (ofReadings Std hStd).readingAt F G r.hom = r := by
  rintro ⟨n, a, ha, c, hc⟩ ⟨m, b, hb, d, hd⟩ r hr
  obtain rfl := funext hc
  obtain rfl := funext hd
  exact reading_ofReadings hStd (X := ⟨⟨n, a⟩, ha⟩) (Y := ⟨⟨m, b⟩, hb⟩) hr

variable {K : SSet.{w + 2}} (j : K ⟶ OperadicNerve U hC)
  (hj : ∀ (v : K _⦋0⦌) (l : Fin (OperadicNerve.family (j.app _ v)).1),
    P ((OperadicNerve.family (j.app _ v)).2 l))

theorem toMap_triangle_frameOf (σ : K _⦋2⦌) {X Y Z : FamIn U hC P} {f : X.1 ⟶ Y.1}
    {g : Y.1 ⟶ Z.1} {h : X.1 ⟶ Z.1} (γ : Path h (f ≫ g))
    (hσ : j.app _ σ = OperadicNerve.triangle f g γ) :
    ((strictify W).toMap j hj).app (op ⦋2⦌) σ = PrOp.triangle (W.read f) (W.read g)
      (Reading.cell (W.reading h) (W.reading f ≫ W.reading g)
        (Path.Homotopic.Quotient.mk γ)) := by
  refine ((strictify W).toMap_app_triangle j hj σ f g γ hσ).trans
    (congrArg (fun a => PrOp.triangle (W.read f) (W.read g) (h := W.read h) a) ?_)
  refine (Reading.cell_trans (W.reading h) (W.reading (f ≫ g)) (W.reading f ≫ W.reading g)
    (Path.Homotopic.Quotient.mk γ) (.refl _)).symm.trans ?_
  exact congrArg _ (Path.Homotopic.Quotient.trans_refl _)

/-- The map of the replaced data at a triangle of morphisms read by the gauge. -/
theorem toMap_triangle (σ : K _⦋2⦌) : ∀ {F G H : V.Frame} (r : F ⟶ G) (s : G ⟶ H) (t : F ⟶ H),
    W.readingAt F G r.hom = r → W.readingAt G H s.hom = s → W.readingAt F H t.hom = t →
    ∀ (γ : Path t.hom (r.hom ≫ s.hom)), j.app _ σ = OperadicNerve.triangle r.hom s.hom γ →
      ((strictify W).toMap j hj).app (op ⦋2⦌) σ =
        PrOp.triangle r.read s.read (Reading.cell t (r ≫ s) (Path.Homotopic.Quotient.mk γ))
    := by
  rintro ⟨n, a, ha, c, hc⟩ ⟨m, b, hb, d, hd⟩ ⟨l, e, he, q, hq⟩ r s t hr hs ht γ hσ
  obtain rfl := funext hc
  obtain rfl := funext hd
  obtain rfl := funext hq
  obtain ⟨f, R, η⟩ := r
  obtain ⟨g, S, θ⟩ := s
  obtain ⟨h, T, ζ⟩ := t
  have hR : R = W.read f := congrArg Reading.read hr.symm
  have hS : S = W.read g := congrArg Reading.read hs.symm
  have hT : T = W.read h := congrArg Reading.read ht.symm
  subst hR hS hT
  obtain rfl : η = W.iso f := (eq_of_heq (Reading.mk.inj hr).2.2).symm
  obtain rfl : θ = W.iso g := (eq_of_heq (Reading.mk.inj hs).2.2).symm
  obtain rfl : ζ = W.iso h := (eq_of_heq (Reading.mk.inj ht).2.2).symm
  exact W.toMap_triangle_frameOf j hj σ γ hσ

/-- The map of the replaced data at a path between morphisms read by the gauge. -/
theorem toMap_homotopy (σ : K _⦋2⦌) : ∀ {F G : V.Frame} (r s : F ⟶ G),
    W.readingAt F G r.hom = r → W.readingAt F G s.hom = s →
    ∀ (γ : Path r.hom s.hom), j.app _ σ = OperadicNerve.homotopy γ →
      ((strictify W).toMap j hj).app (op ⦋2⦌) σ =
        PrOp.homotopy (Reading.cell r s (Path.Homotopic.Quotient.mk γ)) := by
  rintro ⟨n, a, ha, c, hc⟩ ⟨m, b, hb, d, hd⟩ r s hr hs γ hσ
  obtain rfl := funext hc
  obtain rfl := funext hd
  obtain ⟨f, R, η⟩ := r
  obtain ⟨g, S, θ⟩ := s
  have hR : R = W.read f := congrArg Reading.read hr.symm
  have hS : S = W.read g := congrArg Reading.read hs.symm
  subst hR hS
  obtain rfl : η = W.iso f := (eq_of_heq (Reading.mk.inj hr).2.2).symm
  obtain rfl : θ = W.iso g := (eq_of_heq (Reading.mk.inj hs).2.2).symm
  exact (strictify W).toMap_app_homotopy j hj σ γ hσ

/-- The map of the replaced data at the edge of a morphism read by the gauge. -/
theorem toMap_edge (σ : K _⦋1⦌) : ∀ {F G : V.Frame} (r : F ⟶ G),
    W.readingAt F G r.hom = r → j.app _ σ = OperadicNerve.edge r.hom →
      ((strictify W).toMap j hj).app (op ⦋1⦌) σ = PrOp.edge r.read := by
  rintro ⟨n, a, ha, c, hc⟩ ⟨m, b, hb, d, hd⟩ r hr hσ
  obtain rfl := funext hc
  obtain rfl := funext hd
  exact ((strictify W).toMap_app_edge j hj σ r.hom hσ).trans
    (congrArg PrOp.edge (congrArg Reading.read hr))

end Gauge

end FamPseudo

end FactorizationHomology.Bridge

end
